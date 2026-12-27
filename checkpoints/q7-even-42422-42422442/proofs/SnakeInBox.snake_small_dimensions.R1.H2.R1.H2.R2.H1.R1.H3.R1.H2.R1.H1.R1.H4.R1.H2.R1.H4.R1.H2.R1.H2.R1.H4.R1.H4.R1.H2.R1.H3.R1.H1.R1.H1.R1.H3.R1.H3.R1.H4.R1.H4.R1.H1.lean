import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s41532 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490079) (lf 11141382182) (lf 155653)) (node (lf 11342749829) (lf 1144008874291871788) (lf 11342749829) (lf 11342749829)) (node (lf 565315) (lf 1135001672419213340) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 950360685974847502) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 3539279) (lf 129753513033766) (lf 110511187370117)) (node (lf 59926672416811) (lf 1144037463741677664) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 9371810767442782191646) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590572) (lf 116011630624818) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 26939175837705) (lf 3506559) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941055115281) (lf 1116998268757737488) (lf 26941055115281) (lf 26941055115281)) (node (lf 974931) (lf 9371810775139363586092) (lf 974931) (lf 974931)) (node (lf 16980582645) (lf 6125057697579801018376) (lf 16980582645) (lf 16980582645))) (node (node (lf 6789122479188201341064) (lf 113262784528412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614182553) (lf 7822194189957278826520) (lf 136901614182553) (lf 136901614182553)) (node (lf 1810525) (lf 7822347340931912024140) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 7231970430594467725324) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1089541) (lf 3359023) (lf 1062946279820984368) (lf 1089541)) (node (lf 57727112241189) (lf 1135014321366990912) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 1144024264971190300) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1062965520469164052) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3490145) (lf 11811569712) (lf 13624254603)) (node (lf 59927477723149) (lf 1008889885857349648) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611405) (lf 9298113863140357341214) (lf 15906611405) (lf 15906611405)) (node (lf 9298226494919463764140) (lf 1062965523153518652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46731190509587) (lf 109964249595920) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416491669) (lf 1008919572671741968) (lf 12416491669) (lf 12416491669)) (node (lf 2023623) (lf 8265096202707324796972) (lf 2023623) (lf 2023623)) (node (lf 2040055) (lf 134149546344456) (lf 2040055) (lf 2040055))) (node (node (lf 1269907) (lf 774706000279396382) (lf 1269907) (lf 1269907)) (node (lf 1423205656265465900) (lf 9298059816646293913624) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 16980353229) (lf 9150593983432754987092) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 828750301896310798) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 12617777212) (lf 11074117765)) (node (lf 97318121824421) (lf 1117004868713644108) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 1117015860944044060) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004648) (lf 116009482993700) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 81000834017446539126980612) (lf 3260781) (lf 103366441533496) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 756691601501437968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214409) (lf 9371720700947792756776) (lf 13893214409) (lf 13893214409)) (node (lf 16040960177) (lf 1062977070374420584) (lf 16040960177) (lf 16040960177))) (node (node (lf 954846693886673028) (lf 89620398440472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819161239) (lf 774702701744455704) (lf 12819161239) (lf 12819161239)) (node (lf 14564368585) (lf 9371846814931498893376) (lf 14564368585) (lf 14564368585)) (node (lf 1121531563521802424) (lf 87970325872652) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86441664369572064459407374) (lf 1116979577060089886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 9371954879332323426328) (lf 8523341855) (lf 8523341855)) (node (lf 15101272225) (lf 950356287525617672) (lf 15101272225) (lf 15101272225)) (node (lf 3195149) (lf 828750302298963988) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 8707628904894762926116) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 1117009263874179139) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490495625) (lf 7084324430306089467934) (lf 13490495625) (lf 13490495625)) (node (lf 8255283307) (lf 1062965521677123622) (lf 8255283307) (lf 8255283307))) (node (node (lf 2080497675) (lf 3473785) (lf 129757942218856) (lf 2080497675)) (node (lf 7449436175) (lf 1134999473395925008) (lf 7449436175) (lf 7449436175)) (node (lf 1744981) (lf 8265096200508301541416) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 720654014831771656) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1253401) (lf 1134990677303123992) (lf 1253401) (lf 1253401)) (node (lf 1515689) (lf 7822131139562495524888) (lf 1515689) (lf 1515689)) (node (lf 1007643) (lf 9150593972437638709312) (lf 1007643) (lf 1007643)) (node (lf 2089211) (lf 6494019602851450667020) (lf 2089211) (lf 2089211))) (node (node (lf 1008911880453079192) (lf 1116999921246863400) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1441187619047702584) (lf 864783491727163420) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 950350790235832332) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 792723705108496420) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 846770199171924010) (lf 1106053)) (node (lf 125905692565637) (lf 918841539252813888) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 927847081589604380) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1071979316391034894) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 3473749) (lf 9002803834970951778346) (lf 900812293645844612)) (node (lf 33538124898317) (lf 1135043458626453624) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551661581) (lf 9298059819944828796958) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 1728562) (lf 15906726093) (lf 15906726093))) (node (node (lf 1225005488064806924) (lf 107212584452112) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 106114751766697) (lf 954873077803057168) (lf 106114751766697) (lf 106114751766697)) (node (lf 581655) (lf 8265042159511796252716) (lf 581655) (lf 581655)) (node (lf 16980549861) (lf 6494001586253917896712) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576584) (lf 123156241842204) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466222497946) (lf 9371720692151699734552) (lf 104466222497946) (lf 104466222497946)) (node (lf 6510321693) (lf 9298113888429124780108) (lf 6510321693) (lf 6510321693)) (node (lf 1139544861982818492) (lf 104463000387596) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 103364830920754) (lf 4630585349)) (node (lf 57728185999399) (lf 918844288233209928) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 1117004865827602460) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 116010289201200) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3195235) (lf 9002857881465015205936) (lf 11476885643)) (node (lf 130304007577771) (lf 86863432089616) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 9371954882630858309662) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 14161510460) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182728842672787832836) (lf 116553869975568) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443220133) (lf 1008922871206674448) (lf 16443220133) (lf 16443220133)) (node (lf 1777753) (lf 9150593961442522431532) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 8781289767206029213708) (lf 2089207) (lf 2089207))) (node (node (lf 33537050976269) (lf 864780749256523806) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 9298077831044803428376) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 9372062998708729348180) (lf 778271) (lf 778271)) (node (lf 3285391) (lf 738668407570071566) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 1062977066146562152) (lf 13221798021)) (node (lf 101716705222823) (lf 1144026463994478627) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259987013) (lf 1144050653250650140) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757233557544) (lf 950367284521107492) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 112711552835717) (lf 3285391) (lf 129754720993336) (lf 112711552835717)) (node (lf 3288686607) (lf 918821190502694928) (lf 3288686607) (lf 3288686607)) (node (lf 1695945) (lf 7822284270745919422504) (lf 1695945) (lf 1695945)) (node (lf 1941737) (lf 15571083368) (lf 1941737) (lf 1941737))) (node (node (lf 1677910023) (lf 878288798956634136) (lf 1677910023) (lf 1677910023)) (node (lf 135252682408086) (lf 927825091356753944) (lf 135252682408086) (lf 135252682408086)) (node (lf 15101272217) (lf 9150503900445091135552) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 1044923083876270092) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1134993975838007326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 756691601501437980) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 950363984107126792) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 10738630676) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133315338245) (lf 3490121) (lf 8707655926492527198244) (lf 40133315338245)) (node (lf 8560118005452542083208) (lf 1135023662652096579) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 7822194193255813709854) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 14161362986) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301854223) (lf 3375485) (lf 5301854223) (lf 5301854223)) (node (lf 11142112670088564097038) (lf 918828887084204048) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 102762974726248130400632852) (lf 9150593959243499175976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936103172250681444) (lf 738678308946083848) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330573011789929414664) (lf 107212987154460) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 9371657641756916432920) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 9372062987713613070400) (lf 1810635) (lf 1810635)) (node (lf 68727732084797) (lf 8707628891700623392780) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 352291) (lf 1144006672785104936) (lf 352291) (lf 352291)) (node (lf 106115691389105) (lf 954855485616750620) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925283) (lf 950362884863918092) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 1044925284241702948) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1098971778305130538) (lf 1138823)) (node (lf 11342766215) (lf 954870336271843392) (lf 11342766215) (lf 11342766215)) (node (lf 55530505183301) (lf 1135012667535654940) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 950349691261059092) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3424599) (lf 7231970447087142141994) (lf 1138699)) (node (lf 26941055082509) (lf 1144052856904466556) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153036) (lf 9150503881753393463326) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906676941) (lf 1044951124375568440) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 107212987154448) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944616) (lf 1144024264971190288) (lf 105564995944616) (lf 105564995944616)) (node (lf 1827033) (lf 8265060173910305767468) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 8560081958509419560968) (lf 2023543) (lf 2023543))) (node (node (lf 1946378259) (lf 136352529055772) (lf 1946378259) (lf 1946378259)) (node (lf 137451571331226) (lf 7822284261949826400280) (lf 137451571331226) (lf 137451571331226)) (node (lf 8389369933) (lf 9298276018015710412876) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544365527102) (lf 9003074034455920082956) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 1044936279357980728) (lf 2483200005)) (node (lf 57727649128485) (lf 1117002671837872200) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 1008919572671741980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 116011094507580) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 3178857) (lf 107763951239216) (lf 24740957888523)) (node (lf 130303739125901) (lf 109955994845200) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339945998) (lf 7084324435803647606824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17114718443) (lf 12751364158) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182981046451145187332) (lf 123156241842192) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 134153036562596) (lf 1117015860944044048) (lf 134153036562596) (lf 134153036562596)) (node (lf 5973385241) (lf 9372062976718496792620) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 6493920523659648335884) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020038606860) (lf 927848736225869854) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 9298086838244058185752) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 9372081019704308629600) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 101164599672846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 15973220462) (lf 9597689991)) (node (lf 128105521160359) (lf 1008919579315667022) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101460469257547055112) (lf 7379454321087469649950) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638241449) (lf 1098994318561935396) (lf 15638241449) (lf 15638241449))) (node (node (lf 112161729912970) (lf 3277173) (lf 127555966140476) (lf 112161729912970)) (node (lf 7449485351) (lf 1134993975837704208) (lf 7449485351) (lf 7449485351)) (node (lf 1843405) (lf 9371810772940340330536) (lf 1843405) (lf 1843405)) (node (lf 130857723297968) (lf 15839518828) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10671562903) (lf 900827138058944536) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 1134990677302804504) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 8265069192104676802624) (lf 761931) (lf 761931)) (node (lf 8523833459) (lf 10738565132) (lf 8523833459) (lf 8523833459))) (node (node (lf 106113677910169) (lf 774711505823563816) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325151) (lf 918821190502694940) (lf 17114325151) (lf 17114325151)) (node (lf 876611) (lf 1071972718918615048) (lf 876611) (lf 876611)) (node (lf 3490065) (lf 8707655917696434176020) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926082057) (lf 3391821) (lf 8707709969688055742500) (lf 40134926082057)) (node (lf 11611234443) (lf 1144030862041055299) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 9371720695450234617886) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 950362887279837232) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394254614662) (lf 3473789) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567259275278) (lf 1116987273641295888) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 9003002018649834406084) (lf 9372080988917983051816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936103172250566740) (lf 87970057437192) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 101715631349911) (lf 94568939094044) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622809) (lf 7822176175558769311768) (lf 16711622809) (lf 16711622809)) (node (lf 1826971) (lf 9371864833728054919240) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 6936768482219049484300) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400995) (lf 864785690951942188) (lf 1400995) (lf 1400995)) (node (lf 106115288670369) (lf 1144006672784883740) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 1098994316951322636) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 765703206855852070) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597579) (lf 3244331) (lf 846773497706807344) (lf 1597579)) (node (lf 1384489) (lf 1116999922857476160) (lf 1384489) (lf 1384489)) (node (lf 55531042021381) (lf 954873077803057180) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369543845) (lf 950360686377500692) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3375457) (lf 107763548586026) (lf 2885804043)) (node (lf 59926672416781) (lf 774702701744422928) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980237) (lf 9150512888952648220702) (lf 13758980237) (lf 13758980237)) (node (lf 15906480301) (lf 14161477688) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 105557411520528) (lf 10403094675) (lf 10403094675)) (node (lf 1378164161560985618) (lf 1117004865827602448) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1728711) (lf 8265069181109560524844) (lf 1728711) (lf 1728711)) (node (lf 8523800679) (lf 104462731952136) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404098780955983101962) (lf 139651063988252) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 68723839311917) (lf 9371810764144247308312) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101305037) (lf 9298113889528636407886) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443547838) (lf 738678309348737038) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 882808891795603516) (lf 10000343173)) (node (lf 31339370061833) (lf 954875282128011340) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 1008922871206674460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 1310803) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42334217707533) (lf 3342697) (lf 134152230699056) (lf 42334217707533)) (node (lf 130303739076749) (lf 123151744991248) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 7822194198753371848744) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 1071972722945146948) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268876933) (lf 138546787147792) (lf 10268876933) (lf 10268876933)) (node (lf 1098981675520786580) (lf 1144050653250650128) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8120901705) (lf 7822320312737077985344) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543862660726840) (lf 738678309214519308) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960965571011592206) (lf 954870333990141982) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 9298113859841822457880) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 639585919447449608) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227913) (lf 738678309751390228) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 91270471270436) (lf 11208351879)) (node (lf 128104984289445) (lf 1008922871206674467) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512069) (lf 8264898036627138740254) (lf 13490512069) (lf 13490512069)) (node (lf 15638012073) (lf 116009617211430) (lf 15638012073) (lf 15638012073))) (node (node (lf 43431850270727) (lf 3375481) (lf 134153036005436) (lf 43431850270727)) (node (lf 4228210727) (lf 918826688060915728) (lf 4228210727) (lf 4228210727)) (node (lf 1745107) (lf 7822338313941447966760) (lf 1745107) (lf 1745107)) (node (lf 1126035163149394130) (lf 720652915320127496) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1237139) (lf 954870333587488792) (lf 1237139) (lf 1237139)) (node (lf 66524279021593) (lf 7084261376612771282968) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007699) (lf 8265096213702441074752) (lf 1007699) (lf 1007699)) (node (lf 16980599019) (lf 6936714439023520940044) (lf 16980599019) (lf 16980599019))) (node (node (lf 105563922088088) (lf 1008898686447255592) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738356260913) (lf 1116979577059786780) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 950337596096102412) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 9002893894868871446548) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92919001325703) (lf 3359055) (lf 129753378816036) (lf 92919001325703)) (node (lf 1417261) (lf 1117015860944044099) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 7822284265248361283614) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1098994319367241776) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 3383707) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477609) (lf 918839882200645648) (lf 4362477609) (lf 4362477609)) (node (lf 9003002017000365523092) (lf 7822284272944942678060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549875) (lf 1044923083607834632) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715094446217) (lf 109962102112284) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 9371702677753190219800) (lf 12416524441) (lf 12416524441)) (node (lf 2056395) (lf 9298113886230101524552) (lf 2056395) (lf 2056395)) (node (lf 139105067245805) (lf 96766418878476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88255274378863047984037892) (lf 1116987273641295907) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194305052832) (lf 927836086473162780) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258149) (lf 122606285078542) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 846768000148668454) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 792727003643379754) (lf 90119)) (node (lf 15369314469) (lf 1144021519279570988) (lf 15369314469) (lf 15369314469)) (node (lf 581699) (lf 1144008871808172060) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 950362884998135822) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261243017) (lf 3375445) (lf 6936768498711723900970) (lf 110512261243017)) (node (lf 33538124898341) (lf 1135043453861691427) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 7822320294045380313118) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429720636300764741676) (lf 127557509644338) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035244958226898321416) (lf 3539327) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416605713) (lf 1135012667535654928) (lf 35737416605713) (lf 35737416605713)) (node (lf 679959) (lf 7527172396562072010796) (lf 679959) (lf 679959)) (node (lf 16712114405) (lf 6493992579054663139336) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969714099905612644488) (lf 116559171977244) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819341483) (lf 8264916047727113371672) (lf 12819341483) (lf 12819341483)) (node (lf 6510321749) (lf 9150512914241415659596) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 8707709956493916209164) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 872488965) (lf 3457327) (lf 1098975076840013872) (lf 872488965)) (node (lf 31339370061863) (lf 1144019869408149568) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377215173) (lf 927853678659469340) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 1071972719723921428) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 3514795) (lf 101166881374256) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 1116976278524854288) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14832738445) (lf 9371900839435329765406) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 1071972722408276028) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 112155286855696) (lf 15944596496389) (lf 15944596496389)) (node (lf 16443187365) (lf 1117005965339246608) (lf 16443187365) (lf 16443187365)) (node (lf 1630359) (lf 9150539918246993887276) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 720654015100207116) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269899) (lf 774708756708950046) (lf 1269899) (lf 1269899)) (node (lf 1423205656064000028) (lf 9371846792941266337816) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 794719) (lf 9298167936022699835476) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 846764700405825550) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 1044939577892864062) (lf 13221601413)) (node (lf 101716168335525) (lf 1117004865827602499) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165191) (lf 1135030259721961500) (lf 13893165191) (lf 13893165191)) (node (lf 13282128667113555558440) (lf 950360687451242532) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 104465953177656) (lf 81000834017453136196747268)) (node (lf 8707709976289488437388) (lf 774706000279355408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101190349) (lf 7379562412976084877352) (lf 15101190349) (lf 15101190349)) (node (lf 1958121) (lf 1071984268823871592) (lf 1958121) (lf 1958121))) (node (node (lf 1237015) (lf 107212584484888) (lf 1237015) (lf 1237015)) (node (lf 16577454247) (lf 864774695634042904) (lf 16577454247) (lf 16577454247)) (node (lf 16711885013) (lf 7600977398250670227520) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 828750301762093068) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88521357615247) (lf 1116999920575774750) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581247) (lf 9298275989428408090648) (lf 1581247) (lf 1581247)) (node (lf 1013431976714764448) (lf 116007603945480) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244301) (lf 846764700808478740) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3408201) (lf 93469494558756) (lf 1122313)) (node (lf 6789194545579406164104) (lf 1117009268907638868) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 7379472335485979164702) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 1071972720931880998) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789794827) (lf 3506553) (lf 134156257230956) (lf 43432789794827)) (node (lf 7449600039) (lf 1144006672784883728) (lf 7449600039) (lf 7449600039)) (node (lf 64327135043605) (lf 9150539916047970631720) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 6936615357632695353352) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759301653) (lf 1135014318682636312) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515673) (lf 8264852997332330070040) (lf 1515673) (lf 1515673)) (node (lf 104576584825608356753915930) (lf 9298167925027583557696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 6789167508031340363788) (lf 2056435) (lf 2056435))) (node (node (lf 123158188531864) (lf 1134999473395925027) (lf 123158188531864) (lf 123158188531864)) (node (lf 1441187619047702576) (lf 900812289282998300) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 950356287794053132) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 828752502127525924) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 882798996190953514) (lf 1138821)) (node (lf 8412490009117514285188) (lf 927847087293972544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 954868679756480540) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1098994317085540366) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793297612932) (lf 3490133) (lf 96768432144426) (lf 7379454317793297612932)) (node (lf 59927477723179) (lf 1144050657881211000) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124504285601153092) (lf 9371846796239801221150) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726061) (lf 950362887816708152) (lf 15906726061) (lf 15906726061))) (node (node (lf 1225005488064806920) (lf 10938974224) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11879686313) (lf 1008916274136809488) (lf 11879686313) (lf 11879686313)) (node (lf 974871) (lf 9150485875051465343020) (lf 974871) (lf 974871)) (node (lf 16980549845) (lf 8560036922513145774088) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822190145161560200) (lf 123151745310748) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 137451705696426) (lf 7379562404179991855128) (lf 137451705696426) (lf 137451705696426)) (node (lf 6241820749) (lf 9371900864724097204300) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 8707745985290935238668) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 127554087092274) (lf 1409392645)) (node (lf 57727112241161) (lf 927851487487967304) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 1135019264605519900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 122607358967856) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3260771) (lf 103365904662576) (lf 13624500363)) (node (lf 103915460059301) (lf 92361661317136) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556239) (lf 9298275992726942973982) (lf 61028197556239) (lf 61028197556239)) (node (lf 8523735143) (lf 12617244732) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981046451145187346) (lf 116559171977232) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443220117) (lf 1117009263874179088) (lf 16443220117) (lf 16443220117)) (node (lf 6510288981) (lf 9298167914032467279916) (lf 6510288981) (lf 6510288981)) (node (lf 2023655) (lf 78074720927756) (lf 2023655) (lf 2023655))) (node (node (lf 10478020865789331144716) (lf 878307491057238046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548461) (lf 9371864807339775852568) (lf 1548461) (lf 1548461)) (node (lf 1843423) (lf 9372081013107238862932) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 90169483231246) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3473729) (lf 1099005863165591656) (lf 1105927)) (node (lf 97318121824393) (lf 1144026463994478659) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 1144052852273938460) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016103) (lf 1044951123033391140) (lf 16712016103) (lf 16712016103))) (node (node (lf 94567463469188) (lf 3482023) (lf 104466221613116) (lf 94567463469188)) (node (lf 7449485355) (lf 954849988058529808) (lf 7449485355) (lf 7449485355)) (node (lf 1843407) (lf 8265006128515753967656) (lf 1843407) (lf 1843407)) (node (lf 15906709681) (lf 1071986467847127148) (lf 15906709681) (lf 15906709681))) (node (node (lf 2080563219) (lf 878294296514854936) (lf 2080563219) (lf 2080563219)) (node (lf 135252279607446) (lf 954846689523630104) (lf 135252279607446) (lf 135252279607446)) (node (lf 16711885001) (lf 9298077853035035983936) (lf 16711885001) (lf 16711885001)) (node (lf 8523849851) (lf 1062937482385784844) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104910) (lf 1135014319085289502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 774706000279355420) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 950367282642059272) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 6494019607249497178132) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666230281) (lf 3539273) (lf 96768029491236) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 1135023667417153620) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 8264916051025648255006) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 14966669354) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955787) (lf 3391869) (lf 113810124955787) (lf 113810124955787)) (node (lf 11142328850567661961254) (lf 927836086473162768) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 134704738771141) (lf 9298167911833444024360) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936103172250681428) (lf 747685508200841224) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10330573028832560988180) (lf 92361661374492) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16711688377) (lf 6346436649659320827928) (lf 16711688377) (lf 16711688377)) (node (lf 2056413) (lf 9372081002112122585152) (lf 2056413) (lf 2056413)) (node (lf 68727732019261) (lf 9002776796880513089548) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 417827) (lf 1144021519011135528) (lf 417827) (lf 417827)) (node (lf 106115691323553) (lf 1008898681950502940) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990851) (lf 950367282910494732) (lf 1990851) (lf 1990851)) (node (lf 3293467) (lf 1062939682751217700) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 11409817642) (lf 1204359)) (node (lf 15503532199) (lf 1008911880586788928) (lf 15503532199) (lf 15503532199)) (node (lf 55531042054213) (lf 1144019866924613660) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 950350790772703252) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3359067) (lf 8707709972986590625834) (lf 1006739467)) (node (lf 59926672416805) (lf 83564762955792) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 9298077834343338311710) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 1062965522885083192) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 92369915805712) (lf 3422724115) (lf 3422724115)) (node (lf 168228701880338) (lf 927853678659469328) (lf 168228701880338) (lf 168228701880338)) (node (lf 1777863) (lf 9150503889449974857772) (lf 1777863) (lf 1777863)) (node (lf 8523817079) (lf 96766150443016) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946378251) (lf 138546787147804) (lf 1946378251) (lf 1946378251)) (node (lf 137451705548954) (lf 8265006119719660945432) (lf 137451705548954) (lf 137451705548954)) (node (lf 6241755165) (lf 9372062994310682837068) (lf 6241755165) (lf 6241755165)) (node (lf 14093884494345342271550) (lf 129751768203276) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 1062950677867495480) (lf 4630683653)) (node (lf 31338833158153) (lf 1135017070347386952) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1117005965339246620) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 127557510103144) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 3211625) (lf 127555160834096) (lf 15944059559941)) (node (lf 97318390243469) (lf 112155286536208) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879339913230) (lf 7379472340983537303592) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 14161526846) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876947) (lf 123151745310736) (lf 10268876947) (lf 10268876947)) (node (lf 134153036562580) (lf 1135030259721961488) (lf 134153036562580) (lf 134153036562580)) (node (lf 6510288969) (lf 9372080991117006307372) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 6936642381429482881036) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998020038557708) (lf 954849988058570782) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16980123837) (lf 9371873814539030609944) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 9372081032898448162936) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 103363622961166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 16375873652) (lf 10134560903)) (node (lf 128104447402121) (lf 1117005970372755534) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527523827993837576) (lf 7527028273677414498334) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835899561) (lf 14161313828) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828891447050372) (lf 3309941) (lf 9003074060844199149628) (lf 918828891447050372)) (node (lf 4228259855) (lf 1144001175226662928) (lf 4228259855) (lf 4228259855)) (node (lf 1843401) (lf 7822320299542938452008) (lf 1843401) (lf 1843401)) (node (lf 8255348851) (lf 1099009165123027054) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893319) (lf 918817891967852568) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 1143997876691763224) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 9150512907644345892928) (lf 1007709) (lf 1007709)) (node (lf 8523833451) (lf 6272631652368769122316) (lf 8523833451) (lf 8523833451))) (node (node (lf 123705863954585) (lf 864783498371137576) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 927828389891653660) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1098994316682887176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 96766955749396) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79790579942186610048679940) (lf 3440973) (lf 103365099356196) (lf 79790579942186610048679940)) (node (lf 15772000427) (lf 1144030866671910996) (lf 15772000427) (lf 15772000427)) (node (lf 99740291179273090748661770) (lf 7379562407478526738462) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 950367285326413872) (lf 16846250155) (lf 16846250155))) (node (node (lf 113259295359110) (lf 3506557) (lf 113259295359110) (lf 113259295359110)) (node (lf 1450033) (lf 1135001672419213328) (lf 1450033) (lf 1450033)) (node (lf 8117540287063797563540) (lf 7379562415175108132908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028083) (lf 828750301493657608) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715094462601) (lf 107213926793244) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526441) (lf 8264898033328603856920) (lf 12953526441) (lf 12953526441)) (node (lf 1728715) (lf 9150512912042392404040) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 7231916387398939181068) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 878307491996762156) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 864785690750451740) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315726437) (lf 9395920908) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 792724804620124198) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 855780696961564720) (lf 1335443)) (node (lf 26940786663461) (lf 1135012667535654947) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 1008916274136809500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 950362885400789012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3408225) (lf 127554758180906) (lf 9597722763)) (node (lf 33538124849165) (lf 864774695634010128) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738501) (lf 9298086841542593069086) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590605) (lf 950363987596787772) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 945840594210685075) (lf 105564055535632) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12685090981) (lf 1135019264605519888) (lf 12685090981) (lf 12685090981)) (node (lf 2023635) (lf 9150512896649229615148) (lf 2023635) (lf 2023635)) (node (lf 16712130803) (lf 107761266884616) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671579283) (lf 756691601501478942) (lf 10671579283) (lf 10671579283)) (node (lf 68723839311901) (lf 7822320290746845429784) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980386013) (lf 9298167932724164952142) (lf 16980386013) (lf 16980386013)) (node (lf 1148555359906676926) (lf 747685508603494414) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 1044938478381236284) (lf 11074084997)) (node (lf 57728186064937) (lf 954875284275494988) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893181639) (lf 1117009263874179100) (lf 13893181639) (lf 13893181639)) (node (lf 66527500754985) (lf 1728672) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42334217805837) (lf 3178861) (lf 846777889042399282) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 136347495137296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 8264916056523206393896) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696983758) (lf 1098994320709419076) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117108257235077) (lf 138551552344080) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819308711) (lf 1144052852273938448) (lf 12819308711) (lf 12819308711)) (node (lf 5973286937) (lf 8265042170506912530496) (lf 5973286937) (lf 5973286937)) (node (lf 13872496542763149099064) (lf 747685508469276684) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777399830) (lf 1008895937332641822) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 9371900836136794882072) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818524) (lf 950337595827666952) (lf 193520556818524) (lf 193520556818524)) (node (lf 3293449) (lf 747685509006147604) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 6494019616045590200356) (lf 13355835527)) (node (lf 101716168319113) (lf 1008922871206674499) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512009) (lf 9150341752166807830558) (lf 13490512009) (lf 13490512009)) (node (lf 9150634525732254580904) (lf 950360687585460262) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080514063) (lf 3408249) (lf 127556100358206) (lf 2080514063)) (node (lf 2886000655) (lf 954855485616750608) (lf 2886000655) (lf 2886000655)) (node (lf 1728707) (lf 9150503887250951602216) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 6493884492663606050824) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 1008913529116033048) (lf 10671546503) (lf 10671546503)) (node (lf 1405189058732695592) (lf 7379409281792660979736) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 679963) (lf 9150539929242110165056) (lf 679963) (lf 679963)) (node (lf 2072827) (lf 8707601870102859120652) (lf 2072827) (lf 2072827))) (node (node (lf 123156108132504) (lf 1008913530189774888) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738356228145) (lf 1134993975837704220) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876163) (lf 950340894631034892) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 129752305074196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110511187370119) (lf 3408207) (lf 8560081975002093977638) (lf 110511187370119)) (node (lf 26941055131685) (lf 1117015865977405536) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 8265006123018195828766) (lf 15772278987) (lf 15772278987)) (node (lf 68726792478765) (lf 14161412144) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9346855575561) (lf 3408255) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 927847081589604368) (lf 3288670225) (lf 3288670225)) (node (lf 729159) (lf 8265006130714777223212) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 1062937482117349384) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715631349897) (lf 109964249595932) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 7084324427007554584600) (lf 16711622825) (lf 16711622825)) (node (lf 1663131) (lf 9298167929425630068808) (lf 1663131) (lf 1663131)) (node (lf 139104664527069) (lf 9395650572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10773348923200854310916) (lf 1116987273641484332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 869299194036617376) (lf 954857684640038940) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852630117) (lf 950349690858405902) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 1044926383753330726) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 93469226188842) (lf 155655)) (node (lf 11611185285) (lf 900827140743299136) (lf 11611185285) (lf 11611185285)) (node (lf 614467) (lf 900825483422728220) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 950367283044712462) (lf 6778560549) (lf 6778560549))) (node (node (lf 756688309476966532) (lf 3391829) (lf 7231916403891613597738) (lf 756688309476966532)) (node (lf 24741897609229) (lf 1135043456478969976) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 8265042151815214858270) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944442740780) (lf 129756532932658) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1224988445433233416) (lf 113262784528419) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737416572945) (lf 1144019866924613648) (lf 35737416572945) (lf 35737416572945)) (node (lf 778263) (lf 7600959372857044434988) (lf 778263) (lf 778263)) (node (lf 16712114389) (lf 8560027915313891016712) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822190145161576596) (lf 116561319460892) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819194011) (lf 9150359763266782461976) (lf 12819194011) (lf 12819194011)) (node (lf 6510321741) (lf 8265096220299510841420) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 9002857861673805905932) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 11812470832) (lf 1409359877)) (node (lf 26940786663433) (lf 1144021520621748288) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377247941) (lf 954875276826345500) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 1098994317488193556) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3539297) (lf 7231970450385677025328) (lf 11476787339)) (node (lf 97318390292645) (lf 1134990677302771728) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480269) (lf 9150593953745941037086) (lf 15906480269) (lf 15906480269)) (node (lf 69826438324303) (lf 1098994320172548156) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 112163272884240) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443187349) (lf 1135020364117164048) (lf 16443187349) (lf 16443187349)) (node (lf 2023575) (lf 9298113870836938735660) (lf 2023575) (lf 2023575)) (node (lf 2023667) (lf 6493893502061884063756) (lf 2023667) (lf 2023667))) (node (node (lf 15944730714125) (lf 774706001822973982) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581245) (lf 7822338305145354944536) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 9371954912317672259668) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 1071944681774759950) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 12751994942) (lf 11074183301)) (node (lf 92919941079177) (lf 1117004870861127756) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 1144037459110920220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 950362886474530852) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017453136398098436) (lf 3342701) (lf 107764488110136) (lf 81000834017453136398098436)) (node (lf 3288686631) (lf 864777994168942608) (lf 3288686631) (lf 3288686631)) (node (lf 1695949) (lf 7527136365566029725736) (lf 1695949) (lf 1695949)) (node (lf 16040927409) (lf 1099005866588143720) (lf 16040927409) (lf 16040927409))) (node (node (lf 1677910035) (lf 711652306357305368) (lf 1677910035) (lf 1677910035)) (node (lf 104465954029718) (lf 900803493189877784) (lf 104465954029718) (lf 104465954029718)) (node (lf 14564368537) (lf 7822338327135587500096) (lf 14564368537) (lf 14564368537)) (node (lf 1121531562716496056) (lf 846764700271607820) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 105014166282383) (lf 1134993975837745182) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 9372062965723380514840) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 950360685572194312) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 882793497827508244) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133315338247) (lf 3424585) (lf 6936768495413189017636) (lf 40133315338247)) (node (lf 8560118009301034123428) (lf 1135023662652096547) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270217) (lf 7527046288075924013086) (lf 14564270217) (lf 14564270217)) (node (lf 7315742763) (lf 1098994318696153126) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080497671) (lf 3187075) (lf 2080497671) (lf 2080497671)) (node (lf 7449403407) (lf 864785690750451728) (lf 7449403407) (lf 7449403407)) (node (lf 102762974726248130400632900) (lf 9298113868637915480104) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306045013) (lf 78074452492296) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 31337759285257) (lf 1144003925751349272) (lf 31337759285257) (lf 31337759285257)) (node (lf 2039993) (lf 9150296712871999160344) (lf 2039993) (lf 2039993)) (node (lf 1827037) (lf 9371954901322555981888) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 6936741460621285212172) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 1134999473396146216) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 918826688060915740) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 950360685840629772) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 846766900637040676) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1044928582776586282) (lf 1335429)) (node (lf 1368103) (lf 927848738507571264) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1008911876090232860) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 14161133582) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294652502150) (lf 3539285) (lf 8707691958588081111082) (lf 900812294652502150)) (node (lf 59926403964941) (lf 1144052852273938467) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249052438445024641036) (lf 7822338308443889827870) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127639757) (lf 950363987328352312) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225005488064790536) (lf 4496523280) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12953460909) (lf 1117002666804314128) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038938879508502) (lf 9298059827641410191404) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 91268592222216) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 123158389325852) (lf 1269787) (lf 1269787)) (node (lf 137451705696410) (lf 7527136356769936703512) (lf 137451705696410) (lf 137451705696410)) (node (lf 8389369941) (lf 9150593979034708475980) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529118) (lf 107761535320076) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 1310770) (lf 2483134469)) (node (lf 31339370061861) (lf 954873085252239432) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 1144026463994478620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 116010826072120) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3309923) (lf 104465416306736) (lf 1155085)) (node (lf 95119232770189) (lf 94560953008144) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879339946054) (lf 9372062969021915398174) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523735119) (lf 14966816828) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182981044251920580612) (lf 116553870237712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443023509) (lf 1135023662652096528) (lf 16443023509) (lf 16443023509)) (node (lf 5973385289) (lf 9371954890327439704108) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 720657313635139596) (lf 2039929) (lf 2039929))) (node (node (lf 10478164980977407000588) (lf 900827138461597726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2072765) (lf 7822347312344609701912) (lf 2072765) (lf 2072765)) (node (lf 1827023) (lf 9298276029010826690656) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 91268994875406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 15570567272) (lf 1006706695)) (node (lf 128104984289447) (lf 1144026468625399884) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 6346436652957855711262) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 1062965521542905892) (lf 15638257833) (lf 15638257833))) (node (node (lf 112159649513604) (lf 3178869) (lf 8707746011679214305340) (lf 112159649513604)) (node (lf 4228259879) (lf 1008893184392282128) (lf 4228259879) (lf 4228259879)) (node (lf 15101173961) (lf 9150449844055423057960) (lf 15101173961) (lf 15101173961)) (node (lf 1941681) (lf 1099008065611399276) (lf 1941681) (lf 1941681))) (node (node (lf 2080563207) (lf 774708756306296856) (lf 2080563207) (lf 2080563207)) (node (lf 1107989974287171734) (lf 1008889885857382424) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564270233) (lf 9371864829330008408128) (lf 14564270233) (lf 14564270233)) (node (lf 8389615731) (lf 1071944681640542220) (lf 8389615731) (lf 8389615731))) (node (node (lf 8191210140627843072142) (lf 1144003926154002462) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564831) (lf 864777994168942620) (lf 1564831) (lf 1564831)) (node (lf 942183) (lf 1044951121154342920) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 6936741465019331723284) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 8707691955289546227748) (lf 40133852274697)) (node (lf 1400875) (lf 1144030862041055267) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 9150359766565317345310) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 116010288300080) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955783) (lf 3416479) (lf 113810124955783) (lf 113810124955783)) (node (lf 11142328850567661961230) (lf 954857684640038928) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 121510330671253) (lf 9371954888128416448552) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724918087124272316500) (lf 765699906710355976) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330573028832560988168) (lf 92369915805724) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416524441) (lf 7084306412609045069848) (lf 12416524441) (lf 12416524441)) (node (lf 1810587) (lf 7822338331533634011208) (lf 1810587) (lf 1810587)) (node (lf 68727329366077) (lf 93467883945996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1351843) (lf 864785690750451747) (lf 1351843) (lf 1351843)) (node (lf 106115557171377) (lf 1116985074618007580) (lf 106115557171377) (lf 106115557171377)) (node (lf 1597603) (lf 1044951121422778380) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 1098968479770247204) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 96767761072176) (lf 1597575)) (node (lf 15503515783) (lf 1008913531800387648) (lf 15503515783) (lf 15503515783)) (node (lf 46734143692805) (lf 918844280247222300) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547845) (lf 950356288330924052) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812045835) (lf 3391835) (lf 9002857878166480322602) (lf 1812045835)) (node (lf 33538393350157) (lf 711652306021711888) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124504285601103884) (lf 9371864810638310735902) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16980484301) (lf 1071972722139840568) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 107213658325008) (lf 1812127763) (lf 1812127763)) (node (lf 168232929878050) (lf 954875276826345488) (lf 168232929878050) (lf 168232929878050)) (node (lf 2023641) (lf 9298077842039919706156) (lf 2023641) (lf 2023641)) (node (lf 8121147495) (lf 101164197019656) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595987) (lf 138551552344092) (lf 2080595987) (lf 2080595987)) (node (lf 1548349) (lf 9150449835259330035736) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 9372081008709192351820) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 134149814779916) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3326259) (lf 1098979474886524984) (lf 4630814725)) (node (lf 57728185999397) (lf 1144024269602144328) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 1135020364117164060) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 127558315409512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3228009) (lf 9003074054247129382960) (lf 24740957921293)) (node (lf 130304007577765) (lf 113254932381712) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 7527046293573482151976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 1044951125180874820) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235091) (lf 123158389325840) (lf 117108257235091) (lf 117108257235091)) (node (lf 134152767963284) (lf 1144037459110920208) (lf 134152767963284) (lf 134152767963284)) (node (lf 8120967257) (lf 7527172407557188288576) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164280) (lf 8707529812508821061644) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302559) (lf 954852741804097566) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 8265096191712208519192) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348696) (lf 950336496316022792) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178761) (lf 107761669537806) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 6494001601647080685604) (lf 11208302727)) (node (lf 101716705222821) (lf 1135020368882270286) (lf 101716705222821) (lf 101716705222821)) (node (lf 12101532535098123534344) (lf 7600815249972386922526) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16712016073) (lf 14966620196) (lf 16712016073) (lf 16712016073))) (node (node (lf 112161729912964) (lf 3342709) (lf 129754989428796) (lf 112161729912964)) (node (lf 7449600049) (lf 774711497837576208) (lf 7449600049) (lf 7449600049)) (node (lf 123159128408264) (lf 8265042157312772997160) (lf 123159128408264) (lf 123159128408264)) (node (lf 7852679219) (lf 16376291444) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253527) (lf 918841536568459288) (lf 1253527) (lf 1253527)) (node (lf 66524816023593) (lf 6198817661073102192664) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 9298086860234290741312) (lf 761883) (lf 761883)) (node (lf 17114833147) (lf 6493992581253686394892) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454623) (lf 900827139132686376) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 954849988058529820) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 14161084424) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 8707709960891962720276) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605864921497911300) (lf 3457357) (lf 104464611000356) (lf 79791760605864921497911300)) (node (lf 15771984011) (lf 1117015860944044067) (lf 15771984011) (lf 15771984011)) (node (lf 13893214411) (lf 7527136360068471586846) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 1062965522348212272) (lf 15772246187) (lf 15772246187))) (node (node (lf 113260302033034) (lf 3539325) (lf 113260302033034) (lf 113260302033034)) (node (lf 4362477613) (lf 1144008871808172048) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406036) (lf 7527136367765052981292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114419) (lf 846764700003172360) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520954912905) (lf 105564055535644) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 9150341748868272947224) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 8265096218100487585864) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 8707655913298387664908) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10773096719422698307588) (lf 918841537910636588) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 869299194305118384) (lf 900814488306286620) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 14161117196) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 91270202933286) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 882802294725836848) (lf 1597587)) (node (lf 31338833174565) (lf 1135012670153392192) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 1117002666804314140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 950367283447365652) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3440993) (lf 129753781469226) (lf 10403029131)) (node (lf 59927477723173) (lf 918817891967762448) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480325) (lf 8265096195010743402526) (lf 15906480325) (lf 15906480325)) (node (lf 130307497500845) (lf 950367286131720252) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 105557613084688) (lf 1220629) (lf 1220629)) (node (lf 12685090965) (lf 1144026463994478608) (lf 12685090965) (lf 12685090965)) (node (lf 1728663) (lf 9298086849239174463532) (lf 1728663) (lf 1728663)) (node (lf 17114800375) (lf 127552476479496) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579275) (lf 756694358199435294) (lf 10671579275) (lf 10671579275)) (node (lf 68723570745373) (lf 8265042148516679974936) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832804045) (lf 9298276019115222040654) (lf 14832804045) (lf 14832804045)) (node (lf 1148553160883421374) (lf 765699907113009166) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 1062952876890751036) (lf 13221568645)) (node (lf 57727649128457) (lf 1008918479804039244) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 1135023662652096540) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 1826976) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80999653353768227677749252) (lf 3195245) (lf 855787287454646322) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 138546786828304) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 9150359772062875484200) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960233) (lf 14161576004) (lf 16040960233) (lf 16040960233))) (node (node (lf 14295441557) (lf 139648916504592) (lf 14295441557) (lf 14295441557)) (node (lf 12416508055) (lf 711652306021744664) (lf 12416508055) (lf 12416508055)) (node (lf 8120901657) (lf 9150485886046581620800) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521933528) (lf 765699906978791436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399822) (lf 1008913529518686238) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 9150593950447406153752) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818520) (lf 950340894362599432) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326217) (lf 765699907515662356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 6789167521225479897124) (lf 11208417415)) (node (lf 128105521160357) (lf 1008922877850550356) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270277) (lf 9297915704756752678942) (lf 14564270277) (lf 14564270277)) (node (lf 1925227) (lf 950362886608748582) (lf 1925227) (lf 1925227))) (node (node (lf 43432789811215) (lf 3424633) (lf 127556503011396) (lf 43432789811215)) (node (lf 7449436199) (lf 1008898681950502928) (lf 7449436199) (lf 7449436199)) (node (lf 1990867) (lf 9298077839840896450600) (lf 1990867) (lf 1990867)) (node (lf 68727597867123) (lf 6936606350433440595976) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1302679) (lf 1116999920173121560) (lf 1302679) (lf 1302679)) (node (lf 1405189058262794264) (lf 7526983234382605828120) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1007691) (lf 9298113881832055013440) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 90169349013516) (lf 17114816755) (lf 17114816755))) (node (node (lf 1008911880453079192) (lf 1116985074618007587) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222010417) (lf 1144001175226662940) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876131) (lf 116009215295500) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 747687708834709540) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110512261111943) (lf 3440975) (lf 103365233573926) (lf 110512261111943)) (node (lf 33538393350187) (lf 1135030264486920288) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893197963) (lf 9150449838557864919070) (lf 13893197963) (lf 13893197963)) (node (lf 68726792233005) (lf 116010825220146) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854093) (lf 3441023) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477585) (lf 954868679756480528) (lf 4362477585) (lf 4362477585)) (node (lf 974937) (lf 9150449846254446313516) (lf 974937) (lf 974937)) (node (lf 139104933028069) (lf 1098966279136378888) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119309428072601) (lf 112155286593564) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711622809) (lf 7379472332187444281368) (lf 16711622809) (lf 16711622809)) (node (lf 2056347) (lf 9372062992111659581512) (lf 2056347) (lf 2056347)) (node (lf 139104664527037) (lf 8707691942095406694412) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11611218085) (lf 1135001675037114412) (lf 11611218085) (lf 11611218085)) (node (lf 869298094524989600) (lf 1008900880973791260) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315693637) (lf 950350790370050062) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 1062940782262845478) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 828755800662409258) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 918839888039215168) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 918839882200645660) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1071972719321268238) (lf 15906709733) (lf 15906709733))) (node (node (lf 900803497552822404) (lf 3424597) (lf 8707655929791062081578) (lf 900803497552822404)) (node (lf 59926403964965) (lf 1135043453861691459) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 9150485867354883948574) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484331) (lf 134154579509298) (lf 16980484331) (lf 16980484331))) (node (node (lf 10035244958226898321416) (lf 89620398407696) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11215908654132547092496) (lf 918844280247222288) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 974919) (lf 7822320301741961707564) (lf 974919) (lf 974919)) (node (lf 139104664461525) (lf 90169080578056) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7969822186296669536392) (lf 123151745048604) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16845889707) (lf 9297933715856727310360) (lf 16845889707) (lf 16845889707)) (node (lf 8389402717) (lf 9150539935839179931724) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 103363488743436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 101165807632434) (lf 2483101701)) (node (lf 57727649128487) (lf 918844280247222307) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289221) (lf 1008918473160097820) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 14161182740) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3162467) (lf 8707709976285125509168) (lf 13624270987)) (node (lf 97318390292621) (lf 1143997876691730448) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 9298167906335885885470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735147) (lf 12617146428) (lf 8523735147) (lf 8523735147))) (node (node (lf 46731190509573) (lf 113262784528400) (lf 46731190509573) (lf 46731190509573)) (node (lf 12684927125) (lf 1144027563506122768) (lf 12684927125) (lf 12684927125)) (node (lf 9076798002143725928598) (lf 9371900847131911159852) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 6936615359831718608908) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537051025429) (lf 878296495940796446) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953559213) (lf 9150503878454858579992) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 9298276022413756923988) (lf 1040479) (lf 1040479)) (node (lf 3252619) (lf 10738581518) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13154648132) (lf 13221666949)) (node (lf 128104447402149) (lf 1135019269370642508) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 1135043453861691420) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 950363985986175012) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 112711552835723) (lf 3162479) (lf 127555697705016) (lf 112711552835723)) (node (lf 4228259883) (lf 900806791724777488) (lf 4228259883) (lf 4228259883)) (node (lf 15101190345) (lf 7600923341861002149928) (lf 15101190345) (lf 15101190345)) (node (lf 1958065) (lf 15570985064) (lf 1958065) (lf 1958065))) (node (node (lf 2080579607) (lf 711652308504789016) (lf 2080579607) (lf 2080579607)) (node (lf 135252682408102) (lf 918817891967795224) (lf 135252682408102) (lf 135252682408102)) (node (lf 16711950553) (lf 8265060184905422045248) (lf 16711950553) (lf 16711950553)) (node (lf 1121530463204868280) (lf 882793497290637324) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8191075032088930599054) (lf 1134996726899245086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 9372080980121890029592) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 950362884595482632) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 1044923084413141012) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666164743) (lf 3457353) (lf 8560081973902582349860) (lf 22541666164743)) (node (lf 8560081976655523119240) (lf 1135023665269669972) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15638012041) (lf 7600833264370896437278) (lf 15638012041) (lf 15638012041)) (node (lf 7449960523) (lf 14161330214) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789794823) (lf 3219847) (lf 43432789794823) (lf 43432789794823)) (node (lf 7449600015) (lf 900814488306286608) (lf 7449600015) (lf 7449600015)) (node (lf 102762089264516544363790356) (lf 9371900844932887904296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300565) (lf 720657313366704136) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330428896601853558792) (lf 1144021517937393688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526441) (lf 9297870665461944008728) (lf 12953526441) (lf 12953526441)) (node (lf 1810643) (lf 9298276011418640646208) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 7231889365801174908940) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1144006672784883747) (lf 319523) (lf 319523)) (node (lf 1441187618913452080) (lf 927833887449874460) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925315) (lf 846753701330124812) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 855774099891798052) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1062942981286101034) (lf 1597573)) (node (lf 10847144904496058220550) (lf 954868685058244672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 46734412161093) (lf 1116998268757737500) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 116009215361044) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294652502148) (lf 3359063) (lf 101166478721066) (lf 900812294652502148)) (node (lf 33538393350181) (lf 1144052852273938499) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 8265060166213724373022) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 950367285863284792) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 13086457872) (lf 1543675923) (lf 1543675923)) (node (lf 12953460905) (lf 1135017065582231568) (lf 12953460905) (lf 12953460905)) (node (lf 1777875) (lf 7822338316140471222316) (lf 1777875) (lf 1777875)) (node (lf 9298276040563618513108) (lf 93467615510536) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 2080612379) (lf 136350381572124) (lf 2080612379) (lf 2080612379)) (node (lf 1126004373065121946) (lf 7600923333064909127704) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6241820701) (lf 9371954907919625748556) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902398014) (lf 127552744914956) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 882806692772347960) (lf 4630618117)) (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 954876376337989660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 122607895838776) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 3342691) (lf 8707746005082144538672) (lf 15944059559947)) (node (lf 130303739125925) (lf 105557411463184) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423038629232654) (lf 9372080983420424912926) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13503584176538450182222) (lf 1044951124778221630) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10182981046450943836164) (lf 116561319460880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103366442385556) (lf 1144030862041055248) (lf 103366442385556) (lf 103366442385556)) (node (lf 8120901717) (lf 9298276000423524368428) (lf 8120901717) (lf 8120901717)) (node (lf 66528440295481) (lf 6272559594774731063308) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164998020038606868) (lf 918841536971112478) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 9150512885654113337368) (lf 16980091053) (lf 16980091053)) (node (lf 2089183) (lf 9372063005305799114848) (lf 2089183) (lf 2089183)) (node (lf 3326211) (lf 96766553096206) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 15839002732) (lf 2617319431)) (node (lf 101716168335497) (lf 954876383787122766) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532535098123534404) (lf 7084306415907579953182) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16712016101) (lf 1071972720797663268) (lf 16712016101) (lf 16712016101))) (node (node (lf 918828891447050372) (lf 3195253) (lf 107764756545596) (lf 918828891447050372)) (node (lf 3288653839) (lf 1116979577059786768) (lf 3288653839) (lf 3288653839)) (node (lf 1679561) (lf 9298023796645367906344) (lf 1679561) (lf 1679561)) (node (lf 1908913) (lf 15839420524) (lf 1908913) (lf 1908913))) (node (node (lf 10268893331) (lf 878307490654584856) (lf 10268893331) (lf 10268893331)) (node (lf 135252682260630) (lf 1116976278524887064) (lf 135252682260630) (lf 135252682260630)) (node (lf 16711884953) (lf 7822347334334842257472) (lf 16711884953) (lf 16711884953)) (node (lf 8389615723) (lf 1098966279404814348) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2089151) (lf 900806791724777500) (lf 2089151) (lf 2089151)) (node (lf 942187) (lf 1062965519663857672) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 6936768486617095995412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926016521) (lf 3375437) (lf 101166076067876) (lf 40134926016521)) (node (lf 10994736873683535806474) (lf 1144030864524427348) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7181279307) (lf 9297933719155262193694) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 950360688256548912) (lf 16040943819) (lf 16040943819))) (node (node (lf 86871016292486) (lf 3441021) (lf 86871016292486) (lf 86871016292486)) (node (lf 11142328850567661928462) (lf 1008900880973791248) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 134704470204565) (lf 9372062974519473537064) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798484) (lf 792721504474628104) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573028832560971784) (lf 107213658325020) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16711622825) (lf 7379454317788934766616) (lf 16711622825) (lf 16711622825)) (node (lf 2056415) (lf 9150503904843137646664) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347548) (lf 6789194529629104635916) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368227) (lf 864785697394393132) (lf 1368227) (lf 1368227)) (node (lf 106115557105825) (lf 1134999473395925020) (lf 106115557105825) (lf 106115557105825)) (node (lf 8929278100447367282850) (lf 1062965519932293132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 11007164452) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 828759099197292592) (lf 1204363)) (node (lf 1035920284480454790) (lf 1116998271643877440) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734412128261) (lf 927851479636181020) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 116008409251860) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3318163) (lf 103365502009386) (lf 2885787659)) (node (lf 59927477755949) (lf 756688302966505488) (lf 59927477755949) (lf 59927477755949)) (node (lf 13758980293) (lf 7822347315643144585246) (lf 13758980293) (lf 13758980293)) (node (lf 16980484269) (lf 1098994319904112696) (lf 16980484269) (lf 16980484269))) (node (node (lf 3422740499) (lf 107213926793232) (lf 3422740499) (lf 3422740499)) (node (lf 1378164161560985618) (lf 1008918473160097808) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777815) (lf 9371864818334892130348) (lf 1777815) (lf 1777815)) (node (lf 8523800691) (lf 103363220307976) (lf 8523800691) (lf 8523800691))) (node (node (lf 2080595979) (lf 139648916504604) (lf 2080595979) (lf 2080595979)) (node (lf 35738221912093) (lf 9298023787849274884120) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101305045) (lf 9150539936938691559502) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678942) (lf 81373390077966) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 12349341752) (lf 9463472261)) (node (lf 57727112224777) (lf 927853686511222860) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912811079) (lf 1144027563506122780) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 129756533358700) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3309929) (lf 129754184122416) (lf 42333143965709)) (node (lf 103915460010125) (lf 116553869918224) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714383) (lf 7600833269868454576168) (lf 16040714383) (lf 16040714383)) (node (lf 16040911055) (lf 1062965523690389572) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 136352529055760) (lf 14295408787) (lf 14295408787)) (node (lf 134153036398740) (lf 1135043453861691408) (lf 134153036398740) (lf 134153036398740)) (node (lf 6510288921) (lf 7600959383852160712768) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466033208) (lf 81373255860236) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696870935) (lf 954849988058832926) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 9150539907251877609496) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1004379691844468744) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211529) (lf 134149948997646) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 8560036937906308562980) (lf 13355786375)) (node (lf 97318121808009) (lf 1144027568137027662) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101532535098123517960) (lf 7822176178857304195102) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16712016041) (lf 950356289538883622) (lf 16712016041) (lf 16712016041))) (node (node (lf 1171471) (lf 3252619) (lf 130854501072956) (lf 1171471)) (node (lf 7449485327) (lf 864783491727163408) (lf 7449485327) (lf 7449485327)) (node (lf 696403) (lf 9298059825442386935848) (lf 696403) (lf 696403)) (node (lf 8255332403) (lf 5239505895649074839560) (lf 8255332403) (lf 8255332403))) (node (node (lf 10671546515) (lf 927848735823216664) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023577) (lf 6346391613663047041048) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 9371873836529263165504) (lf 680011) (lf 680011)) (node (lf 16980599027) (lf 6789140486433576091660) (lf 16980599027) (lf 16980599027))) (node (node (lf 123708011454617) (lf 927848736896958504) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356260921) (lf 1008893184392282140) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925349) (lf 14966390792) (lf 1925349) (lf 1925349)) (node (lf 3227925) (lf 103364025614356) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869319544422404) (lf 3490125) (lf 127554355527716) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 1117015863829921888) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 7600923336363444011038) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1071972721602969648) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113260302033030) (lf 3359103) (lf 113260302033030) (lf 113260302033030)) (node (lf 3288702993) (lf 900825483422728208) (lf 3288702993) (lf 3288702993)) (node (lf 9002984002601856041108) (lf 7600923344060025405484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 882793497022201864) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715631349909) (lf 107215269134364) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711688377) (lf 9297915701458217795608) (lf 16711688377) (lf 16711688377)) (node (lf 1728667) (lf 9150539933640156676168) (lf 1728667) (lf 1728667)) (node (lf 14020088509751603462204) (lf 9002803818478277361676) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10773348923201055662114) (lf 927848737165393964) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 869299194305118368) (lf 918828887084204060) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258181) (lf 950340894765252622) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 828753601639153702) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 1044931881311469616) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1135012667535679552) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 1135017065582231580) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1044951121959649300) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3473761) (lf 134151828045866) (lf 11476770955)) (node (lf 59926403915789) (lf 954846689523597328) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 9150539910550412492830) (lf 13758931085) (lf 13758931085)) (node (lf 139104127393965) (lf 1044951124644003900) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15944596496403) (lf 107215269134352) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443220153) (lf 954876376337989648) (lf 16443220153) (lf 16443220153)) (node (lf 1827015) (lf 9371873825534146887724) (lf 1827015) (lf 1827015)) (node (lf 16712130791) (lf 129751499767816) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302683) (lf 878294296917508126) (lf 1302683) (lf 1302683)) (node (lf 1423172670715166748) (lf 9150485864056349065240) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 16980353237) (lf 9372081009808703979598) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 792721504877281294) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3244349) (lf 1098981673909780540) (lf 10000375941)) (node (lf 57728185999369) (lf 1117004865827602467) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 1144030862041055260) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757368004680) (lf 950350791846445092) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 12616958002) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 139646432673808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 9297933724652820332584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958125) (lf 1062977069569114216) (lf 1958125) (lf 1958125))) (node (node (lf 14295408773) (lf 139651063988240) (lf 14295408773) (lf 14295408773)) (node (lf 16577405095) (lf 756688302966538264) (lf 16577405095) (lf 16577405095)) (node (lf 15101272277) (lf 9298059838636526469184) (lf 15101272277) (lf 15101272277)) (node (lf 1121531563521933496) (lf 792721504743063564) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613777367054) (lf 1116979577059827742) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 9298167903037351002136) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304993) (lf 950349690455752712) (lf 15101304993) (lf 15101304993)) (node (lf 3178765) (lf 792721505279934484) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 6936741473815424745508) (lf 13356032135)) (node (lf 128104447385737) (lf 1117009263874179107) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012101) (lf 9371702681051725103134) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 1044951123167608870) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301739535) (lf 3449251) (lf 129755526299716) (lf 5301739535)) (node (lf 7449600043) (lf 1116985074618007568) (lf 7449600043) (lf 7449600043)) (node (lf 1728659) (lf 9371864816135868874792) (lf 1728659) (lf 1728659)) (node (lf 66528306159701) (lf 76974940848136) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237127) (lf 1134990677302861848) (lf 1237127) (lf 1237127)) (node (lf 1581241) (lf 7600770210677578252312) (lf 1581241) (lf 1581241)) (node (lf 614427) (lf 9371900858127027437632) (lf 614427) (lf 614427)) (node (lf 17114816747) (lf 91268860657676) (lf 17114816747) (lf 17114816747))) (node (node (lf 123158188531870) (lf 1116985074618228776) (lf 123158188531870) (lf 123158188531870)) (node (lf 11806208975238779568176) (lf 774711497837576220) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 122606285062156) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 765702107344224292) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001325701) (lf 3457359) (lf 127554489745446) (lf 92919001325701)) (node (lf 26941055131661) (lf 1144037461594194016) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 9298023791147809767454) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788191944845590604) (lf 116011093688370) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 26939175854089) (lf 3473791) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 1008911876090232848) (lf 35737416605737) (lf 35737416605737)) (node (lf 729111) (lf 9298023798844391161900) (lf 729111) (lf 729111)) (node (lf 139104933028053) (lf 10738532360) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119309428007049) (lf 112163272884252) (lf 119309428007049) (lf 119309428007049)) (node (lf 136902151184537) (lf 7527046284777389129752) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956932425629850) (lf 9372081006510169096264) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 101164465455116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692598437) (lf 1135014320024813612) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 1116987273641295900) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 116008006598670) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 1098969579281874982) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p41532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136427a5247884213c2922c5a3113216ea921c84d236a06f2920c4d909e148fe45188a0a47b14dc90e85b8a47706bc8d787e0a33b063c0a3919d037543fe87f816a811f168c2c184d70b422f7c65a8125081e139c88b80a0811b0234004808ea473166c3c1523785fa0f8a8dfc64f237d48d62d480db037d48ce27f85b8a4631bd438185eea3a7474c8e68cc0a45f04948e2c4d7238948b635886b50bdd48ae2a78184a447169c911522991f222628e7c5a7239d489e2d883c9244b05740e452238b72226447c91cf8ff223dc8e752218a9e46f28f9c5a723e547862ca91d0a3a71c1465c9203189a47846588701197e2f7c1cd91d2a3af14c426b91d6a43f43b490ec3e12437228490cc8a3109947868f08bdea42f047419751eb8a9619543a251d9a3b222128f0d1e123d648561bb921387860fda908c899241f23e447b51eba40631343828cb90db6169c8f58cbb0a56163c26b90ed113623b444284e9024a0f0c390836b16d648360aa8348a3d7063c2c784d70b5647ac0eb8ad516d614c40a384e9110a221c47688df0ff61f843f881b902d2482e07d81aca4131d6c903c5a10d2a1e12902c39b233d480e1e6872102ba48061b28348a3f30f342d891f8a3ff226487651fd878206ea8fdc3cd23f3057487951d1877e47428f0d1e10e0a32e28fbc78f11ee23e442283e0a3eb0efc2d491f38b0e467c8ed88eb09fa23b444d85b8a38f16ac8e351f1a2161dca8f7c8ed11d547b605b806d1db147ae2a3858f09ae04740928b6b06fe075c2e18185031616642928063196a1d1431b8467196614b420784e523d3115c8f3c88523cb23b443151c3823a04945b5854f06fe470a8f1c8df110d47861d2839517be47346608cb123a631341e6872102ba0c7c1a451d3877e474a8efc58f23bb135c29584e9222e43b28edc5a70e96467c3c788eb23b323b447d51d789d205ac8eac88511da1f828e9c58f0db6063c8e88701197d47462d3874b233e23ac47687fb11f6473e0dd850b0f1d47363b0871d0b5e0f3c3cc51cb8ec21c742d783c70f31472644288ed0ff5471e2a391aca38b13a444388df0fe206ba8e1c1d102a206128e0c7730b72442e88588eaa37f1c742d7864b0bde1d7c3588796a37b05540c251bb8ac21dca8dcc6db0ee546de37986fd0bdd46d64518800a3670ee40dd51b18e421d028d7c8ed0fdd46b62cd85c2a357228445188e2a3530f848d3c7f9234b23e442251a382aa1ca41a451a18b5e1c743cc519f8e961dca8ccc54f13a206140c4832b233146760d7919b8ff223e43f651998e420d2c3a180550c56085a8cbc15121e546562cf8cbf07362f7a8c9c7052323150c3a0518f833a07220fcc03503f146362ce842109e5462e1ab853d02d9462604f9136902301d440888e50f69461e31986310a4d46163b091838e521e622f4c5e90bbe015410b518191c6228c3f35153905a20123bed153100d03563be860f0d410346068800b01a945fe315824d22a921064648840a2fb165c27a517b814a09da8bcc4010912107a42dc89710b545de89a8804a2eb025c06151738802138c20e51718cbe1a028b7c09301fa02f246ac5410a4d1ec63d888d48e7f1cfc28a8746916b235c45a516d8346068400f47c191ce1f023d0c7a1000d45ae46b88bea2d3233c47388b2a2cf100430084e3083d1f5e3eb88d70f8545962a084f4a2c71f54416c8e510591fa60b687b38f661fa28b0c6ef025e457e3d688d2a2bb197c30f915b8d0222ee2e988bb11ca229a3d1c7a310591e063c0856b0f1110c62038430a2b3017c293515790b2234646488d08f47239441e431782261b540f588530f4620b418b515580b2085a8a9c8e7104d23163d888c4a26b239440848af812e122489a826e902722ec34147a78f4e204a316c5d30f6222ba25ec40900b612f43168444a28f09040f69151041617542eb9146a2a3002400582170bbe09da8a7c82d11ca23328a6c66b04ed452e08983128f531ea44184837905a239441b5149880e012430c842c902f101c0248619085d1f6e09687ad8f5a1f6a337c8e5102d00160f582290cde001418b5147842e004413b51458186230c3e2c8970f89450e3e1914191ae215a89fc1ed00921864105513d917e202646b8808a27717fc01881faa273029489bc67104ed44d6341881711ca22ea899c7c9226323e43fc512f8c2a10a207bc50d0ffa237c44840f581ea004407b512d815615fa895c7130e7244a61f288dd11be2122893c8cb10cd44962d584d90a7e149a782c22704363c12891c5ab0a8e170a890c09f054e032a339c67304ed447e1c8911d8eca1d8c2f750f7a1ee073c0ce801e8cdf1884107466d8cde19b42bf511b8a9a061a88cc54d0311445e44d864991da2212323c6490b8a191a88ac58f09ce444e0d69111910e237c3f8510f8b1206b42db910d8fde442e476889aa21311b4246447d88fa12fa883c379027a061a282c50b0a0a1e3a882c7610f35440e3ad8786a20305b487fc7f911f21f7a87ec3710a9e062287dc78f21f320044518900871719d42bf418b8316145c0c04389871615f41c450f782ae066c0e7468d8d1a1a6c2f750f5816e0422879c19f039143c60418468a1df0de40c350ed8b4614ac2c185b8a1d716142dd50e98b0a12322dac5a3014314dc2da409d813a02842bf50e783ca07e2872c03f0199) (q (ReplayFast.packedGroup 6 0x1e3a65dc08f197a32ec9708cbf0a6a1c4c976926aa4db135c092926c826f04fc09b801ea5df16c40ae819f039d4bb61dc838913a20f04972cc4d0b6205740cf838d039e029433952e197be4b9497052eb8a4614841a452e58eb64b341e183c125c94ba62cf8786a5cf02dc0d652e1811e32f465d85a30a6a16242dc889911f24b343ad83c325c24b9662692e3833e0e32970c08f197a1c4c65d85a311ee1e3c2b087f9037a036c56a52df8af6129a966d2cd25bb330496ac5af23f54b360478cbd0e2632ec6588535259a4b52968d2d106694b361d692cca5b71fe406e81bca5b313641b1854506724b4689f84f6a59b4b342d792d123094b5e37b85eea59b023c65e8cc10e2632ec6588535259a4b5665f83bd24d54b363ad92d1071a067c96652d38272007a968c3cd259949ae2d185870e9649aa967c7f911ee06ec2b0878ea59b077c0c04581811e32f429f8549197216045b552cb878616ac8c2434791da236a1a2c3450a4a0d1a964c7f5114623ca963c58f024a051c8eb51cda39a1cca87dd0fb03754a463949290a58b0554961c54503094a462d7929083030604960c3c3074a4afe1af83f6a57b15ac2b6838ca573135c936c6e309d149661e1836907ed47ee1e79184a2fb023c65e839b031e160465c853f028e16a41ab8713077e1d2c3c7917d11be23f22c0c5950a7a1b8c9174181996249b45b581810b562f7c2c091fb189a496465c853f0b854ade0dd91a7a34e0f9292cc147031e023c65e83570a7a163c092816b23ae1f8436d88ed0fde49640d751fb830216ac8fd52b58b564652958c4b701e949b60c085ab0b0246562a485c2996b46941f1418197be32c40478cbd1976168c937889911f21fe40c08b6b23f231340c78147077606ea0c0cbdf197616044e88155232a31340c7926d15aa32d41b1922503014a1e07e83e2a44b0eb4912803b065d474617e83e6996b023c65e85a324de226c47688850fde162429a89d1023a06bc0d68395016e1d6c65a8363027204f465c84d723a213a2936cbdf19764654626818f02aa023c65e85a3196249bc44d88ed11d61fbc2c48cbf073606bc08e926d030a151465c86e3240a33041e791a2a4db2f7c6588cbf073632ec8ca8c4d011e32f42d192b724dd48961d68333065e1c2410551d18db61e1c198869b041546560aa85b124d916062c08cb1011e32f45ef91952562165c2cd8c4d197232fc0c7852f0dc60e6c8e2922f023a2dac0aa854906c606128cacbdf196216040478cbd1976168c29a926f1136228444e88ed1146237c3f7884d0fc62b548e88b6b06ae4ae48c5816b024a32e48ca83e707c204041dc81b1244a063c62651d1811e32f45ef8cbb0b4632c4937889b11da1fbc2c08155256a31340c791d115aa2f7c2d09286a44b15b42b29224a573050c0a392b51899474665f839b035e047495c81850a2a151465c86e323a2330495dc3cf06914ae65ef8cb1197e0e6c0478cbd1976168c9378155256a313495bc8a1114621341a883bb07c14ad62b2926ca567192446d52b182ba16c40478cbd0ada16042cb859b244e072465c8cbf19620ee41e9839b0dc63304957c71323b547062d185350b0e4702956c4d7081e1392955c40f22114aa646d8736a54f483c46c52a591f2223c28647278e461c9c2f752a3907a0e8a950d21b07c94a7e2a284f4a53b1e0c36d8736a537237c44e85b8909f2144427529985fa0f9294bc8ff10ff232c43f5295824a1b8c8eb52938db6470a948c7550f314a3e036816ca51b049465c83b325171c2c2cf8782a2fb023c65e853d11ba1f8c39b816b0db61b8c8be84d919714a26092816aa50f32d4942c0d1016e3d42937c5350b1216e2935c78f242216e292ac5b107a243ca8fec59723a704f427a51cf89ba15fa8e6c50708a9023e1b291d3011e49ba8bec11d024a45f465c51c387524952659c3c1239d20ee41d85d3119222aa047cbdf24d62dac8e68cc10b4e023c626927724d62dac0a38bdf031e473466085a723f9023e8e983650e7e18dc5ef858924d62dac8e68cc10b4e028444e88df10ca1f8c8d8808f15aa49ac5b5853717be150c2a58cb91966470c03684550a1205a28fec89911f21fe48fe528380da05a2940c51724f549fe34387590efd49ee2d8927aa4fb16c41e4918f00a207328c7c5b10792489c8c7819b003d16de29985b6a4f70f1487952798b3e13d293bc589014148ce422884d11f2228c3fc88a1246606ea93ac60d0272082a939c4d922f949c60508147114a06ec401c8511005023e1b291d324de023c2d9926b03c5023e1b291d3011e49be65d91998a8e46c2047cbdf1c7a0d948e68cc123a616240478cbf0e9646645b585370e421d0428b926d069231341dc818f24454666658808f197e0e6c820836523a6153c3a085252331023e1b291d324d62dac29b87210e82150c2a58cb91966023c3ad925aa4db0f34879526b86ca474c934c54f2361499e2be8782a4cb162429b80a102d6498e44e926191be1f8a92fc71f0e3617ba92ec8f9239d46a68d481baa4b70eb43c15259872a0e6c65f92578b3649563ad8782a4a7211442688f911461fe445081bb0aaa16e28d2d1a511ed494617e9024a47b169c2c4923ca45348a43fc475d8ebe1d742f7524f89ba1d7436c524d900248641f1479f8b5e1d841e8879ea49713642ce84f4a493) (ReplayFast.packedGroup 6 0x2bb420790dc997725342cd886b0eb6023c6848cbb02de33f265dcb7b028e063c2d481b50a7a32ec3ef87e10fce23e447688a30ff21fbc47181bb07722dec1ac853d0b3616ac97385150a7e1e6467c8d010b1e049494e8395035d4b9e2d581d90b8534264a6859b02de3422944c4af244b4c2c3e44d09929a33f468492078a724c0a684c94d0b5634248fd8d009a13023c4a6854919fa4c144f7859b0eb61c4c0aa83ad06c6342436d870b0e6633e446d84d70b1e23b444284e9023a48940c34d098f0e0cc41998045263932f62c992e690f316a426984cb09a232f46798cf719ea218406e843508da23e443c4cbd89a6132c67992ed19ed2536435818f0eb6023c65e9207267225345c18353028e4cec3fc88f90fbe1fb494485290a7614c46848d2109b21bfc2cf92471a22164c991533b831e16a40dd83bf25aa34b2944d28902d6348408e91d38a86474a4a6d339197a253429585371702167c0b7494d811e21ac65e9207267216a496a894d17120eb4380836506a6051c199811d24c925363908589031e16a43ad83bf0b724cbc44c894d11f20eb438083650ff20cc419981bb008a050c105834b0baa184c10b87870026167c0a051c58b1e471299cccbd266f153c380872106e21d0299ac7010e814cce0f68330a6631c743a05317808a0502967c5a10b3e33d42078cf8a51b0cc498b8332997b4b54047886b240e4a346948cbd1a593ace1df871306aa16a40a3853d1d664b3a65ec3bf031e16a465e88f90ff206f406d8aeea65b20cc3d5c007112e1eaa3cfc3cf0f3d4a36946932d25aa34c2996d28d0b1221ac903818f0b520efc9978b85265a226447c87f9037a036c578532f8b12063c938c5a924e14cb62dc90ed0a52348c660c70b19814cae1c481a3226f07c489b53298c0e17ba993c14702d54a7e26c859f253d46ce2d491b288f3068c23c857ea51b21ac903928d011d46ce388850b23660d22946c35507764a32992c06b02d94c8e2cf878309ea0e5408e81aea40f21ac0da81df240d4c86389931fa5aa340298ec61304154c6e11f8f06a633135c08e84e8a40f1d6c98c83ad240d4c66572928519e94c5e022820a9977051c1ac8cbaa62b055488c53138e224c460aa8526989b1f8c46f889d014121ae626859b02de21aa0bbcfd302ee428a987c593016e04340d991af0f9549e608e859324f121ae6268cb118da3184435808e9117228c445486b95860c1426984cb09a2318c6338c6500de4bb405b886b021a4c3642887d290f321e4257530b91f221e2984c75b075a0e32983c06b00de2df28a6c1f12299496e2cd816f8eb61c0492d416782de13fc0b34cb1875a32c2982c63d2607134c679529d8e26166c94e53018db6496a97fc59b232b16ac0e99194989b0eb462652fd8ac2154c0d752fb82d64be69308848a3a713648e9524789b2491a97bc4d923194bb631e853900de4b9621a8454a30b16c41e69184a543229442783e6a51b0be465f5279816e06ca8fec71f0c961cf28b2c5a10efd313696a8c4c997f168c65f4cbb82d605b408e812500e233e46798cb789b2167c3859164989b1d6c65b8c4d18e132de65d808f0b4e32dc6588c6d18d616248fe8b5706a6028445088a3109a49d617c83bd07c947f64d1854f06e21c843808333066249d43a151d38dfe49e28d4c84507c9468e2989288998313642cf91d2904b21444124cbb8eb6023c6608d011a5a31c41aa85a324de067c45088a3109a32ec1c6513985f20f9a65dc3b9197533060478cb7198244e41de85a718d649bc45088a3109a45f61aa8cbaa2731d6c9714eb391f2211446c87df07ca1ce411e816c9983023c1aa85a707720f34635926f05f24a8265fd2a124dd32f61aa884519770be41f24cb991fe208e4658822996f1d6c6308c4d833e3132658c19f0eb631361e6838c97bf09b41c8408f811e0e9465b408f811e2f7a0c0c125035d023e0c08c4d19624a340478cbe96d7051c56ac3bb13a316a48d4479f86c6468a2c0c4d923a5023e3cf8cbb031e32dc1ca85810b56023c65e9185198245f48f083bf16d61b6c3718eb323fa32e23cfc18f196e0e541dc924315a9060665889d1079a067c977928d197e060466087290ec21e7c89c83928303023c65e8cbb0302074c5b58357196e0e5496ec71325b31d2c1de91f6a59b1cdc1a3c34711d54a361d68cb6a48716a417e80db24860f8a758d1ef108d32de96e8cbb030232dc5ef81d5189a063c0eb8b6b028e023c65e87131d6232fc3a592ed21f7169c87d4eb1996e0f0c65d818117be0754626818f03ae2dac2cd875b0f064a341e086db028e023c65e853d0e26169c0dd8eb1259e200447c88a3110624043c7855309d21c2c65c4cb797be32c465d89d1196e32fc1cd859525b20e249668b6b22fa4b9297ac53d0b2a135c09286e309d24bce9598736a3ef169c8fb52cd811e32f43898cbb0302074c62683bf23b61b6c37192cd19714b6665b8cbf0b2a0e6c0478cbd0e2632ec1dc83cd23b6313436d86e322fa32e45b592cd827a4b6265bc75b259a0e340cf8c4d077e1d6c1c6819f189a063465b52cd87720f34626818f196f32ec0478cbd0e26169c56a80db037a200445189010f261ab42658cb6997732ec1d292cc99774b3465d8cc125e30f2c2d79184a5c3168c1e080db259e06fc47c88011132228c2dc89010aa6))) (q (ReplayFast.packedGroup 6 0x13a436d837d0e8d1f4e06b87f889cf33e4033816f19fe16540478cf30a5a139c28a85170a9e151c5bd8cfb024a01c42d180a1113a237c3f1816702d20d440a38c61079a0d22273ccf919e6019c0b78cff0b2a023c3e9887916f6049426884e7081e33d2273c0710a5a135c273888511da218c3f0816702d20d4428484530e4218dc3a2487999f21f4c679806702de33fc43c808e911f23cc43bc8a310ed221e44588f290f31654572806f09a233d420780b706fa21e446f88732212132c67b48798a5a135c432888708ae139431b886b8db61cfa433c435221211448f288708fa733cc67d87d3011e01c409285a30a5a135c033816f19fe1654050889b113a23b446f88850fc613a40b386db06a246c23e9d31f16f605bc67f8cfb00ce33cc29685950b4616e444e88df10ca1f4c36d837d19e6023c572806f10a218dc42fc7210e852146296845508ae10d42078cf7098a33d23e9c16f19fe1d2c67d808f0a5a16542d185b9114a21443e9889b11da23ac44284d70ee613a40d48ae500de0bec08647ef8e3a0df43a087450dea46fa3f3c5a30142228444e88a311be238c3f187ee8c77168c93b44f189b201c429e83590c76142c283816d0fca1f9c46588a310ce238c229873b081a1b6c27848318a7a165493647ef8a7a0d64038863d26451f360a8925489eb168c2dc4067a5aa33f40b78cff011e34042d3871310d62dec1ac853d25ea33e4033853f0a8233ec67991ab24ed019e67e8d0110d613d40334347868e1dca27ac71302de33fc5bd808f06b24bd467c85970b56136429e8595225e2b940ec806b033e18ec67987cd0e6e1b6c27884f5248e103408e8cf502ce02dc3f088ed0fde21c40d681b30abe1db424947cd89b21d2c2d388d911ba238c47c88df114623dc3e687e70f1e05b40b383b9028604740e7918d01ae33d43fcc0b7020918ee26c853d06b218f421c87390a12238447188cb1146219c3f3845302ce103408e84f289570f0487d44398a7a0d64038863d02da460439c406790d6078c0478cfd10d62dec29e835902de33fc68087130b4e33ec93b88a11146238c39c863b0c7a1cdc36e874b113223e447b878d113a237c3f18893111e1fe42ca89ed13e238e48fc902d18c20c540c781471062158c0b681b90a1a232403384ab10be10e2435ccfd1a021c4c0b78cff0b4e1654047886b0a5215242a2854d19f633e467986e30c7a3c94399486b9a0221ac43c8cfa9967074c0c2487982de33fc67e874b0b2a481c1a8934318c2063c43c84d90b2e04f496884f3227e0cbc1ca877311d223e46594879811e33f4903815506a205bc67f859519f21b8c98285bf10f14c1629784d70e26061408e84e9110a23b446d93050e654d0e0e991f8a40f05bc67f934319f2481c9a25347a27e0cba9a2c59709b21c4c0b78cff0e96165409e84f509e61b6c89f873711b623b44758773072a0d8c19751978b56074c8cb48798b56170c0e98c6110f22b929a1c7130e96169c2ca84d70a5e1b8c39b88d911b623e44768893110a23ac27484e50ee61dbc0d385630906134467a512f8b5627cc2e185970b32134c67c8cf501a22b9467986e3081e02dc7c6912f1f2921ae4358d00a58b0d8c09e92c490d733f429a871302de33fc3a585a70b2a023c93585b90772226444d88a111f223b445188f710e2238c3c686a326860d440aa83490a364b44399831110d54b4636d86e319f204f4968534382de33fc3898595011e1ce439b863d0db61b8c6798cf909b204f492584f719ea10342648ae519ee4d0605b9108a67f16a40a381baa20314ec0389100a67b46941f2533b823a061298ec84507c51d663ac87570bdd498e46f8864a433498c0b348018d1e4c721efc80124320f7a3fbc8510fed4ce60388ae6a64734240b6531d8d0e17ba981c32b03094c0639c88d925b723e42d388f70f1d46b62d591aca35718f48d5482f91ae20ba8d5d1ab0e714b1e9308166a56f1c8438083650e81488e91184ff09fa43ea94ec72106e21d1294dc70125130df439f51fb8c7a01bc20784569983151466051838b620f4c8c14861a616218286ec4d709cd3c9694d88dc929b02dc0d8486b8c6e18f43688cf3099e19e42648cf515ca33dc05b846d092105be4a6859b02de21aa65dd2fb07cd245e17c808e90d7023c65d891721ba21ac4a6859b0b5606d43ad92e70a7e3c941d687830db647ec5c492c71a4d3c964a6886b036a166c48b92e70a7e14a4269808f197643743ad82f925124c047925289877e44ac759863d16f943761aa835317093c965c292c71a45245e4a6859b02de245a68fc06f0219342e2d492b69a13142c39c4d05a35e211a48bc86b129a32ec0da808f09961344068891715e2346c68983051e49245e4a6854909a6245c29c852f1982341a48bc91710d632ec4a685a9011e134c26584d11a0a2bc46858d1b1a260c1406e843508da4a2487a4d0581a22534269886b197616ac0da808f1a120c1468f8d051a063c9606e80b7062203d47924d1f860a01bc68f80dd25da042c43288df0f993dbe1888f6e9a3f47ec68f4d09a3f62bd248bc86b1976253404783bf0b36063c2d484d30996134448b8af11a36344c18280dd037a44cc87a4917877e16a41aa8917060a44ac1f2863d108a341447c92da922f1d6c574891715ce0eb431e87830f0a1c2c38486c90852) (q (ReplayFast.packedGroup 6 0x479c27253ad82b2046a9d5c0a5226d21f63fe887d22754ea6389878e8cdb1ab43c944bb8cda12ec23f53a7a3fa1d643c153a5881e4e129cdc43308764e6a9cbc6db272d4e8e389926aa74310d4257539f8e9627c44f683b924d61e4438c87170d4e4e7632087eb8fd622ca9cdd35b19ed4e6601e842aa72f1034272539588ee15fa8b8c09b01a5057e0af9170a72724049c8d1b5037d4df69be8882a2271654092911310614e3e1b0826aa71b0f04997538b828e063c0dc5389833e073a9c3c74b0edd4e162c186e3270743b488b84e4a703162427a818f26ff22649bed13103714dee94b84aca6f3103c86e848b26ef21d4444537589664a5c3c85373a1ba192444d84f4a6e3055c00f536f8e264db63a5878ea6d7067c0e35369a5fa1dca9b3c14723f231829b2c8ef0ee54d8e38584f8a6c31854216535fa56613929aec43509654aa629886e30b1a13a48eb86490a164aa23bed0e70efa0c1a9adc46d095d4d662af84aea6af160c9aac6e326a713d488b84e8a6a3055c08d534fa3ce11429a6c40d081e33e49a5c70b24814d261dc81cea68b1d543cd53238f5621b28a9d15306314c7e3948798a60b182c2164d09a4c2225429e8d0923454bbe29e812510624b468ea8168a5234a4439952a78e2612ae3a584aaa53b1e843ea527d82da498493e52918a0e113a93ec89d0b7949be44c85bca4cb1d543cb46f78dee1e5a929c46d095948ce68083b924d548be9209249027e10b2902c36f00cd47ee023842ca2f331340604ddf8c1610a2626c7a50f85019e8fd808f16f62b940358bf302de33fc2ca80a109b2019c2a18c4d19e602346ef8cf501a202dc76c4ddf8a76167426884c519f633dc2da8435113a498c8bc8450989b2b9403584d30caa133c67d8cf501a216d405b88a51db23d246ef930d0e42116c0868c4d0a4d47ee5f980a103c6165c0478b7b15ca01ac0b78cff0b2a019c2698cf30a7613442658cf519ee02dc4339179881a45e28f0c5970b8547762ce91798a8645e28cec70509ed463e01c803d09e546360af805780ae149a8bcc7052481313611d8143189945c60ac801ea2a3122c256914ba61621ba432c54f10c944ee2d2918c915f17f445750eb8b4643aa3f7c54f0fdd44560ae918ea21f057493e51078b46499287bc5a324a53c162d4919c91f3163c91748ed8b4648ca473c5b121ed239626b911491bf168c88748dd8a5a47ea46bc58323b9233e1cd91e083f318140fc48cb8b2a4812464c5a324dd231e2f99170917b17f48bc48b9844a3c12456c1eb229522ae0f891509153079489d48a38a8a441a0dec5a9037916f62d185bc862b07ac18a431983d60c62189c1eb062509be0f4826e8837100420d441d8802107220fc401083d07de0f281f683f707940fd44af8b4a12ba274c4d709d1139626b84e48b77168c2dd478f8b4e1e3a0e0c5a9038106e62d481b8837f16a40df47918b4e1e423c6c5a70f191e562d38794896b169425a44b38b4a12ca256c5a5095912c62d284b083eb07940fa47d191461f423fac8a30fe921a645188688f4b235c3d247b991ae1ee23f5c8e70fd5229e47388ce90ab239c42a480791ce201a44bc8e7117921d646588748f9f232c3e7450d91be143244ac8df11b91ebe47687ae90e323b4438481f91da207a2b1c8f90ac5208647c88209087210c45c485d90862172239c89708e5066644b81988f77225c3dd47d991921f62448c8e511211e8647287a09127239446345d39156174a448c8a70ba521b645685d28fd722a42e945639126158a3d7c8950ac51436448850c88e721b423941998fd60662003c7af000d1e963d28006a4ef1884107c1e7041d16de2d185b6837716a40dd52478a82167492347938b4e1e4a936c54f253948861b89220a2cf00cc8b3517b83e245ea8aac1ef22a946260f891888ce707c433951058b5e441223ec5ad08f910a62038428885f101c21746d989ba1b6208dc4df0235082e0f6820a8b8716ac2e1421783de085a27cc4d909f113ce26c84f289ef136427b447f881611fa215c407085510b6203842c888b1024222427783e209da25fc5ad097d1e5e2d787968f3716bc3cd50fd82aa43f20e6c5b10399071e2d881c6a1e716c487941c98b6207220e5c5b103951e662d787988f3b16bc3ce5255879a4bba8d0c7552341493e1e59290a40f1c8c927517f83de45fa8a3c2a5228d479600580f0a37f152c32a8742839f16c40e744538c6e114a8d5c3b9267d10f621e8526a31b06e42af84ae989b14dc2d18c4d02d91fa629b90ed0fd222928c0c54b0caa1cf28b5d2a70e6d44be01b80848def1c1c37b922c91ef1d548c144f18c7a13c2475c6870e4d1e2634787090f1116e603380a10b7223ac47b4f258b5a10ec29348f78a861364382813d0e821cfc27b852508c6446a432c1850316149403187430c6e115a2dcccfb19e623ac29985a300ce02842a184d902de33fc2ca85b9113a237c4328705027a1d0439f84f70a4a18dc206818700c6115a475c37100cd23861e6888582ba0d223f1c3b90719139e2718e788143139c269806709ce152c67c84d702de33fc2ca8cfb0b4614ac3f18b7b024a028444d88ed110a13a436d88a186ca46c243cc15522351f8e03387e309cd218e3418857a2d6215a3f1c6550a964a723a3c6550a5616542d1854b0b72226c476888509ae) (ReplayFast.packedGroup 6 0x19c032806919ea103c27a889b113a192493184e5032233f4a03818b00c6115c31e8731011e01fc215902e832333e406c8cf300d233d42078cfb0b0614ac27a889b0c92139436d889d24c601940338865070216e2034c0690b421a5403280d919e633ec67c85830a56019c27a889911362274452930b0c922254986819109ca10342628cf7086a064c67e88510316018c57293e9015a11bc25341938e0227ca0c8d11700d3019406c8cf319f633e42c1852b19fe01a467a840f09ea226c324819109c901a667f806501b233cc67d8cf90a56019c3d28cfd15ca01a4630815121e61f34990923280d3019c295858309ea227444a819110a2062c93180631136192427480690826229498691ef090227c44f681930c721d345f981a927dd064603386e3244233f2034c4e50e8e1b8c67e406581b233cc67d8cf90a56168c8768899113a22949859263261a2b943e9819119fa019420792cf19ea1a5403481df112a214420692cf081e33d434a84c519ee10d426b85b108de129c05693e900c6113420b87330a2a1c4c9e78d0088df11ac21bc0df095d01a636d93e080cb33e467d852b0b06036467990ed1136192444e926315ca1f4c0c88cfd10e227c44f690dd09ca1b9436f91cd08ae113c0348065086a10dc67b84c519ea2fcc09080b721d211c42379322a39b33e467d852b0b06036467990ed1136192444e926315ca1f4c0c88cfd09ca019c31e8731011e0de48e68cf517e6034405b8f7ea39b33e467d852b0b0643b444d86490fa6139488bc6db13e71a542d093e08323019c2a789f3222e103c67a84c519ee10d422a806300de023c32b8381032214943a2511788ae445c0378657011d27ce0338637253527be06b92548e9b47043bb874d0e9e204e44888128fa733ec67c852b01b233cc876889d112a2b9467f87d319fa1b8c9c293a519ea2294986889b0b062fcc9908733089a4b54680874b282e13149fa441780ce105c0c381430a3a4c4c2864193913a22540c9485f80de18f48e6485180ce0d4439d863d06da023a3e9ccfb01b233cc5728cf921da2294986889d24c6226c3248899241e160c295806713de27cc396854f06ca504410c865717e6077c0a8819100c601e403f94191a02217c42884e5282a17d49cf8cf50fa6239aa0cc71d0e89217e876889d24c621443a5841300ce05442a7872d21da22949868899241e226c2c1852b13de27cc9cf88e701ae0414a0b86db10bd505e8f7864909d206a43b9541588a210d42628cf6a823019c2dcc5b917e5501e1b18066a7371d5441fc71d0f2d1e9691080668e8f019c86e84e5023a1b6c1be8864882f144c291818683274c8439941918a9e0e040c340d999f633e42c1852b00ce2fcc050865901b2064408e874719fe501c2678cfd19ea13d457280d1113602dc7a4864909d21cc41bc8f428323019c0418379031503665f980a10cb2019c041854d19f633e42c1852b13e227b43a3940f282204742678cf515ca02dc46f84f50322064c44c889b261646bc9e681b3081a105c1d08469107e13249cd87a501b233daa09c619086150460338b7b81062deaa07c15103bd501e32c9117a536019a3a3c65900ce020c2a685830a561d1c67e86e3270a43b4206889b08d2192429184e9023a2dee1bc911a8e8f196403380830b0614ac1c08747023a43b488b8b7aa7cf21fc44f539782a206229b3c509095d4d360aa818890f30de40418878a557157c0dc4b7ba72e446a033cb7b15ca4d345f993e700ce33fca03859b09a633cc2e1806d0a7e13442658cf919ea33dc2c780b710e7103c4334067a7ce4d340338cf910d714fc8f0406797e616545bd8ae5269a503c679806d00ce33f49b392ee80cf2fcc5bd812527ce2b949a680670cae448c2cc84cb10d633d467b8873016e4aaaa07c4d327cd50368d781aca7cf2dec5f98cfb0c7622648988b7b15ca2fcc9a691f927cd502e0318102a7cf31840a3818f27cd502632b873ea80f4d345bd85370a7a33ec8e38cfca80b103424651e9881e162c8f490dca8074bcc27454018db613a29ffc04308594ff6443876ea76f4edc47f53fb895a4a5c3c653f9828e03740b493f7a4c221f29fad3e919ed0dee32b837b0e7d4fce21a80dd27e621f2968d2d109d14fce9318454a7df036c08253bf86c240da9cbc54b0a46149423493970e854d365728b7b27de33cc036853b277e2fcc0f185bf0b8213442658cf519ee02dc2c9934d10cd4efe67f81e30b7e2fcc2ca8b7b15ca4fbc679806d0a76132c67b84d119ea02dc433840d0b82103c67c80d109e604fc0ec93bf1dbd4fc62bc84a6a7df134c0f153ed84261cac31a53eb807a021a9f4c0df02094f9e06d81b8a7cb1244902c8750fe521ae5bd853123c6481443584e8a7c70dbc3a253e18eb61dfa9efc051010d4de629d840f024a4de42af88e4a7bb0f449eb53db8e0a4f661bd8740a7af1d843cc53d590fe1ffa9e9c75b0afd4c6636d9318a7a3142c39b53cf8eaa0f443cc53cd8b2646bc43881ad2797157c24653c9807e032a8ead1d502cd4f16985920f27894f1e39286d8a78b12b49e1c55d0f194f062b0878ea77f021c0289254a77b067c9ddd255071a0e243b2917aa773197c2f986430d06225c45953b790fe12c29dac74b0e261e329d9c0db078206fc87c878ea76300e404345e18bc21c3a9d7c45723cf)))) (q (q (ReplayFast.packedGroup 6 0x11348234b7f9e463b840808f9e8f371624464910d0b710d6e041836d2629058e032816306b650ec3cd941d00c91e6e0ea8d25170231a40a38aed0f36348c96593731a4d1e6e5c0835f15da151c39084d123d61d1468780d11a0e195c05b806d0f33023476f47238f321e6c3918471245a2df638487808ebb0ea4a11435b82c60194a22835b0eb9268e05b840f1f191d7654c858f0eba2e141af84d316fa0f0c1d2941707ea023c04686cf260e1ece31e8f1c8f130f0c1d292bc8ebb151ca1a836b0e42134436d91eb0e8a2dfc5be86370cae103c296808f260e4eba1adc065288a07540b1858f024a14c41ad859b09a6493c8f4875d18e231b456189a3134e318c389806d22264a4c2748883111a483c3d9816706b2023c1d98789061e505c3c2875907721d2432687950d461b42949c6db23570ecc3c051138b1e19e434a8c65016e4de23aec4d30b3614c4092858f028e4a4c8eb911306a246aa1adc065024a163c3ae91e906b631bc636942110621d2c38986e311f6478c954878f11de0d641dc8773011e0e54a0b435b80ca14c4092858f028e0d6c90591d715e20d441ac91aba88e46aa1adc147031e14c4092858f25a20d6c37183c1267e1fec3fe91af24c206b40b480b700da4df21adc147031e14c4092858f1a5e1b9c98b87fb0ffa46bc3249261035a43748d18169016602dc1ad52d195e61b8c57851e98a6204942a3943506d61c8426886db23d61d1431b8657011e444c5618c6518c601ac8f451138a6204942c7814724164ce4968475da2265134a1a86db25de31c44d189a70eb94bbe90592eea22750cca189113259634caa26d2cb1a61512e1b5872123d5512696d8898a88f0c3c0475445a8760192a21c35900d6059aa20c18d261150fe0929106a87b1b8c39b543ba77a076a8d5c18f024a163c27488f911060e5489891ab07e950e60a3818f254d50de00580868ebb151c3ae54358a8e46c61b591b0a417051c0c78531024a163c96884e91106223489887f7241606e2a19d2cb18e14bbe9778af0a8634b2c57a542fa39213a2a16d1ef0ee54df668a84cd1a194bbe8e58af4a227051c0c7911310624bbc07d937ca857220c86e4007816e02bc20d885d000d0d6e035806d06b6106c42a8838a853010406554278db613a44419131262d5096052801ea8470f0c1fa52b786d64d5495b54218c9220c463693bd87920e949de53e987860e949f4541f8782488a9f4c72106d64d543a1834506660cc4022860d048e082a0b1c06502c607545a08bfb27d250761af83b30b361d6ca0dc3c30f0a1b341fa53e99796051c5568c0127d22ffc965937318054fa6600858d0a62151c2688bf706d61c848f587410e8a2fd436d863700da103c9d7416380ca058ca0d9321179522161d9870107ea22143c05325a4c205a2952c359264944be04f827697e7015489748858d961cfa224c40b0afd058e5f9806516822fec5fe8c0109ae160c2d192d518061d2c876889911362274452864923de2254986888517fe1b8c9c2871309d21dbc39b873302c60594952844917ea13242678bf917ee2ab424493e8910b0d7c3908885283706d40ed54198c2e1c3aa0bc367282b0c3c1fa541181d206e2a03d23f21d94fd6037810aa7df050c1a453cf8cd61a8291ac3c124694e7e89888990b6d4dde91490eca6e71d2c38993b28ebb0dac3ae533181b6042a442cbcb079222123aec72126620f2c3a287990f3a1c0c312875ca6d314940e753678cea02ac13b53558a2e14541e18348a6430f240cf9308a62f0f0499f5313a6120ccc1988119262d4b3e3898736a567183c334c6690bdd4aae8a38388a53721b442d841aa4671d841c651e581ba4aac25851cd81ba0412690c0dd037133d611790a297e72fcc5c085371a412fce298852b17052b9642e880e8ed718442164445831e06ea033c4450a4d0196032876b00ce15242e1859919ea2fcc9428ae4a22f03749d04d0189ca4ddc24a4cf98b1644249bb84e498c34acc399476b80ce3184660876a99ef1fb4898930b19e74d9c0dc4c6180ca019c5f981d318c22b9467c84d319e6134467a80d1099602dc2078cf71f1a03742158f2b0012479267fc0db037933f61d683328ed701940338bf319fe16540e98c61031e16a457284d109a6132c67a80d119e633dc05b846d01ba10d46f984af10f646bc43887af03621dac24847d3827a13ca3d2c615085101963d2806700ca1514a0883610fa604f40c24cfba21a13d24f8c8e313db48fc27a48eb82a602223d2c06500ce33043d248658d2a1a3c21648518136032a3d2c06500ce1f4c09e87a48fa7055403347a599fe50443d28cf319f614cc2c384f5113a0d845f988a5261a498c03380650a8a061c0318ae503be495406b8105016e33d467d853300ce01942a2859d09e61034a0a47a5a822019c0418065281e228a3a6d1af23de4da23a3c59d249613cc36d840d252118e62ae84908b73063c0d744718d1e23aa237c46d0ac5105e021842a832714940c241918c2a10ba06cc43524a501a62a7865707021d12032c0d919e633ec67c85830a56019408e806919fe4d4c67c811d0142445c67a40a18b0614ac207937280d3047467c85830a5601a49aa8cfc80d3019c67c837d21da226c3248cf90b06047429584e90db61b8c5f98cfd28120282032c0d919e633ec67c85830a56) (q (ReplayFast.packedGroup 6 0x5262ab8c75b075a4a2aab7d12509a612f294ac595252952fe1b48155297d55b63a583bf244555ae92681bcaa7b080c100953caad3075c435527b83a249ea46ac4d911a912b621a84ac897715fc05384baa5771ca495d55678e264b348cf556582aa020c451515188da4542ab1c19f0b621d6c2d0857ea74311b49d05475a8ea2262ab0c7010f01557e28a834aaabb14fc2cb9240aab702ec4925559921e26144bf897b017204629fec4070fa715143e950578dc64ff2788c25704153c2e07784be917315f43c241b383663c4445c9057045e3c2aaabc78f2aab142c0dd5553801e0064065555183e6525414e94aa870b0e142bf554f8eb61e12878c54d080e102432c90f0aa9b16bc26d840926231ca4988507b880e102c2d08695094d419e34b83b70f013c460d98f1120ce087c83d554b84b24a32aa4c2592a45551e2a784db08121c84988554582ba0d32aa1ca09081e2842aa0ca4d146a103c539553f86ae51daa9ec3450422084c8b6953ba23a0e32a9cc3ab03fa0cc29fec58d27fa13a2a9bc59709e523e605a80b718c913be277842e8eef14c447c47718ee2154c3bb553581d2036c57555338a6a4d5aa98c18f244553c60c794f08cdb200c481866ca4e3154c2b09270aa5f179c13b552d999a33243718cce9a37346c3568d30aa5735a43568d529c1303a43568e08aa5334cc3568d1caa4f07c41c851e9813e47a28d2c05501093b461f291a50f2539ae7568e6b05163b42a4fc041293d54962eb820aaa471834a90c041041553de36a83189c7b53dc71e551f8c1a097ca8ec03b041553de1ea94f6aa371eec406551989c630f2a8bc6032a1d454e08986d522a554562338088a89f513c0fd551386760cd2a88c6d502260c62a87c6d5022654368a981faaa17197c341550980720222a83c055042d541602a95038c56085a2b8c56f0ae20e32a80c0fb009a01caa7fc80929a953f62998d38a9f71b54374544fa89e02f2a7cce3d29ef16ac2d881dea9eb085c00a85eea9e71f1405e54f18e96488aa77c215069553b602a94eb8c5e085aa74c6d50629539e027820e8daf187c321419580aa007a08bc6d7022e065487d54e586c60622a6ec67129b9538e0c78589035953863a287410c9648c2a6fc365295f1c14a5754dd8c5e1aeaa6dc843102953663b68beea9af18bc8aa54d5805a07d2a69c54f0e89534619884ef065d533e01390e6a99b19ac154917aa99717fca6394c9a27a1a0aa34c61f0bf251a4a63c02d21cd53168a4842d007a09aaa61c461229117162e285cb0d0553063568790a97f15240eb8184a90300dca4054bd8a86167c37f924088c7118c305803d085d52be2a7813d249652bc27b4d0189d2444465e41198a5a3402051c1190146007aa5dc53328f552e629985bca2bb17cc8ae53c58a6610d435685bd278a2262a5bc3ab246548a627d850909ea48a40dd54b5a7ce12b2a59c8ff120221fc91f84ad09f613d2a58cf7120ca0a7c85346538ca61d0aa57c72102aa1d0c0c38f09807a182c231842c81a70ab402080d29e03184430a8780836706cc1188227047a3c020d9c1b3046e08847844f03a95e52c485541b383663c0aa58d06b05363de2a57d4af20e60a447c354af851e0a547ae54ad8072022aa4ad4ad292a3d941438f58a92b0a34a4a54ad9f0641c41429092a95752ac144829b20c152ae7b482831eb551c6a388782a953002c00b8140802700240098140a94f006400780d2a94b080c3848330a94705d404254a18076527e309820a86130dcc18483f4a93b4c34452549b816e0432a4cc1d72359525e79e82831e71525614f905ea9273d44a48d04f051a404a82ac079003d06ce1159054835706ac2aa81b2a91f14d427a548d8b3e1a3c383877ea91712c4a44c55109e9521e2c284f4a90b010ca40548381fe3e9aa40c09b01994a7625b86d08fd71fac3214197804a4cfc0df855b031e065c0ca804d0a1a04bc201929c8def1e1437b8782a8ff0ee4997547d873a06c2a3dc58709e951e60f883888aaf1ffc43f87fd0b52037421a850d0aae12baa06c7fb016e164ca0654778a7a05aaa3ad20f0f1951ce0cf81daa8e315ac2b6838ea8df002406652f78a824bdaa36c03f008613ca9bdc6ad086a11b49bd87948def1d5423886f6a8d7026c07954698c86519e421880ea5c70f1497141cb833e072a9a9c58326a55196572841aa6a3066c9a85463878a072aa30c5a10d3e1e12003c0b3000d517e321807528bb1eec45b545b88da12c2a2cc6970f09515e3ad838ca6e3056c9b854558a5e14e45cd4fa58d5a3e92979c6e325e5514e0c7933ea5eb1c4c97a5451881e411a979d2f309c934062c5840f1a014fe621a93f8a89f20243e1544d8cfa1dd2a24c697058550eea1d944d2892420c14d8f60a89b09ec148828f1ec9512614182851ee150eea1d90651eaa0a2482d543ba8763d4c14a905ea88f09ec149828f212551161418287214d50ee13f827d1eb142268548f7705124222a10c535284150d634b82bca1ff051c87f933ea7f301b49fc54338aa613d2a18d21109e95086297853d176918a631486270a4d4df65db85371b414de6141828f21154ce6a2484f4a62f103c86e5315910e467a8b5c74b22d61e3a983c9f10e6d4bbe1c6867307114b460058276a527103c67c51e985624532889c3090585341e13985ee98c7) (ReplayFast.packedGroup 6 0x47bc8d785a9031e0e6c2ca81b12cae06ec0de8775012600ac281814b029a1ebc0968405090e1f544a987a0ace7587447e889511f61924389852f0b1a1b8c95c8737119e55d408e835106aa0e541cc832f168207f459f488d89a2223298fc18f0736490a94ac0dd206b03d47d3502f816a06c27bbc36122a9223696a888d17560d5c0a3886b1b164a54616488da5aa21ac44683572c92134c61f86e31842103c7bb8bf106c240d43d2902e95ab063c1cd8ad4911b2d4c0c784d317761b8c297839b0b224c7c272888d0fee06c405b8aa6ace30164077566f86c2085aafbc40f2bee0362926d24d03752dae1cd818f16d548162369205091959b6919838903e245b2b35c535077e1c4c0a3958f24e259a644c965b21f5599e29a947aacaf063c1cd9656accb163495c566386ae43fa998c2fd266159860c7839b037606bc0a1933aacbf0b5c1f2565d884a5572b2dc55509e959663a491c0acaf16540d754b58aba10d4a5a53078a6a4c1ab2ac59925694f4627f93d0ac37586c4e856538cfa02e431c9626aca30eec0de448b8b221dd42ae848aac131034b04564fa04a3bfc1178fee99ef03742368cf70361586e42484ff2c354a661dd9298ac9b063c921564b831e0eec0dd5649831e0e6cb23c35716d5591605b93e51299590e38983bf0e9647dab20c355060a0f92b1dc6b92c5957deafb963aac7f103cb1d563d86f2578ab1dc52f0b16139233ac6750afd58e67bc8f1301f63ebab1bc50b225110f6395843cac6b33046d2529181ba11b49485633855a570ab18c0db07825622b17c1fd065d58b6394962b879e1e7246dc53911b543be0aa90eeac5303a425756278b220e64a2656258e121be42f7444f8a72162c20784e50e62113ab11c875091558468a4961108594a46acb81be91b713944448649224e236c9485621aa722e02894d1290e6d44b606e846d077e587447f890110fe46d42578509037d19d63b0912d071e11fe33a847eac3f0bf4084561d877e4dbab0dc89527a14cf617e933cac33223c2495603ac06124a88bc46d222d49ce29f9272ac2f141c929561586ae584e0a391a6ac23184415e55a587325692b07c7c9021558361b08332ac1756343ef5609823a54daa36c53f28da5772b03c7132b251ede3e087b6abcb0d5c29e8713077e5792b02c06d1dbd580e20686db2ab9580613d9072abff1cac109834aa89307f4a2455fd8dc61dca0cbc3c126dd05ae1ab81470a7a16a438983bf0e961e3cac688fd120223643ef91b50e6e462c0b586e3032d469e17e91a6ab1b44c4907958cabf74c2c25a55f98eaa5162afbc87f1111500e2979402abeb026caf9c05101dd57c65b8806f153d57be9078792a8270124a0955ed8c7a01bc78e55eb80da3bfaaf4c08d1dfd579e7808428abcb1cdc46c9131241e4f0499f55e383fa0ce2af0c09b01dd577e395834aa767051c9d955dd8a7e49cc9b09536abb711848c7842cabb30a3c83c449583da07c415d448f891e154424a55d7a41e4ea2aeac5150a2e0d2a889c1fd22254c1622f9304a57314bc95c54839dfe520c81255b78a2a145c1a4443f8a2e14541a5955f2b6d01f621f807d08d1574e06e84aeaba30144042531f9776103c5d143cb87964c7aae7c5d70bca1c3aae6c617056654823d1c7a3073d572e15395c28a2314442bf4d758a5e14e46ba55c988da1ab4a598792ab8f1ab406f945aab8b09c4adb55c3813e033aad0c71307825682ae0c48311f556fe307870eab7b425c845828f20c556ee3fe9261254956e63aa878491ab16b421d88d49eef18f42c5840f1eed56de108801e878f0f1c88255b5861a0fd2ad9c68b0bdd56c61e383f6ab5f1e1433c8638ab5b036c17b8108a70f1b8c33e9386ab5719f405c8490ab530f1c1fa4483a3de19242c8852f0dc61394241957ea707103c9c155a785ce0422896c5af0ec244b41c755a58cfa1dc2955c35f07860fd41a292ab065d120e241876eab4707b419755a1a4e21e3aacfc56103794cf61de933d26dd567675883e2ab37002400580eea34f036c1dd91a7037d56661df959109fe44aaacbd3d5095d563e898920f2b1d56568c580ff037d564e1df89d10ac247da31cc5530c71449639584412249564638983bf07ca342c422856125b5563e1df958da752158499f558b82121f24ac4d131241e06f42b093a8ab0f41a4a229086ab0b0d840fe8262a6bf102426d85269eef14bc9af4f319eee138c798414f8bae177c32d411b829e046aac1c50f0a3a06120c9c5150325436e0a98060a0eb3c6486d823720e9557e0f7834aa1530554aaf81889f9f429485484e31f9d56060288037011155fe26b858b0f5d55f64c18985003d479e8f3844ea9cb1b9436f83190f52174a39dc15529c91cd639a84fd0e7555ee3c99579a52e516a9afd35f0e75415e2979056aaef271c4e5801eaaeb1c4c1df91daa5e7164420792f2a62f162c98b54f583de53d2a65c29f299525362c9894ca54b14f495253a58a664e92921c3bb2485528e01c94a286130ec418454b7879e52daa22c27b28894df6a10937c910b0ddc44253858a564e12919c3cf24654f6e2a193da8b7316242dc4473880a11ca467c18f119d55ce1d9956089df18542774bf384962fca069c09f01a5515629e9454a6ab0d7c9aa41f983ca07e245ec02f117949ee0a8927aaa6f14fca9b54998a92))) (q (ReplayFast.packedGroup 6 0x211c1f3567f9dfe3fbc10f9000acfb03e435d80e91f4959ee099811aacf314d4422884d0343483c91f81a0acef0a5c2485675908e46bc97e56738e1649cab36c6db24e5598608e960ca5d31c2c9745657a5aa3082b2ac39712a5592e0a3964a913f449c44f564983523d42b0dc13d25ed56661e081bcab1f10d422847978f2e481c916558b8c22183c920543d9102200c0dc532b879e59b2919c3cf24664cac3ce542b8b2a0e7433e8953280b4b243ba5401a5aa3342979c6db09ed468e236940493c71c9c2934419a6de4764b3244158df64f1a209c52f2879101629c92f282d70f8c68281b0822f106420283bf02560d84a00816b258a10541ad81170a9225ac08e96550856104cac795992346063c1cb942b0a5e163c06d95890fda220c65e84e913c63452472c0b7081e2392a15cd8901b602dcac551a3983e30f461591a301b614e42c59589285556661df83e3108a036cac4558f961e2cb455e8b1b13ca14e40c7901d11ca02ec1858af288270f7417a82fd13ca2bcc1d59038822f10640b5835b258a50041b08219080a0efc389812b205a07ac08b882d0f522014ac795990826036cac488831132586c46483971b4635d4695858f03fa54e47f786db03f21392b0dcc4321da30f2209c713166624e45878b2d0a6a43b42c188991136483c32493a90f261d4c3a886ab0ba61b9420984e4ab330efc822871307c641044228383241e562480982e10f25563e1ee90410756539617a82fd15e505aea00835708320d8420283bf0e2604aca72816b154a036cac488450fda0f8c1ca8b51031e0e5c0de8b87100607f4481832f0f2604743568cbd1762130c5d454e5a8020d5c20283bf02562efca7288992b12549606d8aa4a9cb23245a8416b825650041ab83dd20820eac0b55401a77e10628d1cc3d183e103c61549e5965a2c3c2078b1a93c71b6ca9c41a1a8664ea208dc1a10235106620283bf0256468c1aa835716ee10642a4896b17de04740c784d119ba278c3fd81bd01b62b824f1d1af197a2b8220cc12b23460d541ab8b77258a339429789e513c610141df871319d643b42c18899113644c490795890c924ea43c985610ea61d4481681bb022e038407286ab029620cc41a87ab29ca18b420c84e4a347468c20283bf02560f94ac89599108a213427f8147241e48fc9d4855309ea44b45df8b770c7a134c5d051a3880a0efc389812b2a4a468c1aa835707ba2ddc2a492c512d633945f7811d0b1e063c0d787ed241e562416b8792a34744b4a928405025650040a3853d2bca3accac786db0fbe4c9c08e8bef234649cc6725525aa4a0d541ee904105ea0eac0475525880a04ac81b836305f233acb358b76822f0c4c08b8314a8030be45bb52b98aa206c220ac07f0272062a202c40506ae0d541a8841502564ae40c792d519e22f1c1ad8549258a0eec6bf896b1b5614e408e8b3b0b1e036c92181bd072e1fec6998649280254e295ccb510f3e312a8b1d001059e3e9a202d12d080a063c20a812b07764b545e3853d21fe04944358daa951f224446649538b2602ec0d844158256105496a8db08faf010404f82ad2a4a09da20ac53502561f5c1b1879f206e0d54678835b1afe4b146d590ed1136192444c91310b062a34547902d1896063c1dd81bb037a052c0a68313106603843d58127082a43723ebc12b080a4b5438a8bc6880b04ac96a8c4a82d70bd45c3412b880a04ac71c816b2c3a240c4278901236a23ec8f791af0e960efc2d4818f0736233c2ca81b12cae254c0dd933f037a1ebc1f186e30eea00ac04982990296121c294c12d0fae03020b5d61d120248fcb3388fb0c9205ac0b092c5257225ac7e48529187240b42c686e322c6139295cc11d2cca30e20b5d61d120248fcb33902d03d605ac5a6416dac360f82095c12b080a05b4622931f166905b63cf816c8fb722b408987da825714d4a3d88a5109e2264898816d258a0d8c0aa879f205a04ac0c7839b0f36410408e819306920ee41c181bd07c60b24809412b8a6a51ec44d86490b0e058409592b9187d04ae456811310661eb4095812900664e12b21c6630d0551de17e810aa25b0d8c81b471587764cba0b6d12d28ee0d5c29e81472c8651ec44e889524c24c9c0b68025206e40b408988ad106620d43d68843025e1b8c9c290530e6a1cdc2fb8323089a1c547f782370c85590e20292d5188951deb24912ca3171f7c8c5512d880a4b545e0912d16a5458e0199162a25b14d4a3d889b235e161c0c7839b036241041d58b89016a2a9a446c5f903f510162028549111a587447d864909a244b42c69476a25b1524389961d11f646bc48091b52c864b1461284cb156e44b461756438e960efc1cd85952cc20d448fb5477a8ee4ae2446c405111a590c268858d0a921e7c4b58c2d023a4ae4441930b0996134c55f8c37222e30828b1c1130626458c0945643880a22340c786e30736152429791c528ef04744b551bd875641024b5c36323792236202886b111a1e7c61f488d90d610143cf931f165d172618c85c903f51f6e3ed8832880b2234b0e8901236a23f493083bf080a0d5c0a395e502d63acca3b933f2c861b6c08e818f072a58344b5440589a21012943c39906060f8a4a9c18f073616540d892870379101644696732c3a24048da88fb0e960efc20284cb168e2a4c8968b48880b) (q (ReplayFast.packedGroup 6 0x2066271917322ae1bb22e4c819101220bc2e4443d82aa153421e4f239e463cf41708f4caedb025cbb5c66504dd5da6796915f1e815d9e1828cdcaecb045c55d57638022002c04454ab855e547aa4ad0251f4e03f47a84f53a92a52ac150828b1ea55d86089812caa3700a4a8d8074aebf15f40e7465b8c16196a947c53b251d57a603695e8aebb0144a35419b8336071abadc35f2eb30d141a497578c624552baac1d7256947568ea9316ad4b4c2c898818f2d4948162c992732aba04742069205035548a607483bb037a48a4acb48eb830a23ac0c551a9877e567c17e91a8856f0adca91515f8226138c36a812d22be1bbab61c12d2d86107aba9c11302515d4678b844d219d5d3e24494caae9b160c2c285891849546ea8d81f8ae971624a7191af113616eaba4c53527015aa60c783c12d515d1e05c9745a1d65d0ea4e8108ae4b46e493954b1ae4a52c2a46c3d1033e4f5c88285252756073a96bd135105a539c2e68318814706240c280510072028a859d0b30e6242e23bfc59f291a4b5c3bf5741809a008c07d8074a6d304dc9394f5980a2021c00580f29eab3d647aa467587a2067c3b085af0ce912ee25d93688b0315142c0573f83ae058ab9ec3c32e760e241a2832f0662084c10881370e1a1bec13a85eeae770f0ca9e52db8e960efc0c7839b249a0f8c28592daae731e7c0ec57378a6a16f20e0d30b241e0702b9ac58d07363c12b99c53d06ae1cdab36c11d2cd95b9e31791370022505c10b471b8e3e1c6c2f791b72dcd4e6e35c939aae63483c98586ad2c2f585c3c6572f8022085ab96c54f0e815cae01581a901795ca611894c6ae4f024c060408b80aa091404554b19fc23f8c11d8fe89eb706a45fb4f599eb23d6c14782911f053d6e7ac8f75053652c27acc29d053e0a4c7b84f559eb63d647aa82a129613d6614b8f589eb741a47ad829520e15c96b928231045a40c2b92d01f046a405a033d18700cd55861db9560ae474c2c8988cf2896311b406f84b12e43489487a455983a605449b541c1896612c428393c281ef15842ac80f703815c163c9929709693b4635683bd05fa3b42a1ed1e511325c14a1e4795837e06f4284850b0abe158425a92970f295c7e9ac948b2e3b2264b2d571b82a2074c0e65719804617cc2449717889a106ab8ac66b22f55c4e09290fea8335064199571183120fcc02a824b042d44660e8815506d24464040910eae1f162427a4f05824a3c12b7fc3bf2dfd557e0aa872106e2557ab7fd20f22625bfab2dc1bf037a13fcb2d51e5a61644c48f253f5860a4fd2a45c7ff291621fc27d84b2a87b16ec2de855128795c362c385baaba74d6444c95d2ae170ea490456c18a565b026bac5351ae94c5e29693168e8f14e43a3553d83da54f2680c58f1a01217e29c885eaadb161cab653af8a5a4eba457c1e9115d522629980dd291111de23b8676ae131bfc92356fb8a865beab7ec8992b3f0f04acf56fb8dfe46c2b7bc3bf21da1ab4b7d559fa262567cb7b55d381ba5bf42de85550aa213ec0de93d52ba55c1e0529670a87b13fca1e559f81b6567ab82c5550b7550f606e943d0961522621a9488ae0704749a95701823a235a92ec3bf24b95bfe0de81bf0ac21412b7ec5bb26b2226289dc0dd0a6616dc21a889929124c2c89d542d8ac250b442352dba5b62112b7dc8992df344c490787910f261584aaa5433877e211442690f7241e48fca198504adef483c89883c10a0a48d27acc2991eb1334e56d806d19a55bd63a58774ade30f04b784d7da5ee35f2b79ca8f0dd15bc63a594c12722240427f923f28f54e46a60890101d24e42b77c74b0f215bb69f384aea67f48fc8da85b50aaa4cfab75c54324955ba61e094c0adcf193c39f5359a61644c406e81bf037a14249ac56e58a6e51eab71c2030e1d59a61bb83f4834314d40d046a9a4e2051c29a87132b1a59a2071c0e30d524c8ab70c0db2c3d5b7e28b834eadbb0eec8be56db9a2e07f466f56d985f6042aa68c1fd29a15b5e914844e8893136c22456d58512422ab69c2f507c55b461818108ad775aec48056cfa27e186443c842ea833506419755efabde2262b66c07921dd5b2e8c68088ad931a7c3c356c7828e54fab62d10b0ee95b0e3ec8858ad83160c27256bf86060c1404756bd80c6061ab5dd23f0b79109e21384f2ad734304864828b211d5ade1868276ad6b03a4592527d80da49f2b59c8551165479606e91e50a1212cab58c20705855abe0378454ad5b01b408556ab80c643baa44c7ff226221fc44c9489095d5aa60de82ed10461ffab53c58509ea2264898930b2d49473e2f7911d239d5a962368cf381ba33caa45c7ff226221fc44c948a99f7162467d94e298c3318427456a380b242a2b50c0e1264511062208526ab931614ae4569f8d564c8ab4ec12509d1578e1db95e2a6270eb49894485890a55fab4dd24909f215048a444318c2210c2b4ccfef04364002b4bd1f72ceb59d41f05695a33606f2b49c8d9206d07de2ff81f6ad230eb482044ef808e13bab47d67907c15a361d692338e5248cab45c8ed07c5236681283dd2081068646c81a111c55a2630c842ea54720b495148c190822302b43c4f326c24922b42c8992616494a980d2d517e127c631e904c93db27b442647398e264c0439c855313e14c063899300ad074f1c3468786ad03) (ReplayFast.packedGroup 6 0x1574b0157c386ae4302be0d29b0ac2589abdfc39b2eed5a762c7969caa7f0d5c9e8953ea6cb478c2b09364af7b4be40b357bb87360f9a680c1250a623402bdcc0b72d4a1f248e656eb8e0a5baabdbc037010e5ed600880ccaf67163c09281aca683164c9a057b18e965cc2bd7c13724915eb62cf857eaadb063cab657ab89fa13d29fdc46d086a4feab50c7332d82187c2fb96a0ad3f153c1be8186a3bf14ac2c491df19f6437401780930c025a7a58fc5a10d3e2c7abd4c0df03815e9e0c783bf073606c43f69131241e1114285936caf4b075c2a48375027a54340c552938a721b8c9494d1f8602347abd1c07f030d5e8606d9598af3f1c142c0579d823a32f2950c8c906aa4a82bcdd7430b755e661f3810b06a25af2bcbccff22665b8267bc18f016e33dabcad6a50fd956c61d295b0a8fb02d4a3e5179831e232444c9131037a0384222814d0296142467f889d24c6226c32491af0b1223b43cd83e107c606c4093844f05ea45e2bc9c0b5021933fe1dd8cfeab930ef4ae4579181ae040aac8c14706ae5642bc7c7d110995e36305873c9e4b152c792578b893e5212b54c0db2d515c6e0a8971aaf1307bc1a257178bee5c5abc3c19f0ec20f441c75785877e051c948572188da5c8425757838e261e4abc0d0d7212e5dfe16e907cae23163437192aead971d2c1cc8cb5275147561a9812500e2475290cd21909e95aaeb9d8330ac2f1b6c92b43b387860d141c48331228e0fca09fc3b30e1659ccaae8781027e184424e953b89a610b21bdc70106f5487690e863aa8e703ec0b45463823a49ca92bc3ad24ad513e0f88392a88b05440e35415814e03ca9dbcf3f01f63bba988d143018516be2d7931080af054c02b53af853e17fca27537b85fa063c06d956aa57f02dc65e8103023a5aaa8bbc3bf031e1d2c1cd91f70a162742891c0b71e5541c687e815506e248ac01c87210a9216ac891806909a6159cb655065acf20f8a82fd05f288e5114841505fa0ca41c4140905ea0eb4304839821d20f906760ce81c696fb436439890d0965f103c9d74b2d8d1e2df2595c5a10d3e4f8225ec54f0e3a05442d881d3256a159c2b5856d0a4e20fc25e81c6906f071407a441d86ba20dca7b417d804a17d422684e3083a5acc322417182fa05c42934b29804e539c8bb90e695fb17fc14f94c695b70754a314acb8d5a037c9db878c956f14e4931926125ca1cbc9474a9fa616483cb0b492992522bf41e1892915fa0e9495f937b12522bf45968b2903aa2b2c55b818f12562cac83a8a9f0a7a0e94955811d078243fc1ac941715b52cb683a892915fa0e944958b2b0b6651cc96a8b2f06be0d1498483f507120e348a38b2d0ec60cc49d1870f078217545659255277a0c248aa5075a6f624a457e8375074a5c441fb83f5282a2b6c93d8acb25561e24a9d834502ea0e243ad914707821e143659074ae2324a41e18afca82b24a457e83c312522bf41ba83a5282956d6138801eaa7724a457e83c3074a0d7c9aa834502aa0d243959711165a1e7c597892915fa49ec565892b1656075c59491b187824e8a497c3c10d5124ae4948afd125e24ac96c83c3240205541bb83450e424d541d291b107ee1d1438194730c5654ea906c72107860dfc906557383b60fda96cc54712522bf496c87890b854b664948afd06ee0e942a381d707864aac390834507ea004c3a2824d2a054a6e1ce895296130e7433e8f828c4f151c1bb859b076655cc380929b0c4d2bb61dc93a8925b0ed4ada4929a6f62adc58488a5109e227444a8899241e44c496c8767162a2ca41ea8929125a0ef46588acb03be1114b7f96f9265e13fc285850505ae2a7c3a883e306c60e5c57686972ac22cac8be8adb2a720c2c36d902122ba1ccaab0c6972ac12c26bbf8b15165213d429a8b2b0e4214dc54f83710a6647ac584577f962a2ca42c48ab6a5b34b5459783bd165a2c545948929125a4b64bbb8a9f27462cac1b8977ea74714d49d1577f962a2ca459692d5165e0ef48f986db125a24a4bbb8a9f0b0e1c842a787430cae195456d8b0905f214cc4f6c9ed07c55dde1de874b0b0e14dcbb884f524d6226444d87190e2e483c8f787910eea1dcc35394338bf62a3c37652d9a8662cb258acb15165a4b5459792d915962adc46792db0db65ddc59587210a8e0be49ec8adaaeef233c36d839b25b61d2c1df871323ee0d441aa8adb2a720bd4576537ba5aa2cba07bc5a9086a03a407b937a962b4b6458a8aca8f9b074c3e65395a72a17ba96cd34325b15c6e0e985492eee5c6a96ccab7153e480c595835725aa2cbc3898cb1165a0e6c96c52018e424802bbec05f042d5dee38e93dcaef31c74b15577781460722bbac37d24555dce0e08898a8670e6c55b53c1908a50cc476920f09fa4f02313c7830e7e1d043138758aee31c4c1ab91f6aedf43548398287212d5a1e2cd96298d2e2c7e3ad83af0f092c5626884cb162a2c7aad7c7ab1039379e3f6930b2c512c5658a846d156e063c2d48b15156e166c3ad83ad28b22bb406883970176379c05d859312a61fb43f9856310ea1d24ad753fb8d5a4fea98ec3bf2df24c72348c6910bdd57c68c79686aa1b165c8c795dca5371c0c303873ea2af100494d479d8e3a1e727a6c5c70b9e5432669c62b22a92e6e5cd8cd300e201ac5844b9babe22e6a417c45f0851))))) (q (q (q (ReplayFast.packedGroup 6 0x1884a6d9276825b601c7ef8f9d1dda04b43ee821904b2090412a900d1fe2401c2f9862116de402c30c8049085e138495c90110e6253ec19390090eda1bc4a739135119953ee95c90110e623ef40b29005083b044c20e52b98092186421784e109de3ef4802802502ca044cbb092d70fa92dbe09698071fbe1f7412c900d04823fc43108f9d1dda013c2f98255200e0864014844d16de402445390111e7b0cb47de8cd7a00a059408987b580ee4b5c3da48a7889a17cc398876d0c8a22cc45394fb20092dbe776844d00520ade19383291f7a404415b91728fbb601c7ef867904f244fc80587dd201a1834a91820b2ce63cf4022832909123ef480882b722cd1f767ce8eed300e3f7c13c913f201619e422687dd065a404419383212012401c3b6823f0f02335a3eecf9d1dda601c7ef8279227e402c2268029025a19e47de825d2ce63cf415b9718841f013c310822b041d0ade19497f72021097689f900b0bfa573480897f722e504b67ce8eed300e3f7c33c82791496400c5248297201204b415b913f201a402c193831b089a08f47de9007031605945b7412db00e3f7c801829720120c9c10c98071fbe19e45258a490082400c14b9009065240442fd8f9d1dda3ef4012825d20165a24270831b200a401c08986d502ca04b43ea87dd25ae1ec47f886ed048e4ae212ed8071fbe400c14b90090652404412e97f7862e401212ec025300e3f7c801829720120ca480885fb22e6459c226867d201a0974803816522be40127ced8071fbe19e413c803b2fee292c8018a49052e4024c0a82451fe20b3c7ce581584f20ca4808913f20160c9c8028fbd062e459c2408cdeafef601c7ef8279007619e478882570c2e1864808900b301e59cc79e83272fed05ce130831080a7014c0b98084b027021cc08c0110195603ebb180cab01b120420d580b89020342c04c077009a3e764288f9cb00f0a1c80958059fc60a1c8035803a26a539ac00c85d0f7a01dabffc0770f7a210c3215673ace63d1479e828b1e955ff67ef8feb05163f92bfdc4e3208d5fde7de900509c60c5c45e4f1180763c42bf9c03d0ed55fc6bf88fdf05364022bf8c289050a3f92bf5d6db1849536ea6d8644ae475c8c05c80bb15255c8e54e80b5168d5b6e05c8928a5534aa405a80b918515a6e193969aa92349f43669490ace759cc8078289207959ce150828d201150be829904d0e6240da95cc73120194aa658c80bb157549f66c791799ea2409413f9012a2c317943504d8f84f203426b8c447010d337e13c8a4b01a2292265bc1130daa4582525ca4b05320a348014a4ba01e09fc8104a499e7e3d2c1408f3c91db1e6c616487981ba063c05a830302121f243e59723235e4ae23cdccb717564aa464a818f11da36545268a49149659cc6c5852f24fa363c4648899113a44c444a815506c650bc3cd811d075a46cc19783330db61cdc1aa8cdf10f254f46b883b922f150be65b8bab25523254b398d8b24fa363c4648363114a213c2978395072e345c1dd917d19be5b6ca9c832f0db65c0a93ed2a9192a59cc6c5858f0a5e063c58e97eb06a20d5466f927d072a0e5c68b96db2a720cbc36d811d285e33fabf5ccb717562c744768d950b365fac1b190c1076e345c06880b51efd5fae1cb96291a2d59ce65b8bab11da33046ca527da5525fac64a4cb7a55232540c7853d2fda32dc6b892a9192a051c29e835711da3654b398d8f24fa2c7265bc8ed1b2a5fc408e8125196d5fc629e92a9192a063cbf6c3bb2cc559ce0929672acb30d5c1f252a991da32c46ca48ed91da30b256ac125255123b63b397f315aa23b45d54ad58ece0f5456a97f71b1d2b561cd8b1d2cb21d9c56a8c9502ba0d5c2ca839b235e19248f788311b16067c1e693d119be0d84bf891b90692212468b8711112a02d4b99966d03554f461ab830500d60f9c424889524c24a940b3966d27a123b63b3872d07aa5fb464a81d311da363ab2cc7fb108e226c4648d8f2cb22eac0e98c95163a5fe60c78cfeacb30d5cbf851b9875607f41b0838d06621d248dc48ed9b2a35346c98c2d0736067c4768cdf2fee2eac1bc8b1d24aa0f3406b97d11a2e0eaca9c838d0db65962bfbcd951a9a30b41cd816106ae48746a683bb192a16ccbfac1e323f15a2e0c7839b0b125a2a476cd951a9a30b4bfa8c95031e0e6c2c497f711da0be41f157f79a9a5fd41dd8c94afeb30b458e8d4d1b2a0e6c18292a12406364a65bccb71b155fce08b91f919295fc61f382fd16395fbe0e9886aafdb0e6cbf5c18f24862c7256acd95028e0d5c56a8c2cace7362c08e9672afd30efcb7c4ae595ca07e2bf3c05901e5015e02b9508af975f2c98b57e5876a5162bf1c1e303be05449c457e180da0412b65c3bf2d95123e05c867d091d4dd63569374ab5711b4ad557df8d5a5dcebb990ecafbb52749fa57db8a6a1c4c2ae855126715f66356843508da5c12bebc71309595f56b3c83e4a2d714bc371871322d55f4e738876d1cf149360c7924d07c6142c4228847241e46bc97e878eaf271d5c9e3544d8b2a0e74a2653c385ee5e4a256c5b70d5a2264985920f278612b2be8c589016a0c0cbcd57cf824a4372be6c3bf265d57beaf7863aaf97220c98580d8af931c749eb5253a52e494abe3c147031e0efc87d57c5911e1dd2b01c7f30fee21d447a87750ee2) (q (ReplayFast.packedGroup 6 0x45ce0c79169af2a32f28afc1d907aa058a8acc53b250543fe21a9784a0570eec3de500987a64412802c0dd086a051c9fb928e9fdb20649cc818a9fbf1664baa4fdd8a7601b49f94fb986ae1ef27cec58f0301019e8ac80669f3714b4207843523cd3e660c787769e93063c2dc919b03753d0e39085268de301bc31b86f09e8344344a6438b87160e4a79ec2532a093c167fd82351fb93bc606e948926b25c7266fc71f0c961d1266bc5ad0a4d2dbeaa58330965f026c8724a4b8752484a524cbf5081e2fda475c0292e2d234e3588676896701b421a80df0216489425948cd8372226427f84f4914f3f741188ffa9033011c21547bd831e14c4b8946f7a97a1bfc2cf8f01274d1bc62c58b2e8c8f56ec91a45cd83aa47e220ec58f1e090fb62c98cf6864f063c87f431783b221aa12ec59f0eaa1bda0bec4352e4105ce17e812d8d5a12c2012c04d089a01d4a2e8646800b127c9824001b00e3fbc0029047004a04b40008281204a09e430c913f04320ca4193828d1e2209640b98ed91e863d247a78f2d1e821cc40b2841c825b001400082810516601c33c8279025a5ff481c901904aa44fa0b9c49f01a10016c038025000a04b618d8fee800b601c0028fee80ef07a404c804d0f41001603b8005004a04b41938329209640c40148fc702ca40ac27185fd02e504b603b8029004a17f4000828d05020c9c0be8f431e5a05941948f4f1e82138cbb48113025905f613c8327005217f4a91832904b2405c7df9023202a059427181738226457c096c67d2d8501de002802500020a34140827916de01dc7778ed92a923be203bc2792a3e3d24194904b064e3f1c0be902a800b0094000828d0502601c13c8005088e1134096807706363f8477483ed02e504b61938fe11e723ba401f80cb10a25d8c7cc82db11a501de002844d088e0004140980700ee3ee47738fbf04ae00ec0468089032601540a9834a80ef601c7f78005089a111c0128001051a0a0413c832900ee408c77e812d1e9d01de002844d088e0004146828104f201dc77990171e8604b612b803b301d01de2718033000a113422385fd00020a3403b812d1db23d0412b8317011a107c0b0867d2ed104b639884e3008205f4778825701120234475805502a648ac2a2812d1fe905f627180330bfa09e418b980b083d01de27180330bfa00041408679202a0c5c66f8481083d001601280010502601c0028fe106520c9c18d90231f7e01dc80b4005800a009413c83a5062101de398825c800b0004146980704f20014010802900ee234c0be8f3910a20b6c7cc417d80ee234c146825705b6229a03bc28d05023f847778245119a0b6c7f94005804a0004140980702fa173431080051fc23fcc12182450652405c3788eee800b05f431085cd004a601c469807704aa09047fb8329000a3ffa03bd80700020a04146802502fa206431088d3009a173410c85fd04f23ce47ee8249300a01dcc05841a80ef21743de807702ca3ee419580051fd920665248fef0c4209e41208f3b10323e6a524c6210b9a3f844668ff3114e090c19490170de30014811417d84320094000828d0502601c52586f114923f844668ff3114e090c194901720461cc40be83271f7d292652586f1043200942fe8001051a09e45b7824114923cec7cd86450082026c45980cf10aa60325b7d8071fdd292e01285fd00020a34140980704f20b6c52588b310aa106c2408b6f19ae09040688f3899af034479d4b6f80020a048124a4b843217f43228a4b1fc23fcc1218329202e1cc48114a4b9fde292612a82411fee1cc41948ffe91a7234c77582411dd1234e12582571fb9233613c8fe11e7e3e7c01d88508de30864000828d0502601c16d86f1114e409412b8fee914f09e47748ed91dc2206602088508de31bc43dad80311611bc62fe8642804b0094000425d806617f415b881910b6173445b863e825b08a4671402585164102002c7310bfa00a411f8005083619f437491690c8d001642d88b70c8d0006c03867904f23f7c0968447000a402c00090070de259cc80482972006095412e83211f790006002900b0bfa04b422398071fbe009433c98071fbe04b42238005201617f43da88a7202209e4b3990092a461db48068731200a1b5437488cd11a620b442d8a4908360004a7b4a498cf209e4c05967284bb00cc12e48a784f2185c012820b008259ca3dac005201604b422398071fbe08643789009052e400c12b82411dda3fc4014804f1e7a601c7ef86f120120a5c8018259201a09047f88621000a402c12b8eed0432229c80846f1800a402c2fe812d088e601c0128fde856f00cc8b94025856e0c9c0198fbc800b04b422398071fbe09e430c913f0432292480380251dda547c7888245201a400c7f885f30c420a5c321900911620ca489a882d2022401436a8004804b292480398071fbe09e489f8219025a111c3789011065a0ca47de9009200a00940b282970226400c1208ff1009e1ed2524d8071fbe09e489f82550636400c14b90088de3601c7ef804904f244fc10c812d088e19e43788ff10482091c5259003201a292414b87312012191c19388b71f7a1eec012816530111bc6c038fdf04f244fc10c812d088e013c3788fbd004a335a3eec11325ad1bc62fd98071fbe09e489f8219025a111c1939009052e400c12c900d0e62) (ReplayFast.packedGroup 6 0x5d0c27a48b98ada22e2913c59f2481484e1dd925519593f760a38fdca3ff1a4cad951198bea113415b511587ea0ff4886c1c52be534ce1528f109a5f1fb44a64d2b805e030a692c0fd1db1218604d946f28d512be21a840f08da563c43084ae9a3b21d42464d17827a4b0a37bc6f7080e52f268ad47b09fa4db237bc5430ded3436999928c99af0dcc1fe4c6fa80e2402600c8ff10fe03625c3c3e525f24a3a579c3ad24112a3e05b848c86cf15248d6413f814604fc96a8c0315e60d9c5478af50a92166c5c3934318e12e1e6608d270b1e14bc03282fd02de0db40aa8a011406063c06d8cff24861fec3ff8395235e19243e792bf0eb61e6c7b781a909d21b6caff968295e70d9c0328a8f17120d5c57a9613196231c21b3d4991712300c5478af50b9a31c40c7814701b606e43fd87fd0ffe46bc93087cf254a023c1b384d101a2345c05b8cbd1efe05940824a8fa5aa496c69849fd8df25e4a09fc0a30b3627f438984d3027e526497f806509a20ef426580f5151e2b0c5738ae915d654d4bec4a8f877a1c4c5478bcb17ea2fdc5fc80db2fb12a3e17e80d1077a2a3c06d937b1f5e0e54366954e951f23e463380df1e5504fe051813f0eb62a642cd8cb1283a0eb40ec80650f0a0bf4366902493ff43e4bd049fd814604fc4fe933715e22ffca4c806509a24bfc689928118d927f65c291c713fa0f54b7d816293fb2e145a083c902dd191e3ad8390827f028c323813e8fc35a74be786ef8c025bca323ccb102c252246588d03238e1bbc57882fd0c8d1bbe1ab8cb10dde49445618eb3277e023a377c3570e260bccac884cb15863b44633413f81460584032813f06be058c525464798da2bc406d959f00da583a2ccc53d264e59b439b44558b9a01921e4c54703a31c8432b93e281470f2403281d11a5617343f08d2f0146191a1e4c1d11a561f8469792d51a661c4c0518b8706ae0f2463781471d660efcaf29593011e563436d83950fbe583408e96c68793074469587e11a5e028c5c3835725aa34cc1e683c906c20ef486143c987920e540e88d2b15e630043f08d2f01462e1c1ab808f2d7e01ac9e883e71a4a212409292c6879307446958af3033e49541e687e11a5e028c5c3835725aa34cc3898ed11a3a03ac97741d18792028c5c381d118de300499786471a5e472c1e08d32879330040518b8703a231bc99783bb00c9074605185b323f24ef40f141cd83aa21aa0c2ca8f0ddd028e0c280a308aa01920c2c1851a5e16646958af3014601948768cd718de30041b188a5261a22649078151257634cc9fb83bd016e5e0c68a84c52a51028e66b8c6f02a2166469581850b062bcc4ff89fd03a244641b483c9244e073468680d7014616dc28a88a5069a4c3402c91150272062c031810b05e60fea7a0c7250691335e0c285991a564a1487641858b32061469289ff13fa47fc90981de830b49ec0c244579e8243aa0c2c0651a4a115c0c2485f816e43ac88681aa830b16646958af3180205440c28d0d027a4bdc88d8b7b1a2a018cb5f90eb293a526a22bc0650b3234ac5798d25180216240a881851a1a0d441bc837d027a5afc69792f7197e34541dc80b72712035cbcd41858b3234ac0c294b888ab1664a7d8d2a830b1154047836d250a31bc0a88af3114a4c342a2845700c6217c0c281d100ca495406b947690bf31bc0ba91f888af05444514455a50a31bc0a885991a562bcc44e9263112a14cc2a284d900de335c22b8455081a1c84697885f0db613de09e84f699af18dc31e926d1a5d115622a92e50866335c68e528595e6226496a9284a4270da42a283a50f1204f4b9e934709e547fe9628d24a2bf0da49a64feda4f601927efd7e923fd3dbe0c797968b333f7c2cc81d31fda1f846978fdf180213440688d1515e602dc2cc81d300ca3dbc6378549031e567c17e80db0f921fb495f4f6f95e6019404796bf06aa0d8c7b74fedae7234ca7efcfed1fbe34527f6cc0103ae340c22384812f4a349420783751fda484c57945998a921662323d5b11a661c4c5798b870a7a31bc0a3864725c234aa323d54b00ca0e94ad88d3315e62e1c637814713fe27f48af835f2e7a191c04755b1aa960194919c3a52465552e5c38c6f028e552c579545d81b64e028afcc6f2b6234cc8af945cab632bccad88af3170e58540b155b1970e340c223961500ca56c41b995e8aa970d5c8d3545d9a062e1c0a3954b00ca0d5c1df945d15e5552e39683a507860ecc1af8389068a573c1f98277228e002c00b8141065d53ee6008af32a9647e463780db031e0eec0de9131113253eaaa5c5b307aa480c0ef54fba1da43ac6928d1529b704f4b7547e18fc22bca942d59f1a651f86600920318de1f84032928109a23452940c18f233702dcbcb47e198024a140ea81d718de457c5798b872336536c3f084d31a191f860c7853b22b24fe43f08d1d235e130c94052858a8e16666008af30b8616649428d14a9b704740928d250e0a49caa44c3d503b15176b05928ea7ef0bf4b70810913de31ba9d3d71112514d3e4378490a5af1b6c2c04d0389a6340a95cccb50f214a0e1ab8ad48fd71c4c76846df8dca1b7c3f543b386be0e941d95281997a3452681cae717ea13449428d02a4574a048d65213816e03447a351e78b1e14ec9a797cea337051cb7d8b868ab7155c286855b1a41))) (q (ReplayFast.packedGroup 6 0x4d8a9bfc0dd1f4d4d8e29b84f5113244c4007801d028216cc0ed8015010e4d8c0a38d212276063c4bd5363935a25a44dc806d024a3b9a9afc0e92b314d5e0aa92008303226c8d78180a3bb101c8ee4181a87e0f5c0c0534b87365bd29a3c147031e5042466c8cd268e24dc4ae8991001e006400a84d109a629140668a31010e02dcb024adb833e2b6a9a3c019002a03cc9a3925513854d1e49b88cd12ba29ec1ff80dd028e26447d2c18f26fe18ea466c3ff23be3e944e18a7b126e264446686a32c5a1ab454548cd8b12063c06e948b23ca23327d2c93723be270c1ff80dd002a00640788fa503ae28644c882fd031e33fc3ff87cf21ea13445224fa587fe03742f385e3268e2a2c35d8fa4a68f1524aa641818b12060252ec6e314b94cce05b97b29f8b15042cf840726953b5e03680b71dad3bde0078015010e101c00e801910d605047e2897b2afa243c207806d1ded3f167e2892923da28b27e2c407024a3f14796840f016e2482966c985125228b403697b8a5871a5c368528d92b21b8c4b1528594e61b8c548525d8dc628ca91dc4070e1655727dbc0dd1f6d254e236859312a602ec9f2494b93aa252a8d0d09721560a0486a519d8b3a4ff221bc46d086a10da883c4db081215142d7507b824a3e5a7a9d537065a557276bc0df1dad318e1e9918302ba5d7a52bc0df2db12756036806b13a92956295938294a7258c0368a32949f55447a94a0d880e003c00e8019002a26e4a5e9576934728344c685950b1e268a506c587141928deaa9907a941b16242c1898093ef449cac749d78b36151c97349b198c641324d1c40714fa52f452e4981880e003c00e8019002a55f4a5e899492af01b42574927880e27da3efd23b264d0ffe9f1892707fe255c4eb8a0d146e1f7c52789b11346294cb6392851301268e49389a324b62952527c927134629542cd8a4e94a31c849a34a37924e268c52a859b146e26c4527c75b089128de89883ff12ae275c5068147077e11144c049a3924e0ffc4ab89d7141a268c51b8a4f14a223a447788f522622254427910714a61c842a393472586050c4d883bf2fd2597c0df4a5193ae2834528839b1301294651b8a4f0b1a268c49389d7141a467c3718a530a8e26048bb92e1136128de20389272aba1b6c4d183ff12ae275c50687051302294c46587130a7a4b324d1c92707fe255c4eb8a0d080e0d5c52989a3149e27de382955c93470ffc4ab89d7141a249c1ab8a530a8e1c8496189b1077e5cd44c0492787fe255c4eb8a0d14a214dc4938a5713462954a3d889d112a27dc5278a371362441c9018a52a20f0d5c3898412946f249c52b89d7141a0ffc4ab8a3714a127de4938a5707fe255c4eb8a0d14a227dc4d88a37af9a26024fbc9d7141a38f44938a57134629541ff895714a214dca3d8899241e1d2c0ae89f714a628ae1de93a893ef150c390935e9347249c52b83ff12ae275c5068a5113025f349994927934623dc1ff895714a214dc4eb8a0d14aa51ec44d91ef235e268c4938a5306ae260456a8a4f0ec211240cf859d146e5f04a5b89f69347249c5298a5107fe275c50689b11346045e0ee811693470ffc4ab814713020ffc4ab89d7141a0d5c203943f220e293c08e859f26c5249e52883ff12ae5dec4d8892714aa4684a3f8980924f26c44c083ff12ae14dc4eb8a0d28f6226c8d78407073616e408e8125149e150c8ce43ffa4ba293c1ff8a51124e2604203800f0032134c2688a2b146e03344d1525da4ba330452a525d87fe2944493898123be26c492e8a5713ae28342ca97a7016e134451b525d8812136c1ff8a510a9216ba482c70509ed0ffe1ff8a5313ae283471e954687ff26044648899241e0ffc48289b123bf006400a91b381e64952482ca5513ae2834b0e879f14ad0ffe4eb8a0d1302232444d8649113244c448283ff0eb64a3422489b1031e05541d68cc10f3e0d8c52791b314ae0efcb7f925d2fd211143a88753029a052c8ef88c9113a225444d86490a6a24141ff811d024e0ccc36d96a0889316c40cf8448a66732c44d8528d93ae26042d985a1196226c49468926a5cb0d8ca9c49d793ae2954203878926aa4d2c4eb8a5525ca0ea499952e593ae29549278a5725f2294c93d9499198226c45288a4f21da2264b18892693af4be42f585db0ece4b941a889d7149e1c3c9ab83a50665275e9df89d712ad4efe3c493fc93af4b941d292f914a6179c00c835913ae0f0c1c4830904ed4b969df889d112a4f4452793f70db64d5420392e4a77f260497c8a53277e232452853f7a5f2294c9df8a510a6a1cdc38993e3a5aa295a9e8c98125f21d9c2f584e126ae4f440928957074a0dd4a0c53d1a5f24f445295357a5f2294c9df8a510a6a04749ab53d1a77e54cc52853bf93024efc4ab92f914a6173496589b12872295a9dfc76725f24dee2f585db22261c3c9a6c1d70765444e2cb93fc87630ec488944f78a8a13da9a3c5ab0a8e4d7a97cc3a525f20f0c2b89546a5f30e9497c9333801e00740a092aaa5f3101c2a1870525cb1e2492052e18e424b0a963c18f283d4b0e2d8815d26bd4a3e1e094f0a51b06d40078019019a28dc05b81df1ea14a16203811d024a54dc5275251831e5034222456f8aea15bc293513d8a664b927bed15506993d8e32f85ff0d0244f4a674f579eae3d8c1438f7ca487) (q (ReplayFast.packedGroup 6 0x38242aa85612671382606c83ff01f24b5454f8d010e26294a680c5351332063cb878899226233fc49f4a9f95021c4c4c6818f14a74d7c87c89268c5b18b441a831494a3037c7d94a0d92c624ec4ca8a6b148e28cc5298435081e479a4fac00f002a021c00c80cd129e28244bb891f23da28124f5c3512675272e920832d09e526be51d86e3148d269e092935281f3477c07c49579132483c389892692a725ec9d0897e92930ef49d149278d5a0ef43c943c7944a29cc54889992506259a192d25d145906debf181ca81f30c9407c89bd01b20ffc4a489ab124e272c96a89cf036e0e6c4b441b7924e272c1e384070e9606dc8e04927878e0eb496a89cf0eb61e0c389892692930c941e1836912a61d6c1d489490ada27aa4a9c3a525aa273c4e580f9137a0364192836907fe0f1c29a8953135e46744dc86e32e060cca4a9c74b01f226f44fa83fe878f0f1c4b449498eb60ea41b4941a878f0f1c96a89cf0e261d6c2f38019075a249c4a489ab2fca0f0c13b838892934b544e787130db614d4464889d112a1cdc1aa899f21e24f144d649278b421e244d795c913550f1e36d872d0bd6176c4e5870f27fa441c4b48789139e26ac3a5839b23810c9606c80f9137a14d41ff83c71396161c27a8899241e0c94466c6ad276916be1af9418878f0c944a4800f003a25a41e389ad1f8a26e40a0812503b63f221e3c9bd12d21624beb4325a5aa273a0dbc6e309ee26e207cc1b713960eb443c818d12d21d6c2cd80f913560ffc2689459135e1e144d38679072e254a0dbc0f91356036420381b72a6e55748898969065625241cd83252f8506de06c80f91356136c20489b912d20e6c94189490a9216bc4e781a5877a5c4207cc0f9137225a41ff800f00320054889894909a2134c4d789ad122203c406680871dad03e6268896901b20ffc4d780f9034a134c4d641a5abee5f2c3718125139652644a440f98d460f1c0db40d987fe233454f80f912ae29448e589cf12d2134426989af135a28344e5874b124e26e435680d910f621c42c9846d0b4a103cbe5957f034a1232506c9690ece52642cd8879238628344a4818d0db634044884a51953e255c46680f909a226bc269800f00320334528894903b23bda528c5ab2a8d256e96a8a2492af255c3c4895a945f275403889209297252c48a49eb8bce00641fa96b7071d255e4ab895b93d60ffc4ad891f01ba005454f801901e203e420384d109a62814aa18fb493d7233449380f892af233407c8a9f07fe006400a80f1124e255c96c84d101ba26140078019019a448c51d495781f25d541ff8a2f1286243c29880dd13d625fc269895712f528be07c88cd002a2a7c00c80f107fe28bcbaa8909024a003c00e8927028203a47cb4a2f801e03e44669755003a249c0a08015153e006407883ff01ba27ac066912301ba41ec4aa49eb89a203e24adc95b119a03e41ff85ab2a8e4b544b384d3079228d44f58353200a24fa4adc8cd01f22a7c1ff895b0b56551c26984d107aa275c49d8963148e43fc519495b81f223341ff874b077e29440a1939090f316ac20584db0b364f4a1e7c18f037904161cb887881f3041407c8a81079e041446680f92f922a0207cc3ff0d5a0414704895b153e26f44c680f9142a23341ff944b145e03a40a3818f03721ffc43f935c9c13041407c8a15241a233207cc0f90f16041454f89bd07fe179c00c85e3002a59f207cc105153e26f41ea878b119a0ffc2f380190bc600540ee954701f21aec704513b8002408254fd203119924ae0e09244910b161427e85072d0a13d20dbc6ad139d041649588cd07fe22148ef810501be06dc35183ff153e1c749eb83b92e3e26bc4e5945b27ce5c3254fc6a307fe50f44d789cb139e1d2c2a541b7836e272cbbc8df9152106de54f81b72ef2273a0dbc5872ef229348e695d3289628d4299913b036e5a9a8e6ca250776574a54fcdf90e9626bc4fac6ad0a97161423694b3153e1e3444c97aa820b22142d983ff080e102426a854b0caa11a403180df0ece27d44d78a0d0b0a14ac4b484f5016e2294986810493eb101ca5e876723ba43b48e68899114a25fc8f2930d0d46041408580b505e64b0c4fa51dd93025ee451d51cdaf7243b444c88a523ca4c3435191cd021602e417992c312e53bc61d2966893470bf4258488587fe24942c289a3239624fc778927b078a24242da8899110a5ec449d4ef1924a268c1ff91cb127e24446fcc0e90d5a0f04a45879493470ffc48f89a312221614236890f031e48a24d1c5b30b6247e4aa381e2925723344d184071bf224eca5e892b240624441ff80e91de2247c8e597df127d3bc6901891107fe101c6fc893b297a24ac96a96f7127d37e600a8019240603c448885b307fe03a4b78893f277e3e9a690c96924f625da4d1c3ff119a16cc69091dd1bf24efc9c189a303be4f8c1bf85e3002a133c51a8ef122760ee40a18721069a01a410b53e3a7060ffc356943ca70716cc8ee8df9277e0ffc9c189cea7a316ecbd48898a77f472c0ef5383899e26b429980df0d5a4d74985889921da51ec5064df9802a00648ee80f107fe037c6fc9546a3bb153c97051b3823a5af2690c8cd2366480c1ff91dd12b243b444c9131128625249ac818f077234849b1c143240146ce466801526c600648d953638b660ffc4d191dd099e) (ReplayFast.packedGroup 6 0x221e9228887119548a69148d4ca51b005400c80eea4bb20dc0e283eb0996077a922c52d255948eeb7f8898a4575bf487644b98b5a146425c857ea45323b46c952119a7e103c6ae4f738aea0e421c3c51b06950e161c383849e633cc47b951ed81b65ad28f3c4290f4a5e328f2c2fd2b3e036cb0751df87f20da40ed51dd80da3c6a8e6c5870a6a50c49da51c3a4224ed28cec6e32c7d45a604d84b72fcd448e0ba97b5276144361df93c0a20f00b49d747398a6a1ce23f8c0350fe143c60119500934f14ac4d34a2f843228ba83dc5912b5540be2ca934a9f37029488648d38b163e6a3afc75f11a53f6629897ce9f6f14fca864fb585225ca252ac58514a922be14688ae883f181420f4f9783aa48aa794c5312d390ade30082b6811700ec0454ef78566552223fc2b9293d02ae055847e9daf131406c4e0985fa0bdc03246a5a2aa177c8bd40e38d4a038a6f3c5a12d051e5e3b08796800f10040034db98a7a598a630c52f18c134062c8938699f30d84a9e4cf780925b3a457c665115d32de2cd9458963f165ca364b15874a4aaa20fc035083d1e363c6929726b92a7e38f862b29a52976812903704464002478c59311e2157c2ae9405129923c62c980b70922591443a856111e21dd2523c0b7146f16448d791ef129a06ac2b0811d2e4928b6bee85b69453063ca3e4a0d872e40ba4d7c03710a125be3b193c692b700dc04f80ca92b31db465b47f18c0a51940fc479b8bfe439a213c59d084d16662ff94ce87ff31fc1e3cc790dc631f2192c303072e0f8a082c489219d03e62c780b3024e06b2078c1fd06f2098a06cc3ff01b203e40828599031e0c9407888c9113244c41e382ff14410f1e1ff80d901f2166419280f11192226489892d5078e5bc451243c7831e0bfe0749650822f0bfc95040f181b203e40828599064a063c0788117078e28844b183570f3640ac535479b92c614f42039537023a5fb21e3c32501e20f1c4a783ff01b203e42cc8325268e200c481819712b50f1e06c80f9020a166419280f10f364b541e39177119e0d5c946479b81b203e42cc839b0b2a041419280f1022e063c20395372aba047436d81af119e1fc444a92612a7e4b544b34117836a045c50a40f181b203e40828599064a101c0788a1514fa1e7c54088cf0db613dc46f40f187fe036407c81050b320c940da872d0bd600642ed801522261c3c078879b1442284448f86e31f6d1e6e889879b162a24ec37188cf0f3e24fa3cdd1130a9225641cd859519ee134451d86e32a9a233c3cd495989a203740078019019a448c523432581b21cb408283250bc70dd41d285e70bd600642f185db07860d143c493fd07121c3ca7a8953aa7209da192c0f9064a254a4aac74b2855254e1e181b50bce00642f18015074a0d7c1a28389042e09dc18581db07e525461e0939091bf297453e45af874a16ba192c5eb020a176c06c872d064a1c3c88980f90b320ffc2039537023a134426989510a7a237c2369173124210d40749597268d25460c7890922d22552192c4d301f2166408280d907fe4d34203955d12a625441928a2d241624824a9c4072aba254c4ac84d1135d25664ac84d112aa482c4924959880e55742688a3a92a7101caae945512b2254c00784072aba00740a0840f19f23f6405b81251211256624089530dc628324a9d2cd12b116662cc83ff145225ec21a80f901b204144a9898d12de250c0a3853d036a16940078019002a03c4487808701ba01b443e8ab71b721432514c95309a626324b7c72d26f5254e06c853507fe25bc4bf948711324c2c07c8a2901d2254a514c1051452250c1ff80f90a9a2654aa696f1133128a60b085b301f206d41ff8019002a28a24b7c0f9036a0ffc00c801509a225bc514c0f1121e076c9bf496fa33a03640828995002a006400e800f2afa1b8c2f5872d0bb61c3c07c81b507fe03c47db890e91bf24944aa93f9145116662cc897690f30c0cb65459991be041407c80d90e5a17ac2ed8995131a21e44b992d513321c4cb0e88fd0b320eac1a8835706aa250c4b7911303fa1c3c1984599932a22549308413130a444c2cc894290f3265443c82f52d95237e08280f901b214d44bb899528f62264907961d10f34b544cc410581f20ffc08288791a0203e40c788df10f2041406c83ff146e3b5c58f8064946f03e40c780d907fe493cb858a370a6a162427a8899153e5a9c9ac83c114992a7e9278df9127d28de00780192e160334927801501f206d4078887907fe179c2f18a3d126a2a0406e80b70d761ab479448df90f2041407c81b501b20ffc00c801504f203c46f3818f146e382476b83a911be28f454f893491bf38240c7853511be04749554ed7942a282448f85352d4d379e6f389772e1625fa6f3c279001e006424080cf121e037405c8f2a9a0325dc927898d1bf2266243cc0f9036a1d9cb43813f09a613443ad859b020a0ffc00c801501e221e44bb83a923861e1491d86db0cf2556243cd6872aa61d9c09f84d11c1221e406e8f2a953f037423685932d4a33dc3e4886f2cee43d243cd41d123d04163b380f907fe2a7c43c84d109a606346809687027e0414492892108da595421a8de69c1302d4aad4d0189a613444bf897b121e21e40c680dd222e220440181bd25aa0efc4cc4a9f81f203641ff92d5153e14d46808713077e)))) (q (q (ReplayFast.packedGroup 6 0x334c6ff81a909b225647428e810eda54624acc1a9005607ac0898e0509c618044ac8ece9c0b0a5475b8e050eda024c026916f132631326ffc4d908be205a6fecebf0eda2af2334c1f109ba136c33586130bdd187631282190ba2171c73484d90c3a18ac3348239047a3a44761832306363a0c7628e9f03d61b5414a81a91b860abc89f8bfb1b8b138c75a4dc39d3e3b142ba85670f0e3afc32f876d0bf61a044c988ba8cd318ac31282190ba2171c73485750ace19a46e88dcd0476173c6e28395052a06a41918dc31ba607ac36a8dfd055e373c3c3876d132645726fec4d9227e2fec2718dca8cd308642e38e690baa00ec10584db09be07c402a95b48c4b17442e38e6903e2136c26f8e230c4a37f43158e1f047a36f401d8055003e02943344dfd8b8e39a431285d11c4608642e58dbd047a387c669866985ae37da312c21903e2137426d84d91eee38441488231045e387c6de8cd30c56118c6fb8e1d012603f430281fb101a1f1406093830c0f19ac99445d19c4e181c2e845c984361722303c6250b8e39a49d582f3015a0eac35f82c28ba31894334839503524a8c70782190ba237ec6fe822f0c5e541c6dd45d18c4a171c73482f3015a024c07e85d105860cbc6ff8e3f220e39822e8c1f10c0e0cdc2e8862f1c7e08c472f4e0fa5460a541ca86251eee4dfc2e38e690ce207c417980ad09ba136c71b916f0f862024a6a8e431c1e38fa71bc3950ce207c417984dd09b638046fe8e0f8c5e37fc2f782c30c1e0cda334d2a30cd218942e38e6905e602b41d581f11cba0b0c31785d1066d19a63128f7726fe171c73486691c1e3a2c6ff8e5c9c1f4dec18f8dff1cca396471f82912a2d37fe3179137002259ba334c6251eee4dfc2e38e691d3207c4056857309b2159c6ff821b044a089c7228e4b1b7e0c7c30384631ca24aac72684a70cd239226ffd391063e0b3c6fd8dff1c160a448a981f48c4b4dfc2e38e690ce207c43128e5b06460c6c731833b1c1e39fc7528e1b1d3e39741139391005607c433886251d3e136c26c84df014a4eac102801f2a22012c02888330b9e216c3dd8101223201d49568e9c9c1f398c72d85c71cd207c433884dd09b63a3471b93872756081c2f786b7106e383a71bc31b064638dc951c2cf1c1938de0f886710c4a15d42b393ab055e07f43c38ed5035238dc7418e85044e536271bc1a900560a54a888833105a1eb441e9753073e0e8c0b083d50eda38dc0e281d89d1b0a5472d8e630676171c73483231cca384c72c81a91d1a4eac1578e612a221db49514e8d83520a540158e651cb237f4a88916f0f8a20ca731ce5b063615dc2ba838c9cb7171c734937f1cb64dec7454e5ba6fe398c7468e190b8e39a414a81a91cb64eac70080fd1559396e0f8867109ba136c10385ef0c5e0b3472d4e638b8e39a40f886710c4a4dfc7488e1909ba136c26f83831d1606a473181fd040e08142f7862f1cb6089c1678e01014a007c0288dc502022aaa731c3830ce207c426e84db2756380416783331cb6185c731462589ba136c312860d0bdd4dfe1a885c71cd24dfc9bdc51b0a3a4dea9bfd37f06a2171c734867103e2137426d93af0c5e17bc30b8332a75f0d441c3c51d070d4e461678e02a70f0b3c6fb53839c42122470e537f86a2171c734851b0a3a0cbc9bdc38306914d4e14882951c894cee3b68ed4a5670eac0324603911a07ec3018ec49eef00b40158e109e9b17e42fa8e50903717cc34145c78b8e3a223d4ce9709c63a3a32ec61f26f5171e13685770aea171c1ca83908ba3137426d92b28b970914a8345c9844e392a2e3c5c70ba217242e5933b06360b1472e45cb858a38fa2e4c5c704fe025c0f9802d0b92044c2e58e188ba3171c13f80970ba2197470c8e430056044c2e4465d8ba209fc04b85cb0056044c2e482c91bf619741658e4e8cbb18bc7bb45c99e9a172413745cb84fe025c70d8e11063e00b4712860303f6172c40245d18b8e174470c831b1c3517460f985c704fe025c0158113115a0b1c2e8831b06763a6a2e8c2cb0ba23a522e7cdc50636371a2e3c27f012e0d442e385cb100a4d4c2e7802b022622b42e8c1e910661ea440d976b04de19742e882c50f56012c73384dd09b607bc31782170bde080c19a860f1c99173e13f80970b8e172c402935309ba136c70d8e1103da0ca42e787a910365dac1378e210cba0b143098e131cc718bc2f745cfa9d238922e5c66f105a09bc2e783148b8f0b2c13f80971c463a8c08985c71c9e4d4c402866f105a09bc2e783188b8f09fc04b84dd09b607b41948ed32a2220d43d4884310365dac1378ecb0cba171c2e582c50c2617bc731862b1d864dee11d87310c814d4e016822d03e94d3672e8e65065238fa9a5c0ad0ace10342b984a709b2138c5c08d0f02ca12247495347815a159c2068573094e13646e786691b794cee1628e5aa5b31db46e352cd81fa02240288df69ee715dc7b952c390b6230c45b85c50c851e8e3d188aca55b111c40b4431807a10c2853c5f9044218843215087888e0232303c6250c0d19a627184891a1d181e26e84db0c0e19a2841c04d01fe01d27bace1b02ca371a6e0ce1502ca3702288c50f0a213dc613e8f829ec33dd48418f6105163dc2841c2a1051a420a7bacf75210e0a2485352ab85220a647265297840e0cc28edc39b23b5) (q (ReplayFast.packedGroup 6 0x16da26dc1dd2081118e6d081d3193d0f661df81f5aaaa4db20f3c363030d01ce0e281de809b04040624025809a00947bb807303ce07d4402882d1c4e22b474442ab8c1620ba0f3c0251ca50306230939880e70a4401285c71cd24aac13c85d11c9e5c543014025804a01cc2e885c71cd214641ec82aa804b174402680730182079c2e38e690c0e146428d8279052a136c89f8e1b1d3e184c3348e9d0056082c31a803b0d4a371c70181010049079e06080730ba2171c73485190a36079c23182790b9e136a303c2f3011e0abc36844638b8e39a402681e7011e0abc155c0730ba20bcc368420389a22f920f3c0c108c6136c0fe81e70146159c2ba878483cf0d84060846304061cb403984dd09b21d9c38782ab2676079a26dc29506370a6475042ab9d3e3a2c3988ea4818301cc2e885c71cd215dc28c851b0a3a143c15583290636030426d81e70cd2181c31a9715048a061c1d28383039e076471d41e783ce3afa303c2ab0a32146c2e744db8182143c03983290a360c6c3a185c71cd20aac02685d109b2146426d913f19c617242e7c6130cd2082c45586348b93388476684e31d6d136e060831b065201cc2e884631d7e38847658e851d9a3a4c08985f50cba1e84458446380e6171c73485d10a320f669f6866883cf3b343988e92818313640609413099e205a060c2990cf2143c03983290a360c6c3a185c71cd20aac1ca804d0ba202b42b98567094e03040f384891d723ad47408ebb1d1e197c30f85f303d61b5439889fb2739079e047850f0a361d0c0f984d91a1e344c3d481e71da63b1475d861f277211346e9824505a24d320f3c7311b89030605685670ae6129c287851b0e86387c9c18e251c321cc46894073809a171c73486c900e60aac194831b2a3e030414c808f048e0e1a060c50f0a3a061c6ff84d91c42373c75b8e851d9a3a4c01584e302ca5d845b887d5048e1f7473040739d5201cc12f86c91bfe0134060938303523af426c8be9081e119c5f140c1aa3e09e412f803b015a159c36485731bfe129c02685d103ce06a47118e211c3a17f40ca802f117e450420d8447259a2b62039c0ad0ace1b242b98dff094e01342e88073052a03046de8dcb1b9e06a424481e681831b246ff80c11d7a122476740c1852a02b42b386c90ae637fc253804d0ba2079c0d48e231c42030470e85fd03290306011810111861f1416880c11c26024c123862b22aa37da0f3cbe503fa2fda039cea11b8e386c7518e9d0532040401185fd0912065445f88c322821ee43e288bd01820314001812500e501362e885c71cd2146428d804d07b208940f384630cd20abc31a951f1ba9118e1ec821b1ca5079e26d83d9044a086c11185d105e602b42b984d90ace079c70885c91c86393c6df8e4d08c6129c72485fd0912065445f914122ce394418f82c31eb639120f3c3d9044617440f382d11d29079e2e7839509b60f6411381e70ba20c8c3038e1f1d863a0c76281a90c461b546e14607815a159c2b98dff094e15d41ca87871d9e079c3038e231c3a385c71286230cbe10042fe81950daa22ea303c1a90c0e0b44769460783ce1db42fd89931856122475c8e810c46197c36a915a8b9f0f6411382250446079c2e885c71cd2173c3038e1b1d163a847518e9f0646197c3118dff1cfe3a9474e86d50bf6138c200886d10b622f2303c2ab0636547c74844db87b2088c14a829909b64aac750831b1d25136e180829504f20f64112821b0446086426c84db1c2217247218dbf26a60c7c728846309b23924271892889b752842e743d9809a399a0cac65f09121a0a026c2190ba2171c73484d90c4a00ac026819507b2334c31584db2556181c116822f0c3a118c3d888a90f4620347038eb90f8a024c07e848901811ec67498eb7063e1814742950f1d991e8e26c84630bfe22a432f880f118a1a0c2448e8f06c61bb6233808c8c3b36ec6e846078432334c727860385ae37ea26dc1f109ba136c30343d9832a0134312861d07b20a449558e4b0476390c18f8e411ca23d3408986d529ee20cc41a885b0f621bb472486110c051bb615b84e30c7a1bb2301c4d9007a118421743d9809a0654312802b0ba20f6411682311d220c7c741860322a63b123d0c82d29ed0f667278e4b0476390c18f951305aa391a0cac04d0c4a4d4c0ca862b0f4206a41ec47a19c8a08c474f43d98f42392c11d8e43067639041ec8e468f4308b41188e9106763a0c75783d987b21e8a30ec61d046208bc6e6461d9b7e08f47254195809a08642e895070c3a065419d832e8c3b187416a8e4e8c3b08bc16a8dd0832b391c1178dc8809b18742e581950b8e39a430e8669043225640268dc71b9e374c1558299227e4d1c6e5404d832a25642e38e690c3a19a431282190a3a143c11c823d009a0aac18d913f1d2e061c7498e8f05324d2a026c02b1d423a9474f8cd31bfe39fc7018e9d03d6044c049804d0802138c3d088531179256619483231b8e08e474541958b8e39a430e8625043217444ac81f12e5e06546e891551b770b5c6dd419589b6137c01d8194989b1db476249598cd2086411c823d12b206a414a802b064639f474881eb0226334c6ff8e01189a3a3a4acc1a9052a00ac4ac8ec519a637fc7438e0b1d7607ac0898c4d812601348b78401189925662b38575072a1e1c08081a91bfa) (ReplayFast.packedGroup 6 0xdac47091cb187e4adc61e8bd513675bc4184c4c5185d00361848ba50b6600344d997f5136d36066ae8d5b1a9e23346af49b7936e18ec452884f113244c4b258ca1193e0e6c1ab83e719c70bf449449b3996200341848ba50872168434a92d527c21b6c31d8899113a44c444a89b32c96189e64f8627194526ce31d8899241e31e46ad95a11abd00369018ba5061200344d989b70c762264898964b1a8926de29b8c79028e4e0406d89289367338cbe68ca1136e26ccbdf4ce3a71a31e2006c439196216844fe83ad06ca1c0400693e119c64c4c198869b0772056499789b90d190c261e18309191935b61ce8f869a8b4b546514d0f8d5a33662628c96991b0f0c1af83a50b6655ca5d2c5b308722e945798bb92fea2e445b0956d156d30968988cfe974b10e4b8583c3174a0c260ae9255277a0c24bad4ba597722d842928ab7a5aa2eea292c589251d145e292851727b128ee32b87429473127c16146278e265cca307d48d2f0d12ee05a81aa8873183c31384391b0a4b5425d8d870a6a24a471188992b3e362a25dc60f0976351473e8627a3f2323225dc3a506ee12ea307c60f1a8a39f464692d51b1610e46c28cb1240636244a48d868c1f183c1af84ba8c1f24a461283ef074e034468780b505ee3de225dd2d51b1612ec6c4874b08723614ba68c25147628e49638c8d2406238439285af0aaf4ef41e1838904e243941d8c3c31b7e15c49aa8345033e057492a838d230e455488e96ab0c1e0ec225dc92908723614ba685bb11324b546c5959f1962323221cc9290976323431381d3174a10e46c48c2503aa35147218d8b099636042ab82fd01be3ebc36390088aaf155c31384bb191a074c5d284391b1230940ea8d451c86362c265844700da3d6417e8f130d8e58b2313cc2509a635b43138ba52bd201b410c8eff2f6e4e647a89047016a107c6878fef061600ec9ef94948c4f12ec7258c8c897706d47228d4509762e940eb892909964a546c044bb9252391c25d855789a635b225dc0dd028e16a429d806d086a21f425d8d87156e156a25dc1470a7601b49f98637200a0d4406e85470e8a30943888557271510e651d8a391c8a351421c86271b0d10e67278c8d1c8a35142698d6d1cce2e9425d8d8b0e26051c21c8cd906e60c3c3ae4e4f9f2e393c6a24e67a5fe52646128c8d1cce351225dd24f0eaa166c6a28e7d191a067c2d883d127ba12ec8824e7d984a399e7228d8525aa362cab68d892f9a2e9473393371b0d399e7228d8525aa362c731c8c91cbf226472dd59f1251391672292d51b1539164948e4f1c8a362272cc3572c2624a2728c80312060f62727c929196232343b38c252c9a0e5c726d687027d392e51d8a391c9a351497f8d890f9a392c6c54e4d83a615248af910f007252fa725ce4512513926356878c9c8b0bf41de874b1c8a22ac95c8d850d5a391e2658d809c8b0e6c6124e4392521d2c1cd83bd05fa22a495c83e31b0e1ab44228d81241e0f24263936d19b235b42858353170d39061de8790911f41ec4479626868702ac1c2434186820d0c0334e3fa292272a572c3c101d24dd225cc54903a605440c1405b80b614642bf84b92829107e572841e9c773c5c839823721a138de7c390d5051a425a711d74d09e9387e29b9218905f20bc8468f57050a41b23b5c68f0d2a52f492f804723021daa457d04f1ea2404c45790469c3b013c310945e99eb33d483b8f07047a41aa70cd0b32145385e6ff90ab2daa3de26ffcdff212e0a547b64cf599ea3c541168f1299eb08cc67a4e13ab7a384cb0090aa9c274de413e906a9c23417c7088e1304fa0a5c8304e13a0d20a2c82d4e11a0be511c14e95869c1f1c2c3c04e0ba5a2082a703c58b248924be1d4954e803730ec4978b4a801b003400d81412b45381679491c928a505663958d0d06660804109814102b20d2a700d0891c023e1413f90949c030a5413e8f6a9bff09fc13e8f869bfb3d846fe8dff04fe3dc26ffcdfd21260a547b44dfd852e0a641408f649bf7404c81282c91f4d37de26c97ac9ba35a64812471b8a9e337c8db871b2e59373600090329b9300048074dc78b3e13e26e2c155030e14541a44dc3816a023a6dfc51d0a360d226dec37304d517862ea85e09b7736ec7828ff69b7736ec818821d1fd136ee11082291fc5347e8c395069a275bf44644ce38eb61684b644ad9828e18ec9c08cfb113a03ec992481381be4dd2280c5fb10250f661df936d0e2e1c64280874b0b4e16540c788cf25b60f64bd387fb23de1ebc81786630bf60a64243881287b3063c1ec49fb816a347a4acc589141a0c94be8818d12b1264e44e88951136192429996c1089a1cca4acc0d7269122f60c3940f0315104e44d90ea868f16343a583570e261b8c1a38412917702dc3fa887727962532455c3e3108a2134907923f1a2922a617e83bd10db32d49b7483584ee4d9c0d1857e905f3d5c146829f20b912ee28d84ba8fd30de4bd143f7874a0fda3a6c5950e991f76aae91fb24e51f560e981512ee91ec62a7837d26691ea602884b70f411e8e2fe802f08351e8605280f28cbb17e411b90e68923157c2b097c50921189638692488c474df4a10852b0a622ef230ec2cb2025182601a877c8c0f0b3c83e4603a30e0d3a2e8c40901b24a3435c84be8b9f01c43f445c78c16182492045b78b12))) (q (ReplayFast.packedGroup 6 0x1fe43aec4d108711a1eb438af31a46595421c45cd876e51222d7c35300d60f9cbc781028acb55e49da4557976e368464f97cd1b5111ee06f935c87f734140d5437f915224a21a6c1b503b204aa0e4c3ab2c5d006e00d81c9069a49ec5ea436b88f619da1a6c34d06d64cdc00d436b8392006c1a69499187226dc21c8585249e30fc61d85351cbe13d21a6c01b14de072400d920d18764b5461f8c3d0782072400d81d7274630e20e4c3fb003649ec1b583a903920dfc3ad89b513721c6c34387850aca159c1bf854f19be05541e18721282e149cbbe834c839307241b58929003649ec92783fb193e2324452930d136e10e465183a906d20f0ca0b875d125a315c1798c69025a27ec64b84c919050dae00d920d003649ec1fd81c9193e32844dc89b5136e10e41b481550786599c44d8d85074a15c49aa8389068a0dac63482731b7e0d2409c830d04e2461c39280cd0bde47fcb5843fb936e10e40e483fb125202dc2c9801b06d21d7417980db2f350fee4db8439003607241b48155241a24a405b974b023a0dae1e18f410b5d07264db8439039224a400d927b293232740c7924f1b4a2e94bd041c98392006c0eb87892569072600d927b193a063c9068cd91b41015eb7e90ea8037006c2e680571696006c4db843917aa051c0e48929249e5a1c61f8bfb017248d489995ac8393015c5a58bd5028e30f44948557187e48d43ff880310fe240c0cb8c3b289624a402b801b136e10e460c9117099630ba02bc01b136e10e402b819f078a075456d81c909a6056c2658929016e0feca358f59061e2e6c76c4057803626dc21c80570ece134cb43813f01a202ec1b5830f0f310daeb438767027e02ec269836b06e61d721b5c9291736023417b8eda80af006c4db843900ae134c49480b71b160c3c186836a9b17015c1e183fb936e10e449480b70036134c1fd8d8b07f136661d283fc80af0f0c02b801b0996134c07a83a7282e0c345cd808d1dca3c4c1698f188f332e6c3cc40578036132c1d280f5136e034421c8929016e0f54795805723da32826c5c3a706e60dae0688b9b06d525560c789549adb02dc2c9846d2d4a4d3a5d2c7fb235e2e9465e4557a596006a1b5c08d1db1015e0688d6d02c5006e2ab93210036155c1d483c306d655ca00dc5571962015c5ea8c3925aa006c61f4a3b816e5d1202bc5571962155c4db84391252076c05b8f5101a20f0c02b4557947626dc2ab4d89a7460b549da455782ba49541e283a524064ef41af975b28f22384a9c81fd0e4a1c3c19785db0aad15e62bc857b071936168f791af25361584a264d13a3f2327a4dbc4d1136d2e9608e8b14936f12040068c39136e49ec64e8929241a36845d2970b1b46343e0c78a7299b324a46d1927b193a29cc5d2d2d51b4929cebd090f9032d29be1d29258936f26dc8fc8a3b874a0f0c1af9572936f076c4d9c3a5078a057492a94172eb51a461b892688be302d4181816a876b29cc537801e861302b41604057861a0ed41fc400d8872003402b85f118160c245ea920318762e941de93a3196230f2184cc0b12520eecae983088be349ecb858bd5187a483496a8c3b236230fa057d39f2f41015e0068439015e17c402b46898d121a424c1c07f04c5015e02b89b314760d8c3cf81550b1233640cf9255079a23841a2872b1252455417e89831192226c45291af23de213c4db8dab073646e44ac8d26936f0ef48569065049a26da4c1cda91306369a66ccd0f077a328a51dc9b30b12356c29a84f51132483c3cf84c51b0126ce4d992d51962328c64f88c90e262264907892719b126ce6588c7880af05542d9854f0e420dc496a8d1300ae480c9008ca319420ee41cd91f313661b6c51d405786e21c842a781552412015c66f806924aa0f347be4d13a40631e2687cca319424e8c64f4a7187560c42536c3bd115526deb3d8395072e0e6c5338a6b01461a640fe830b04d60af403c807f2b69260e1de89829367328c6508c5707360be44554983873622aa2f8c0af001a17c421c4117872e045a34dc60d0c2e1d0a2f8c69b0be2232444c9131031e33fc49445f18be2260a4c2c3972da5260e1dd89292ba613146cb469b8be2356c96a88c91132396c6af45f18f3e4cdc2f8869b0f575934494469b8f3e4cdc2f8815524020ee41cd89292ba613146cc468d85f25a2a02bc3710e42153c1d791eb00d205bc49481df06220c0c87e92211c5238ac02b45f19abe14946ae43b183be41020d0cf0323d2384a0acc4bf01b102be21c800d241a49ec0578c9f02b232843cf8ca30e261d2c68794752ccd056693d89b906d20f0cbc48155087216841d49355068a27f42b88dbf230e1a3449740afa41a0da41e1978902aa1e7c9aa83a52cf60d146df8389069215c48c3872512525c2c2d785e3023a04e40ac8da914e229b429a80db19f65d2405980b5015e052c0a68d270f5609c4139880d1066007c2f7831300b217c410381fb1f5105664948d130a4a369a006c439001a2d2c1d88c0b02b230ec5d283570a6e0ef4b3c81a127460f849678c3d072a1b6c2d08695220505669018159187a2f544d98ba482b3260c4c2875b0b420eb41b2870127c22cac6f383310d3605621d8c9b724aa05741e18983130a0d7c1d293bd068a5d6c1d88211098a51aa4dbc9b7174b4b5461f49b7936e006c5ea49b78e42) (q (ReplayFast.packedGroup 6 0x155e2c790ed113619247ec8401134e04948f791af1132483c295839b0e965bd437081ab0912155c1dc923d115649ac3c8835305321c6432f899b0a01155e39089a70db646fc8768125113a498434683530aad1a369b1943e8aaf2b0462892010286456228bd2d524060fec0c087210a2e151c26884d30e8a1d0431b86db0aae0efc4678e0517422ea4469863389962ec22abc58f0aae2d9c5ae888716b5155e79491e311de232c6448c5d23aa324a28bc7210a2e0efc2ab8bbf16e60be496d4557ae6a1ef41a98cea8a2f0f540ee84e1194e2d8c62c839b024a1ddc1a98fc10db6004c8df8c85295a01c477941818aae145c3cc863303022de41dd868c8f3332bc5b48c5f07360d4ca1f921d02860ee490045578e42151c26884d30aae1d143a0839b0c6e1b6c3cc8f9917562e8c46984cb17651e665b48c5f192a475464545178b1e33b46548db117820d4c0c7839b024a14c43ef43fb928a4b54901851707f643b444c8219077a1e64acf883a87f70f241de8e890db654e4726964d16c631ac09280b507f60c9228bc5171d09251674392d52406145c10c83bd0f3220ecab68aa4907743b444d91ef1132483c295858f16ce251c4a2839b243e49ac3a5919f2dea1b84373835d0e321e4432f883a8f3343b444d91ef0c9246bc44c920f0a56163c09297cd134e3f6436d95391c9a27b40d592fd0f221e3c38c87170f3240bca7247998802197c24482991342140228bc5170a5616cc2c790ed0c66226c1cd864913da1e646f3c3ab1bcd1e663cc82f517111e66876889b23de46bc1cd858f024a06040d592fd0f3231c228bc3b92402145c36d89a707762da2743d2d524063a141e483bd1d0d3a267448b63119e2efa744cf291106478c89888ef28a6232c6534e8796662a84b9a8acc9d0b0f2465483bb195236c4b9a8bc09d070c2c3684e81853e3d1273fc2f513d939f68768899241e163c2b081a70f221e3c35386ab0e2e1bba536c2f914d9399e1de92369cc732d44934e5f85fa0bd457a4e5b80de526a72cc35324e9393e17e88aa9c9b0e5c1cd80a29c970b5cbf44e4782964c8a086c1a9021939166c5834a9c87063c1df8e229c570efc9264bdf8aea15dc5ef4e238c4e17c409f4de783fa54e46dcd319065d362e29391872ef93606b268c708eef163c3bb4d238c4e12ec09f47778eee4d947944b6b86a601acbde97ba8ddf43b444d86490a56235c37790dc8c672f1c6d88181195d15be8b681552cf60d2c00f950704e218cc2b783908aaf2f1c65783650aae40acb25862706a61fec678864916d654e20fad131241e07d2671d31509d133665b3835318b9325e38c87170ea61f82612ca9f2a0d268e1de89ec91cb10d4985935a8df314b44724627872e0e6c09f45d18df20edc3aa85d12bf21a5c5968569134648b4313962a976f0b0c056921703591be637c92068f330a643ba47238e461e649a24bb58fd2007a5d6c2fd16612e9686583db21812e6e17e82f915bd2e0617e82f515e11fa609c87e896e34d7491296ac8963132c5d790090d462a8c26882fd09622e9a5b5c6db1e511c8e3b08722862b453c18a4adba04a0f6c8224ab780a21e82534c72907a65512532cfc32072138c81f4a619bfe42aa52fc3d1033e0e4a4fdcff3203e08ac77749b7806e5d8c06649a39172549a496c17b2081212e9818e308f5701bc77f45d1881617423ccc6b901b11dc68f8947a8ebf253461287ec8d0f1b6c3484653a5921dc22abc3bb083906060a3818f265e060431d437f86ca48c44b786530bdd06161d689fd2c4a200488140f7a5aa0dfc5db80f7030a327cb25880312061fec8d7818f14be29846d4855707b21a1c6d3437f830a03dc1bf8ab716c21d7c5dc87991cc62ed23cccb612d0e2e041cb87aa8ebf0eec1cd9177119e21b41a883550db60bd4b108b708c4f1c9c139875e86ff4b5407b818506fe396465183bd193a0d5c6718cbe86ff03dc0c292d506fd16be3b38e4c86ff0d5c1bf87672d0e04fc1cb82f507ce21144249131112a592cb0b862686ff0d5c1bf8ca316d636aa1bfc357077a1aa4650818f028e36e4af28eb313a2047436d8ce5072a58320c2c185003603dc5db892d06fe36a41e884cb220a16bc6cb437f877a0dfc6d3968709a624a46918e091aee02d4192806d10961f3cbc8925486ff0ef452f8a61073616543a5892905fa0f8c95c8845108e1a9c355920f23de1e3c46596f50e2e50ca0c2c0f7030a0dfc5da800d11922264985879917764954b1680d70d461ae4a2d8bac8f330ef49d18cb117710dfe1bf8bbb07a2132c8828bad0b5f1a8c2688929134610e21bfc3bd06fe2ee4b43892917020e5c05a8325108a211c90791af275215842a981b086ff0e6c1bf418581ee24b496a8cb106ae24a417e84d1087206141de8dab2f7616bc423418585fa14f41ab83e5108a211c424920f112a16bc6d58a6514d244acbc193a9259e17d435386ab0ea206122d7d1ef016e164c17e819f073622a46c28d27079a495406b91b90b5e339a354c3bd0e960e6cbb840f78036356c3cc92d500362e4463c81470a7a357c38983c10d52514c6ac880312064dbc6ae84d31a722bcc21c80f70996353a391c3ad0e451e6696a8799125b006cbfa479980362e44658801b125a24a43cc84cb1b0124b62698d388acb1ab42b2479991fe1f3c92a80d700da) (ReplayFast.packedGroup 6 0x6ac7ec96f5016e02d420089f90a01145e1b0895288df012c0c0846f0736189cb438b3688df060428b804b0242199c237931c8ccf012c0c08b8106125a1c36d88cf166d145e28b804b03024d0c56745178a2e04841df841d0302012c270866722ee233c96d83510db60be417a8b752a722e12333cbc3075a134c2688b9f174e579c20790ce8a2f06045518181159e060409083bd0a620494025858f19622cdc3a58ce30db60c2495c846f8d5a132c591430997362e04177c3612a710bae1de86ad29824ae447d82f90c92316c1b088868243060496a804b02420e6c31396871b6504860c092d50fbe060496a81210736145a137c5a508dd04860c092d5009604849a18bc48243060496a8b3905fa049465892551b66035c5b5877719de1b6c1b095391a6202d40d587f30f9e042204cc56d24cd012e184879921da226c32488990a56212c1cd8397072a06042c784e107aa0ef43338a6d13fa1f840aa83632cf6251c0f6804b0d5a0264384820502425bfcacf82e103be2c8c49b84c9098a251458688171632103c8054121840a1c2434b81ed0eb627f44e18c99128a0e442b6910309921b6c6439245098a324204cd0ed11320604636959f15e1012e2c790ed11361924295894703da1d6c4fe83bd1132483c41081811fbe1e4c3c889c3137e270463688870e221c6438b87530e1208141a586ef128a0834093812107220bbc175916d013209bc02595ae8fc306043cc884b07360c241de866721da226c3248899241e268c35386ab0fc25f34acf8aa28fc314ac2c789bf13822d944d387e10da61c5c3c74a7198da5f345c249a383023f7c4df89a294db06043cc884b07360c241de866721da2264655959f166d199e876889b0c922264907852b072a169c2c784d719620f340cf8a83150e0e3473e87490f5e1e3c3c886670e221c6438b88e10fc20d8c5e149a3a1da226c3248899241e14ac0c0858f1fbe1e4c3c889c1192e2d92184c84b073606046d68cb1194a0c241a8836320562ef2184c3d50302212c1cb8d29073636b45988cb1194a063c67f87fb0c9246bc17e83950b1e0c245de8a6d20550c263848697166232c465280db031e077c4fe875b14ee29ec53889a32cf60554197811d027206b44a2830894e359ec0aa8bb71f3e08144a28391057e45b4afa96a294db13843118bbd1bce0d4c67449a3854a266e45c8390928f36e4198494584e609c42f7801f0e5653ba477c389257a0d14adb8dbf04e6461c0c247098e124a5a443c2f905ea316c6f38c6c90971e64425852b0302163c1ea888703be41041de89ed07562e02443c18107aa212c3cc90ed11361924295858f23f20f3492a81e306c623841a2872b22aa379c5c089a290970604598884b2c9a3292425c1810f320f5465891f91b5a078c1b188e10e222eb41de8cb526d920ee20790a48f33060496a8daf0f320e6c6d98cb1195a063c59c937719fd1e663cc92d5030232c43efccad2c9a2ce23ccd2d5030236bc1ea90ed114a4c34427889b0c9246bc6d9852b0b1e2ce43cc83630fbe34c41d58de7208248dc90981df07722384bab83448fbf05540c092d50b1e28a494380b5060632b41dc81ab24aa56dc08e80d72816061a3cccb391b5e14ac5e281e3024a2b648fc8cac8de30eec73f4517996236ca1bfc3d52fe909d6629924518a106060c0837d06fe153c901827509a2337c28b872102aa0f24348926d06961b6c10b9507119e00240088187019a0cac19686cf0d923d54161813e8a2f134426993370a2e0e6c5688c9319120f24348926d18ba1b6c378451786fa153c71e87212abe0554aa383c90d2253841a585e91b16145c0c345578db60ef48ed427583024cdcb3d837d1c7a0dfc2a7920307aa1e64390955f02aa551c1a582751b1615d42bb86910aae0e54726839104e609c49188215003e1ef609c8205065d155e1ea837d1c7a551c13a81550a9e1c841a58d8b0d221b6c0c7858f0f7a43b42ab88d7113604748d7802503611ef671e81550a9e0df4390834b1b161a4436d88cf0ae614640c7933719d60be41df931d2ad61a8c35680d7097e366a3ccc3d50d221b6c99b87990736329c46b811d03be48823ccc3d506fa38f4aa382750a9e0554390834b1b161a440ef884a8a2f0cac754437f8302480c96a933706fa0554390854f06960dfc26883c924da1a4466f82172a0e0024008969f019a0cac19686c90d9e3d5416186271b022bd21bfc1550e420d2c71e95470a2e063c2a783d504ea362c1bf8db121da22648988cff1675155e295815524020ee42c789ec86ff055490083b907aa0e6c1bf8ced05f2077c7148a711c610dfe1cd818f0b1e14aca3d968b113646bc2dc81b1023a009213ac1550e420d2cb3d955f0a9e195c3f482110426155c3a1916d003e0dfc195870304ea447a346d25f29c1155e0ef97748a2f163c657839b1c7a1c840aa920106960ee42ab85171951155e0aa87210a9e138426884d30792325466f8ad31916479c62f8d8b2a0e103c0378dca8a2f14aca3d89ed11360be417a864918be379c638418186ca480c1ea818113ae07741ea956106f60eb40b7839720810fee3809561075a2cb46864181a4064b541fd81810a2e43b444c85572ada5f34a9296fe8aaf155c5b38b55073629b22abc72121da22749308125134e1b6c8df855719b2322462e807102cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369a1ecc3df16620bf41ef8315009636840a88e3d0e01016e1ec831507be012c39e839b00b61c746d4405b87360e540cf831502a238f41ef804b0ec20f44bc3944f27121c8c06b8e4d1b4e2a2459b82730a8a04f402d82fd0b3a28ec6c8473d87b20c541ef804b107e1cf46d48cc1027a36cc59c879707560f34865479780960f7c6d485891a620c94181884713da1e5c2998d7c907f0c540a88e3d07be012c1dc873d1b522ce417e80308e7b1e7c18a405b89b2016c31289e287b30f7c96a8dae862b0f7c96a837f062a2ef45b28bc52ada0efc39e804b07be55c407b4315907e0dfc02583df01ee0f64be68315072a0e5c1cd8a7119561bae34b8e0e862b0f7c1bf83d503ba012c07b88670ece1c2c1d6903f20521b5418a86ea90cf0f6441f83df06fe5f344df89c100965ddc65543d9907e0dfc02583df01ee29e453a8ca5031e051c1df84450ff6200c8d7890307b236b42cf870b27c21a5434b8d8d2caa34a241fc37f25aa0f7c65687151b5d1e5e8f791af07be364cbe08d308e7b2f0c9978caa8e3b33046d94701879a00c62a2816109b204f41b18345030e461c2e5950704963f4c83590a100621f6a0acc40908160562377c70b2bc50f7e02592030dde0f7ca6f84d1087224a405b8f6f0e020f7c34886db09a2134c2a381d1087224a462b8c83060a396c3e591ef1196496c650470189a20f7c348892908721c046a2818f0ebd1c06380839b14ce36ac53587ee87bf151c1ea831713ae0f7c39081d106ca134c3a086db0e3a0efc433471d96c2328462b88cb06a63ac493a43df87aa151c973856d0ad6275c18b871d0e7a1e5c0e892d51776339c1dd964b05f20d4c1ef4797872a0e6ca938dab14d61c0c37a922d2ef11cf62a388a08e3b0f542a392e70ad60c5c4dc89b5194620fc35886b524621c7439e864f0f2d219e4678bb919ca35e40a3945306a64402375c6d50dd51f7e88e838b0bdd1dfe2cb979e8ed752f437f84070a8647f42cf927f23a61dac3ad877e8ddf1bbc1fdc37b06ca0fea377d203009622143ef8181031e254c37747df910a0d9439083d503be4b544d1870503264f6c8df808d110e219c3ef8b6718ba33640358ef290cf023454a8ac110ce2b1a4d1c9291942254c39d8ca2910b0f540ef888506ca1c8496a89a31b462ccc6d8870503264f6c1df91bf177e33ac6bd814706a60c145c349a3a5aa1c844d181810b2a296c52c80f91b49268e4948b3503264f6c8bb8aa106a62b72442c3650e4232743828193237e1b4c046888492a70e6c494800d25023282377c92908ae00320c9c37d0a9e1c1409e94db120a062c0c986ee91a3392cb7f488796d2317c4338c8a910b2d8c6428c5910cf01c41a98ef2909719f405d942b289a157cb0c48398d725de2410c5b9235e226cb8783bb09fe3d22213c13b084d207e1d58b888e9b0e6c3a647f3ac1206aa3f0d1af23de46ec4a6453b9b2a35fc6cf8593016e01b429d88668fbf0e6c39d47998a861c14bd7473b877a393a38cd0eb10be115c38c889b023a158420691ef25e61dca38cc0b721d6115c44d855f10e243a238bc53713d91bbe78487428dd31c841b888e08dcf44749ca44018802516a2e3c705245e171c23746d38e420dbc8c845bbacea47dc1f0850b09fa4bea280c6ad18025302257c6ad110a5722237c72106ca1d0a200d3e70b750bae1a9913883e70b6c83e41818e420d948c9406780ce29a2090c52d095d03e61df97a725b603f472883ce8097163c0f9804b08de04841758e432d0e03e40aa83630302012c23781f302420bac17e818f0a92036cacf87c90fda13446c880b7197a0d768d9810285d704840f983bf031e03e40b0846f0b4e163c26b839b0e965e9c8bb88cf25b617c405b80fd0dce0c141e7835d0ff620e48f787af112e590cb7a41f3809603e40c081f305d65a1c369426382aa0d8c1d5967b03fa1fa44a28391071245b403c82110e76098c1a5925d0a42436a175c1f3075609e420080f908de048402581810b1e0e6c3a58363268626fc4e082fd07c64ae442288470d561a9c90791af23de4db4b7a87730e2e1b6c280927906650a8e08e81aa83e7100407c846f009606042c7862717020f8c423881f05d604fc7118667023a1b4c05a818d0eb60eb41c8836304da0cbc0f982a28da74d0c65542eb880206045c0804b0c4e0f8c422920f01f204842c7874b26da13f49a182eb09963262200c3bd024103e620080f908de048402581810b1e0c24721968717850c2646792db0db60c2207cc121077e063c237858f024a482c0a394532e6a49443fd87fd235e192493080f91fb24564300841b10b2234437486d30e2e5f1a370c35300d65ef493a4667827e348c68283248803100402586272d0e11bc200839b009604840c084d11b2205cc2658d9c88030f5420083ad19620764820440188de048402581810b1e10045b28cab077a0494298874b05fa0f8c1758847193246bc26181ab016e3242200c46f0242012c0c083cd08022f0c09283bd05fa0f8c42391af035602dc2688d90880311bc090804b03021d2c20083bd05fa4ae435684cb175d1006090874b08de060409287770db61b9c370830916d610041d5838904e609c428b89df13ba0ef495c90bd0d4e1aac3164401824a11bc3bb86e102421d2c0c0858f077a4ae41f186a70d56211c8d7864923de) (q (ReplayFast.packedGroup 6 0x1bec386813d222614fc1a8835518ba05540f395650fd25b341a095f088430bf41de89c9138a1034018871322520f9429c8845108e2124644920f235e21c444a842127521e4c39a8c930ac2154c2ae8751016e59548ae84928a77567c422445380960f4c01887130b2a165c2ab858080970f4c09e95370b2e160436d845303a6012c6578b3b006214ec1ca86270d520d441aa94d119e11aa601883bb234e0bf427f96368a770f4c22981d3009632bcb268b3a80970f4c0e980312226114c2cb853f02aa160409e83630e1a1bec0f3918f00960d5429d893d15c65594b6683412bb914ee0aa83630b2e160438686fb0a7e04f40f3918f073602ccab296cd2bba0d04b2689cc8683165c29f85ab09b245b439484c50dce0d04aef40b38736593462f404b8166012c56940b38b2e160436d83630736058427087df073616548d791ef0e9a1dcc2b081b128fa02cc6c087db075642ea224d2f70656491a1e9c3d503b214ec1e986a9079a067c018871306ae0ef422483950c4e0e241c6827304e21d249d488fd12062254427973307ca45f436d82fd0a2e2b82224c03106ae165c29f97710b761d2408e84490c4a15f229dd4890d52114c59d8a9107a615f438683092aba103421184cb0a750f4ea4486a9154a00c42298bc712c6165c29f83bd0f2e0d441aa8b770afa1c34312953907a51e5e22986a9178e0ef455282fd00621c4c4af89611da20f945d88845108e2124262920f235e21c444a8ba90f1e1e4c2c980b70ac215743a881ad141a0474a9b9273081a1b6c249915d0e691aa61ea86a9062d012e1dd804a8e530d841a28213042245b437346a988a61e5c39486a900611ca6229879709a20f54018872d24520d5c2cb853f24aa1ca449f857d0bae562c386955d0846521430c8b1109e22b8c1b0953922f620bc57a472980620d5c1cd87288fbf0bf4b404603a35e51f22bec19f0b2e14fc2d584d902ba0f342be8603082b1d8c20a479787aa1e5c0ec404b831e00c41cd859507c22744423884909fe142c8d7889500961cda3cbc0310736165c2d584d9033e13443cb87eb06a20d5441f8909120e2a5c1e688e10e561c941de87df10da1c3417a9539153120fe1cd88a900611e5e018839b0b2a165c29f85ab09b21cb41ea9229154e259c05b8a47108e20fc1a883550f2e2de438686252a7204745c481ab0cfa580a41fd1d1154d1fae018839b25b91e5e4b2819f06a205741e688e10e4a180e3ef872b0c05114e39e84528ebf03f4772473d8b2e14fc26884d3027a57c40f34453899613441ea8453062d079e0aa81e68e5302dc17e97bb146e211a333c3570fd5114e0cf876107a2114a2bed78902fa51e2258c18f2c8e00c2231c70d08465572229c59709b216ac2bf80ab07250f4e08e866686131c34b2e42eb81be03e20c6c6ad1802249a0bec31d063e49ca08dd2252fc1019e09a811a80971b6ca3181ae806300c41ef804b00ce05f42688d8682fb05f41ef8067009600c42d980f708c6344a0bec17d00960f7c0338da70736063c3af892881f31ab41de82fd1cce398c95c88450a0e1574afd406790ce03e40be83df00ce0e6c96a8db280cf0c2407c817d00620f7c0c68db300ce364a0c6c15d0e520f4c8c190090afa55bc0e7406780620f7c39e9343016e0bf422983b90b2a057401883df00ce25340d5818d0ac2073c15180d7108e1f2c08183e702ca12c45e2406782ba14fc26c85ab235e1fdcb01884711ea19f41f3835105d61ca426584d300cd0bae5e28d3105d6067c8dc8cee88a7165401883df0e7a0bf405b83e30f2e05aa184c0f907be0c24b26888486130f7c39e40f988a605f41ef80f9073636440be83df073632ac0c7919b166d03e622983bd02fa0c241ef883f1b22290c51f8c910b2a03e2184c17d07be2cdc1848ace907f164c01883df05fa02dcb2683e302d632ac3cbc8470ac20a8a229c17d00620f7c0ae8453072a0e6c3138a85151236441e6819f24aa2cdc1c6838902e61d943b182711b3a449407685ef0e1a4da2151c5950545114e1de817d00620f7c2298d911482291458c85950e960bf473392b9108e495435691ef1b061dcc07680eb0db64da2229c17d107e00c444383bd02ba165c29f83df0b261e5c08e953724e6189420686db109a2cdc3a591db11961c4427e850711d223cc47a920f10d2213ca6083e307c22c8c1798b9b06a2059446a8b0d08a65312426c5931cce22ec426479782fa20fc1de803107be134c265879716462cdc586874b0a01221e1ef8ba717862a8c3a58593006202dc7338847054746bc8f782a32e4920febf7803082fb00c42d983df009620fc07b84d30a9246b42688d770996118c21c89291b2e036c17e817c910b4b54656486789a200c241fc3d50062330465883168f2f0f7c17e8797175e35cc6c1806d261d1e5e17e83df02e61ab406f8ba716e235ba39ed2d5167111ee356847a8d6712a406f903486d71acc139836a888316b439584408e47164c05d82f502d50f66356892a862b1ab4200405b91a22262018c31507aa00c402d81df2589016e1ef80310096368464f800d031e466c49440319c7a0c541ef804b02a2016c2a2813d07b20eac1e6836300620d141978187048a2e6a38ec2c9212d0f661ef8e3d02a2012c5c0870080b7016c1ec83df0096003449490eb114a213c733839b1962) (ReplayFast.packedGroup 6 0x32c4b3d83632b6e36fc1a29789230e01648aa87e90842397c50180a31c9a007c05283930e925e64afe813d1a4d10861b1864905de07246f386db023a04f43a68daa87a716742c0434982d6001c1e6925502a24614b3d83631a5a29fc54095b706920d141d5872b22aa01641c487e92b690dfe4c19054864b0bf417c8adc82e70ef44c2416b87a605ac1ef88a5109e0dfc0b98325152a2a641df8984864b0f7c452884f0ba20f7c44c91310e4505ae1bf8031000e05cc5c18aa116c60e5c05a8303031e0efc0b583250aa610822e8c3bd06490f4e1e992d5154d0f4e1e983df114a213c44d91af113244c42c4837f000e0f540f185d10e4628340c7963b0d662d7a391c1732ff22d5a2e8c17317122da41dd832487a7001c96a8bc082e717441bf817307a60f7c452884f1136192444c8589006214d40b981af077a45f439183e506a21d741778de70e1603da3aecb552b3e2a5a391c2fd11a22a521e9c3df1132001c1ea81dd00620f4c1de959f27462d9a2e8c37f000e00c40b981af16c60ef40c780e7177e2a843ad83af0d2e46a4acf8cff06a20d54441880316e6240c97481fd2752188c07b8553128d0dfe003837e82e74b540b985d107be2264898818f19fe2a9a2e8c1730e46001c0da85d117811c8e018800707aa06d40ee812b031e2efc1ef8899226233fc55246e5891243520b9c173196217445b4462785f21faa0b9c16707362f1c8c28b6682cf001c025c3d503c646f2003c167009605cc1df80310e26063c003876714a61344b43813f0c4e1c8c2658b12834b27fc9d4404b800e1d6c2cd804b02e624a496a84d32d0e0eb43c28af31622579c3138e5f0d9a20ec58e4173800e1d9c0b94167834a001c3b384d12d0e04fc313816711f202ec56446e1823a12e2210d5d710890ba69cc88190971069665880068167163c059803082e75a1c09f8627016a059e1d68af301a23e1a003c031000e05cc073818f0e26108417e800702e60efc018818f05d2163c0738e23034a0d541a88007006205cc073852f0b1e0efc35a86e10a92063c06d959f0f921fb44418de709a2337405b8cbd02ce040a370cb772b3e16ee4418de6834b001c0b9803101ce063c38981a508410ba602589290096001c0b980e7006206941aa8ce5035e03dc2a4818f05fa036cacf87c90fda4afc3ae41a5800e46a40b9c2e9034a001c9a18ad109a2324c0b984cb19350ba602581af01ee163c0d28031000e1c4c2dd862705d22b445b3812506ae500c37086db05de3172174c627072a012c0d780f70b1e00c400387130dca2a940928357033e49541e6940301ae1b6c17482ef05f22b82372c2fd000e00c40cf92550c670f3406b82e9877a0e241c6826d0e924ea447f89031046213c17483e5041a0d441a245bb800e0ef402581af01ee16ec3198aa48b7700c409283570b7518ce00383bd009606bc07b80310e260bf47338e63108a211c90791af27524bf40928632834b001c1cd804b006222a40d289288d6b3ee40184007800e21b435a8885000e4b541cd80310a5e063c37191c5023a1b94018818f07360eec0b6835515c60d8c0e48af51cbe1c8cab58b1d01d2130c59346e580620f541a646b5a5aa221435a80070dca4d0c56946e5954e001e17e92d50dca001c0c788850b1e00c4297964d077633fc31387fb2262192442283e52c820d446f38cf08dcb4c7c0034167823a052603181e6816704941ab80b2800f4b54003839b195e4d0c313839b110a163c0188bc7024a0d5c92a80d701661b6c1778cf1288601ac3f287cf28ed02ce8eb850b2805001e00380b3268632ba0a2c11d00c612e2059c007110a00c42c786e302920d8c0aa967b139e27342a485ab05fa134447680b70fc2051442383b907ce0d141a48dbf06aa461c39280b30fd2084400f81671b02569447987f5111606ac8ce811d16f6322a0b3c3ab23fe0c2c0fe82710579052601884d111da02dc8cb83b905fa05160b5942d07c5001e4428887110a0f340cf925501ae1dcc5468bc705fa00c41ab81250b1e14bc65d83e70a1605140a488471092500c8d7864924c2342437281ab0d52059c22680068ee7163c01886e30d6a1dcc3e5961f006202dc26888ec8ee746bc8f787730ac21d24a3e881f0719221e5b486b5195d22160258929110a063c02584d1233610e2442d2d5009606bc07b9343194521b696a8b3a90d3468ca9b404baae2012a433c3bd1f11213601b9122907f087c594455786c2155a384c3b70e1120be2f9950a8fd74a8401847df997e00c23d1c76114bd1976013865c8eeb12243d146d98ec61b6235ad28300611aa62c78fd88a5317e47da45038036302a213c545084d0016021800487bf232401841af8e5a0f7a087c6b50d621ae406c85ee81cf0e6c3a5859500620efc9b788fb23de1dd435485a9031e1c4c87d85030f5e121c96d8901236a06f407e91af035e00ac14c80932f8e043cb88852881c7039c07147978b22580a39ac4472bd11ca61b0973c8df7029488a46a98b2a5e9a2abc3a52e75124e30f93b888a7165451443d3954a04ac54a404b809621aa1a0cb7f276e03fc692431f8b020c7c68b404b87a6114c0e9834115a2063c018804b0e26108652984cb16490d06025834107a604f429f81e700c647921a0c3d3027a54dc2cb85810db6114c02581d3006210844e385970b02))) (q (ReplayFast.packedGroup 6 0x44c408b818f19fe226c32480310b1214d4053800707aa077c9628de71251052e0b5837902da0f7c44d91af03fa0c2c2e683b7015a485ca7140e782da0f7c452884f022e0eec01889852dba023c07383b713fa05ac1b1889922620f3c0c781bb028633fc053800707aa59ec3de870902965fa417081df122624544a2901282974aec57140e782d60d8c0b683df114a213c1dd8031130a5b7404788992262063c0dd814319fe4aec1d5814b01ce2b820a5c16d07be226489883bb079e03840c781bb029a052c01888a5109e5b7444d91af0b1233c44f389e9073620840d890bf00564cb41894117835a045c1de816d00624e8c0e4816b014e00c40b685350b120f7c44d8649040a0eb46608899241e5e0c9d487530e260de4452884f113a225400383d5124e05cc35589a51342319c63484c5128e319413a834906fe0f74053800707aa077c56180d111f23cfa1bfc0a702da0f7c452884f246e2b0a1a4c2190a6a1ce496786df0db6598405042758482095c0ef90a8840b0de41d694a513fa33040aa967b03fa0c2c6f387bd286a26e44da8944839305ac1bc816d07be2294427889b0c9216240188535014e05cc0518de7039204f465041ad822e05ac1bc816d07be229442780a7000e0f540aa879f139e27340d68c71072e0bd44c283e707720d14adb820503be2b6a102c24b03be06220d6c16b0f3e59ec0b683df113600c42c4853506fe108208bc117077a05ac1b181550062045c389967b02da0f7c452884f1136192444c920f0b12029c1ea93a327521d241028395072e098c0b78709035a33044fe87bd06aa267c4ce8c57124e251462a8391098a026426486db04e906b60b583630e121a5c018816d07be226490797830d464ea42b081552cf62294427889d112a226c8d785890a6a029c96783e50db60bcc4b783330662047409c81ed035a02b49f082bf0ad209c44a2801508123c2c06c4263a2fa3172102c03102da045c1ef8899241e4ea42b093a302d60d8c0aa967b114a213c44d91af0b12029c1ea83e120ca06c41aa82f3015a31744cf899d02e60eb44fe816f0d2e1c243de8945057d045e71e816d07be22944278031014e05ac0aa83630f3e273c4e68c5f022e45f43138c7107720e541cd88ef195d05b61d880a7000e0f540ef816d02d60de41a48263031e00c438992c506b635d421f83ad040a16ec1cb8aef14a6346494084c51a2116ee00385bb20320bd4b268aee8b770de41798e2b023a062c12b832e840b0eb4102443f800e039c01885d12c9a368cacf8e4d0b1e16ea1d8c16b000e0f540b68379014e18ca102c30b11b105b61318031069205ac00383d502da0e541cb83b1198205bc21f835106aa33840aa858f2cf61c243ad8ce10a5e27f44ec89db15ba567c44189470d2e08144a2899a887f0f540b580a7000e077c89643b18692098c053803101ce001c6758355235217420b6c03102da0d5413180072c9a2b720b6c16b0692098c1d88031077e063c389969702da047436d836319f90ec601883bf01ce001c675835506c60f8486190c1108a0e0cbf4958905c2423a131c007014e1a9c65389fd02d61a241b68155137a26ec3ad967b075a52941d8839718d607241318139087e25140d183908763001c05386a7194e0eb41ea83b08d4f05ac344836d02aa0d2400380a7077a00c41ea839b2e2232740ef8d168d13001c0538c59006205ac1b1835507aa18ce0ef90368c5b1a9c3a8862c869305ac3cf8349000e2cd22e8c3d503be04ac5994349814e05ac00380310ba20d241cb83630f3e32a41dd96351a5a063c297858f19fe1fec8988649108a379c8be8cec8ba3001c0b5834907361e7c6d84349814e001cb268213a5aa32a2053c16b014e084c1de8349006218cc1aa83df114a213c44c920f27464ea43a481731962067c57080a30756549c49d85d0869332c41ef88a5109e399c17e803106923932319c63300620f7c44e88950a6a4b3c36d88a5109e226490783bd02e645f417e8d891962028c9728ae08c670ef43ef45f1875e1a5c8814213814e084c17a83bd072e00c4389800707c6398c4228847241e46bc9d485610aa659542f88b17098a2c82109c0a702d6001c109836302a216c492a83cd068a56dc6df8aef126a24c48c385d122a9084e658821286ff07f41db869706160b0ca1a809f06fd1606099935086ff07f41b1837f04224b4c19742138b02084a2e8c36302a259ec1d583cd2b6e0d141c487e92b89160601882fd0693067c92a83ab0c65084e0188e4d1152028a053c16b0692160496a85d106f259ec0cf83df114a4c3444d91ef235e00c42c48535072e09e40a88e5f13da0ee49c4978901ae32c41a288e12b6e084c10887250fd221441ae8b3b127e361400f88ed014e029434483930ad61d2488e84a72bfa1094494435d816a0d740d545d182a24b541ef88a5109e226c8d78031022e25645714581a30a0d240b5858106f2001c17a839704f205440188b35016a17446d29255079a32c41a295b71b621fa437188511f0e3de47ca824b0656079a2e8c1510b62138438045818062001c676835505ea09e41ea831106c6428a1bfc1fd06c60dfcac24349869205ac96a8581079a49541ef889b0062162429a815115ea32c41b184212eb1160692a80d7079a067c1ef88a5261a213c44d91ef0062162429a81510b62) (q (ReplayFast.packedGroup 6 0x3ecc2e085bf00a2134c26585bb232a15a22ddc0d1010e4fac01d918f219e3c0c5248bfa820b134c1a181051f0e5204bdb85590b75041608283430096134c26585cd1f0e520401b97b71f6603342ac82712082584442690cf163e12c406e8c23185e103c60b45cd809642ac2658343015a03f47d980510f42425c15f86bf076d0d0e02590ab1e2e0d0c0688f8702022ab4781829921aa134c55891490ba10d0e2e68f8709961ebc7d9804b21563aa475682c905a6410484b90cb0b7e0d0a3d7c4cb10c11c56558860f881e24a22e6cf17009642ac08084d3020b2acc02580f909961afc2b490d72012173207cc0ad21aa0b0c2448714809703e421084d3020a03e40688f870842132c36390d70d9a4354307804b0621183e12b856920e6183c14f8bf90d5a300a082cf1701f203447c3842109961b1c86b8569033e183c2e680fb20823ecc92e90cb020a0b7c84b4105a6ce04122e6cab50d5a2afa082cea91d5a03ec8208fb30b7e45ec3b2857e81f303e46138ab9020a17343d78f8729023ecc06f84c918611ebe3d786b589121d522e6c0f906162fac60d85cd0d9e434431e926d188104161858beb1e2e01bc60d86b51f0e04143d7c6cd21a91ad678b82a70566425c8398e3b0466087c36290c120fa435c19d86b4820b3c5c18680fb20823ecc363810500e6435c3aed0970d6b0b7c86540f989a603e418589b71f0e1ad4366875c8d6b03e4185808d099615a455b855881f3134c36680f91f0e0acc35a87978d9e38ea35ac30b15562f8c35a8fb3290a1b3c34440f99e2e0c34185875d054a132c36386cf0ad238ec8048aab17c22fc45f380fb01f1041615282a71c763e1c22f81048ee72aac59f806d17c51d7684b90d504f202b404b82c12ed6452440e90cf0f8a1224695475588c2433a025c04b01191d3686b87a91f651ce617190ca8e4b024c07d80bc8e47026c7d94715a292433a380c0f50bea3eca377c74b111d1b9622384d48dbf301c602850118111ad678b80df01f63e1c15984cb0d9e38ec5f345d9819a027c38e45d18d921a222e6c5cd011a3c5c2ec806b0ba117360468b730b9a3c5a358c2d120f91a9e06f8c088d135d44868466d8b3656e2319d0cf0dca3e1a316c2cb212d189e54d8b8b00de2db22fac5f501b603a457d45f5958a037c63b45bb899615a62dd85688bb32c2c0388adc8ba301b466a45cd954201bc5ce45bb81ea3ecc06d80e9156915a65e98aa901ea2942258cbd1179e103c5ea444fa4ba3eca21fcc2d081e3082210cbfd184e2ae406880b91f0d0f9e60786e30a050f7e2c896f4864b11b419243b78596435a1d8c0b501762c6a1cdcf2d1e8e138c7a7439786525a6a1bfc0070b2616546a54349800e357421c895518f10c9e5c886e317290c4e2a48312864b16a43d787fb10f633ca189c15119650bfe0038ac5016e31d2000c00120790a461488fe4858f40f47408fe484eb00dcc09426381763e0a109c5d922c108161e0866d26bd039e1e080e901cd05ce05a8173036105be0b784528393001c05a80bb15f106ee33e8796835f0f0420e41ad80aa36ea0b9d59f0fd905be96480a682db0b247d9416b82ce2b5c0388af682cf01b40358cc2829b43041f8904082971ab406f957a81cf1ab4b8240b3800e55a403240a78b2a467a04cc595255d012e0eb9040806302dc6624007814e026438a80990062001c053804b01660e5c0a38357234e2bba059c0a70962026602580992d1a039c1ef88a5109e00c4053804b06ae39341f382f50062039c05383570096393490e83df114a213c1f38099000e05841ea814d03ba189c16382d3011e58b41b086b1200e45ec7d0409981ce0f7c44e88951132483c0188007014e05841ea814d03ba012c29e8357029602cc1cb8c71134a268404c816f0e264b3c39c95ef27520d8481385f50d5618b2059c0e707be22944278031014e053402583570165052e07383df114a213c01880a7029a012c1ab8e4d0167487405983e681cf039c003804b029a31ac1cb80a702c20f540ee969081cf001c025814d18d60e5c053803106ae329c96e821281670bd404cc3bd18e1012e05983df113244c4053964b035e012c01880b301ce0edc04c83df113a16240a580a706ae0584ab882ef261203dc1dc81251a121f7c70f823d05fa2b02059c0b3077602cc0188007014e05840a3818f009614f41ab81af064e1ad4685811d01ee0c941b086ee8167052c003804b159a02cc0a5800705fa012c05380310a7a0d5c0b081af02ce32a41f28713108a211c894920f235e1b6cab893a9165603dc2b09333191d059e1dd83bd1951052e658804ba5aa052c00383d500960f7c452884f113244c401880a706ae05840a681dd206e0d840b3966b077a098a0b3c0a72c9632ba0a6c00707aa029c0b097f48297029c0b0839b02cd012e00383d50062029c1ab816100960e6cbfa8ca72c26174208bc6371d05039e0538161035e1b6c38589a701ed02ce3aa83b7014e05840d7906725161b6c05980f6814f045c073814d02da063c1ef889922620eec0dd814b114a213c018898519fe05ac053800707aa077c1ad8ae7198224a417f8aeb06f214240a1889d24c6226c32492bb15ea234426287df089e2ba20a6c16d07be045c1dd88a5109e00c44c280a7000e0f540a680a303be04aa0a6c16b01ce0de40b683df1132) (ReplayFast.packedGroup 6 0x19ac08a86a1219e0416ab89412817b000c04ac2af0ba101de364800280a742ac02580d3212e000c15c804122e205b2025cf17215641cc00180531f0e3c0c0808aad0096111c24390cf088e117c03b404b80962acc2c280030cf22ac429984f511361b2434b887123de434455e844d0915014e78b800301a209e4029844720e642ac3648077a1a207e432e405380061b2408290d0800702f40298f8721aa000c36790d10be601dc83982570076530c867802f091225f45f28095088e1dd43e7885b04f20a3445b8f11212e185c8a390d90f0241f461586210cf618fc36e9156812b0234044805520fa08a43f24077809602f400186cf21a2014c7c390d5053e01dc22386b508c21f3c86740778d9e434436390d700ee086411a87e5011901de30f865f053e07942f9806315fa51a4a65974f100a203c29990cf118a210ca43803d26c2231c320889d21b2498c36e845108062242001c00300a63e1c78b8023017a435404a844708963ecc07d890d15661224867845f21a2135410c823f227e430413c82a506421c9484b8fd7217e1efc089807689ab17cc07d80231556090470e907c8897000c78b80bd0d8e435c22590d109aa08fc11590c120fa0cec8a3875c89ab02f436390d70896434430f90d50be6025422380031e2e014c7c386d7116222cc89a88550eea433c30c804909aa09e4105824129ce41f226ac095089602f436390d70006434486a85f3088e1b5c458866f017a13540478241208241f492e873889ab02f40298f8721aa0a94bb69096812b02f40298f87012a4352225c6cf0179000e0298f87017a435404a80bd00a63e1c86a84470006112c8674195859e3eca05ec0bd1e2e42ac0298f8721aa135416194c3219e19fc0ca44d5817a3c5c0298f8721aa42ac14c804b0b662ab45fb80fd09121ad47d990cf09aa3c2494e40bd80a63e1c86a90ab0532008c0808ab3155a122407c82bf219e111c22f90d10be608f470e80bd20fa13247d981f380b21e82029c5d921aa034415990730e46014c0f9472381a20acc15390971e2e1e5c3918fb305c21eba391c0d104f20acc8398599101e210c2ff94850f6e433a2ecc72329023ecc01b85d921551c8e85587eb01a601043919096876f0edc85547238e4603323f5cf1721aa42ac8398293045e16644078843101a1eec01380d1057a027c066803f00863f5c3f590d70d864344ba890a7210641f48b48fb28fd73c5c149822f0b32203c421880b0fb217fc16882d720fa3ecc3f590d12ea21b5a3f5c02719a6094486081652ea642fa3f2c92d21810ac6162907c819f42ac01b82b12b86033c84b8723813605b2158c2b10ba1183e8c490d688b70ac431641f98bf208bc3074105a0e617e478b90ab045e009c35f90d7020a433cba886d7116622dc40387bb03f2420c13c8e132e2a3eca029c219006e3aa475686cf21a208d411090c120fa014c5f9805502fe022422d833e83e700dcae59097050e17fc36790d103e6111c23090cf0d8e07e486b880f10861b5a0f9c0372b96425c391958101123ecc02a81f28e4700dcae5909704960c2c83e80cf05b61c8a019c41b00663f5a293d0ab006e58cc84b852702d91f8601b95148a4f42ac020809b019e0ab484b82c520fa45a41db433f867e149a3dbc6cf0d8e434486b844d0dad04c60988682817b008c39287b72105000e78b8023088e41cc14f87e1215604041178599101a1f143dd80bd000601d23f0d073053e111c22f90d11c761b1ca3490d68cff111c35a85fd0eea0a64286885b0d5e03f446180971f6619fc84b47df8c260ad478847cf8eea216c461882f0f5f1b1c86b46b78a5208c4307c80f1086183a357c02f2622106a33fc4670f52434441790d68c1f1b5c303c6bf21ad1816162907d059218ac12385bba2aa3eca286c02f053212243ba91430189121e7c390ab020200bc8398f03045e07e4a8d880d000653ca225d0731e2e00bc2448775053e1fc442e8e3b043e1f1c83e872522fe3eca0fdd0730c0a00bc0fd4195a1aa17f48558299005e012c2d984d508963ecc8b787c7118a065486b86b70b96181a225c03b00a24a7412f808888430914a7641998d86435a098c665212d045611e82cb212e19ac22685f70dae22cc45b88070f7614a4ba090731f660abc8bd4095809616cc36786c721ae025425484d4812b197c868861f0be63c5c0258ea71d5604c4867914920e638ec14f859929963d8ca348805101a203c2c28487297614cc22588931086226444e86af0c82483c389874b032e14342b18115012a0662098c65f0c3e17cc0118489089a5c64513885310b6455c44988c3116e1abc33f86430c7e1c4c2c3823f0dba4c1a082c61127fd012e02590ab020a10842dd8f870262520401b8fb3019a09c438e41318b763e1c02590ab020a2ae42108279184e3c5c07f8fb30136521406690cf0012008401f80411fae41cc11781f910161f640988c1b099203ca098c06d081e04c22ddc04b2156041455c8c27020203f478b8fb300a216ec35a84c921aa1e842e8c6bf0b9b0edc84b45bb809642ac0828ab901fa3ecc82081011e2e309c21080f90d7e435c31685699f360d0e16a90ca820b012c8558343020a03447c3856915662ab45308f03053200ec86a866b0c261a8426988652ae22ac430790ce8ad304140688f870686012c85580fd2082)))) (q (q (ReplayFast.packedGroup 6 0x2f8417d8aae89ab548c10583770e061cfa25bc72106ca47aa0e7d371039d124e01d91a4890f057c1a54075804601d2216c0dd024110860128de8883f107c76e80fd1dc5107e07f81011e4d106e0e281e083f73a9474e84e31c3507a62ff94c90b310646223842c806b03fc3be4003806a1b1c001404b8ce20662016c2e51f665334bc0400380061b3401a4003a1ae00d400190d5005a06440259097051a0a1c7c390730082095cbc08055099e0222025c27903d23c448a385d720fa45ec02541e9a1aa41cc14f80cf1f0d0646016827921ae435432f80350006120478b81fb0322425c0f4828d1f0e3bdc86885f30c3e106c8679751009a00a48ab82192b9a436436a90be883744fc120977e83233c5c86a8035000612048a3907d032243442f9822b009a126c9b38035228e41f47548ead070a1ce2201c04d0096010c42841fba1aa00b4839829f1f0e17fc86b8003090206448688e3b093e013678b8403219d00b686b90d5006a000c240819121a220bc45f9141005a013478b81fb20fa5e0412fc2571a660a9430b8619011e4364867822922ce43041908fd683f700ec12b8ea91d5a451c02a909705c23ecc8aa95d103f302240aa854d230d013601690d70006120441788c30f8a22fc8a08ea91d5a23ac86781f920fa5e041718497093601320fcc035000612041209147227e425c1598f87012e008c061402da1ae000c240882f11861f1445f8809006a41cc32e8f1703f2425c1708fb3005a3e1c0fd977e805b00b48ba41fb84960144a3584c12b0107e60018481105e22fc40490730cba3c5c01a81f920fa088457e82e51f0e3ecc15389ae83f341cc32e8f17006a092c2f481991f0e00b44464199854e44ba0c8c6cf0069044642b841a819f00dc890407785ce432a025c2e51f6500d601a8607006a01dc309804b007642ac1659097055e07e203bc035000612947c3849d219e3c0c067807721ae00d400184a51e063e1c24e90cf005e012c855848122de030c7d980970f52425a03bc035000612947818f87093a433c017804b215612040fd880d0f8a45bc0618fb3012e01da01ad0ab006a012c08890d70842064483e4111a1aa000c0258035022200cc7c3819921561ac401d8055048a02220ccc04b215619fc3aa40338902127c01990ab084241f4162909702530ab48c44033a19e434485590d70d6200ec86a90ab00aa09140448085088e00cc13c895b234100ce2f98493105e08ec45f90c1228205e40194111a156012c01a825f0076119c088907d032a0144044411188ce01540444035a1aa42ac83982930006120401a8f87058600b4088907d0252434411885292996203432f86650f8a435c84b80c3012244da088c02d21560a4c2ff804b0006120410d879b101a203c3e288c5058a0442094cf3d009504468b7950b0e9a425a01ad0d5215641cc14985ff0096000c2408ea71d5600dc24f90cf006a066486882310f361fc420f880b101e111c3ec88c5108620bc2e286850d06435c320858d0cca198433190972bfa1ea447488f31f66158c44582cf2cca41f4088812900aa05840434199a0e600d486a90ab052617fc05f907d04361e6c40788c52a16435c0c8c2b9018b1ea40ca40bf80aa094c3f0404ba1563c5c02580bf0189045616890d72756065205fc2790006120424e84a5219e3e1c6ff80290202045486b93ab1f66024c05f87c3228223ac35e90d0822b000c2528f87093a433c08a8190818b012c78b90ab0006120424e84a5219e3e1c0148101018a1f0c8a088eb03231b2486840bd85a20662025c04b1e2e42ac001848121aa02f47c380230532040406287c30f8e1f1445a91410f72231441584870322425a243c2990cca181440d90d08323120414c819121ae04047548ead0d8643442f9823d11d6171418390cf0c82125c24d848720fa122e166804c890f07947d990f105a60d5c225d0cb067643020f2c62f0ce212dc96a86ba8323542c168882f0bfa17ec83e90d1219e436431582470092117c32d8705032102f686a804b215602f413c91a10006127c30790cf0bfa3c5c001848103ca434411e8403aea223acb5986d683cb548c12386b0817b43540258f172156000c240849f219e17f40f280bd21a208f4ba892c311d502f685590d5017a435ca91824720fa462415cc2c5212d0ac68558ba507ea01920f2c003093e433c2fe804b1e2e120415690970cca0794868886311d50796025800321563c5c0cc80bd893e433c2fe84812a1622fc8a082d111d641f4868862b048e548c1569097059216ea025cf172156000c2409073004e08bc02584a51f0e3c0c08080c529fe1f0a026c3852195012e78b90ab20e608bc013800309024354149879b101a1f14025804d1f0d012e0258f16812b0ac484b404b8006120485590d520e617fc1498027045e1e6c40788c5101a216c24f90cf11d6434436186830cbe435a001c0030d9a012c05e803b0006184c85580950d7e082c0f290d6812b02f40018095215507e610581e5848a1ac2067c7c3101207ea05ed0732156012c00180cf1f0e02f4223846721a217e435b40bda0e6012c00180cf1f0e00b478190ab2fe6433c0fd880d0d7e1f1486b916f1f660b2c03bd0970ad24102029c17b03c5012e02586cd0005012e78b90ab0096014c7c3810100ee43440018613017a2ab435f8dff21ae) (q (ReplayFast.packedGroup 6 0x9c3be4131800e284a094c15703350256335809481f30044a1b40bf8cd6382a04ac75b106901de32b8655011101362108e70806b3ccc7c084e31f0900ce238926480475fc47a240058066000c86a800702da00148a390ab006a086412282431e2e01340948f87053204041838829104e1ee43e081e51f66008c03283c30561008e01190ab0202435414c97412e4e111c07c404d800a00cc01a824702da451c3684035806605b40029147009a00d4a6b83c324aa065201ac033000a00d40b6404da28e42ac0018007006a18bca6b85cb1f6604a478b841f15ae08e4169844a806b451c85590d70da2334c16b8fb2800b001401a80378786505a01ac00520e6435402690ab052605b400180070066019416180770432435485582930bfe000c00381e51f6600d404f8037019a4b540984077809a000c003907321aa42ac1498065058600cc86b82d505ae432c7d9825f2081001683990d5009a42ac14985ff006601dc86b8005012a023c16182d505ae432c7d9825f06760ff201ac0351e2d02560029073215608b4117823121823c5c86883690dd9001683990d50bfe42ac14980770006001c0328005058501de00180070c5e535c7d995071e2e08bc01ac0270069001686a90ab052617fc001800700ee1b446698005017e3ecc8678f1701fe182203bd0ab045e08c416c404da0e601dc1878033049a434486a816d0432000c003830b009a071403240778d8e05b483990d500ee053404a90d1061a023c02681c4812b00cc86a830d012a023c0e2c29f1f0d01de0b6907300ee435486b865f0006001c0bf8065054e3e1c56b80b7299505fe13c831080ef00cc83982db2182435c7568ea900ee38eca838631067a362c0bf8465011901de8bf833b00ee3eca0a6d073029a00ca0b6d097006609940b681e90482090c85583fd07ea181c7d981c505964ac486b41e982da09940199073061e07a46de824f284507a60018007212e086486a82870bfe42ac332825104a60ff41fa8f17004e181c0f4877d1f6602dc12f8f86817b02f4a83414d829a0b6e119823505b1099684b8003000e00cc0b68265048246840328607057e3ecc8b483b684cb05b486a90970006001c839828700ca0c2c15e416da12e00cc13290ab05b6535c0b642db84ca173485542d9a1a2541478b42658d8e425c86b904105be0b8422790ca84bf01640e295e0832b477c1fa4131898a537208ac1c52e0d02f601d8055092610f40444095849a540c0049810806700cc10c90d520fa045413290ab012a04c47c380bd21a217cc1678fb305b2097c0ca42d9a1560b0c2dd4131a15641f405e82cf1f661784855907d0262099a166c27904ed0256132809521550ae61e190ca809b17cc8c480d12242435c2408043006e0132132c115061e00ca08ac003000e435401982cd2156045429341959d5a3aa478b8101004638742239751102e45242ce84970915045616690ab20fa045413282b9055a26bc0ca4265822a0f1416680330bd20992168c7a90da104561e282cd215641f4019826705720ab408a42cda1aa000c003803308063e1c166825705a10b362018f8720fa0f1486890d50066176478b80230be6000c0038219059a425c1528065016a38742239751229213143638afb0e02435c356900916090b3616d8fb305b20b322ecc4031f0e000c00390d500660b46168907288070f1486a8033080600dc89085d88807434483e85f304320c2c06884810d8e100c86b40f9890203e2303c71d2155149e7c382990a4d178615685bba7560312293c06503fa0b0a1e2c6cf07890ae615c90aa878b02f483e42d1853e0c2c03242cda19601cc820425f84b61bea025c09f055a50a2019c04b006641f2098c2cd059e432c7d983c52be9031616890d6806742ac86a80bd21a21b44113813104be00cc7c38299011e031415f40338066149a12fd0ab044e43548398293011e031415e4131817a434431090ab044e097c78b804f21aa000c00381311f0e040414c830710521e9c93b4131808242ac1678fb30262214212fcf1721aa17cc8558003000e41cc14980270cba023c3be880f058603fc4218fb30c865e2cba840bd817a42aa098c2ad0571014e13c80ca8097014c396860f0006001c0258f8720fa43542dd90730cc218fc86886210be61904459889710aa04c456b830d06ee181a098c5f3000602d405b825f026116ee396829f0b76178203ac04f00e9014e86a804b1f0e183c30f90730006196c330863f00a641f48608b7d0c2e34cc84b82db20823ecc92e83448cc33e1c83e90d500063c5c01186cf21a217cc330830d011e44fc05a97511c391986001800715ae02d404782a50bb1196e0038ccd15be0c346e1461f8006001c14f8afd0bfe023c407830d118a332c6668ad7016e3314a65868520821d3c3b391c103c61b6c1e9952c8c1f41f430f8f170c1e41f431f90d10452014c860463f8d8a183469997808c3f08ac2f0460fa0fa41cc83a821f1e2e014e82083f100a5181e788951f0c2e1cfa302c56b27e1098e33e82628bd3014c820404b8bb241f402590d721aa027c15380d12852032c2409073008600dc2ff8f17043e01342f0c6cf21a1176636397808ba33dd474545c5a28a20ba2ddc6210bf21904a3394c68b3314fc71f4569ab9e178435d452996a601b461042f98a520bf417c8aaa8a53) (ReplayFast.packedGroup 6 0x3c32035c16100d61dca127c0a703ca05840ec84d1072a0eac0688f51049e02e41238bca849f13440688f51155a100ca4883bf070641120f2d2030041029e053802109a230b42688c151566301c1ca81e5168e0cfc121c37d0ab20c4c14f805106565024a8441e5956605841e4920303b21cd2053c4b700430e94053800703ca008458041e5875a0e94053800700422c14581874b0e26134457c84cb09a62bec9fd83c482fb10d48a840a7814e008455d40a7874a090c053802109a20e540be886b0b2e2acc5548abf155e07642c892d72ae905f612180a700420e545548abf155e0b6c49440a7804213440f2886b0a7e165c18f839702fa07545598aaf15260d5c83783ad0756090c0688aad1efe19f414290c9014e423a0f2c3a5048600841ca81e5232e0ee49d38abe83cb0e5401082430ece0794557424380420eb455e40a7ab164f3a013cfc92ff6414a010c3a509a20e540538021004e303c6a4824310d6074c63e83ed0996354a121cd69181e35246ad8243054e31f2121cc0f0ab2035c26984cb1a7a354c20793a122964d02013c3ad014e134401080071852312422d802710d6074c5ec83bf09a6132c60e8c3301ab10d488b929110fe142c47f936c804f001c1ca824f000e074c61d84d11852134c60e82e928a1008605384d1072a00840138d4d1826035497f824281ab304c2688d4d072a03546af886b03a6090e64083ed0996355a06acd6b0dc6304c2688d4d016e0e546098d6b09a2353406a8c810756063c032929b0cfa194a0f4c1752be1009e1d680a70e7a009a0ddc54903cd0356268855903a60a7ca408f50804f008405383ab01aa13441d58065039203441ca8f5103a60d240dd8027031e25343fb88f51a020ac2013c06509a231fc1e380268377352c1328c7481ab13440688065180e304405c83e7004f19f47ca8f932b9e0352010c0a70376009c269800709a223b42708161075604f40688c032bba02e401081e8804f029c0dd8cc1014e06ec269824310d6074c2a484d1075604f47db8026848721ac0e98395048e112a0f4cf7b0fb63cda0ddc4d303760eb426888ed000e308461f843f189646744448875091e0eac60141bb875a029c9a181bb000e30f41d582ca83770e541d581bb0606090a0ddc00701460b6c5e540a783d2029c2688395075a0eac6b38d49181e0d1c03240a783d213441ca82a3171a2e645a183ad172e06ec05342a385c207a42688395075601941518d4d068e304a151c3ab03d201941708395054619f41ef88f310ee41ec1a384cb18110d1e33e88f085471d2c2688065072a301c08a81c904be0a8c3e588fb276a4dbc70495a685c314f40f484d1075a0eac06882e10996113a170cc1109a2352c05b8f51072a16fc2e084d31a7e01b418e8edf04be57c4195920483d307a400382e1099630ca170c1e9072a0b8400388a9099630da170c00709a20e541d683ab16a2312c61580d1027e0b5c1e680b910cd07a61d6800709a20eac0f48c291892116c3778bfe83d3124c1d58007072a07a41ab834d00da0d1c92a8bdd17b60c5c170434789a20344003844709520e5406b8f591e2a3b7c0be843d02420d1a249c007072a134c1758c20868f001c6158c29168e30b41a3843889171c840aa8371069511c623d93d526bd119607b8c3a88b7311c0038d66889f30d40038d54889731fc0038bda869b10d42d2853d028e03748028fdd10fa1cbc2ad42e1869a0b8216fc36111c10b6e1df97108597001c16f841e814f1cb42ca825f0a5e1b8c16582db014e0494479888b089613945c6840f09a62e2a225c72d04be1b8c16d80a7024a23a490784c5119a2e3a0b4c531024a05a221ec4392db62fea18fc15103a6165c18f442180ca304c6408b05031e114c06d9694817b091405e441f98f2001c5ea4403958a001c55443f998e6001c5e743c595ee001c55843b7831e0f3c0dc83b927dd0da6777901f046e3f821a1cd5d1a7e103c6a54287800e0f541438b4e867f091c5e841bb953602dc2ca874b072a0eac0dd8064853f074c14f41bb909606ec3f9431d8b1621ca183d62705ea5672170c007167a0d1c5ea4027800e0e5401381e7023a04f416d8bd505bf21e45fd42db8a5e1b8c16cc58d19c5009e003802705ea2ab216bc357000e312c5ed81472c0d0b4e4668afa859704545cc42b989e22bda158cc1118fe352c153d59f031e34ba14fc54909720c749cb4287800e2d441a68b3c84cb1b8c0b7425f81ee140a128c58d2bf9093e5ec8247ab3e21147334243800e090c1df853b07c507960038abf157a0794549424391522f6a0f4c00716a222a45a94027800e2afc5568007004d07961a38928822b1b8c3bb40c598921ab4619402d98ee1ab46404027957a5b2c55440058b1a1b8c2979566800700143668003005a090c7d981e529ae435c8558027022a0d0a013c62d2155000e8558f17000a07a486b800302023e1c252845b01a1000e0f490d7048e08648558f170006001c00280c5004e4342123cfb3048742ac16982b88337051c7d240278596425cb8a819b04f2009c83940c5805a0944a11402d800a41f406286c10059031683e90ab018a07a635f8004805b00b486b41e587fa0cec1fc419b855e5c520b6c5d502d9065619e833e82db177c35041578cd60abc3098e0a826304c44c4414d9ac2001c62040278bf2))) (q (ReplayFast.packedGroup 6 0xbdc92a83cd06c623846e283450e5626bca83824b1ef100160a8800700422bfc3a5839504a2001437188f306a202643fa87d1077206dc06b83b9072a0bdcadb835c81a3001c0108aff072a078c5c981151ea2356406884491a7609d4af5412395720e5445440e38362038a08fc98d000e2852071c3a501c600b40108b4d24062f5c0108c0d05460efc0a3874b00420e544a883071862131461340e3874a0084003802d1726480c2938529072a06ba016d2d5072a161c108802d0246047c00380e30756300c62485350de1038e96a811f042200b40918007072a161c07183ab1806001ca6f8c3f0a561bc208fd2d5042200b409183ab074a0194609818f02de047a0d8c15503c905be96a8211005a0eac1d280e326ae0ee42104123874a02c2071c02d0422161c96a839507560e9405880e3000e2d4c21e8c0281c74b54108802d074a02c41d58c1300ca063c071811f9ad20b2c58240e3a5aa0e940168395042202c46098b99075601942c385b5113636142478d4c81632f740038c80805b08441ca802d07560e940588065000e2f2c1df91f511564e8c36d8bff0a9e11bc32b891681630e5417583a5005a1d2c2c3839501c602c418e8c0e8163149405840e3805a02c4292874b072a537c071850281630e5417583a5005a1d2c1088587072a02c463e82a7238219f416d40b1874a2f343a58587072a02c420f80e38a561a1c1cb40b1a9b6241463a840d109500b61088587072a00b400383ab01622d045e585b5077e226446888aa81630e54175402d8422161c1d2802d179a2d0c1708aae805b0eac1d28065042200840ed874b0b0e168c1ca816f1c72092429b863b072e226444d9131241e46bc8f78d85205a5bd40f586d50bf619ec016818f08a616e49c588ad0362158c48e8b01023e048c41980b1276a038c239402d87560e940328211072a05bc124863b1136361444c920f25aa31d463e84c5005a4ed2124ca9b16b209245ca416f8b0e05bc31d889b235e3614188848f08a62be2188cac518ea02d40d5811d024a10fa0b7ca9b16b205bc229872106ca1b6c8d791bf06910b86b7e85b48493063c16542118b0e4b54010839504920eac1d2819f066a0544b3d82e1000e26646018997157e0ca46169203189214d4248831f23820ee43a481b706c60e4c1a295b7014a1a941088bb485c30cd41d283ab04924b541ca806518262c141888d6905c2599c1658d4d113615848f791c104a21b6c1e98d5e8623019405a815105c23534a6d8d5f21da226c45291af261a06ac08e969f00c64f0c0324249872a09241d5800705d61cec55642eb877a14ea124c74b072a0c9c90183ab074a019419a8545027a09246078aaf23820bac36d924b180d092619383a5075601940108335027a15140a8874b0b0e0e541f3966723824e8c15388991136229436d83b90cfa483c8d7930d249606dc9da80d115f2072406b8e0905c63de41ae8f5f04920c421f3c3a50756019496a92030b0e2c041708d49098a354ca9593d0866b00841d297f4864f480c1ca83ab074a019419389291ab60bac0064327874a0eac03283270e960e5429590ed072e226c36d83e70dc646bc58080b503560474271836324aa0f346e28335135e33dc7c643278e9600841ca825f0c4643b41cb889b064e0f9c37191af024a12ec580453b85ea22aa19fc3a5067d14be0038c448a5306046ac452780420d1e63d800717ad0cae2b692de85470a8c1a341e586fa1a44936872106560794b4f44e587c612e6422910d2262483c2aa85532aad124e6b580071895124636d86e307a630fa247c18f0b6a226c8d78f9d0b72047421fd6eb001910f61dd82f50e2d10b67e890af09c642d2209c52b29f90f7e271901c878f07c4a1288e6872f161c3b8434991360d221c1c7050a8611ba1a4c63b28f614cc5c5434780420eac5fe433f9ac6001c6214329a1d6442c875889b10e2594a18fc30313d90b6e16d8c74863b0a9c8e0867d0db60f9c1e98c06862730340958bd685d7599c44d88710b0e19f405c8639054d0b866c2841285b71b6c1e983fe85971654b33860311350ac611d82231ff50a9eb6296668547001c959417d881e162c0be413986c6055409c8081030d0a7e8238489209d008696a8020850b239443742539112157c68e422d8f4a377c39f4021874a0082053c1c900c9008601085470e420d943a287410656029c0aa81e703cb0d2c1298c24814f008405381e50a8e1c8426883650e820ca419587210a8e0d943a086db0e8a18dc0c08007096e0f2426586cf045a0a145c8422d811a0764003816b000e3bcc7738ee91dde04941168cc8850b2e2c5c688d3171d093e296831c848703749ac87c901725b42053c3ad049e029c1218a93157e0a142658ab4850b2af43a584d3078a10d41428ae508050a161e2919707721402121c24f014e00841218b431826132c6088591072a30242698c05050a2f3488b887b23de1a1c8cf428598221d2c268919707721b7a121c4cb014e093c010828516a630dc1218bdd01ba134c610911711024c349fa83c917e1090e01084d304850a161ca81e5048e0bac5e9426f8ebe3b7a127c24f157e058405381e503b22f744358c3f09a6132c2948c21085a30da127c24f014e3044268839507561d2c2c88aaf01a2019405c867d1be61244b7a84cb11d209bc60442658442) (q (ReplayFast.packedGroup 6 0x123420684f3023a217c65e83950ac2132490780ab07562bb41c741278206044426783e10b12001c1ec84c91a85045e08881030992045a086cd8f1ef10036658878b07c2001c0068a0f21da226c324852b0f160eb42c4800d03da0d8c0f24103820604343c58111024e040c0d3800707c20eb42a2800d143a281c2398395079a51e20d3c4d90f1611d4ab1800d03e20f341754103822232c4081414987021c6a081c3e1000e1e2c1d6800d143a557c0814127822232c408bc5890f160f84003800d07b2282a086ccc10759029e2cf8007021a17c4053411187c2001c48d878b014504362a2929f244e047420693cc814732c4006c9ef07c20034003920305a604341d6813d02a2028c6a08b7b25ee334408892288147001c00683e124060b4c6b58d692cce2264985889d112a498c08681171aae0eb4452930d02a21314914843f0ff2028c6684117875a04f42a283e1000e35a429a81510b120e0c03281171a822dec97b8cd1089248a208bcd6927424d7497692290d4633443a38699022d04361f08007001a35ac9018d69075a357ca998067823a05441e68363000b3d04002400d801a0b4c1f092030b12001c033845b07b2355408684c91a7d044617d8a3a821b2324452930d113621c444c920f07c2001c2c483d91aaa1c4c50f8a1b075a05442d9810d0f1e1e4cbed85610ea61d4435584c51a9602dc21f8457091a333c20888a30ba6018c42093c30741019e00682d324060f842d9806727460ee40db80d72cce226490788a5261a0eb42a2813d1b1205240854067875a0f842c4800707b2354c033848f1a79019e1f080070b120f646a98a19075a05442db88a5261a495403380d701da03ac00f84271a9210fc3fc8ccd0147018c451400da4060b4c1f08589000e0d0c00683d909923552006c44707c216242d985a30e96028c38996672746226444d83b9241e47bc0db93b501ae00349c295330dc6094409381a70ede0dac24185fd0221028e1f083ad02a216240038a1907b2354cb3d9255079a0bac051835c8687480c16985b307c20eb42c48007082613d444c889b261621c4081845b087a0434bed84c51a960d0c547410dacf6001c5108151077206dc1cb8363078e0baa081c5890b660f84003841309ea2294986889d112a226c8f78899241e168c3a5810d08421c4c9d193b5077206dc06b800d270a54cc12886e306d606a40d38733117e120c8a088eb1b12040a006c00d1b1228ea210c3e1000e0eb40a88d5b084249541cb83cd06c60bac2c083c781da0c741e3410d8e961624003841309ea2294986889b23de22649078a191422281437187132a6609446c4899302190b4e1f08007160a0b4c1f0800709222c0c2568afb075a123e0a8813d16f6151426c815124aa0f34220848e895b1d2c1f08007075a1ab42a5961b15f1124600383e1123e0eb4169854509b216cc90181510b122c0458183c50a6a1c4c3a584ad15f64ce41dc81b701da03ac0338441003e1fa4247c36322aa0d12169c3e12406001c58283e10b46001c1698b01160624a4371874b119254cc8e084c51136069c2418af885a70f84003892916060f840038c6f05a62c02239c5890e31114e0378a5687b3037c1ec4449816e037c17d9242887f0bec72d443d9ad634fc23d8d5488432c046b48d532a56037cbb9441f83da0a8a200d40b03150f9eb248fc887c73b7c7bf823f1f1d0f8693d83ac87a73bfc81281011ea10eb62d989b32fe90eae6a997311a910e960fe82a6872f0f340cf80d127750e4e7c78f7f0e623e521c5cb7d218106ae05a839d03550e0e06f8589016a0bdcbcd436b873a599c44e8895113647bc29a85890b461b8ca99876f0e66069c241882e86bb03b41e343498db6047415341e98a8a07a219fc04109a90ce6068932a866f576c060433581a233e2199c0d11a190cc62cb8598865f17cc36b432788be452218fc76506d50c7606887bc862b0344b1e43138036107a188c0d125d10bae068838885c3008465b42db81a215c216bc0d1066d0b2e0688332854f034419c42a381a20cc213ac0d12b45092e0f88944849303445b7421181a20e420f5c58506290796068894683631d941c54005800a50620d7c3c32dcd05ce068872882df03441974139800a0cba091c585080104562a185c681c7037c2b240d1875a0012051c54d027100b61df84e4800b00840168005067d016e35684b2805b00b400292d5074a124a016c005072a00b41ea83ab0146016c22583bf2da602661df84b880b700141d580a3005a001c1ea83952406116c55e8303077a4192016c02d000a0e541d583a50146304463f8589031e05cc581402d805a00141ca920307560e940518c1108b616240a8836324aa0f3406b95b71606523c17b889b114a46bc986835c805b026400383d5000a4b541ca8b510a6e00b422582d7077e051c87b845b07c20f8c1a98bef0cae0e0c61e805b21d900b60028099000e0e545a883bd240600b41ab968e8133001401083a5172e30449c697f518fd00b600283a508b50016002802125aa00b42978005005a4b5401083a51ac90016071802d00420e9400280991882077c1894099804200b41d280e3000e35840028c7b031e29cc57f4005804200b41d280e3000a31040918c0c800b0e9401682a304f2008407180071ac22bfc05a80d1000a356409e80b504f2) (ReplayFast.packedGroup 6 0x17b42ed8a911466043caf5815908361e72128c0d9098a0944003849109c22602248c163001e0054247808705e2101c248892112762494494840f1e3628bc1bd894a89230944003897f04a2001c0078015003a0064abe82f102c6003c00a848f010e101c248806d081e3c6a248c251000e25ec247c4c901b1094612892f9135610fe006897684a30bc429b92f9080e0d7448f8a21297a3b5c5088a09290e09444bb435d8a6e0efc99f927112021e44351815901ae48ec2de42f1a5f2058c160c94f000e250a15fc90f000e247a153c29d20d5083694684bf0d7e1b1c0dbc0d1035d00060db8000839b179c00c8277027d06be6fe82bf00c905ce24791a121160a2c85b416381b216b4aa34143924a24a449a80a1124104fe1608a4f00c9028e381869b054d023e1a985ce80cb04fc0038065011e028c38293e88147023c09f800700ca4ef490681630146023c09f800700ca0ddc1e18a6f06b9028e0478181004204fc003843f00ca4854047c13f000e01941af811701a20f0c9de82eb24660d14136857925d608340d7808f1a5231ac69687130782028c68c80e90d5a0bc465c879281475c1c25f408f827e001c03283c305d60344919835f068a4bac0d7857904da51e49de8143087e5c1c2708159097e028c0b98d1b15e234c4636808f05f65aa20a1c13f000e4b04032413f839a12445fa8aad02862ff4a5c8899027e567cb1d8c028923132409f443fae7e01920e6c3971795050e265813f887e2fe455680df0d5a07345a0813f17fa50f40e08bcb1132050cb9b8bfe88ab5ba40ead0f90f2904fe09f874b155a07345a081d51a06074c5e5841595ca14244a841d5955a07345a086ad01be10d43c68ae50e262f2c0a18bfe839b037c356841517fa07540e6878d15962fd423684cd17ed073606f86ad082a2ff40e68bcb03aa141c40983bd08a9105629b81c124dd07562a9874b027e0f645fe41cd8d5a50f40a38bfd12a21d2c09f41439fda2ab40a18bfd0346461460141a3877a0f642a985511026141c5654143827e074c6818447086a12f460180b3877a1d2c40940a38922028c0a1886b03aa02cc0324143892221ac24880a315861244051814300ca075c54c80a3027e2ab40c7814724664a9c57a41438922028c059c0071559028e05181a3179602cc0a141a3afde050e96a80a3034631c40e681428347068c051813f09a2319426580e318cd068e05181a3027e073403281b986ae4cf20d1cb570346073403241a3800e2d020a1c065000e300a051c0a300ca4b2c05180650b2e5d540a1818f014601940d18a0314022e240a380db03721ff493092a502e6023a0d1c143031e29cc09f41438146019409f8c030e961c4cab493b31681028e00380a3180604fc09581b507aa5ce2051c13f2c3a23f49308901236a12b41df8903109e590404788ff10fe06d439684b30286001c09f87670a7e165c2d584d912e20a1c4b9967b027a55944518415014618947db8bf508f6068c373912517f112ce9b9813e895b0efc0a395952b21124600d8065000e2fea247d1a104fa0a5c84e4283aede0a0c83c828b20c50a0e141829d213912366a38007184d1216509800d12e9120e4e9800712d911f60f88d06843f3c7410f907e88eb395476482371bad11ce6278007179111ae60983c117990fce1f9829d05363d2a1f9cf3905423faa1d9c30f24f90dae13e8f2f09c63d9a16dc29505123f2c2719084836f44ec13e8dc8834f0a8485b4117a5e20f0c18685b301a20d7c9de82eb068a045c0d381db07660fcc36d870b228e006cb80816e834f0f0c1af8dbf0f120b6c1a282eb26aa33040aa801b230e14ac2c190ed113619240d381b703c9045e1e1835f01a20c349de85b32ae60c349de811707860bac1af83452e0e4bac06881af0af212fc1b581270036312c55e8c350b060f62147cf3f1e8a0a3c79c443fa5aa300a08bc43f003614ac2c390ed113619241af811688af405c11e8ef2887f0c349de843e889344fc4e54023afe2525c011443f991a1d9c186836a887b068c1388646884319248d797b3090a1aa2209c5892a610f1e1e394528823036c06f8bd2880304740d4840087cf05547a082eb2cf61c2418e824a87c32aec0068b308693381c1a480a084df58e413780ff02023caa1d3ced51d7a138c71341cf839e148c22188e6839f11f425f857b039d0c361d3835f061a508a119d077218e08cc78e43c7828e1ff49308168875b463cae8421d9f623eb410e8faa86d308a47f9422f86d208bc774823d1fd10eae7dd82271f8d0e5624e8a3887071c9c9eb4381a38623221bac2271dd508be1b48231045e3be21b5c375295e04f413a85450f12178c0f3816f0c4a05cca8e435d81a255ca1a1c3e720810b4e29b814728b90aa606883c326120d7c3c482eb05b60fd42bb88b905520252128c89d24c2226c8d788992262063c0928147271651ccbd9411781a20f0c08b41b782ae172c9f0832d03cd045e1a2811705d5069e1af81e507860bac6f38557003254ba093c0d1003614ac2c483c306be0d1417590ed1136192408bc1e5228e0fd2088c3c31de1040e0689040814f1ae480440a38a8a228c3f49054801b4b541f0800d000e288c051400d875a0f842d88589000e067c081854d001a044408b875b0b3e37dc23584cf024e43ac05b88991136029c8d788710dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x8d22adc007001a358a2abc613041612b221fc0d11c2d09e634d87030545019621f8064842709e4109443d887a0192224c2790891003e007806487cf0f9c0324395872a0192186c30d00c90e5e13c839682db09e40b6409584f202522a8c2792a39152e13c9520867f09e419f454384f24f2218fc31f00c90c7618e8064862b0c54032424b84960192177c2ef00c914ee38480648a5f09e48a6452984f2382a293d46100c9148e13c94288a4309e4352451384f2256a078c0f100c9141613c971489e709e4788424984f20922273c27926cd139613c92ee85c30b8403244d5a0ce019225fc2792a3d12f613c9522866709e419944bb84f244fa25cc2790ce50ad615a8064875f0ebc03242ad855a0192159c2b300c903260648064855f0abc03242a5854a0192139c27300c9031e063806483fb07f4032420b84f2082a259c68b00c90c2e1858064895b1a64032449584f21a82161c2c300c9124634e806483ff07fc032448f8d260192104c20900c9081e103806485770aec032427184e20192243cde700c910b634f80648837008478087072ab90c1e1cc830687ef0fdc03243edad4a35b41f680dd0f920a5c87a43c387860baa1cdc14b0a0e204a0cec19d003d0b6e1f58388817f02fc1968b14817f02fc186913f2356184c10580451b8e002c23f83a900ca006c8a68034817f0c3489f91ab0c26082c0228dc708fe0ea4032875b003602fc16d83eb28e102fe18691ab0c2602fa1b5c41b06d60a5414b8f8b1f22138c79a42db94ca0e6c144900b1f7a138c80840359c020b6c7e7803504fe3f34271909086d710b41508f3085b70b6c1b58f3088fb144c29185211c8910fe0fe836102dd106e7e7803505323f5486684e321a5003e007847c87cf003c1f341cf801e073a1c1c00f0705052600781488067003c019440b801e121a204c00f0d19101e007857c8497003c12543f7801e15ba1f9c00f0f3106160078184876b003c92f43a5801e200212ec00f04b90d76007971a8673003c9b84335801e155a16fc00f239d0b1e007833882bf003c0af42c1801e0cd215fc00f22d90af600787ee853f003c3ac4277801e48c209bc00f026d0946007911c846b003c2f7401f801e007a119c3c307ed078611981e1046a08dc78a41e1a63641ba0e6c30d225d07161868f0300c9058e63a800717a105662a78742828739cc2738e14804f009c00d4127824e41cc7ae82a120f1049e09381c521a9049e14e829b1f25047e1f982c681b3008491c40cb8d2e0192050c007131d023e366813e810f07c40f684952876019200cc2bd1c22019200ac00f03e25092007c0d10032179c0078277002a023c2cf9628801f023c00a86eb001e006476b80cd00ca021c3668e16810f01940078019011e3b5c06680a101b2005426580870bb604fc0d7820b198209547e282c103c627d41ab8dcc8143003c2ed830d00ca385c366830f041604fa047c0a1011e049c510408f81b258ec050808f023e021c0658143036a003416f8d208287023c05082bf001e006476b80cd03be3d440a18a09016e25da0a1c087000e04ac4b440cb82b2023c050811f01b2102c204928d028612fc35f80ca82b3023c05097f4824f001c4ca40cb800e3b5c0508407001e006406681e312fe0a7c7a840a19dae045c18680650bce176c35094a7014229f44c68a3d0cfa02ec7c940a1802a101c0108f530399000e0688002810f021c050808f14f5028608b8250803b47648ce401581b2132c065808701b2049c0b18ed7002a288450c8a1114121b8c52a84c91409005600380cb132a028476b8163002a14d406c947b1132483c1ae963b149900560b180a10a6a078406c8159099213d444c920f06ba58b40b180cb001e007400c8015076a4a1452a8a3486bb0ef49b7415981b21ae435180a1000e058c8e689988143058c0438a630a563b5c52280cb151217ac2ed870f01b20d7449b82fd28f62264452920f261a0e940ac84c901ae28c405093f52d5a04744f0831512b90e9604380d90d461ae4545874b1c810d7676b8087148a032c54485e70bb60194350867d07320bc606890d485bf25244cc4251810e26440038a1883c3032c2c1858714d5058e08f8127824e045c4c6412781a20c3403280cb024e29f41ce808714f6237c2f585db0e1e4362065c087011e078400380cb14f6049c50c40cb83c2001c0478cb125aa032c08f89ab144a232444c959f057d032e658830d001e179c00c80cb02c508361759707068907860478cb125aa003c00e8019002a2664abe8969131a48ac487416384ee036420584090419050e51289771442003429289aa821f0e7420e4087a5f2021c08f808f89960362043c48f05e24be406c85b30a6e043c128874b010e247c490835d28f6244444c889b241e47bc1de850525c2150c49484c5011e24940a189152c4e295408e836500ca1b6c1d24087a5f2021c21f848f25f2021c2d9816301b2078426289f4810f094408792f90b66058c0078015091e021c178835d05be0784af589ac85bf14dca3d8899241e2294986874b077a49ac3c887110d46056406b947705be2752128d2f904a22894003899884a320e406c410f81b20944087893f273624ea087c2510b663b5c0b1800f002a123c04382f101b2101c08794bd273655048ee8a34821f058c0078015091e021c17892f90bd6) (q (ReplayFast.packedGroup 6 0x84e22688eb005260020d7c0bf0045053e30980450415047e1d880b9157902ae010859b2a9d00d62738384802f005c010835f07fa13441868d8f006a02aca1786cb023d02ae01a801700420d7c1fe80ab0d9650ba055c01700420d7c1fe803509a20c346c784d3061e1cb4a17814f0c1a14a4b394035802e00841af83fd09a20c346c7830f09a621ac3968035017e0cc40559672806b005c01084d1061a363c435872d006a02ac09340f9961e19f458340ab842656fa01ac4d1061a00846c78035011f023c0a44035a35a132c2cd84d1015624bc20f87790152144200bc4d1061a00846c78389002e00d41918f02806b1cb40eb84d1061a363c1c48017006a0084781830d07aa008407c825f28260dcc05f832106d619ac309849481f30c3429f859706e6112201ac4d1004205240d78613064600d426987dc806b052418683d504be504c1908034802f1cb41c4801700420fd4268830d1b1e075c2df84d30996385c6c780210b5602ac29780f9070a1364a5480871bea0a54b918dc11cdd021e6c78de90ba25c8a00bc02109a20c346c781d707aa06bc16184cb010e1b4433885bf09a604048a4800b002e56a44978f53028215a41b5825e810f075c1ea84d1061a363c01082c3064e3d4c12f860d035e132c05583f5010e16ac2df8451053e573c1b580132952011400f84df07091146306830d020214a4054864d05bd0e261f883eb071211448a3834488a313441868d8f0042179a198c6170662573c294438987d60e2221ec28b1f2510ce068830f19ad107e335810087ef153c66f41a7a156069c7bc43e78d9e1b2416141a58782069214fc5df053d0f5e11b8e52834b567c44c948f0aaa154c0d2429da082413c14e8fee853f179414f43bb89a2363a0dfc46d077603a42be81bf2cb61424b7643afa8f6345427f9392869b5aeca60433f8a3e11f218fc36307cd0aee2da846a850b4bc4b9c4249845249da0f7c33f0619026e0f7809a845b12cc18f41d1875e10f2080c2cd061903fe1b183f681fb0d8424340d9883e0922059c40f01fa040407f82852211016e2698115000e134406084cb00b62d2c5a38941168a2d2406c843501662d420b8c3bd1025016e26580c10a8e134c08a84d1045a0aec00383d500b6176435680df03821f240b8810a80b7001c036805b185e103c39081d123ce023478d42bb85fa0452116c1150996134c00384d118460bf4003805b1829030626580c08293385c15d40c189a6045400384d1045a03040a4834d037230a21a6c007069a038c60e434d8ece1e2c1ea806d01c611942e9812082932d2c5a38b45169e103c2968149233903061168115000e0f5426883d703b203041438b4708662cf2060c4d3022a001c26880c1182a2f441a68c288183134c08a800707aa13440608c1f07f210ce2d783bf0485030600395eb21fe0304258904687af001c0cf8433187630f45a5853d06ae0f5a219c22d09a6045400384d1004214042198b47168a11445a8450189a6045400383d509a2008422d8c29074611462cd95e70eb6103c2f644338cce04521ebc713022a00842cd85af0eb60c0c3c186db0fc644a2116c4d3022a001c2688c17185e308c5a48c3300da1c4c1ab85e9080a2f4c6588c3482e307440354149911206344fb40d98a5a103c2a384d1004216ac2cd95e7238e036426586db0de61bf4703829f1112177c38f8cdf224e0524ac78451169210cc0bd8dcb02e10526037818d169205245f3418d911221d4441930b081e162c88480fb274104561ea84d3078a001c1eb8a9309a22acc0c68547022a24a4207836503a208b455583532189045626984d1031a165c08a43d7831a0dc4003890b031a151c0108cdf07ae2af42cd80d90de61bf414f43d787aa134c1e2800709962ad42688ab3031a00843a5877f125208b420790c5219e0f5c280456d8ada15ac108445581d21ab422a418d800e0f542688ab315761c4c26983c50996063455a43a59f6e079a06cc547004203643c091fd0eae0e922f6c02105c21e1418185eb8d9a42c214fc3a5053e1e1207ec12101fa093a2f4c147077e56348c545e78d9a049a161cf550585178e2a481d302a217868cb83b90535176e6a08d3f1a7a106469c45d3800e037c2e98c33169206e461b45d99a6e001c60b45d381be113a140ce69050209f41458e74850339c41408ea0871300841c443a3874634f20eac3c10d5a07543c945cf811a03d42fa816b1dc117365cc8b8f17161d2c3898e4883571b8c0d543098612101a04ec09d0a4505ae0b586268b8f3984732876d1cb916662ba85730b32313474f45bb9e2e3c843b68f1e8b4f1d2c2d38af9158a2abc0cb818f2b81007600e936e8b73001c6248abb23522f622dbc35506a62d3a2dac3d507760ef4058429ba2d627ac20c42918e1a101a147c29b051e0a54148429b851e406414d8fe088130df420444e5814a13922d2c00d17c1026e04d8059003d1676607800d1ac115fe6da8db70afd16667608ebf0afd145628a96de8b233d448278299204916161b1816e82b31c840ac458195fe0034557457da26222643ff887f290e13ec9ad457984e2007a2b8c61d20a104d609a801e8adf001c5a943a3800e30720bec6a302f90bb635680df05d906ae0928f29222206aa1d0c3a3000e0e822b2c5f30c4208ac32145639bea0a5473d455f8c6a) (ReplayFast.packedGroup 6 0x1c8405181552d3e557c2c2848b048a00ec2a8805501fd021e901800712922aea03ec4d3078a134457c8aaf039202ac33c957124ae24a436d8118809b01344868007022e2472026c04d123a001c486404d92660084154893909a22434186839d0046363c1318922804b01e400f401b8aee15d400d91470421006e1c3801b04aa034415980410416175c2bb857503320e4200dc2550aee15d406883210646006c0ab83908037159c2bb84d9002a205c2ba8573094e0c9c012401589b200542679412802b15dc2ba84cf01a2006c1968015061a0134043807d012639ccbe980d30912050c6f140d39a96001c6154093888e133c068801b06420cb400a81fd009a021c03e80d30cf215dc2b380d9012608ec11c82230b32171c31585cb25b2374a049c0d9010e01f400a81fd061a006c19680d1099e15dc2ba8093198a0d7c0a1c2ad0721024e06c8447099e034400d8321065a00540fe804d010e01f4069800707ba0f6c74e8e311d3617f40a1835f06621abc0498e03099220da0a1c3dd055a2cbc1648e6881b3111c26780d100360c84196801503fa0134043807d01a60c3406c82ad1ee5036622380d9000e0f7474e8de909125d9c28640d99a96333c11d823901b23ad42338dca81b312246f684671b69034e1868e8b1cde3a3c74b876d17be39a41568de50912352c66e8007060a1432043c5750aee006c0688015065a159c1c4878680fb013400a81fd061a006c196832101a2136428d851d0696034c73482af1d423b3473a8e9307ba46fca96823b04723afca828dce809b005406885770aea00961528390802b006c19683210a32143c00a80bb08d21f7c00a850f0a32006c190832d017611a412b851b0e860344267804d004a0a841468e9d1d4a3a2c74f8e6909121cc48a38cdb04523972012c015004a0344750807d010e451c73440bb8c1a036203ec01b06420e1a026c01b01a2005401283210a3614746f480871cd2451c1a54015804a006c0688015029e02ec6f48def052e378a00ac51b0a1e006c026851908d20344012827d1cd2011426f807d048a005413f80bb056e19a205dc0bb063639c205dc295054239d2026c0d10d920a7a012c4cf1b1d006e06885770aea02ec00d81430a1e14640268469004a07ec6f182a10d9239d20fdc04d0a1e14640fd408785160a246f7401b8286006c191851d009a446c06884cf010d050e0688ea901a215dc2ba8143017702ec1c8414380360c8c28e804d22360094267828f054a0abc7378e151ce639d46f18dc1091206a45a3404d81a215dc2ba804d0712006c012804d0fbe185c28c851b0aa212fc1228e570d7e39dc31a866905ba39a2026c0250036185c068804d09e639c473a8281054202ec6f1404d804a006c191861701a2133c223830d03fa01340698e69054a02ec7378e151ce639b473a8de3035200ac244877517ca301c42c83530fb25d4a069c0d117bd013674e8e711d420acc69985fd1bd239a424487750cca218a012c0d10aee15d41c880d3004a0bcc00d83230c2e146428d80bb1bca01340a18def0cd20abca558551048a0ade35f863482870a5c0fe8297061a0f742338ded04762f842698ccb1bba00340ef40d3804a0bcc00d83230aee15d42b985190a3a159c287846922360a3c05d8de5009a376c2bf823907ba05943648def052e0c340fe8b6c8037006c14780bb899e034a00dc0d1099e111c28c850f017611a40a182cf05b60adc364801a856f009415b42db9be2009473c42cf8a1e146405d81fb8d9e11a200dc4d90ace006c2ba87871bde07ec61e80071ab9050e2878519017611a416786cf02850b3e17982da8177111c1b587df01760b3c0a182db85b600946f842cf89b215dc06885030fbe0134309803b0aea0adc01283dd1bca096c1058388856f39e470a8e73056e214c41695111cd902ee1b587df099e008c06885770aea136416782db08720dcc05d8389855e0e42026c0d100990dce06885670aea1e0a16dc143004a0b6a1b5c0d1099e15d426c85670f0e0c9c186836b000e0b3c1b981fb1aba352c16d85750ace03443c38007016e2c0a0fdc4d906be1db40fd843886e737bc75081a91c410dae26780d10aea159c3c384d9074e10e461e8ecf06bf0cc42448ebb0eda3a72198cde90eda37c2193c5750ace1e1c198835f03f6172419382a11be10d7e26c8439187a140c33e83991d410cc62ba85670f0e13641678327003602ec21c432783f6172415082db9bb6138c6f540bb89b2001c05d8d5d073a37a2167ce251be206a475242c98592380a14fcecf1d520a5c73d427f9bc637841678dd884fb09fc6f4827d1bc509fe144827f1ce10a3e0688f72806f0a5470c402381a20c3414f80371c2e00dc01181c587de0b6a0d7cc49001a36ba08fc11f076230aa01bc66b00460a7c186803707520fbc24a8613015100de0d7866b061a184c24a8037017d06be366829f038905b618680a981a23c0a011c0d1004619ac18680a9092a184c14f86cd051d02a6011866b020202a452583a902da0fa4a2b416d9496008c335810100161a3c19883a9053e0a3c1864023861a0ecc01180d1053e06bc1864023861a034414f8023061a184c0b68433041505b6068830d0c2607b40b6825125c60c9c14f830d2b3652447914331861a0dcc10543278d8249f4186429f9b1e0c3212fd1632049))) (q (ReplayFast.packedGroup 6 0xfa41754343861a0cd4144c47f0001034e39880d281a30c347a882a10512413c0689012836306c47bc430f80960baa15cc3430542437a068c6130cd60c3c15c408f81a2023a1cac0d109b5034e06880d287230344b4940ab81a202aa03ec0d100f9017e068805e81270344049438f81a20f9a1c6c0d10b750e2e06884e487130344344438781a24b8a1c1c0d107290dee068838a86e7034433a42c381a20b0a1b5c0d128f10d7e068952686a70344af3434f81a239aa1a5c0d125790d0e06890ce866303443c2432781a2435a09fc0d1027d006606880188637034475442d981a20e3a153c0d107190a5e0688e02852703447fc428d81a2406213fc0d11de909ee068909684bb03447d1424981a24342115c0d12181084e0688fb2841f034486541a185260bc20c5c28b213d05f606896b882cb0a5c153414981a209fc71b41439a760034602414181a205242528018824f047c60783591685047e00385b681f323041d040d98456084a050c0a1142d01d6003811517e100ce06881a080530c340a1802907c60a8413d8f1e80530c34019802905423c7c86f90e12102013c10980b9041d00a67c68f931f1e3b7c7af85fd089a00a402786212ffd00ce186803305423e347c78edf1ebe013c06c824880673c7c03a8165065a3f6a010c4d1023e062c26580f909a600841e28033000e0502019c0d10cf22acc4858ab504ba00cc0be8928823f134418d80f989a20cc4193830d004603e45598abb157a134c1bb828d0e0a1c0c33e84290e2a437a07cc4d106620c9c1868d8f00460d2c2698377051a1c143818429125203e41ce89e5023e3e3207cc0d100460c3417880f90a5a049c3198b1a824f034401192d505e21b6c186867d163a049c16c832d024a0d0c0eb8076869703446c78b19166e4aa45844331802e0c9e96a818b809a001c0c5414189a20c6c96a81408637166c011892e85e7034478b42db81a242aa167c0d120f90b26068907283ef197c2ff94c903ed0096b3d8024807300e455c42c5800e306a15cc52905490ade22384ee855312f4156409d848a146c04e429f81a240ea000c0d1000105ce0688172853b0a0404f854305ad0a660688780851f034414e428d851a1cfa141c0d105050a3632b828d097a0a8a146c0d10c9e195c1f3820b008a0b2a140c0d1024d09fe13f909d05423db213fc2890879069e06881a68147113484d40759e3e437c8708f932102028c03a427d86724daa13dc23f21c109e68098fef04f64092131c6710705096e36c8234834f06c40d3425384b61542114c2c5201901d62fb8074813b146426e855e8037006c04e420f805211340278811041d04ee5a1800d172504d609d813483f730ec0038d5a836306c414c829505e106c67c98297033303447c3418b822a2afa018c03115ad05ae6a48007185101d6226862100ea1912087c0072ec903960af834e81c3332c0038bea817b02dc2c986f9262e103c129405f8a4e10b4302405d80be01747a1407d83da07c400c404d809a24a40a0819903be02f4962807c817b01340b58928809b050457f804d00ee043c36d89a7155d0136557814115fe43b444d86490b0614ac1b181e529f22c1448c804d001a077c56280bd023a33ec46b90dd005e18040c790ed113244c42c183c12b32488cb7c844501ca03843a987510d56391a05ec36312d6560c0c580bd2ba905065828199158a0504581874b03f624a41148b010362169a114c1fb12522c145578199158a0504581822909a62bdc296874b031e034448d854706ca1c8413c93570126122cb9683b9023a2a7c36d86f5238a115411a839d045a2bea114c1fb125205040cc8ac5160a2abc5818595031e01dc0878531024a509a0fdc1fb02d7537c1314141a4b62c145808713155e0664562818f0996081457d410f80fa480c5628b0506ca0b2c1518045078213841148b030e961c8403b891b155e52a40a083c7021e11540af84df02d63c9457d4263830201f2114c07d01a2246c11486f7125108a603e925b15fe0d9403b84e1155e0664562932f07724c4a087c07d021e0dec581410f80fa01dc582920305de2b141e0810f155d07ee03e8cc10b2e01f42a48199158a2c14581874b027a18943e981bb066e06c6261841515f501f6580807d033332c496a8b05155e06644948581160606c49018b008363178c03b812525ea10641a883b924aa0bac1a284cb03e506662c0934300ee0f3492a819f0a7e165c26c85b124060bac2038b01014a06c438685172aba2b5c21182b880fb2b145828077155e01f49c68afe80fb2abc0c78b050e26051c03e84ab160501f603e85ae82b3164c05b91732d4a04744378868829f0d8c151408d89a602320a1d0c905423dfa01ccabd00722afa08cc54f0811045e2d28cca81ff41dc82c822b1e0d036640a8843089a159203ac44d116622dc42a87bb11d602e403a40d3871602ac145909a81575ae4051d0e30e624382010c0210cd9021e43f84b480ef021c03b8aa1061a02ac5528a93073a0c3406880ab154a134454e80230cfa435203bc077154e02ac552874b01462a541e08413152501de3b0807707962a6a055ca93000e0aa454d40a3801a2a4a043ca9b00ef001c5494039800e0f542d980871526077c201812b1576488487e8039023a0dc496289290916235c02a86db00ee0562049c54f06e2) (q (ReplayFast.packedGroup 6 0x39e00181d9022e045400183c507f202d48d48351024a0e8c1fb80b5000e134460a91a906a20efc4bc925b183e1d2c1cc839b01ce46641168276824b000c1fc83c501b61c4c0b64117822202d2069c1d301a5045605a8125022e04540b283bd041d059600180b5079a091c1fc4125816a16cc08840d3816a55c402d40b580060f1400180d3016a480c63940d380060e8c0b38d4102ca34e405a8c7301a630140be8d3f024a178c5c54125800634e469f86e31a821d2c389858f024a4bd40d585db20ae31841ac83b90cf218dc92a8cc305d60b0418582d1271d05f600180b5196231ca0b2c00301a602d46398165061234d20b2c00302fa034c69f81671a82059400180e3030234f20bec0d30e16106c29f9227053212743ee4167800602d48c28c72816b000c0698167016a34e43bf818b0745059e00180b51a72034c0da8316816b000c06d8c05031e163c0be8b8b028e14c49c581250ff61ff48d7864924c25ecc9938169016a0d44243816682fb000c602858f09ae063c06992d51a8205f469f874b09a234d4192816482fb000c0cc8d3d25aa35040be87110f610666001818b83161e7c6a0418b8e2605f606d80d302db07540b2c4cb01cd034e001811701a60fe40b283a325aa35040d283c482cb000c96a8d41022e301406983f9000614941fd8d3e82234b54001800702220e8c0b2818118310596001811702ca04441d18007183e30843a5816d182a480c1fc84c5082a039a0b6c0030a561d2c2c3800712f251ec44d88a50c9247bc4279627240603f41b283f9006207940df82071cb2039c5a2822d02310596001811107f60e8a0a1c3bd05fa5f52088c72d022206d496a81428223059400183f9000e23dcb1d8111183d059600183f9000e045c61083bd274632c460f41438006050c003811702ca0fe40d28ab082cb001c610414380060e8a08bc003058a34ea088c0030182039c1fc8111000e045c8c28c20822f001c60d8b4512ae5b92088c0071836054496a8c2106c64e8c1dc9389021f0bac0f983448183000c003810f07f230640608b450f9a05440e98549000e178461040c1800e1cb40b0918501823082087c10f0006165c0038b45232a0fe2087c00307f213440018597078a0d5c26c800706e64cf461040e780061762070c00303c50356ab8800300d606d40ef810f01aa116cb3592c5050d03561df8099250e0d84185839080eb567c55e406b8e0a1b4a018c03100060384035800725aa2fc41de80d508e62aacacf8057034a036c44c8be517da0ebc87694b900ea2fba06accb1000601ac00392d517e20ef401880e117de4e8c088407597c65c245f4406ba5aa000c0358b6d17c200c408b8c4f01c2334406a80030782104c2ae858902aa1c8403a889921da13d466484fb09fa14cc0738cc311aa331a06ac0030062045c62780e119a233345f088c9113201d6001959f15ad01ae0018031022e313c5f080e1265e0f04a004031800601ac00380310996331a018c00300d6001c03a80d509a6330c001800715ae11ec06f888109a24c3401897e0821b049405e40d5800601ac0038ad716da134466280d5199e166c8ca84cb189e331c1f685ae81ab000c035800716da152456b85ab021a313c06a815506c63334245872101b62a7c72291551c190436001806b000e2db40e984d3198613440188cc500ea120c4358cc905d2103c0868ccd0faa15645978f8c821b05440e985490e260a6c20283b906a20d7206ac00300ea01ac0038d0f15ad01d6001806b000e5002035c2032602000c3c58be100ea000c17c80d50b5e01aa06ac003090205fc05c810c80d7000c5f092d517e201ac1df8bef09a201d42698be517c603542658be680d72f240358111a4062fb2035c00317c24b545f8872d24aa4d0c5558b3f00b60444269835700d6165c29f83ad1e2904465f6835117de000c5f092d517e24cf403a4101a0460f7c7df40d98006156c60840d38006050a068c00303bd02fe00181e307a502ee0018394811b0efc04c83e4809f000c603800d0919012e02780d88067158c18d4027a0120f4413187a2804700cc014400380464b041f88003061a02a401192c107e2000c186804b0051008e0468003061a0a0c001830d004e008c046c04b0d9a000c0b6404ba3d20f0a014c02900960684164404b82ca5762014c2db02ca42da013c09f0a8605ba011c30d00060a0200bc73f0e8a1c7c13b4003804e008c1f58017228e000c1bb8344804704440014017866a0c3400181ef002e009a001c335000611fc186802702ae005e17583eb087d000e0138335061a000c30b854b002e07140db4017866a0c3400186170416002c00b854b017e009c25d85290972573c1c381db0fa60d2c1f581a680070c3400181730096069a001c017004e0fac187802707d60fc4186833509760ccc16580bb05d6175c8a382cd0022528c0014017804e0c3419a84bb03ae134400b92a9011a008c6c780d1036205240cc83f1228e02ec01440d189a2008c18684bb1ea602fc30b95cf0416002c06883eb059a0baa068c101036d009e01380d3061a45e43669492804f009c0698d9901a2040a013c0d3066a055c18684bb06420c8c0be834b09f2009a0bec30d07d21642001c0290005034e19a830d0a96175c0e680d2815702ac1bd40d386860e8411940ab815605f4069818a8743) (ReplayFast.packedGroup 6 0x2d4401083cd02ba068496a831b2402021c1ab87131da2132c17f427785f206d40ec4269a5aa0c6a12dc54d0169093613b83b504b509264d88efe845709ac67a8030827704ec0038b3c833b0d94151417186760a8a03fc2f9073a062a012c07f004904a6146827f047a0a7a00dc01b0946363a07cc129045603e40ce8d8e81f305c40bf824d01f108ae115812982e205fc12482810432090412a81288457048c6c74129825208aa124c6cd02e107be0f78007186105c601082f705b504ee09d8170841f133c05a419d899e0e2405a412981f20d4436686c704920bcc16782f1064e1884094830b04d206743da832e833b111c1c48123229104a617885f30c420bcc0bf8129107e0b22094c2a505ba09ea07cc2cf0d8a0c9c172821302064974171820e81ab09fc7768efd1df6023633280f880ef0d04010404d851209e2016c151005900e631e8086805b04a40ce402180424b54026800715722afc03b8abd00725b940b08899113622940708649109e396401891f905d2234406a802d12520e64073407780ee4b54026800712161dac4948af315662afc55c84af156a132405a83530e2a295436d84d505320bd42f54077a5aa01340038ab9010e2afc046807701c259ac8fc82e8811b4b540268007157233044948583157e0ef43ad816d05d2034487696791fbe5b7444c889b113a1ab4018920f11a219249318ab506b64ea404684c5016a1584b6b8ab281f317ec3b680f90d0107ee0fd800717a50cd609e81e686670a9c68f41c5968e001c0e24127986e001c102410d8342073408681b88183008406080b48007000c093413b800604ea026c00300990c9600186a68637000c24943178006173a187c0030b99058e0018162861b000c1a34131800604c2184c00309190aee00182ba8163000c05842ff8006113a17cc00308950bb6001921085d3000c20142d980060bfa168c00306fd0b1600185f48583000c1ff41c980060722039c00300e50a9e00194f88537000c5054287800625d2136c003135105fe001817e83bb000c0ee41d980060762133c0031a99098e0018d42848f000c6a3423380063022105c0031a9d08160018d568407000c5c741fb800631da0f7c0031aa1078e0018d5e83bf000c6ac41db8006358a0ebc0031ab907360018d4a838b000c5c641b980062e5a0d9c003172506c60018b98835f000c60641ab8006301a0d0c003182106660018c128317000c5e6417d800631ea0b8c00316b105ae0018d6482cf06cc1338030829b05ec0ba816e82933fbc77f967f046e540c8264039800601340038038824712740914037872600dc1bd4123829a127c091849b002a000ca7c8149006a0b020a6c49f0501048e001849f097612740bf82c2802b136400a8816823718dc32b96af00610316001848481670df404340a18006304c0068d648133026472c4087810e05ac26580a08107020c05a40a1800602840fd814d016643b490d80c48167021c0b580b3000e0ef4b1d8c48818b02cc00380c517b20f8417e83e5010e05ac08d84c502cd046e00180b3000e03145ec8351029a02840fd90ed11361924043816b02360f8417e80d72e8e048c0b2c4c90169048e2c18a2d0692047e0fe8030823702cc00380c524aa2f62050c0b3000e03145ec814d0236028492a411b810e05ac45294b921d6046a050c08702d602cc00380c517b203b407580d7023e06bc1de83e105fa213c98683e506a2028409180b48143000c059800705fa0284b569477169e018c2a281351179048e04384c902d5047e0598007018a46145ec40c5a5aa031208dc17d0169031600180c503f606d40a680b3000e31240ef85b901aa00c4962811e818b0534059800721da226496a8c492b3e2aea043c0b3000e046c25492d5018a312420a8561010d046e059800702362f6425480c50d46402208dc0b3000e2f6408d8165029a133c1f0816701be048a0b2c14d016602d48c28533035e0ef41a694b50b79046e059800702362aec06f935d28b602d42668166823702cc0038bd9110220942699185157602d462482fd086a0ef40b882ed0e9209b4074c19f079a0b62059c00301662c02043c0e9082a4d7c102855d0ffe141c04340b3800602cc2ce8c7d181e063c0a6858902ca02d4057811a82fb13040b341658992000c0b580b30b3a31f40a68df902374b546b440b3800602cc607816518f9034e06f811b086d02ce00191850166074c5ca80d3099605aa0b6c19f079a0a9a069c00301be12a46b4952b03821f24069812d89a602d2059c12d016605aa096c12d0986059a096c4c70006303c05b8003016a12044358f5103f6105ca2840b3816613440b340b38006303c43581fb0b1e134c05a92d5016604b46b4416b800630cc0038d52829b000c0a64167800605aa0b2c00309a235242c984cb09a6354c05a8159022e356a095c75b0661045e05b96a5081e21bc884411583fa09aa088c89f2279034e001806d181e1fe42688d48818301bc01840b5816a001cb2b80b50222000c05a8007022a2d1408b83f90182034c8e383a32b220f1418185ae822f034c8fc41158182034c1b381168183000c08a80d3016a04442658165074604ac0604165816a0444069812590d641c402d4115816a001c60f40e78a62163407e40d3800602d4003811701ce074c5a283c501a6307c90181b90745)))) (q (q (ReplayFast.packedGroup 6 0xdc4390802101b60eda03ac07106c601d41dc805d001a008406880db041a3e9a03ac08711922264898818f00e9029e01083fb010e232444c9131006601c406d83cf07720c7a038c00700e2021c01080a705a6069496a81b0814f017400380e300e2021c003805d0366051c01080db27161ff493092a50062200c48187fb0c9214f41e08197275201a42a980332ae203f407b407180ba00dc00392d5014e06cc0b58147078211143fd88030c92240c1fd806926da13f41b284c9016a01c40c081de80e3165420e83c703ca0e74038811e814f4b5400383fb00d214940d882d3004100de060800700ba07bc01b80690a4a029a01bc0c100ba07bc00380b704064b5409383fb006e021a05bc0c100ba07bc0068007058a066a02ec0b900b9029e96a820480bb132c0108069001a030400381fb058a16a40c780a7041601741ce80b7040607649c5920b0ff61b6c3b4842105de098c2668316816f003406081fb031e001c3cf81272f4229cc3fd8087235e1344049979d04c50176010800d018207ec0c780f5000e0b142d5825d052e0764142854906c6049c539808707920fdc02e848a814f008400680c103f6063c0038069014e080c3cf94df024e29cc04340a78a7e165c006816103b2170a006c0c1000e0034053829b24aa4d0c1e69203072e0bac0b68cb10ec6080c043834b0f4202940f9827300d200241a280e50a2a0d441b0872b15aa00c411a820b09e2118c05a40a789960032033c315006100366589203020e01a400380c1001a07bc05380a10e96021c2628021048e02dc03387cb11f64ea49da82e705aa0422033c007018a019c8fc925502da03ac07684c50ad604dc07081e90a8a079a083c00d018213240f740678c92001c00681df00d2021c418966500ce06ca060c0c1020e034407084a924aa0f341b1810e820f47e4359802081c74b540b540d9a3f20c32069c00703be078c00685250625013e003804f02c5030606c80c101724b540348087090212a400384d3016a008406f80b701a6038c949830f03c6152409e83a48183036401080df016e0f2401882fb096e008406080b5020e48949d0405d80ba085a095ccb100d1036601080d9000e134496a8267025602d423d888110fe4c3447f88cd010e0f242298030825704ac8fc812b000e134496a826703a6071425b8087119a23ec324883101ee118c203412b800e134496a826702c6063c238812c821b043403440d3816e034a092c7490e9601a401982e081b301a405cc0330b5d02563b6806880d71b6c14c404b873a03e201bc04b0e260d8c4fe81551192227444a88990066032c29a875b063e59ec1dc81d10a760c74b7c824b0d4615b410893e10aee15ec36d80370cee1ccc13a8065046a18dc00f833f0e56085431a404b80d6066201bc0330196047467d80ad065a04fa019c04b0d2a363c15380b9006e00cc04a843e817f438478f844d21bd02e601b875b0d9a0cc2025c12b006f03640568037050200dc06c859b0b3e1684a0980bf022e03e41508125004205fc07080b904b209040b090e121020ae40258f1e824b036405f811701f20a8401b904e822f095c0bf40bf81b200dc05681a6806f0364056877b024a02fc08b87df0c2612fc2a88253281200dc043412581b202b42cf85a12826045e36680a8817f036407c82950bd61b2406c80f9052a1dec056859b0b3e168436690b907f6021c859802103925fac05f84e302ee409206cc5a11b1e0362086c3fb010d03662cd8cb101a23d4205ec071006102be0ba80928133567c0104069804201a4003809901b20be40c781db0b124b5418d80af07b2015c05a82ff0982073204cd2d5063601a400384cb09a20bfc16881cd013202d4010810d017a0be2086c00702b2045c0eb4099896e026205ec00709a2073401080b701be571c43d888110e24c349a084d3016a0bb42cb91952fc206e204cc02100d2001c04c81db25aa13440e684cb05fe02dc168831b017a10340929108817b01a496a831b000e02640ed84cb05fe13440e68021017a0514a9b811d197a04343f6414580d2001c04c81db25aa13440e684cb05fe11b4010831b010e1c4c0ae40bd8042051403480070132076c0eb80bd025905762b08aca828b01a4003809903b613440e680b709960bfc17c818f2d4a45ccbdc81590fda047403181d72f6606ec0dc412590de043698595c6817b01a4003809903b613440e684cb05fe02dc127810d028a02f204cd2d50636021c034800d0b120be4a47818f113244c4bd0802080eb06f406d802080d309a4034808702ba0be40d083bf0e26008403a8c430996134417f814b185501d60ae82f900d2021c035c1a5004101a696a831b034201a40928c4302ba0be40358c3d21da01d444c406b83262d4404c806b006102660d0815d05f24b5418d8069024a0264621419380d2064a0aed1f900d301a401040dda7ea00c2034c0dd02ba068c018872100d1068e0d180b5036a068496a831b02ba074c17c806f23c906d60d180b50342310c06894b9114a4c340da803113de4fd20dac0dd0e4201a40ae40dd834602d40ae92d50636068404380dd05f2074c62194b91132483c515874902d9037601092d50636021c38981b505fe03740ea41b5836a132c06841a38346134c06841a382ba074c62192d5063600840d081a309920bfa0aec27701c2) (q (ReplayFast.packedGroup 6 0xc8c196870509d63c540f38002822b1864024808b002a07b412881fd054e421c04485450e564632089c09f00a500160028324821f0014208410d800a1712083c005050d0406002823281ff001461c40fd800a2d3207bc005187d039e002850281cb00140cc40e3800a311206ac0051315034e0028986819f00140c540cb861607fc16140c58c1a0e3a057c261015d030e12d8545011502be0bc908681070384124404f86f2020a025c04b009d020e041811481570d7c126404f809e007a053c6130aa1006e00d83bb2406034200dcd8f09a2363c2528087014e05fc01980e101a20a0c1a7815104ae096412a801b01561d8c45196e2814f027c29180cf23d2027c166829d00660eec6c7805301c2034401f8151084e5a7cae74097893a0642046c005035d02160a180a6809b00140d5402b810a3744015804d0d7a025c2b89024809b086404b804d0206404c82780af064602348294097812e3bfc0429001044a4092060c09f0199025e04b80851ba1025e04b80af810a2972001c0050005025e015832329560a640348103209e02563b69052810b00ac04a802b0c5608648aa802b00ee021410c82a91bf5025631582192a0d021610c802b0c56541cb27402b8056025405788a7012e025401580af114e031404240af844e086c7f44097812a08bc04280550676025c05291f901dd025e10c8095045e015406081cb015d02560428219012a025c23f861301860134290825300ed030e15780c4812f025c04a808501860ab4062c33b05d5030e0618085012e02540db8055007607b42bc8055007607b415f83212759030e04b80950056021409480c3036e01dc05291f92ce1030e156832301aa08f4824904b011a403204bc02b0602008204ac0850056025c19180c5012a032c11380c31ff9032e82480c38eda0a64034409781860c8c0628095043211fc309832104a60eac1578097044e08a204bcff51e763fc436a8113012e06a418c8833105a1f1441e972b060a0e7a062cfff044e412a061c0c3047a0dd2061cffb044a3be204ac293044e0a7a015c085203e02544fd8ff304423f841919023051a0864062804d2006032c23f8f3f0642025c7df9015022600ac0d4951110661f143d680c3025e120427084310201032e10c82211fc20314801804d0646408c146808d204103160ab87d71e7e0c8c811828d20421db403493e113e6167ca09901d091210e41908100812b021410c833b067a0bac80d90f3069602541178055015f53acb16800505750256146815720420c8c81193e10129021605780c5203e405c11f8eef010a0082057c0af056240c41138ff6815f407c1b49016810b0beca58803b04320154042808904b638a40aa80ae818b52c410c80cb0476115c01d82271fee01547168e2f010a022412d80c50432032c11d82271fee541c22b40cba96240c411c82231df23fec02a8217007601547198e3503f20212062c155230d03068218fe70462406a05ed7832dde043205dc545026a43ba05bc545066902d630a808a8037006c15940af848a0cca026c04d22f1017e019805e814f23b413340998066032a044c4470111024e22384288117111c2174081888e10aa03fc45f016901ee23080b480eb116405a40718cb202d202ec45d0169013e03d80b48097020405a40458a8202d2003c267000e30b201bc56f0361004e1cc80f8801b03fc10f823704c90016009957100ba00dc009875b0096013c0228561000e00340be8005027618ec44d91af06260b64bd9404b802600cc02e8007001a00dc0be8005027618ec44d8649085a459418886db1e520c4a022c01307f6021c009805d000e003401b817d000a04ec31d8899241e226c2d192d52ae202c418993a908420ee4a20401380ba001c006803702fa001409d863b1132483c0ee8589018207ec2d6806900260c4c26c804506ca0d8404380310fce02d421d8541032a4b54058874b07024ea41719000808b011401b800d00260604189404580d20174003800d006e05f4002813b0c76226490781dd010e4b5405890371b120d6405d9025006201fc185401380d20174003800d006e05f4002813b0c762274930889b0c9214dc13680c103f613844d386db05821c841b2819d0596004ca548045058e007c205815f0162137c9008f25077202d4045926b0096142c07380bd02d100163cf8037001a01c4189836302aa001c02e817d04da03040fd80b100ea153c043967b2baa0014034803313fa074429d831d045a007c10a823480eb001c02e800d006e05f403883130a561624876889b0c9201d4043836301260794196869080eb017401b800d00e20c4c003817d01620d8c0aa826d018207ecb3d800500d200cc4fe875b0a760c7412582110ada15dc11684410309001639687672a664e8c08e83b9000901c61b18155001a01740688d16806f001c02e807501c60174003807500e200dc04c80a729be077c2968164814f01c404c83c1031e0fec03481f511061a1c04c805d000e01d4038815529be077c2c784e9023a5dd4057969e8133021c0c7809900d229cc0104099800e017401b807100ea021c05383c1031e003401980990f921fb4441802101a2036cbd08803120633049d481df0aa61314123836301fa253465e803105f61002053c53902c901d696a805d014e01a4038807529be034c87688992262) (ReplayFast.packedGroup 6 0x44107908700461b3c2688082804704d4007c4d100161294000820f0432004424081fd001e038401182490d86413c7f781f720a1008e0058001001e0384064830b041e35c402a805104bd003e000830b0016129403e80c7004a002c00080c9094a0c2c03e80c70046034419c8379094607f40a08af3093209ac07886510c9a04e4099809b001e137403b402380020c2c00584a500fa131406480c70042008c07a94830002002c06384a5061601f401240238616008cbae80f300b203c2011c02d00f2520a008c00100110036068802a80170084107800100221244065803100de031426280230baa4554006861704122bcc034800b0719003609f8ab70019008e01a80010022124401482c30012177401084c509a2083c06280cb01c2186c018805f00de01a4011802700860af401c40238062008c3818086806b0004008849100120cac01084c5041e031406582491f4e421ca22810e805300041038011898a00a4008802101ea00be0878fa680531314008800100120084240820f095a0cac014830b0d8e1b3c8238f5120a2413c124904d005e0434843809100925112014c2c3036e0f4c55b803b288a071c0ad8d7080370d8c07040118036134401080e100020024262820f095a1814195805f00d2009c008808f036e07b418586c7006211dc0118119010d0046008830b03fa0b0a008c0e100620044367802324da021a011c6cf0c7a0d54074817b218d004603780e100460044043402781a2023408080a10b0e0f62008c3051e2600440bd83f6804701bc070863d00860c141aa8f1302f6428a00dc4d101a2006c039836b004d006e2688c6301a1000600086cd00460a0400d828e80470004091820f0d9e1b340bf811701f202fc14582a1004608040148035089a044c7c6403582263b7a014c1131f1d008e84c80a31e1d00060118029008210fc01480410002069a014c029094a02a2011c0470002044c0d3400180020084252850504dd0006011803b03da000401a8047887e12940b94035804612fc26880d101c2054402384a1014e19ac30986bf013a00d2023c513034d00d627385b1006a067c1c580768003008400084c522f22adca4a400180a6027c25280008087040404681112975004613980aa801701440444009801204b4005801100620c2c04a403da4aa0342008c00902ca002403d80210d9a002c03f8003002200f404780a501e601640b3403d8042000c004807b00fe002c366978b0023520c018822b06da0382005c00900fe01ec001800d0006002402e807b00ea01fc0f08475032a3b1c1eb8dd48013008400880c101c200f40238009012e02d404580950c1603a494480868013000c02583830086002c004803d0182004407080d102a216c4262838f061603a40798031010e030c0f0854f00c1012e0218009008e00f400182ab0126175424780cb015d011e01e80c10022038406881510b62000c26c8545009600240218047030e01861c7806102ce461c1b680ae80c30c2c01880af230e0032025c03d0182004407080d102a2000c04b809500961b940c880fb0d8e110c2ee861501da073c0b880608097025c04a803d00220304001849f0936125c212813f09b203840688151009601de2d883852711012e0f880e10a8a136406881510b62070c13982df230e18a4185800d006100f600180c10022053407040118006012c0438011093e0e0c1c781028023000c0408043007a002400891f900ed03a618595ed006101de07780770616052401840818102000c0744103861627c401840e981d20642025c04b0206185438280928207000c04082d680970204001838306160b5c018804b001200f40a440e98c2a0b5a057c0e90061004600580110006040c1c1830b006202240a440818006011c04b8081015e045424f8104822b0204057804702050416138813e8207004407dc1910baa4c1404b8003012a0c2c018808901d3085c0064081808e126c2768080815f011c04b82b700064f8403480e9260a008404a830b006201bc1c680af035a0222074c2b7008e025c001849f0706008409f81f127c201a418584c5006201bc1c680af156e022402a821d04fa043a04ac0030706025204bc611012d030e6fa8dd501f63832060c5af016f00842688069000602dc18586cd0d9e00c403780c30086030404740c38322020430a85970a7e21ac1c6924902ea421a060c1f100d20024005803d071a1854049859707e61ecc04340b78042132c2688003012a123c0c880090016010c01e80f304dd0256161801900860302025c7050169012602880f2802b17042df8f09066e098430a837b002901160e9810f01ea084a00ac73f010d000e00a94130006530c05b4003802a000c0c094128007005400180e10c320124a9d400383fa00c40018015020a01a4022812f056a40dc827810306460252022d4130c3201240c8804523c1007e07a826e802b012c152856d00960a94094967b022a0a9c00a8479003e134407480d0809704a4b3d81fd0092155c09b801f018e09c40db401f8c32012406181ed003e054c09d804b0116047c68b413b83060c840c4413789a204540b680d0826b00c4268812f81c200aa094c129004207f4268803101c21eac107412983fa421c03d411f86460c849254115841e1d6c0fe80490c32022c0188069022a155c010806f071a))) (q (ReplayFast.packedGroup 5 0xef48be80270061003e00192d5000e038c1de802105fa0052006c00325aa001c07183bd00420bf40078903001a213c00ad65901f9003e000800325aa001c0718309077a00740348033081e162c06a80d3145602f42ae8751001e381c46d888922ba588a007c09900d50036000800325aa001c0718309077a00740348033004223ec47e864924c6381c98b88dd0db6047403340078996008496a800d024e037c00780f7002a04b400080070b160484296840f00c601b40c690dd0dc200da00ac0010042132c96a800d024e037c00382fd0b6a02c407a824326b23ebc3e4830b01ba04b2007c0010042132c96a800d024e037c00382fd10d604b421b887b110221c48f7930d004a5ab49fa810b021200dc0188063015a074c185801e801b02e4034801910d604b400d81d90046000403480b7001e0e640068015210d008e148955c8037165c2658021008a0e6400487d2803302e403484cb0b56008417e805b0a924d0c08780f51c1a084c7d783990616055401883631f6239141aa8721010d0036010830307320b6a005c64f0015000e0068019010e0fec03480210e76000400c808706ca00342d983fb00d200841cc9203000606740b786db0e0a047446b843900ae0c4a001d20301a2000c0fe803100560a9415982b5115d00360008019010e0fec03492d50042001c194801b004607f4006402380320d94043401b8032021c1b2801b001b00c401092d50032021c1fd80690b0e008c058800d01b6049c516816480471c84470401b8002008496a800721d622949868019010e0fec03483290cae0dbc185826b00c64cc4a3b89ef0161006600092d500360d441ab835500620064003803721d6226c438864923de00940fe8023069203dc013c13d00c90066000801b06aa00c41de93a300d200cc04c830b03fa0b0c00c809f019a00fc032401b8036238c91f90eb0051006e00d80210b66009c01490eb1136229443891ef109e009400181430db64b540109299016247e4070802d09ee03da016c6e30255009e013801a8053000496a80850041009e010814300021b6c01085b325aa001c87588a5109e4a6405891f9029e038200dc0010a6a00842d992d5259e1cdc003871121d622944279299016247e400d88e0804b0084019965300d1008e1858071009d004e92980bc802355c4034400f8066004c034400d800202c40df80068017192c12640018042003c018820f00de000417d8f130016003c0008031098a1344006975d24a90006268800b0002004400780c90042008c107808902a60144262803d26d600ba011c00b00020acc008800f0042083c01886cf03c203a40594011801e) (q (ReplayFast.packedGroup 3 0x2264907810724aa32c406b80ed01d601a49d28d8901ce042c031806f017600c2001c00100064b5400380e3077a0c24010800902ca07bc356814b0a0e004a004c00325aa001c07180210012038407e806d23ca0362004c00100064b5400380e3001a021c1fd80690e9600841de830905fa153c183800900160f94422884710922414907864924c603fc3c78e070a5a141c36d811b08dd002e0008007001a021c1fd806900060c2496a80e3077a1d2c37283070a9e04c41a8822d0016005a006c00700064b5407183bd001a03fc007936f0021003e0008003000e0c2447d890310e247bc4278025001e000c96a800701c6) (ReplayFast.packedGroup 2 0x100060134003810108da4b540728021000a1ab40e087c903d60234092812d1596114c38980310792021a003c00125aa000c0728021000e132c070808d009a47e402b80ce800f0004001802125aa0394265808d009a015c06781650dd2021ca5c88a5261a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41532 : (runProg 6 (evenMask 217) (s41532,get4 s41532 0) p41532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h64 h72 h78 h87 h90 h91 h93 h104 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s41532 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u90 Z923 90),Z4366,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5100 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z3688,(R (R Z7563 u64 64) u128 128),Z182⟩,⟨Z1099,Z4708,Z1099,Z1099⟩,⟨Z1943,Z5276,Z1943,Z1943⟩,⟨(R Z2756 u56 56),(R Z6506 u89 89),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z365,Z3885,Z365,Z365⟩,⟨Z1213,(R Z4865 u72 72),Z1213,Z1213⟩,⟨(R u43 Z2217 43),Z5472,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u90 Z2985 90),Z6779,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z612,(R Z4164 u78 78),Z612,Z612⟩,⟨Z1459,Z4960,Z1459,Z1459⟩,⟨Z2329,Z5817,Z2329,Z2329⟩,⟨(R Z3206 u128 128),Z7002,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R Z7339 u16 16),Z35⟩,⟨Z993,Z4584,Z993,Z993⟩,⟨Z1768,(R Z5164 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2579 49),Z6218,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R (R (R Z7642 u64 64) u89 89) u128 128),(R u65 Z227 65)⟩,⟨Z1115,(R Z4746 u72 72),Z1115,Z1115⟩,⟨(R u104 Z1983 104),Z5301,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2785,Z6586,Z2785,Z2785⟩⟩,⟨⟨Z466,(R Z4016 u72 72),Z466,Z466⟩,⟨(R u90 Z1347 90),(R Z4884 u72 72),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2238 107),Z5494,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R (R Z6883 u64 64) u128 128),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4193,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1541 u26 26) u29 29),Z5027,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u109 Z2363 109),Z5854,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,(R Z7058 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R (R (R Z7369 u16 16) u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1016,Z4638,Z1016,Z1016⟩,⟨(R u107 Z1827 107),(R Z5184 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2650 u56 56),(R Z6306 u89 89),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z270,Z3814,(R (R Z7740 u64 64) u128 128),Z270⟩,⟨Z1146,(R Z4768 u72 72),Z1146,Z1146⟩,⟨(R u104 Z2076 104),Z5326,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u120 Z2870 120),Z6676,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4050 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1403 91),(R Z4906 u78 78),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2270 107),Z5760,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3101 u128 128),(R (R Z6921 u16 16) u89 89),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z750,Z4243,Z750,Z750⟩,⟨(R u23 Z1592 23),Z5050,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u104 Z2479 104),Z5982,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3373,(R Z7178 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3652,Z7419,Z139⟩,⟨Z1032,Z4683,Z1032,Z1032⟩,⟨(R u104 Z1876 104),Z5212,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2686 49),Z6386,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u23 Z314 23),Z3862,(R (R Z7845 u64 64) u128 128),(R u23 Z314 23)⟩,⟨(R u23 Z1164 23),(R Z4797 u72 72),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2155,Z5403,Z2155,Z2155⟩,⟨Z2952,(R Z6732 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,⟨(R u91 (R u90 Z1441 90) 91),Z4931,(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u45 Z2311 45),Z5780,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6959,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z828 u72 72),Z4304,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5078 u78 78),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3433,(R Z7295 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R Z7323 u16 16),(R u65 Z19 65)⟩,⟨Z928,Z4560,Z928,Z928⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5150 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),Z6160,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3712,Z7576,(R Z190 u72 72)⟩,⟨Z1103,Z4724,Z1103,Z1103⟩,⟨Z1962,Z5283,Z1962,Z1962⟩,⟨(R u120 Z2763 120),(R (R (R Z6530 u64 64) u89 89) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z3976 u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1238,(R Z4870 u72 72),Z1238,Z1238⟩,⟨(R u43 Z2223 43),Z5476,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2990 90),Z6794,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z616,(R Z4170 u78 78),Z616,Z616⟩,⟨(R u93 (R Z1513 u89 89) 93),Z4965,(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R u45 Z2333 45),Z5826,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3210 u128 128),(R (R Z7015 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R (R Z7344 u16 16) u89 89),(R u1 Z39 1)⟩,⟨Z998,Z4592,Z998,Z998⟩,⟨Z1778,(R Z5169 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2604 113),(R Z6246 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,Z7658,(R u65 Z237 65)⟩,⟨Z1125,(R (R Z4751 u72 72) u78 78),Z1125,Z1125⟩,⟨Z1996,Z5306,Z1996,Z1996⟩,⟨Z2804,(R (R Z6598 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z480 u26 26),(R Z4025 u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1351 90),(R Z4889 u72 72),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2242,Z5500,Z2242,Z2242⟩,⟨(R u107 (R u91 Z3044 91) 107),Z6898,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z688,Z4214,Z688,Z688⟩,⟨(R u93 Z1549 93),Z5034,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5861,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3324,(R Z7071 u89 89),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R Z7388 u16 16),(R u65 Z71 65)⟩,⟨Z1020,Z4645,Z1020,Z1020⟩,⟨Z1840,(R Z5191 u78 78),Z1840,Z1840⟩,⟨(R Z2654 u56 56),Z6322,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z292,Z3823,(R (R Z7765 u64 64) u128 128),Z292⟩,⟨(R u23 Z1151 23),(R Z4776 u72 72),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u120 (R u104 Z2081 104) 120),Z5376,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z6688 u64 64) u128 128),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4056,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 (R Z1409 u89 89) 91),(R Z4914 u78 78),(R u91 (R Z1409 u89 89) 91),(R u91 (R Z1409 u89 89) 91)⟩,⟨(R u107 Z2275 107),Z5765,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3105,(R Z6927 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z773,Z4247,Z773,Z773⟩,⟨(R u91 Z1604 91),(R Z5057 u78 78),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u49 Z2492 49),Z5998,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3392,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z154,Z3658,Z7430,Z154⟩,⟨Z1039,Z4687,Z1039,Z1039⟩,⟨Z1887,Z5216,Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3873,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1169 23),(R Z4805 u72 72),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2178,Z5409,Z2178,Z2178⟩,⟨(R Z2968 u26 26),(R Z6764 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4124 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1445 91),Z4936,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2315 109),Z5787,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3165,Z6967,Z3165,Z3165⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4311,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1656,(R Z5082 u78 78),Z1656,Z1656⟩,⟨(R u113 Z2517 113),Z6066,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,(R Z7302 u16 16),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7330 u16 16),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4568,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1743,(R Z5155 u78 78),Z1743,Z1743⟩,⟨(R u113 Z2554 113),Z6174,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3719,Z7598,Z194⟩,⟨Z1107,Z4732,Z1107,Z1107⟩,⟨(R Z1967 u40 40),Z5289,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u120 Z2772 120),Z6550,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3984 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z4875 u72 72),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2227 107),Z5483,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,Z6824,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z625 45),(R Z4180 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 (R Z1517 u89 89) 93),Z5015,(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R u45 Z2337 45),Z5835,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3235 u64 64),Z7032,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R Z7357 u16 16),(R u1 Z43 1)⟩,⟨Z1002,Z4612,Z1002,Z1002⟩,⟨Z1782,(R Z5173 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z6258 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,Z3793,(R (R Z7672 u64 64) u128 128),Z255⟩,⟨Z1131,(R (R Z4759 u72 72) u78 78),Z1131,Z1131⟩,⟨(R Z2020 u40 40),Z5317,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u120 Z2815 120),(R (R Z6625 u64 64) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4030 u72 72),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 (R Z1355 u89 89) 90),(R Z4895 u72 72),(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨(R u43 Z2246 43),Z5507,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3067,Z6905,Z3067,Z3067⟩⟩,⟨⟨(R Z695 u16 16),Z4228,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u90 Z1556 90),Z5040,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5868,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3328,(R (R Z7136 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1024,Z4656,Z1024,Z1024⟩,⟨(R Z1859 u40 40),Z5199,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u120 Z2667 120),Z6342,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3847,(R (R Z7790 u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨(R u23 Z1155 23),(R Z4782 u72 72),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u120 (R u104 Z2089 104) 120),Z5381,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z6700 u64 64) u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4088,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1413,(R Z4919 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z5769,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3117 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z809,Z4254,Z809,Z809⟩,⟨(R u93 Z1614 93),(R Z5065 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2500 49),Z6018,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3397,Z7234,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z161,Z3672,Z7457,Z161⟩,⟨(R u93 Z1076 93),Z4691,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1899 45),Z5221,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),Z6458,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3877,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u23 Z1174 23),(R Z4810 u72 72),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2202,Z5417,Z2202,Z2202⟩,⟨(R Z2972 u26 26),(R (R Z6768 u16 16) u89 89),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z597,(R Z4130 u78 78),Z597,Z597⟩,⟨(R u91 Z1449 91),Z4946,(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R u109 Z2321 109),Z5795,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),Z6973,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4331,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1668,(R Z5087 u78 78),Z1668,Z1668⟩,⟨Z2522,Z6094,Z2522,Z2522⟩,⟨Z3454,(R Z7307 u16 16),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3521,(R Z7334 u16 16),(R u65 Z30 65)⟩,⟨Z989,Z4580,Z989,Z989⟩,⟨Z1751,(R Z5159 u78 78),Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6194,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R (R Z7617 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1111,(R Z4736 u72 72),Z1111,Z1111⟩,⟨(R u104 Z1973 104),Z5295,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u120 Z2776 120),(R (R Z6566 u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4009 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z4880 u72 72),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2232 107),Z5489,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3016 43),(R (R Z6862 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z639 u29 29),(R Z4188 u78 78),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨Z1534,Z5020,Z1534,Z1534⟩,⟨(R u109 Z2357 109),Z5841,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3260 u128 128),(R Z7053 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R Z7363 u16 16),(R u65 Z63 65)⟩,⟨Z1006,Z4626,Z1006,Z1006⟩,⟨Z1807,(R Z5178 u78 78),Z1807,Z1807⟩,⟨Z2636,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2636,Z2636⟩⟩,⟨⟨Z263,Z3800,(R (R Z7687 u64 64) u128 128),Z263⟩,⟨Z1140,(R (R Z4763 u72 72) u78 78),Z1140,Z1140⟩,⟨Z2035,Z5321,Z2035,Z2035⟩,⟨(R u120 Z2821 120),Z6642,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4043 u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1359 90),(R Z4902 u72 72),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2250 43),Z5755,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3077 u64 64),(R Z6917 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4232,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,Z5045,Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),Z5957,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3353,(R Z7173 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R (R Z7410 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1028,Z4673,Z1028,Z1028⟩,⟨(R u104 Z1864 104),Z5203,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u120 Z2673 120),(R Z6358 u89 89),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z307,Z3858,(R (R Z7796 u64 64) u128 128),Z307⟩,⟨(R u23 Z1159 23),(R Z4791 u72 72),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5391,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2942 u89 89),(R Z6715 u16 16),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4100,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1433,Z4927,Z1433,Z1433⟩,⟨(R u45 Z2307 45),Z5774,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3139 109),Z6937,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4294,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1627,(R Z5070 u78 78),Z1627,Z1627⟩,⟨(R u113 Z2508 113),Z6030,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,Z7276,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z175,Z3680,(R (R Z7485 u64 64) u128 128),Z175⟩,⟨Z1095,Z4699,Z1095,Z1095⟩,⟨(R u109 Z1925 109),Z5271,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,Z6486,Z2734,Z2734⟩⟩,⟨⟨(R Z352 u87 87),Z3881,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1206 23),(R Z4860 u72 72),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2206,Z5467,Z2206,Z2206⟩,⟨(R u90 Z2979 90),(R Z6774 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z605,(R Z4154 u78 78),Z605,Z605⟩,⟨(R u90 Z1453 90),Z4951,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2325 109),Z5805,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3189,(R (R Z6981 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z906,Z4357,Z906,Z906⟩,⟨(R Z1675 u128 128),(R Z5095 u78 78),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2526 49),(R Z6108 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R Z7311 u16 16),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R Z7320 u16 16),(R u1 Z8 1)⟩,⟨(R u90 Z924 90),Z4368,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5101 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),Z6134,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z187,Z3707,Z7569,Z187⟩,⟨Z1100,Z4721,Z1100,Z1100⟩,⟨Z1949,Z5279,Z1949,Z1949⟩,⟨(R Z2757 u56 56),(R Z6514 u89 89),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z374 u16 16),Z3886,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1215,(R Z4866 u72 72),Z1215,Z1215⟩,⟨(R u43 Z2218 43),Z5473,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2987 90),Z6781,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z613,(R Z4166 u78 78),Z613,Z613⟩,⟨(R u93 Z1494 93),Z4961,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z5820,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),Z7005,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R Z7341 u16 16),(R u1 Z36 1)⟩,⟨Z994,Z4586,Z994,Z994⟩,⟨Z1771,(R Z5165 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z6222,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,(R (R Z7651 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1116,(R Z4748 u72 72),Z1116,Z1116⟩,⟨(R u104 Z1984 104),Z5302,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2787,Z6590,Z2787,Z2787⟩⟩,⟨⟨Z470,(R Z4019 u72 72),Z470,Z470⟩,⟨(R u90 Z1348 90),(R Z4886 u72 72),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2239 107),Z5496,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),(R Z6885 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4194,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1544 u26 26) u29 29),Z5028,(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5855,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3318,(R Z7059 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7372 u16 16),(R u65 Z68 65)⟩,⟨Z1017,Z4639,Z1017,Z1017⟩,⟨(R u107 Z1828 107),(R Z5185 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2651 u56 56),Z6310,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z272,Z3816,(R (R Z7747 u64 64) u128 128),Z272⟩,⟨Z1147,(R Z4769 u72 72),Z1147,Z1147⟩,⟨(R u104 Z2077 104),Z5373,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6678,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z512,(R Z4052 u78 78),Z512,Z512⟩,⟨(R u91 Z1404 91),(R Z4911 u78 78),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 Z2271 107),Z5761,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3102,(R Z6922 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z752,Z4244,Z752,Z752⟩,⟨(R u93 (R u91 Z1599 91) 93),Z5054,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R Z2484 u128 128),(R Z5986 u89 89),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3375,(R Z7179 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3653,(R (R Z7422 u64 64) u128 128),Z141⟩,⟨Z1036,Z4684,Z1036,Z1036⟩,⟨Z1879,Z5213,Z1879,Z1879⟩,⟨(R u49 Z2687 49),Z6390,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z315,Z3863,(R (R Z7851 u64 64) u128 128),Z315⟩,⟨(R u23 Z1166 23),(R Z4798 u72 72),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2175,Z5405,Z2175,Z2175⟩,⟨Z2958,Z6739,Z2958,Z2958⟩⟩,⟨⟨Z568,Z4116,Z568,Z568⟩,⟨(R u91 (R u90 Z1442 90) 91),Z4932,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u45 Z2312 45),Z5781,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6961,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4305,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5079 u78 78),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6054,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,(R Z7297 u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z7325 u16 16),(R u65 Z20 65)⟩,⟨Z932,Z4562,Z932,Z932⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5151 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),Z6162,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z191,Z3713,(R (R Z7577 u64 64) u128 128),Z191⟩,⟨Z1104,Z4728,Z1104,Z1104⟩,⟨(R Z1964 u40 40),Z5284,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u120 Z2764 120),Z6534,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z3978 u72 72) u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u120 Z1240 120),(R Z4871 u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2224 43),Z5478,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2991 90),Z6801,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z617,(R Z4171 u78 78),Z617,Z617⟩,⟨(R u93 (R Z1514 u89 89) 93),Z5012,(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R u45 Z2334 45),Z5827,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z7018,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R (R Z7348 u16 16) u89 89),(R u1 Z40 1)⟩,⟨Z999,Z4596,Z999,Z999⟩,⟨Z1779,(R Z5170 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R Z6248 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R (R Z7659 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1126,(R (R Z4752 u72 72) u78 78),Z1126,Z1126⟩,⟨Z2012,Z5310,Z2012,Z2012⟩,⟨(R u23 Z2805 23),(R (R Z6599 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4026 u72 72),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1352 90),(R Z4891 u72 72),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2243 43),Z5501,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z6900 u64 64) u128 128),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R Z692 u16 16),Z4216,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5035,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5862,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3325,(R (R Z7081 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z7390 u16 16),Z88⟩,⟨Z1021,Z4647,Z1021,Z1021⟩,⟨Z1847,(R Z5192 u78 78),Z1847,Z1847⟩,⟨(R u120 Z2659 120),Z6330,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3830,(R (R Z7775 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨(R u23 Z1152 23),(R Z4778 u72 72),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u120 (R u104 Z2083 104) 120),Z5377,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R u120 Z2879 120),Z6690,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u43 Z525 43),Z4060,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 (R Z1410 u89 89) 91),(R Z4915 u78 78),(R u91 (R Z1410 u89 89) 91),(R u91 (R Z1410 u89 89) 91)⟩,⟨(R u107 Z2276 107),Z5766,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3108 45),(R Z6928 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z774,Z4248,Z774,Z774⟩,⟨(R u91 Z1605 91),(R Z5058 u78 78),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u49 Z2495 49),Z6002,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3393,Z7215,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z158,Z3660,(R (R Z7433 u64 64) u128 128),Z158⟩,⟨Z1041,Z4688,Z1041,Z1041⟩,⟨Z1890,Z5217,Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z341,Z3874,Z341,Z341⟩,⟨(R u23 Z1170 23),(R Z4806 u72 72),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2195,Z5410,Z2195,Z2195⟩,⟨(R Z2969 u26 26),(R Z6765 u16 16),(R Z2969 u26 26),(R Z2969 u26 26)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4125 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1446 91),Z4937,(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u109 Z2316 109),Z5788,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3167,Z6969,Z3167,Z3167⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4312,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,(R Z5083 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z6074,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3447,(R Z7303 u16 16),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4570,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1745,(R Z5156 u78 78),Z1745,Z1745⟩,⟨(R u113 Z2555 113),Z6178,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,Z7601,(R u1 Z195 1)⟩,⟨Z1108,(R (R Z4733 u72 72) u78 78),Z1108,Z1108⟩,⟨Z1968,Z5290,Z1968,Z1968⟩,⟨(R u120 Z2773 120),Z6554,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3986 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z4876 u72 72),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2228 107),Z5485,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3005 43),(R (R Z6828 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4183 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 (R Z1518 u89 89) 93),Z5016,(R u93 (R Z1518 u89 89) 93),(R u93 (R Z1518 u89 89) 93)⟩,⟨(R u45 Z2338 45),Z5836,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3236 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R Z7358 u16 16),(R u1 Z44 1)⟩,⟨Z1003,Z4616,Z1003,Z1003⟩,⟨Z1784,(R Z5175 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z6274 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z3794,(R (R Z7681 u64 64) u128 128),Z258⟩,⟨Z1133,(R (R Z4760 u72 72) u78 78),Z1133,Z1133⟩,⟨(R Z2021 u40 40),Z5318,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 Z2816 120),(R (R Z6626 u64 64) u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4031 u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 (R Z1356 u89 89) 90),(R Z4896 u72 72),(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u43 Z2247 43),Z5508,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3073 u64 64),Z6908,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4229,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u90 Z1558 90),Z5041,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨Z2435,Z5872,Z2435,Z2435⟩,⟨Z3339,(R (R Z7144 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1025,Z4664,Z1025,Z1025⟩,⟨Z1861,Z5200,Z1861,Z1861⟩,⟨Z2669,(R (R Z6346 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z298 u78 78),Z3848,Z7792,(R Z298 u78 78)⟩,⟨(R u23 Z1156 23),(R Z4783 u72 72),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u120 (R u104 Z2092 104) 120),Z5384,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R u49 Z2898 49),Z6702,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4089,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1430,(R Z4920 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2300 45),Z5771,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3119 45),Z6933,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z810,Z4274,Z810,Z810⟩,⟨(R u91 Z1617 91),(R Z5066 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2505 49),Z6022,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R (R Z7237 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z162,Z3674,(R (R Z7460 u64 64) u128 128),Z162⟩,⟨(R u93 Z1077 93),Z4692,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1913,Z5268,Z1913,Z1913⟩,⟨(R u113 Z2725 113),Z6466,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3878,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1201,(R Z4811 u72 72),Z1201,Z1201⟩,⟨Z2203,Z5464,Z2203,Z2203⟩,⟨Z2973,(R Z6769 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z599,(R Z4132 u78 78),Z599,Z599⟩,⟨(R u90 Z1450 90),Z4947,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2322 109),Z5799,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),Z6975,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,Z4332,Z883,Z883⟩,⟨Z1672,(R Z5092 u78 78),Z1672,Z1672⟩,⟨(R u49 Z2523 49),(R (R Z6097 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R Z7308 u16 16),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R Z7335 u16 16),(R u65 Z31 65)⟩,⟨Z990,Z4581,Z990,Z990⟩,⟨Z1754,(R Z5160 u78 78),Z1754,Z1754⟩,⟨Z2574,Z6198,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R (R Z7626 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1112,(R Z4741 u72 72),Z1112,Z1112⟩,⟨(R u104 Z1980 104),Z5296,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2777,Z6570,Z2777,Z2777⟩⟩,⟨⟨(R Z455 u89 89),(R Z4010 u72 72),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u90 Z1344 90),(R Z4881 u72 72),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2233 107),Z5491,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3028 107),(R (R Z6868 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4189,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1535,Z5023,Z1535,Z1535⟩,⟨(R u109 Z2358 109),Z5845,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3261 u128 128),(R Z7054 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R Z7365 u16 16),(R u65 Z64 65)⟩,⟨Z1007,Z4628,Z1007,Z1007⟩,⟨(R u107 Z1815 107),(R Z5180 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2637,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨Z267,Z3810,(R Z7688 u89 89),Z267⟩,⟨Z1142,(R (R Z4765 u72 72) u78 78),Z1142,Z1142⟩,⟨Z2038,Z5322,Z2038,Z2038⟩,⟨(R Z2839 u87 87),Z6646,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z500,(R Z4044 u72 72),Z500,Z500⟩,⟨(R u91 Z1391 91),(R Z4903 u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2251 43),Z5756,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3078 u64 64),(R Z6918 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4234,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1580 23),Z5046,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5958,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3357,(R Z7174 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7411,(R u65 Z127 65)⟩,⟨Z1029,Z4675,Z1029,Z1029⟩,⟨(R u104 Z1870 104),Z5205,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2678,Z6362,Z2678,Z2678⟩⟩,⟨⟨(R u23 Z308 23),Z3859,(R (R Z7811 u64 64) u128 128),(R u23 Z308 23)⟩,⟨(R u23 Z1160 23),(R Z4793 u72 72),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5394,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,Z6719,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),Z4104,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1435 u26 26) u27 27),Z4928,(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u45 Z2308 45),Z5776,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6942,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4296,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1630,(R Z5071 u78 78),Z1630,Z1630⟩,⟨(R u113 Z2509 113),Z6034,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3418,(R (R Z7289 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z176,Z3682,Z7507,Z176⟩,⟨Z1096,Z4700,Z1096,Z1096⟩,⟨(R u109 Z1930 109),Z5272,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2743,(R (R Z6490 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨Z354,Z3882,Z354,Z354⟩,⟨(R u23 Z1207 23),(R Z4861 u72 72),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2212 43),Z5468,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2982 90),(R Z6775 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z608,(R Z4156 u78 78),Z608,Z608⟩,⟨(R u90 Z1454 90),Z4956,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2326 109),Z5809,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3201,(R (R (R Z6991 u64 64) u89 89) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R Z908 u26 26),Z4359,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1676 u128 128),(R Z5096 u78 78),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2527 49),Z6110,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,(R Z7315 u16 16),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R (R Z7321 u16 16) u89 89),(R u1 Z9 1)⟩,⟨(R u90 Z926 90),Z4556,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5148 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2532 49),Z6142,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3708,Z7571,(R Z188 u72 72)⟩,⟨Z1101,Z4722,Z1101,Z1101⟩,⟨Z1950,Z5280,Z1950,Z1950⟩,⟨(R Z2760 u56 56),(R Z6518 u89 89),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3946,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1218,(R Z4867 u72 72),Z1218,Z1218⟩,⟨(R u43 Z2221 43),Z5474,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u90 Z2988 90),Z6788,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z614,(R Z4168 u78 78),Z614,Z614⟩,⟨(R u93 Z1506 93),Z4963,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2331 45),Z5823,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u128 128),Z7007,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R (R (R Z7342 u16 16) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z995,Z4588,Z995,Z995⟩,⟨Z1774,(R Z5166 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2602 113),Z6226,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,Z7653,(R u65 Z232 65)⟩,⟨Z1122,(R Z4749 u72 72),Z1122,Z1122⟩,⟨(R u104 Z1985 104),Z5304,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2801,Z6594,Z2801,Z2801⟩⟩,⟨⟨Z472,(R Z4020 u72 72),Z472,Z472⟩,⟨(R u90 Z1349 90),(R Z4887 u72 72),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2240 107),Z5497,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z6889,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z676,Z4195,Z676,Z676⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5030,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5856,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3321,(R Z7065 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1018,Z4640,Z1018,Z1018⟩,⟨Z1833,(R Z5186 u78 78),Z1833,Z1833⟩,⟨Z2652,Z6314,Z2652,Z2652⟩⟩,⟨⟨Z273,Z3817,(R (R Z7753 u64 64) u128 128),Z273⟩,⟨(R u23 Z1149 23),(R Z4774 u72 72),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u120 (R u104 Z2078 104) 120),Z5374,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u120 Z2873 120),Z6682,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4053,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 (R Z1407 u89 89) 91),(R Z4912 u78 78),(R u91 (R Z1407 u89 89) 91),(R u91 (R Z1407 u89 89) 91)⟩,⟨(R u107 Z2272 107),Z5762,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3103 u128 128),(R Z6923 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z758,Z4245,Z758,Z758⟩,⟨(R u93 Z1601 93),Z5055,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2490 49),Z5990,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3378,(R Z7181 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z148,Z3654,Z7425,Z148⟩,⟨Z1037,Z4685,Z1037,Z1037⟩,⟨(R u104 Z1881 104),Z5214,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u49 Z2688 49),Z6394,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z317 23),Z3866,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1167 23),(R Z4803 u72 72),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2176,Z5406,Z2176,Z2176⟩,⟨Z2960,(R (R Z6747 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z579,Z4118,Z579,Z579⟩,⟨(R u91 (R u90 Z1443 90) 91),Z4934,(R u91 (R u90 Z1443 90) 91),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R u109 Z2313 109),Z5782,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6962,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4307,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5080 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6062,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3436,(R Z7298 u16 16),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z7327 u16 16),(R u65 Z22 65)⟩,⟨Z936,Z4564,Z936,Z936⟩,⟨Z1731,(R Z5152 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3715,Z7593,(R Z192 u72 72)⟩,⟨Z1105,Z4729,Z1105,Z1105⟩,⟨(R Z1965 u40 40),Z5286,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2768,Z6538,Z2768,Z2768⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z3979 u72 72) u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u120 Z1242 120),(R Z4873 u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u43 Z2225 43),Z5479,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2992 90),(R (R Z6805 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z618,(R Z4172 u78 78),Z618,Z618⟩,⟨(R u93 (R Z1515 u89 89) 93),Z5013,(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u45 Z2335 45),Z5829,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3232 u64 64),(R (R Z7021 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),(R u1 Z41 1)⟩,⟨Z1000,Z4600,Z1000,Z1000⟩,⟨Z1780,(R Z5171 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R Z6254 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3773,(R (R Z7666 u64 64) u128 128),Z247⟩,⟨Z1127,(R (R Z4753 u72 72) u78 78),Z1127,Z1127⟩,⟨(R Z2017 u40 40),Z5311,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u23 Z2807 23),(R (R Z6600 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4027 u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1353 90),(R Z4892 u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2244 43),Z5502,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,(R Z6901 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z693 u16 16),Z4220,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5036,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5866,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3326,(R (R Z7094 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1022,Z4648,Z1022,Z1022⟩,⟨Z1853,Z5193,Z1853,Z1853⟩,⟨(R u120 Z2661 120),Z6334,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3842,Z7778,(R (R Z295 u72 72) u78 78)⟩,⟨(R u23 Z1153 23),(R Z4779 u72 72),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u104 Z2086 104),Z5379,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u120 (R u104 Z2882 104) 120),Z6694,(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨(R u43 Z530 43),Z4062,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1411 91),(R Z4916 u78 78),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2277 107),Z5767,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3111 45),(R Z6929 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z775,Z4250,Z775,Z775⟩,⟨(R u93 (R u91 Z1610 91) 93),(R Z5063 u78 78),(R u93 (R u91 Z1610 91) 93),(R u93 (R u91 Z1610 91) 93)⟩,⟨(R u49 Z2496 49),Z6010,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3394,Z7218,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z159,Z3668,Z7449,Z159⟩,⟨Z1042,Z4689,Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z5219,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z6450 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z344,Z3875,Z344,Z344⟩,⟨(R u23 Z1172 23),(R Z4807 u72 72),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2199,Z5411,Z2199,Z2199⟩,⟨(R Z2970 u26 26),(R Z6766 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4126 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1447 91),Z4942,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2317 109),Z5790,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3176,(R (R Z6970 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4329,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1662,(R Z5085 u78 78),Z1662,Z1662⟩,⟨(R u113 Z2520 113),Z6082,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3451,(R Z7305 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R (R Z7332 u16 16) u89 89),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),Z4572,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1746,(R Z5157 u78 78),Z1746,Z1746⟩,⟨(R u113 Z2556 113),Z6186,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3735,Z7603,(R u1 Z199 1)⟩,⟨Z1109,(R Z4734 u72 72),Z1109,Z1109⟩,⟨(R Z1969 u40 40),Z5291,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u120 Z2774 120),Z6558,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z417 1),(R Z3988 u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z4877 u72 72),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2229 107),Z5486,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3007 43),(R (R Z6847 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4184 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1519,Z5018,Z1519,Z1519⟩,⟨(R u45 Z2339 45),Z5837,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,(R (R Z7036 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,(R Z7360 u16 16),(R u1 Z45 1)⟩,⟨Z1004,Z4620,Z1004,Z1004⟩,⟨(R u43 Z1789 43),(R Z5176 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z6276 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z261,Z3795,Z7683,Z261⟩,⟨Z1134,(R (R Z4761 u72 72) u78 78),Z1134,Z1134⟩,⟨Z2022,Z5319,Z2022,Z2022⟩,⟨(R u120 Z2818 120),Z6634,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z489,(R Z4032 u72 72),Z489,Z489⟩,⟨(R u90 (R Z1357 u89 89) 90),(R Z4897 u72 72),(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨(R u43 Z2248 43),Z5753,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3074 u64 64),Z6913,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z724,Z4230,Z724,Z724⟩,⟨Z1560,Z5042,Z1560,Z1560⟩,⟨(R (R Z2456 u40 40) u64 64),Z5954,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3351,(R (R Z7157 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z7399,(R u65 Z117 65)⟩,⟨Z1026,Z4668,Z1026,Z1026⟩,⟨(R Z1862 u40 40),Z5201,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u120 Z2671 120),(R (R Z6348 u64 64) u128 128),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3849,(R (R Z7793 u64 64) u128 128),(R (R Z299 u72 72) u78 78)⟩,⟨(R u23 Z1157 23),(R Z4784 u72 72),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u104 (R Z2097 u72 72) 104),Z5385,(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨(R u49 Z2902 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4092,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1431,Z4921,Z1431,Z1431⟩,⟨(R u45 Z2301 45),Z5772,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3134 109),Z6934,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z813,Z4280,Z813,Z813⟩,⟨Z1625,(R Z5067 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3412,Z7261,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z164,Z3675,(R (R Z7467 u64 64) u128 128),Z164⟩,⟨(R u93 Z1088 93),Z4697,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1918 109),Z5269,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),Z6478,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3879,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u23 Z1203 23),(R Z4812 u72 72),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2204,Z5465,Z2204,Z2204⟩,⟨(R u90 Z2976 90),(R Z6770 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z602,(R Z4150 u78 78),Z602,Z602⟩,⟨(R u90 Z1451 90),Z4949,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2323 109),Z5802,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),Z6978,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z904 u26 26),Z4340,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1673 u128 128),(R Z5093 u78 78),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2524 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R (R Z7309 u16 16) u89 89),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R Z7336 u16 16),(R u65 Z32 65)⟩,⟨Z991,Z4582,Z991,Z991⟩,⟨Z1755,(R Z5162 u78 78),Z1755,Z1755⟩,⟨Z2575,Z6206,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R (R Z7629 u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1113,(R Z4743 u72 72),Z1113,Z1113⟩,⟨(R u104 Z1981 104),Z5298,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2779,Z6574,Z2779,Z2779⟩⟩,⟨⟨Z459,(R Z4011 u72 72),Z459,Z459⟩,⟨(R u90 Z1345 90),(R Z4882 u72 72),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2234 107),Z5492,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3031 107),(R (R Z6877 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4190,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1539,Z5024,Z1539,Z1539⟩,⟨(R u109 Z2360 109),Z5850,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3262 u128 128),(R Z7055 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R Z7366 u16 16),(R u65 Z65 65)⟩,⟨Z1008,Z4632,Z1008,Z1008⟩,⟨(R u107 Z1818 107),(R Z5181 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z268,Z3811,(R Z7697 u89 89),Z268⟩,⟨Z1143,(R (R Z4766 u72 72) u78 78),Z1143,Z1143⟩,⟨Z2041,Z5324,Z2041,Z2041⟩,⟨(R u120 Z2867 120),(R (R Z6650 u64 64) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4046 u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u91 Z1394 91),(R Z4904 u78 78),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2252 43),Z5758,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3099 u128 128),(R Z6919 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4236,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1581 23),Z5048,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5962,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3359,(R Z7175 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,Z7413,(R u65 Z128 65)⟩,⟨Z1030,Z4676,Z1030,Z1030⟩,⟨(R u104 Z1874 104),Z5206,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2681,Z6366,Z2681,Z2681⟩⟩,⟨⟨Z309,Z3860,(R (R Z7826 u64 64) u128 128),Z309⟩,⟨(R u23 Z1161 23),(R Z4794 u72 72),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5395,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2947,Z6722,Z2947,Z2947⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4112,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R Z1437 u26 26) u27 27),Z4929,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u45 Z2309 45),Z5777,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),(R (R Z6945 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z826 u78 78),Z4301,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1636,(R Z5072 u78 78),Z1636,Z1636⟩,⟨(R u113 Z2510 113),(R Z6038 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3420,(R Z7293 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z177,Z3683,(R (R Z7538 u64 64) u128 128),Z177⟩,⟨Z1097,Z4704,Z1097,Z1097⟩,⟨(R u109 Z1931 109),Z5274,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2754,(R Z6494 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z356,Z3883,Z356,Z356⟩,⟨(R u23 Z1209 23),(R Z4862 u72 72),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u43 Z2213 43),Z5470,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2983,(R Z6777 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z610,(R Z4157 u78 78),Z610,Z610⟩,⟨(R u90 Z1455 90),Z4957,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2327 109),Z5815,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3202,Z6997,Z3202,Z3202⟩⟩,⟨⟨(R u90 Z920 90),Z4362,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R Z1677 u128 128),(R Z5097 u78 78),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2528 49),Z6114,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z7316 u16 16),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7322 u16 16),(R u1 Z18 1)⟩,⟨(R u90 Z927 90),Z4558,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5149 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),Z6158,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3710,Z7574,(R Z189 u72 72)⟩,⟨Z1102,Z4723,Z1102,Z1102⟩,⟨Z1953,Z5282,Z1953,Z1953⟩,⟨(R u120 Z2762 120),(R Z6526 u89 89),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z376 u40 40),(R Z3974 u72 72),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1227 u56 56),(R Z4868 u72 72),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2222 43),Z5475,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2989,(R (R Z6792 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z615,(R Z4169 u78 78),Z615,Z615⟩,⟨(R u93 Z1507 93),Z4964,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2332 45),Z5825,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,(R (R Z7008 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R (R Z7343 u16 16) u89 89),(R u1 Z38 1)⟩,⟨Z996,Z4589,Z996,Z996⟩,⟨Z1775,(R Z5167 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2603 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z7656,(R u65 Z233 65)⟩,⟨Z1124,(R Z4750 u72 72),Z1124,Z1124⟩,⟨Z1994,Z5305,Z1994,Z1994⟩,⟨(R u23 Z2802 23),(R (R Z6597 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z477,(R Z4024 u72 72),Z477,Z477⟩,⟨(R u90 Z1350 90),(R Z4888 u72 72),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2241 107),Z5498,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),Z6892,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z677,Z4196,Z677,Z677⟩,⟨(R u93 Z1547 93),Z5033,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5860,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3322,(R (R (R Z7067 u16 16) u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1019,Z4644,Z1019,Z1019⟩,⟨Z1837,(R Z5190 u78 78),Z1837,Z1837⟩,⟨(R Z2653 u56 56),Z6318,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z283,Z3818,(R (R Z7762 u64 64) u128 128),Z283⟩,⟨(R u23 Z1150 23),(R Z4775 u72 72),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u104 Z2080 104),Z5375,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u120 (R u104 Z2876 104) 120),(R (R Z6686 u64 64) u128 128),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4055,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 (R Z1408 u89 89) 91),(R Z4913 u78 78),(R u91 (R Z1408 u89 89) 91),(R u91 (R Z1408 u89 89) 91)⟩,⟨(R u107 Z2274 107),Z5763,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3104 u128 128),(R Z6925 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z772,Z4246,Z772,Z772⟩,⟨(R u93 Z1602 93),Z5056,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2491 49),Z5994,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3380,(R Z7183 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z149,Z3656,Z7429,Z149⟩,⟨Z1038,Z4686,Z1038,Z1038⟩,⟨(R u104 Z1882 104),Z5215,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u49 Z2693 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z318,Z3868,Z318,Z318⟩,⟨(R u23 Z1168 23),(R Z4804 u72 72),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2177,Z5407,Z2177,Z2177⟩,⟨Z2963,(R Z6748 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z586 u16 16),Z4120,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1444 91),Z4935,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2314 109),Z5786,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z6964,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4309,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5081 u78 78),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6065,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,(R Z7299 u16 16),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R Z7328 u16 16),(R u65 Z23 65)⟩,⟨(R Z960 u27 27),Z4566,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1742,(R Z5154 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2553 113),(R Z6170 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3716,(R (R Z7596 u64 64) u128 128),(R Z193 u72 72)⟩,⟨Z1106,Z4731,Z1106,Z1106⟩,⟨(R Z1966 u40 40),Z5287,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u120 Z2771 120),Z6542,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3980 u72 72) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 Z1245 120),(R Z4874 u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u107 Z2226 107),Z5482,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2993,(R (R Z6817 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u45 Z622 45),(R Z4178 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1516 93),Z5014,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2336 45),Z5831,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3234 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R Z7355 u16 16),(R u1 Z42 1)⟩,⟨Z1001,Z4604,Z1001,Z1001⟩,⟨Z1781,(R Z5172 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R Z6256 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,Z3774,Z7669,Z249⟩,⟨Z1128,(R (R Z4758 u72 72) u78 78),Z1128,Z1128⟩,⟨(R Z2018 u40 40),Z5312,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2808 u56 56),Z6610,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4028 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 (R Z1354 u89 89) 90),(R Z4893 u72 72),(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨(R u43 Z2245 43),Z5506,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3061,Z6904,Z3061,Z3061⟩⟩,⟨⟨(R Z694 u16 16),Z4224,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1554 93),Z5039,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5867,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3327,(R (R Z7117 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1023,Z4652,Z1023,Z1023⟩,⟨(R Z1858 u40 40),Z5198,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u120 Z2665 120),Z6338,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3843,(R (R Z7781 u64 64) u128 128),(R Z296 u72 72)⟩,⟨(R u23 Z1154 23),(R Z4781 u72 72),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u120 (R u104 Z2087 104) 120),Z5380,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u120 (R u104 Z2885 104) 120),(R (R Z6698 u64 64) u128 128),(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4084,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 (R Z1412 u89 89) 91),(R Z4918 u78 78),(R u91 (R Z1412 u89 89) 91),(R u91 (R Z1412 u89 89) 91)⟩,⟨(R u107 Z2278 107),Z5768,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3113 45),(R Z6930 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z776,Z4252,Z776,Z776⟩,⟨(R u93 (R u91 Z1611 91) 93),(R Z5064 u78 78),(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u49 Z2499 49),Z6014,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3395,Z7229,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z160,Z3671,(R (R Z7452 u64 64) u128 128),Z160⟩,⟨(R Z1067 u29 29),Z4690,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 Z1898 45),Z5220,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),Z6454,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3876,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u23 Z1173 23),(R Z4808 u72 72),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2201,Z5416,Z2201,Z2201⟩,⟨(R Z2971 u26 26),(R Z6767 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4128 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1448 91),Z4943,(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨(R u109 Z2320 109),Z5793,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3179 u64 64),Z6972,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4330,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1665,(R Z5086 u78 78),Z1665,Z1665⟩,⟨(R u113 Z2521 113),Z6086,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R Z7333 u16 16),(R u65 Z28 65)⟩,⟨(R Z985 u87 87),Z4578,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1749,(R Z5158 u78 78),Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R Z6190 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R (R Z7604 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1110,(R Z4735 u72 72),Z1110,Z1110⟩,⟨(R u104 Z1970 104),Z5292,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u120 Z2775 120),Z6562,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3992 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z4878 u72 72),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2230 107),Z5487,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3011 43),(R (R Z6855 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4186 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1533,Z5019,Z1533,Z1533⟩,⟨(R u109 Z2356 109),Z5840,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3258 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R (R (R Z7361 u16 16) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1005,Z4624,Z1005,Z1005⟩,⟨(R u43 Z1792 43),(R Z5177 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2628,(R Z6278 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z262,Z3799,(R (R Z7684 u64 64) u128 128),Z262⟩,⟨Z1138,(R (R Z4762 u72 72) u78 78),Z1138,Z1138⟩,⟨(R u104 Z2032 104),Z5320,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u120 Z2819 120),Z6638,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4040 u72 72),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 (R Z1358 u89 89) 90),(R Z4901 u72 72),(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨(R u43 Z2249 43),Z5754,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3075 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z736,Z4231,Z736,Z736⟩,⟨(R u90 Z1563 90),Z5044,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5956,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3352,(R (R Z7172 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z7406,(R u65 Z118 65)⟩,⟨Z1027,Z4672,Z1027,Z1027⟩,⟨(R Z1863 u40 40),Z5202,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u120 Z2672 120),Z6354,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z300,Z3854,(R (R Z7795 u64 64) u128 128),Z300⟩,⟨(R u23 Z1158 23),(R Z4789 u72 72),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5388,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2911 49),Z6713,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4096,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1432,Z4922,Z1432,Z1432⟩,⟨(R u45 Z2306 45),Z5773,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3137 109),Z6936,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z822,Z4288,Z822,Z822⟩,⟨Z1626,(R Z5068 u78 78),Z1626,Z1626⟩,⟨(R u113 Z2507 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3415,(R (R Z7264 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z165,Z3677,(R (R Z7482 u64 64) u128 128),Z165⟩,⟨(R Z1091 u87 87),Z4698,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),Z5270,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,Z6482,Z2731,Z2731⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3880,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u23 Z1204 23),(R Z4859 u72 72),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2205,Z5466,Z2205,Z2205⟩,⟨Z2978,(R Z6772 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z603,(R Z4152 u78 78),Z603,Z603⟩,⟨(R u90 Z1452 90),Z4950,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2324 109),Z5804,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3184 u64 64),Z6980,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z905 u26 26),Z4344,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1674 u128 128),(R Z5094 u78 78),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2525 49),Z6102,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,(R Z7310 u16 16),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3528,(R Z7338 u16 16),(R u65 Z34 65)⟩,⟨Z992,Z4583,Z992,Z992⟩,⟨Z1756,(R Z5163 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6214,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R (R Z7632 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1114,(R Z4745 u72 72),Z1114,Z1114⟩,⟨(R u104 Z1982 104),Z5300,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2780,Z6582,Z2780,Z2780⟩⟩,⟨⟨Z460,(R Z4012 u72 72),Z460,Z460⟩,⟨(R u90 Z1346 90),(R Z4883 u72 72),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2235 107),Z5493,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3033 107),(R (R Z6880 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4192,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1540 u26 26) u29 29),Z5026,(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R u109 Z2361 109),Z5852,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,(R Z7056 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,(R Z7368 u16 16),(R u65 Z66 65)⟩,⟨Z1009,Z4637,Z1009,Z1009⟩,⟨(R u107 Z1819 107),(R Z5182 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2649 u56 56),Z6294,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z269,Z3813,(R (R (R Z7704 u64 64) u89 89) u128 128),Z269⟩,⟨Z1145,(R (R Z4767 u72 72) u78 78),Z1145,Z1145⟩,⟨Z2048,Z5325,Z2048,Z2048⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6674,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4048 u72 72),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u91 Z1395 91),(R Z4905 u78 78),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2269 107),Z5759,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3100 u128 128),(R Z6920 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4241,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,Z5049,Z1582,Z1582⟩,⟨(R u104 Z2476 104),Z5970,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3372,(R Z7176 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z7414,(R u65 Z130 65)⟩,⟨Z1031,Z4681,Z1031,Z1031⟩,⟨(R u104 Z1875 104),Z5207,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2682 49),Z6382,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3861,(R (R Z7829 u64 64) u128 128),(R u23 Z310 23)⟩,⟨(R u23 Z1163 23),(R Z4796 u72 72),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5396,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2949,(R (R Z6730 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4113,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 (R u90 Z1440 90) 91),Z4930,(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u45 Z2310 45),Z5778,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3145 109),(R (R Z6958 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4303,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1646 u16 16),(R Z5073 u78 78),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2511 113),(R Z6040 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3432,(R Z7294 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z181,Z3684,(R (R Z7560 u64 64) u128 128),Z181⟩,⟨Z1098,Z4706,Z1098,Z1098⟩,⟨Z1939,Z5275,Z1939,Z1939⟩,⟨(R Z2755 u56 56),(R Z6498 u89 89),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z359,Z3884,Z359,Z359⟩,⟨Z1212,(R Z4863 u72 72),Z1212,Z1212⟩,⟨(R u43 Z2214 43),Z5471,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2984,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z611,(R Z4160 u78 78),Z611,Z611⟩,⟨Z1458,Z4958,Z1458,Z1458⟩,⟨(R u109 Z2328 109),Z5816,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),(R (R Z7000 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z922,Z4364,Z922,Z922⟩,⟨Z1678,(R Z5099 u78 78),Z1678,Z1678⟩,⟨(R u49 Z2529 49),(R Z6126 u89 89),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,(R Z7318 u16 16),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41532 ok41532)

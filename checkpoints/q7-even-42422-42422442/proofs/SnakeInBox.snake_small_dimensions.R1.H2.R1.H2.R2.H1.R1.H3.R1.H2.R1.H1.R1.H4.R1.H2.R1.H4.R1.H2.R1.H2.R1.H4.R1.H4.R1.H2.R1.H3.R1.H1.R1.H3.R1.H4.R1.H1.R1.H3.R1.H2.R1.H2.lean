import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s35293 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248952513) (lf 1153049058962374692) (lf 90117)) (node (lf 88255274414891845003001860) (lf 878301994975412276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302198343) (lf 8855392010868080934952) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 134151156957267) (lf 7047258181) (lf 7047258181))) (node (node (lf 4899086345) (lf 3195187) (lf 4899086345) (lf 4899086345)) (node (lf 1342130965958639626) (lf 954875284275494988) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886871693) (lf 8855256909476329340980) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 7674512142180183867400) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3195235) (lf 9731956871) (lf 9731956871)) (node (lf 3557187605) (lf 7600923328666862616592) (lf 3557187605) (lf 3557187605)) (node (lf 1080978823360086160) (lf 9372080996614564446262) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129722695761) (lf 1153049057351761932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116560313360516) (lf 94568603738142) (lf 116560313360516) (lf 116560313360516)) (node (lf 35738356211743) (lf 7600923336363444011038) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 1004379691844468744) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 93469226172458) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1204363) (lf 3293449) (lf 127550328602672) (lf 1204363)) (node (lf 10846928731713944436742) (lf 1135014320561684532) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 1080962878159061044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 1044957720237375526) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3309885) (lf 1138699) (lf 1138699)) (node (lf 129753983303820) (lf 138546787385379) (lf 129753983303820) (lf 129753983303820)) (node (lf 43435743043599) (lf 9298059832039456702516) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 8560027915313891016712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898509) (lf 3457393) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098977826827436180) (lf 954842292282884112) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8117540287063797563540) (lf 8855365002464456196160) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 747685509006147604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1261038683465875464) (lf 107212987695134) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564855) (lf 9371900839435329765406) (lf 1564855) (lf 1564855)) (node (lf 794717) (lf 1099000913752653832) (lf 794717) (lf 794717)) (node (lf 2056315) (lf 1098976176351641650) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 1062963868517138488) (lf 9463472261)) (node (lf 22542605918217) (lf 1135007172595253302) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 105564659777600) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 122609505796144) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 130854635782286) (lf 774711504548462608) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750412365) (lf 1135006070466150452) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 8560226073697495678984) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (node (lf 855784546461073558) (lf 9371702681051725103134) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023641) (lf 927851480844189768) (lf 2023641) (lf 2023641)) (node (lf 68727329300565) (lf 1153014973027663892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 172045) (lf 878307491728326696) (lf 172045) (lf 172045)) (node (lf 12953567392) (lf 1144008874627416104) (lf 12953567392) (lf 12953567392)) (node (lf 2089183) (lf 122606285078542) (lf 2089183) (lf 2089183)) (node (lf 8389615725) (lf 1098986071956291652) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 1080971125838446656) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1144027566593523790) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 1062965524495695952) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 1144008873016803344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 7822338321638029361206) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194319) (lf 1098966279404814348) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 810727101253836816) (lf 10403094675) (lf 10403094675)) (node (lf 12819194011) (lf 7822230222052832739358) (lf 12819194011) (lf 12819194011)) (node (lf 6510288969) (lf 1135019264605683788) (lf 6510288969) (lf 6510288969)) (node (lf 16443416757) (lf 765702107344224292) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677910161) (lf 109962706092067) (lf 106113677910161) (lf 106113677910161)) (node (lf 46734412128261) (lf 9371765736944066543656) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 1062972117538930708) (lf 1990885) (lf 1990885)) (node (lf 115457101795695841518534718) (lf 747687701855387684) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 1044926379994775590) (lf 155655)) (node (lf 125905692598437) (lf 878307492533633076) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181639) (lf 1134999473396383784) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 122606552743972) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454791) (lf 3359031) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 1144026468625399884) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301325) (lf 7527136372163099492404) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 765699906710355976) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892722831) (lf 3342691) (lf 13892722831) (lf 13892722831)) (node (lf 7852204085) (lf 9298023783451228373008) (lf 7852204085) (lf 7852204085)) (node (lf 1745107) (lf 900825485033406528) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 87970460139534) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 188423) (lf 819744752982736926) (lf 188423) (lf 188423)) (node (lf 1432179870104207390) (lf 9298023791147809767454) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1827019) (lf 1004392885984198664) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 97867272699952) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3293453) (lf 1044949469739221040) (lf 1597587)) (node (lf 11342766215) (lf 878307492667850806) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147973) (lf 900819992575541302) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 122606955462698) (lf 7449944167) (lf 7449944167))) (node (node (lf 1812062219) (lf 3244351) (lf 1812062219) (lf 1812062219)) (node (lf 11476983951) (lf 139648916504672) (lf 11476983951) (lf 11476983951)) (node (lf 100948774286038799349235726) (lf 8855355988668131672116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 7674611221371986198536) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175837705) (lf 3178869) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 1080943082923098128) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 8855392024062220468288) (lf 729159) (lf 729159)) (node (lf 1153054011731837136) (lf 855771900063236116) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1261056277933621256) (lf 1134996726899245086) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2089151) (lf 9298239963929923944478) (lf 2089151) (lf 2089151)) (node (lf 8389369933) (lf 122606285062156) (lf 8389369933) (lf 8389369933)) (node (lf 13946306041455445950570) (lf 114359947362360) (lf 13946306041455445950570) (lf 13946306041455445950570)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 1153049060707205182) (lf 10000375941)) (node (lf 57727649128487) (lf 1144021519950659638) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 109962706288712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 134155384815664) (lf 1908841) (lf 1908841))) (node (node (lf 5167521805) (lf 3408201) (lf 5167521805) (lf 5167521805)) (node (lf 62126769446953) (lf 756683908678221840) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 9372080995515052818484) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574823) (lf 1153035862943596552) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 114909770817677) (lf 3408255) (lf 114909770817677) (lf 114909770817677)) (node (lf 1107989974220062870) (lf 900814494077878302) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728663) (lf 9371900862525073948744) (lf 1728663) (lf 1728663)) (node (lf 13724936101521842143284) (lf 1153019371074240532) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10551960982613777399830) (lf 954870334661230632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17181450400) (lf 810740298346299432) (lf 17181450400) (lf 17181450400)) (node (lf 1585320401457348696) (lf 122605076414478) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513900345131228) (lf 1071971071261786192) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 1135014321366990912) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 1144030865128407124) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145161) (lf 1062977070374420584) (lf 16175145161) (lf 16175145161))) (node (node (lf 43431850270731) (lf 3490135) (lf 43431850270731) (lf 43431850270731)) (node (lf 133602945179827) (lf 7822230214356251344912) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178595533) (lf 927841585239539766) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 936825693676109836) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 172051) (lf 878307490117713936) (lf 172051) (lf 172051)) (node (lf 104465551409306) (lf 9371756724247253647390) (lf 104465551409306) (lf 104465551409306)) (node (lf 1777877) (lf 1080977167783559246) (lf 1777877) (lf 1777877)) (node (lf 9298262528114529304756) (lf 936838893184614436) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12886220944) (lf 116559776604244) (lf 12886220944) (lf 12886220944)) (node (lf 117111747322053) (lf 7822284270745919422504) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 122606956314666) (lf 1892547) (lf 1892547)) (node (lf 9445881521099734106334) (lf 90163711967268) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1153051258119880742) (lf 1138821)) (node (lf 125906229502117) (lf 954870335466537012) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165191) (lf 9372080988917983051816) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 1004417077119418404) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111941) (lf 3211577) (lf 110512261111941) (lf 110512261111941)) (node (lf 1925291) (lf 1144027568137027662) (lf 1925291) (lf 1925291)) (node (lf 130306960629901) (lf 8855301945472603127860) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930661) (lf 1044923083607834632) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671480967) (lf 3342697) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 8855337954478412857360) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 7600977398250670227520) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1153011674090078222) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 900827138461597726) (lf 12282159251) (lf 12282159251)) (node (lf 12953575583) (lf 7822338308443889827870) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 1004407179635572744) (lf 1728667) (lf 1728667)) (node (lf 17248985305) (lf 114359947362352) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 1062977062656868400) (lf 1409359877)) (node (lf 12282290311) (lf 954863187500105782) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 100067101638710) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1044957720505810986) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403029131) (lf 3506497) (lf 10403029131) (lf 10403029131)) (node (lf 16040419471) (lf 1144052856904466556) (lf 16040419471) (lf 16040419471)) (node (lf 131405532717199) (lf 927840485727911988) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590605) (lf 140746615554056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389073414974177288) (lf 3342709) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772698647) (lf 9372080975723843518480) (lf 31339772698647) (lf 31339772698647)) (node (lf 778263) (lf 1135012667535917120) (lf 778263) (lf 778263)) (node (lf 8255348851) (lf 1071944682177413140) (lf 8255348851) (lf 8255348851))) (node (node (lf 221195) (lf 94569274605603) (lf 221195) (lf 221195)) (node (lf 17114325151) (lf 864785697729937448) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 122604942196748) (lf 16980353237) (lf 16980353237)) (node (lf 2072827) (lf 134151156957240) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 8707908152260916215888) (lf 13221666949)) (node (lf 31339370061861) (lf 927848738507571264) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302214667) (lf 954875282731991116) (lf 5302214667) (lf 5302214667)) (node (lf 13282160193960349040680) (lf 122608700391480) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112711552835723) (lf 3391821) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369155863667154984) (lf 864785696119324688) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434513) (lf 7822284278442500816950) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503521126143666995278) (lf 7674512144379207122956) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 936828446616682632) (lf 3539327) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543159) (lf 94568603975710) (lf 4362543159) (lf 4362543159)) (node (lf 2023623) (lf 7822347340931912024140) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 7674701299961603538964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88521357615247) (lf 1144021519011135528) (lf 88521357615247) (lf 88521357615247)) (node (lf 614467) (lf 7084369471799921393704) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1071979316391034894) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 1071984265401319528) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13356032135) (lf 3260715) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 927851487487967304) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947140) (lf 1135039059036438640) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 140753461166163) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789794827) (lf 3375457) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308953267) (lf 9371756716550672252944) (lf 16308953267) (lf 16308953267)) (node (lf 132505178595473) (lf 8855392018564662329398) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 1153025967607234572) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704687637) (lf 954870333050617872) (lf 5704687637) (lf 5704687637)) (node (lf 137450900242586) (lf 7600878300367170224158) (lf 137450900242586) (lf 137450900242586)) (node (lf 761883) (lf 1144030862041153620) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 140748495519780) (lf 8523800679) (lf 8523800679))) (node (node (lf 417827) (lf 11543511107) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 9371810772940340330536) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 14161281080) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 9002812838871671652388) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1153035865225297962) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1080971125033140276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 918833291573428276) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1004396186532397094) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454313395251101828) (lf 3178813) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 1135023665269669972) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 7600959377255090946100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788191944845590604) (lf 140748226887688) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7600770206283894702214) (lf 3260781) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99517749035156) (lf 7822347307946563190800) (lf 99517749035156) (lf 99517749035156)) (node (lf 102762974726248130400632852) (lf 9298077853035035983936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 8707800029585975410702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 819742003734659206) (lf 954870333990141982) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 9298086841542593069086) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 1004417075240370184) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140753999134936) (lf 134151156957232) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 4630618117) (lf 3391763) (lf 140753326932016) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 1080963973643681827) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 900825490133680192) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 14965735472) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 16040583311) (lf 7822131135164449013776) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125265038) (lf 8855392017465150701620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167116) (lf 1062924286098341896) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 7084306415907579953182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 9372081002112122585152) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 9002749779680795328532) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302683) (lf 878301994170105896) (lf 1302683) (lf 1302683)) (node (lf 35738356228145) (lf 954857690277511208) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 1044957718492545036) (lf 778319) (lf 778319)) (node (lf 2056435) (lf 1071961175657136190) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 1153051260938453072) (lf 1006706695)) (node (lf 57728185999397) (lf 107215269396544) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 954876382243618894) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 1004417078864248894) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835717) (lf 3457359) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333628944) (lf 954857688666898448) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62128917192781) (lf 9371810780636921724982) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 87970325921804) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 112163272884259) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 6715425577628246376478) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 8855392030659290234956) (lf 1777753) (lf 1777753)) (node (lf 16980549845) (lf 1153035863748902932) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104918) (lf 105564659515427) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 7822239234749645635624) (lf 1613893) (lf 1613893)) (node (lf 942115) (lf 1004396185324437524) (lf 942115) (lf 942115)) (node (lf 14093884496544902529118) (lf 140753327358060) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4899020807) (lf 3211569) (lf 4899020807) (lf 4899020807)) (node (lf 1400875) (lf 1135017070347386952) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 7527091336166825705524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255299691) (lf 720654014831771656) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593097067773902854) (lf 3490145) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482805) (lf 8855256889685120040976) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 1135007169977778230) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 8707800028486463782924) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 98966046916740) (lf 1144021517400522768) (lf 98966046916740) (lf 98966046916740)) (node (lf 1024065) (lf 9297978755151535980574) (lf 1024065) (lf 1024065)) (node (lf 1007691) (lf 1135039055815114848) (lf 1007691) (lf 1007691)) (node (lf 2023667) (lf 1044926383753330726) (lf 2023667) (lf 2023667))) (node (node (lf 1466531) (lf 138551552737404) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 7822347321140702724136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 127558315409512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358904001) (lf 1098968476816965668) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 155653) (lf 1157564759124345024) (lf 1153052357497307172) (lf 155653)) (node (lf 10773348927598900822020) (lf 864790088797028387) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6912811079) (lf 9298113868637915480104) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 17181179987) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926016521) (lf 3227955) (lf 40134926016521) (lf 40134926016521)) (node (lf 1342130965958639626) (lf 112163273048140) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306155323589) (lf 9297978767246163886132) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 1153002877594271752) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431687) (lf 3228003) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852171315) (lf 7822284257551779889168) (lf 7852171315) (lf 7852171315)) (node (lf 1080978823225868432) (lf 7527172407557188288576) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129722695729) (lf 1153052355886694412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 107213927727134) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 7822284265248361283614) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 1004380791356112904) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 93469226237994) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335435) (lf 3326217) (lf 129749620293680) (lf 1335435)) (node (lf 10847144912192706764834) (lf 1144013272338382900) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527527676485877768) (lf 1135006073687605300) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 1062972118746890278) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3326269) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 138549404860512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556239) (lf 9371846808334429126708) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639725) (lf 1153011673687425032) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854089) (lf 3482023) (lf 26939175854089) (lf 26939175854089)) (node (lf 134152566636692) (lf 8855391997673941401616) (lf 134152566636692) (lf 134152566636692)) (node (lf 9003002018649834406036) (lf 9298086860234290741312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 87970862727188) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1261056275651919880) (lf 1080950779503992862) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292319) (lf 1080950779504492574) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 140746615840776) (lf 6241820749) (lf 6241820749)) (node (lf 8523849851) (lf 140749435043890) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 140751447654456) (lf 10000343173)) (node (lf 57727112241189) (lf 1135014320695902262) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 1080969475228827712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 127558314950704) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957195) (lf 3211591) (lf 1140957195) (lf 1140957195)) (node (lf 130854635749518) (lf 7084306408210998558736) (lf 130854635749518) (lf 130854635749518)) (node (lf 62127843434573) (lf 1144013269855109172) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007367613317292) (lf 8707800026287440527368) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114909770817679) (lf 3441021) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107989974220161190) (lf 810742501530304542) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777815) (lf 8855365006862502707272) (lf 1777815) (lf 1777815)) (node (lf 68727329169461) (lf 81367618945044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279072873453092876) (lf 900827139132686376) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 17181450430) (lf 7084360464600666636328) (lf 17181450430) (lf 17181450430)) (node (lf 1826975) (lf 1004393985898496014) (lf 1826975) (lf 1826975)) (node (lf 8389566573) (lf 140750643003460) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 1135012667535654947) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162635) (lf 116559776055380) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175145189) (lf 1071979320820219984) (lf 16175145189) (lf 16175145189))) (node (node (lf 918828891648401540) (lf 3490133) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289920812058490978322) (lf 6715425569931664982032) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62127843385361) (lf 918834385984782390) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485263) (lf 140748226920460) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013707411) (lf 878300893047848976) (lf 12013707411) (lf 12013707411)) (node (lf 16845889707) (lf 810734800788160542) (lf 16845889707) (lf 16845889707)) (node (lf 794713) (lf 1144026463994642508) (lf 794713) (lf 794713)) (node (lf 139104664461493) (lf 90170691289124) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805821584) (lf 109964250415176) (lf 10805821584) (lf 10805821584)) (node (lf 97926681079912863791333380) (lf 7379562412976084877352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 122606553661476) (lf 1876163) (lf 1876163)) (node (lf 141304358985975) (lf 8560036937906308562980) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 140748628820006) (lf 548871)) (node (lf 99517145063557) (lf 918841538447507508) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503794375) (lf 1144006672785342504) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 122606552809508) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499207) (lf 3424567) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234443) (lf 954876383787122766) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 7600923348458071916596) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 87970057420808) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480971) (lf 3178857) (lf 10671480971) (lf 10671480971)) (node (lf 3557072917) (lf 9371810759746200797200) (lf 3557072917) (lf 3557072917)) (node (lf 1728707) (lf 8855337980866691924032) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 936836692953399310) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 450583) (lf 878301993499017246) (lf 450583) (lf 450583)) (node (lf 1432213955031851062) (lf 9371810767442782191646) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 2056415) (lf 1004396184519131144) (lf 2056415) (lf 2056415)) (node (lf 17249001717) (lf 10737877040) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 1062963868517138480) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 900827140072210486) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035271) (lf 918834391085056054) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 1004407181917274154) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3350935) (lf 2885804043) (lf 2885804043)) (node (lf 16040419495) (lf 139651063988320) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929465358) (lf 9298077846437966217268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091597) (lf 74770549178376) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361882121) (lf 3195253) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508531) (lf 1134986279256850448) (lf 65424767508531) (lf 65424767508531)) (node (lf 974937) (lf 9298113881832055013440) (lf 974937) (lf 974937)) (node (lf 1153054011731804368) (lf 936836693356052500) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1269787) (lf 1134993975838007326) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 761933) (lf 1004392886252634124) (lf 761933) (lf 761933)) (node (lf 17114833147) (lf 127554087092280) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 8560226106682844512324) (lf 11074117765)) (node (lf 31338833174537) (lf 900825489529700416) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 1080973873275338824) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 17181696048) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797105876965343236) (lf 3424585) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695639569) (lf 8855193839290336739344) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535523123217) (lf 7379562420672666271798) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574799) (lf 1153051256106614792) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114909770817673) (lf 3441023) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558581) (lf 918828892587393054) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827015) (lf 1080973869248675912) (lf 1827015) (lf 1827015)) (node (lf 16980549875) (lf 855765297222058004) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399822) (lf 107213658783784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1597507) (lf 8855247895680004816936) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 1004417075643023374) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153060609606975724) (lf 1098992669026058320) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 1144019869408149568) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 131952938975328) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145129) (lf 1071984269629177960) (lf 16175145129) (lf 16175145129))) (node (node (lf 17043571204103) (lf 3359067) (lf 17043571204103) (lf 17043571204103)) (node (lf 12148170899) (lf 810727104206766096) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 8855364996966898057270) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 1062926485121531916) (lf 17114718439) (lf 17114718439))) (node (node (lf 172037) (lf 900827137522073616) (lf 172037) (lf 172037)) (node (lf 137451705614506) (lf 7084369466302363254814) (lf 137451705614506) (lf 137451705614506)) (node (lf 1777865) (lf 1144027563506270286) (lf 1777865) (lf 1777865)) (node (lf 2023543) (lf 1044925284241702948) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 116561320181844) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 864783493874843688) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 10738098224) (lf 1892515) (lf 1892515)) (node (lf 9445881521099733975230) (lf 1044925280483147812) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1153052357631524902) (lf 1204357)) (node (lf 125905692565637) (lf 98966986031156) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 819754099771097140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 1044957720103157796) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261177481) (lf 3227961) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 116559172075604) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9298023803242437673012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 1062937482117349384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955783) (lf 3178861) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573477) (lf 7600977371862391160848) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 7822338327135587500096) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 936826793187737614) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 9298077834343338311710) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 936823494854443016) (lf 2056395) (lf 2056395)) (node (lf 17248887001) (lf 127554087092272) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 1071984262045827120) (lf 2483101701)) (node (lf 15503646887) (lf 954870335600754742) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 1080963977670688822) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 1071979318270083114) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 12819161231) (lf 6641539514444890226704) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297862) (lf 8855364995867386429492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 7674647250169005228040) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605750796) (lf 3211639) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638307680295) (lf 774711505487986718) (lf 34638307680295) (lf 34638307680295)) (node (lf 974919) (lf 1144019866924875840) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 1098966279941685268) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080595987) (lf 94569275613224) (lf 2080595987) (lf 2080595987)) (node (lf 1581121) (lf 900814494748966952) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 1004407179904008204) (lf 16980353229) (lf 16980353229)) (node (lf 17114816755) (lf 17181179960) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 8781695128555888640080) (lf 13221798021)) (node (lf 26940786647049) (lf 954868685058244672) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 112161729544268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807456308923179341512744) (lf 122609505796152) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95117487743109) (lf 3490125) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369155862660448272) (lf 900814493138354192) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53331750395977) (lf 864791190456238134) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 8781316788803793485836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 936836693155233932) (lf 107212987195422) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825655849) (lf 1080958479173025822) (lf 3825655849) (lf 3825655849)) (node (lf 1630359) (lf 927853679867445324) (lf 1630359) (lf 1630359)) (node (lf 139104664576181) (lf 8781532965983954173972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 105014166282395) (lf 107214464712756) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 7379517376979811090472) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 140752454795278) (lf 876647) (lf 876647)) (node (lf 1153060609204256988) (lf 140753058922600) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044928033423917192) (lf 954873085252239432) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 1144046258291196016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 140753462091886) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794823) (lf 3408225) (lf 43432789794823) (lf 43432789794823)) (node (lf 133602945163411) (lf 7084369458605781860368) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178579145) (lf 9298113876334496874550) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 7674728317161321299980) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 107212048171024) (lf 5704687637) (lf 5704687637)) (node (lf 1126004372394033306) (lf 7822239229252087496734) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 680011) (lf 9298239993616737894484) (lf 680011) (lf 680011)) (node (lf 8523800631) (lf 91270202916902) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351843) (lf 13087637600) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 900812290893873192) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 14966587448) (lf 1990851) (lf 1990851)) (node (lf 17249067261) (lf 1153019372147982372) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1153052357899960362) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1135006070465789987) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 927840490828185652) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 122606686961702) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 3195197) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 95119165653132) (lf 1135023667417153620) (lf 95119165653132) (lf 95119165653132)) (node (lf 8707854107422429315212) (lf 7822320306140008218676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788193594314358860) (lf 738665108900970504) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 134152566751396) (lf 927820694518611984) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510330671253) (lf 9371864829330008408128) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363537) (lf 8781587005880947834894) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825393673) (lf 86867861331998) (lf 3825393673) (lf 3825393673)) (node (lf 12953575583) (lf 954849988864278558) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 1044957718224109576) (lf 6510321749) (lf 6510321749)) (node (lf 135256306680024) (lf 17181179952) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 2483200005) (lf 3424531) (lf 140753461166128) (lf 2483200005)) (node (lf 1384489) (lf 1080963977066709046) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 918839888643194944) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 122608297689136) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3260741) (lf 13624270987) (lf 13624270987)) (node (lf 104465014505614) (lf 711647912404434960) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092016033906830) (lf 9298113875234985246772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 140746615619592) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 88520417992845) (lf 3195259) (lf 88520417992845) (lf 88520417992845)) (node (lf 93696104730988573316399126) (lf 7822176178857304195102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777875) (lf 7600977402648716738632) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 1153011674492731412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 864783491727163427) (lf 1269907) (lf 1269907)) (node (lf 4362543153) (lf 94569275064360) (lf 4362543153) (lf 4362543153)) (node (lf 1040479) (lf 1071979316256817164) (lf 1040479) (lf 1040479)) (node (lf 2056427) (lf 140750240350270) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 1153052360450097232) (lf 2617319431)) (node (lf 57727112224777) (lf 1080969471201902627) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 113261241172046) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404873) (lf 1071979319612260414) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774698310208405636) (lf 3539279) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 94567664451600) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 900819987475267638) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 936836692819181580) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 138551552344099) (lf 3422724115) (lf 3422724115)) (node (lf 4362543145) (lf 7084360459103108497438) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 9298113888429124780108) (lf 6510288981) (lf 6510288981)) (node (lf 16980549813) (lf 1153052356423565332) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843104910) (lf 105564660326464) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 819747497601056808) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 122605479002132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 140753461575790) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1140924421) (lf 3244337) (lf 1140924421) (lf 1140924421)) (node (lf 163830118498314) (lf 1144024269602144328) (lf 163830118498314) (lf 163830118498314)) (node (lf 114912724082885) (lf 7600878312461798129716) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 7674485120582419595272) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365067) (lf 3514795) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639475) (lf 9297978747454954586128) (lf 3825639475) (lf 3825639475)) (node (lf 1080978823360118984) (lf 1144014369366736950) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913489) (lf 8781587004781436207116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 116558232961156) (lf 878294296917508126) (lf 116558232961156) (lf 116558232961156)) (node (lf 1024053) (lf 9371765731446508404766) (lf 1024053) (lf 1024053)) (node (lf 614427) (lf 1144046255204073568) (lf 614427) (lf 614427)) (node (lf 2089207) (lf 1062940782262845478) (lf 2089207) (lf 2089207))) (node (node (lf 10773132748219717271556) (lf 139649520484387) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670170696942895236) (lf 927833888658145320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 129753110380627) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 140748494667812) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 1153055656032239652) (lf 286725)) (node (lf 99517413531813) (lf 864790095440904244) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302181895) (lf 9371900844932887904296) (lf 5302181895) (lf 5302181895)) (node (lf 7852630117) (lf 17181696160) (lf 7852630117) (lf 7852630117))) (node (node (lf 4899282953) (lf 3277107) (lf 4899282953) (lf 4899282953)) (node (lf 1417387) (lf 1080976073842098252) (lf 1417387) (lf 1417387)) (node (lf 114912724033677) (lf 9371765743541136310324) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 738678308946083848) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671497359) (lf 3260771) (lf 10671497359) (lf 10671497359)) (node (lf 3825639461) (lf 864770299735310352) (lf 3825639461) (lf 3825639461)) (node (lf 696403) (lf 7600959383852160712768) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 666610813934665742) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 188435) (lf 878300893987373086) (lf 188435) (lf 188435)) (node (lf 69823350956063) (lf 864777996316704798) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 1004384089891045384) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 936842191719497770) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3178765) (lf 130849266139184) (lf 1597579)) (node (lf 10847144904496058220550) (lf 1144021519816441908) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 1144013272942362676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 1071979318001647654) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885787659) (lf 3162431) (lf 2885787659) (lf 2885787659)) (node (lf 129753983254668) (lf 138546787385411) (lf 129753983254668) (lf 129753983254668)) (node (lf 61028197523471) (lf 7822338320538517733428) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 7674593206973476683784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898505) (lf 3506545) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 9298113855443775946768) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 9371873836529263165504) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731837160) (lf 801728704534691860) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1261056277933637652) (lf 1080971123556745246) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 17114325175) (lf 1134993975838244894) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 1004380791624548364) (lf 8389369941) (lf 8389369941)) (node (lf 8523833459) (lf 104464342564920) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 1062977062656868408) (lf 11074084997)) (node (lf 31339370061863) (lf 1144014369366392867) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 1135012670757371968) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 129757338239024) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167489035) (lf 3293511) (lf 5167489035) (lf 5167489035)) (node (lf 1071961176328683662) (lf 7527028265980833103888) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523155985) (lf 9298239976024551850036) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 8781587002582412951560) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107989974220161174) (lf 819749700785061918) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728711) (lf 954873078608461896) (lf 1728711) (lf 1728711)) (node (lf 13724936101522781798452) (lf 1071938082557001748) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302559) (lf 918841537642201128) (lf 1302559) (lf 1302559)) (node (lf 140750441922720) (lf 7600869298665473605672) (lf 140750441922720) (lf 140750441922720)) (node (lf 12986944728738600517712) (lf 1004396184921784334) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 1044949473497514064) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 1135012670153392192) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 1080980470345105492) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241481) (lf 140751447679056) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 7084360451406527102992) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 8855355989767643299894) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 7674584201973245181964) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013723795) (lf 878301992559493136) (lf 12013723795) (lf 12013723795)) (node (lf 12013887643) (lf 8855247890182446678046) (lf 12013887643) (lf 12013887643)) (node (lf 729161) (lf 9372081008709192351820) (lf 729161) (lf 729161)) (node (lf 139104664330421) (lf 801730904363253796) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12886220958) (lf 112163273670732) (lf 12886220958) (lf 12886220958)) (node (lf 97926681115941660810297348) (lf 7527136365566029725736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 116009618112550) (lf 1925351) (lf 1925351)) (node (lf 141304358887615) (lf 1153012775078117412) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 1044926379994841126) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 927840490224205876) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512007) (lf 9298239969427482083368) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 1004407181514620964) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3506487) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772000427) (lf 113262784675918) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 7822284277342989189172) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 87970057486344) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124955787) (lf 3211625) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852171301) (lf 7527172381168909221904) (lf 7852171301) (lf 7852171301)) (node (lf 1990867) (lf 9298059838636526469184) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 1044923084010487822) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3691241495) (lf 864780749256523806) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 9298059819944828796958) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 122604673695752) (lf 1826971) (lf 1826971)) (node (lf 17249001705) (lf 104464342564912) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1089541) (lf 3211535) (lf 1071971067906097200) (lf 1089541)) (node (lf 100616656707719) (lf 918841538581725238) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614601) (lf 927841590339813430) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986864231) (lf 1004410480452206634) (lf 7986864231) (lf 7986864231))) (node (node (lf 5033517067) (lf 3375425) (lf 5033517067) (lf 5033517067)) (node (lf 12819193999) (lf 1135039060579942512) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929432590) (lf 9371864822732938641460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091565) (lf 936823494652854280) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398541) (lf 3228021) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638441930791) (lf 1143993478645809168) (lf 34638441930791) (lf 34638441930791)) (node (lf 729111) (lf 9371900858127027437632) (lf 729111) (lf 729111)) (node (lf 1153054011597586640) (lf 1044923084413141012) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 253979) (lf 1135014319085289502) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 810742502201393192) (lf 12819292319) (lf 12819292319)) (node (lf 1024093) (lf 1004393985764278284) (lf 1024093) (lf 1024093)) (node (lf 16980599027) (lf 129753110380600) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 1153035866970128452) (lf 13221601413)) (node (lf 57728185999399) (lf 900827140743299136) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 1135017068803883080) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227529) (lf 1004410480989077554) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95117487743115) (lf 3539273) (lf 95117487743115) (lf 95117487743115)) (node (lf 62126769446929) (lf 810742500590780432) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192783) (lf 7527136373262611120182) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438324303) (lf 720654015100207116) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 720655664502898824) (lf 3473791) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655861) (lf 927836091842150430) (lf 3825655861) (lf 3825655861)) (node (lf 2023647) (lf 1135017065582428232) (lf 2023647) (lf 2023647)) (node (lf 16443662549) (lf 936830091722686484) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777367054) (lf 1080971124227833896) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 9297969753449839362088) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1044957718626762766) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 140751448309840) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13355835527) (lf 3195179) (lf 13355835527) (lf 13355835527)) (node (lf 92919873962120) (lf 1144021520621748288) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535388872717) (lf 138550008840288) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 1099005867393450088) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43431850270727) (lf 3391835) (lf 43431850270727) (lf 43431850270727)) (node (lf 16308936883) (lf 8855247882485865283600) (lf 16308936883) (lf 16308936883)) (node (lf 132505178595529) (lf 9298086854736732602422) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 1062926485121597452) (lf 16040911055) (lf 16040911055))) (node (node (lf 434197) (lf 918841536031588368) (lf 434197) (lf 434197)) (node (lf 137451705614490) (lf 7379517371482252951582) (lf 137451705614490) (lf 137451705614490)) (node (lf 761931) (lf 1080980466318442580) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 1062939682751217700) (lf 8523800691) (lf 8523800691))) (node (node (lf 319523) (lf 11543511075) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 8855301938875533361192) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 14161281072) (lf 1990891) (lf 1990891)) (node (lf 9445881521099197104318) (lf 140748494602276) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 140748897255466) (lf 1335429)) (node (lf 125906229436549) (lf 107214464090164) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 864790096044884020) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1071979317867429924) (lf 15638241477) (lf 15638241477))) (node (node (lf 756683911430455428) (lf 3277113) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739125925) (lf 116561319559252) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 9371810779537410097204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788193594314408036) (lf 1071944681372106760) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3195245) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573461) (lf 918813495263854608) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 918839883542921280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 140747018207246) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282224791) (lf 927848736225869854) (lf 12282224791) (lf 12282224791)) (node (lf 12953575607) (lf 9371864810638310735902) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 950373879711924232) (lf 1663131) (lf 1663131)) (node (lf 1153056760913527000) (lf 129753110380592) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 4630585349) (lf 3522833) (lf 140753058463792) (lf 4630585349)) (node (lf 15503515783) (lf 100066497658934) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906181) (lf 1135007173199233078) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 1099000916034355242) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 16040583335) (lf 6715326490739862650896) (lf 16040583335) (lf 16040583335)) (node (lf 8191291231262545068174) (lf 9298086853637220974644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 936823494652919816) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389090457605750792) (lf 3252619) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730989123407855638) (lf 6641584558137745408030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 9298239982621621616704) (lf 581655) (lf 581655)) (node (lf 111830139851395719213236274) (lf 140748226986004) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671579283) (lf 94569274826792) (lf 10671579283) (lf 10671579283)) (node (lf 4362592313) (lf 918828893258481704) (lf 4362592313) (lf 4362592313)) (node (lf 138553297895628) (lf 1004410478438940684) (lf 138553297895628) (lf 138553297895628)) (node (lf 17114816747) (lf 936853186835775550) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 1153049061915164752) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 954870336271843392) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 1135019267827138636) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960348811304) (lf 127558314950712) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112709673787525) (lf 3359055) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369155863667154960) (lf 918828891647868944) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62127843418185) (lf 8855301946572114755638) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 747685508469276684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936836693155233928) (lf 107213658325027) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953542185) (lf 1135001674701570078) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023575) (lf 8855365009061525962828) (lf 2023575) (lf 2023575)) (node (lf 134706483601589) (lf 1153029266679037972) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88521357582479) (lf 100067101294627) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 7527091329569755938856) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 122606285127700) (lf 942183) (lf 942183)) (node (lf 2089087) (lf 1071986464424575084) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 127554691580040) (lf 109964249792584) (lf 127554691580040) (lf 127554691580040)) (node (lf 100344827885064449117683724) (lf 1144052855360962684) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 720652915320127496) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961376916589078724614) (lf 3440993) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308920467) (lf 7822239221555506102288) (lf 16308920467) (lf 16308920467)) (node (lf 114912724066449) (lf 9371900852629469298742) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 1153029266142167052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283283) (lf 1080971122617221136) (lf 117110136283283) (lf 117110136283283)) (node (lf 532533) (lf 819742000042917918) (lf 532533) (lf 532533)) (node (lf 1007699) (lf 9372026969911710318676) (lf 1007699) (lf 1007699)) (node (lf 7986798647) (lf 91270202982438) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368227) (lf 131954482970736) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 7822338313941447966760) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 114359947386960) (lf 1990819) (lf 1990819)) (node (lf 17249067249) (lf 1044925280483213348) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 140749434142768) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1135006073083625524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 954862088592457780) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 122606687027238) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812294115631238) (lf 3244349) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 129753983303844) (lf 1144030866671910996) (lf 129753983303844) (lf 129753983303844)) (node (lf 8707854109071898083468) (lf 900818887963639860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 738665109437841416) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 3342703) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152566751380) (lf 8855364976076177129488) (lf 134152566751380) (lf 134152566751380)) (node (lf 134704470204565) (lf 7822347334334842257472) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 1153035863346249742) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825377289) (lf 89620801650718) (lf 3825377289) (lf 3825377289)) (node (lf 17114341567) (lf 8855392005370522796062) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 1062972116733624328) (lf 6510321741) (lf 6510321741)) (node (lf 140753999036632) (lf 97867272749106) (lf 140753999036632) (lf 140753999036632)))) (node (node (node (lf 4630683653) (lf 3522835) (lf 1098976173398360114) (lf 4630683653)) (node (lf 26940786663461) (lf 1080963973643788342) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 927847087897952320) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 116011630624816) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 130854635782310) (lf 9297870661063897497616) (lf 130854635782310) (lf 130854635782310)) (node (lf 1712209) (lf 9371900851529957670964) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 7674701293364533772296) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114908697059469) (lf 3219847) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617327796375) (lf 756691605259616286) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 918844281589432392) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 765693303735009300) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 864783498371137576) (lf 1269899) (lf 1269899)) (node (lf 1441187619047669808) (lf 1080958479844114472) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 1099000914021089292) (lf 778271) (lf 778271)) (node (lf 2072701) (lf 936856485370658884) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 8781713156148537688168) (lf 4764803079)) (node (lf 31339370061833) (lf 1080969474624847936) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 1080977171810222158) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 1062972120760156228) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918813498284261508) (lf 3375445) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289650596080848748562) (lf 1080958478233501712) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 62127843418129) (lf 8855337975369133785142) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735759) (lf 1044923083876270092) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82814444134824463330082835) (lf 878288798419763216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11511056563710617616424) (lf 7379508364282998194206) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 5973385289) (lf 9371900864724097204300) (lf 5973385289) (lf 5973385289)) (node (lf 16443547861) (lf 1153055654958497812) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843072142) (lf 105564659540032) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55530505183301) (lf 8855256902879259574312) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 1004410478975811604) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 140753864228980) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4899020805) (lf 3309873) (lf 4899020805) (lf 4899020805)) (node (lf 163834346430498) (lf 927853686511222860) (lf 163834346430498) (lf 163834346430498)) (node (lf 130306155323595) (lf 7822239241346715402292) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 720657313366704136) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3539297) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 7379562399781945344016) (lf 64325255864371) (lf 64325255864371)) (node (lf 941365585509941392) (lf 9298239977124063477814) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129856913457) (lf 9002947933666353479692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116560313360530) (lf 94568603475998) (lf 116560313360530) (lf 116560313360530)) (node (lf 173731159212084) (lf 7379562407478526738462) (lf 173731159212084) (lf 173731159212084)) (node (lf 1007643) (lf 1144052852273938528) (lf 1007643) (lf 1007643)) (node (lf 2023655) (lf 1071947981517602854) (lf 2023655) (lf 2023655))) (node (node (lf 10773348927599102173218) (lf 139649520484419) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670172895966150788) (lf 9298086847040151207976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 129757338665068) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 1153029267752779812) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 91263223595046) (lf 90119)) (node (lf 95119098552453) (lf 864790088998453300) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 1080956277062631464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1004393987374891044) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605864921497911300) (lf 3309875) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 1135019269370642508) (lf 11611234443) (lf 11611234443)) (node (lf 130306960662733) (lf 7379562419573154644020) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 747685508200841224) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 3309923) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639445) (lf 8855301925681393827856) (lf 3825639445) (lf 3825639445)) (node (lf 679955) (lf 7822320312737077985344) (lf 679955) (lf 679955)) (node (lf 62129454063665) (lf 87970460073998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 253975) (lf 819741997224189982) (lf 253975) (lf 253975)) (node (lf 69823216672799) (lf 8855301933377975222302) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810587) (lf 116009215262728) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 140748898172970) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3244301) (lf 17180327984) (lf 1335443)) (node (lf 12282306727) (lf 864791194952532022) (lf 12282306727) (lf 12282306727)) (node (lf 114912455614661) (lf 864791195556511798) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 122606955397162) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3211583) (lf 5033271307) (lf 5033271307)) (node (lf 12819194023) (lf 138551552344160) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465414) (lf 918833286473154612) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 1153012773199069192) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398543) (lf 3506547) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638441930803) (lf 9371900831738748370960) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002017000365523092) (lf 954868680561950784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 87970862792724) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261056277933637640) (lf 1134993975837745182) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564831) (lf 1144001175227203614) (lf 1564831) (lf 1564831)) (node (lf 761941) (lf 1004384090159480844) (lf 761941) (lf 761941)) (node (lf 8523833451) (lf 107762877497400) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 1153029269497610302) (lf 13221568645)) (node (lf 26940786663433) (lf 1144014369366499382) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 1144019870012129344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 130856849883184) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140957189) (lf 3342663) (lf 1140957189) (lf 1140957189)) (node (lf 35737416572945) (lf 7600815242275805528080) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 9372026952319524274228) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574827) (lf 9002947931467330224136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986125593821334) (lf 864785697058848798) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023635) (lf 8855392028460266979400) (lf 2023635) (lf 2023635)) (node (lf 112434676543674628493180980) (lf 140747420860436) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10551960965571011592206) (lf 927848736896958504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922720) (lf 7822230227550390878248) (lf 140750441922720) (lf 140750441922720)) (node (lf 12986944728738600517712) (lf 122605076348942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719085) (lf 1062963872007028816) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402149) (lf 1135012667535679552) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1135023665873649748) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241449) (lf 140752455336016) (lf 15638241449) (lf 15638241449))) (node (node (lf 17043571204107) (lf 3424599) (lf 17043571204107) (lf 17043571204107)) (node (lf 100617462112403) (lf 7600869285471334072336) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858317001) (lf 7822347328837284118582) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040943823) (lf 1153014972490792972) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 864780748316999696) (lf 1220629) (lf 1220629)) (node (lf 16845791403) (lf 9297969747952281223198) (lf 16845791403) (lf 16845791403)) (node (lf 14564368585) (lf 954876377143345230) (lf 14564368585) (lf 14564368585)) (node (lf 134705544077493) (lf 90170691354660) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 105563922088080) (lf 113262785298510) (lf 105563922088080) (lf 105563922088080)) (node (lf 97926681115943859833552900) (lf 7600923341861002149928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 122606687879206) (lf 1990887) (lf 1990887)) (node (lf 140204578824383) (lf 1153014974101405732) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 140748628885542) (lf 1106053)) (node (lf 99517413499013) (lf 927848737702264884) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843527) (lf 9372026945722454507560) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 1004410480049553444) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3178809) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400971) (lf 1135020368882270286) (lf 1400971) (lf 1400971)) (node (lf 130305886822541) (lf 864790090944610356) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 936836692550746120) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3228009) (lf 13892706443) (lf 13892706443)) (node (lf 7852171285) (lf 900799096754339856) (lf 7852171285) (lf 7852171285)) (node (lf 1728659) (lf 9371846814931498893376) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 140748226936846) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 9371846796239801221150) (lf 1581247) (lf 1581247)) (node (lf 2056403) (lf 122604673761288) (lf 2056403) (lf 2056403)) (node (lf 17248985321) (lf 107762877497392) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 872488965) (lf 3244303) (lf 140751447654448) (lf 872488965)) (node (lf 127005875314855) (lf 927848737836482614) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 954863188104085558) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 1004417077522071594) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 16040583339) (lf 1144046259834699888) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 7822347327737772490804) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 1044909887320358920) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44533509398537) (lf 3277173) (lf 44533509398537) (lf 44533509398537)) (node (lf 65425170178103) (lf 9298239956233342550032) (lf 65425170178103) (lf 65425170178103)) (node (lf 680007) (lf 1080969471202164800) (lf 680007) (lf 680007)) (node (lf 1990771) (lf 1062937482922655764) (lf 1990771) (lf 1990771))) (node (node (lf 221203) (lf 1144021518340046878) (lf 221203) (lf 221203)) (node (lf 17114325175) (lf 819749701456150568) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 122604942131212) (lf 14832804045) (lf 14832804045)) (node (lf 16980599019) (lf 130852622024760) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 1153052359644790852) (lf 11074183301)) (node (lf 57727112241161) (lf 918841539252813888) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181295691) (lf 1144024268058640456) (lf 7181295691) (lf 7181295691)) (node (lf 62129453998121) (lf 936846584598626354) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112709673787531) (lf 3162443) (lf 112709673787531) (lf 112709673787531)) (node (lf 1369129474381381648) (lf 819749699845537808) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750412305) (lf 7600923349557583544374) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438291535) (lf 1152999579327774732) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7674566190327676371080) (lf 3506559) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558569) (lf 954857689606422558) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826967) (lf 9372081006510169096264) (lf 1826967) (lf 1826967)) (node (lf 16443662517) (lf 1098959680723943444) (lf 16443662517) (lf 16443662517))) (node (node (lf 88521357615255) (lf 1135014319756378152) (lf 88521357615255) (lf 88521357615255)) (node (lf 581699) (lf 9371756729744811786280) (lf 581699) (lf 581699)) (node (lf 876645) (lf 1062972117136277518) (lf 876645) (lf 876645)) (node (lf 1153060609606910172) (lf 1062977066146562152) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 11208417415) (lf 11208417415)) (node (lf 127554691580068) (lf 918844288233209928) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928551661581) (lf 139649520484448) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 1099008066416705644) (lf 15638012073) (lf 15638012073))) (node (node (lf 43432789811215) (lf 3318163) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282388627) (lf 9297969740255699828752) (lf 12282388627) (lf 12282388627)) (node (lf 114912858284177) (lf 954863183003811894) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718415) (lf 7674701295563557027852) (lf 17114718415) (lf 17114718415))) (node (node (lf 696341) (lf 954852740864573456) (lf 696341) (lf 696341)) (node (lf 137451705548954) (lf 7527091324072197799966) (lf 137451705548954) (lf 137451705548954)) (node (lf 1007709) (lf 1135023662652194900) (lf 1007709) (lf 1007709)) (node (lf 7986896951) (lf 1098968479770247204) (lf 7986896951) (lf 7986896951))) (node (node (lf 352291) (lf 11544060000) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 9298023796645367906344) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 14966587440) (lf 1925315) (lf 1925315)) (node (lf 9445881518900173848766) (lf 801730897383931940) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 140748897321002) (lf 1597573)) (node (lf 8412526040113757855906) (lf 1080962877555081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 900818893063913524) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 140752454975524) (lf 15638241445) (lf 15638241445))) (node (node (lf 900799099506311300) (lf 3326265) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 1080980471888609364) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 7527172400960118521908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429734148749317144652) (lf 1098966279136378888) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892837519) (lf 3244397) (lf 13892837519) (lf 13892837519)) (node (lf 134702322458773) (lf 8855355968876922372112) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 8855355995265201438784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 140747018272782) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159239) (lf 954852741804097566) (lf 12282159239) (lf 12282159239)) (node (lf 106115691372703) (lf 7822347315643144585246) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 936823495659749384) (lf 2056347) (lf 2056347)) (node (lf 140753999134952) (lf 130852622024752) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2483134469) (lf 3358995) (lf 1071986461069115440) (lf 2483134469)) (node (lf 127005875298439) (lf 107214598307894) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 1144014372453990454) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 140752455024682) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 16040386703) (lf 7084261372214724771856) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297806) (lf 954862083492184116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127393965) (lf 1044909887320424456) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035389090457605734408) (lf 3449251) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93696104703966975552176150) (lf 6715371534432717832222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974871) (lf 9372026958916594040896) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 738671706507608084) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579275) (lf 107213927809064) (lf 10671579275) (lf 10671579275)) (node (lf 4362592305) (lf 927836092513239080) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 1004417075508805644) (lf 794719) (lf 794719)) (node (lf 2089211) (lf 1044939577892864062) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3178789) (lf 8781713142954398154832) (lf 1105927)) (node (lf 31338833158153) (lf 105564055797824) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 1144026467081896012) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960214593576) (lf 130856849883192) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112711552868493) (lf 3408207) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333628944) (lf 927836090902626320) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 44535388905489) (lf 9298023804341949300790) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194347) (lf 87970325856268) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155217544) (lf 107214597963811) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543157) (lf 1144008873956327454) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002143725928598) (lf 954875277631717452) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549861) (lf 8781587009179482718228) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191075032088930599054) (lf 107214598930486) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 7600878305864728363048) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 1004392886789505044) (lf 942187) (lf 942187)) (node (lf 69827243729007) (lf 1099008062188847212) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1140924423) (lf 3178801) (lf 1140924423) (lf 1140924423)) (node (lf 127554691563656) (lf 1080973874818842696) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344827939109294114947084) (lf 7084369478396991160372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 7674476113383164837896) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593089371192508422) (lf 3473761) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8929043885775664726162) (lf 819734303461523472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178579089) (lf 1080963973644025910) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 8560226075896518934540) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283269) (lf 1135014318145765392) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140533) (lf 8855256897381701435422) (lf 8389140533) (lf 8389140533)) (node (lf 679963) (lf 9372081013107238862932) (lf 679963) (lf 679963)) (node (lf 13798732086116386390070) (lf 936839992696242214) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1400995) (lf 138550009159804) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 9371864816135868874792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 122609506451536) (lf 1597603) (lf 1597603)) (node (lf 17249067201) (lf 1062939679261130788) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 114354578456624) (lf 1597575)) (node (lf 1368103) (lf 1135006070465912884) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 98967590010932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1004417077253636134) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812294115631236) (lf 3277117) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1062944631225090188) (lf 131954482479200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 8855337974269622157364) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 7674584199774221926408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854093) (lf 3375473) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098977826827436180) (lf 9298086833846011674640) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406084) (lf 927847082797678656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 738678309751390228) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5973155861) (lf 86867861594142) (lf 5973155861) (lf 5973155861)) (node (lf 140200686117023) (lf 9298113863140357341214) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389402717) (lf 1071979315988381704) (lf 8389402717) (lf 8389402717)) (node (lf 140753864818904) (lf 936846589766008882) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 1044949469739221048) (lf 4630814725)) (node (lf 31338833174565) (lf 1080971125167358006) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 954868685662224448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 122608700391472) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130853293572238) (lf 9371657637358869921808) (lf 130853293572238) (lf 130853293572238)) (node (lf 44535523156041) (lf 1080962874132398132) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368015970476) (lf 7674728314962298044424) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88520417992841) (lf 3391869) (lf 88520417992841) (lf 88520417992841)) (node (lf 135801968418983) (lf 9297915704756752678942) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 8855355999663247949896) (lf 1777863) (lf 1777863)) (node (lf 68727329415253) (lf 765693304271880212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 221197) (lf 864783491928686632) (lf 221197) (lf 221197)) (node (lf 141300197744801) (lf 1135001675372658728) (lf 141300197744801) (lf 141300197744801)) (node (lf 1827023) (lf 140752454778892) (lf 1827023) (lf 1827023)) (node (lf 8389615733) (lf 1044942876427747396) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 1153052362060709992) (lf 2617368583)) (node (lf 57728186064937) (lf 1080969471201927232) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 1135020367338766414) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257865) (lf 1099000917779185732) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891648401546) (lf 3391829) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11289920813158069854242) (lf 1135001673762045968) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 62128917192777) (lf 7600977392753112088630) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 1062937482385784844) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 107213927612432) (lf 10134659219) (lf 10134659219)) (node (lf 12819259563) (lf 7600869293167915466782) (lf 12819259563) (lf 12819259563)) (node (lf 729173) (lf 1080976068271931468) (lf 729173) (lf 729173)) (node (lf 16443547829) (lf 747687708834709540) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 107215270019136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734143692805) (lf 9297978760649094119464) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 1044957719029415956) (lf 1925349) (lf 1925349)) (node (lf 14093884494345342271550) (lf 747687701318516772) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2751602697) (lf 3162419) (lf 2751602697) (lf 2751602697)) (node (lf 1342130965958639626) (lf 954875282128011340) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886871749) (lf 819754094670823476) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 666607515399782408) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365063) (lf 3162467) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557187621) (lf 7527136352371890192400) (lf 3557187621) (lf 3557187621)) (node (lf 1080978823360118928) (lf 9372026953419035902006) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856716849) (lf 1153035863212032012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087049461892) (lf 94568940027934) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 7527136360068471586846) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 122606553030692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023607) (lf 140748629737510) (lf 2023607) (lf 2023607))) (node (node (lf 10773348921001831055364) (lf 139651064365182) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 954855486422417448) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 130856850292846) (lf 7852597349) (lf 7852597349)) (node (lf 141304224686273) (lf 1153035864822644772) (lf 141304224686273) (lf 141304224686273)))))))
set_option maxRecDepth 524288 in
private def p35293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb2240d0cd00be3af424082248d372024006433383da088c112833300be3af41568e7a890318c434d40059b2a02cc34190c31d7e182c0f9804b043a056c11d90d91b320014403886310fe1204759831106ce0d94175835f1d023af448c90cd1d4a08a4497802b121a0f5c4058599125612443a487bd0d8143360f6832d04460884318805f1d8a0ac473d492f82b608ec756826705563b04762881b8c521bf4328448183e21ccc49782de800b3ab41dd8d9501661a0c8618ebf0c160f340f9804b043a00140ad823b1b3221dc45b80db01c2046c230849109020b5c40d83e70de63a0428886bb0f6216640b0817a800b056c11d90d90006001401e8e81062e0c447638eb30c161ccc171887f100e242c494874515ab1ef435d8ec90de61c4c38e8ec515aa3b02861c04b091e0382497c32706523af4496c2a71d49246628885131d7e245e1e98847891e0ff240dc3cd0c16144c1f348118ace148a246c48d08fe16623e9c93910fd1f2e0d386c39036211a34dc2af1d891a5633a86290d2a176c489893911fd056e0ad8eb484f31f2c2c287d282b7056c027869a82b7056c7638ec904f218748668e771d5a0eec86c81f31b2a3664871821b052a3aa40f7869b06223acc39990d710d621bc403880f10ee220c16f8325064e0ca475e8ea50d863b0412f82cf023e0acc73d46c38c7a08e403780710f261e342ab469ba19a430a036c06d0aad10a61e983fc850301c42ab4279902243ac02983d31d5a0eec0ad8ec71d861f0c14086c30c0a433473b90d904f23aa4214846107fa144486083111d661ccc3a3892d101e22741be4429902243ac8668e7708523acc18890c08853204475683bb02b63b1c76187c305021b0c30290d905b61ccc2148917101e24b43a2442987a6056c7638ec30f86181475681f31b2a366434c869b0ce61bcc381906d1d8218dc2fc86710ef210a439d85930f661bc415884b490233ab41dd815b1d8e3b0c3e182810d8618148668e7703e63afc1e6803908de0704740804f04360c44759873321ee0f8c20a892f1022246434d86f30e0641b476086370ce124be8668e771d86056c76386051d5a0eec3e182810d8643640e08e8103e6013c10d83111d661ccc49750f782b63b1c76187c30c0a436445d8811125f24bc3a250f5917643ce48d892e85034334871804f218509e60ad8ec71d8618148668279054242f414050cd9d5a0eec0ad8ec721b2012c871829305323aa476181ef0f86435c866837c922b43c448a46c39d864364756861704223b04381825f17962f0c3618bcca1c73ab41dd815b1d8e07cc10c86170c3a3b04761870304be1f0c5de8bb1177e1b0e3ff872c85033afc73b8ead1d86125c2378281176a1b0c8368245056e3a92140c67703de0a020adc15b050a438a878c93d10f1438e31081f321c5056e31081f302b6438e10b8219062e012c86150cf838239da0adcea903de188486c8ead03e643c476190e30cee0a8402590d7043621ac43783170626201c4078e811d6a3acc43b89131106056c1dd82d5219e0b8c168811b064a0ca42e8825f1d4a1a5c76084610c7a037400c8238a1e30a6473b90f1062e4302878c2991cee18840f9821b009e4302140c0a508de0a0434b50ef857239ea876c93910c543ae0f980530c46086a871cec321c63ab286cd0d91d660bec75a50e98e263b22433c80f10cd24262ed88171211439e33b827ca1b343647408163009e0be40bc50e58cfe1a042cc50e38e063b043c78ec8a1c30b4486fc863127221da11bc5f9005608dc2fc802b0f1243760cb8348a1b707cc3108737043a004c17b50d9860e3ad286bd0d504fa39dc33b82991d854356052827aa1a72194868c93d10d9433e0ad82dc910b204444250cda17e2262865c3d300a6188c1fc50c98ad2148a863c5690a4943160f68222a18739dc860c1c11d0142fe49c886a893b1a0c35e42e1927a2202004c00905c1125e24e8583092d20a64778828917324d445c42819226201c4358280a17b07cc0298623043142ee49a885aa173203c48185da95ab18a432846c39cee39ec0a8811f15a91afe35f85df0d8542de0f7805f044942d64a3884aa167016c3158224a12302f42cc4e3f8b7e424221ac4350852155a71ece3f1c7a155a811d0230e0e1c148225023a0421c0481150b18d0e1bc2857c371215b1eec3dc85f8a15741fc0ef8449836e00aa221c4490a7e110a854c3d30a3a187c1fe46878d0e1a142cc509da13a200a853c8f30caf250446f46558cae173432a50a58b42070c2e390a39092250447950a1889a11ca84fc45d097542762ab85990efa1de43d785f884e707cc0fa8272a13717042ab87e30b3114c629b85310fb542662df840908aa139c25a5097850a0b0284ac7b121270a141b75091881212e2847c7b70fd942363d887d0a11717043c387b70fe24226158836ea10f212c4a3883ea10b1f6c841c85311f6253a1b5c68b0b310da61b5859706d14206314867b0da141fe0c781b503bd41f635086b10bf141d62de81ad20e941ee35186b30bf141e60dc81d8a0ef0f3426f84d907c541d61c09070a0e716dc2ad859b0b9141c60c681c8a0df167426d8472a0db3b1476186f91d5941ae2db84e50ac6172a834c59d0b6e136c2e2c5630b8902d605880b50b31419e0f7827ca0cb058c17b506383d607fa830c04901b9) (ReplayFast.packedGroup 6 0x3ab4762867b0c6620644038877059e046c4028c1504160c440058e80903307bc431886b044a001c13f463387763ab2198c19f1d6a00147528ea903de056c11d8ead06623b1433d8633044a001c02b827f10d6201c43b83bb02b6081410380090476436475681f305a241b414c8ec91cee3a3c1df8a090056058c8604633800a3aa4762867b03de056c11d8ead10c62194403880b10ee21b413f80a51cee0a6483685d587760b42198c0051d5207bc86b815b033e00147528ea9047621b44058865216e43ba0cfceb51d4a3ab42e986311d8a240c1968ebd066221ac40388770776067a198c0051d5207bc43f419f9d6a3a94481832d1d7a0ca47598331064a056c2ea82050c623b1431986350ba6001475481ef0476436475681f31b2e364c16782b91cf602ac08f827f1cee3a3c4358299100e3b0c44c8ec90fca0efc64a87df129620644738539033e0bdc39b837d0f863b1a0cfceb502c6067c740490382b6175475280051d5207bc11d8903000e430c110490382b63a943188ec50ba6001475481ef047609fc436880b10ca088402f8e7b05723af40028ea903de056c11d85d304fe21ac403888f1d6a436475683b906b9175675286311d8a174c0ad8eb5000a3aa40f7823b21b23ab42ea804b041639dc87180a5057209fc75e886b07720cb444d45d58ba6001475481ef04fa3ab475a83bb0baa056c11d90d910d6226e403888f06b917560028eb50ba63a943188ec5065a3af475481ef0baa201c435887f84fe02ac877480f8b661f322eacead1d6a07cc0ad82750c2e087475283bb11363a04004823b016f21dc167811b0017070406d8e76801302dc2ea80091d66002c0088ea502b608ec75681f31d6a09d430b821d06220c4c7408ec70776203c435880710ee242c4898929059e046c4b080b70b9a18c4762887f1cf6047c73b80e308c2240c76187c30d31240e0ad823b21b219f448c8ad50e8d02de0048eb3002207cc005815b04ea185c10e800504760c4474080b71d4a240c7544961802207cc005815b04ea185c10e80091d660c4474080b7000a3a94754823b0ba6240e85b8e7b10ff02bc867480f8142001475483fd83de09ea05bc0091d66002c0508011000a3aa40f7815b047643640f9886310ca201c405890b125221b413f85cf0bae19cc33b8ec30c3a087418883131d023b1c56a90cf12321d1a004c0a1000a3aa40f7800910ca202c436827a80130284004800507f900260028ea51d5207bc0ad823b21b2174c2ea827f10da21bc405880f1d6a21944418008801700147528ea903de056c11d90d900163acc05b886d10de202c4078865110621fc2ea8eb500130ca4004822090ff00140058eb3016e21b4405886507fb3a9475481ef02b608ec43f8222816f001475481ef21ad002e05080051d4a3aa40f7815b047625840058ec3054219dc057827f1cf621bc43390b6801725840ad8205041202840128021002200147528ea903de08ec0f98d951b3243341118225216e0c940058e7b05ee02ec05b87b906de17b439787370b3209ec15c8ec710de3b14407867b1206176c2ff860b1d823afc24690cb07fa19b42d886b8a19b001475481ef21872194405886d21ad258605080051d4a3aa40f7815b04763ab42e986270c6209fc762886b10da201c4058eb510ee229c1dd82d1059e1bcc4b08ec3053219f473b811f1cf6043c15c86f11d7a1f54196838a92c3056c11d80051d5207bc05085d304fe21ac40388771d5a3ad41dd82d11132081486c868f05423b2405780d105763a3c1df8c890d260df2496c67b1d89226e1888eb310ff0ca475a4805a1863a3a240c805001900167568eb50776001475e892d03da001475e8eb502b608ec75682af055a39ec2408863100e21dc44c82d10de6437c83640059d6a056c11d90f7100e218c0028809a19a3a92002c89b000a20240ad887f02b6099c76089611d5921fe1138c32800b056c1338ec111360dfc43f820d10123ad475683271d660c4c76382a921f2001476187030f86310c63890fb8ffa0f0a87cce7702b6099c76088091d5a39ec0a8811f15ba258615586fd1d89226e14790f7100e218c87c86f306fe056c43f820d0416202475a823b21b23ab40f990cd05a23a9443c887b04ce08a411382ab0456202c4078ec10e4e226c4878961064e3acc1898ec706fa17fc56a496193ae00ac2fc82eb12c143e675a815b04761a0c3448ec50e4e099c75281ed065a18c411150f782b608ec756887721ee1bcc16850f790ee43dc0ad823b1d5a02cc05c8e771cf6047c16750f79132437c43b815b10fe082c404823b1d5a0b44167906d02360ac406d8e7b023e39da86fc15b10fe0834404868321ed21fe4048eb502b608ec75681f321be099c30b8ea5043a012c87182b1055a3af41dc90cd10fe218c379906d100e1a0c44c90f78d761ef486c837ca1c739dc86c8ead1cf6054408f8acc90ff056c86f82671d4a3ad411d8ead077221fa86fc8091d6a056c86c8ead1d8209d415382ab1d7a3b141dc86fd182a3084400872aa1870efc76449618be61ee4015892f83760db2495c1ed06520b7a404cead1d6a0eec14a815b0476202415882a9055a41b47528ebd10ff0b4486f90cc90133ab475a83bb052639dc0ad8205052a08ec86c8e7b02a2047c4b082cf10ee201c43184811d4a099c155906d0e4e)) (q (ReplayFast.packedGroup 6 0x44963d887cca2470b6c1b651219d862eec2b78eb2908b21144a2511d8b86447288fc4e11f9944761d39078a1ef43dc42547b38f6a1ecc2fc510b8a1a1ecc39d427d84fa2b545d8427da21609f2863c509218d446e2e087b707561fc288cc107096944562849114a22f04140ef51158b5e148a889c5090a45147e1f4851ea2233e941dd8f8c976b112c24d492d8a12147a47cc8fb11f109f675e877b125a1e542e08379177e1edc3e682790fd216cc33e871104f924b675e85590ad215ac5da8379125a2efa887c8491081443684381a4976b2eec5dc8bb3101616dc2cd85050b662ed40b784d307b6145c85385c4a2171fcc40551098b820ec404fc6df0fdd027604e800f013d22463318890a20f1b942fc51058e9a1d74881c6e50dd617e2880c74f0ebe17e287fc2ab06d143f636f87e8a1f30b941b446d985ca0db2369c6d30db217e2874c5bb21d143de4a388f09b2b16ec6ca50ef832a0762874c5c911e2251c6cac84b128a3652871c1b701f6075a73dc55f0a0a39ea86fc8f911f622c2752c59b1d49436e2b586690f3943663d190731d86435e47890cf928e251274fc55b0b4e141474f4ebd9d7a2ee4282873d1776166c2ad8e9f82de3a7a866c5b30d561f3a864c3751759430e3bf819521830b941a250a98b761dcc1c187da9d4b05c4752506d8372170c83c836d031e065417b4ec591e241ca761c5bb0ee60e1c3ed4ec184663afe14885f89d7b1d645df876106f62eb275ac3a3032a41e2759c5630b9124fe4a0893e9d5b1afc06486931dbd232621288df12822322470c93711c13aa62d38ea58a0a156c74fc519214e41ca73dc519034a365e46f8941108136560e485370fb5364e1d487ea95ab1edc3bd85c10fee0e4c3f548a391be250442648918ef6170432c85f90f6a1b4c3f4486b8a121d7434385f88eaf1d2c3ab85f890c723ec42948499282212242dc84b108b251c456480b86f22efa404c5b1219120163bd87e78ec21e7e2b4879883ff00fc0ff46838b5e0fa42904645810e218c49c881c8c87191432185568baf1edc3c387ea801707d4322800a86bf01240704071851217e2002ceb500e23af475683b712c2038c75980051d3e0c9c128880b10b224f4448835c866723ec422427d8c221af2038c27d000a01c474f427d81c63acc0028e9f03d60ccc75282a7056a0acc7548ec51cf624c4437893510b609f2199c0e31d66001474f82ff06663aa40028e9f1016173442b8e7b12720ae4402433381c63acc1578ec50c620ccc431893910ae038c75980051d3e09f617f880a84f70b3c878885881c7001474f8ead04f63aa41af88571272218c75a80e31d7a0944404827b1d520aac0028e9f1d5a09ec754835f10b224f443c8eb501c63af41dc825105a21bcc182885b126a22741be87bd1d8a41b437e86831d8218443f3427b9d6a3ab40028e9f04a207ac13e835f10ae24e4435879f04f63a9405585d684fb001474f81eb1d8a19ec13e886f126a216c1afceb5000a3a7c7568251060a202a071ceb5000a3a7c756825103d60d7c75483051016215c49c886b11463ad40028e9f1d5a09441828ea91016215c49c81eb056a1e7c75240df81be004407149619d6a00141828e9e926319ec13f480b800a3a7c0f5880a8b9b017c0f58931044a17342e981fd120609fa498c1eb10c6219449c893d10ae21b40fe85cf04fd202e0fe880703f61824763880b1d85227e48d889e925b1eac3e6427f815609fa48cc77f121f15ac337879a920742fc42b48bd91de22f2451c92d04f9226e0b1804902f1226631c85f88d2b1bd434a4881881a00aa43fc3cd0a260f92423c1eb015609ec437893510b6080a40cc0ab0f2d205e33d9066901718640028e9f005a00fc01d80371d7e3a0473b83d30a3a211a403c1eb0c1a0c340fe48059d8a18c433d88188fcf0a1435d479f90d6218c13e827b0ba6001c112479783d609ea0adc5670aad01c675682511d69002e03882388013014485440059d5a056c11d80051d5207bc00482671d6a3b0400583bb21ae21ac403887705a20b3c37e87031d8a3b0c14c8e77023e175e15b8e7a80170014754800b0cee3b0c30e867b1d8a19cc2eb85cf1d6a436475683bb21d21aec76487bd0f8e0df476388a30e8a205c49843318f2e15043cf432990f6088e49a890e8017056c005820d1d5a002475a83bb04ce3b040028ea903de08ec86c827d10d6201c43b889905a20df437986fd0e061ef47628ec30cfa1aea0cfc1bd037600aa005cead1d6a0eec00290d9182a002c05bc38f06d1002e756815b00123ad41dd82671d82001475481ef0476436413e822710d6436c4038ec710ee226448585ff05a20df437e87031d8a3b0c30e867d15a900260028ea51d5207bc0ad823b21b23ad40cf80091d660ca41118865101621b4440892b0bae09f2004c15b04763ad475280091d7a0cb486c8ead0772001475481ef033e088c44d886280133ad475683bb0662067c00480051d4a3aa40ad823b21b23ab43f3820b06220c4c740800b1d8619dc40c8807016d1f9e1c78c14801736640f9815b04ea185c00586370cfa1c4419886bb0fce1af42d988050ffa1f323f3c5930f5a1f9c2fc86f107aa0ae425a48058662056c13a800b0c2e19f486c863703e630544ef863385da17e2005c331033e056c75a8009000a3a94754823b21b2) (ReplayFast.packedGroup 6 0x30dc8c9c381230946461c29184a31f0d3c8c6c2c9077941c60f9831a9013148c0d685bd0f6209f44ef8c4113b616840c385631d66461447888f506fe251c49b884b108641c44048c2706b21dfc60a875b03520b940dd81bd068a0c6c18e819722ba462e027817aa0e316f48bd9071188e0dfc40845d78b821fcc2eb51898b6616c461d83db187d461e26c84df099a30ec61c9099187945ce18d91730639221e4438813801a23bc40951858b4206b489dc5bd2275460e0c381a4a30308f47c5517f86ea30828becacf019230aa8bdc5bd070e41c28bcc5c10bad45de28281670a3145d661d80df0192136c76d5173809e0862471c8fb11c520d645a883491ab251c46a49238f621d6c3e641a98f621b620d0c1a90a5a0682445c5091115147e284851e8d0714243414921924624828b8c5430aaa1e628b7c5b30d561f228b6c77d0cb21e528b2c18b225d148e29191638f620ea44084f8d8f620eac408c5c10fe61dec3f54809834a069c0b3816d02de021460a8c3f187214242d887651021148e4048b570a4622261d1819522d9148e623827d18de0d6c2d085b7186e062c44483a722da150c2a4912f02ce05bc2918c6891131cf43ad8759184a31a40b68e7a901309f48b2888916a220245a281e506b60e847c582c916a61fec1db8fba901316ec1a7818b225e0dd40b3816f168620245a7488b8eb2148a444c3a711121ec40dc916906dd22263d881b9074e0db416d827d22c630c41a783830ee6062c19a88891116251c49b88ad129645b48b781e915b60b1c7c6516f832615542a18c310ee60e0c13e834f03f216ec08283bd0fbe0b241ba86c5058631ac60f82390ff61d6c31e8794a2c709f41ad87b103720db416d85bb22da060c8b183830ee60cd4444894711e243228b6c1b920f3170c83c913fa27e077a8b1c54303061524897816702da05bc6099163185d45ae2af8bb6a2cb1ec413e8b47037245941d3836d06a60d6461382e5182945960dc87b1074e0dbc8b291698efe456c0ca916785520d228b2c1b904fa31042e185a10b76309c0c5856322ca07a456881db00fe045c0d38c3d1086133c49b88f50b894596613818b0b8616ec08281df0a861524897816702da05bc60a8c3f22c71d6c29148098eb620228b0c7fb2199422e1d281b92116456a842c5bb2109457e3aa87670bf145760bb81750055456e2e181950372077a8acc0c9038545563ff83c2a1e311542cc4bad8d1e1f421a1c5b70b3e1e8c5d64341868215541a15085a10a0722436c86d21e20b3a8a9c5850b0e0db22ebc3a50bad216e0e4885b077943be2c3858121dd452e1d290c0a26b1ffc1e45127928e222286fc40111cb251c4728538a1131e043c285f89dbf437c1de4ebd8afa3b0a75ac2ff1ecd22ce45a88b29783253446cc92311b12efe34980c908ed2ef604081a697771d945dcc5b10f992ede0b781a4976716f41c39126975f032476f4bad8fb6435c2e44b33a112446a560c5c3075641e24d9d0ad136526de172831c936b14342cc49b387420db41b789b185e23afa405c4e10c9b0204002464b89e212e213ecbbb1d6a202c13e8bc10b763af44d989b70b4245543fe83bf1d662efc47887a3128e25143258b331d862ebc3bf837b175a0b941a28369063a0c6c0c88197051e013c015464b8b4209f45e085bb22aa3acc47a89371086232c479894111be23c44a3894510161ff45df87a310022ef42b18eb5076626c44da81e115822edc2b4856b22a62ee45d9850502de0204326864b0a3206a40d187430e7e14dc0c587d906ba1b1c44a85db123624125dbc5c30b4209f45e085bb22aa3acc4788947128a235440587fd177e1e8c4008bbd1d6a0efc0dc8bb70aaa1dac0ef87d90d9644d25dbcebd0f36170c13e8bc103722edc0ca834903be452c154858f06dd2ede2e185bb13662ebc3b987d90d8a1b2c5db811703be0b0c0c9863d0471455613e8bc10b76455459990c9030e06b4405827d178216ec4788947109607248abc37f078545568a6880aa2a73ad440581e11582158c2b4856b17722ecc0b7808109c24546211914f8a6a068a8a6c39107853ad65dd8eb51666061c0d6880b04fa2f042dd85a11d6623c44a3884b039245261bf83c0a28f02040d14eb59776170c405827d178216ec2d08eb311e2251c4a2914710021ff45de8bbf0f46452475a8baea29703942e1827d178216ec2ab83ff020a045c5608bb709ca1b2c25651498b8616ec3b987db0fb20dfc3658bb70372045c0ed514790160f161cd83c4a28b1a743d787c890a7170c4295143836a00aa893c7a3224e41c28a0c56109c2171a5d8c54d0aaa214e1c8907890172ec44298baf06a2062c405827d178216ec75e8bbb225e059c0b78bb91013142440445238b62148a864c5a11d65214e42981e50efe2ec40ca83a3068a0b94864513f820a07a289ec5c3074606e4856834903be0aa41b751218b0e3e962cb87d090a72ec413e8bc10b7644f45d7838306a23e941d38b3320ea212c429894711f623c44a79120a27b2ec413e8bc10b762eec2d0913916660e140d6913b9d66061c47e81c910ab22d442a51398b863ad288bc5c3032a06e41d19116a26f3ecc1dd8f9aa26b045c5db51338b2e1f32898c937111544be2d085631d660694896c8f5225724dc42151298efa1de42fc4d95928e3652893d0831d85))) (q (q (ReplayFast.packedGroup 6 0x309a35dc5af07d2147c24b84950c32115c35d4907988631040f2890723360012483cc430a4631142d685170ad209f462081e52336432447988f71156248448286490f1e147c61d86bf0d2646cc8204905888647741ec83e923b1240684d909c91ff16e45da486b8e9a21aa448c7f5112123ee2dc91de91df16dc89748ed8b8642aa468c5b72149192e2df864a84ff16dc8a041ff8c1e07fa0f6c1ed04fd093e12790b283df07bc86a48b583de439a0e5c5bd039508860f682208b9716dc2e542df83e20b7a171c1f105c50b760f882dc844b07b4112428383de0a0a1f1c3cd07c50f961e683e487cf0f341f341fd83d607f2101c1eb040512a62dc84a88a33141428c45158a0a14523edc5bb0fb5071e2de81c6839b16f40e647dd8b761f723ecc5bb0fb11f862dd87e0895b16e425644a78b72129a255c5b9095508060f5820083f707ac0fd415d916a0572460c8fb1181203649a880c903f24d440f4893926a224a3d4c93d0f51231e49e88c68d3724f434d4859927a216229cc9370a7120e649b8838918b2504462481592822052455c94111a115fe4a3857e906f251c41b483b915620ea475c8ab123923a64558910917f22ac45f48c391de230a418c8ef106120864778820912b246c44a48e79272239a229c93908a5101e49c8406890324e424048a592722292415c93910551ea649d87a88eef24cc3bb4735924e1cd22edc9050bb5239e47f85da919f241c2ed48c79202176a2bfc8eb0afd2316476857e8a73239c29c48c191d214e2229c8cf08a5101e460840691872314203483d9186101a41dc8c7080d057641e815c907320ec0ae4837906e057240ac83902b9003640a800c901b203400651ef831a07262de81c8a13f158c2e3c5b70b8d147e2b385af0a3d1f7e2dd87de926307bc498508f8b82423a39dc5bf213d08760f9821c843707cc10d43f787a60fda1fdc3d307f51436286873a842f07cc10b421983e6086211cc1f50471149e28485268a43142429045258a12149222fc3d708bd0fe61e983f8896b16fc25a441387aa104a25bc5bf096d12ce2df84b2897316fc25c44bb8b7e12ea3f8c5c10fe11fa62e087e88fdb17043f642f783f20bda832c1f920c907762e181dc83af170c0eb41d98b8607620edc5c303b51fae2e087ea8fdf17043f7515b8746456a408c7ab1021442e3c0910aa0ff170c83f51dba3b6310a8f6c64904b6110c85e8f68a3d715ac334879a83bf170c0ef409f8b820dfc04f51e986fe46ba8f3c6bf0d263eb28f2c40b0aad3b266218c451d9213d4765cc3b0d7e1a4c76551e389b247863499058a3bf071c2bd84a8a3af477461e8447088a13d41ec91d71875477620484ef088d476e2669187021230f28cdc4cd2336461a8eccc3b187a475e349844d08e147560c585c58ac616dc0d3912d0b89474e2b587fb23a319a43ca51cf8fe61f328e6c041012946c625e84f309da46c461d51cb89ea11028e4c5bf0812155a8b2c73d0f3544f632484249b2717043bd8d92a1c7170c8715107885e155a775c353031639ea759d1c31889237e62185231dd609f228bd13d0ad630fc2828523188a16b44ed89df04fa31042db855b02de145c334865f0cca3acc479894111be146439e8743215a30544218c270efe0b943cc88030b820e9488591070fe1210e2db835322c9145e0b7855b0b6e15ac28285ad1d6623cc47a8941126e237c42185190a2e1cf41ec879b0aa21dfc2228c2700ea0d4c0d0513d987e14142918c450b5a09f461c855d227a15042a18c4102de02142db8eb311e623d44a0893711be210c28c81a103461d0c1a98187182a309c5a391c78746430289ed13d187d47160d68bb291a723ec46951c386f630528a8c73d066144f661c855d0a4631142d6827d188205bc042913d1886193c2e484df22a144f613e808502de16dc2ae85050a4631142d689db13be3acc47988f5128224dc46f88430a3206840d1873d06a6060c0c38c27168e1dfc3cd86590cc644f28e0c6c50f861c228dfc6170ce146f63bd87f5237522463cc879d0e9e22428ddc5c11b271edc6c950c98b6e4322775cad105963baa8dcc0fb01fe00aa8dbc183030e2b045a351b585ca454a775cad11886311461d86bf01be1a4c0648eeaa367097438745c98b6e17228d8d0a1187946be2de8187039146b6263884a97731d645dc4845908a0ef28d5c7af0f5a17e2465c937119546a689681a0a34f17e43ab87790f29469635391a4a27f15940d350ef875a06542e18587227e43ba899c5872265469634e85f8928b251c2dd89450fb5220e49a8882a3470d6460a515191ea24dc465884322a146862b1808509be108c1ff85350aae068c284816f187d43f63fd87ab0b821dec87e519f8eb61e62874d0e90a5a14ac842519d8eb60cc28bad17515a12ed638484a70d1e2ed288cc5c3081213bc88c519b820e30f28cac0c108ed463606a802aa2b3141428b4bb782de39ea42dc5bd10b5212e2008422901316ac8ac45238a461ec413e8809232a0d6c0c3919b1096251c456883f176e157c631875917721fcc3fd8c6f18d60e148c6519b835a16f483a81c918620e142eb8c6e976f2edc0d28c632333059c445c5691115465613e852310120dd42de91950bae4644612875b05ca0d6c0c3831d02ce44ba8cac52310121ec48c891951022465e1bf9184a32b) (ReplayFast.packedGroup 6 0x4140a848df8cde110a1fbcc3f00ce0f648ac8171182a237c13b866f0c2a0fda46fc20d041610a2360c5691235145e8658276885b1dfc3cd40678a2e15a40338ad10d8210b425e8c4109c245d427284cf18720fa46218c3d0cd2102421f442d8d8209f40338ad100fe148c62285ad0a2e14242b4891111be10b461c809d127230ec06f80c91ce924e62b285af09d2310461e909f080223d4465912b08420f644a3442d95a201fc33484f3188230ec06f909f1d96032447e8c271cea3b746d488350efe10b409b8ec90aad237e360827d00ce2b4403f8523188a16b428b8c4311be0b2c745809d12762ed2488c6c104fa019c568807f0a4631142d685171d1e310404e909f22ea44b45da46c180ce07a235dc78f087d019e2918c450b5a145c2b4827d0d7630e4042856500ce12f448884f1187a3104200909f1d9623d461388cb0efe108c324879d04fa145c35d8c39010a019c25e8523188a16b44888c41213e23d4895856509e230f420088cb08420f644a3842309ee30ec22688f11d96309c2dc86c10fea311c3d190ef168e06b40c3857f0b8a097c6f5491198821b04291827d0a2e31142d686bb1872021403385651886193c49c83d9127a1afc61d86931f9e3a4c6fe84bd0a1215a47658c271fb21dfc852878f0136010c29240678d7630e42918c450a2e15a4620891109a630ec2d78067128224b2033c6c10a2e310435d8c391222131c61e84d31876115413e8085217a0fd40338ef6a13744b486440678136018403384b49def3a1474682511d1524463608517188209f435d8c39010a148c62285ad0a1215a46fb8e8f1d96309c3bf90a50136010c023909b1e551b0635d8c390aca09f40428523188a16b428b86c1097a24442788c3d18820794200909f11ea232c895842107b2251c76590ef184d3b2e1a991d492231b040a586bb1872159413e80850a4631142d685171886193c488893907b23b2c49ec4bd0b5e251c49dcc41225623d484f4939897a109446588f5123b171c620491184fa310c32784bd0aca02142918c450b5a145c2b48c4103ca200c84f85c30ef623d4465912b0846468429a89108d8309f435d8c39010a145c2918c45123a1b0462081e5098e134c61e8c3b020e16bc22a84b7096a1b1436e8411188e1e8c86488f111ea433c895893d07ea251a360c91d0d7630e42b2827d010a148c62285ad0a2e24e409f81451276310484f88f5119644ac3608649084610941ff840107b230f44a3858309691b0661c8565010a1cb4395867d1dee251c2d786c10c320cc24a3c569125a251c2904ef798720f64023861b08420fe41ff840108fe12d461e493b8aca09f40428523188a16b428b85690fea311c62081e50f46427c47888f5219e232c8958ef7084610841ec893b04be06840b3909b82da1494821c76118293bde1ff853308021f6461e86c5097124e60428004923b1aec61c8c43123a1aec13e8c39010a410c0a2813f1dee31040f289391dfd3bde35d827d1872021482185170ad2148c77b878f213642ce04d8043008e149284dc78d0a1215a403180670aae17044014ef784fa1aec61c8c430c9e021482181451dee04fc84d8c40a157010c0238520a14b065c84ec0670aad426e13e893903c9410e61c8c43000a247626f8c40920f0fcc49646bb8a4631142d685170a1215a413e89070d7612f427c84f5188630ec35f8c410d26427c6fe8fd911ee200c490877b123a01d4216843b1f2a155c7e78ec984be060c2e2491d84fa3a4c48e86490e1e09747d6491d9d2609f47e782631f591aee48385170ad21aec334891d00ea310413e90c911ea44ac5da8c3b1d92130461e8409087e42f4774cee920863dac1288faaa087095412f8f669dd33e4c7b182591f153b2648e808f00ea09f47e28f9104aa097c7b481a1043242f43108934976b15a4341851f128f059c3b091a303412476620827d088647741f48c3d1876130474791ed1f891aee28b8c410a4631142d6827d1886432447988f511ee22ac8958921128e1aec48e8fcc8d77310c26c9187187604e435d491d9886311448e8c3b0d7e1a4c7e3491d80ea15a42d78683123a059c7e281a104be3e424a3cc410ad22ed44a38fcc976b13642668c3b187a0fa42048440928f15a413e8e8f120a47b43c78fa90a3e097461d86930e1d241e2918c450b5a09f448384bd028613e427784f5188630f461d8c4103ca1134349909f11e622ac49c8476926b059c29249078a2e15a429189db13be241c49a86690e561cb433e89470d820fa428f843f0e9a102c2fc49478c32186c3ca8551087d25063b091c2926b145c48381e51882148c6228c43126a466c0a286bb18761afc8f049359886241c291827d188207948cd8ec9205e097482149078a4631142d685170ad209f448387f50cd231040f28c4721921e8c47888f311aa433c455893f123604fc0a2808b011e24d461d893d0d8a1c9c71f868f187a113449c84c108ed24f64ed89df0fba1f641bf877311da0654613493b9dd224e60e08843126f456c613493587d2147c24b89338e7a1a3c3e2491b888e110c8ee83ff07b20fa461e8c3b089a130423884a70d1e1b143934907920e01d409f808b011e246a493c191005524762b4878f086e24b248dcc430a4631142d6827d13b6277c62081e51006466c1d888ed030624460ca85c506a6)) (q (ReplayFast.packedGroup 6 0x30543b085171872106428d8fbd083a105c7e288e50cd6466a20cc5690ec2145c61c8df5125a0f6420c88e5083e1dac324879a883330e43b08569083243547e2866712214706033831f21ce06740b38e8f012630e40469189187e31042b1823b0ad2222c622859f0b8e23d44658deb02da16bc60a8c3b0ec214941ec90cb07f210842128f690bf6186c20181fd1f8e218434988e90ca14626620918902de166c2b1831f0b8e23d489591b38346468e0c58187184e44e45a3518982de31042cd85050ac616dc873831f00ce276c4ef80750336171c47888f3216a195c28c91590e7a0f6446f8c39082e10744728fc50cc2199c3359187168e466c8c491ab23421dcc8e78c46a34344e4613519b9f9a200c89c83ab184e0cbc7da5187835a23440e380c101ca053a8a0c44d095143be2bd84a8a0c7180c83150a78b8e429c28c50e7863e3ea286ec0e50951412e2938fa5a1960c8a5dac5ab02de45ac1ed8bb49e9b204c46744278ace13e42928c43084e475a461c8c3119d23fe1bf88fe9ddb18541fc4ec99b2e068a759c227069108b611690dc9c9f02cc0704bad8d261c2249ec22704e924760d3912b11ea172a29dd0b511e2172a1fbc7ab0fd10fce22684a6863f310418f814b02860fcc1fb85a10ac624140f288f311ea22ac465912b123614ec0d1491b8ad2019c0b3816d1bd630542d78761187614941ec847b1872432c212864904ed11ee27c847a920b168484f431f863e310247fc2270d830b941a0431f923a0fcc2b1909f03ca23d4895893d07ee247484f88f51196158c1f9856900ce059c0b68deb182a160c2d787610a4a0f6428b8c392196108418f83ff0802038c61e813f0969145e049866f11fe111a1f9c3f3188111f62b48331125a444c333912e87e70fdc36081490a2e050c03a856900ce16842b1909f03ca23d489583f30a760694482866b09f209dc23e8c150ec20834488879b0b0e16c42aa876b0ef631140ef8c4706fe0d0a482c5630b42427c47a912b11e614ec0d28c3b115615a4033890108f613ec77b86490cce246c44585b11209246e2d0909f1876310c48088f7124215a462286930e12456c3628c27069a30544888583097615448738798922324b4889817707f111ee4ed89df09de19bc61e844d08f524063b087591d6511ee2b4879b066215443bd877d088a200c1ec83ef0b6211c48d58bac87e70fdc36081490a2e158c2d0909f11ea44ac46581e50b86050c2b4850913b6277c2d784f509d613dc61c8c3d0802456c613818b034a11f460a8761125a0f6424183f308f6107c324879b066215542a8877b12023e94401451780ea15a4033816702da06746f5888b182a16bc3b08525122219ac27c8516922330ec6228c430d7e1a4c0e08eec8d8331042b186c0920b44bc49646c192220fdc48e80750ad2019c84f88f111e62354455891b120a19ac360819b0316309c3bf8f4d04ee1e6c02787610eba0872360c067120a19ac1fb891103ca247484f88f111aa23cc455891b11ea44ac03a81a504ee1b0461c90cb1c9e105c20c904a9c9f247484f88f10b6e15a423e8c150ec224b43cd85250b621dac3bf877b0622393a482c3f71222247484f88f111aa23cc455891b00ea15a40338c4321de066c0c58c270efe3d3476489050eb216c4496879b0c2a44be02883f8a1df0fdc488891d213e23c446a88f31156246c47a912b034a019c1fb8075123a427c47988ab1886241461c891103ca30ec87783ff082e100461e8107096a054422580c108e543be03383f7123a427c47988ab1886241461c88f7124223d446581e5187615a423e8c150ec23bdc324841f07b224b42d88c450d7e1a4c38490590d8a1e34873d11b10053bde2b4827706621e6c865877b125a16c440149058ad219bc22389050aa231143ac879a9237247403a856900ce059c0b6819d111630543b085251d9219ac13b891b21953b266228c3b18861afc349904092230fdc48e807500ce3b2461c8565122124762d08c409223310403a81e5123a019c1fb81e5213e23d489588cb11e216bc6f58569034a11f460a8761125a0f64488447d869a11f2727cc47188a23946138343064e393a488cec91872435420f86490b5e15a477b8911125a03543b0875d043a09da86ac3ff080230f40838f5188aa12d277bc3f307ea16dc7648c390ad2107c32489110182234413b8577043a23943b0876b0f353b261f488de9bd715a40b3816d2086444a5dacd9722b1223e240888e87ef0fdc6204947844e0d021fbc3f7187e05bc2d3855f213e079447a912b127b068c48ec18b08fb445c61343f7987e169c2af807508fa247461d8c3f02de169c2af806711e6195c8ac851907ee0f6c39e8c39127315ac3378937888a23fe2a8879a88fb30fc0b785a70abe24e40a1814909ea13ac27b8c4103ca30e461e8c43213e1004479865722b2107423e853b831624da23ec16f0b4e157c84f88f30cae146439e915907b223dc49088f111aa16dc28288e50ed624ec62285b308fa311c36588fe88fb16cc2e187f310221eac3cc81d30f9214ec23e859892771dac8ad8c270ee6311c8e0911a9273310403a8c3f02de169c2af850500ce16dc84f81e511e223cc47a8657225645641ec88df1872105c49c80d50276456c613818b22d623941978773188e0eac83f817b1ea124e603a81e51223) (q (ReplayFast.packedGroup 6 0x2414479865722b20f6428c873d11ea44ac033823b13ba27642d28c390102068c0d0818b030a0624184888f06b90eb6620856302de168418f8ad11886139448288f30cae45641ec85190e7a23d489591890b4a30e404081a30306062c0c383ad184d16960338939123201d4613818b034514560b78c410b42158c62291b7187a24144798657240e146460a866d03722d1c28a85a48cdb0c7c568866d187202042d28897168d19b639e80670cd646242b592110cda2d1a8dbc16f188216842b1831f15a246240338c4309ca241447988f50cae232c89585190e7a483461c80810346453c8db8649100647ea1d6c3ad168d23261ed85a3119245628c3c8cb2256461a904c6c50fb144f639e8518a23301341fc4ef78e724192460c5bb03161dcc460894f0fb130f625e831f15a2138426d84cf187230ec61e840908aa311e37084b29783129c5e087d891ff42ac13b48df9882171c47a920b119644f244bd18900ce1cf433592090cdb310488c879b06fe15540ec45a5830e0be437985a500ce08ec39e8741242230e433583310fea310462385c70b8a436447a835d184e232c895889711fe453c47483430ee2194228ac5a5063e2b440408c392422019c18f8ad1010230e433680750ad631042e388f111e6235432b851511be0f6427684f3088a30f461d80ef1ded4846033866d0e7a15ac48c879b1882309c3bd90d9188d0eb61d681d89d933b2428c520f91961082904c5432411453e21284230a26453a906c56b0cde482e198879b0ef6200a904c3a703b1481e2d281710e861462902c7591259480e2c9849aa40308bc3c48646a3ff159c3ae83ef125947f6337866707f147ee2af88e122a214628fcc061012d47de00d8178a3eb1d843cc51f38ef647c61d887eb8f6e1faa8f6c8d910a1479e1bf87dca2ef1cf48bb51e18f461f628efc649088911ce2d588491156070c2bd84729d670eb475951dba0fa1f428ecc78305d214328ebc5790fb14756147836ea39f02448e3c3f10881470e85a90cf1d7b3af48bd51c18372077a8d1c02102f146863bf8195238d1b0e361895093b70e1c4ed8ec2a3130c7c0f451878ad2222c3ac8167125a068c1ec8535084112c634384b108bd45b620484b4a2bf45b48d587cc9def0ffc2048ef6a2330cc43cd87f50ed60d0c62350e7880212a286ac651118e243246fc56b11be111c1ec855122ca145277bd1411879277e22b8598924f065c49349db929e218c0e646dd821212da18fc31f097a019c62086dd1876134c2608c39187a024c4ed810902a9276e18f8c410dba30ec2698c39097a019c0498ef70cda110c2608c3d03ca4464083845d02a2013407046dd9dee310418f84bd21ce30e42638c3d08aa462486a80750dba311435585b3093204e48c346dd8b4211542b189db13be1b742e4816702de05b44788c3f182a42d48d084b5096e14fc20786d522be44528d0c0e5020e2d1c8cdc187035a071a86ac5a10ac605540728107168e061c86a5189863e31048738c39098e30f422a8ef7097a079408391878dc212da873c0671dee310418f84bd012619b422183d907d230fc2cd856320e623cc32b90e382de456286ec5a121ab17240d6908791e242d40e34ef79882476c18f46dd8b3e158c36e80e5020e2d1c0c381ad0346421c0e3493b812624ea36ec4b70d8a1b7462387a30b9223c447a90cf22561f6429b81a2927715ac33791dc920305bc61f85af1bd5145e32b847d91e6172223dd1590cae23cc2e34427831e00aa20cc7a30fb50c7e620856308320c7c03389db13be145c48288f52256109c03a8089011a05040d18183030e2d1c871914303ad109e18f91a31882145c49d8c3f0b42158c20c890511ea44ac47988ab11e2235418f8067034a43545a390e71876109c23d89010ad2437462285b1125a11f402883f90ff6199c77b50dd987230ec0dc91870cd613c43cd8c3d0aaa100422690dd03ad461e0dc87bd1876310c27d86bf0d26041c7ec81db0756200a23dcc410b42240423d44278ad2106418f80672272309c1a68c150ec214947d2888b188a19bc21350e7920216bc2b4892d090a04140a650d5920a23c485a8563063e06b40e388d101ca3e7e060814c9beb1a4c385493b8ac6241447a912b063e46cc48288f30cae158c2d0915900ce146439e83d9127230e418f841d2346019c2b18419120a23cc32b85a10a321cf48ac83d9127230e41ed8c3b09d630f420084f70a0a23dc49088f111aa42d42db831f11ca37d45a3893b188e1dcc8d0493b987a1004621893b1f1a311249dc76b1276039488d86c5095937d60d68df5018223426fac8fb01ca053228bc06702ce05bc0b68c3f182a15a46f587610b5e149428b80931f49246e05f802a8a2f05bc61f8c41120a23d446588f31156168428b819d0ac6246c20c451782ce158c20c831f00ce24140b7816d11ea30fc60a88cb0ad2222c6f587610b5e149428b83d90cd613e42788c39219630f413b840100ea108228bcc3b1886479c6224419a3820c7c6208563120a23d489591b318820c7c8739189187e4704795890511ea232c47890b50ad2158c2db806700ea066c8c38b470a2e16c43ac892d08323f2c0288c1502f20bf40b18f9e8a2f0c7c62085632382439c8c48c3f1e56066c48288f1216a01d48c38b4711ea232c2b48df50b6e019c89c8c27069a) (ReplayFast.packedGroup 6 0x23943ec83ff0d8a1b2c62d81170972077c25d85430aaa11543cd866f0a05176e3b987a3031627c44f681a51cf620fc39f8741224e433c3ec86c50d921b1c36585db18b6221408b82e3066e231e10f82c2914f05bc2d38067219223cc47a86572256146439e9253114e30d456f818b108623bc0d1827d0102237c62648a780ce2b542d3816f219223cc32b85190e7e456430583cd109223c486785b70a0a229c0e180390f861efc2bf80a708ce231c4ea8acf186e49f429b818503121f6440986c90d8e233a463c16f0b4e4324479865722b200e428c860b079a1cf447b892111ea44ac47885b70a0a062c42188ef034609f446f8ad309ca04a4040870b189e27841f186c90d8e239c45b48a78b4e05bc86488f30cae146439f91590c160f3447890cf0afa305c4ea8acf186e49f429b83430fb21b2436388c7114e0e2293ec5a702de432447986570a321cf447a912b11de068c03f808104fa237c6144c17836206bc2be816f0b4e4324479865722b20f3428c873d11ea44ac47890cf0b6e14140c5884311de068c13e803511be2b4c0408077189e278400687730fb2239436486cb10752b4e5708c1715a5494e2d3816f219223cc32b85190e7a456447a912b11e216dc282811b03c248a45a288ef0346210c13e8ad511be2d5c5a48c178ee6105c47249e980ce305c6338c63230a432447890b5219e0dec60e925306fe27a44f58ec0a4a7071456a923e982f07140f1922700ce494c916925300ce0efc3fb8067182e27cc4f78c6d06f6307c760c2e524960d041b4875f0e9e3b0260bc325030e05bc2d38505023606b42de8067219223bc47888f311ea42d442486572256071c0e1851922b2068c07280c10072028c184873d00ea05449258c2518461e8c2bf84671832032c27a8827182e49ee449808506b9492e3bf924b05ca1e6c1a0831d0636013c30b82670431494e033927b15aa494c93c8c3122af455c8c250a3a146432293dc18702de169c282811b035a16f403387f724a649e46188c35219223bc3d188f111e623d42bf90b51092195c89581c7038645640d180e501460304017846700ea054461580cb09ea209c6148893010a0dec1ae5279835a2ecc1c39277a30a31b2929c18702de169c28285bd038a31bc61b9185219223bc421832f11e223cc47a827d11ca195c895851922b2068c39e841711be494a93ac63322e549ce89581a2a4e30e548aa526f869a0692936d1c311e149ae1eb8598a4d323a400643938ff20e4c36f908ea4cf2004916526591fa20d409a52639002496a86dc80121b549862cd85c6a4bf43dc839525da1061f7a92dc38f078549661a68c1ea4af1ff4916439f8fee0e7c1e152558c921c32929cb491852313486c8c4ea4a315540ef524f844e08b41a082ef00554936118802aa493089c924524b8a8615041c690c0a4930d6413e5247911a44c4431894b1d7906a60dc81a8a48b1d6c8c55243844e09f28c5c2e503520c7418d816123154906113826ea47f31a46178ebd169d48f6114826ca4770b943db836ca4731a242fc494181de250425552378af611da91ac29106dd48ce0778130a46303bc0e348df80ea067446f8938a45f23d489588f1224e062c0d281a702ce01d418e827505b6087c19b522d872a0f0a915c253204d48a60c58187159e07845a252278abe158c631522580fe3b2a911c6e90dc617e2910c61b07f1487e0d6917aa43b06b40e4521b8826155a873c0ef21cd234e469894ea43342d446a8b47968e071a90bd0a30b91485647c85c8a42703bc78552118f6e1fc2259c4090965483633688f2a41715e423b520391f2427a8fdc44d0afd46de3bc850ca3671aac27b872ca36310041f951898b36156c26983db08f5461e33583308a2f145c28c517583be410e085811100553ab690187d091231dec4484deb8d8a4782325c6e10c9501ce1148072988b43dc2e34c438fe61eac620c77b0fd130fe178850c987b03247794c3b8ee6106261cc6670bf1309e3118428982b236447b4b478a6a12a2568c4c107e5277627a844102a20fb4067802a93b31b2c25684ab0a6a25062bd81c69203102427f48df87b2456244bd0cf11aa1e8c36587d90a6612b228ac6eb0dca1d5a1d6c06504dd0c7e42481c280cf0eb461f831f0a2a019c3fd866b0e371d6419845a5a25a241218fcc45063e2b4462085150ac630f448288f5225646242d28c39010246cc18f8ad1188230e404083ad187e15a428a80670cd6241447e8835231224040b68deb187645d406f8c150b06032427e87611dc604c43cd871b01ca223e2a884ba8b4b0c7c5688c410a2a158c61e890511ea44ac47988ab075a30fc44b888f187619b41ec837b2086169244bc3ad187e15a428a8c410b42462418f8ad102ce24040b68c3b22ea3054064876123620f642924515875a30fc28a85b1063e2b446208c4309ca241447a88f30ac61d642b48deb125a0f643368c3b0a3e30e404091868cdb03242394515863e2b446208c4309ca311428a888f187202041d68c3f0b5e16842b185690cda237c1ec892c911f0eb461f851f0cdb0eb44a08c3e8a2b3114621831f15a2462461d80df1d590eb66208515075a05bc2d0831f2312019c3fd866b23f623d448284bd22ea1aac39643ad82de31042b1831f15a2310c27283ad0356234406380c30ac605bc2d0831f15a2))))) (q (q (q (ReplayFast.packedGroup 6 0x40fe820901f0e0640fa987cfd51f2e1c0c7e8530d924223da985c5b10b6610a2011c0150046036a30fc61b0c3e09e2984c01301b94c1e0c58ad2864305ec1905305802200840bd5303801e006c0bd53018c3a086297fc1f50472007c83d50a78ab6429a97ec83511f904de0648136a5f712ac97cc56d0b8d4bde2ce85c6a5eb167426c85c6a5e70134978c0af01b94bbe0278526a5db013c0298520a4db49b42e452eba17e419a974cc230d2630628f4d1e911e50c7e18f884ca5cf213406485ab063d4b962bc84a691a71134365847711a61f6296fc92d25be444a971c1b903c54b86889892d02c64b7e0288178a5bb16142c3836ea5b70a1414e525d870e497490f52d98192135c09852d78a021a0c27f52d58aa6064c25a845d005512e625c84b70aa616540ef46838ace1a0a778c0c91de14b4e024804d0a4146e695c91b8a5a346ac3e74ef786de3bdc1b451b9a372112695c81dd03b6064c22452cf81fa040401552cd811a022401552538096494a2d2c5a522d54a062709280a597158c2e452c98ca623a4430529b83c24a6a963c1b903b54b162c39094a587150c2a98444a4bf497c8f752c1830e2b4a081c411020612d295fc7ff21994af687b909ea5771dcc1a152b9836a063c0ec47438e863aa228bc59b0a2d4ade0c390c2a56b0a1415052b3830e23ba958c55b0b42213485a88490cae23c40e1915908da171a957c6b70f9d22fe06388bea55b062c86144af895e13fa955c18b11dd4aa602080dca54f1304952c44d09554a8e14283688fdb164c3f652a18d961f7a94fc1bb05ed1ce639c82f6884f064c213529d820a076a886c16f0abe06b4886529b873604140ee529986f62e7a94bc16d1e69437e2dc90dea52b05bc79a4bb78b4e062c5db5293835a46ba948c6ad04f14a3e08b81daa51b01d4220528b8bda1af2886c18d221a47ba3dac7b50fe14a26310821c93e327c40d252878d5a0a72942c187221a46ba941c05108514a0604085c4887312943f0442b887210ac2ab527f8c7618e42ab527d8de20afa937c59b0a3147a64558476919f184c46751b5a36a47a292cc773128b25142e351b5860646d2929c61d05320872925c18b034947a68f48fa0a47f33cc91f8b9ea48732f41c38c7ca47f0e1c6bb522987b64562913c0ab07f947a617f8f6ea36b0c347b25157871e424a89ec2850535436e1428370a1a3434443c4ec99d9a39e40948f069187139484f421580ce08544618ec924b5430e0b688ee9d9320046324e7b82da49ba62cc38d2369312e3bf90da928b25144784c1780fe06820c0c5b30d56124a0bec181002605f25dfc4db01922342569c16f11dd27c689588f520e527b660a84ac9187230c4f4d25b00cd27862b58669087d237e8f483c29187019c3fe8067244e085446183bf02de237a4eac4f702a1237e2d3880118d631c483988f306f6195c61085190e7a492a461d227042a019c46185bb02de169c282880118d630cc839884303161dcc47888f311ea09f447788e50cae44ac28c915903461cf420b88df1895230e40087f718e5229e03f9242914707244518518842b019c10a88a70ffa318c2d092270de6172447890b5219e2b549168c2f031648fc4618c1d02da0d3447748c38ffa1d6c46148bf8192030c006c3e3117e00324a1c4670afd238e05c802a919f184413c48a7842a489c03392570b4e229c4678c3102de062c471873d0eb6496473d48e38de61ff446148cf8b4e41cc4798657119e23760b78518919f1ff4379873d1187230c13c86110661230e3d881b9072244941b782790b661272453c7fd0b4e078c4538b51186205bc0c381ad118621344278657225645640d281a306a609f489e89ef13e609e419886110cc2237c8d58c490f9a0f6c2d98c52918745ec56a8c6e914f046c3fe85a720e623cc47a8657225622144bf8983168a05bc91488430a3223bc0d1827d0e7a237c1988b490cce19848c491ab101e2d2a442c7fd22ad20f622a8735822e12ea348c397218508564f48067042a319c6318b4f219207844788ad909ca1a4456a915b18d2039444b811718b11a466318ad9219223cc45588f1219e319c61784e50b5a2b540dc839118d21e8c3b987d90d8a1b2c62c811703be154c25d844b08aa2efc628421593d2489c03382150d222d4463683970efe06541a282e50d930dec60f46918efe019c0b785a7219223cc47a86572256146439e869103c20e5c0ca834506921b2456f873503420b949248c228e6b01fc040827d12323132364c067219223cc348865711e2481c3bf8397032a0d1456a915b05ca03945668c2509ca225c08b8c1a8d23169c0b786570a321cf45aa92071686176e1c6924a842b27a49138067114e2d446368c3103c22b6c0c589f113da05bc2d38505244e2b540dc839118de16ec3d1877306f620f410a88cf0e7a146476488dd11c2238c0408077219e23944a187db0fb21f1419386c90d8e1b2c34887351185085660f87a3031607844f78505244e069473d85db107e210439e8159102a221416d9173063a0c6c10a817a907b2b5463787a306f61dcc2dd83910372078456d818b13e227b40b785a70a0a06bc0d885db119e1cf428c8ec911ba01ec0408077219e239434d87d90d921b2c41e48cf86a609f456d818b0a0a221441f88dd0346020446f8c48910b1dcc2dd86f3219e) (ReplayFast.packedGroup 6 0x9c42578483024637341278dc2890719f49a385bf0b820b4c37986f10c4e120c12787071c3e122c6f3814909fd12be9a380750b7e152c29e88e905a61bcc25780d7027604f42238df71a764c7c5fd44af958a12ba474c11b025e0ae425786f30e2a0b441db8e58895f170c2df80af0232015c33e85c10de2189c1128e1f091612ba45ece2500b608942e99066903316fc2e18819015e01ac08c811b056e0acc16783b71cb5206645e88191ba122f62df85c10cfa190437886f30e2a0b4c091812f1b95174671993471c62093c70c82b5056e38ac6e283b702460b3a003c003100e36c46f482f9050a0a7414d80071c66367c2e886531ba217347128041117a39ac30181fd11d2215a45ec06504d2026421d8e63024e2b12329c5bf0b86194a003c5bf0b864d1c0038e311b3622f43298dcc917b4d1c2e68e21117a21dc474d0bf1031001e30181fd10ae216485f8879000e362c47488191b0523a647486f30e0e0014245813d095d23a616883b705723642003c60303fa216443c85bf0b8622f448180070ca702bc32940078c0607f442c8879000e23a416849038b7e122c38a814709fd001e30181fd10b221e400382d311d31c1c7178dcb0b9a387a45ec67d0b7e170415b86410de21bcc38a82d1000e0b4a02fc05f055636b202fc62b044a017c1588da48ba305146ff451d8de616fc2e0868905561bc415886270c6e120c3818dcf2692388a241ce2126923732001c2850005001e1dd8e53024e3722001c2f91b62201c2418acb1bd20a74001885710be43b485f88bd104214746c2860f007e174447480070836368424589029b43205c71740078b7e170c1f184611206001c08d8123025e372c057811900ae01ac9a28e1e800f0b4c04386ff000e38bc6ccc67b0505240e2df84fb1b421bcc08d82d291d301d42df854b0a7a1054220844509161c7c27f811b029204f404380591b8117466c2803f0c1e2b2c474841510c21742474c90307c6369c37f88e90916035c6cc4da7920616fc169811b1b42366426584e11ad21abc6a94da18b7e122c27e4d998b7e170c6cc49038b7e170c23088e905a6046c27e89031b3338bc6cc867b12620a0c6e580a11bf1240e2df84db098a135c6a048e98b7e170c37986ff09f638bc6cc867b12620a0c6e580a10ca704e46fc45d1902e362c718843b1c5e1bfc16883bb1c51147600182f9009a123c30d83f9082a194c430851c80070be40fd800303f9147630d804d091e0fe428e867b10ae42fc2e8465385f21054430851d0cf600cc329890303f514767188da70a39218630186fd0c524b240fe4653882a0be401981fb10be218441088e91b42180c37e86290ca536866d08e311b4f10c471786ff025e0b4a6d0c415009a0a0c0508007010e367608d80dc9b0b205c71645d1809a123c1fc90670a3b362c21b8e3080071834301860f0ba2173c2fd82f9005a0004001803300761474141886f110636146ee8e5f062a0b8c7264d85891e0fe46c280091cda41046d04d859b0a10dc6ef4acb83d621ec43b90bb217e07fc0fd81fd000200cc01d85fb0b9e180c306860915960a5c141851d9c5a376471a848f0a3a4a0a565cd9d1cd1120e4038db11bd20be415284830de62b2c43d90bb1b0307ec6c081fc95972b2c168448385f2369c0fe885f10b222f443c8acb0b7e0b4416786ff023636dc28084ff090610542308db5007e0f8a6d3c6030c1a36e46de878f1b7d36063068dbd0c0636e43078db5006600ec6c093191b4d201e6ed8db11bd20be46d78e3b1c8a0a74713880710ae43b485f8e491c8e0ad415c8e1b0b9a371a724c67b12620a0c6e3800705664d1470d4e459bb638ec6d78db105f20a5c722860903fa215c87682ad054e0abc6e38e1b1c8e017c9a24de1877e392a6edc58d0b160dfc849480783d6152c2a6854f0a7a07fc0fd88071c7a00ec724848f0012376a6cecd9d1bc239bc72e93198a3a4c629a4c05f04494bae9758856a68f18dc2df85c10cfa1c4437853458c6208926d8d3371b614d0e35285f89b6337a46d85341815e04626d8c5c303ca378a565c3bb1b612b1e0d685a103852b162df8ac715922b1426686af15954cf62c6858b26794cfe33484fca4c3156c930533d85ca0dc299dc75b0fa14ce685f83fc9bd337a499a93378b1a162c8ab53358b8607926fecbeb17ce13045f24df980c20462562c5bf15922b1c2608ac49bd316342c585c10b0236a414982991bd237f46f793350de61c0c6fc8e050f1e1f448ab8802a66b37bc6f983bb0cee0b4497588769cab00dc0fd4e139c26395471c82551c15390e0c68387248e0cea709ce131c8609647044e1384a2097c709533384aa096c7555331a53a0252997c56b013510ce21990caa65b19ec16990d105054a761cd929ca65705b41ac88eea33f1ff48cf532981de133c29d81caa64f100426384a8a64b1334255529d83c24a72991c11722b54c8639b82f6a5e3010409c92f0a63b4c7469f84c71aa934ee26c8d3aa63f130c2648d3c9a77133426f8d3aa63b13042698d42a63719f435c52058ad216c49025319886e185402383fa926f15ac49b5233898a48ca98bc561098e171a98ac5610b951a562fe8694a6271334365894d0fb214ac29985c7182a129a4a6c94d129e236447c84a70a52171a988c6670f3524ae399892aa083011c30a843707f1)) (q (ReplayFast.packedGroup 6 0x148243cc173035a228a42fca751272272a410ca4f07b6295236cca8914f60f6c54e4685840a0c6a313c4dd1be91636142829d06260da22c4c22707420d222a6c28504220a6a29ec6611871120e31b86850bf10efe3b0831c849f36fc1e0807304e2000c10a88190b1616341b640b383c60f02039cdbf00e602cc1e0407380e6046c6168dbe8167189c039c24f000617042e1807316ae02cc13881ad18de158c2d0818713fa16fc63089fb0db209f417c85c9230a23c447a90b522560b3c0e3887b01e203cc85d8d811afe36ac70581c1034601d4017826d101a089c41c8327186d093e00185c10b8601cc5ab80b304e231740d68c6f0ac616840c381e30db236fc17c8daf1c12120c01b81c11caa0f0c42f88591052208443c85c911e223d485a912b038e068c07280751b5a093a039c27101661b6417c8073077e36bc7048e391caa217444a84830a9a0e1c1ae448398ba37846df43bf8166317436c8dbf09060efc13882f9059e21ec85d8d811c2d120e03980b304e21b6417c854d070e0b3c43d90bb112636041ae8e0a80e7170c62e80b304e2000c10a81e30db209f417c85bf0b1a16244bf8b5113062d3429e90c911ee24846c784cd0d96120c6d482cf10f642ec6c08dab1c2207040a581431bae09b4039817502ee0aac48d4da98e1a3904324814b04ed363e6df83c30006170c4008b529b0339546c0448384e20be46dd8e150906391a2a6c27105f238ec70684831b6514f6001827118ba08546df854d0a7a0efc8fa4c5d81661b6413882f91b52378c2418dee8b03427c87b81ca816702cc6df8581185b363c1bf80030b7e372c6e48c2d18b62b6c636818701de1e8c4ed8395186130b61bf81870ac6371c6168c5d0ae2167c9948ade98bb43a42e4857b11e24c4c85a81cd24c63172616c56318be167c936838d1859372e2df85c115c231bc630853b830e158c07784cf0a7607326e3c56f0afa44ea6c7c0030a9a17042e1853d16ae2d442b18d8f233e2d526c7c37f06861dcc1ca8b448b0302cc1bf8dbf000616fc2e085c30b020f2440087fd1b1e2d5c5a88b4d16a62d543d185630b3e133436585c721ae1f726c7c00301660dfc6df8581079220043fe85bf0b82061c8c281ad18de316c6358c6d03921e8c365885512a21f722c0c11b0166000c36c827d1b7e0efc0a2813b029209b415382b51c9638dc6e98e731cce02ac6e340b380061b6413e8dbf04e20f041e18dcb1b1e09dc13681f5045202cc10a80490b0214f43c786670cde24b41fc83d3019e4572059c0031b9601242c6858b0165372e6df83c30782000c36c827d0646372c0a2878f04ed372e6df83c10b86078a059c0db01660dba6e4c54d0a7a467a6e3c6ff2659360e40083c28db3360c3298dbf1c262b2c1ca86d89b8b2fc459c838717a1245e026861b122d370e044923c9b831b6c36b85f898bb31740778adc9b7f000c13880669b7b0c441b64db983f207dc1b8454f8ee6390a2a5c983230a27ca039c54b0a9e01ca6dbc04b2601207e40f886e9b6b19ac4014db18c2e36d2138cdb104e136d6135804504312b2e1348aca9b630ecc99a4dad82a2194c391827704f9369e2c6858b2125367e15d8d918c821bc26c7c5c31b1b05140f14d8b8c8208e2001c58b0b1a455c0014d89889a1e8c9894d85a6360b02329c6531b0a382412b8d8c9b0b09741288d888ca738e470582531b1d0b4e21d8098800716342c5854d0a7a0a141b8865306261e6c2c5858d050a0dc4329831100064cd46ea81c11b51000e3298299266a162c2c0858d050a0dc432983130fa20c4440c821105a60bb40fc933d0b1215342e0853d1b22361400185f90d1a1b5c6cf4003800618f4474c8e91bdd36162e08a2914da29a452a90d914b1194e2c5858d050a0dc417681f9267a000c11d82f90a9a170429e8e1305360a746c186110ca618f497f8239001e007c2fc86730d3e200c3cc8761122e4cd46c28de30c1e00fc1018857217e419c71382531b15194e3298da6846b17a411a802a9b4f4d1c6d082bf1b4b18f411c4da180ca018415f4d9f90061e626cdc287249936462e18b8302de37526c2c54b0a9a153c29e8e0f1c7a09447284d839b0638e4704823f1c35360e6c18e0704a238726c1c245047a382a565c63d158b019411c49038cee0a0a474cde7048a37ca36cc58d0b161b6245ed0d105a91f8684187e080074cdc00148198b0214f418883132225201e308879a8c4f170c08d81e28ba31bf4168424f849e371c6c18129059d093e2e181e3014603042df811b02a20b3c0658d8d08c20164043841509f5000e12780030a3b030489e44af845609ba241c27b1ca9093e12782d3a66a09c66f783bb1be5093e2c6858b049e0c4c86d424f840a093c13842ad8f4643a2138cbeb0b0214f48898be90ab616842e18b390b822fc418e82e524da2f42127c58d0b160c4486d405f80b64d12019c73305bd001e0558282800736c46f482f9100e000c003803303f6215c42c90ed217e21e41278271054a36ec9a3805f1b7109c66f48db1100e000c00382f9006607ec42b90ed217e216443c824f052e02cc2c585c10b0209c416782d307661bcc28e8e732676200a138c5bf0b86046c091827102320ac415482ad00ae389472d8221065a395a138cdd10a3a0b441dd8dc8849f01d40f5829d0536174440c88bd268e) (q (ReplayFast.packedGroup 6 0x396c73653b5995e133465c526b8a1649aa826d04d11e14ece9d98afd09ca342a9d9c4e109be2c1a715c1f91c554ec608484eb08aa12da9d7c6b70fa14eb627284cf19d54eae163827ca1e316fc87853a987ea1482703c4551c0d4e9e2078646923b1384040891c9c87043c72153a384660b0a4a0d3a3099e25029d2c0ef12824e8e29a84aca74342e445440838106108a273c45509ce12ca9cfc38f09394e760408134a5f3214485a88d911e24be4254539b899e16742e388f1216a23545a349b58bf242b44da53998ae2171a5a3c44d01de2d1a9cbc8d5272b23c484f52fb90a242d446c88f125f54e4e0a4872c8c971024325520f898e483c98b52178b42485c563539182120b0271cc4d91c714e3e3248708a3ab067c8ea538d82de32329c5c015004e05e29c4c7652119442e970910aa70f059c0e140b5816a03829c2c1c108e94e0e0b79188a703119c2d1537f8aea14e2293d1130a4e159c865537d80ea0532214c61b08514dee1ed8a82a6f3383c0a64e21a50a460c2b88e20a1b7161c86d537788024c5447888d515a14dd61d09096a42b48544585373874236ba9b8c2c912514dbe1ba8cc2a6db0dd465f536b850a0aea98fc2e5263d4da637f8fa8a6cf1d4461f5365841e0a6a9b1c24700bd4d867dd83b71f354d7e0fc81f706d139ee2d88e7aa6bb039472d464b8212192a9adc1c11dc54d661bd8c8ca6af0b049aac06b04714d4e30d86191259236e46d8855038d4d46143915ca69f081496d4f5189d63d429a6c14d00ea07040d1534b9c1e0a6a9a4c0e502a54d1e967814ca68b13d41f48494a277167c89d4e238b3e388a494c381031a216a473c8e71251387670e8c70a3ab4754015533d875248ea99dc7c111894cde27b8152a5cb1edc97253358d2631ca999c69318654cb61d492a2a653183c101531f87424a8a02ac3f121564b4c9768054a36312fc8d8531da20643da98cc2270f0e0ebc1a4530187d2159c440808b08814bfe3778cb4a41f483c47a52f78b3e1722972c6df21ed4b2637790f6a517112c23b52838af211c293ec4f90e5949367cd8e9904a63dc291ec38507423eea91dc28525b9450626091409c5f38bc2cc52298742089c161520b858e301a903c787074a48423b1c7630ea617e28cac29d05361a3c8ca514ba196452c1fc4e2f8f6e38bc1b7868b8d16117a8fac4c52141473e0758480a33f1b14908516d898a12a2873c4d7089a439a440c3d51101452e30d829c893b1ec41b79095093944461138e18915f22bc1de50f78f0e0ebc3f850e9844e09b286cc2cd10b521961c2838119f50b8e1138e1485c3219417082e2a1af1d8c3a99102a1a313bc71f452f889a23542bf852f07e5429e0258e4aa1230c2c7fc50538c8608e2735c5dd1cd5385e0fa8e16a0a3019415d504da19e1f7a613c053184d412e027821aa08b491c1c38334a07f024c13a502382ce1036102832282b710340ad4ff78bc24a2a23cc1f303ee0a6a11bc1f905de08da23ac4750ada11e2776c10104520afa75cc205053539ee3b28e2c9ce710c47764e6f8c361a0435c4e6d8c3a086a735c5e50d7115062a08543068939a607784a89cc7018404a4e5fa08a3fdc12d8eb89cbb08c41a44e5b844e0aea72cc94d0fbd395e03a81549ca7130497b4e5185160dba726c285183d392e310821a9c931c840a94411882212ea723c5bf0812056a722c2850579390e08a802a875b0eb413b4e41841e0a9271ec69f0bf10eb61d680969c770c641b3829c872b0e541e04d9b8586366c1604e0789da381a71cc4c11a4138de51d8a3f005524062228901088538d61ed904c9c671bbc3f885931c6312dc25d84090a051ed698d87b50d7138be2e087b721220dba716d1130ace412a715c1f306312c462698b109c53371c3ed4e27841a0c8a712c59d2595388e8c18e21a25a4b2a70fc5410a86162270ec2c904f9386e2b7920a9c330e843604e178bd607dc2f8927c9c2b08141364e1187aa142c2ab4e0f819a034c0154e0d846a08e2705c71d24a609da64ccc9f0d963262704c4dd09b2130c58d45a38a0a168c4624e078dc212ca6ffc10f0e7537e64c4898b005537de4d489ad005537d61d392c69be704246f4c4ef22d9379e2d1922890c309544304de38b4249b26f0d023207d377e0c58e7a93b706344ed48c98aba232211ac1f50469377669d931c9bb7133498f492b84b24cca17ec2fd125520ee2cd90a69073159c8e74507874a48ea0aec50702b920de2838838902b141c40a44538a0e20da1e8c3d108a50f3e1e7883a880f0f3c2034dd98f4642a20d4c3a30351375e2af920683ff07ac0ff447b8ab6166c23d4dd38f622eea6e8c2ed2215373e36592e50fb937363d1838521d1056e284815a8963131c20084a68177166405d84b09b971e1c8a54dc98372170c3d885b30b3136ee0dc81d69b6711349934dafa22236b61da83b71f150e761ce88109b571ff46d4c75b04f1363e2b1855f1529360640083c89aff27e4630c9e50d2627d2469c4c311a531764f389ff0d9627d261cd05120521be48294c2d8a6e072253ec66b04e927f600b802501b603840c0c4f703010d861b0859893f71ec43e748798b4e21e24f0c9e10982134c53849e194fa131c537418187a60f5c0c0497f8b3a130422691e924c1246e1e983d70b661aac24d48a387a60f544f048958ad2) (ReplayFast.packedGroup 6 0x33742d192c30f7e33f414282c10c6e514246fc1e111430e441e04813835a237a0dfc3b30a2614142b1859d0b6e28f451c884928ae119c94d846d037e23145bb926125621cc40c388f5038e1694895830903460df444e88a111060b7c4094ead8b661adc7565457958e515694d8b76a0971884825545383f207d41a054158c02505285bc1b90f6e0eac1b741eda1da42fc85b85d303d951469af92dd06d20bb483d82a306264232a27c6ad0ff627eaa26c6110d71512e1d881170fe2164c2cb84bb0aa6077aa24c79f1b6b36d43cd5237819248dc46851a9a3521722a23c31b217a24b2a22c27704ea082c11491d4a8271ff4a095437823a068aa1ac4ff0a3e14028dbc7fd079124a60d68928a12307e40fb83729fdf11c437a841e9e6f3b5c08e8e8a9ca307d40fb82be87f715a41fd46398abe061c0d68173250a0c2443c41d78ad216c431c41b7836e075a632cf37061e4242593c30d1fdd2c961818ff0964700ac0cf8e50964316cc35b908c963317e4856874f05da46da581c8d5219e0fcc57ac5330fb12ba63bf834495731a4c63249718ac60d0a4b7d435160625c44b7943715d22ae456cc38d05ca1b041b4931f04660a4488085da95732c8457a8563286a2c0c56a8b270ee61684a2288010ffa4f3c2e48b23164a2ae447887a30722433c3ec86c50d962c6408b82c1050a2b62a22caf5164250d45818ad5164e4f3c8a68ab8a877136484f5437a86e2bd41a6818b21862c82a1bd43706f62c92a1bd43524ae2c0aa1ad43f286a50dc5938af516424f3ca1d8ab8a86f50d4590881106fe50dc8c28ab8a87306e4a1c54438d5a1fec6d4543f86ea50faa20c2050a7a09baa1fcae9263e2b62a1ec9df0bf150ee0dc8ad928730e9c84a543783720eac3db909315b143063bf90c0a86b0de45925251895623c231cc7cd06621e6431c91aaa41f49443f850f58ac210049074f33832a41e243fc87f1e4e0c24799487f860e0c3c7d847498c161d22003c677000d1d26289887f21ea1d22a19c63d285d50c63578496a85f002c11c806f0aad50b61c792a29b630a546d8483182423b5a07bc0ab126203dc4188872a4970d449254bbd8aca2ef2947c39b251d50ae0da81d6968f235485a81ad168d41163b99044a8530904129900a9fe750a448085029e933d2479d83011fe53d2618582ff1e910c5618a9064a85315ac28140b9802202e2a13c38f0781509636584aaa10f06b4843909ea847002c11c863d088902e605c93eaa84307cc0fa826ca83f16ac2d68d60a83b1684563884911e6427a8f4c5a923d14bf61bd8c808b0306b42c051e9889a130434991e9213d04ce97e8132a8370ff486990c4a0ab011410dc617043540d682a90350df640ba82ac6ff0dfa4152825c3172095506626790ee9c5f0eac0dc87b70b8238ba05dc0bb24a140f6296853508452cce0dc87b716653fe66de826e8337159429a819b084501562b380549027158c02c9217037e4324051802f11e2114c4094ff19ff23fc4182903c9ff30bec17f8ff89a87133c6a145898efe1622255c8d5219e12aa841c3850f461f7484191aea82f22543b454058146032a90dcfe91fea09247f049258c86486a48fc773067115b648f892511aa23e484f85cb0ada14a425353f782c205e29cec4e1273912ae25684ab0a66475a46dc4cf25f623c4a0288da8397133c9fb926f11e2072a3f4c7b70fd1505620e83e29e9f046c9d98d0909c634ba79bcf4f061a3cdaa09c5b10eb244929fac16f25094e962d085c8975f037c5d75399870a433c85a93f4839707340e5852d27314bee46a90b5274949be42892fb11b214a425648dba13e172c2b688daa1df167c84f4e69a1de23c473449078eba15a44834e6f8ab649ba61fc783187d379e23f8e6e8abb15746f3524f8742493a8a7c565229d37362cf8dcca5ab063c96a4bb58abe2ed2836d35f20d9350e27284e11a851fbe44787eea51b4a340d1541188ae1a32a07c7590a3d503603a940b8cde1112a04c3130e6e1da2904c3ff0a66482425d51cf81ce473aa03c3850d9630b29e5c18d279547b61c0838519e939a607784cf27e6172c2b8856d0a52072c8f68e6891b714b446d54058ae2427a46dc0ef11b612aaa01c77b27d950063bd93ff8dde4fb24a0c0ef099e4fcc84f837f11e21fc485a88d50d8a25029fec4e527f7470c9ca53f98cc61e6a6cac3851b294fde26790eea7eb072c0e6857d0a614fce267909f21de23c29f8c65f081610fa9f7c66906614be626780ef0ac209fc20088f125f2235447d53ed87524842616d0b5219e1f743ef857d18594fae1508e6d0535103e2078dfea7d3025c13a52af8f621ff495753e78a7a09da9f2c22b04e94f8e89681a2846f0bc411b51618f62458295fc7b1257d4f8637793b0a7bf21ac9e453dd869e0ef2473c8e70e89373e3ef85331b9d4f6e14780bea7a320fc89590b511ea4f429ecc07512714f5e2b5879aa78701fc9e153d589ca48929e9c8f910c64f469658571235d4f3e2b18de2a79b1ff449153cb8ee6421270fc77f0cd6387c3cd53c98ad244529e3c6690885388e2b18e22a78b021476553bda6be4ef29e1c353034d4f06332879aa77f42b48809310a77b198433390ad06de0db414882ed0a7943be46a90b501de07340e5853521dd4eee6d282c2a773136470d53b787424b3c142913d0542)))) (q (q (ReplayFast.packedGroup 6 0x455a1f3c03319ee16842b1890511e6195c46e8cf1022633942d788f52256232c57c851f19ba02040d1853508420f64063c5691259030e06380c3090222dc1f342a58ec24f22095c11319ca00cc67b85a10ac62414479865711ba33c466a8375190233542d7837919fa30cc35b93888243044c6728cf7120a23d489588f1216a2be45bb81e3030e06b48d79231038e33ac072909919ba14645de4113806633dc2d08563120a23cc32b88dd19e2212457c80c9022604840958ac6824300cc67b85a10ac62414479865711ba33c40908af928be044c0198cf70b42158c48288f30cae2374678820199fa1d8497e412b82da1d84640412196ee118457c8cdd0a060204090812b00820012095cb77024200b457c8cdd0102118428180c91db639dc0f4809d0086011c02283b304763b447798ee502da0f74100839110ae3bbc452838882432be406484610a0633dc48288fd106a337404092d90242039451d8a3f01ba109c76d81e907224702090caf919ba020400c8011012e0012089caf90192118467b803302422ddc0898cdd0a06020477e8ec70082025c00c80dc822700cc2d08563120a23cc32b88dd19e22be42b3811319fa16c4889945d1259044e01985a10ac62414479865711ba33c42b38af90192118445588490372044c2bd906f08ee0f64619868f0a4a24b42c2837925fa33540bb839125ba36f414580dd0549044e06481b90ace28ec51f880902ce0de497e8c332226149466a858507b20fc41c8836f06da428414582eb19d6109c71b81132381048657c80c908c200cc67b85a10ac62414479865711ba33c442488f1216a07140d691af158e078c1bf81671dc23f2c06f85030ace48ec889403395f21cf40198b77030e06b4090812b0102337467b85a1120a23c447990b5109222ac91881c719d6039408e909908f6070c6728cf102ce159c88985250b620f6467e87c308e904ae0958ce50b5604840198b77035a061c67b81e3120a171447890b5235e14661bf83b507823352095c03316ee048428c8cf1030e1cf428f8cdd0aca04ac0d1816728d504ae090812a8a33061c0b7855f034604ae89588f5120a33da090c03316ee06b40c3873d15f204ac28c8cf102de157c0d1883f108242d442481c7024211ea28ccaf90e7a1462095c1ad030e04ac09281c7109a212423d8cf10a3349a467b447b8b4e05bc0e1400d8b4e212432b81c322b206bc0d8860b001900ce019851915f233dc08b93ac80ef1dec487403399ee17fc678855f02de146407281c515f228f451c926108f623d447e860b225620d491b8ce511a2030406380c318663ab40f4939d010201dc1f188bf116e06bc0c288370fa645ac17d8032a73b068c0c1911c9d5b498447a912b02de11ec1ec855f0b4e1cf451e8a3907663ab467e8ad519fe1e8ca3381a30a6e06140c48945101a22a41c448d18262234403d808100ee06bc0d8800ca46f2be42ff8cf124c223cc455816f0abe169c91b87c3186650e467e45ff8a32039408b85fea4d3138426d94688bff33dc2b1873d15f228f451c8ceb275a50d448288f111ea23f446a88cb225620d4a36816728de339428f8cdd01024c9c200884b273a04c40d081a308a212b412f85ff0c5219440638185031249a2a37c90511fa20d447988ab11e22354064844d23ea45b46d9813107b20ffc66e80750ace1102a36d3ad120a23cc45588f111aa33ac39e946b19ca47d46d983d919ba159c292546b8e7a4f22a2dc175208547d62d58901819247d228ccaf919ee2404678946b15f233dca2d816f0b42158c2e388f5225623cc32b8cd503d236ec0c1855522d60d6c28c8bdca8d7516c678816f08f60f642d085630b8e23d4895873d072247040c181a328cf01d4040807f25363372480d46719aa240456a8cfe9203519c66a83912382064c0dc81c5120151a6672851f19b94eee2c1859322260dbc05e915ca4f74574889490199aa15542a981830a86142439e8a3b147e45c43cd87fd19fa1e8c9dd927b28d618dca3484b5120216bc87889072159240628189010862149293dc64919ee2be4a2d85a10ac6171c47a88cb11e2433c46a873d147a28e4675943524f61f64299876d0ee20e242538ad11152113c67290b90a3e182c20f8cdca4f71b141618da504d2243c93d8004a7771e8c67b8af928b616842b185c711e2433c51f87dd0d8a4bf49de93baa8d712eca34c58308aa24048895467876651960f48df49b9b06b46e64da9a0f636a2a31cead1865516ea2d84e119b951863629096a8bf503c902888b19ca51761ec81670cd9516e26d93ad21323392a2cc38f21f5515e0dd9320a4ff1adc95a50b7a4fe19c2621c285216d04ce099909e8a2b1454621545186f233529a2c375190114660d1851901021cf44878cdca60304146fa48afa25622ba94dc93917b947262b591c8920333dc6728af920d223d4895856302ce068c03a808100fe33745ee856b121e19bc0048900a4f7020466e41618b4616542c384f50d064d140b093f7019e4c048ae45a38b2a161c27a83ed01aa125223ec3ed011e11020dfc59b0ac611f4289884911be2ddc56380c1030e00e40d683b30ac616dc9d2918511de437447a837f06120394051912b1902068c03a815124f6119c94d85a30f7e06fa93dc11b19ca032c27a882724f6337294dc0e501820f6451f83db08ce) (ReplayFast.packedGroup 6 0x1ecc36992009903433c46a86cb09a2373a3ccd1a10f313106254930116aa4adc6118c4118ea1dec56a93ed00ce1b7c1c08c35222238747c54c41a6022d541c293cf00ce0e5461a44a989522d540c38c4118e3430c6114c4196aa310463a8385279e019c10a8c350ec2176a620cad503c912a64fc89f703c206e488b806720f230d48648543030615541c188f121862b4c4778c7511aa308c633816727da1d8425486c50dde37442928c5518be440c8d883ef189922de033877b18da158c9f686df18e21bbc62f84cd0b9623f445988f522561b9437589f913ee0ef470e927716aa422c0dc8c3520f222dc2a19101277a1e6a619c351186a0d6c1ab8c3304f90486262812083b706e456083ab0aaa2ccc0ed4c33a222308a2aec16f0ab930b60ca877f1d652f762b29146976f4bb4944492583ea07cc1374281850224925bbc351176d0dae1b58372862b1cdc18a4af98b0a1a3251fcebf058128f61488372901f1eb44078ff694773ad47ce4a39815e41824fdd10f22d524ee01a941491c3007c01481991c2123468068255200d1ece3af874f0f661b4c62048c9810a44fa45fc2531ebd22ee0d6855f27e922de0c58563110a45ac0d28c2323323072442c5631bbd20de2b1883383164f0a3f7d2050eb216c430f915e8fdb02140b788c88faf136c91247a9835a4a123ccc37518451dde3a686d28e8b44b49254485890a39ca398c04724410b1e16393dc8c5b1ab44fd45ff8ec251222ecc3572185169685e85248a8b0e1461644b780a64bba256c38106a24432254c5c30a121edc2d7859908b215a43bd911b27524f7c31f8497884e155a249c401099612b2240c3cd0c160f8c45b88bb21e61d142ec8733102a1202204d25124c10f7e08b8cb482071eb48ec40ff850a4ad409d82c08117475c25840338b661adc4fd400d801a059c07f816f111633c2006ccf7020633541ef8cff23222ddc0dc934501fe003467881031ba648141ec888b02ee15a43b285b1211a1a3c66a8271219223d489588f311561ec428485630b4200cc51d8a3f0b3212342258ce5244211c42608ceb127611745ee915d06b6022c0d291dd03061e3421a43df81fe003467883df0fe6374a1efc103268a3352081c0330206237c5bb4103910a03fa006d09b001a23d4864400d8ac6168401988e122b20f640068ceb07be068c03a810319ba1024277856b0881040e2d0856322b20f6407f8033147628fc2ae841b19ca24142d984eb08aa23cc08184951092030406a80cf158e00ac5bb850f1b910f7e2df85a10ac645641ec80ff006628ec51f818716ee041c1ef8cdd0aba33942d984eb08aa12dc25a8103092a124c31f854501aa033c35891ab228616621efc033030e2ddc0838537030613bc71f81b90d8a077c1bf839d075633fa1ced04d21910036019800d19aa18b40068cd507be33744708e6f0b42158c8ac83d90e7a45ac0d1807501fe28ec51f87fd0ad624dc49c87990cbe2f743bc8359190236a4619400d873a33fc1ef8cdd0b42158c470915907b239bc39e800d22d6068c1ad80752535003686488f3109223c486785a10ac623848ac800d006a00e48d4847b0afa0ed4298400d831223cc4708e6f0b42158c8ac83d919ba1cc430580ff006628f451c84a919ca003427a80c1092e1adc619439d81fe1fcc1ef8cdd11c239bc39e85a10ac645641ec90c90e62182c3bb8ce509820f8425485a5073a33541ad807717b90e761ce80fe89531304479884911e2235429a818503122b4425480a90bfd1dde07f87ab101d1cc607f80330af6112c2268ce50b6613d424a80c1214611ea1efc5a10ac623848ac83d91cde1cf407f855d098e339448288f310920f7c2bd81c30182518a316c183030e51521efc4c7120a23cc42488f111aa10042d0856311c245641ef8e6f0c1614142db80ff0f7a12c499381bf015217fc0d78185106e15fc29c87330fae19e431687a90eed02a605180a908f517fe28285a10b6e00cc08d8a3d1472203441785ff0fde3d3439887ec8fdf16842db86790fdb15fc0d680f48bff158c2db862d01ea061c29c40ff99fa03fca2841bf80b206240d140ff81fe33c40b78cfd0b5a157c67b92f711e6195c8ac85ff006606fc61945ff81fe33c40b7855f0a2e33da28cc77b0fd503fe67e8cf701fe161c1bc8cd50a322ddc8c2837f247630ca28cd29d006503fe2b48cf719fa158c97b88f3109203fc5bb918506f60dfc6408c330ec2444c0b38ac701824a8c188913c81ff33f42848033147628fc2e181b9074e14642cc87b725fa15a43b0911302ee03fc8dc80fb03c2077c40191708a330e9c0dc8569006628ec51f92fd0ec2444c07f8019277503fe0bb915d084e03fc0ef43e7840a44f2100c5a711b900ce061803315f233dc2d0856309c2136c8648cdd19ca23cc32b88dd19e249a4a078200833705dca2d412b8fda1fba090c0c9168e20cc919411382ee0152061c03315f228f451c8cf70b42158c48288f30cae2374678811319ca048409583e7190205b40dc83910186337428f868325fa33f43a887b120ca0db2061c90511fa20d447a912b1196158c04081a30342060c29a81850312066c8e084210c02039406188d087cf00cc67b85a10ac62414479865711ba33c40898ce50a320f9c0b382a48a3300cc67b85a10ac62414479865711ba1d8467844758f6e)) (q (ReplayFast.packedGroup 6 0x62c1a88ad3133133de1bd8983263e26122accd930fe62b542ac889519ee373c1bc8a549b9f225467b8017005205ec2ad907311e6195c1bc837b040228244dbc73d136d33de5348a9b138f46140c383b4912b0f4c00b80290ad216bc49689c70af10ed61da8ad28af316bc44a4559951e2b540b8809f1b261fcc3fa8579213e23c485a877b0b82461447085590ad215ac6e7907519ed373e2dc8a29149a29540c684010a0a2b4c19788e49b530ea43db85c107ae142c91d85988af3133453091930019128683a84cd2579027e98081e1013e1edc1d589e70b5e445c2bc84a099ff0d445694579a19223d4895857893d705bc92545798ac615e4925933d13ad15e60b7933d13d5128691d8066813f027c0f08a8f07ae142c6e481710bde17a437888030af229a45368a612192158c3d184cd0d9623c4989905b1ce212ac25081431182456c514457987ae142c6e481e1100633fc1bc8aad099a1b2c864905b11e213d40a188d5219e29e48ad84b1148615e48544cff87ae142c6e483791561027e1e98c6703c2019c1e98c6707ae142c6e48379013d33f60b68c41144933de1bc8a4299e3035c93f4ceb8f6e279c1d5923a8d07059c0b7868315351d962d883d3002e00a43b2852099cb13149094cdd8d5a1c9266ac4cf099a25d23b2c765125931d697a8c15236131c69bd8a9498db133493088f5119623cc455859b0ac2100422683db1fde4dda3b2c76502f1319e27b80d72861317e0408c5f0ad6293262fc3d307aa01d4040940b14993156040807f1385313608d80170052007c5218a7d072e06542b4856b15d22a6c0bd8097189a05bc0718e8310021402626c08114f131160b885ef0bd21bcc36586f109fe416a620c3d302ce05bc3d98a9c986b131c2668a7b11ce2aba619ca9711ce29ca611c8f11ca52c9e7f88b2706123fc25aacc4524392a461e980170052009400f8999240a37da547c5a10b5a169c5074a8d87a629cc9028a7895170f4c54b92051559239e27c88a28843100426388e7034e1084300835b21a9272e10289ca94a30f4c54e92051561283e1e98a0e945f1b2c7984a0f954e481454a49f78ef61fd488449c78ec205e24cac7b113cd05c60b88a51151a158c4e38a9113ee2a3c97b88f1219e37645178a8b141e2d548d0899496ab271c548817114a246445464adf8ad21dfc7084a8b96aa27de4e38a9102e2294454685632192464447a899522561ec44f381b90b622a2c0b7924b145e0e8e1d18f32938f2a344e3899513ee2a3c538d19710211ece2b487b2938f1edc4f383ab138d27de0b8837914a1279e2e181b924d5271e96e828513cd05c60b88a2f24ae271a4f8c26b20a9271e4e389f682e32a3456f89c7141e2a2c2ad817103160d344f849c795aa2a4456f8a8b002e00a40bd8a8d0abe05bc2dd85a70a0a0f4c864851711e223cc47a873d0cae44ac18e90e305ca28bc3b9818b108623940d189c700ea105c49c8a7095bf0f4c2b48adf0ec224b42c2858722ae279a5aac37b151d29f63bf8a7c95bf0f4c90289f793ee2a3a53ec5c3032a38424fbc37b141d26c60d692e7243924762c7858b0aad239e2b091ac91bb16c449648b78d5238f2453c6212811224608f8e748fdf1fbc1e992048fdf15a43f7486982da3c9a3ccd07122e51d4e128900a8e5b19ac39646d38c56506a333c23f2041040e3a981028aa30804871860b11cd0f3e63683bf8da6158c2a88b55030e4374072918506fe432447a912b077e30d44fc89f7079e308c0b6932b034609f403a893d044e1984333834113620aea369c55116aa46141bf83bf186a019c8c886d318ea1b143778c3318be310446d8ade8aa30efc61a83a3227206542d085630efe4684611816d0aa207841a48799249246a23cccadf077e229c61a4551877e30d43cc8066877f31b41df8b55279e31d456a806707020d441d488b6877f31b41df8c2309530d3495643bf8aa221a40f08c6d00ce0d441df8c75075622dc2a8886903c2019c1a88c6d077e31d41d584a8877f0d440c590c911de059c5698c6711e2449c3b98383066a0b6c1df4869a60215423d9c7610a491546636856315be062c2d090c911e623d432b912b106e09f42a88c6702de438c46e8bdd03460f6439e93d9189915466368adf219223d4895818b0ad21d843d9835100ce15446268bdd02ce44547d285248aa331b486487610ad22b7c47a912b106e09f41c881b911fa20d44fc89f70cde243c28f83310aaa154462a880103be136c06480e5026201d4088810b022e111c8ae92d68f671d846368adf219223d4895883704fa158c0c5891d189a19bc487876b245d1b4e1c2920718e918c62a28ec48a7f0b9487f86c0879f0e3c760409f879e1dec3fa809f079e1fd43bd8c6d230a47c45aa43cf8a7e31b42b18c750da630d40c5877307060f3c2e588f111ea23f4893912b11660ce40d383bd043e091c03a8a7d04f90f3e3d98c7518da14fc3698c3507061dcc0c585630b6e432456988ef073a23c447a88fd18ce059c89390cf225622cc15283392152069c1de8c55048e017c02d86310aea13042698869079e23923d9cc6d0a7e1b4c61a818b18e11b4e63a8c6d076646444448b548a7f0d441ad8c3504fa14fc6168b548a7f27dc4fc8351186a0d6c13e8357184614fc63a919118d914fe33587f51122461c29f874f0ebe) (q (ReplayFast.packedGroup 6 0x3b44b18dd712de15a453e888512c9053e4b681710982167495e896d00f625d406d817115aa25e44ae814f0d8a05fc90f896482ff1304625937712d5053e1c7801f004a0464160828512bd036e0b8896901b625740a789771b9a46f44bc414f89820f4c902896f24c223c485a907512ca257c1d092c5289d036e0b889f712f225a4260859d213e23c486780db12ee50e44af40e983d244e206dcdd906ee25948d0896280f705c44b684c10bde178c37984ff00f625dc35c8693013e25e456a81e91f8d027e2ce8d8880f705c44b684c107a648144b7916312f2311403d87fd12d101ee365863112be50e44ae403382e20f4c04f807b01d225740a78977240a25bc2cd855b006625a406d8cd512ea171c478940722c625e206dc5b3002e009448d944f01b500ce04f83d3029e25dc902896f0b6605c400b85ef0bd2178c56a92bf0ffa4f34892897919aa25d4378803312c61cf4365821d10760c2c801414f813e053c1bc8968829f167c04f80e912ba05c42f785e915aa25e48e28965029e23c40bf86f112ea257400b8029112a078c0bd8a0082ff078c6c0414f813e05c498b896b02fe335484f40e9813e05c41eb850b1b9225dc2b180e912d24bdc47888f3219e195c07689631bae22544b740ed95aa25e43d18391234225942638d8312e903a61eb850b1b92158c4bb83d325ee23cc47a8657225603a44b2818b24960d440b3857922d625ba074c5c3032a2b7ca1f91a11bae258a03dc07b013e005c00f8097029e05c426780e9227207a46168c55000a498c28040e98ac605c42678a8f0b8e005c014889502f6027c00f809707ae142c0a78dc901d21bcc28080ed034a193453941a5831623d489588f30cae23c4867816f04022f749258a79149a1efc56a84c714f503b65158a33010205bc74040e9802e00a40bd801f012e133c07480c3145628cc040816f1d0639f440081e881d3158c2678a8f0b8e23d489588f30cae23c40c585630b722214074816f14e62a5c508840101022ef44fb8c4106a21dcc52a88e51002368a074c18b27862f749258a7714e6270c52682010cd620048a8407b87ae142c0a78dc90ac605c426783d307aa15ac0bf8a7d151e22542e388f111ea433c895807b001a15640c593c3034650344e6407b8ac605c4267814f02fe15ac53e81a5151e171c47a912b11e6195c47890cf0bde17a404f81e915aa1bc41c883b3002e00a444a817b082a0f5c2858dc9038a11841e989b919021b2c25580e501da03a48e0818313b21a0c54d8c4d1ea6068c1008885098e01ec2be848093b31b2c2b183cb0f46478426393130ee21db44ab8a330712113c1008741274126e62b183d3153a29240b782010316210c39e81a327b227420d2c14f0ad629f41eb850b1b92158c0b884cf002e00a454788950b8e05ec47888f5219e44ac0d2855982fe15ac2b183d307aa05bc3418a971466062c41b89c90cde111403a81a706a2295456a8cfd0d961dcc8f041a58ad629f41e983d5074e447479481830346069403a807f088a19bc2f4801f137208e428bc32d1e41053e04f8171002e00a4547889503c605ec0a7856b02fe145c4cc816f1e6a26dc6ea87f30ef626b467b88e08a2f158c2678a8f0b8e23c485a8516829f158c26785c711e242d400b802902f6078c00f8097029e145e0c381ad2461053e4c889990102053a263c6cb0ee61f620bfc4f31145053e0b78e7c81171b2c045409f8a2e027c2ac817f02e217bc2f48895029e079486488f111e623d485a88d50cae44ac26392630de2319c4ec8a9d0ac6061c569820121ba1cf418480e5186a28924ecc3b3145e2762633c5ef0bd21bc454b8563030e2b4c10090dd06121cf40728a19186b4dd42ed44c787a60f5425e84cd098e30cc2ad926314ee061c0b7856b251928be07293750429053e00b8559005222540bd8517151e05fc0b885ef0bd2053c25e84f7213e1bc44788a2f140246441ca8a6094031b2ca038f3102de2802517ca9d230a061c1bf83b5078229b20a7c5590a2e05fc44a90c911e623d4424912b029e2a748c88a01872a29520a7c55b035a061c23d816f21ba068c06080e500ea053a28bc09f0ab205c400b80290a2e22544cc817b02de26dc47384f71322131c79549b7935e05c42f785e90de228bc4d249858c9e212a28bc09f03ca027c2ac817f002e00a470888950ac626640bd837b02de145c4db898483031dcc4c789a515220e0c365904d24c105fe6e7855902e217bc2f48c3514024f3c52181810de205fa500c1ad14922ac4528925f070229b43fe803313fd05fe1e993cf001a290c0bf86cb240a28a43188a3282ff0f4c00b8029001a290c36592050ffa16cc9e68a3302fe364c5004c359b9e06b4547855902e217bc2f48c670de230d45d98dcd001a28a4266838f213e23c444b80e51c3b0b0414289d6986b06b461a8a49213e06344789087216a03948f7837f05820a144ff4c6787a6319c4ff83d318ce06b45d989d69b9f2a3c2ac809f02e216e400b8029004a007c4d78df90ee6373c4c78e111c3a269440088e709ee26442008561098e4c5c73288f10316239270ec6cb23c2253c47c90c89c2326bc0b883d3002e17bc01485e9135a2a4490287fd0b6606049e686f1134a26140bf86cb1b2705cc7ad4559813e2b546c987f30ab226b41bc898e9bef035c1f34dcf912a) (ReplayFast.packedGroup 6 0x15842e581cb9002036a090c80111ce29bc2ce812082ff072c5378a7b149a16740bf909e83974ddc10e81cb149d0efe47383be8187239c4f081710d8a030c1dfc99326ee2642061c8e7018629bc2b086c513c208740e58a4f10022a3c06d85c683974c540bfc54511e1030e47389e102e2167406188010243427c06dc8f1216a204a061c6c526ee239c0618511151a29346e686df14f5030e36288e70de6030c06d88d511e2394c93085611865036e36288e70de646c461986df0c6229ea061ca4d14aa46c460a9260812f15848d888d5184501ee0198171004a007c03d80970232030c06d817f02421b140b884cf077e1dec3fa87eb06fe072c4c989ad254a3054a0c43bf8d8a05c426788db132626b44d787a3029d04862678121135a127455883bf1b0629a41c28e688243048424089af093b1dec3fa87e88903087426790ef168e23c21dfc4cf06fe39a210ed1bd151104860bf84cf0f46048473490ef13b60dfc1c288f111aa087484b90e713c6275c6258066843b133c734838524c6293a0bfc4cf01de264c4d691bd135e1e8c0a786c5024304844c1414f8b3a11344a68b030fb223c429585c682430a1400b8029004a007c9ba82c11bf20dfc61d894f11f25062076c2850bd2007c9ba82bf04ca08e206dc0c3003e009408c807b02e20f4c1ea80db09fa15ac334844500ea03b407787bd1522264c00b802501ba03244bf868f256a260a076c7bd099e03b44c98a910b3a156c2e380c911fa20d409840ed8ff60f4c90284cf01da498409088f125f61b1466e89e481db048454040db899e228c06d80ef1e161fec92d81e681b71ef41e98017004a264c548899107b6037461e40c382e201ec26783d307aa13fc06180db0f7a03b40778993134a263c5489163059a31b493089af132223dc365856b087e248492a40ed81b6030c27f801f004a04640b8807b099e17bc2f4814f1e3a1fcc3788f1b0d9626bc0768a88829f269454280ed83ce339206dc0c309fe007c012811902e201ec26785ef0bc61ae406d877b0f6e03b478c814f134a2a142ce8940829f133c09a8e6911b60dfc8cf413593261a4c4d640ed899e03bc4c989a5135a263c9f682cd0d8a15b431340db8bc617bc35c84ff003e009408c8171099e03b40a7880323c63c7407789a4818713fc00f8025023205c403d85ef0bd2036c56a86f1018603bc4c989a5135e027c4d640c38bc617bc35c84cf1e323c6c6bf8135134a2abc55687a313b64dd406141358df23c4a06dc7fd09fe007c012811902e201ec2678ad501b603bc4d28c45135d036e2678f1c812f00cc0b880db037204d404b926302fe1ec40dc839106de0db42f980290bc612746d5916905ed05fe5588a87155a11342ce93130f42455c1df4097806604d406d817100f6133c1e9801707aa009404b8a4f14d216749028a5501ba156c06485c711e623f4455883523ea2084526856b02fe19a4222807502620394a32417f94da05c42f785e909fe1bc453086cb1df5025e019813502e201ec2678017004a168406e80e9012e13fc10e909f11e205fc5428a2d070632020bfc4cf02fd087600b802501ba133c544817f819207a476d40978066025c09a817f287227fa0bfc097006603a42d0807b02e2133c84f88f1219e05fc2ac877307061f7a0bfc033012e16840b8807b099e427c47e88b311e2433c3fd86f301d2005c01280dd0d9e1b340bf86490ab20e0c85482c70f4a12044ac821c8ab350e44eb417f8ff6005c012803301ba05c403d84cf02fe28b40648eff267e3c020bfc1710d9a1b3c01985a100f6133c84f88fd116623c486787fb002e009406e838321520b1c3d2817f12b212061d38ef082ff1fec3798033090227141d3866b02fd12063fd86f300660f4c902817100f6133c10e86690cd613f44e18e35139108761d3817e812f00cc03d813501b605c426783cb1562256c543844d0b3a427c47888f311fa433c45588b3029e1bcc04b8a430ee60e0c85487df058e1e943d386cf139e0e9c33581a503d23eda0d2d0d50c0217f4238417f87a60f2c82390490c0243520a7cab110063114556413581b605c403d84cf07a60f5456a877b13ee3e3488d84ff155a29a454386c5059a158c63a856d0e1a29e4324856b087d036e3de85e30bde036c35c84ff02e201ec26781351f8e3184a138ceb10063f3209ac0db09fe167c0b8807b099e005c2f780250bd207a456a86f101ba04d45428a89213e1b2c47884ab1df6047c81641358f7a178c2f786b9099e032477c92b518c103b65428803188a2a2206dc7bd24c605c403d89f70b3e133c1e983d50bd2007c84f88f111e6235486788ab012e036c5148a4f14da30ec22687a316060dfc03386c5050a0b0415e80e5047236cc3358a4d0ad61114132919481b71ef40b8807b0b3e133c4fb909f11e2025c47a912b219e0f4c1ea80db0ac603b4524818b06a21f5c5de81a713a229ec03a866b0ad61112076c4cf0b3e427c22688fd106a23c486788d507a60f542f4801f0f46376458189d70d8a0a141d382c1057a039411c8db322da19ac51585350a6615ac4b8844500ea04d41dc85c481b72a246ec8a2c812f05c403d84cf002e17cc2f1801f14fa46842b4856b0ed213f404b8e1f18aa001203dc17112da1674260807b12ea036c0a78391213e23c447988f5219e195c895915512ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc03d807d01861674260803101fe048447389f714f6158488b8a49213e33f43a24121818603fc0dc81710982167422681c5023604843bd8f8d22361edc6d486c513ce35fc9bb856d0b6a427c28888f111e6235445592a515a211c423b8405014600e407a882f11720f94300870906f22a2a090c0ff222e29241a8818b19fa23ba07fc1b901fe06e456a8da900cd03fe94e8a6c806300cc03d807d018605c4260859d089a048407f87731cb204843ea84c10b3a046c01881b926020e9c09a40318ee616e42b1818b06a2171c4a285c511e223d447e8575224e44ac45988e50672492c1de8401080a4d8c01882470c8903fe0909117074e041407f80ed07390486260911703724c04090837f0faa0e0c09ac59d07a6078484f88f311ea158c83c86572256377c2a18555141204d452a92050bfe1d844e0852502ce210a09ac56302de08048c488430e7a293448789c082430dfc0dc84c107a64a740828a2903be060c07f814f0f460ed45219205146503fe3628e1c81db13042ce852b0a66171c60a83f28187030c0b884cd13c2239c54240c381862a2467589e4818706e40b880c3150a239c53780ed253a293a076c561080216e498a88f5222e28b40c58a8f0ee60e0c9bf9258818705c436588df149e445c516877307060e7203ec03302e217bc2f4807d018603b454284cd01fe1bc454486cb120a23c48e184ab145a03949ba89e481ff05c454284cd15aa458c5278a8721de23c485a89e520ea28b498f837b141503b6019807b00fa03fc076877b02e22b548b193ed0d8a048434984c10b3a0f4c1ea909f26ee15b447888f50e161c2446a912b0c922b4429a852906f229342b5844500ea024c0d3825f138104861d48ad514d207946d740ff81da05c48b18aad09821dec2e093ed0d8a4ddc53b856b11c20dec4fa931f143103b60b880c30bde17a437880ed155e13042ce85b90ac6061c84f88f1216a433c07f800d070e45ec3b981cd0aee15f421c88e481ff061c0d681c701ca4dd44fa40ed8bde17a43788171018603fc0768135098216741e983d5213e4ddc47888f310920694a038a7b13fe15ac0c08693024229420d2c4c10b3a427c47888d5254a039453691c314524dd403341358bc617bc260859d089a0f4c34786b90d7a1ef490281352626069452a8409279e03949ba8a28834b0e146e3413589820f4c1ea8a6d14a231b42b68a7b0e1615ac0d282c9088a024c4e840ed8bc617bc2f486f102e213042ce844d07a60f543658a6d213e23cc47b88ab124204d434786b90d7a11c423b9205050a1b64060829b0ad6069421f8445028203b20d2c6490cde1c3c16489d0826b05c43658a6d09820f4c1ea81351562200c34990591fb213ec0a5856b20721114164866f13a104d60b884c10b3a427c47988490d961ef45288c5d02434ad406081ad08f503fe2f785e90de205c4260859d018604d484f88f1216a0e3c09081b3034a1a4c62e8ab101fe1ff41e341b38bde178c35c87fd102506960b884c10b3a427c47988ab089a11dc06092b518b904862f785e90de204d42f1817109820f4c1ea812126ee1ae45588a7b0d2615ac0c0d0570ada3f54384814b23bd04d60b884c10b3a027c3658121213e23c425591c301ca290c9ba89f8824305c426083d307aa1ff42b68fdb209e416c0a5814909f63c0c2b5846f271e1112061c17107a6005c2f780290bd2264c4d280c315aa1bc44d7809f0d9626b454892050ffa05ec0b78f5a818700a400b801f004a030c6fc899302e2048409a9403135d04d64d284c1013e0602090c0c30bde17a40b889930d8a1bc42e0877b09824ddc4c8856b11c1030e2f785e9134a05c44c984c10b3a030c4c78121034a1b1437887e522c604d484f856d11e21c2c46a898305924a94142935d12f506962609207135e027c3658a91081203940d94121934a05c41e98017005245e44d7809f135a2a4490281e502f605bc4db40c3934a05c41c68ad5135e027c87d89ac80fb01ec0198171002e00a4012801f11ce2784061812100fa264c4c8844d0802158472988f111e623d446a90cf1156232c6d980e5034a37e40d9d3751305069624e89af11ce26442b0859d12a60f2c931898f215237643d281b3152101f60b8803300f6239c4f080c3024216e4931849d00fa06945268a4f14da28a42008561031a0e1c3b98e5311e242d4472857723dd0696019807b11ce27840d28a8914f629242ce85610b8e0efe47890b520e90696019807b11ce27840d28a6f145616749fd41a5870a05c447389e107a60f2c2008561262a23c447988f5219e4e648e188ab1196128c51689570b3a069429b853108321e945219205146606ce1ed84710d2a107a0d2d31511e242d490e407d893a239c3798563030e0efc03e81b30b9623c40d2939883672a2453d8e53080223c485a88d511f60696072922880fb061c03e8a8914f627442ce808506b6171203ec1870ac60f2c36786cd070a371c2e593d327a223c447988f5129e4e646ca88ab119638a407280f301e21294251857103661db424089c5138625540d2842100fa3d341ee841e89030d6c0d3808526ea278a1dfc1870ac6005c2f1801f149a293c200859d1ca623c447a90b511aa232c47d80e524524dd44e0809b0432021442585c5043b097c12c8e9a82ff0dfc6c1412191ce12741df817f0242) (ReplayFast.packedGroup 6 0x38201bc0370ffe0b643ff871a868f30c42048b4485b30ecc10a83c884331ec41b8421787ae208201bc7ff006e0f240f081f3119e0ecc10a85b10ea20f0c1bf854b068e086410b872b0cba46943e7421983e6233c5dd8e7b02ee46ac32e821883db20ec15e4037855e215493887ff07661bcc08d83c90786078410a837f0a9616c43a8875304fa1d5c09f8acb10be00dc7f38fed1e2220b47f24037876600dc80a8f1520160c142e640378de60b6443d8877217642fc43480371262001c0f690130e22404201bc0371dcd21a67678037860a00da42fd017204e3c5c807882d85b207b443b475390be20b45658753204e08f48074753847e1d4a42fcffb1fda09741228ea315963f9242ac7ff07660f244fe8145042a16c43a8875704fa212e4168ffb1fda0974751482d905a3aec1288eb0905b095c9154757919e197413681f5234a4b42395c1f3105a085a157d135055e0ecc3ab821489e30f541eb803109e2311a32dc6db0cb61caa3abc1f70a150abe3ff86ad04f207dc1e182af05121ca439284f100621d5a3d6c149272618dc39447518b621eb43a887cc90430f544108030868f1ffc86684f723661aac1a3483b8dc200c46e0482f802a009c0bd8e2a890706b40c389fb08f50d1e2418728845f1e243cc831d041608bc0bd8191068d20b632e91aa904313c425a48138d8a4e42224d04308911fbe08b80308f0b061c99547578cb21d5a375c6eb0f0a4fb21dac1870ac60ed23a2c4e524ca41aa39dc0490e890c260c6852086070084984430186020bec39d830506123d948258fa086033e7451d830106063c9c8258fb08e773e741838f24821b043439d473986d21ce41b747eb8fd63d9c1858f268fd70c141838f1e8fd31fa418683091ecd1fa67d883051edd1f8e2d993ae8fc30b9411883408faf0bb428640c78b5e031a3cfc79f04ae09747f5479fa042094c7fa479d830e432486e921711ea0474939469b8b423b2a07cc0f90d3620b23b6c4d917591da604989388ecf1edc1b947498dee1bfc7ca474582fa14c418d40bb8a8e02ea376c56b0ef61fd48e84687822e1bb471843138a8e1a1c894412f8626392a092c125024e04bc73c41259d16049478346159f223a3c0948eda886b1d2c28643fb8c2a10d41fd85568d8715a42ab46bd86ae21a234bc76722251a5600791f68c9b412c326468b8022468a341c6150c2624b233ac5970b0a15a43cf879d0c6e21aa333c4e7195519368758621282d1916027821a81bb082414d829d0d6a0372318c3a722e9189e18483071d5117fe37c867508de1a5a2fec215078109be13781b304f917a60529338806f00dc12881fa8ba3097c2e845cf84ba09f22e5c6210f3510a60238428813b105404e458180b2048c0434577a196412c49644e189c2139469f45758aea137426c8b0e8aeb2c342728d3c8adb34341ed8d2a8ab32c94593436398ca0c1c18283091e710a0e2e782828443088486988b486c30d8c1b045338f062262298c16302f500f601e87488a5f0eac59940b9815e02e2290c5a1210d142e3fd87ee894b16743eb44a38abe438a244c5b3255d08062af820089031684a0f43dd8f720f72222c2991b6d02f605e868a887316bc4834421a63e4eda20fce511b3510662dc852e8813158c7104405831a41121f2c56323050f763c1936687973ecc7cd825d078e2b2c74c43c79f363ecc1228f7e876b16845aa433984660d2218bc7b9187d090e33d886d20cd07362d793a8836707340d9921b048a09347f541cd839a23441288259201107367f08fdf04be3f8a0d9c23d0486199a0d2c4c11639060698781810df21bf47e741819f2a1bd47c941719fb63f3437b8fd8829f16842c041359582155488d412b8dde512a090c3b10dde045c095944b0fc6483a07fd31f00cd030e0b4880c80fb459c96e407b925a0c5c29040338b622652018c03100662aac1d4803100662aac4088aa715aa0de452c4033806201ec52c817100661b2c03e4033806200cc4d080c30f4603fc51b837b142a4c7c4f940ff870e1dcc3f0921e818700c403d8a590066283c55389a1035a2a3c3fe851107a6061c6c7816f0186072431c88bb109a213c50a865722564f343ad922d21c6068c2d98a3700ea31c41a9885e81871ff44d08387245a28da03dc03100f6030c51b407b806200cc4d080ff070a05c41d08fbb02421b2c54f87fb00f5048607f8031006626841c283a11f7606b43ea85ef0bd23ee484186f10ff62a9a07fc03307660792061c031006626840b8921f10aa25446ec8aa7070a487c3b9837510aa28544a889f32886030a019c03100660de4553943913e500ce0188a590722360c07f803115aa2aac019897302e2005c1eb85ef0a1600a42f48a9f0de213443658135024203245418dc9112a2a9c54a817b1b1e1e8c0b7837b142a46847a28a370252062c26386c3034504d64b9801707ae142c014802501ba372444a8aa7152a05ec0b7837b1eae2854244848b1e8a279c71d82cb13950486018897302e22a7c268801700523bec27f8895152a05ec0b78ed281ff00c44f9407da4c62a7a019c0310066237c52c403382e200c4019807d222e28dc3b9838306a2062c07f8379141d03fe8b58bb5107e29d486788e701874a8454f407d87ae142c5418dc900f70de45534033806600c40dc8da913e500ce555803182e2)) (q (ReplayFast.packedGroup 6 0x2d3a45ac38d28a60b941a08369072a4c7c14882330556078c2ed93b100624402210c3bf0116122421040c382d6030a210d0c911e242d43d28b6123360394508838d28a63074142942706d20aec0f182ef05e208cc06b8421054244f410993428f4b0e343d292991133432447890b523360dec0728c031cb60a141e747a5a656061c94c4489a4ae022a1f6c3b30ffa12241f5c2151e69022e1df808b07da1e941f548218ef61fc21f5c3bf07d62082435c0d725692086668858d86f233ca1f5c8210372168486488f5119644ac43583a720f216341bc83ea907b04144ea8441819e46321f5c1b9074e41e42aa85530a86294c52a8d2d0dd6048488d89f71a3a1b9469491011ba2440c1f5931117d10fae26688370d563b2c4b78d0700ea13d41f584408b1b063c0c985530a860e9c86488f5225623cc49f88f1219e16843b98dd90f461f64362889917d2163469484c7107a34722c6c58d114715542a1866b0f3516363d1873d0f8a1a3c2c6806691332954529818b0ac60d4c41b81a712de01d4042810513ba341a435d0c911e220840dc8d2b074e20b46bb87b721260f3a416c351219e449c0c5877321520e0c19a87a1224520860f290c911e242d4867886b113220b445188b5219223c485a818b0ac641d486e8d2d01ca1bac3db8a5514a61dec3f886e52202374441080669147228c45ac3791705228e86488f5225623c485a818b0ac641d486e8be901ca0d4c41b81a712de01d40428d0709ea0552416c37f075220b244cd3cf1bb22e0a435cb9f20ea34aa3d2c7a510d628cc44c87cd185d226643581b9253a25bc1c78bd900fe1cac00682cb0e8a30bc0728885850a4704436c2c10576064c6c5486b96e6061c2b190dd01ca0e3c5188a33185e50b414282ed05820aec32083c103c621a606b854d26864ad242fc4bb108b154c8e047a5908a1e943f78ad5153a1f3463447efa19223d489581b9253a25bc41b8ad518091e961c890c911e2433c1d987730f4a0f0442f87a30fb21b1410a83910f9a1fbc84b485f95360f3c3e6c39126be06e4a168285040a0bac14d80d901a2109c31847a58ee6432447a912b03724a744b78837072223c48678c030f461f6436287cd1802131c13e87a517f11f3636290c911ea44ac0dc929d12de20dc4e4839126be1f3413e484590aa217c422818b0ac64374072885f071e432447a912b15aa21a460283c103c637dc63448698316158c1a98837034e25bc03a80851a9213d40a880d718d1217e1c790c911e2433c3b993cf0f461f643629263173a131c5cb93b1016521565cf918515aa48fa422cad5174120b68c28ba090434d3c84b86b522051f361c881b9285a1abc95a934f1c8a0bac06c80d11c1a01bc318472b8722360a1f6c08b07da33cc1bd8c7c87db432447a912b110a32ec1f6837919190fb686488f5225622143958cb907da1eb686488f52256221447890cf0ac61dcc9e787a32576131c8f08b6106fe32bc3628c1d0f4b045c84b472ba19223d4895888506c20fb656a8cbc86c3158c0bf92ba81170efc395808b0f990b861c183510ac60d82045c08b05c10ef63f9892285c31d6c5908c2e81170be48b0808b05c20fb41de4763a87231a21f6cf8d0eb62c8463443bda19223c485a90750f622e844cb8999169e1bac35b8b21050a435ca08876285c30be48b0808b1a5a3e345388b828117062c86488fd116623d489588f1219e449c2b18773279e022c1a8924b070642a41ce81a7123e05a419a83bd00bf1e9412382e100bd022e3b987b1219e23542d98a5314aa34a45c181b9074e41e42a185490aa6064c0c78dc921e247542258d1d0f5a022c0728d0728ca0fb404791ca8f9b1cac3e68cd10f9f0dd463e47cda19223d489588f1216a2214646907516c250e460e472b8e560efa3d6c6cb26491d4631b82c28e5b0854836472ba36e0ecc24482148aef2dcc6ef8b608a9f35dc1bd8cbc877f1cb4a1385771a261cac1df8b910a9e06a43a845778f5a356c2a7837b0aed1eb692b854e8e3701fc8d4436186c20ef42b792148a9f3144670871b1a26153c65287cf050a0e3c96e83690f621ff43e694572129153e14287ad1aba1dcc6ab8a8114fe0e3ca16923b05b60bac4108bf5040a4d3c14d868f0a9e2e440dc943906de16846ad87a1219223c447990cf127e1f643e286c50e7a425c19180492085153e3d68d5d0a9e087c70a92f1057520861c787ad1aba355c9e68d831ab635642cf87a310422e444ed854f01ca087c15d48219aae07849ea896e8f9f0dec6ad47ad95aa1cb638d8d1281771edc0dc85c3075647c405d908e8e371c6c3964757916e4d3a38dc3bf172250e462843bf9aae0efc8c88d5c877f0efc6ad8a711aad0efe38d8ce10ef6355c8de8d5927da1bbc6a884cd077e43ba3a8c71b1ab51cb61bc8d5a8e570dd4652471b86ee15de652931f18a10d868548351108901ee03d8576817b02f41b0407ba19601ea388d2ed11fd1b5e5e0857311811aae2b28085130915de97685771c96149a05bc1f703f202da32ec29b04f91736025821a8a9732246478c8727063232204c1550082054a157cd8b057500de01b82af250e07cc35682a101a61ffc13c913502921eb409d8729042e102472586d70ec5102601b82af0ffe1ab4150913502921cb21e4c6a70d564814894805123a64882070c00f0032) (ReplayFast.packedGroup 6 0x1ad49a1496da6ae39124b5c1e526c1259683d934e92c70ecc29143b18b4e45ac6cb84a283bb0ec409592b900621122095c3b10256045c2aa81dc92bb257488d43f787ee1a8c844495d875615548e0495b853a17341504959853a429c15049578a2205f41d981e502de3c9c1ab835116b125565eb8bd3012e2f524a9c1f9002a009c0f98320850310ac14049518dde00c4881434f869e0d2c5e44931859a0b24564452f8ef614ba491c3751905241e0b9874290ab2154256800c91f70d447d947a5919a1e92473ce0f0a9923367c6889986f2310c1e74813820e3d423d6c20b27cd1aae26486aa8f4b458c3d287ad102521565d1800d1057062c67f481382de157c34390c911ea44ac92587f986f22de23f7c37506f22d9a3e5c37b16c51eb61d981e511cd1e964e383b303ca239c256878386f233e234dc37506f23302343c379174903d6660931f19f102a62d384a307b605bc260855b254a2b440df85350b4e128c0b7916b07c2068c1ad8087103a20ac05480f48b6b16b499d45aba87230ba2d1c375196d16261bc8d6e88fb13d40dc9079019e150c2a9847d084d15de98f8c688a9f168c0cf45198d5602143e588cc88b7116c34644758f060d12211c4d909a6351a1f6d0ad147a17e21dfc7031f890e4e022829a86c30d6460b41319c6213fa05dc03703c644d204fd459013e04c405d8d6f19e612a465d40bb87da16d421183930176027c098851906f6153c1b08c7c8727027c098842303724a7428c837b18fa32e43d6857708ea32f204fc3930262108c1c8809f19e6360c0dc83ed077e4a744b784a518060f3ca1691570f7616aa04fc4230722360c56a83ed077e0e4c86488f1219e04c421181b9253a25bc2bb942d050a455c3d085930f76162425285ab0fde30043b9809f0fb22fe436281171c6116ae142934f040a1ae430c829b0646012429845898b261e841df81b9253a25bc26d80c9219223cc49f88ab0ac60e449af85ab146633d40068693013e11dc3e28ce70af61cf408b86871c622efc8e082bb215a059c0c98e271b1515de4b783ed077e0ecc35f8ab9042a2eba05dc7f901750e4e6b7813108460e441f685b5077e0e4c6b885771b0635b22bbccef0ee61e8c0dc929d12de032454a839126be16ac34988d31ace045c63191c1050a455c2a1855503260b0415d87bb0c824efc6c5439383724a744b78d6f077e1edc09083931c5e455c6b384ff0d7e2ae42628e6082630fb421183bf227207844b780c922b6039447d84db20d223f441a813100fe15dc6168c028aef44e40f0896f22b6039426d80c920d223f441a813100fe498c991913903c225bc06481950b122fe48f48c008847241c2b190c911ea44ac56a84230d3615dc8c2923f06f6490a34dd26307da0efc48390c90846215447890cf071e1a6c3d28b9d16e62d3c04f8773050a2e5c8f0881301651e963d180b7071e4324479893f109223c486790b50ac616ac0d6818721ba3af40728a33185e0034a1682850d26027c17682c105761f1467386410e7a1b9c2fc82110a9a03049c383228d3702dc1c783ed077e241c864842310aa2b5447b89210ac62e8454e8cf51aea31a40c390dd09b21a4ca16828501ca0bac16083c10d8a078c385876d11fe3014130869a8847498c1c6890708462a6c54c8b9f030e2b6465d932b1131108e4838ad5219223cc491854f0f460fb41df838d11ee248447a912b119624fc45588f1219e158c2d5877f0f4a30745b08cb9050a061c86e84d90d26027c07287c5195e396c9ba873d178e1b14211876d193619249eb492387664c7c48dc2150729241e5cd88fb19de35bc0d68bb315aa35c247fc2051b864d2a47dcd6f06f61d4c65b44238b56021432781a308460704945920885cf01fc09b42e39cb6251c171828705ce4b3245ac16d17b921b62c9859522ad1f368e2800c8ea74c7c63143ed88c2022c1f687530ffa35bc28c8a9515264684631839103720a14a1687cd01fe0bac821886d22e91fdea1c8c628ea745341f6c46101162b546b883ed0ffa35bc3a9851887db118404587f702fa32dc0b6837b07da35ba3fbc46101161d4c6b785b312451d4e230808b173606b45d988b519dd14661bd8cb688b30e5c1e041b38ea606ca1ccc3990fee1462067c0cf08b206f407e93da91f30de41e748d1822e00c41d388d126be410a468c6af01b23902319d4390c6522c6347934e912f480c45845cb8c2e172a447ccf51b9a33ca35ec375197118ce1ba8c1c884312ec018422f8dd64d3c99686b50d4a18ca081c4550dde223c9f640ff81b24d92045c4210116222404584210206079435e822f112e03fc46888e7874a36ba468c8031f6644441ad8c04912f4b94696879d86f235da117c22f01fd1af6210808b02061af438dc37506f232ea35ed3591a5508be8c88379173d040e1df88890b661af417281030eb620bc8468b2123160c6c358837f045e46144cc907c8d7b07942eb817d0e3634b435e8cbc8e371c6c8c886bd16c11c6e86488f52256158c6468b8302da061c86e92170f3a068c07280c126fa25ba255c37516c1122626684aa85131a9414482a08843122404584210d221c6c56a854e8e3744e48ad81e1264625bc0728c2d0e36158c97b88f124c60dec65c8caf276a225a38dc5630b4232ec601816d06b21c6a210c08b077e22d421048c1a63e))) (q (q (ReplayFast.packedGroup 6 0xecc40186350cf21a841d9881318821ac233cc8cd0cf120f63f987ab177120ae25a803088fb0f6449a421786a20d6c5ed40c78152031c23089f708fa15a410b481386a24aaa10bc5af020a033c1d38217238241fc0c987f9005642ac41e47f983ea07dc15d40c78152031c2d984610b863e340dc87b108fa14243ac87a5a40a12348464783a5be057c4b846358efe1f9a28cc4f527e1031e05480c6890f0de4664429f811635ba083c107108a204a063c1b90b860ecc4b88105222e0e9c2a485530326063c40980c7053e23e223ec08b1ae10a7e01880cf050a035c16082bb1c2e362c320802b259a42c41038151090e0a7a063c3b312e2154c4098031031e064c0c183a7222e033c08281b908c21edc375895d21221b9423e802b018e022c6b68d6f19de35146b383510992159428c8bff259a0dec65b91011ba21eb2063c3f5220a031a2dcc2db0809154601892ce86af16e48fd431986320c6a1aac101259e383c107913c86771abc43540a9815218d419d87fb0d9e14440be83b303ca4a5219dc0a90c6a1e9419d83570aa20d548c8877f20e623d4895816f1d3e1cf48f5837912d62e3459f8085034115463d2863506760d5c343838506f222ec1ad8c0887730214746435786f220aa19dc63501521e94288855106760d5c1dc866b0f050ee68c8895686af44442a887a50c6a0cec1aac35523221fe219dc3b303ca144419d817d02de3c9c1ab8f2316d20ee48c2433ba2220cea2a8c7a50cf202a433585110aa21e0e70f83a12482229c4a345518c6a1e0c1aac3790aa10d3e1a78bdb06aa31fa39ac83b07ae1cd401848c786f225ca42ac4db099e337a33cc3791af918d6054863503721ec43fd83b302de21544638ea90e7a45bc94883a320e623d4895867902de3aa439e93ef11ce462461448e7a0e623d4895867906ea31e2463c63510aa0dd4a1c8c1e90ab02a4367c3b328861fec3ad91870a4518d642a863506f206e41d983a312451b3636686cf121118d642a87a5118e0dd41bc8a1f143618d2463c3791afa3324457c3572559215605483a70f4e0ecc0f48dae8fb7459474f47a78766041410b86b1895a23e2350c3791a0114c6142820f053912b61d392a303f2239a1a3c77324b90cce1db875b0b664234358907d0d4244a4330879a835f0e0c5d18c6b2386063459088ad1abe0b1c4d89023180d02a605487db035e0ccc1ba8cbf138e2d92199d43922fd06be19980a90fb6144425681ae866702a43ed87a506ea0d1c65f89c706662d921a3c511066606be28e885481f315ec2be81b1035e4c4c07c42e7974e358c0c689b0815314c417380a90f4a046c1d981e90a2205f40b787a720e6271c47a912b0cf20d1c446c37516b11e9e0b7851102fa046c1d981e9059a1e9c1d08f2926de0e1421a47a786760dd44578c7e8a630b9c05487db0f4a046c1d981e928720e9c89c853120e623d489583750cf2304a298c51102fa05bc1ba8f2919860e0c63f42e781521f6c3d285310a220b9c28ec3a124890b9e166833b111a139483988fd106a1d6c08d83b303d2144445789c70f4e2c8428e8b6f05ce2cda446c33b0eb605bc4578b750f4e21940c38b211362338a298c7db015212b608d83b303d212b228ec75b081a081434285310092010c14d8daf054e09b2256cdf5223a06e4a1c83a7022e150c2aa803112f6258a21ac37516c50ede3d8877905da10d2054c7db06ea1e94288833301520edc1d092451566271c57543b7876e2ad44e38af6876f062c256835115a62aea054c3b30f4a0dd419981e526e602a21a3c3a11e520edc79140a987661e941ba833303ca14440b7855f068e0cec45787a719e23c8c0be80a9035a0e144e39293250a21341ad88490a3a2f6a054c8af02de2dd45b7907309b2462447888f311ea3e445b688d51092195c89584ef16e21b2c05447a7968a271c618433b867633ec4e38b7a867712b41a8833a868f05bc1d981e506ea1ef43d2851107760edc16488bb06760d1c3d38b59166e1d6c1028f270e7644f23d3c18b15a6267c4cd8634868f1e9445d833b02de26044be8635068d0cee5d3930716f50cce3d883b3037250e41d3897107460db429185430aaa25fc16d8333159a257c4bd4333866622344a783b312e2060c1d387a7020a0e0c3b987df06761b144634333866619e24bfc52313ae304c4bdc7b121221d6c3eb836f0f362106148853c8f4f0ecc88b943912e231bc61b818319fd0c668bb83188e67098c38646358b7614140c5855f0ee619e441f88e507060d44893891f0c6a2ddc19a87331082195c86785a706ea1e9c85448af870619e41a888ae92f3034406c842722e925de0dc83a7212525ce1ba8cc8905735f44e38baa8fb720ac3d283b303d2200c89b451d840a147423d46798abe27aa2a8c4ad0ee60e0c2dd85a70a0a269c4d5855f03162ddc4f58351107e21041ba9127219e239432b891f066a1f6c3ef86350e6619e42a8482b8f4a20aa4b5c35b167d1e9e3d3855090570de41ba83b3100620ac88b83a112d520ae1e7882b12e6156c83988f111ea433c8958975138e27ac5bc4975850a0ecc0dc8105074e41fc9af836f0e72239c3d090a9148525ce1d98cc119f22a8c55388e7095a2e92473c285037204141d3897120fe0aec1b782c10326239c32090ac905734044158d7c92e306e41d390788d6b) (ReplayFast.packedGroup 6 0x31e019801d0152031c3ea829f06f2104c163429f8faa0a7c1a08686818f00cc00e80a9018e0a7c47c8379058e104c3bd87610ad237443cd83a9267a4fb49af868312a10b1e5958d7919f20b341a88928818f00cc054829f0aee0de41fd8baa803b00cc00e80c7058d19962b4875d0cc61e52319c5690eba4fe2202c83b147d0ee6142896c858f46f435841a986f61992063c033058e00748de8569076609c43b080c70efe18d421681a923d607943318723080a05540ab80e5018218cc0b383b9035a466c4268849038623e406b848087730ecc0f2877f23d60de459f896b07722e32319c7610ad20a9488c8524880b142485290b2818f00cc00e91bd018e18cc17c91bd00bd031e01982c7003a46f434380a910ca06b4063821706f223e46be8a0f154633e40c38285248e247c20283470ee6087c16d86c5210a0afc3d0835503760dc2063c3b3018e19ac492877d0ef20de447c8a0f0ead1d9e3fa880489430dd41bc93ff0b42320c2508cb48e170da494f836e8ccb31fc8e28cc2803b007401986650d631a6c3f785d986f246440c385d91991199600e8033058e1a6c3f783790cca0dcc66246658f6e1dec2b18187230a17641bf8381144228743f88c830d8a1bac88286650dca1bbc18b8cab0bf232d463a83cf19420a1496e91fe8ccb1edc87b86ef006215a42d7910b0f6e10e49e4938b263917163a6875d0b1900762e282c700660ecc00e88030c6a0d04319c379082746448c283811a010d061d988030c6a0be402fc37916f2017c5d5401d8066171416383fb003a1d843bd8569068100761bc877b0ec209c4864918511ee0dfc1c089212422290400686ef003a16ac3628ced17be133416488f90e16084434792da87f71dec3b0856906821dec3b0856927da1b14377837916f22e644d490c9102616ac4788167087223542928b9323620fbc5c6401d8ad21dec3b0879b27da1bbc37286eb11c23744284931100ee14f4319801d002a009c496819908260fea2e2c2c7006617142bb46338b0e16141d490910b5517161d981e50b8a200c31a837911f633e22e2c77b0ec215a42e28341885a0b941d292070682514c2d582ab0d06161c3b345c58ef606b43b0856906f233e46bc8aa3030e0e041a8885b0592302498885ab9ba216364a893ec8aef00cc34344b586e632f21cecb73115e2d82163c0a9058e1c6a1b9c1870bb10b1e01980a9058e0e74972858906e62e7c8c88d7686e723046e68576858f02a4019839d0766162404582c71006118498f86bf03ca3f6455c83ce858f02a4019839d0b12022c23082e50766481c1d28dcb03ca1b04a2981970c821edc37286ef05560adc01883732202067c6e882c709f610221cec3790739121e4478b72853f0de45cf8d6f053e33cc6b985a109b24af483a439d973e35bc8c98cf2858f15ac3bd89530f361994881413383f241c2085c3a7022e211425a40bd8ad21d8493d4033873a02f4054810b076600cc09983b303d244e42d5413387661ac4019c03311164814319938b0d1601442e2410b873a02a405e8783058e1f543d28379076607a489c8a4115f625c40c1810b0bb2320a085cdf5022e00c40728111021644e42d0856907661d842c6848722ba4eac152885522fa04ca3d2c0bd01520e743c183b312e2060c1a890c300bd1e76166920a8ec706e41d387628f070b1c34d83b303d215a43b0837911f22a8c553858d874e37d40858111247649ea252c37916550b1e38d896f0b120b1c8d0858c858f022c83488fd116623cc45588f1219e136c06483832152376416383751c360f3c60188b1197511fe1ba805e873b02f42e180a903720e7428484a51f1a1ec42d8875911164814319859902ce0f641ba8db90fa2330c578850b08fe16846638cad09ca48344614763a12245d22e2c42712e1129605480bd073a0dd41bc88991992468468087611afa168459883b303d20d440c592811a9e147c6b280c909b612942e28c1100ea121c33789371b764bcc76c44ad8a1210e42d790ad287912363be9129215a277a22fc4c1272e4a9a189c313216218fc2ab439d873a3e343b1439d86f223e46218d7685c305d410288ff1b864d4202fd0c911ea44ac47890cf224e158c3b9838306a2062c1708813123e42a41ce8335034e05a402f41a98efe15a4a2440c78ec215a46da87e6817b02a406381a90ad214242e181b908be1e0c3d880330b621d644459205095a36e496f92e10fa201440af836d04324d4c24690e5244202f48948e468f070de447c9117219223c486789748c6700cc25644878aaa1d8445188030fcd117e0dc80a9018e06a42b485090b86121c1ba869b1426285460f87b10b621d644459205164216643e892df0d16014435986a302be48848948e4708bd121e05480c703520de45078486895b1d840dc85090b861ec43ce85b10f49121e3b0856907660e9c4b884ad26be064c47c879d222a033c8ae41a9835218cc24341a9890e06a42d584870d6306e43fb90c911e20e9c41644878e360ecc1bc8a9b0d61031e06380a9119a121c3de8a510ec6222c3ac85b10ad20ecc3c1879d8f6206e46dc85c30b6206e4284888b240a01443ac8569076e423491090e526a644a42fc86a18cbe1e6a33cc4d32789121e46686790f4e121a33cc8cd0cf2121e34d91170d42062c1a890c3090d19e605488cd0f3a)) (q (ReplayFast.packedGroup 6 0x13546a9448989aa2c5207bc05901ed0f6e5ca8ba107b62e3a243c3cf18d61a4c6294485889a1b2c26185bb118a235c4a48af5094d0eb602083ac88ff091c7f243398f120ce222dc6b5263510d697092df03222ba2157c28507424dac72d8233076d0a1e14382af0581108e06b933688270e1c9e543fb822e316a040c0811586021457e4081810201fc5f14071a15a01c21fac16702de4f2404f43ed899215943b986cb08021b5a1e4c63f1c8906d60c781b520f10b7644382dc876f0e8414292a3212a0bc483d895922410e760dc8630870b4a8c176828503da1aa429843838d9612221c0c3f509350de611581ec80e301c41b743758ebe4c421b9c4c5168d06be1ea81ae86d71ee43eb435b8b4e128a1a8c04d09090d3ea10944483af1d640eb4345a6be47521a0d42127cd0cd62b08c748667203c13c42e79d923cdc091889085c3220422342c989960012163c83b2746101214fd2a3050a0bac1aa82c084e3109c3b141cd82ee0732136c227249e42ac976826c842f1b54146845a835f178c2f9873482b70f541eb8420816b1d6444585b10ff645143d883c90f9101de1d0945300ed02a6856836b0bf101de18b83a11c321f84119819f058d017e0c181a28067067c256401d803a017c019888b00ee4e2c28540778ff6374a019c01d00be02a4019815b00ee02d436785d704e1056e36784aa816b1b3c03b839d21fa085a03bc6cf0b45017e00e80330152017c05a807702b606bc3bf888b0eb216c42b492e1271648141e980510d16249c8c2837f068906be1ba888b240a01449fb87590b6215a49708219050a2d0a0adc07700be222c902805127ee1d642d8856925c2056a03bc05f0d7a017c03b81af0bae022c2d084d9213e23c41ba8cbd183a4e642a280e50d8a4dd2138d191096906be02f84aa816b00cc00e80a900be02d40d7883d1116059c138919106e6204c6424271902622320d7c43526da06b40d7834f06ea31fc9b88bc8835f1ec4445920507a61d642d8856906ea1f445098c1f26a61a8c590912f2252243a0adc3751c9a086205ac05f0b46168404584ab0d7a136484f88f1216a41d43e740778b46017e3ad805f00ee15a42d8888b240a10b43b2868302ee02d43ad82e5053e1e6205ac88b02ee15a43ad842d0eca48148fe875b05ca41c419940778a3a017e05a807700be0b840ad888b02ce46444098be106b64aca0adc88b02ce056c1738813166e4324164835b1dbd056e4458167035e05d40bb85690eca16c42d0875b04e20dfc1c187b1211a262459b91d526a6158c1ad91a911de02140c18b6d02b62d14351912885c30ecc0f282e11b5a4612170cdad1116059c0d782e105cf204c00642e1911648141ec81770ad21d942d885a10eb60b844c483330ac6432484691fd16de23cc347879b09b222ac3b5928312890b864458167102506be4098b7a80bf01dc05a85a10116017c10b8b73173a2e8459d84d9070606ba02fc0b500ee017c10bd1ed2309017e04585a116e62e744cc899717421dcc26c8383213e23c41db90cf0fbe4a843628b9700be2d3a03bc7ab0fe62eec1d981e510220dfc05a85a1011601dc8c28b73173a2cec26c81af912e463a03bc08b10220dfc3f9875b00ee108c1da88fb16e502d63ad87bd0766283c05a81af0ad216c44459205085a1a0c0bb82170a460a7e3ad82e5211a2c8418d86a3244207cc32f8b18842f222c0bb85690eb610b42d88683240a19848fe821713de0cca10bc6850fc607e48d541af8ea602d63de8a0f22c60a7c19a8865035a0ecc0f2888b02ea05dc0b382e7016a085c2918187035e216c3ce8931165106be0d68187235e1ea4426884f0a5621248959085034215bc03a81c3018211e49a340b585ce0cd443280b5035a222c0b385690eb646bc426884905c220240d78a350666338a0d7c187035a1d6c1a890d9035d0b8657b8adb06a216e434240b5866a06b443291af109e44ac1d981e51116059c90285b10ad21d6c138908d0c3602d403a8093034224441a88a35066502d63d8888b02ea05dc2d885690a1250849a382e1066602d2173c33510ca06b444581670eb635ec67d8aa918de06341a88b2110b60b9c1648b2d05c2302a19ac88b02ee48142d885690eb626745a883b7211a2c8483d92210efa1a8214fd1630f7a283c6b68b9b152633bc8f68d7123860d1c45686c50d960edc8c78d6717fe318c02fc9650efa08ac33093a6803b017c00e829f066a4b942ec803300be0a7c3f74335853e1a6a163c2e51c320e840fa83ec803b017c019801d058e0cd41d981e70682200c3f7923d118d0d062d0877f0f6e1fbc1ba837915de481c4a092fe866b1a6c163c05f053f4c7c47c40c7900618d202fc01d006602a402f829f0fde1a6c2d0837506f21c6c5108a1d15de320c1c09075216a23c413f8ca1018e231c1a393f320d21b143338cb4818f1dec3fa849d018e1bb214fc033003a017c3f7829f0b420b1c1ba8379118e331457793fd19050b1e3bd837506f21284662429f80be1a6a063c6650eed017e019801d0152031c17c829f0faa017c16385690ec246441bc8187035a0e140e4884f226244ac47c84a519f20d443b98bbd066a353416d851f1ac226c40b391130b0a436a163c7d50b1211fc243405f80be1a1a14fc379053e0b1c3b384131af90b1e1bc91bd1aed0a7e5d58767173d) (q (ReplayFast.packedGroup 6 0x3044bc91cd0d1e51342c4847b126e202c2bd8d4308ee325a03ec19507360ce457481f9264600c40dc807d0eba26ca19ac37b066901f68ad819507362ba42b4877f00fa4b8219ac1b90736432447890cf00f2017c5788aed0f462b34142833515c61ce4263907f022e2b9a19ad15b264603941c18ae6865708242fc420387b224020aec28b0e71052e49c8ca28243068c5ee807500fe327c49c8bca815b1e8c8f087dd0e1214dc1c481a30aee22a203cd11700f2080c056801d0ac6041e86488f52256377c7c681b480f302b4101801d00be06e403c8121191501e602f8203003a02b44fb8c910ef6446c3628f8d1926432447b8921020e32243b686490d26136488b8c77075623cc45588f111aa16840898079066a11341f980e5191a321c23883ff258e47042b483d92586052c21f410780be080c00e911718ee02b43bd911b0d8a27dc6488f8d19260eac8f981b90f6e170c0ae81071915057600e90c911e223542668079191a14242b485af0b32112c25884a7190e0ffc27a851f07d21aea03cc01d0316432447a912b11e6195c47888d511fa158c5018a070b6e05bc74f8ad306b61d0439f884303461cf401a8bc3121e321c20b84b100f21dd4195857b089e11440ae8f4c84070e7c05641b586f6335a0d8c3a70581069e334927c815b158c46f805f003a432447a912b222e069c0d88ddf06f602b466b41b1820a432447890cf00be007463b8773074e06c40568c92836300748f0946100cd06be00e8c911bbe00320d3c01d192a377c66c40ada872019a040cc85070631ea02fc5fd287217f462190c911ea44ac2b185fd00be00741d181e9227202b41d38971035e06d44bb82851bea4a8c9af85430306064c22488d10f72045c10783850a6222dc14d822b0c7a04e49799423010213f40718e91034e3a2c12f8dfc815b017c1d181e9219223cc49f88f10bfa0be42d085b7003a200c70183a7036a25dc1428df526be1e847c38763005a083c7b8820307fa06c4056857e840721bc43890bb113e080c1be86090c1a1f121d1c5fd00be0e8c1d38971020a06bc0da8977050a4d7c0c987b90582383c2a6883a874706e42fe805f0b860e9c4b8930107460414142923b26be15240c9936b0582362c11583e72162034c0a484be8bfb007402f806688eb0ba423a45d79a020d4c608419b803a085202fc72b15aa17f408d85d70bfa432447a912b00be4684006883703161cd42b1839b003a09f41e0867503462f7403a86790336085233cc3d3127229da33ac16702de027c2b4819b07a614922fec05f11be175c56e405f8e96017a07cc5a101f11476123851c897f168c96a449b893612fa291c11b0a45085e3dd82168a3315ac28c45b9813e19e22a3c7790b7112763fe919c827304e424e44a5891e12920d7c5f7035d01ce40c8072858f1fe416344058ff21012246c5470919162e00a87ac88bf162c33a441f82b6107a089c59d08bd017e08987650e8a1cd4348839b003a27fc02f827d033617f23b2c8df0bad1d160898735079e0e6c9af8691219223c4867801d00be09f41e08215033600a41eb80170062275c3b1885f0ee637aa0cdc569073606e43ab935f026e155489491c10336389a09bc36b0a7a1e6a02fc4e5219223f441a88f52256158c165883700fe1d1409b80e500be30aa089c8df0226175c570411391be044c2ebc9770b1e0e6c95182eb10da48ec142935f03721a442e187350ebe1d8c8e082c1057615540c98d8b0c820f9c9a7890f2162175c0854763822e00c4821475f841e0c8c024829a8227237c86488f1219e0e6c00e869103720f3c4af8acf0f461dcc26387d915ae1b1408b885f251e12e483f91c10b06164c22a821503260d1408985028eaf1eec91a46c381ca0e0c3614753818247a23a5c39121f5017e8e083f500bd1cd639e87610e373a7c04f44178a0a05bc1ad88e5082e068a38cc01d14b11bb600e8b8a82d705a40b58f4c8daf0f4c8ae41b383662b1442546d5803a2e12367c01d1a711b0e08b8b1e8b570424868458d8ef616343a785aa8a27144c7c7447d810a137c327914e884b109423e81a28d7b097c1228f788d63007469146a1803a34d234dc01d17111a1e627927918511a166cf82c08d07157c0b781a2850f1fe4143802a8cf300745c14667803a2ada332c01d16f918fe00e8afc89c7138c00246359d163e4c12d8f6288934ae42244631a38a2bca310c4d12849181e26c8afe8bff061c2b190dc8be7167433c4023a0f6008a2ecc1a51651175e2458502897f37746a58d5f097e35a22ddc56b23f114368d5850d20f5126e69d849a8b7315a43a687948b4f063ca1545a387aa0f5c415454b82da152a199c74b0665008e011907d01bd16262458ff287ef1acc1fb45818c0e1be408f85ff122a0b522bbc8b9127515d600e8b068acb018c84e4545803a2fb2295c01d1a5d10862f983d712a21082291c4e30ae9138628486c2892f07cc27043ad8b86125a0efc42703bd01b61d6827680d30464036806902311476870936288430f5421043f9882a0fe2270c621107512d621d84b484d3019413482d2896b1c6425a42d38082051c16944ab8956132626d84e0834b069458b44b58c6e09ac8df44ab8956136458844ab962e137c58644a58c364462251c581103e489a250c8651a660e1c669449d8082398a24dcddb1a82) (ReplayFast.packedGroup 6 0x48e2043d263013e021c071805503c645248c240e380aa038c55e817b8eb612746d587fd279a44cc46785b3273d038e56a8055157e1e8c0f18e9f0e821cfc1ca805d1569021e043809f01c616842ad907311e6195c10b8ad5071e09d41e187fd02f641cc47890b5030e487447a912b11e6195c2ad85a10b6e49b439a835b15a60f642eb832f0ed2105c6a7417b8ab6061c86e80e5071e41cc4798849035a290c23d80c1079e50b49b5829f0a9a4ad4176864108b5038e2d0809f0ab6021c83988f30cae085c42481ad15aa09d4071800d24da05bc23d88430182303c1f38c7281c7168404f855b20e623cc32b821704ea0e3c1e0884911e206b456a82f90a0a16dc071817b031a437407281bf033650b4142829f26d60bb417588ff0c8221a40b78e9f08f60d6c42187bf12862fda0dfc3d70062168c6f984eb0db20d6a0bdd07311ea44ac4798657109223c485a81ad0ab600745228a4702de46140c38e9f233611ec1ad81bf07161cfc01c80a31152220c0ee880c81c7168404f855b20e623cc32b821704ea0e3c1e183c10f7a23dc49088f1219e06b428285b7003a378c3d1857f049e0854225942d050a0bb4175817b053e0d5447f86c526d6362c8f0800b0c8201bc98180650ed621a40718557123a16448ab40e38d8a15ac3c88793064608442fc931b0dce34ec27d895501c6378412e873282f750b4175838f003e0f5400b803102f6042425d873506464dac1028d8a84eb0e3c360931f21f208cc15585db05520a440ad9100842f07e40f98318810f085c56a809f0ab601542d085b7010e0e3c1e187fd175605bc5bc85c90ee61cd40c5884311e223cc47a8b3f0cae44ac1ad841707b21da45c64087842e2b5404f855b00aa16842e488f111e6433c32b816f1d3e1cd41ad87410e7e1efc1e683d904ea210c02e8b410ed22d5c6fb83da80bb156c2d085c911e6195c1ad88f5225605bc0c581a3006a210c1e688f1219e141402a85b70ee6105c3ec88e50c5e0174043881d1046101c36589a30d9909d61c7882f15aa00745bd898713162d14a168285053e0bb4175875f0d8a4b3c0bd87dd23c24dac19183890ee2190410888a90bf219cc85c42178e6a4c7c2ed4203830e105a0eec2df1029076674f874120e623cc32b835b02de1e8c47b892111ea44ac42488f1219e156c28285a10b6e15fc23d8039014e032c413882511720f4483b83e30d8e47843848537083a068a0dac8a5071506be45b8217065504d61bd8b0882570dec69a4121a3123222083c4e50c0d02d62678d2081531e3488340818736112203ec6f5205901e69ad8f3480bf1df48f240558ac601f402f8081003a0154083405f80fa02a40408079003a01540f4805f0ac6432447a912b1bbe289c5148121016a06d2090c01d02fa4a5c1bd87fb19ad02a603e808102da158c03c801d00aa017c86488f311ea44ac6ef81af15e6139403380a906f6335c3d88759240a1f8c1ec866d199902a600e8055010201e4033805f03d205f494b94391005020605491bd010102a602f805500f207a400e807d18ee02041d59465026a0adc05480e51582154c3628ae5219223d48958837178623c446a8a05141204ac0ee9105191650d42498839190d02a600e818b02fa32340b78ad30a2e3ca2040c3a700be015400e807903d22b9486488f1192a01f40408c9111ea44ac63b8837178619ac0dc8a05141207642a185550fb6323422480a90b0a1c42074ce991f3604a477140a9803a25dc03340819bea039408b8621191501f602a807901d101561cf805f00aa020403e94130ffe007404f817d02de0faa040c0552872015402f83910f6200743fe941306661cb203ec7ff252218b439e85b10e35015693190c911ea44ac2b1807d1bbe05b402a81b9073623c403c805f01020d841e7828501523404006873920fe039408b838319d902a68ad932301ca30b46068c1107062ff2040cb31165e2bec361915a80fb015403c805f15de498c8648cc900fa23c48678cc5079e320c0dc839b12ee0a143d08739098e0f7c83f407da19223c48ad932301ca32d4310872b19890156931837b00fa432447a912b066a017c4788081106e06e41cd80790b8601545128a23179e30944bb828510da1d5c2c2858f0f721ce429e80210026063c83f80dd022e26d411582bd04ea16ec189405583720e6c86488f1219e01e402f85c30f461dcc3ec86c50242045c94791c120fe217c0ad84b90a8615242c1859308ba11544369091084e140c0cd90ab23fe0fc402a92c325be0c5432f874d0151048686488f1219e1e8c3b987d90d8a23d48958837031606e41cd88f31156158c2d08031070a027c1d18cb31796133c1fa820317ba048464c83d907d219b465443f5942e1d743a68757184217e41158e448407059c2b483f50a4a080c65443a38ad200c43d187730fb21b140dc839b098e306c5e28a0d12ee0a1496e87b91dee0af4889822b0eba01c21c2d0c911e2433c3b987d911ea44ac41b818b11e6195c2b185b702de3a7c1ad841703461cf41ec8c9900ea048449c84c7178902060dc839b001a304c142873920fe039408b808080fb0cd402f807d22b60e6c0ca877f06920aa4616833915d207e4177876305e24c8c0188111227206e486488f30cae22ac424807900be168404f819b1d3e0d6c038873d07b21d5c109829b053a))))) (q (q (q (ReplayFast.packedGroup 6 0xc400c807f1366084c14e86b50c22186430d84ff126e126c00240ff806e509c1cd8d8315aa01542e192e312ee0a1444285850b1e075408b81110406017c28080ff19b62bdc006808509c503fe1cd8d830a0225dc3d08ad500aa03fc0ec820b059635a46a5807f0591082e5948b1b07da2c3a101d0b1077103fe4bb87a10b1e0e6c9718757254602dc6c18ad500aa170c07f820b00fe0d4c75541118222080c998420b96522c6c1a986cb07da409458786f100bf15ac02f40ff80620a1459681851af635ac1a982eb09a20e7480f80ff09fd080e09c839283bb061c427912b0d05076659682cb1af502a605490b683971edc0cf836e837f09347b941b5806a2e920adc63502b63a141308f6a82bb06d40ae942908fd06f614283b91c8a39ac07f8234836b0574751823d1d4d057675894291fd900860de802102b906a61c993ea83370dec0d48b62830b35f41bd8cc281c30dec5e4402598162cf45ed91c518110066575837b16550046012801900220084070415b8c6a09541298e9082a304049678e0f042644f209fd2e1125e4b7a07ec38f016e509c6d382850786078c96e83690ad24b843a6875d0f161e3c07e813f05ee1c2c4708165215a247411583c8827f396c09f893c81fb0a1496e89590c9a44f406b813b1b0901ce0d6913b06fe360c02a8073006d038e74b87c31d2503869af8b22817f158c0c393e3259502b63aa8dd080f700c4084819a80e7496c05b838f034200d402a856915aa1d840da807b017e0384148807322a60c6c496820d07a602b2039c38f016e038414887610ad2496c176807306ce0d9407183d311c214943c68ff881c702dc1c780e30a7a3fe205fc7610ad20e3c1e080b7045202fc155828f05220aa40ad813722ba389c89440bf845208ac3b0856925ba0da4496911305da0bac039831107a60144967915d0066067c1a291fd0b2609dc0a280be80f71d842b4807b22a6511a03dc07b01c21d842b482ed05d601cc1b281cb064605dc07e85af112a10e424684ad259e1d443cd40fd80aa09bc0df86490f1a238496782c30d8a061400691c518e503863b0856925ba0aec4969113020203f436b407b8ec215a407082ab051e0a44154815b00f60a940e6843902ea08d493a407b8ec215a435f815122a60c6c3cc91ff00f5054615482ab02b60a4414787610ad206b428485a105da0bac039836706ca072c191817722ba0d7c11a806502a250bc2fc84bd037e1e34312909f07b2146c47985991156112c23887c12666104c99a41cb86221692070c7610ad214242d092dd06d224b488982ed05d601cc1e98051217a059c96782c10d8a19046c5942f00ca1dac07084390a3e12b489485950cfa09f4343856125ee485c47880c1219e12648f084bd278a30da070c5a101c219740a884bd213e23c486791e1108630da0dfcc2b238a315a0dac7610ad202dc1c7942d247624b488983d306220a7c89e92db0cfa035c30d86b883430e349af8274831307048f4418589b21db498690ee82ff22ac0b3852507b24e120a5c085084903e60c388b481b715a421a40ada25204da053c32312660a72043c8f5225623cc42488f1216a06b40b78187233650dc23d403580aa00d408d803680bb16cc8ed4035806a015401bc1e3284d00d601b809f006a072c8394037806a027c01b8627258100de04f8035006e1ff406d9072806f017456a809f006a41cc47a912b11e6195c47880870ab616842db817d006e05bc6428ea922b246140c392c106a61cf41ec81a3065e2f3c03a8203029500de83988f52256232c4798849035a156c6f18c8302de3a7c01b847a80bb495c1928ad5013e00d483988f30cae23c485a81ad010e156c28285a10b6e00740be805d02de332490b8ea922b246148cd87bf007223142339405036a209202ec38d28a60c9483988f7124223d489588cb11e242d4479855b02de485c75480c10e7a0c5c01b8cc51442061c960919b0346039403a815100ba2f3472d88411279017625e847d04ba098c650870d09de1b2c65a40378b42195c2ad91590072182c0d685050b6e00743d188c508ce029c0658827104a20a444988b9217e21f41f183fd00ba00dc11d835d059e3d0a02ecc2105aa0a1479e4037806e0a1479e847d059d00de23e827c806b021c04f8ad5006a00dc02e855b00aa16840df85c911e223d40b790cf225603e43a180ac81f301545b38b5902fe30ea02ed267006b516456a8087013e00d42ad80550b4206fc2e488f5225601745b380ad9bbe2de202ece9f0b42156c2e488f30cae05bc8ac860b00aa241c3d1873f00ba2d6201acad5010e027c2ad80550b420c941c6817d0b9223cc47a8657225606fc0b7835b079a02b45b38ba9134e06142bd857d26262e640848627218606847828189006a03e20c2c055134e156c2d085c911e6195c1ad83cd02de212400e847b0c4e00e41e790c31e960a140c4818507123cfc45480a5101902b674f855b0b42172447a912b11960e341928055120e1e8c5b28b43050a21b4056857b26262d7c0848df31cb62d7423e8b34815b156c2d085c911e61e8c32b835b1d3e05bc47b892111ea44ac42488f1219e14142db801d08f623143e1846703b21b2c26680ac837f01540b78b690e862eaa0cdc5e30841038e1c7831d1c4e0c8c17682eb04160d14967808904520d3c16182bb0c6e) (ReplayFast.packedGroup 6 0x7403382f90352504c07e401980320074033803528260f3c56a81bc80330074033803528260f3c56a801900aa01cc5ab8b450ee6158c1a1837f078200740338055006a504c1e78ad500e62d5c00c8b450ee6158c1a1837f1b062d4c86488f1219e47843658b4d0d8a1d84099808107a6078c08493b105860b048688b4b21960a3c5a4832322ba17cc114827c810300740338ad5003a019c040803501ea06a407ec01d00ce1ff416c40f5803a020410a801d00ce020401a8c6f01761164040801d00ce00d463780bb186203d41e787a30372214c5d883c50306200446f8c6b15b603f4263928f18b503f607e816f0abe007403380351292252c32b912b040220cc5ee873d04fa243c62440f58ffa0f1205dc01d00ce2d4407a8c31238a0f3c05d817a81eb00741ca8066810315a490280f502a231bc0d487610a4a24b40bb83cf003a019c0408b51238a3164618408193de27cc00e808100cd054607a9205079e00740338055003207640398b57168a158c3b99149068503d690283cf003a019c0ee8019036a481400e806703ba00640a881e1079e15a43b080730a4a24b45ab8983168a059c0bb81750b0a161c2b188430ee60d0c13e837f1b7a370c07a41dd803a019c0a881e1240a0f3c2b48c6f16a206a48e2876118623164496415183b2078c02a8761003a019c4f98569125a1614292817502ee04cc1c8815125b9076690283cf0352007403381bd803206d61bd8055168630948e28c1283531b241e741a1803a27a20cdc01d15aa019a0cac34d256d06165a891c518dd05fe362920682a30a3c138410b8de61a4c28186bf1df103f604f801d00cd017e02f80b281eb0e3c1a240db803a345206ac01d14b9033e00e89bc818b40d481d905f0e0e416a05bc83b0c8d01f603e902920621bdc819407d80fa1c0437d903680fb01f481540b398721bfc382905c80bf1bf438390568033495c00c8003079d00ce08a82c08033006400183b3123500967c582611d190066933805503420064001837b168500660d0800300320dec610401983420dec3de838d073215a42cf800313a6309486487a311e624fc00c873d0f8a1a3c97485af176e02cc2d7874d0eba0e34a2985690efe000c92d80cf0f1e09b4137827d046608c470985f90066115c06a83808033000c86488f7124217fc07288f30f7a0e342b4877f0b3e1e6c06d86490b5e306497484d90eda05fc38786c5017e388c91485ce8007498ca2c801911be000a00fc657109211ec9c0835a801706b418f92928007017c00c8ad500062a8c5d28aa71afa002c17c838f053e03d436283468017017c00c942700062b546be801f1ac22a9c5d28aa319820e3c14292a301fa0b6c04f8639070e33e4177800b1cb6089c09d81511c8a4c6c95a400b813e157c0be8cc102da061c0d68aa5154230241ac91830762120c79f883f07c2030406281ef216a114c0d4886f233639fc02c880c80072b5402f8019000626745d389a1071e0a1495182db0f9609d414f82eb16ea1b141aa88ff03161dcc15d802523c2087c1a9894b22620cda001cad500be06b40c280b704ea000c3e68d7a800706b40c2838f25460bac91d80b704ea21b4142801900be2b5400f848100061e8c8e28ce3146e0a7c1aa88ff057600946c5800f0016027c2b487611c5a24b4188914b07de4c6c96d400b8a0a042c2428cdb1be633a2001c1ad030a0e3c95182eb247602dc13a828524b6000c00c805f15aa007c2408d63155633ec349829f06aa23fc15d8025001619046c58353158a003c0378195013e15a43b084e11c5a24b43c6831122960fbc98d8e5e832b0d4c0c381ad0b7a14140b78eeb22d60ec424187bf128620fa0c2c01900be2b5400f8481030a066c1bd8cbf0f460e34653828510da03f404f8505090a32c40848df3193a042c72d8bc88217135432787ec81bb1d3418b405f806a15a400f801902161d84099838f050a4a8c91d875f05d638b449681150622452c16092db23fe4c6a00fc05f0032035c23c8df7071e033c95a913d254609d410782ed05d606f408a936b1b16190400f886880bf2b540ca810b030a076407e8aa70032035c04f805f036a18e41bf838701ba33e20ecc01901ae066c1bd838d142a037614480cf227a037495141d587d214620cad42715aa006406b8289071e44f4142886d21d64b7424a814309d64dac6c882c0822b04242a8411183ba4a4a085c0fd006901ee2fb807a80db01b42558b0f09122ca2070c66127c90066a2c801881bb0824103823680e315bc209406d8992148c6a584d71abd017e01a8cc0806f42b40cf802b06da0bd40384019a4c60062010c32302c60c6a00cc019071e02dc436828525464b7401b81b912ee1d5c3dc8021269e0f9c175805f0bc600c435c848b0215017e10294410a7a25e41a0822b00da1ae4954910123fe4c141914021985a25dc3dc858f03721d5c14292dd1b4e008439c801b002600a40c780dd136a14f4115805f27d1006600c81150222006401b805523420382088d2630032044408ad427181201540f141118032509c0f180550222302c3d1839b1816301c5ed85c325c60a14442897725ba075408b858f17f6080c1f6805f17e50446a138c4303c503fe087811522b90066a13803701fe06541cb833915d2514c6c1805525c60a1434882f105de456c99187630222)) (q (ReplayFast.packedGroup 6 0x75631b82de82c307541d8816105390f2602a8cd2878b015458243c38dde0b221e0d0b511e2214446c8e530a5245021dcc77b0b89026e20a809a876f4cbc216425b84a23aba0d4c79f0352096c7f443b3803a022c693426181262b120d4c2610f3d047e7c88edb023e3c2a05ac3b3016a06a21d9c3b3160a137418a43b389b6136458340b5876e02d427381071a2d02d61d980b5160d0ede18a8d1509ce0eca1d6c6f3003a0eb21d9c3b31a3e134458243b389ca133458043b18e9a147a1d6ce39099a34421d5c6df05810df6113866f207d0b263bd9210834f15ac33484f9034e196c353869d059102ce00e837c80fb0bbc015405f80fa017c38180b28747007402a8d3086531de43be831f841607743e8412b8006007418f8c910256007418a80550652465c5c34329803a0c7c3d88055170e0ca42d887590ad204fa194c187192234a43138ad2863f007418f831b170e0ca418a8037279e003200bc77f002d0ca600e831b170e0c7c1d1894f10c6487c19443a3863e007469a87a306362e1c76183288637015418a40378efe1d6c00bc2e5063a0c6c0278016803300dc00c41af835e0062053c0a7003100460088018850f0a1c00c42d785ae0062157c2af00310e7e2118018858f0b1c00c439da6d600621cdc3e700310a86150801887333ae400c429f853e00621cbc97700310cee19d8018851f0a3c00c439592b600621c9c959003109f613e801884eb09d400c427184e200621c8cc43003108be1178018871f103400c438d9c2a006211bc237003102e605c80188717391400c4389a5b600621c2d13d00310e0e9ba8018870348ec00c4367a69e00621b2c41f0031085610a801886c3153400c435f9b4e00621aad09500310d4e84b801883bb077400c434f8d4a00621a6c6a300310a6614c8018840f081c00c42938526006214bc2970031036606c8018852b0a5400c428d851a0062068c0d100310816102801886931a7c00c43458d5e00621a1c6b300310826104801886831aa400c42118422006214dc29b00310336066801881a7034c00c428b8516006219cc0fd06d10cde3f18018866b1adc00c43338466080a195c01d1a5101de18d831d0b96013c03b43298632003206bc0d700310c7e00e8d3686334c7c00c421f8742087c18bc3a11cb90c56001852a8627000c5c341b7836e00aa171c26d0f350b7e34481d880e71dfc1098348802f005c0394067802e019a01bc017006d0b6e00b8e4281ff005c07f41af802e06ba02ec01700b904de00b813685b3005c2244287802e0a1a16bc0170a19008e00b80228593005c8d341df802e077a157c017055d0b1e00b83b680ef005c03b42c3802e0b1a151c01708090a8600b9378853f005c35a40bd802e02f214ec01709590a3e00b83f68513005c2c54285802e153a13ec01705c509d600b886884e3005c4b2426f802e1102117c017045d09b600b912884ab005c22f424f802e14ca11bc017116d058600b8160846b005c213421f802e0d1210cc0171631085e00b8340842b005c7074213802e249a0cfc017033d083e00b8514841b005c911420b802e46aa101c0172201080600b90ac83c7005c47641e1802e42ba0eec01720f5076600b85f88057005c01541d786021fa418a87ea8397005c0e541cd82f205f402888dc819303f406441bd803a2dfa0dac4150ce104d600e813483534ecc7a78b04834b405480c86ff2035068616b83290ca9066e0d0819b034a13142678d5e834b17640d0ce09034213342688b148343382458984e51aa5066e6b481a509b635520c2c6ad0031060e001801d140a07dc0fc8183131a0dec53281b90431060e00e818300062814013801502f20dec31c8a651116294a0c1c1f703f20dfc1b4417b88f2006203fc29d003101ee59080188063000c00e8c908053005c0fb88e2802f000c03f803100f613ac2fb8017005205ea03dc01d00f50546a1c801880f70f4c03d92050e32054403f803107ae29845278a5509b2498447986571be61574526417b822a168a03dc01d02a201ec40185e30bde1ae438c8a61149e29a4349805503ca3f6203dc07b00fd0546278807e821b510c00c407f8006043403f816707a600740b7816d14aa1ecc504410d803a25a203fc151000600744e0807f02190546001801d18be043638c8a8f00aa02fc4c7400380060062085c0f501fb0a1400c40f58542006206fc2971c9d0326151801881770e8487c40818f621d6490287d112324882039c2e506360e8403b85410b95019e1d08339136500d636285aa8033007403380f511be006400e80670342200463580f50b8602044f7819b00e602ec1e781b9072231bc01a8c1f0ec2176c61887730f4616b42b483d315b6037c3cd85550ef21df48e084ad18a6121c06488d307f5037e00e806703422004040801913de01cc05d810b01be1afc07e410b803200d460f80730ec20074033808113de066c05d83cf03421e341b5880118d603d42e181b90bb630c463787a30ad214241e981cd07d212b462486370c760fb41d6810d18b503f600c8adb003a019c0d0880118d602044f7807301760f3c62984870192137477c8431021503d600c8035183e007403380730ec202044f7819b01760f3c2ed8185186102ee1e987fd0c3e075a039c019006a307c00e82150032066c637801d00ce228405d40358032) (q (ReplayFast.packedGroup 6 0x54c06f8da1042903a61a28388805b000c0748125030a020c093802d01fa0a6c060801d06f634c402a8b8902da0d642b19183221e2b1a093c003003a049a092c02d071103a601683890cd608ec016808303061bcc1a4834101fa0de414d80e902860bfc1858125203a226c7a34143a0023f9c801867b0c52419c43782230caa194420a8601094a3ff2092c00303ca3f6c7e980011f0d03a6016808303061b6c41d854702fa3d241e78397061d0006301881b1216243485f88591b320004831402d805a03a40be80030412020c0c1837903ca4a5a016c02d030615a4092866b0cc619641ca90eb0c8a0a34292874d03b1049601687250a8e125c19840e9805a03f41c98395066100b61a08299052a069c736804f008a00b4875808303de000c07481850106049438a807903ca07a40a181b081d3000c08d81e901d107be74183071d7504969e381ef1dfe3bd420d8003024a0ddc18b41ef83de07047a041ef814a07bc43988290382032c7aa846d1eb1069e001866b03061bcc1bc81e51fa63e1c7cd8ee303de42fc43b81a71f650e5e186830b1eb90c3e802830f1e750de61d380fd06f20e5a1f8c00300aa036a1f7c0031a620ed45c443ed84560aea1f5c0551a110fa60dc83a706dd005600a818287cf0cd403f43c5803a01546474221865a08821a5c613079d06a60a38433019105fe0d4817e85a3137426d8314858719dc12f862b05a2419a057c041015e0b0a003c8bd000d0b4643790bf10ce21dc862834b05a10f0e3828f9a86433f4c3818f9a8613348c68c8d31012e343210fcb8919ae34c49e78d38843b2ce45f88beb279e2f420fcc1f905de084c10f417f9d6e24ac74e40f98ad21e6a075d3fb0ae201c2073c6d509b206f2018c0830061031e18a8575003a348446d8b86810f34c435084e500aa1a6c04386b101de03ac04386b10d4234c402a869b11b61b2c0bf86ce810f34c435084e500aa1a6c2d0811b01ce343413f856111e223d485a912b043a335c0c383b5010e466c07c8bdd06fe34ac0728c9302ce031c3c382a51c65087669885a101ce343413f88f1216a015434d81ad243e47bc367837f078503ae1848cd681cf34c435084e500aa1a6c0d68a6314ce241447888f3216a21248cd80e501ce03ac84c8d19101205b4061889d0165072600e8bea804f00740b6938c802b07e400a8027064104d63db8003072e079205ac13500ee1eac5798811160a0dfc41e896f0ab60f140b98ab7035a06340e4887925621cf419b8afe80ef0f9c4b780b507d201dc57240b5878a2adc58285a107ce25bc585896715e608749fd834716121b1428580b487d30be41f3896f0ad20f1455b8b0516164f3c8c2878506f62bcc1bf8ac31612251c2d8875925c10f9e582851107ce2b94752873d078a079c0be887e87cf2c142ad859b16160fa4579926d07cd0fa658280170e7a3a7a1f3c3c5156d01de3b0807687c30b6c208802a80ef1dfc2b482e500ed0f7e754808a87b71fd484743d78b062be21e0c05517d50eae344867d00fd0d8e00e8a6485870184015421d80aa18c433341a784be1752010c0dd0042058c2ac80828337098c10e40dd86460d8c041406d897a066c71f806c81a31f0c7d8409f813e3232041c003010502e638f80c88107020c3fd80dd003a02e46448c95191e01545ad8c93238a31dc3bf8183068a03f407a80d901a2084c03e412181ca17fa06ec7b70dbe4b949f683a90f0203f438540b98172007464740b9803a02e402a8b5a8173007405c85ff01ca1b8406e906911e242d40d6838318ee487c8f78c9506fe03f41d540b981ba41a4478801d06e6322a041c0dd003a323c02a8b5b035a020c64580ef017232249cd83c10a5a48c205cc01d191e015406e80831916133c08d81e70172321c2798fcc81730074647805516b603740418c8b11b61b1408d85a125f2063405c8c768107037408d801d191e01540f38083191213a4703911f190d020e06e811b003a323c02a81e709b6020c2768fcc8107007406e8c8f09b6321c00e8c8f00aa03742d0827f11ea232c2b086e1093e046c0f386f301fa3e1c7ed8f9b102e19ec43a90bf11d621dc368908105a2100c04140dd803a000c647805516b646f464a83df18ee048406e877f0bfe039431982c28243007400183db07ae323c02a8b5b0242324c646817d0ac63a7c0b785ff0f86485c79a80e51e5e030472441218006007464783d70306142c0d39161191a321c2a5812087bf007402a8b5b0306378c8e2855b1926142c64643db80060074647800300aa07921ebc01d0233000c57240b987420e0c1c58227046202e408c437986f20802107c183041d01f607e807c87ab03941a943d38742396a1b5c59d28750b8e2fa836a80e7514c039413382660b8a0d3c7fb034d0de62f5837887a30e8429f42df807e4ca20fbc1f505bd07560fb81d4826704cc0c1436d87424d7c100836d0eae0bc40ec43cf83f21cdc0ec43cda07a1092163c183058d06ce11d81b285af0d0c16b42af86320aba161c3a105850ec600e8d0486f3179c2ee8378862f0074686412786f62fba03ec3a128a60c5c03e8368824b0dec686402980c200a208fc11f024a3b340968f06824b049c4184123824a3e4478581231d1d0dae101836a86e33e447ca846b1f1d08f67438e8b047a3a1216fc0af00d600aa14ec19f06e1) (ReplayFast.packedGroup 6 0x822006c00d025620441d4812a801b003418d80d6801b04ac00f832b076a0dec01880ad0f6e06b40c385bd038a003416785a901aa1d842b4831500ba38942b191850bfe23c447988f506fe0394465912b104203c405187bf0f8637ec1ab857f00de112c6f480f3041a00dc061821109a623240a582591ed9028e1bd8031001a0b3c2d480d5025638047eb87c10b6a0d5c231846508d201bc7e58fc11dc203cc10683510352188c05140f18ad21d843bd88070f69007e0d685bd076a0034167855f02d60c544798e9f0f7e007a06bc01d062501be00e8222801b1184037800d076501be078812b0b8203540b0400d803a0c6c18980f109ea0c5406a812b0ab605cc1da837b0062035c037800d031a437409a934882e70c5409587b7066e16cc39e8ea902e60ef4018406f874a430428386c100de0a120b5c315025641cc97b832b107a0ed2078c01d01e103ce3bd86e30dd2080c09b40f187b60c5401b856102560e442db80d506b20cc418981ad274a23c447a90b511aa44ac1e283d1001a06348f790dd0dde088c20080f1096203cc2b9844f0a721dac3ba876f065e46ec3f983b507ba16342fd816b07c90f461e2812b075e20441da83d107bb0dec01843c5862a00dc2b0812b07220c4c9d288f1216a0f741e2800c87bb06b409591ef06fe0b221edc6c5280604aa1e2d20702550b3e00e82ce8007000c1e240878006021a073c00301cd0c260018308818f000c06343b380060eca10fc003043d009e0018026816b000c05a4077800601da1b1c00306c50f2600183c8837b000c0de43cf80061b52195c0030655035600180d4875b000c1d640db8006036a083c003020d0f0600186ec876b000c35043b180061ac21d1c0030d350e7e001856c872f000c3334393800615d21c1c00309410de6001897086ef000ca324361800636fa0f3c00303cd0d660018a5a8663000c52f43278006259a190c00313190c5e0018a56861f000c66c43078006335a17fc0031a350bee0018c8885bb000c66642cf8006345a157c00315e50a960018b0484eb000c584422b8006322a111c0031a4108760018d248413000c5c041fb8006333a0f8c0031a3d07be0018cd083d7000c69341e9800634d20f2c0031a61075e0018d2a8393000c68c41c780062f0a0d8c0031925069e0018c8e8347000c63b41a18006200a0cec00314d506160018b6a82d3000c5c5415b80062d6a0acc003192904860018d32823b000c66940e9808a0e12051c15b0185024e1768368805b1fec0164059a7da0e1437280e8809f00ac0cf821527b500be0018fb3005e3dc4182801d009e0f146478b5b0ac6168490b85ff017e0304072811d00ea0534572404f800600bc7b88305003a281c01881eb0476059c01d819d02d201e474c83c5191e2d6c2ff804f15ca473c42b81fa809f051c0498fcd09be00da017c02f02ce0c1c0188079033a494c74c8fd904d60c82017c00303063cd434a868b009e00ac0ac81631f4607c417d83c5003a323c5038b5b0ac6168490b91850bfe02fc017832700b2028c16e410d835a168493781c70a5a14d44f685c6811f159c04791c681f31154259803681d3187435c4037803a00da02ec00303c900b6086802c806f000c090856301d219942d081851a1e49b466580f9030e292c01b8c8726564adc5f1805d0c4e341a0c2d16301f3000c68680e90cca0dec64380f91a1e471418c8cca81f3000c09080e90cca34341bd8c87230a0dfc52586eb237a0b242c68d0b0d8a1bbc07c88db0c7e000c2f08a4b04ea0d843a98d028243000c00e8d0881f3000c1d84081800607a202ec7b11116481402887590b621dfc1ee80f90102198402e40cf80062222061c01d000607241e080c3019e50040018b390bfe039410e818500060dec1578bee8187000c0e48be7018613345f68dfd07822ce42d081ad034e2b0c0908003078207941cf40c3800607241e08b390b4206b45f381a7158607940c383b5120a0dfc47888f5216a44ac8cd80e501862f8c0d081a317ca025c36283db070637120d1c4f71cae068a0d0c00317ce030c5f183c11672072448288f5225623cc42485a1035a069c56181e5030e15140d08be5034606c4563847b02ce05b45f482a5178506c6001807507822ce40e4890511e242d48cd80e503ca3e7a0d1c0030ac6168487a868303460f645f481670af10686001890511e242d48cd80e511e621242d081ad17ce069c5618461036213ec06081528187000c1e08b390392241447890b5233603c407980e511ea44ac47988490b4206b40d38ac303ca061c2b181a10a8a030c27a8be5036203049a641b1800606b4563847b23d2059c5f4888b17dd030e00183c103ca2ce40e4890511e242d48cd80e5030e000c48288f522562b0c2b189bb137e05547c880750346030c43d82ce8343105437984f90cd23f140d08f90834f061c26792bd2461061618c8bc282873e642898f22824f010402280c8824b000c1d140e980060faa06fc0e9005a020c0c180fd053601fc38e83410e260d240928da125e201040cf8383057e0b041d38d8d024e037c01081430456075a0a1c3cf03c1049e0c1830303ae1fa499084af03c1049600180fd00fe00b4389871d0536020c705812507060b041d381e503ad04960018125027607a2092c02d0ff6020c774812681bf1c84389840902aa)))) (q (q (ReplayFast.packedGroup 6 0x56c372801f0b1a04dc21c80c3010e062442140a38176005c00e832100ce01b42b486f30b6e0f0405181a10ee61e8c0ad876100ba380c7ee90c90ac6062c3e188f12576239407e8fd9219e0dfc1ff92dd23c2131c19c892d22261b1400f82eb1bce05dc6ff83e081774814445875907b2059c03d808701ce014c1b588f308e602de0608384816320f40514067874202c407e92dd0ad2019c97692d30535019e1d083390efe019c00881f880cf0c6407e83a106720bbc0bc856925ba4b7c3ae935f077201743bf82f1040208cc0338553032e084c05d878f016e068205dc25500f2103c16280cd2681019e1d0935f0b2e019a058c3a106720bbc18c888b0ad21d640e640a386f6005a045c66f006d021e1f881bc80db00741e4818480a7309c3ac808700a601b48fe90ea80db309c02986232616149c04390cb03e60c4403687d10652197c16b406da196021c31181f300d9021e61390cb0ace014c311930b03e61d64194879a808f02140238388810b1cc421490410ace0d0c0424047a082188c61390cb0ace011c042c34d0eb204ca023d0cb008e188c9858c2720821d642b387d10f5e04ca027c1cf009d01b632f820a809f07440e981e2807705641c381a28067110c0514017803a049401d821f003a0d8c0f281250746005c0d883a10bfe1e140728032807700740f2803b036204941d1804f032a0c1a027c03b0f6e00740d88125074607942d0836325ca43dc96483b5010e1b141d884cd00ee0434072804f06121e14061931900ba065c0c8816d04de02fc034c0750231013e00e81e500764b940438077036204941d1837d0f0a030a01dc01d024a0e8c01d81e506c646143bd856b06fe0b24375858d0dca080c9e0403ba37a007401b803b009e0c1c1d7801d006e00ec0278307076a07942d085610b9223d4465812507460d8c043807727c20ec42ff86ab01ca09f4061404f88c200740f283b509be16842b085c911e2235485a8125074606b41b1818d23de14841bf80e502060b241d886c5096215cc86f832f0b1a10e4569808a807700740f280370b4215842e488f1216a04941d181ad039200ec18391ef06fe0b2436286ef061100ee00e81e5006e0ed426f85a10ac217244798849024a0e8c1b187870076013c02e83ef06fe08b43b0838f0bfe03940d685a102ce05d405f880900ea0a8403b404f806e030c1da864f003a079426f85a10ac2172447a912b119602142b48761079900ee00e81e5006e16842b085c911e6195c0eb839f06b5005e70c8017017500ce07e8e5b0185008e1468004803719ac49280fd06ce081400c8349095e086200bc01705220cca00cc211068201fa009d35f003100161d5800500260ea416040138bbe17942f880050536008c06980cd02020ea400c400580460eac2f8829b002600147768214800b008c036800d0036004c03f8681075617b42f885e50bbe0a6c06180330ce237cc14f81dd042a052c0d08da1000a40bc1298ffe80670eac2f685f10bca01fc06281dd0341006e03f83490bda17c42f280b100460eac14d813d057e051c0a480130be2085411480c303424932009c02300fe17b42f885e50536006c009850f03ba0d24006819f0066439414f85bf0342052c73381491c0900ce03f801b0be20a6c2f285ed03ba0d24019802300d20eac0278149028e04f415f8239047603dc14d807f0922068427d84151e1e3e6c7b88f871d323cd401d84a281ef046c24f81a11e1e3f6c7c380f71d31013e011807f0d020eac36e829b00fe17c400d84910bca17b40ee83490046003408d80690756013c15f8239047606840a581a5205e416c00e8242809f0a6c03f84910be217942f681dd0692008c006813b0342052c7e6403380fe19fc2f8829b009200cc00d8163053900ce2f883ab05360124011804f075200ca058c1dd00fd013e03f85ed0be217940ee83ab053601242f88023022a0afc03f868100da013c11480c300d217940d081b280db0d2403f40019f223f247e28f8500023da2011c07f069e01fc14d83490be217b42f280230cfe0eac03681a107522082036c07f069219fc34083ab016204c40368fcd07d2079a058c29b00d202c403f867f0ce64bcc159814f05f20fa40f38fc31ee23e1c97582de829f19fc2f6870a81630a6c1818069075617b415f82bd0162039451c837f05ee3d240018031003a079c7ed8f9b0dfe056c0a781a6816301fc14d83ab057e02c40ae838d018503762f285df0ce21dfc215406987560a6c03f806901620e8416040b1869e4bc2034d0e9030e43a4061865302fe01fc33f83ab0be217942ef829b06da0e841f48591016206ec15e8369058207dc118833d067e012406e86710ad6472410a8068830f05fc061878f109505fe13b80c302fe066c3cf825b1d41061600e818482e73f1c7e486f91f2105ae1dd8fa882c33f341e18fd8829b1bbc27f414b875a036c261801d03e104d601882cb059a071a08fc153023e01da08cc14d05ce01da079c543042650ca056c235015902d627c8036815b169c0db40a3883a00da03bc0a3003a01da051c01d015a0a940518a71072d02b6152832701460e5c056816702de05b44b78119230a0dfc2b4858d07021a5a056c275015a0dec18c8118815b0a942b180a3072e0abc05a81191086485c06180c10735028e297837680df00341c9401f803a) (ReplayFast.packedGroup 6 0xa5c01087490019028e31e82690161007e003863d01fa01fc30881f50476007c0518025000a076414d804100ca2b2c05b800f06960bcc17487e9005604d406640b79f0609447b040a3800e03f403f8611053608ec31e81f505664d541b48005067a0d2c0ec87e908ea0bcc09a80d303ed007e00380fd00fe184414d823b0c7a07d4134871f001a06d416580a3003e0334069924d0f1a194c05a80f3050102d66c3825d1be102c605b805880430aac1538297000e0aa4134804106ca001c394878f0041009609180ee800f08ec77480d7000e3e4c7c582631d1601140648065016a11147368ed7052a00940e08f23062202e41b44025808a0edc82581c11e45001e11d80071dd2009412f825d1d22011473684451dba0a5406b81c11e5a0c441b482b3074202c2012c23b1dd2001c22280d703e63eac76c8025008a032403282951cda03b406d86fd1f5e19046c5867d04060eda06dc00d01b60b52076cf830bd221da06dcdaf226e0acc39080f081af035c35e8fab04923dd206bcf93037e3e2a064cee904760194022809481730acc05840b59dd2001c7c98f8b04c63a2c022824d1ee6019411d80b50302001c7c98f8b04c63a2c11d824d1ee601947748045016a017c0738ed71f2a003407684331f1e00b423780170382036c3e1801907bd02d607b8d8a800f3ba411d80b50192097c1248703004a3dd405c80d7056e0ad41558f091b5e001c7c140d7801a017c7d780eb01ce03b47848ed908663e9c00e858081733ba411d80c904be0094022824901723dd2064c0b51dd23eac1dd825d048a3a447bc8065008a035c11c8095008a3eac1dd80c901ef0ad4155836901ea0cfc19e80cd00f903260c0805f1fa2032400640d7808a19040c0805f1fa2003405c80c981d6039c0768f0d1dba10cc2c08fbe8173019404a40b59f5a097c7e740b183ea0a6408c8065158a011414e87b1012a026c07880b1016a39aa02fc05f0171003e1b483a1056a0acc0fa863d1596369400781190602032412e82531ece086c30b844503c208042ca868d0431032673c8e8d244e09444388e85113e111405980e30f1e3a6205cc727001902de06480b90c2206d201bc0b7008e00da037c08f0aad0036037800d025602040ed4053925a014c8da408b803e022c3cd400d80de04ac3bd8315001a00740f4859f0256035c3db93ff1282088a04cc11b013102ee08d80ba812b046c04a409d82360272040c11b010101de0ab807681e3054c03b40ef82aa01da058c0b100ed028e0518076816b02d403b40ed89ee01da075c14100ed039e0a38076811b023403b40df820a01da044c08900ed035607d8076819b033403b40d381a601da063c14500ed03163bc82e2817b4d7c0e5401980aa006204cc415013102ee20a8500806f111c01b40b7887e00da058c4f5006d028e2778036812f19a401b4091812200da047c42f006d01b621e803680cf10dc01b4059887600da028c567006d00d62058036803f15ac01b400d801a1fcc095400d803e09e419a80d5001a01bc09582cf051e0b440f3814d1f99007e095801f0eb600c200fc2f9041d00662d0801d00ce007c01a8017003206b4028812b00da02dc36286e10db6016405d80b1089a1304089809701da253484f80e5006e4784478856709f2067485a88d50832028c1f987a101fa0dfc1ff836f00220e7404781bb04c219a417040bb803e0144095833b00d902de00c919700ce00d400b8019003e014405b805900da04ac2d0833b016213049ca81ad089a13041ea92188163007405840b780da007c01a801900a204ac0d6801700ce168400e864b021200dc2b093a511e242d4051837f06a5028e15691ef061d01b600f80350032014409581ad002e019c2d0801d00ee01b41bf82ad0a760c3c02c91ef0dc242d4478909f20d209fc25e80f905fd01b603b801f006a0064028812b002e019c2d0801d00da1b140518059099e03bc84f852111e206341b982dd068a03f41c580f5058201ac9a040a380ee01b4362935f025603f419c838b25ba0b04087806b0b7e14242b480bd01be4bb416d816505ea190c0d7905280db4d7c095801711b60164370837b0ad200c407e876107020b0407f911280b3007410e91c503f501461d491bd001a0b2436286ef018d006600f80d7237a007c06b801d0642019c0368035002e0f043b9856901fa43242b184a911e24aec0ad90cf06fe1d8400c91e106720e04049892d22261b1417581ed00a20c4416081f7053500d600f883d005a04aa00fc067003a007c02c80a30b624814445875902ce014403d908d2442014c05b82ff006a0b7205bc4d9016e507201ac01d01d60d1c08380350759028e00f8059035a15a437980670b42007400b81a101460be43b0805d01fa3e1c05d830f055a17fc1bf922706720e0443791131126059c1888e23017e3dc412b835c817703f47c382f90ac646142ff837f244e0ce41c0886f222642ec0b38311242e210c72a8f708147005c00f8059035a019c00e837b014502c617f91c505b9028e0d18bb302b101662b483a9107a1dec9af80170772028c1bd93ff002e0ea43db86f3003a08ac05d82fb23d202c40608058817716bc09f40b1a3d2030408540a387524d7c41e86f30b1a10e407882110711007e2b48067003a01b419080bb002e028c3db83a907721dec058882127fe)) (q (ReplayFast.packedGroup 6 0xe9c0ef401f803a005c145839906f6069a008c00b02a20f3a005c01f035a007418b8021018203f400881a702da0dec00b802306fe0e841d4800b023a01c4090402380820d540dd819f015e4142008c01d01fa007c0108041038a017400280c3062e0c6408e8023002e471409083a90f6e08bc05e80111b3a0222011c1c500ba00140618205003a03f4010801f062e0f9c978804700460dfc04983ed04e100860e2805d0042007a011c01f00ea0074088920503d5008600280c3021600741cd81a706f600bc00b83350f8e021443f920502f9007e0e2805d000e007c1028023042e0384062401f838a017400e81a706f6005c00f863903d616c42b4875900f64b84029401f8f620dfc00888110706089c874820700e5003e1bf80fd06a60f4c377803a8013007425492b70032189c0f74001800a3e44000800f01fa0a6c7b480091f7a07fc42b90bf21da183c01f8f850042007c1f380d900523f240d087e5004a419c42380570ba63c2c15b82251eed00a60078f6900123ef407e81ff10ae42fc40b8f84803f05ac014800f1ed200247de81ff10ae42fc00780fd053600240158d9d00920104795801f0f1e431c19180268057003c07e8f691f0a02843cb4029801e3da40048fbd04f607fa000c00f01fa001403f80291f9a1c4c0004029801e03f403f871d1f99002600780fd001201fc247829a8013002407e800f0536001c02691fc801303f40078f691f8a180c0028f9100fe0a6c00389170c36123c02683f9001221840fe8fcd1f922174389931b21e6011c1398fcd00a214440078f691f8a180c3de834d0f8e00dc7e580350e8e1cbc0ec402581fa02f2004c00f1ed20c341858fcb00123caa00fcfc51d1e00cc7de400f800e001407e8f850052003c14c8edb023e007c05282b9056e09ac7da8f771f8a3ea419686d2801f3e44003820501fa3e147e3802504ca09ac7bb8fc5001e3ea41618030804b03f47c28029000a009474782b9056e3ed47bb805b04423ea2014cf91000e08147e48029053200e402f803104d6099c7d489611eee0eec28e40299f22001c07e8f851db6007c052826b1b323f147d490bf077621dc2e84021860a3ea200fc61500ed003e38283be800f030c002c007000a003c123825d1ee9003e00380051ee6092c7c54007801e001c11d8029001a01ac015801f00fe03d430b803d01ce0b4c01082cb00c637b40548f9a807b012c0038029001a0014022803d0f1e3e6a025c01f000a3dec7ca82451f5900f6003806b005208ec007801f00fe185c00680390c6e06d4033839505f200140228f731f023e2c7cc8f8f06e219dc30287c3007a1a64791891306221f4c17e8f88808b1c147bb82451f5100e60b987491f2e1c147ea401f8476007c2228065000a01b47ba402b800a23a200fc06b0476007c04e800f000e0a6c022823b00b2047c0308094803f00ac76b800700d6007c02c80391f21007e6f6806b0042007a01cc00f1f02029400380671f1e11b401c80cb104e209445c90bf05060f8a015c00700d6003c14d89f106c201140bd861100520034002823b0596012c03e84b50c6e19f4010811f036a07641368061011e155c015806f06d100ae0b282e9005603540cc407d800a00a400682cb00fa025c1228f7d0dfe3dda04bd3691f5d01f6035800f000a03ac15f404b8096379200fc007001e0a6c4f88361008a007a037c4b50572047a035c00500d500a6002802900d73a2c74382451d1900a611d800f000a001c014871d0e2e03d409c82be801f0014003800f00d60a4c08c806f1d160a54749807d05623a5437c800d0e463a6203ece751d1601dc0968e8e80df003c003800500d60a4c08c806f1ee63b54094829500ee3dec1588f7d0df200343918f7e80df092c1238f8a80d708f40358241048e3d8a035c005117e3dca007c00f00d601b603291811ecd01ae0078065000a3dd2032c00500ca3dcc1288f5e80cb091411f8f62801f0014010800f1bca37b4025c2451be100a600283c6804300140038793078d003e00389f106c20114007801f800e08ec04d85650efe1e341e5400f800e27c41b08293008a36c430b8059023e00a400f815f001d007e00389f1008a0a4c02c811f005236c430b801f02ca0c7404b878f0e9e00340ea8170803f001c4f883610c2e003e00380590476025c0548161001900160038005003e08ec003800500ca046414980210096003c7c1825d1d11012e11d8007000a019408c85cd0526111402580210c2e18f40fa82ed025e076403582b507ae0c7c00b80e304ba03447d6406b800e18f411d800500ca04642e682e5009604bc176829303ea185c16092dd0546254418f81a1079501960108007000a185c31e81f504760aa4159935506d243e41af80b5067a0bc42e6839503b208dc00680dd059601da010c007000a08ec01080651e0e046422282930b9a3e547c082f90156240c438889f0166001c3e18f9b0f1e3e62032c007000a185c31e81f5047601ac15482b326aa0da496e836d05e20b941638daf033e1914875864d096e21fc0a1809e80430014003801f95960c644f84005800e07d411d801f1bde37b47b18f8b04ae3a2c5658065004201fc14d80050c22010412780a300fa033404c806d00dd028e0208213012a0332010c01f0476001c7b18f8b04ae3a2c0518f9115960aa41558f97023e) (q (ReplayFast.packedGroup 4 0x6b4004400b81fa000400c90c911e624fc2d0820507360d9c060868f001615f43e280a70e7a1cea005c001219223cc49f88ab1092168423d81c30766059c9dc80a6801305bc23d80c10b4217fc05f80e500d100160008019000a07cc0c1875b00290016000805500ba000c006800506860cd41a680fd003200748b1826d001617fc8c280e506fe0fb472d868504320024007400b800201542dc808702de3a7c8c4873d0115001600c90c911e6212447890cf0ac6168402a801d02160d9c060817d22c6009c90b8f2303863cbc0b481ab0afa1be48f38354800700b400b837b0036020a000c0050102001c00280810022000400583cf002e007418b837b06f237d407e81b9074e1d5c001818f0ec6024c1444005804a004400b800100160f3c06f837b06f203f40dc83a70eae000c2a1855503260aec16080931b161904002828906ea004a002c0cd003d000600583cf003a000400280df0042031c01283c901d2008a012c00b019e0f3a011c00b079e0c941bc83a70326063c14340218002001a002c00101860204002400180160f3c00e8021010237d408b81f1004601040218127012201e426580010e4202ea011c081003a0c5c1d382d88043002c1e7801d062e037c04680890042031c06680ac8043007400583cf00220c5c6fa804f003e) (ReplayFast.packedGroup 1 0x402a805d000e000486488f31092015402e801d00060034002801706f60064005815b013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35293 : (runProg 6 (evenMask 217) (s35293,get4 s35293 0) p35293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [17] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h30 h64 h76 h78 h87 h88 h92 h93 h112 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35293 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3308 124),(R Z7482 u64 64),(R u1 Z4 1)⟩,⟨Z907,Z4424,Z907,Z907⟩,⟨(R u43 Z1789 43),Z5404,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z6285 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3555,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1067 u22 22) u29 29),Z4628,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1979,Z5594,Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z6758,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3767,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1313 30),Z4861,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2100 u112 112),Z5707,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2852,(R Z7030 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4195 u22 22),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1578,Z5270,Z1578,Z1578⟩,⟨(R u109 Z2313 109),Z5956,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3037 107),(R (R Z7320 u16 16) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R (R Z7647 u88 88) u92 92),(R u65 Z28 65)⟩,⟨(R Z957 u23 23),Z4464,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1859,(R Z5439 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3603,Z194,Z194⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4701 u112 112),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2009,Z5623,Z2009,Z2009⟩,⟨Z2768,Z6788,Z2768,Z2768⟩⟩,⟨⟨Z357,Z3829,Z357,Z357⟩,⟨(R Z1358 u94 94),(R Z4889 u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2203,Z5770,Z2203,Z2203⟩,⟨Z2880,(R Z7174 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4236 u112 112),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5302,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6024,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3105,(R Z7351 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R Z7755 u92 92),(R u65 Z62 65)⟩,⟨Z992,Z4506,Z992,Z992⟩,⟨Z1885,(R (R Z5468 u22 22) u112 112),Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R Z6472 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4784 u22 22),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2051,(R Z5645 u112 112),Z2051,Z2051⟩,⟨Z2785,Z6869,Z2785,Z2785⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨(R Z1407 u92 92),Z5207,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2229 107),(R Z5797 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2963,(R Z7226 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z4276,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z5326 u22 22),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u30 Z3167 30),(R Z7381 u16 16),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,Z4576,Z1008,Z1008⟩,⟨Z1943,(R Z5493 u22 22),Z1943,Z1943⟩,⟨(R u124 Z2663 124),Z6658,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3710,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1278,(R Z4812 u22 22),Z1278,Z1278⟩,⟨Z2067,Z5681,Z2067,Z2067⟩,⟨(R u87 Z2823 87),(R Z6930 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z437 65),Z3997,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1506 93),Z5241,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2247 43),(R Z5830 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2988 124),(R Z7294 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z811,(R Z4333 u22 22),Z811,Z811⟩,⟨Z1749,Z5362,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6220,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3237,(R Z7401 u92 92),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R Z7507 u88 88),(R u1 Z9 1)⟩,⟨Z922,Z4432,Z922,Z922⟩,⟨(R u107 Z1815 107),(R Z5410 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R Z6304 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z173,Z3572,Z173,Z173⟩,⟨(R u87 Z1072 87),Z4648,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1984,Z5609,Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R Z6766 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3774,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1320 30),Z4866,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5756 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z7058 u16 16) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4206,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R Z1593 u23 23) u29 29),Z5275,(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u109 Z2319 109),Z5972,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3045 107),(R (R Z7332 u16 16) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R Z7673 u88 88),(R u65 Z32 65)⟩,⟨(R u87 Z968 87),Z4476,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1866,(R Z5445 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z6412 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3609,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u87 Z1186 87),(R Z4706 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,Z5628,Z2018,Z2018⟩,⟨Z2773,Z6812,Z2773,Z2773⟩⟩,⟨⟨Z365,Z3842,Z365,Z365⟩,⟨Z1362,(R Z4894 u112 112),Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z5775,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2890 u88 88),(R Z7180 u16 16),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4246,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5308,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u45 Z2337 45),(R Z6040 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3127 u29 29),(R (R Z7356 u16 16) u92 92),(R Z3127 u29 29),(R Z3127 u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7811 u64 64),(R u65 Z66 65)⟩,⟨Z996,Z4512,Z996,Z996⟩,⟨Z1889,(R (R Z5476 u22 22) u112 112),Z1889,Z1889⟩,⟨Z2628,(R Z6488 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z262 14),Z3653,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1219,(R Z4794 u112 112),Z1219,Z1219⟩,⟨Z2055,Z5652,Z2055,Z2055⟩,⟨Z2792,(R Z6873 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z394,Z3882,Z394,Z394⟩,⟨(R Z1411 u92 92),(R Z5213 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2234 107),Z5806,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2972 u60 60),(R Z7247 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4292,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),(R Z5347 u112 112),(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6132 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3205,(R Z7385 u16 16),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,Z4584,Z1025,Z1025⟩,⟨Z1953,(R Z5498 u22 22),Z1953,Z1953⟩,⟨(R u124 Z2671 124),Z6676,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z304,Z3722,Z304,Z304⟩,⟨Z1284,Z4832,Z1284,Z1284⟩,⟨Z2078,(R Z5688 u112 112),Z2078,Z2078⟩,⟨Z2830,(R Z6976 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4012,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5246,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5843 u112 112),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2997,(R Z7301 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R Z4346 u22 22),(R (R (R Z829 u76 76) u78 78) u112 112),(R (R (R Z829 u76 76) u78 78) u112 112)⟩,⟨Z1768,Z5376,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6244 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3258,(R (R Z7424 u88 88) u92 92),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R Z7563 u64 64),(R u65 Z20 65)⟩,⟨Z927,Z4448,Z927,Z927⟩,⟨(R u107 Z1828 107),Z5417,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),Z6328,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z183,Z3582,Z183,Z183⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4672,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1989,Z5613,Z1989,Z1989⟩,⟨Z2745,(R Z6774 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u87 Z343 87),Z3800,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1341,Z4872,Z1341,Z1341⟩,⟨Z2155,Z5761,Z2155,Z2155⟩,⟨Z2867,(R Z7081 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z554 107),Z4220,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1601 93),Z5286,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2324 109),Z6000,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3090 124),(R (R Z7337 u16 16) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R Z7678 u88 88),(R u1 Z37 1)⟩,⟨(R u87 Z979 87),Z4490,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1875,(R (R Z5449 u22 22) u112 112),Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z6432,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1190 87),Z4732,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2038,(R Z5633 u112 112),Z2038,Z2038⟩,⟨Z2777,(R (R Z6828 u64 64) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z375 u16 16),Z3849,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1368,Z4903,Z1368,Z1368⟩,⟨(R u43 Z2221 43),(R Z5781 u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2898 49),(R Z7185 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4253 u22 22),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u87 Z1618 87),(R Z5317 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2361 109),(R Z6064 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7360 u16 16) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,Z7833,(R u65 Z70 65)⟩,⟨Z1000,Z4564,Z1000,Z1000⟩,⟨(R u45 Z1905 45),(R Z5482 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2650 u60 60),(R Z6544 u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z283,Z3672,Z283,Z283⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4803 u22 22),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2059,Z5666,Z2059,Z2059⟩,⟨(R Z2810 u23 23),Z6911,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z402 u88 88),Z3886,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u12 Z1419 12),(R (R Z5217 u22 22) u112 112),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2238 107),Z5817,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,Z7266,Z2978,Z2978⟩⟩,⟨⟨Z752,Z4312,Z752,Z752⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5353,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2492 49),Z6160,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3209 u94 94),(R Z7389 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),Z4596,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1964,(R Z5504 u22 22),Z1964,Z1964⟩,⟨Z2677,(R Z6705 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z315,Z3758,Z315,Z315⟩,⟨(R u93 Z1293 93),Z4837,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2085,Z5694,Z2085,Z2085⟩,⟨Z2834,(R Z7015 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u12 Z475 12),Z4028,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5251,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 Z2301 45),(R Z5856 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),(R (R Z7306 u16 16) u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4351 u22 22) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5381,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,Z7442,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,(R Z7622 u64 64),(R u65 Z24 65)⟩,⟨Z932,Z4456,Z932,Z932⟩,⟨Z1847,(R Z5435 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z6352,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z190,Z3598,Z190,Z190⟩,⟨Z1140,Z4686,Z1140,Z1140⟩,⟨Z1993,Z5618,Z1993,Z1993⟩,⟨(R Z2759 u22 22),(R (R Z6778 u16 16) u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z348,Z3814,Z348,Z348⟩,⟨(R (R Z1354 u92 92) u94 94),Z4883,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2178,Z5766,Z2178,Z2178⟩,⟨Z2872,Z7159,Z2872,Z2872⟩⟩,⟨⟨(R Z559 u76 76),Z4232,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1605,Z5296,Z1605,Z1605⟩,⟨(R u109 Z2328 109),Z6008,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z7341 u16 16) u88 88),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3403,(R (R Z7684 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z986,Z4497,Z986,Z986⟩,⟨Z1880,(R Z5464 u22 22),Z1880,Z1880⟩,⟨(R u113 Z2603 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1194 87),Z4778,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2047,Z5639,Z2047,Z2047⟩,⟨Z2781,(R Z6844 u92 92),Z2781,Z2781⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨Z1385,Z5198,Z1385,Z1385⟩,⟨(R u43 Z2225 43),Z5788,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),Z7200,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4268,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1630,(R Z5321 u22 22),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6084,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7374 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R Z7839 u64 64),(R u1 Z89 1)⟩,⟨Z1004,(R Z4572 u112 112),Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R Z5488 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2659 124),Z6608,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z292,Z3684,Z292,Z292⟩,⟨(R Z1227 u22 22),(R Z4807 u22 22),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2063,Z5671,Z2063,Z2063⟩,⟨Z2818,(R (R Z6922 u16 16) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z406,Z3942,Z406,Z406⟩,⟨(R u12 Z1427 12),Z5235,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2242,Z5824,Z2242,Z2242⟩,⟨(R u124 Z2984 124),(R Z7282 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z773,(R Z4329 u22 22),Z773,Z773⟩,⟨Z1731,Z5357,Z1731,Z1731⟩,⟨(R u49 Z2503 49),Z6184,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R Z3232 u64 64),(R (R Z7394 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3546,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1042,Z4616,Z1042,Z1042⟩,⟨Z1969,Z5590,Z1969,Z1969⟩,⟨(R u49 Z2692 49),(R Z6732 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3762,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1307,Z4845,Z1307,Z1307⟩,⟨Z2094,(R Z5700 u112 112),Z2094,Z2094⟩,⟨Z2844,Z7023,Z2844,Z2844⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4048,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u30 (R u14 Z1535 14) 30),Z5256,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u45 Z2309 45),(R Z5864 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7315 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4364 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,Z5397,Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R Z6276 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3299,(R Z7451 u92 92),Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3314 u112 112),(R Z7487 u64 64),(R u1 Z5 1)⟩,⟨(R Z908 u22 22),Z4429,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u43 Z1792 43),Z5406,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),(R (R Z6289 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z160,Z3557,Z160,Z160⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4632 u112 112),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1981,Z5596,Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z6763 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z333,Z3769,Z333,Z333⟩,⟨(R u30 Z1314 30),Z4862,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2101 u112 112),Z5753,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2853,(R Z7035 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z512,(R Z4196 u22 22),Z512,Z512⟩,⟨Z1579,Z5271,Z1579,Z1579⟩,⟨(R u109 Z2315 109),Z5960,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),(R (R Z7322 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R (R Z7648 u88 88) u92 92),(R u65 Z29 65)⟩,⟨(R Z958 u23 23),Z4466,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1862,(R Z5441 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6388,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3604,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1146 u94 94),(R Z4702 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2012,Z5624,Z2012,Z2012⟩,⟨Z2769,(R Z6792 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z359,Z3830,Z359,Z359⟩,⟨(R (R Z1359 u92 92) u94 94),Z4890,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2204,Z5772,Z2204,Z2204⟩,⟨Z2883,(R (R Z7176 u16 16) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4237,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1610 93),(R Z5303 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2334 45),(R Z6025 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3108 45),(R (R Z7352 u16 16) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R (R Z7758 u64 64) u92 92),(R u65 Z63 65)⟩,⟨Z993,Z4508,Z993,Z993⟩,⟨Z1886,(R Z5469 u22 22),Z1886,Z1886⟩,⟨(R u113 Z2616 113),(R Z6476 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3644,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4789,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2052,(R Z5646 u112 112),Z2052,Z2052⟩,⟨Z2786,Z6870,Z2786,Z2786⟩⟩,⟨⟨Z388,Z3876,Z388,Z388⟩,⟨(R Z1408 u92 92),(R Z5209 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2230 107),Z5798,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2965,(R (R Z7228 u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4280,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z5342,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6116,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u30 Z3176 30),(R (R Z7382 u16 16) u64 64),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,Z4581,Z1009,Z1009⟩,⟨Z1946,(R (R Z5494 u22 22) u112 112),Z1946,Z1946⟩,⟨(R u124 Z2665 124),Z6664,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3713,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1279 u29 29),Z4826,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2068,(R Z5682 u112 112),Z2068,Z2068⟩,⟨Z2827,(R (R Z6931 u16 16) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z440 65),Z4000,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1507 93),(R Z5242 u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z5831 u112 112),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2990,(R (R Z7295 u16 16) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R Z4336 u22 22),(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,⟨Z1754,Z5373,Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R Z6236 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3238,Z7406,Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3320,(R (R Z7511 u64 64) u88 88),(R u1 Z11 1)⟩,⟨Z923,Z4440,Z923,Z923⟩,⟨(R u107 Z1818 107),(R Z5411 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z6312 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z174,Z3575,Z174,Z174⟩,⟨(R u93 Z1076 93),Z4652,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1985,Z5610,Z1985,Z1985⟩,⟨(R u113 Z2726 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3793,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1324 30),Z4867,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5757,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7062 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4208,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R Z1594 u23 23) u29 29),Z5276,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3079 124),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R Z7674 u88 88),(R u65 Z34 65)⟩,⟨(R u87 Z969 87),Z4480,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1869,(R Z5446 u22 22),Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6420,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1187 87),(R Z4708 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2020,Z5630,Z2020,Z2020⟩,⟨Z2774,(R (R Z6819 u88 88) u92 92),Z2774,Z2774⟩⟩,⟨⟨Z366,Z3843,Z366,Z366⟩,⟨Z1364,(R Z4896 u112 112),Z1364,Z1364⟩,⟨(R u43 Z2213 43),Z5777,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2891 u88 88),(R Z7182 u16 16),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z618,Z4247,Z618,Z618⟩,⟨(R u93 Z1614 93),Z5312,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6044,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 Z3134 109),(R (R Z7357 u16 16) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z7818,(R u65 Z67 65)⟩,⟨Z997,Z4554,Z997,Z997⟩,⟨Z1890,(R Z5477 u22 22),Z1890,Z1890⟩,⟨Z2634,(R (R Z6492 u64 64) u88 88),Z2634,Z2634⟩⟩,⟨⟨(R Z270 u22 22),Z3654,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1220,Z4795,Z1220,Z1220⟩,⟨Z2056,Z5663,Z2056,Z2056⟩,⟨Z2795,(R Z6880 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z397,Z3883,Z397,Z397⟩,⟨Z1414,(R Z5214 u22 22),Z1414,Z1414⟩,⟨(R u107 Z2235 107),(R Z5807 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2973 124),(R Z7249 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4296 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1678,Z5348,Z1678,Z1678⟩,⟨(R (R Z2460 u16 16) u64 64),Z6148,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3206 u94 94),(R Z7386 u16 16),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,Z4586,Z1031,Z1031⟩,⟨Z1955,(R (R Z5499 u22 22) u112 112),Z1955,Z1955⟩,⟨(R u124 Z2672 124),Z6680,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z305,Z3733,Z305,Z305⟩,⟨(R u93 Z1286 93),(R Z4833 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2079,Z5689,Z2079,Z2079⟩,⟨(R u87 Z2831 87),(R Z6978 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4016,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5248,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5846 u112 112),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2999,(R Z7302 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4348 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,(R Z5377 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R (R Z6245 u16 16) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3260,(R Z7429 u88 88),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R Z7565 u64 64),(R u65 Z21 65)⟩,⟨Z928,(R Z4450 u112 112),Z928,Z928⟩,⟨Z1833,(R Z5431 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6332,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z186,Z3583,Z186,Z186⟩,⟨Z1127,(R Z4674 u112 112),Z1127,Z1127⟩,⟨Z1990,Z5615,Z1990,Z1990⟩,⟨Z2748,(R Z6775 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z344,Z3810,Z344,Z344⟩,⟨Z1342,Z4876,Z1342,Z1342⟩,⟨Z2175,Z5762,Z2175,Z2175⟩,⟨Z2868,(R Z7112 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z556 107),Z4224,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1602 93),Z5290,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2325 109),Z6005,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3095 124),(R (R Z7338 u16 16) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,(R Z7679 u88 88),(R u1 Z38 1)⟩,⟨(R u87 Z980 87),Z4492,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1876,(R Z5450 u22 22),Z1876,Z1876⟩,⟨(R u49 Z2590 49),Z6440,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1191 87),Z4771,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,Z5634,Z2043,Z2043⟩,⟨Z2778,Z6833,Z2778,Z2778⟩⟩,⟨⟨(R Z377 u16 16),Z3852,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1371,(R Z5193 u22 22),Z1371,Z1371⟩,⟨(R u43 Z2222 43),(R Z5782 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R Z7186 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4254 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1625,(R Z5318 u22 22),Z1625,Z1625⟩,⟨(R u109 Z2363 109),Z6072,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z7834,(R u65 Z71 65)⟩,⟨Z1001,Z4566,Z1001,Z1001⟩,⟨Z1913,(R (R Z5483 u22 22) u112 112),Z1913,Z1913⟩,⟨Z2651,(R Z6548 u92 92),Z2651,Z2651⟩⟩,⟨⟨Z285,Z3677,Z285,Z285⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z4804 u22 22),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2060,(R Z5667 u112 112),Z2060,Z2060⟩,⟨Z2815,Z6914,Z2815,Z2815⟩⟩,⟨⟨(R Z403 u88 88),Z3906,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u12 Z1421 12),(R Z5218 u22 22),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2239 107),(R Z5818 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2979,Z7275,Z2979,Z2979⟩⟩,⟨⟨Z753,(R Z4320 u22 22),Z753,Z753⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5354,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6168 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3210 u94 94),(R (R Z7391 u16 16) u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨Z139,Z3524,Z139,Z139⟩,⟨(R Z1039 u92 92),Z4600,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1965,(R Z5505 u22 22),Z1965,Z1965⟩,⟨Z2681,(R Z6708 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z318,Z3759,Z318,Z318⟩,⟨Z1296,Z4839,Z1296,Z1296⟩,⟨Z2087,Z5696,Z2087,Z2087⟩,⟨Z2840,Z7016,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z478 14),(R Z4032 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1518 93),Z5252,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2306 45),Z5858,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3018 43),(R (R Z7308 u16 16) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4352 u22 22) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R Z5385 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3291 124),(R Z7443 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R Z7631 u64 64),(R u65 Z25 65)⟩,⟨Z933,Z4461,Z933,Z933⟩,⟨Z1850,(R Z5436 u22 22),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z6356 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3599,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4688,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1994,Z5619,Z1994,Z1994⟩,⟨(R Z2760 u22 22),(R Z6781 u88 88),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4884 u112 112),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2199,Z5767,Z2199,Z2199⟩,⟨Z2874,Z7160,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z573 12),(R Z4233 u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u87 Z1606 87),(R Z5298 u112 112),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),Z6012,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3405,(R (R Z7686 u64 64) u88 88),(R u1 Z43 1)⟩,⟨Z989,Z4498,Z989,Z989⟩,⟨Z1882,(R Z5465 u22 22),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z6464 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4779 u112 112),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2048,Z5641,Z2048,Z2048⟩,⟨Z2782,(R (R Z6847 u64 64) u92 92),Z2782,Z2782⟩⟩,⟨⟨Z381,Z3867,Z381,Z381⟩,⟨Z1386,Z5202,Z1386,Z1386⟩,⟨(R u107 Z2226 107),Z5789,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z7201 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4273,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u30 Z1636 30),(R (R Z5322 u22 22) u112 112),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6092,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7376 u16 16) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R Z7841 u64 64),(R u1 Z91 1)⟩,⟨Z1005,Z4573,Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R (R Z5489 u22 22) u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2660,Z6620,Z2660,Z2660⟩⟩,⟨⟨(R Z294 u78 78),Z3688,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,(R (R Z4808 u22 22) u112 112),Z1254,Z1254⟩,⟨Z2064,(R Z5675 u112 112),Z2064,Z2064⟩,⟨(R u87 Z2820 87),(R Z6926 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z414 1),Z3966,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u12 Z1430 12),Z5237,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2243 43),Z5826,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2985 124),(R Z7291 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z774,(R Z4330 u22 22),Z774,Z774⟩,⟨Z1742,(R Z5358 u112 112),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z6188 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),(R (R Z7396 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3547,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4620,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1970,Z5591,Z1970,Z1970⟩,⟨(R u49 Z2694 49),Z6742,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z328,Z3763,Z328,Z328⟩,⟨(R u30 Z1308 30),Z4847,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R Z2096 u112 112),(R Z5701 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2846,Z7024,Z2846,Z2846⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4192,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u30 (R u14 Z1538 14) 30),Z5257,(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,⟨(R u45 Z2310 45),(R Z5865 u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7316 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z904 u22 22),(R Z4365 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1781,(R Z5398 u112 112),Z1781,Z1781⟩,⟨Z2522,(R Z6277 u16 16),Z2522,Z2522⟩,⟨(R u124 Z3301 124),(R (R Z7452 u64 64) u92 92),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R Z7488 u64 64),(R u1 Z6 1)⟩,⟨Z920,Z4430,Z920,Z920⟩,⟨(R u43 Z1802 43),Z5407,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2527 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3559,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4636,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1982,Z5597,Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R Z6764 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3771,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1318 30),(R Z4863 u112 112),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5754,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,(R Z7043 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4204,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1582,(R Z5272 u112 112),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z5964,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),(R Z7326 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R (R Z7649 u88 88) u92 92),(R u65 Z30 65)⟩,⟨(R Z959 u23 23),Z4468,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1863,(R Z5442 u22 22),Z1863,Z1863⟩,⟨Z2574,Z6392,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z200 1),Z3606,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4703 u112 112),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2015,Z5626,Z2015,Z2015⟩,⟨Z2770,Z6800,Z2770,Z2770⟩⟩,⟨⟨Z360,Z3831,Z360,Z360⟩,⟨Z1360,Z4892,Z1360,Z1360⟩,⟨Z2205,Z5773,Z2205,Z2205⟩,⟨(R Z2888 u88 88),(R Z7177 u16 16),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4240,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1611 93),(R Z5305 u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2335 45),Z6032,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3117 45),(R (R Z7354 u16 16) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,(R Z7759 u92 92),(R u65 Z64 65)⟩,⟨Z994,Z4509,Z994,Z994⟩,⟨Z1887,(R Z5471 u22 22),Z1887,Z1887⟩,⟨(R u113 Z2617 113),(R Z6480 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3649,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u87 Z1200 87),Z4791,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2053,Z5648,Z2053,Z2053⟩,⟨Z2787,Z6871,Z2787,Z2787⟩⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨(R Z1409 u92 92),(R Z5210 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2232 107),(R Z5802 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2968 u60 60),(R Z7235 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z724,Z4284,Z724,Z724⟩,⟨(R (R Z1674 u92 92) u94 94),Z5345,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R Z2456 u64 64),Z6120,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3179 u64 64),(R Z7383 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z4582,Z1018,Z1018⟩,⟨Z1949,(R Z5495 u22 22),Z1949,Z1949⟩,⟨(R u124 Z2668 124),(R Z6669 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨(R u93 Z1281 93),Z4828,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2069,Z5683,Z2069,Z2069⟩,⟨(R u87 Z2828 87),Z6940,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4004,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1509 93),Z5243,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5837,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2991,(R Z7296 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R Z4340 u22 22),(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,⟨Z1755,Z5374,Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6238 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3246,(R Z7410 u64 64),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R Z7526 u92 92),(R u1 Z18 1)⟩,⟨Z924,Z4442,Z924,Z924⟩,⟨(R u107 Z1819 107),Z5413,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),Z6320,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3578,Z179,Z179⟩,⟨(R u93 Z1077 93),(R Z4656 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1986,Z5611,Z1986,Z1986⟩,⟨Z2731,(R (R Z6769 u16 16) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z341,Z3794,Z341,Z341⟩,⟨(R u30 Z1325 30),Z4868,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5759,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7063 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4214,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1599 93),Z5283,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2321 109),(R Z5984 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3083 124),(R (R Z7335 u16 16) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z35,Z3384,(R Z7675 u88 88),Z35⟩,⟨Z970,Z4484,Z970,Z970⟩,⟨Z1870,(R Z5447 u22 22),Z1870,Z1870⟩,⟨(R u49 Z2586 49),Z6424,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3614,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1188 87),Z4716,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2021,Z5631,Z2021,Z2021⟩,⟨Z2775,(R Z6823 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z369,Z3845,Z369,Z369⟩,⟨Z1365,(R Z4897 u112 112),Z1365,Z1365⟩,⟨(R u43 Z2214 43),Z5778,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2892 u88 88),(R Z7183 u16 16),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4248,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u87 Z1615 87),(R Z5314 u22 22),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6048,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 Z3137 109),(R (R Z7358 u16 16) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R Z7822 u64 64),(R u65 Z68 65)⟩,⟨Z998,Z4556,Z998,Z998⟩,⟨(R u45 Z1892 45),(R Z5479 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2640,Z6508,Z2640,Z2640⟩⟩,⟨⟨Z276,Z3660,Z276,Z276⟩,⟨Z1221,(R Z4800 u22 22),Z1221,Z1221⟩,⟨Z2057,Z5664,Z2057,Z2057⟩,⟨Z2801,(R Z6885 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z400 u88 88),Z3884,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u12 Z1416 12),(R Z5215 u22 22),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u107 Z2236 107),(R Z5809 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2975 124),(R Z7251 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4300,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5350,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z6152,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u94 94),(R (R Z7387 u16 16) u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4588,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1956,(R (R Z5501 u22 22) u112 112),Z1956,Z1956⟩,⟨Z2673,Z6684,Z2673,Z2673⟩⟩,⟨⟨Z307,Z3735,Z307,Z307⟩,⟨(R u93 Z1287 93),Z4834,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2081,Z5691,Z2081,Z2081⟩,⟨(R u87 Z2832 87),(R Z6997 u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4020,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5249,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 Z2299 45),(R Z5853 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),(R Z7303 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4349 u22 22) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,Z5378,Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R (R Z6246 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3261,(R (R Z7433 u64 64) u88 88),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R (R Z7577 u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z929,(R Z4452 u112 112),Z929,Z929⟩,⟨Z1837,(R Z5433 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6340,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3585,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1128,(R Z4676 u112 112),Z1128,Z1128⟩,⟨Z1991,Z5616,Z1991,Z1991⟩,⟨(R Z2756 u22 22),(R Z6776 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z345 87),Z3811,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1343,(R Z4878 u112 112),Z1343,Z1343⟩,⟨Z2176,(R Z5763 u112 112),Z2176,Z2176⟩,⟨Z2869,(R (R Z7117 u64 64) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z557 107),Z4228,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1603 87),Z5291,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2326 109),Z6006,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3099 124),(R (R Z7339 u16 16) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,(R (R Z7681 u64 64) u88 88),(R u1 Z39 1)⟩,⟨(R u87 Z981 87),(R Z4494 u112 112),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1877,(R Z5452 u22 22),Z1877,Z1877⟩,⟨(R u49 Z2591 49),Z6444,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1192 87),Z4772,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2044,Z5636,Z2044,Z2044⟩,⟨Z2779,(R Z6842 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R Z378 u16 16),Z3854,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1383,Z5195,Z1383,Z1383⟩,⟨(R u43 Z2223 43),Z5784,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2916,(R (R Z7187 u16 16) u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u109 Z657 109),(R Z4255 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1626 30),(R Z5319 u22 22),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6076,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u109 Z3145 109),(R Z7371 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z87,Z3467,(R Z7836 u64 64),Z87⟩,⟨Z1002,Z4568,Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R Z5486 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2653 u60 60),(R Z6552 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z286,Z3680,Z286,Z286⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z4805 u22 22),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2061,Z5668,Z2061,Z2061⟩,⟨Z2816,(R Z6918 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z404 u88 88),Z3910,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1424,(R Z5220 u22 22),Z1424,Z1424⟩,⟨(R u107 Z2240 107),Z5819,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2982,(R Z7277 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z755,(R Z4321 u22 22),Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5355,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6172 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3211,(R Z7392 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4604 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1966,(R Z5508 u22 22),Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z6715 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3760,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u93 Z1299 93),Z4843,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2088,Z5697,Z2088,Z2088⟩,⟨Z2841,(R Z7021 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z495,Z4036,Z495,Z495⟩,⟨(R u30 (R u14 Z1531 14) 30),(R Z5253 u112 112),(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u45 Z2307 45),Z5859,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3019 43),(R (R Z7310 u16 16) u92 92),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4356 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,Z5391,Z1775,Z1775⟩,⟨(R u113 Z2519 113),(R Z6269 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u124 Z3295 124),(R Z7448 u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R (R Z7642 u64 64) u88 88),(R u65 Z26 65)⟩,⟨Z934,Z4462,Z934,Z934⟩,⟨Z1853,(R Z5437 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z6364 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3601,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4692,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1995,(R Z5620 u112 112),Z1995,Z1995⟩,⟨Z2762,(R Z6783 u92 92),Z2762,Z2762⟩⟩,⟨⟨Z354,Z3825,Z354,Z354⟩,⟨(R (R Z1356 u92 92) u94 94),Z4885,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2201,Z5768,Z2201,Z2201⟩,⟨Z2877,(R Z7162 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z579 12),(R Z4234 u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u87 Z1607 87),Z5299,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2331 45),Z6016,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z7343 u16 16) u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3410,(R Z7695 u92 92),(R u1 Z44 1)⟩,⟨Z990,Z4499,Z990,Z990⟩,⟨Z1883,(R Z5466 u22 22),Z1883,Z1883⟩,⟨(R u113 Z2605 113),(R Z6466 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4782,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2049,Z5642,Z2049,Z2049⟩,⟨Z2783,Z6857,Z2783,Z2783⟩⟩,⟨⟨Z383,Z3868,Z383,Z383⟩,⟨Z1400,(R Z5203 u112 112),Z1400,Z1400⟩,⟨(R u107 Z2227 107),(R Z5791 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R Z7215 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4274,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5323 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6096,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3158,(R Z7377 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,Z7843,(R u1 Z92 1)⟩,⟨Z1006,Z4574,Z1006,Z1006⟩,⟨(R u109 Z1931 109),(R Z5490 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2661,Z6640,Z2661,Z2661⟩⟩,⟨⟨(R Z295 u78 78),Z3707,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1275 u29 29),(R Z4809 u22 22),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2065,Z5676,Z2065,Z2065⟩,⟨Z2821,(R Z6927 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z429,Z3984,Z429,Z429⟩,⟨(R Z1435 u60 60),Z5238,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2244 43),Z5827,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2986 124),(R Z7292 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z775,(R Z4331 u22 22),Z775,Z775⟩,⟨Z1743,Z5359,Z1743,Z1743⟩,⟨(R u113 Z2506 113),Z6208,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),(R (R Z7397 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3550,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4624,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1972,Z5592,Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R Z6748 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3764,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1311,Z4859,Z1311,Z1311⟩,⟨(R Z2097 u112 112),Z5703,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2847,Z7025,Z2847,Z2847⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4193 u22 22),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),Z5268,(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u45 Z2311 45),(R Z5868 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7317 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z905 u22 22),(R Z4367 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1782,Z5401,Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R Z6280 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3303 124),(R Z7473 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,(R (R Z7502 u88 88) u92 92),(R u1 Z8 1)⟩,⟨Z921,Z4431,Z921,Z921⟩,⟨Z1807,(R Z5408 u112 112),Z1807,Z1807⟩,⟨(R u49 Z2528 49),Z6296,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z164,Z3560,Z164,Z164⟩,⟨(R u87 Z1071 87),Z4644,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1983,Z5608,Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R Z6765 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z3773,Z335,Z335⟩,⟨(R u30 Z1319 30),Z4864,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5755,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2859,(R (R Z7056 u16 16) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4205,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1591,Z5273,Z1591,Z1591⟩,⟨(R u109 Z2317 109),(R Z5966 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3044 107),(R (R Z7331 u16 16) u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R (R (R Z7651 u64 64) u88 88) u92 92),(R u65 Z31 65)⟩,⟨(R u87 Z967 87),Z4474,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1864,(R Z5444 u22 22),Z1864,Z1864⟩,⟨Z2575,(R Z6404 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z201 1),Z3608,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1185 87),(R Z4704 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2017,(R Z5627 u112 112),Z2017,Z2017⟩,⟨Z2771,(R Z6805 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z363,Z3840,Z363,Z363⟩,⟨Z1361,Z4893,Z1361,Z1361⟩,⟨Z2206,(R Z5774 u112 112),Z2206,Z2206⟩,⟨(R Z2889 u88 88),(R (R Z7178 u16 16) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4245,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5306 u112 112),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6036,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 Z3119 45),(R (R Z7355 u16 16) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R Z7802 u64 64),(R u65 Z65 65)⟩,⟨Z995,Z4511,Z995,Z995⟩,⟨Z1888,(R Z5472 u22 22),Z1888,Z1888⟩,⟨Z2626,(R Z6484 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z258 14),Z3651,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1218,Z4792,Z1218,Z1218⟩,⟨Z2054,Z5649,Z2054,Z2054⟩,⟨Z2789,Z6872,Z2789,Z2789⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨(R Z1410 u92 92),(R Z5212 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2233 107),Z5803,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2971,(R (R Z7237 u64 64) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R Z746 u16 16),Z4288,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5346,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R Z2457 u16 16),(R Z6124 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3195,(R Z7384 u16 16),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1019,Z4583,Z1019,Z1019⟩,⟨Z1950,(R Z5497 u22 22),Z1950,Z1950⟩,⟨(R u124 Z2669 124),(R Z6672 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z302,Z3719,Z302,Z302⟩,⟨Z1283,Z4831,Z1283,Z1283⟩,⟨Z2076,Z5687,Z2076,Z2076⟩,⟨(R u87 Z2829 87),(R Z6970 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,⟨(R u93 Z1510 93),Z5245,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2270 107),(R Z5838 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2992,(R (R Z7297 u16 16) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z4344 u22 22),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1756,Z5375,Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z6240 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3252,(R Z7422 u64 64),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R (R Z7530 u64 64) u92 92),(R u65 Z19 65)⟩,⟨Z926,Z4444,Z926,Z926⟩,⟨(R u107 Z1827 107),Z5414,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),Z6324,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z3581,Z180,Z180⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4668,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1988,(R Z5612 u112 112),Z1988,Z1988⟩,⟨Z2734,(R Z6773 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z342 87),Z3795,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1326 30),(R Z4871 u112 112),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5760,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2866 u64 64),(R (R Z7067 u16 16) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4216,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5284,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 Z2323 109),(R Z5992 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3089 124),(R (R Z7336 u16 16) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R (R Z7677 u64 64) u88 88),(R u1 Z36 1)⟩,⟨Z971,Z4488,Z971,Z971⟩,⟨Z1873,(R Z5448 u22 22),Z1873,Z1873⟩,⟨(R u49 Z2587 49),Z6428,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1189 87),Z4720,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,Z5632,Z2032,Z2032⟩,⟨Z2776,(R Z6824 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z372,Z3847,Z372,Z372⟩,⟨Z1367,Z4899,Z1367,Z1367⟩,⟨(R u43 Z2216 43),(R Z5779 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2893,(R Z7184 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4252,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u87 Z1616 87),(R Z5315 u22 22),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2360 109),(R Z6056 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3139 109),(R (R Z7359 u16 16) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R Z7831 u64 64),(R u65 Z69 65)⟩,⟨Z999,Z4560,Z999,Z999⟩,⟨(R u45 Z1904 45),(R Z5480 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2647,Z6509,Z2647,Z2647⟩⟩,⟨⟨Z277,Z3661,Z277,Z277⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z4801 u22 22),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2058,Z5665,Z2058,Z2058⟩,⟨Z2804,(R Z6900 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z401,Z3885,Z401,Z401⟩,⟨Z1418,(R Z5216 u22 22),Z1418,Z1418⟩,⟨(R u107 Z2237 107),Z5816,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2976 124),(R Z7255 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z751,Z4308,Z751,Z751⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5351,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2491 49),Z6156,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3208 u94 94),(R Z7388 u16 16),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4592,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1962,(R (R Z5502 u22 22) u112 112),Z1962,Z1962⟩,⟨(R u124 Z2674 124),Z6696,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z309,Z3756,Z309,Z309⟩,⟨(R u93 Z1292 93),Z4836,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2082,(R Z5693 u112 112),Z2082,Z2082⟩,⟨(R u87 Z2833 87),Z7010,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4026,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5250,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u45 Z2300 45),(R Z5855 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3015 43),(R Z7305 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4350 u22 22) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,Z5380,Z1771,Z1771⟩,⟨(R u113 Z2516 113),(R (R Z6248 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3262,(R Z7434 u92 92),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R (R Z7596 u64 64) u92 92),(R u65 Z23 65)⟩,⟨Z931,Z4454,Z931,Z931⟩,⟨Z1841,(R Z5434 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2552 113),(R Z6348 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3587,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1131,Z4680,Z1131,Z1131⟩,⟨Z1992,Z5617,Z1992,Z1992⟩,⟨(R Z2757 u22 22),(R Z6777 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u87 Z346 87),Z3813,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1353,Z4879,Z1353,Z1353⟩,⟨Z2177,Z5764,Z2177,Z2177⟩,⟨Z2871,(R (R Z7136 u64 64) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z558 107),Z4230,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1604,Z5292,Z1604,Z1604⟩,⟨(R u109 Z2327 109),Z6007,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7340 u16 16) u88 88),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3401,(R Z7682 u88 88),(R u1 Z41 1)⟩,⟨Z982,(R Z4496 u112 112),Z982,Z982⟩,⟨Z1879,(R Z5453 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z6448 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1193 87),Z4774,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2046,(R Z5638 u112 112),Z2046,Z2046⟩,⟨Z2780,(R Z6843 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R Z379 u16 16),Z3861,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1384,Z5196,Z1384,Z1384⟩,⟨(R u43 Z2224 43),Z5785,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R Z7192 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4256 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1627 30),(R Z5320 u22 22),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6080,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7372 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z7837,Z88⟩,⟨Z1003,(R Z4570 u112 112),Z1003,Z1003⟩,⟨(R u109 Z1924 109),(R Z5487 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2654 u60 60),(R Z6560 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z289,Z3682,Z289,Z289⟩,⟨(R Z1226 u23 23),(R Z4806 u22 22),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2062,Z5670,Z2062,Z2062⟩,⟨(R u87 Z2817 87),(R (R Z6920 u16 16) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z405 u88 88),Z3926,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u12 Z1425 12),(R Z5221 u22 22),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u107 Z2241 107),(R Z5823 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2983 124),Z7280,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z772,(R Z4324 u22 22),Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5356,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),Z6176,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3222,(R Z7393 u16 16),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3545,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4608,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1967,Z5588,Z1967,Z1967⟩,⟨(R u49 Z2688 49),Z6725,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3761,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1304,(R Z4844 u112 112),Z1304,Z1304⟩,⟨Z2091,(R Z5698 u112 112),Z2091,Z2091⟩,⟨Z2843,Z7022,Z2843,Z2843⟩⟩,⟨⟨Z505,Z4044,Z505,Z505⟩,⟨(R u30 Z1532 30),Z5254,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2308 45),Z5862,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3021 u60 60),(R Z7314 u16 16),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4362 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z5396,Z1778,Z1778⟩,⟨(R u113 Z2520 113),(R Z6272 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u124 Z3297 124),(R Z7449 u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R (R Z7646 u88 88) u92 92),(R u65 Z27 65)⟩,⟨Z936,Z4463,Z936,Z936⟩,⟨Z1858,(R (R Z5438 u22 22) u112 112),Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6380,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3602,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1144 u88 88),(R Z4696 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,Z5621,Z1996,Z1996⟩,⟨Z2764,Z6787,Z2764,Z2764⟩⟩,⟨⟨Z356,Z3826,Z356,Z356⟩,⟨(R Z1357 u92 92),Z4887,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2202,(R Z5769 u112 112),Z2202,Z2202⟩,⟨Z2878,(R Z7173 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z581 12),(R Z4235 u112 112),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1608,Z5301,Z1608,Z1608⟩,⟨(R u45 Z2332 45),Z6020,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7347 u16 16),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R Z7754 u92 92),(R u1 Z45 1)⟩,⟨Z991,Z4500,Z991,Z991⟩,⟨Z1884,(R Z5467 u22 22),Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R Z6468 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R (R u87 Z1197 87) u88 88),Z4783,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2050,(R Z5643 u112 112),Z2050,Z2050⟩,⟨Z2784,Z6863,Z2784,Z2784⟩⟩,⟨⟨Z384,Z3874,Z384,Z384⟩,⟨Z1401,Z5206,Z1401,Z1401⟩,⟨(R u107 Z2228 107),Z5792,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2952,(R Z7217 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z4275,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1661,(R Z5325 u22 22),Z1661,Z1661⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6100 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u30 Z3165 30),(R Z7378 u16 16),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7847 u64 64),(R u1 Z100 1)⟩,⟨Z1007,Z4575,Z1007,Z1007⟩,⟨Z1939,(R Z5492 u22 22),Z1939,Z1939⟩,⟨(R u124 Z2662 124),Z6648,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3708,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1276 u29 29),(R Z4811 u22 22),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2066,Z5680,Z2066,Z2066⟩,⟨(R u87 Z2822 87),(R Z6928 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3992 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1503 93),Z5240,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5828 u112 112),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u124 Z2987 124),(R Z7293 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z776,(R Z4332 u22 22),Z776,Z776⟩,⟨Z1746,Z5361,Z1746,Z1746⟩,⟨(R u113 Z2507 113),Z6216,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3236 u64 64),(R Z7399 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3553,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4626,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1975,(R Z5593 u112 112),Z1975,Z1975⟩,⟨(R u113 Z2712 113),(R Z6754 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z331,Z3765,Z331,Z331⟩,⟨(R u30 Z1312 30),Z4860,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2099 u112 112),Z5704,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2850,(R Z7026 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z510 u78 78),(R Z4194 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1572,Z5269,Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z5894,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7319 u16 16) u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4368 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1784,(R Z5403 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R Z6284 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3305,(R Z7478 u64 64),Z3305,Z3305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35293 ok35293)

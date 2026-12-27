import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38893 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 17046683683) (lf 15772000427) (lf 15772000427)) (node (lf 15772278987) (lf 9298113876334496874550) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465828) (lf 9002947931467330224136) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1812045835) (lf 3440961) (lf 1812045835) (lf 1812045835)) (node (lf 12282388627) (lf 1144008873553674264) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 8855446067257749012544) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 1062950677867495480) (lf 16175194347) (lf 16175194347))) (node (node (lf 1243039678052057092) (lf 3506545) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622809) (lf 8264961087021922041886) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 116010288283668) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028083) (lf 8781505959779352690736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8191075032088930599054) (lf 954870333990141982) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412128261) (lf 14228488276) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 950373883201585212) (lf 1876163) (lf 1876163)) (lf 68727329366077))) (node (node (node (lf 1597587) (lf 3293461) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 954873085252239432) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 113263120072776) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 936836692953399310) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 3244363) (lf 11610988683) (lf 11610988683)) (node (lf 1098981675520901284) (lf 138548666662936) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1745107) (lf 9150512914241415659596) (lf 1745107) (lf 1745107)) (node (lf 62129856946257) (lf 1098992669026058320) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 3539321) (lf 12282159239) (lf 12282159239)) (node (lf 16980091053) (lf 7527136360068471586846) (lf 16980091053) (lf 16980091053)) (node (lf 679963) (lf 116012436684880) (lf 679963) (lf 679963)) (node (lf 8121147495) (lf 7674701321951836094524) (lf 8121147495) (lf 8121147495))) (node (node (lf 303139) (lf 136350985551907) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1117004869317623884) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 7674476113383164837896) (lf 7047258181) (lf 7047258181)) (lf 14093884496544902398014))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1006706695) (lf 1006706695)) (node (lf 16040583345) (lf 1117015865977405536) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644899552838074382) (lf 131955220676686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 129753110380564) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706443) (lf 3490133) (lf 13892706443) (lf 13892706443)) (node (lf 105015777091751) (lf 9150512885654113337368) (lf 105015777091751) (lf 105015777091751)) (node (lf 679959) (lf 9372026969911710318676) (lf 679959) (lf 679959)) (node (lf 132507192074417) (lf 8560136017098110894116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 828750302635278472) (lf 3539327) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1144019871287656606) (lf 8855364983772758523934) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321741) (lf 1062972118746890278) (lf 6510321741) (lf 6510321741)) (lf 66528440295481)) (node (node (lf 15503646887) (lf 12885450816) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1135039059036438640) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813)) (lf 17114800369))) (node (node (node (lf 1677795335) (lf 3277107) (lf 1677795335) (lf 1677795335)) (node (lf 1071961176328683662) (lf 7822131139562495524888) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434569) (lf 138555109113976) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167084) (lf 936839992696242214) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225005487863463944) (lf 3195235) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 3825655833) (lf 819749700785061918) (lf 3825655833) (lf 3825655833)) (node (lf 1826967) (lf 1004399483322499084) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 8781587019075087368230) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684894363) (lf 94568940027934) (lf 12684894363) (lf 12684894363)) (node (lf 12953559201) (lf 9372062969021915398174) (lf 12953559201) (lf 12953559201)) (node (lf 1585320401457348696) (lf 1044957720908464176) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16711884985)) (node (node (lf 7046832165) (lf 14228676692) (lf 7046832165) (lf 7046832165)) (node (lf 119311039013001) (lf 8265006136212335362102) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 7674638242969750470664) (lf 15503777959) (lf 15503777959)) (lf 1144052860462170336)))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 900827140743299136) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 9372062982216054931510) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621449416) (lf 6936615359831718608908) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10403029131) (lf 3547567) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 8855256894083166552088) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353743) (lf 8855355999663247949896) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 1098981673909780540) (lf 17114734831) (lf 17114734831))) (node (node (lf 3691192343) (lf 3506547) (lf 3691192343) (lf 3691192343)) (node (lf 173731159212093) (lf 9371765731446508404766) (lf 173731159212093) (lf 173731159212093)) (node (lf 16711950553) (lf 127558314950676) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028069) (lf 8707800048277673082928) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140077751713934) (lf 1080971123556745246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 16912842876) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1004417078864248894) (lf 1892547) (lf 1892547)) (lf 14020088513050138345532))) (node (node (node (lf 1409392645) (lf 3473689) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 1135017070347386952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697860) (lf 136352864600136) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 6936723447322287325198) (lf 1941613) (lf 1941613))) (node (node (lf 13758472325) (lf 3457357) (lf 13758472325) (lf 13758472325)) (node (lf 134153036562596) (lf 7527172385566955733016) (lf 134153036562596) (lf 134153036562596)) (node (lf 1744981) (lf 9298239989218691383372) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 6494001601647080685604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759285257) (lf 3391869) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956063) (lf 8855301933377975222302) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 1004393987374891044) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800631) (lf 8707908145663846449220) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351843) (lf 12214255651) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 1080977171810222158) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 7674485120582419595272) (lf 7315693605) (lf 7315693605)) (lf 17114816759))) (node (node (node (lf 4765048839) (lf 3227943) (lf 4765048839) (lf 4765048839)) (node (lf 16040419495) (lf 1117024662070427760) (lf 16040419495) (lf 16040419495)) (node (lf 113813078204559) (lf 123159530176596) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 1044931877552914452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892837519) (lf 3490135) (lf 13892837519) (lf 13892837519)) (node (lf 100617327796375) (lf 8855392002071987912728) (lf 100617327796375) (lf 100617327796375)) (node (lf 974871) (lf 1004380791356112904) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 8707800041680603316260) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161576584) (lf 878288798956634136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356228145) (lf 8855392005370522796062) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 1004407181917274154) (lf 8389369933) (lf 8389369933)) (lf 13872496543863466033208)) (node (node (lf 3288653861) (lf 13422362691) (lf 3288653861) (lf 3288653861)) (node (lf 99135754527523827993837576) (lf 105565330604086) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274535) (lf 8560027915313891016712) (lf 7047274535) (lf 7047274535)) (lf 17114734785))) (node (node (node (lf 4899151881) (lf 3424567) (lf 4899151881) (lf 4899151881)) (node (lf 925745) (lf 9297870665461944008728) (lf 925745) (lf 925745)) (node (lf 7583965263) (lf 7822320312737077985344) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 846773497706807344) (lf 1957999) (lf 1957999))) (node (node (lf 1225023082331209736) (lf 3244397) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 8120705081) (lf 927836091842150430) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002143725928598) (lf 1004407179904008204) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 8560090987698906873904) (lf 2007157) (lf 2007157))) (node (node (lf 12617777306) (lf 819741998096760862) (lf 12617777306) (lf 12617777306)) (node (lf 7121298999747529801888) (lf 918834391085056054) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101206689) (lf 1099000916437008432) (lf 15101206689) (lf 15101206689)) (lf 8523849851)) (node (node (lf 3825606665) (lf 16107044899) (lf 3825606665) (lf 3825606665)) (node (lf 8560226109437932765320) (lf 9150485880549023481910) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642341) (lf 7674674271766769500168) (lf 66528037642341) (lf 66528037642341)) (lf 1144050660901912768)))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 954870336271843392) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 113262583201856) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 7674584201973245181964) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 12685041829) (lf 105563317338136) (lf 12685041829) (lf 12685041829)) (node (lf 132506252353737) (lf 9371873840927309676616) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943823) (lf 1071961175657136190) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893331) (lf 3309941) (lf 10268893331) (lf 10268893331)) (node (lf 12953559213) (lf 113260301500446) (lf 12953559213) (lf 12953559213)) (node (lf 16711884953) (lf 116010289201200) (lf 16711884953) (lf 16711884953)) (node (lf 16712114389) (lf 8560136028093227171896) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677910169) (lf 1135014319085289502) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111478853765) (lf 1080973873275338824) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1099000917376532542) (lf 1925283) (lf 1925283)) (lf 16980598973))) (node (node (node (lf 4630814725) (lf 3359007) (lf 4630814725) (lf 4630814725)) (node (lf 11879669927) (lf 1117004870861127756) (lf 11879669927) (lf 11879669927)) (node (lf 1062963875027648652) (lf 116561923440716) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68727060930661) (lf 6936804512115580141582) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3440975) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 9150485864056349065240) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 9298113889528636407886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 7674593222366639472676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560988168) (lf 3506557) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691372703) (lf 9150485867354883948574) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 1004407181514620964) (lf 1728715) (lf 1728715)) (lf 16712130743)) (node (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 1080980470345105492) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 846764700003172360) (lf 15906709733) (lf 15906709733)) (lf 17114783935))) (node (node (node (lf 13355786375) (lf 3162411) (lf 13355786375) (lf 13355786375)) (node (lf 16040583335) (lf 1144052856904466556) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125265038) (lf 139652204838996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 765702107344224292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435940877) (lf 3375457) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651925142) (lf 9150593950447406153752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 1004399483054063624) (lf 1777863) (lf 1777863)) (node (lf 16175145137) (lf 6789194543922755797030) (lf 16175145137) (lf 16175145137))) (node (node (lf 2080595979) (lf 10939990040) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047669808) (lf 8855446048566051340318) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 1004403883784994864) (lf 778271) (lf 778271)) (lf 136905775554793)) (node (node (lf 3825606695) (lf 13690830915) (lf 3825606695) (lf 3825606695)) (node (lf 110514274869385) (lf 116560447045686) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 7674593206973476683784) (lf 16040927463) (lf 16040927463)) (lf 16980582593))) (node (node (node (lf 110511187370117) (lf 3244349) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174817457) (lf 900814493675225112) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 9298059838636526469184) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897103) (lf 1062946279820984368) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 3211631) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 1116987276192055326) (lf 12953526455) (lf 12953526455)) (node (lf 5973385241) (lf 1004393985898496014) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867109) (lf 8560118009296671146032) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1302559) (lf 10603749406) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 1080963977670688822) (lf 614467) (lf 614467)) (node (lf 827427) (lf 1004407182856798264) (lf 827427) (lf 827427)) (lf 8523833451)) (node (node (lf 10920940896786848202760) (lf 16643981347) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1663051) (lf 8855355989767643299894) (lf 1663051) (lf 1663051)) (node (lf 8121032777) (lf 8560136001704948105224) (lf 8121032777) (lf 8121032777)) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 1116999922857476160) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 136352327729216) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 738678309348737038) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3424585) (lf 1155085) (lf 1155085)) (node (lf 16443220153) (lf 116558433779736) (lf 16443220153) (lf 16443220153)) (node (lf 1080987069898670280) (lf 9298239987019668127816) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718415) (lf 1062957274937262148) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (node (lf 16980123837) (lf 136350046027806) (lf 16980123837) (lf 16980123837)) (node (lf 761883) (lf 116010826072120) (lf 761883) (lf 761883)) (node (lf 9298276040563618513108) (lf 8560226100085774745656) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15100813465) (lf 1409091) (lf 15100813465) (lf 15100813465)) (node (lf 7822338331541218279556) (lf 927853684967718988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1099005867393450088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1139548161054703804))) (node (node (node (lf 11074117765) (lf 3490079) (lf 11074117765) (lf 11074117765)) (node (lf 12819243175) (lf 1080980471888609364) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465414) (lf 138552156323916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144652) (lf 8781587005880947834894) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 43432789794827) (lf 3375445) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407757334) (lf 9150503878454858579992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134154714497220) (lf 9150593983432754987092) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507192107241) (lf 7010555471708161441828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094462601) (lf 3408255) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 9150503881753393463326) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 1004406082137194534) (lf 1663131) (lf 1663131)) (lf 17114783927)) (node (node (lf 1026915284114751620) (lf 1116999922186387510) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777927) (lf 1117015864433901664) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 1044923083607834632) (lf 16443613413) (lf 16443613413)) (lf 17114833145))) (node (node (node (lf 11208417415) (lf 3309867) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176731369638) (lf 7084261376612771282968) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412365) (lf 139653010145376) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 936838893184614436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288440841) (lf 3490145) (lf 3288440841) (lf 3288440841)) (node (lf 1515577) (lf 9372026936926361485336) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 950373879711924232) (lf 2023635) (lf 2023635)) (node (lf 7852679219) (lf 8560136018197622521894) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269899) (lf 900809545872900120) (lf 1269899) (lf 1269899)) (node (lf 12953575601) (lf 9150666011339979096094) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 950367285326413872) (lf 1826975) (lf 1826975)) (lf 16712114393)) (node (node (lf 7046897703) (lf 13825065027) (lf 7046897703) (lf 7046897703)) (node (lf 114912455598217) (lf 138550679928886) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 6789194527430081380360) (lf 16577847527) (lf 16577847527)) (lf 16712081633))) (node (node (node (lf 109961364447366) (lf 3244351) (lf 109961364447366) (lf 109961364447366)) (node (lf 1378131176212152338) (lf 1008900884732313624) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 6510223433) (lf 7822347334334842257472) (lf 6510223433) (lf 6510223433)) (node (lf 13503584177088541573222) (lf 846777895753318456) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46730922074117) (lf 3408241) (lf 46730922074117) (lf 46730922074117)) (node (lf 136902151184567) (lf 7084369466302363254814) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 1004407180038225934) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250681444) (lf 7674692308155511570480) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10551960982613777399830) (lf 900809546275553310) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 12886310976) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1062972119954849848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17114816755)) (node (node (lf 1342130965958639626) (lf 16912449571) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 99740291179273090748661770) (lf 7822347328837284118582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 7674728314962298044424) (lf 132506789388489) (lf 132506789388489)) (lf 3260675))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 15771984011) (lf 17046986878) (lf 15771984011) (lf 15771984011)) (node (lf 13893197963) (lf 9298167919530025418806) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 8707908112678497615880) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2885787659) (lf 3473729) (lf 2885787659) (lf 2885787659)) (node (lf 16308953267) (lf 100065759117336) (lf 16308953267) (lf 16308953267)) (node (lf 132505178595533) (lf 9371954901322555981888) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 1098979474886524984) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678253408260) (lf 3539313) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1116998273120780440) (lf 8855256897381701435422) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711885013) (lf 122607358050324) (lf 16711885013) (lf 16711885013)) (node (lf 16712114419) (lf 7674728336952530599984) (lf 16712114419) (lf 16712114419))) (node (node (lf 8191210140627843104918) (lf 1008895937332641822) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 15033794656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1044957721713770556) (lf 1876131) (lf 1876131)) (lf 14020088513050675347548))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1008916280780783688) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 116561655005256) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 6125057700878335901710) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758472331) (lf 3375437) (lf 13758472331) (lf 13758472331)) (node (lf 134153036562610) (lf 139648178307096) (lf 134153036562610) (lf 134153036562610)) (node (lf 1728707) (lf 9298086866831360507980) (lf 1728707) (lf 1728707)) (node (lf 62129856946225) (lf 1062977066146562152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 7600923336363444011038) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 122609506451536) (lf 1007691) (lf 1007691)) (node (lf 8121147447) (lf 8560172060188781084734) (lf 8121147447) (lf 8121147447))) (node (node (lf 319523) (lf 139649520484387) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 1135019267827138636) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 720654014831771656) (lf 7047258149) (lf 7047258149)) (lf 14093884496544365527102))) (node (node (node (lf 4764803079) (lf 3309861) (lf 4764803079) (lf 4764803079)) (node (lf 16040468623) (lf 1135030264486920288) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967755) (lf 136353267253326) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 134151156957204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480967) (lf 3539285) (lf 10671480967) (lf 10671480967)) (node (lf 135802505339063) (lf 9298086838244058185752) (lf 135802505339063) (lf 135802505339063)) (node (lf 778263) (lf 9298276022413756923988) (lf 778263) (lf 778263)) (node (lf 16175194321) (lf 7674701308757696561188) (lf 16175194321) (lf 16175194321))) (node (node (lf 972865490711134344) (lf 131954482479139) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1581121) (lf 9150512888952648220702) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 1099000915765919782) (lf 8389402717) (lf 8389402717)) (lf 66528306077753)) (node (node (lf 15503515783) (lf 13087801408) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 1144046258291196016) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 6493992579054663139336) (lf 15369543845) (lf 15369543845)) (lf 17114800353))) (node (node (node (lf 1677795333) (lf 3309875) (lf 1677795333) (lf 1677795333)) (node (lf 1450033) (lf 8264852997332330070040) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 139654620758136) (lf 5436465225) (lf 5436465225)) (node (lf 8855504637150434525356) (lf 792727003643379754) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225023080049508360) (lf 3228003) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8120639543) (lf 11544018974) (lf 8120639543) (lf 8120639543)) (node (lf 2023623) (lf 1004403881369075724) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 8560081977201117233194) (lf 16577880243) (lf 16577880243))) (node (node (lf 12684845197) (lf 94568603738142) (lf 12684845197) (lf 12684845197)) (node (lf 12953526449) (lf 9372080983420424912926) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 1062972119417978928) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136904835801273)) (node (node (lf 3825508361) (lf 15033172003) (lf 3825508361) (lf 3825508361)) (node (lf 128107132035209) (lf 9371810780636921724982) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 8560081958509419560968) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1144052860462170304)))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 918839888039215168) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 9372080996614564446262) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 7674485122781442850828) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3178821) (lf 11476770955) (lf 11476770955)) (node (lf 12685090995) (lf 9150404799263056248856) (lf 12685090995) (lf 12685090995)) (node (lf 123709085556937) (lf 9150503904843137646664) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 882809991307231294) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080563219) (lf 3178869) (lf 2080563219) (lf 2080563219)) (node (lf 173731159212093) (lf 105563719991326) (lf 173731159212093) (lf 173731159212093)) (node (lf 15101272217) (lf 122606553661476) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028053) (lf 9002947953457562779696) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10805829785) (lf 1116982328389730334) (lf 10805829785) (lf 10805829785)) (node (lf 125907840344261) (lf 17047060606) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1044957721847988286) (lf 1892515) (lf 1892515)) (lf 14020088509751603462204))) (node (node (node (lf 4630618117) (lf 3490073) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 1144024269602144328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936861435992506508) (lf 138551887888456) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930667) (lf 6936741461720796839950) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552835717) (lf 3490125) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 7600959361861928157208) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9372026965513663807564) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 6789149506826970382372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216672799) (lf 9298023791147809767454) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 950356289404665892) (lf 1827019) (lf 1827019)) (node (lf 16712130803) (lf 8707908152260916215888) (lf 16712130803) (lf 16712130803))) (node (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 5302181895) (lf 1117005968829251662) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 936823494652624904) (lf 7852564549) (lf 7852564549)) (lf 17114816751))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9597689991) (lf 9597689991)) (node (lf 12819193999) (lf 1135039060579942512) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 131955623329876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 936849882931986452) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927828394254614662) (lf 3359067) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135801968418983) (lf 9150539907251877609496) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038938879508502) (lf 122606285029384) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16175177937) (lf 8781587017975575740452) (lf 16175177937) (lf 16175177937))) (node (node (lf 972878685320454280) (lf 94568939978776) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 35738222010417) (lf 9150539910550412492830) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 1044957720505810986) (lf 794719) (lf 794719)) (lf 13872496543862660726840)) (node (node (lf 3825524773) (lf 13423370312) (lf 3825524773) (lf 3825524773)) (node (lf 99135754527527676485877768) (lf 109963377180726) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 6494001586253917896712) (lf 7449927751) (lf 7449927751)) (lf 17114603713))) (node (node (node (lf 598025) (lf 3506487) (lf 598025) (lf 598025)) (node (lf 7583834161) (lf 9371657641756916432920) (lf 7583834161) (lf 7583834161)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 855780696961564720) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1204243) (lf 3260781) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 954857689606422558) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288981) (lf 1044957718492545036) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867123) (lf 7010591507102250238000) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 103364831690892) (lf 878301993499017246) (lf 103364831690892) (lf 103364831690892)) (node (lf 1597507) (lf 927841590339813430) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 1004403883919212594) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 8389615731)) (node (node (lf 7046897713) (lf 16107462768) (lf 7046897713) (lf 7046897713)) (node (lf 8560262138234951729288) (lf 7600977392753112088630) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 8560117987306438590472) (lf 66528037642313) (lf 66528037642313)) (lf 1135043461647171776)))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 1138823) (lf 1138823)) (node (lf 103915460059277) (lf 1008913531800387648) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827885064449117683724) (lf 116561118134336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 6936768482219049484300) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476885643) (lf 3342661) (lf 11476885643) (lf 11476885643)) (node (lf 16443220147) (lf 109961363914776) (lf 16443220147) (lf 16443220147)) (node (lf 1008921229322191048) (lf 9298113886230101524552) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773452495) (lf 1098982773421408318) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (node (lf 1581245) (lf 116558836432926) (lf 1581245) (lf 1581245)) (node (lf 9150593986187708924056) (lf 122607358967856) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980549861) (lf 8707709980683172020280) (lf 16980549861) (lf 16980549861))) (node (node (lf 123705863954585) (lf 1144003926154002462) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 1117002670294368328) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1004417079266902084) (lf 1990851) (lf 1990851)) (lf 139105067180221))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9463472261) (lf 9463472261)) (node (lf 12819243179) (lf 1135019269370642508) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 123158993305676) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 7674674275065304383502) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080497675) (lf 3457359) (lf 2080497675) (lf 2080497675)) (node (lf 34638307680295) (lf 9371846792941266337816) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 8855446074954330406990) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13577312605488510795824) (lf 8560036937906308562980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330573028832560971784) (lf 3539325) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117047) (lf 9298059819944828796958) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 1044957720103157796) (lf 2056403) (lf 2056403)) (lf 17114783987)) (node (node (lf 1315106069256880132) (lf 927841584031383587) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13490512007) (lf 1117009267364134996) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 855771899257929736) (lf 16443580645) (lf 16443580645)) (lf 17114718399))) (node (node (node (lf 10134610055) (lf 3195179) (lf 10134610055) (lf 10134610055)) (node (lf 16040386703) (lf 774706007527112728) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 131956428636256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 792723705108496420) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3288457225) (lf 3408225) (lf 3288457225) (lf 3288457225)) (node (lf 9076626847213796245654) (lf 9298167903037351002136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 1004403881100640264) (lf 2023641) (lf 2023641)) (node (lf 16174948529) (lf 8560081975002093977638) (lf 16174948529) (lf 16174948529))) (node (node (lf 1270031589404983306) (lf 10201096216) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1441187618913452080) (lf 9150593953745941037086) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843423) (lf 950362887279837232) (lf 1843423) (lf 1843423)) (lf 16712130793)) (node (node (lf 3288653833) (lf 13691805772) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614601) (lf 123157516910646) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 8560036922513145774088) (lf 16577798375) (lf 16577798375)) (lf 16980517089))) (node (node (node (lf 83572078723204) (lf 3277117) (lf 83572078723204) (lf 83572078723204)) (node (lf 132504104607917) (lf 918828892184739864) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223437) (lf 8855355995265201438784) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574799) (lf 1071953479075741744) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013756563) (lf 3244399) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 1135001674701570078) (lf 12416639129) (lf 12416639129)) (node (lf 6510288969) (lf 950356287928270862) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867093) (lf 8707691961886615994416) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696870935) (lf 13087522846) (lf 34636696870935) (lf 34636696870935)) (node (lf 1614019) (lf 1116992774689718326) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1004410481391730744) (lf 876647) (lf 876647)) (lf 17114833147)) (node (node (lf 10920940896786848186376) (lf 16644333688) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 5302231115) (lf 9150503894947532996662) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 7231979435594699227144) (lf 136905372803303) (lf 136905372803303)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 3195157) (lf 1204363) (lf 1204363)) (node (lf 130304812916909) (lf 1135014321366990912) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 138551351017536) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 747685508603494414) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167489035) (lf 3457353) (lf 5167489035) (lf 5167489035)) (node (lf 16443187365) (lf 123155503644696) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898653896) (lf 9372026963314640552008) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017742) (lf 1071964474192019524) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282159251) (lf 3449251) (lf 12282159251) (lf 12282159251)) (node (lf 1548461) (lf 138549069316126) (lf 1548461) (lf 1548461)) (node (lf 778315) (lf 122607895838776) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 8707800052675719594040) (lf 2023543) (lf 2023543))) (node (node (lf 15101075617) (lf 1597612) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 954875282731991116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 5239505895649074839560) (lf 1876069) (lf 1876069)) (lf 2089087))) (node (node (node (lf 13221601413) (lf 3522847) (lf 13221601413) (lf 13221601413)) (node (lf 11879637135) (lf 1117009268907638868) (lf 11879637135) (lf 11879637135)) (node (lf 100948774286038799349235726) (lf 139651667968076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590604) (lf 96767761055764) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 43432789794823) (lf 3391829) (lf 43432789794823) (lf 43432789794823)) (node (lf 101717107957927) (lf 9298077831044803428376) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 9371954912317672259668) (lf 729159) (lf 729159)) (node (lf 16175194349) (lf 8560081973902582349860) (lf 16175194349) (lf 16175194349))) (node (node (lf 101715631349897) (lf 3441023) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325175) (lf 9298077834343338311710) (lf 17114325175) (lf 17114325175)) (node (lf 2056347) (lf 1004407181648838694) (lf 2056347) (lf 2056347)) (lf 16577781943)) (node (node (lf 1368103) (lf 1144021519950659638) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1135030262943416416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 1062937482117349384) (lf 15906676933) (lf 15906676933)) (lf 17114833137))) (node (node (node (lf 13356032135) (lf 3162419) (lf 13356032135) (lf 13356032135)) (node (lf 1071953479747289230) (lf 7379409281792660979736) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434573) (lf 136355548954736) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 1044925284241702948) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435924489) (lf 3514795) (lf 5435924489) (lf 5435924489)) (node (lf 4362543159) (lf 9298275989428408090648) (lf 4362543159) (lf 4362543159)) (node (lf 1728663) (lf 1004417075240370184) (lf 1728663) (lf 1728663)) (node (lf 111830139851395719213236274) (lf 8560145025396877279270) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671579283) (lf 1135014318682636312) (lf 10671579283) (lf 10671579283)) (node (lf 12953575585) (lf 9298239963929923944478) (lf 12953575585) (lf 12953575585)) (node (lf 1843297) (lf 1004410480854859824) (lf 1843297) (lf 1843297)) (lf 16712114361)) (node (node (lf 7046750217) (lf 13826023502) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906181) (lf 139650191573046) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 6936768480020026228744) (lf 16040911047) (lf 16040911047)) (lf 16712081601))) (node (node (node (lf 109961364447364) (lf 3350935) (lf 109961364447364) (lf 109961364447364)) (node (lf 1378164161762451490) (lf 1080958478770372632) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 7583965257) (lf 8855392024062220468288) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666995278) (lf 855785095008075832) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1243006692703223812) (lf 3441009) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136901614297241) (lf 7379517371482252951582) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973286937) (lf 1044957718626762766) (lf 5973286937) (lf 5973286937)) (node (lf 13724918087124272316500) (lf 7231979457584931782704) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 13423181896) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1071979319209607224) (lf 1892581) (lf 1892581)) (lf 17114816747)) (node (node (lf 1342130965958639626) (lf 16912769148) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893214411) (lf 8265069186607118663734) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 8560226073697495678984) (lf 136904835899593) (lf 136904835899593)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 1053936882281627786) (lf 17046683715) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 9371954895824997842998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129425608) (lf 6051171644292049518604) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2885804043) (lf 3506497) (lf 2885804043) (lf 2885804043)) (node (lf 16308920467) (lf 7527091320773662916632) (lf 16308920467) (lf 16308920467)) (node (lf 123709085573321) (lf 9150666030031676768320) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194343) (lf 855787294031331388) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 9150404802561591132190) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 122607894986772) (lf 14564368537) (lf 14564368537)) (node (lf 16980549875) (lf 8707746005082144538672) (lf 16980549875) (lf 16980549875))) (node (node (lf 8191210140627843104910) (lf 1008913529518686238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115941660810297348) (lf 16107536496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1071979319478042684) (lf 1925351) (lf 1925351)) (lf 14020088513050675347516))) (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (node (lf 130304812884109) (lf 1080973874818842696) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 123158724870216) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 7010501416418004992014) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835723) (lf 3391821) (lf 112711552835723) (lf 112711552835723)) (node (lf 134152768077988) (lf 7527136356769936703512) (lf 134152768077988) (lf 134152768077988)) (node (lf 1990867) (lf 9371873843126332932172) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 1099008062188847212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 7822284265248361283614) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 127558315409512) (lf 614427) (lf 614427)) (node (lf 8523800691) (lf 8560226103384309628990) (lf 8523800691) (lf 8523800691))) (node (node (lf 352291) (lf 139649520787582) (lf 352291) (lf 352291)) (node (lf 6912811079) (lf 1144026467081896012) (lf 6912811079) (lf 6912811079)) (node (lf 7852630117) (lf 6493893499862860808200) (lf 7852630117) (lf 7852630117)) (lf 14093884494345342271550))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 12819194023) (lf 1144037461594194016) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967751) (lf 138552290541646) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127639757) (lf 855780690384781332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113810124955783) (lf 3359063) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802102669479) (lf 9371873814539030609944) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 9372081013107238862932) (lf 974919) (lf 974919)) (node (lf 16175194289) (lf 8560145024297365651492) (lf 16175194289) (lf 16175194289))) (node (node (lf 972878685320454294) (lf 138551552344099) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 35738356260921) (lf 9371873817837565493278) (lf 35738356260921) (lf 35738356260921)) (node (lf 6241820749) (lf 1004399485335765034) (lf 6241820749) (lf 6241820749)) (lf 13872496543863466164312)) (node (node (lf 127005875298439) (lf 13422362659) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 1135043457082949752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 7010501413119470108680) (lf 1892455) (lf 1892455)) (lf 17114800321))) (node (node (node (lf 40133852209157) (lf 3359031) (lf 40133852209157) (lf 40133852209157)) (node (lf 532529) (lf 8855148807692109463576) (lf 532529) (lf 532529)) (node (lf 62128917192783) (lf 139654889193596) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 801737501433020464) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1225023082331226124) (lf 3309923) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 66524279136281) (lf 900814494077878302) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 1004406080392364044) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 7674692304856976687146) (lf 16846315699) (lf 16846315699))) (node (node (lf 12684894349) (lf 819741997224189982) (lf 12684894349) (lf 12684894349)) (node (lf 12953526433) (lf 12215222326) (lf 12953526433) (lf 12953526433)) (node (lf 1585320401457315920) (lf 1071979318672736304) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9187586568371679461560)) (node (node (lf 7046897701) (lf 15033720928) (lf 7046897701) (lf 7046897701)) (node (lf 8560262142083443769540) (lf 7822320307239519846454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 8707655911099364409352) (lf 1908841) (lf 1908841)) (lf 1144052860462039232)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 918841539252813888) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551661581) (lf 109964048269376) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 8559928838321111941132) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3227973) (lf 13624254603) (lf 13624254603)) (node (lf 12416606373) (lf 9297978751853001097240) (lf 12416606373) (lf 12416606373)) (node (lf 132505178579145) (lf 9298077857433082495048) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485263) (lf 1044939577892864062) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080563207) (lf 3228021) (lf 2080563207) (lf 2080563207)) (node (lf 21207416893) (lf 109961766567966) (lf 21207416893) (lf 21207416893)) (node (lf 16711885001) (lf 122606687879206) (lf 16711885001) (lf 16711885001)) (node (lf 16980582645) (lf 8707908134668730171440) (lf 16980582645) (lf 16980582645))) (node (node (lf 12953329823) (lf 1116999920575774750) (lf 12953329823) (lf 12953329823)) (node (lf 112713432342661) (lf 927851485944463432) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1062972120357503038) (lf 1990891) (lf 1990891)) (lf 16980599029))) (node (node (node (lf 2483200005) (lf 3522841) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1008918479804039244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 139651399532616) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129722712141) (lf 6936768483318561112078) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13758734477) (lf 3359055) (lf 13758734477) (lf 13758734477)) (node (lf 34638441930803) (lf 7822320290746845429784) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632900) (lf 9372062994310682837068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 6936723459416915230756) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573011789929414664) (lf 3441021) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1432213955031851062) (lf 7600959365160463040542) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 2056415) (lf 1004399484933111844) (lf 2056415) (lf 2056415)) (lf 17114800375)) (node (node (lf 1400995) (lf 12214362166) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 1144027566593523790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 792721504474628104) (lf 7852564517) (lf 7852564517)) (lf 17114816703))) (node (node (node (lf 10134560903) (lf 3457321) (lf 10134560903) (lf 10134560903)) (node (lf 16040419471) (lf 1144046259834699888) (lf 16040419471) (lf 16040419471)) (node (lf 8191291231262545068174) (lf 136353669906516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 1062950674377408532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739465) (lf 3391835) (lf 1006739465) (lf 1006739465)) (node (lf 7010591510958326464662) (lf 9371900836136794882072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 1004392885984198664) (lf 1777875) (lf 1777875)) (node (lf 16175177905) (lf 8707908128071660404772) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269787) (lf 107213927677976) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 9298113863140357341214) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 1004400585250062384) (lf 778319) (lf 778319)) (lf 13872496542763149099064)) (node (node (lf 2617548809) (lf 13690830883) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485861384) (lf 112162400469046) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 6789149491433807593480) (lf 7449927719) (lf 7449927719)) (lf 16980582641))) (node (node (node (lf 4899151881) (lf 3227961) (lf 4899151881) (lf 4899151881)) (node (lf 12953460909) (lf 819749700382408728) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 8855337980866691924032) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929871) (lf 936845490254381104) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (node (lf 8120639513) (lf 1008900885134966814) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 122606285078542) (lf 5973385289) (lf 5973385289)) (node (lf 66528306159701) (lf 7231952435987167510576) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12617728140) (lf 10603487262) (lf 12617728140) (lf 12617728140)) (node (lf 565315) (lf 954863188104085558) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1044957721042681906) (lf 843877) (lf 843877)) (lf 8389615723)) (node (node (lf 7046832137) (lf 16107044931) (lf 7046832137) (lf 7046832137)) (node (lf 8560262142083443769480) (lf 7822338321638029361206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121098345) (lf 7010609499510527197192) (lf 8121098345) (lf 8121098345)) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 1080971125838446656) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 123158187999296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 7674638245168773726220) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3211591) (lf 13624500363) (lf 13624500363)) (node (lf 16443138213) (lf 112160387203096) (lf 16443138213) (lf 16443138213)) (node (lf 1080978823360118984) (lf 8855446071655795523656) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718439) (lf 936856485370658884) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893319) (lf 3375481) (lf 10268893319) (lf 10268893319)) (node (lf 12953559213) (lf 123155906297886) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 122607493185586) (lf 761931) (lf 761931)) (node (lf 16980549845) (lf 7674701319752812838968) (lf 16980549845) (lf 16980549845))) (node (node (lf 123708011454623) (lf 1144021518340046878) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 1135017068803883080) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1062977070374420584) (lf 1990819) (lf 1990819)) (lf 16980549869))) (node (node (node (lf 11074084997) (lf 3440927) (lf 11074084997) (lf 11074084997)) (node (lf 11879669903) (lf 1144026468625399884) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806791) (lf 131955086458956) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792429645) (lf 8560226076996030562318) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2080497671) (lf 3490127) (lf 2080497671) (lf 2080497671)) (node (lf 93696104730989123407855638) (lf 8265060162915189489688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118761551708356) (lf 9372062995410194464846) (lf 118761551708356) (lf 118761551708356)) (node (lf 13577312605488242360368) (lf 6789167521225479897124) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88520954929289) (lf 3359103) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575583) (lf 9371846796239801221150) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 1004399485067329574) (lf 1728667) (lf 1728667)) (lf 16577880247)) (node (node (lf 11611185285) (lf 927841584031490102) (lf 11611185285) (lf 11611185285)) (node (lf 15503843527) (lf 1135023665873649748) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 882793497022201864) (lf 15638241477) (lf 15638241477)) (lf 140204578824383))) (node (node (node (lf 11208351879) (lf 3244331) (lf 11208351879) (lf 11208351879)) (node (lf 16040583311) (lf 6715326495137909162008) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 136354475212896) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 828752502127525924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435940873) (lf 3440993) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651826838) (lf 9371954879332323426328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 1004406080123928584) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 6936804525309719674918) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302683) (lf 13087473688) (lf 1302683) (lf 1302683)) (node (lf 12953575613) (lf 9298167906335885885470) (lf 12953575613) (lf 12953575613)) (node (lf 1827023) (lf 1004406082808283184) (lf 1827023) (lf 1827023)) (lf 16712130745)) (node (node (lf 7046832167) (lf 13825064995) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147913) (lf 131953610063926) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7231889363602151653384) (lf 15638257863) (lf 15638257863)) (lf 16980517057))) (node (node (node (lf 900803497552822404) (lf 3309885) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131954281685164) (lf 927836091439497240) (lf 131954281685164) (lf 131954281685164)) (node (lf 7583965261) (lf 9150503900445091135552) (lf 7583965261) (lf 7583965261)) (node (lf 69826438324303) (lf 1098975076840013872) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 945853788618670227) (lf 3285391) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622839) (lf 1144008873956327454) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 1004399483456716814) (lf 8120967257) (lf 8120967257)) (node (lf 66528306045013) (lf 9002839867066505691184) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 34636696870927) (lf 864780749256523806) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630403) (lf 1135007173199233078) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 950373882933149752) (lf 942183) (lf 942183)) (lf 16980599027)) (node (node (lf 163830118498314) (lf 16643981379) (lf 163830118498314) (lf 163830118498314)) (node (lf 7181279307) (lf 9298077847537477845046) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404873) (lf 7674701293364533772296) (lf 132506789404873) (lf 132506789404873)) (lf 3227907)))) (node (node (node (node (lf 1335435) (lf 3227925) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 1144021520621748288) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 139650862661696) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 792721504877281294) (lf 16846282987) (lf 16846282987))) (node (node (lf 5167489029) (lf 3490121) (lf 5167489029) (lf 5167489029)) (node (lf 16443220133) (lf 131951596797976) (lf 16443220133) (lf 16443220133)) (node (lf 696403) (lf 9372062992111659581512) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 1098986071956291652) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 3473785) (lf 10671546503) (lf 10671546503)) (node (lf 16980091053) (lf 139648580960286) (lf 16980091053) (lf 16980091053)) (node (lf 680011) (lf 122608164274236) (lf 680011) (lf 680011)) (node (lf 8121147507) (lf 8707908139066776682552) (lf 8121147507) (lf 8121147507))) (node (node (lf 123708011454617) (lf 123156845821987) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 1008918478260535372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 6493884492663606050824) (lf 7315726437) (lf 7315726437)) (lf 69827243663423))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (node (lf 16040468647) (lf 1135023667417153620) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465358) (lf 116562057658446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314358860) (lf 101165807632404) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10671480971) (lf 3424597) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957911) (lf 9371864807339775852568) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 9150666041026793046100) (lf 974937) (lf 974937)) (node (lf 16175194345) (lf 6936804524210208047140) (lf 16175194345) (lf 16175194345))) (node (node (lf 119307817394313) (lf 3473791) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551833759) (lf 9371864810638310735902) (lf 140200551833759) (lf 140200551833759)) (node (lf 1126021966727823514) (lf 1004410480183771174) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 9372063017957968363702)) (node (node (lf 10847144912192639614982) (lf 12885426211) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 1144037462198173792) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1071944681372106760) (lf 15906676901) (lf 15906676901)) (lf 17114833121))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731369614) (lf 7526983234382605828120) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5436465229) (lf 138554572243056) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 1098968479770247204) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5436219405) (lf 3539297) (lf 5436219405) (lf 5436219405)) (node (lf 35737953558553) (lf 9372062965723380514840) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 1044957718224109576) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 8560226090190170095654) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579275) (lf 1144003925751349272) (lf 10671579275) (lf 10671579275)) (node (lf 12953559225) (lf 9372026940224896368670) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 1004417077924724784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905641238713)) (node (node (lf 3825606693) (lf 14227767331) (lf 3825606693) (lf 3825606693)) (node (lf 119310502109321) (lf 7527136373262611120182) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 7010555456314998652936) (lf 16040911015) (lf 16040911015)) (lf 16711950529))) (node (node (node (lf 1138699) (lf 3375425) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 1116987275789402136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7584096337) (lf 9150539929242110165056) (lf 7584096337) (lf 7584096337)) (node (lf 13503584176538450182222) (lf 882806692772347960) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1243039678253408274) (lf 3457393) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 12953526425) (lf 7527091324072197799966) (lf 12953526425) (lf 12953526425)) (node (lf 8120901657) (lf 14966587412) (lf 8120901657) (lf 8120901657)) (node (lf 13724936101522781798484) (lf 8560145030894435418160) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10551960982613777367054) (lf 918841536971112478) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 55531042054213) (lf 13691617356) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925349) (lf 1099000916973879352) (lf 1925349) (lf 1925349)) (lf 1144052860663513322)) (node (node (lf 1342130965958639626) (lf 16912449603) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15772262603) (lf 8265096208204882935862) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 8707800026287440527368) (lf 136905372803273) (lf 136905372803273)) (lf 3293443))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 17047249022) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 9372026953419035902006) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465800) (lf 6493893502061884063756) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9597722763) (lf 3522881) (lf 9597722763) (lf 9597722763)) (node (lf 133602945163411) (lf 8264961083723387158552) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595529) (lf 9298276011418640646208) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 936852087324147772) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 3391859) (lf 2080579607) (lf 2080579607)) (node (lf 21206925373) (lf 9297978755151535980574) (lf 21206925373) (lf 21206925373)) (node (lf 15101272265) (lf 122608297689108) (lf 15101272265) (lf 15101272265)) (node (lf 16443662549) (lf 8560226095687728234544) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140627843072142) (lf 1080953531370700830) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115943859833552900) (lf 16644407416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1004410481794383934) (lf 1990887) (lf 1990887)) (lf 14020088513050675216444))) (node (node (node (lf 1409359877) (lf 3424537) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1117002671837872200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 131954818023496) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 7674584203072756809742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988677) (lf 3440973) (lf 11610988677) (lf 11610988677)) (node (lf 134153036513444) (lf 9150449835259330035736) (lf 134153036513444) (lf 134153036513444)) (node (lf 1728659) (lf 9371900864724097204300) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 1099009161700474990) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759301653) (lf 3375485) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823350956087) (lf 8265006123018195828766) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 130856850292846) (lf 1007643) (lf 1007643)) (node (lf 8523800679) (lf 8560226106682844512324) (lf 8523800679) (lf 8523800679))) (node (node (lf 417827) (lf 139651064365182) (lf 417827) (lf 417827)) (node (lf 4899528711) (lf 1008919577772163150) (lf 4899528711) (lf 4899528711)) (node (lf 7315693637) (lf 6936615357632695353352) (lf 7315693637) (lf 7315693637)) (lf 115457101795695841518534718))) (node (node (node (lf 4764852231) (lf 3211559) (lf 4764852231) (lf 4764852231)) (node (lf 11476983951) (lf 1144037463741677664) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 139651802185806) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 936845484885409812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892706439) (lf 3424599) (lf 13892706439) (lf 13892706439)) (node (lf 105015642841255) (lf 8265096191712208519192) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 9372081028500401651824) (lf 581655) (lf 581655)) (node (lf 16175177961) (lf 8560226089090658467876) (lf 16175177961) (lf 16175177961))) (node (node (lf 972878684850667656) (lf 734173610880778264) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356260913) (lf 8265096195010743402526) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389369941) (lf 1004403883382341674) (lf 8389369941) (lf 8389369941)) (lf 13872496543863466164280)) (node (node (lf 1035927981061849222) (lf 13423108168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 1144050656337707128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 7674584199774221926408) (lf 7449944167) (lf 7449944167)) (lf 17114734817))) (node (node (node (lf 204809) (lf 3408183) (lf 204809) (lf 204809)) (node (lf 7583834161) (lf 9150296712871999160344) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 7527172407557188288576) (lf 6510223439) (lf 6510223439)) (node (lf 9298240007367613317292) (lf 828759099197292592) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1225023082331226120) (lf 3178861) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4362543129) (lf 918828892587393054) (lf 4362543129) (lf 4362543129)) (node (lf 2023575) (lf 950363984375562252) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 6936777509209513541680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10738679948) (lf 819744752982736926) (lf 10738679948) (lf 10738679948)) (node (lf 12953460897) (lf 900819992575541302) (lf 12953460897) (lf 12953460897)) (node (lf 15101272225) (lf 1098994319367241776) (lf 15101272225) (lf 15101272225)) (lf 2056315)) (node (node (lf 7046733833) (lf 15033983072) (lf 7046733833) (lf 7046733833)) (node (lf 7969930299079227113608) (lf 8265042165009354391606) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642343) (lf 7674647250169005228040) (lf 66528037642343) (lf 66528037642343)) (lf 1144052859925168320)))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 954868685058244672) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 112163071557696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 792721504743063564) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 3260741) (lf 10403045515) (lf 10403045515)) (node (lf 16443187379) (lf 9371765728147973521432) (lf 16443187379) (lf 16443187379)) (node (lf 132506252353741) (lf 9371864833728054919240) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 1062953976402378814) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691241495) (lf 3277173) (lf 3691241495) (lf 3691241495)) (node (lf 173731159212093) (lf 112160789856286) (lf 173731159212093) (lf 173731159212093)) (node (lf 14564270233) (lf 122606956314666) (lf 14564270233) (lf 14564270233)) (node (lf 16712114405) (lf 8707691962986127622194) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100813471) (lf 1134996726899245086) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 954873083708735560) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 1071979319612260414) (lf 1925315) (lf 1925315)) (lf 16980599021))) (node (node (node (lf 4630683653) (lf 3293467) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1080976073842098252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 113263388508236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792478797) (lf 7674638246268285353998) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891447050372) (lf 3408207) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 8265042148516679974936) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 9372081008709192351820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 7010510435711887654948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573028832560988180) (lf 3473789) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575607) (lf 8855337962174994251806) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 1004403882979688484) (lf 1826971) (lf 1826971)) (lf 16712130791)) (node (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 1008922876307046484) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 828750301493657608) (lf 6778560549) (lf 6778560549)) (lf 17114783983))) (node (node (node (lf 11208302727) (lf 3522857) (lf 11208302727) (lf 11208302727)) (node (lf 12819161231) (lf 1135043458626453624) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297806) (lf 138552693194836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 1062963868517138452) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288457229) (lf 3318163) (lf 3288457229) (lf 3288457229)) (node (lf 9076653869361651925158) (lf 8855446045267516456984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 1004393985495842824) (lf 1827033) (lf 1827033)) (node (lf 16175145169) (lf 8781713118765142343716) (lf 16175145169) (lf 16175145169))) (node (node (lf 2080595987) (lf 10200834072) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047702576) (lf 9371900839435329765406) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1040479) (lf 950360688256548912) (lf 1040479) (lf 1040479)) (lf 16712130805)) (node (node (lf 7046750245) (lf 13691543628) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147973) (lf 113261912113206) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 7010510420318724866056) (lf 6912794663) (lf 6912794663)) (lf 16980582625))) (node (node (node (lf 110511187370119) (lf 3178813) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174686381) (lf 11543969816) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 9150485886046581620800) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574823) (lf 1044931881311469616) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422773267) (lf 3342701) (lf 3422773267) (lf 3422773267)) (node (lf 11511308769138242404376) (lf 1080958479173025822) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 8120901717) (lf 1004392886386851854) (lf 8120901717) (lf 8120901717)) (node (lf 68727329415253) (lf 7674674293757002055728) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12617777292) (lf 10940039198) (lf 12617777292) (lf 12617777292)) (node (lf 581699) (lf 1008906383632629814) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1004406083345154104) (lf 942181) (lf 942181)) (lf 8523833459)) (node (node (lf 7046897673) (lf 16107724912) (lf 7046897673) (lf 7046897673)) (node (lf 8560262142083443753096) (lf 8265060179407863906358) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584161865) (lf 7674692286165279014920) (lf 7584161865) (lf 7584161865)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 1116998271643877440) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 131954281152576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 8560226075896518934540) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685090981) (lf 113259898847256) (lf 12685090981) (lf 12685090981)) (node (lf 1080987069898670284) (lf 9298167929425630068808) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16040911055) (lf 1044942876427747396) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282175639) (lf 3408249) (lf 12282175639) (lf 12282175639)) (node (lf 139101174472877) (lf 131951999451166) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007709) (lf 101165807853624) (lf 1007709) (lf 1007709)) (node (lf 16443547861) (lf 7674728341350577111096) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953329817) (lf 1409059) (lf 12953329817) (lf 12953329817)) (node (lf 8412670172896167502018) (lf 1144024268058640456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 1071984269629177960) (lf 1597603) (lf 1597603)) (lf 16980549821))) (node (node (node (lf 13221568645) (lf 3473695) (lf 13221568645) (lf 13221568645)) (node (lf 16040468651) (lf 1008922877850550356) (lf 16040468651) (lf 16040468651)) (node (lf 61028331806735) (lf 136353133035596) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788193594314408036) (lf 8707800029585975410702) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301854223) (lf 3539279) (lf 5301854223) (lf 5301854223)) (node (lf 93696104703966975552176150) (lf 8855355973274968883224) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134154915848402) (lf 8855446078252865290324) (lf 134154915848402) (lf 134154915848402)) (node (lf 13577312604388730732592) (lf 6789194542823244169252) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 101715631349911) (lf 3383707) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114341567) (lf 8855355976573503766558) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 1004403883113906214) (lf 2056395) (lf 2056395)) (lf 17114783975)) (node (node (lf 15369347237) (lf 1008913531129298998) (lf 15369347237) (lf 15369347237)) (node (lf 13893165191) (lf 1144030865128407124) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 936836692550746120) (lf 15638241445) (lf 15638241445)) (lf 9408965512754617893054))) (node (node (node (lf 13355835527) (lf 3260715) (lf 13355835527) (lf 13355835527)) (node (lf 855780697633505422) (lf 86871619387416) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523156041) (lf 138553498501216) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 855774099891798052) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5436219407) (lf 3473761) (lf 5436219407) (lf 5436219407)) (node (lf 9076653868811560468630) (lf 9150666008041444212760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 1004407179635572744) (lf 1728711) (lf 1728711)) (node (lf 1990771) (lf 8560118003799113007142) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 878307490654584856) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 9371954882630858309662) (lf 12953575609) (lf 12953575609)) (node (lf 2089183) (lf 1004407182319927344) (lf 2089183) (lf 2089183)) (lf 16712114409)) (node (node (lf 3825524745) (lf 13825761358) (lf 3825524745) (lf 3825524745)) (node (lf 128107132035269) (lf 136351656640566) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 7674611221371986198536) (lf 15638257831) (lf 15638257831)) (lf 16980385985))) (node (node (node (lf 109960357789828) (lf 3326269) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 954857689203769368) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 9298077853035035983936) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291535) (lf 828760198708920370) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46730922074131) (lf 3375473) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288719513) (lf 100066161770526) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 1004403881503293454) (lf 6510288921) (lf 6510288921)) (node (lf 68727329300565) (lf 7010609521500759752752) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551960965571011592206) (lf 878307491057238046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 1144014372453990454) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 1044957721445335096) (lf 942187) (lf 942187)) (lf 16980599019)) (node (node (lf 163834346430498) (lf 16644595832) (lf 163834346430498) (lf 163834346430498)) (node (lf 7181295691) (lf 9371864823832450269238) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 8560145008904202862600) (lf 136904835915977) (lf 136904835915977)) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 3277077) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 918844288233209928) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 112163608428616) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 801728704132038670) (lf 16040943819) (lf 16040943819))) (node (node (lf 1207006482449645572) (lf 3539273) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 103366442500260) (lf 136349643374616) (lf 103366442500260) (lf 103366442500260)) (node (lf 942163) (lf 9372081006510169096264) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 1044949473497514064) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282224791) (lf 3506553) (lf 12282224791) (lf 12282224791)) (node (lf 2072765) (lf 7379562407478526738462) (lf 2072765) (lf 2072765)) (node (lf 1007699) (lf 122608298491966) (lf 1007699) (lf 1007699)) (node (lf 8523817079) (lf 8781713129760258621496) (lf 8523817079) (lf 8523817079))) (node (node (lf 1008911880453079192) (lf 123156845822019) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172895966150788) (lf 1080976072298594380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 6936606350433440595976) (lf 7852597349) (lf 7852597349)) (lf 14093884496544902529118))) (node (node (node (lf 882795696314450053) (lf 3227941) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12819243151) (lf 1080987068958376032) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929432590) (lf 123159127523406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 104464342564884) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113810124955787) (lf 3473749) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802102669491) (lf 8855364980474223640600) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 9298239993616737894484) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 8560118002699601379364) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428072601) (lf 3506559) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325151) (lf 7822347315643144585246) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 1044957720237375526) (lf 6510321749) (lf 6510321749)) (lf 2039929)) (node (node (lf 12282290311) (lf 12886237248) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 1117024660526923888) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1098966279136378888) (lf 16443547845) (lf 16443547845)) (lf 17114833089))) (node (node (node (lf 1122313) (lf 3227955) (lf 1122313) (lf 1122313)) (node (lf 1071961176731336846) (lf 7600770210677578252312) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412361) (lf 139654083887216) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 792724804620124198) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5436219401) (lf 3162467) (lf 5436219401) (lf 5436219401)) (node (lf 66524816023607) (lf 9372080980121890029592) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 1004392886252634124) (lf 2023647) (lf 2023647)) (node (lf 16846332147) (lf 8707800042780114944038) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805797005) (lf 94568603475998) (lf 10805797005) (lf 10805797005)) (node (lf 12953559217) (lf 9298275992726942973982) (lf 12953559217) (lf 12953559217)) (node (lf 12986944728738600517712) (lf 1044951123838697520) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16712016057)) (node (node (lf 3288637449) (lf 14228414548) (lf 3288637449) (lf 3288637449)) (node (lf 128106595131529) (lf 7600923349557583544374) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 7231916385199915925512) (lf 16577781927) (lf 16577781927)) (lf 16175079617))) (node (node (node (lf 1006739467) (lf 3408193) (lf 1006739467) (lf 1006739467)) (node (lf 1378164161560985618) (lf 1135001674298916888) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 114912858317001) (lf 9298113881832055013440) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 1044936279357980728) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981044251920580612) (lf 3482023) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 7822239229252087496734) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 122606686879764) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250566740) (lf 8707718983484380266544) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86441664369572064459407374) (lf 954852741804097566) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042086981) (lf 13825835086) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1004407183125233724) (lf 1990885) (lf 1990885)) (lf 2072701)) (node (node (lf 11611234443) (lf 16913031292) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 8855392018564662329398) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 8781587002582412951560) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p38893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fa477cfb511de3efc1078da100fa378414d82951b5637a46f380291f653efe2e0807d1bc206a40dc829b052a00946d58de91bce3ece1a581a701da0c1c43788710fde1fdc42d881d05620b8407d48ef8b8201f46f081a91bae069447781b905360a7401c8de91bde36847cec34b1f7123be6eb81a500fa378414e8def055e214414d87ef1bd221bc1a583069003200447748ed8ba21d5c30048498fee212237fc60f03ed199e32f86638c2e186429e41c58b32008c0e2859900461cec09082d4855f07ec0fb8da10c1e088c6fe41fb810607d203ec2af11da0abc03e81a50cc501f66d581fb055e3e646fc8fbf1c0212ac2d58f9d1bd206a4333800b00fa06e42db85bd1f6637ec6fe82310e86375c30781fd10a221543f787f71216217c37f82b10f02379c1488dee8ccf36ac0fd8f991bf23efc70084ab0b563e746f481a90cce00e40dc85b70b7a37ec6fe87431f663f0c6f782911bce1b6415886fb10b6248c4854fc39b5612ac2d58de9068a1e0437f890d0fee21c41854fb38b7a37f42bd8fbf1c020abc0fd8f9d1bd206a415582ad038e379c02a8231052236a46eb8def010a0d143c08fb30611199e0fd82af1f3a37a46d08667055a379c1488def068a08c47dc8dd68ccf36ac0fd82af1f3237e47df8e01095616ac7ce8de91f860a446f78345173616f4333830b10e21fdc48686ff0e7e1d0c6fd85d70d9218027e1cdab1c0212ac0178de701da0ac442d8fc18fde20640804fbf9b5607ec7ce8de9052a0a746f38def01da0ab41a282791f773efc42d46638462375a157c6631c020abc7da42b181da09e2157c1fb1ba20abc6fa8fbb1bae3e746f483450562068c11b82351bfe36a42e68045037a21147dfc7ef10de0c1a7dec7fb10c13eee0fd8f9d1bd20abc6fa83451ba2198c70085c1034606a47dc8da1007206e27dcc083060e3ece0fa8fa79f6221ba157cdd1034636ac0fd8f9d1bd23ecc6fe82331bae3ee40128039007a36846fc80830b4e10347d3809f1bce201c07682af0fde216c13c4fb98cc638042e081fb1f6f06a40dc4fb5853a37ba7d9cdd10cc638042e081a303f63e746f486cd0f2a198430586150c3637fc6eb85cd047e36a4042804503f2214c3f98847037a0abc14a8de69f5f211c3f9885303f13eb61b9803d0b860e6a410c373007a170c1ce46639ba207ec7ce8de90cc607646fd47ff8ffe2082333cda10b7a37e42d581fb03521dfc3668faf0cce375c20380831f4d198e6d581fb1f3237e425585ab1f5a379c37481a90b6e06e400580391b421b445cd8faf0cc6375c3bf80830cce101c7d34b9b9b4237e466c8dfd0862103425c8b9a8cc707ec7cc8df91b5612ac2db8fad1bce06a40dc80391b421b4400585ab03463ebc6eb80831f4e101c33185850c16180439f86ff03f2242c7d8c92310a13ebe30d82049f5b068c6d581fb1f3a37a407686d9055e09f442d87ef1116242c7cc8df906da16ac01784ab0df60e1439f8743077a37ec36886069f53211c492885c91db08e46fa421587fe10b2103cf7302d907ee7d48df90b8608646fe82151bde085c6d082071bae06d43078dab03f6379c14a8e010b4a38043c08dab0052020c3078cd91f5a18ec04f88ed1017233c4054fad86e6101c1cd839f1f57140425b41fb80520dcc04181a501da07ec42887ef100e206404f8101080e12a41cf4fa9842e36841038dd7010608646fe860f034a103401581fb10a21fbc7c74fa780560db414a8dab1c0212ac04f83871f4b20247d1c91311193e767cc8df91f3a00946d5828d0536379c70081a701da1b642558fa182023e6c40c4f9f8106027a7cecf991bf206a40dc828d05360a5c2cd85bd1b56379c7008def1bfa03b425581a70db21e0437e890b1f371fbc42d827e9f3306a401e85c303713e5e4748f95922620fa7c9c5a9005a06ca7c8c625012a08127c7c807013d238e3fb88e30af11e4e27f856a844b0894332c6650afa199a10dc793043619827c6c37b1bf13e2e4078f89926e20c27c3c4cb106a246c4634b938bde2e4a7c2c31b1f0706d41544f818dc216cc38c4f7f8e3e1d2c7bec3511ef7246448d88809eef3ddc59885ed165d3de647f889a9eef17bc2f88b588c131b3c303c6090af6181a6e4c553094213fc2744ce783aa07246e446af8aa612041fd844c830305540c046ad8aaa3d6a1edc3db079e13a230fcce719d213a21f7c3ef0d5e1ab478e43ef9de21aa4779415b82b606240aec15d00450fa61f784d107d1187630f861d0a793dd628781469ee7055c0ac80229ee3143c0a44f6f91a63db649588ba9ed7057404b4f699256234a7b3c3f308213d962018452916b155c27487a90a79200e40188b49ec70cfc6164f61867e3142261c4c909861e827afc555075e0fec23f844c9ebb154c2428f5b875e11427acc3af0aa612142264f5787f610a27aacdcb1bb207646f14f53864205ba7a8c1311e9f20c449b88229e9b14440a44f4b8f42052e41c88db127d05060a584d50281024e049820482b704640ad81889e9316cc2ff4f478c8a195c2cc4f458c8e19642cc4f4389fa0b943a44f41864a3ce279fc54b09d614fc2b04f3d82aa060a79dc54108e6158a79cc10f02f13cde2a0847308213cd66ff8dfd0d463782799c54b08fa13dc2b24f318a82152c2398f2f89ee1572044c089011a14f2796c1a503ed) (ReplayFast.packedGroup 6 0x1b8c1658fa7038d3e7e1b38db69f37000c6f481f5068a2de279ac6c90ec716c42eb86008ea31444396876483f301f46e380031bd206840e58dd1047636a41188dd70c1e02140fc8855122620fc37ccf931b5507d60018de903ea1d8c6eb41f5800637a403e8dc70df201f46e381a1047636a404281f510aa244c41f8f9b0ea136866ff8da919b7184c4484cd980a613a2439c8f510e5224604281f88ea3000c6f4807d1b8e06840d985a3039637ec3a88dd090b7207c47a88408ec701f46e382310df3072c6e842bb80fa371c0d082ba8c7715cc0de45ab83421bfa20fcfb110790aee7d082bb03e91076467889087b701f46e381a1048220b40fb439f834206ca1c2c41f0a790aee0428dff048636a2079c41d0a79000e03e8dc7051e38042d68dab005a0a2c6f78763035e06840d9883d1246211442886f9070a03cc14482ab057637440018dd701163e7c31082351bfe36a42e68387808a06f2001c1f703ea15cc00181bc81e701f46e381a10b5a00b40d9884111ea207c0d780eb01e6040400d8cd919b60e7c1c38dd6873f08247cf8f910b550e1e2558df900fa371c0d085ad005a06cc41f891310e223a41c385bb1bfa1e041864387895637e42548021001a01f46e385ad073e0e1c2038dfd0f02183c31d43858df201f46e381a1051e38042d68dab005a06cc42188cf1122210447a881f107e244c40488e9107a248c428828b1bde1d8c0d78cd919b636847da8dd1039e37ec79a83850512003401080eb01e2040425484ab1bf2216c2da839d07b6174c2cc485b8afa216c203839e870b01f46e3828f1c0216b46d5802d19b2336c17a82bd057e181c1de83db07093ed63b18fb3847a08c46ff8fa11bad216e305807d1b8e16b404f80831bae186c42d4f9f841208120fdc69f03f51bee1d980228df336ac1478e0100fa371c0d085ad005a06cc42088f50ec60a2c6f7881f0df21cfc141883f12260d8c18181250df6243e438830c8df701f46e3802d0de6040a37cc6d70b1a15fc03e8dc7034216b401681b3108223d4487883f1226202437c86fb0efe1e042558dfd1bf21b3432f8661080e109c1058da11f3e375a79ac07d1b8e16b434e86c10d9237fc6fe87811e691d8e0d7807d1b8e068466c8cdb1bc207240f08dd11bf60aec2eb81c7002a016c02c8289051e15fc3718dab1c0213a401685ad03661d8c4218605119e0ef41ed8891070b37e41b684ab07093e9e00a82889f43184c7964f9d80fa371c7cdc02d1b553cd630686368fdf1fbc41f49118a0213a2486c75d1bd1242e1ed86028ea3175c0d5807d1b8e068466c8cdb0366166c2d485ad0b5e37f47008df90dc20dcc2cc86430c02180c3a883db059201640e348ef8ade09fc0768daa91d7016c0e348e7834a0d1c7dc488d800607e242dcdfd0f0218ea429c1a503e91fce42387f310a607d2416c6131bfd1fb63f680068fe31fc40034805903a244c43847fb86ee14f2311c08b02c63e4410285ab8c4614f21c3c4a9095637e4157c373084e0e7a07fc36d0b5612ac1c3407d91de380403e8de9055e03fc6d588ef1c0200f46fc84ab004a01f46f4828d1bce069c0768fa08fef248c42d46fd868e0c1a2b8c131079f201441640ff91de380403e8de901fe0abe36c82ae81ff01f46f480ff055f0a346f340ff9b56069c13b80ed1f3603fa110c537085906e637e81010ffe244207fc8ef1c0203fc6f781b91bfa1e042d28dab11ce242c37e84a9095637e41b985c3073e101c1e7863b0c1e375a0dccdab00fa37a44778e01035216f40dc8211051a375c6f381a50db203b413f82af043f217c489885483f718342e386370af2239c49188de80fb03fc6f788ef1c0201f46f0834b043e08840fd85710b5637e47cc82111bae36847dc8dee83f7088403e8de103d637ec363807d1bc223bc70081fb1b5600f46fc84ab03d637ec07f8def06da009411085bd069607446e885d70c060ef41c2888d0fdf1fdc438830683f7087c6d0822103f608446eb81a501fe37bc03e8f9d1bc118f602b84e884fb0dcc1cf422184fa00f41b988ef044206dc31e8407073e3eb42808cd9096d18f603e8de101fe37bc1a588ef1c0237f43c08221036e1694187887110e61fdc3fd890d11d618ec31e85770fdd222e47587fb11150f3e1b988ef1c0203fc6f78dfd0f02169403e8de10352336466d863b0c7a182c34e86ab1e6a37ec2e885990c02180c39583cf0dce14dc3bc869b049a113213ec07d1bc203fc6f7834b11de38046fe821f1b4237e413e8daa97371744301488b90e60c223f7c6f90d3a1aac79a873f1bf61744300427d881a00ac1b687810b4a12ac18783871f4621c2110c21f11de38047cc8df91b5612ac5cd421f80fa378407f8def069623bc700803903f6083c1118dd71bfa06943c082af041b3e9c18441fb80fa37840d481fa81ff01f46f081a9052e37a407f8039043e07ee0dc85b703d637ea07fc2971bd20a446f38dab11de38040d48da1005208347cc8df906da16ac25580ff070e07ec2068dfd0b7a186c0dc800b040907ee6d0820d1f3237e44778e011b5600a425582911bce03b46eb8fc10522379c0d3885103f503fe07686d9034e222c44787ef0ff6216c40f890f01fe09f2106cdab0522379c07688ef1c021b640d3820d0442375c6fe860f010607e442a87f710be09fa07fc6fb05ca)) (q (ReplayFast.packedGroup 6 0x15442ba456d85e615b2167c2cf12513d2e2a78f4aa037400c3a4488d8a9e223280cc3fb0a79405e34487eaa02b02a40b64fe38a96150c3b48fe2906320c449a81790a4e1e8245dc5471175404e13d8748859f24ac48b42cd859a139c16748bb8ed21c7c24e84ef0de622ea7e9cfd30e893d2e7a58178a023045c2828144a01f127437984b0a01b142c805c11705e60512804c1790ae715cc1a848c18ade0d3a45dc4b11176230449588db122e24e449887450f3e401e34f8782a00b3dcc0b350039eda245a800c71f0fed1be62a584f50a861be27d5c4a11f553ffe07482631ffb0cdc1b44ffb893a0dec2564865926e21927fcc9170e910d560aa855902263cf41aa81689fef021c0114ff59b422452462c937118a132a7f9c7330e6e16627f8cdd706a13fbe29388ea9fdb128428284b6910f22244434feb863e05a27f4c93d116723fc4594fe780d204c27e0c55106563f027f2c2fd02813f8e3d08da90ac13f8627c8fdf8bd61d2a7eec05100ed3f562a9818f1fa90cc60aa83308abb13cc23b855c9fb711e47ecc06900013f5e04480229fab047c19c8f3c9fa713141e54fd18ed223aa7e7c4c702593f361d083ca9d2b0dec74a4fc18ed23f0479c4fcb89e611e42af4f9b90fa221449b88db106223647cd81789f9322f408388dd02f220ee444883a9f8f0ad4434c91b10d13f1646a8fc39236209a3c9c9370f253f060a588ea9f7f18a433986b28aeb15d40bc4fb5925624a43c44fb390fa221449b88db106223640bc85190ac121861938861121915be2b789349f5f1a1c2254dff9bfe20c26e8c77b0ef2166241cc8391ba20d3a7d4c3a109d13e9e25084b69f430e242594f9f9cf60d2c7354f9d894212ca7a7c8db11b101ee7a7812e80f301e4004807a9f3712fc2b04f698d1e1a542cc4f358e061c3c2cc4e018a2205126fec54f1bf937fe49b88d08f27153c3c943318ab20cc408f81829bfb158446889370f2720c449a87928c77144431d4df5833205a23f9c4f1093a1fca6f7cf3f1bd30d346ebc8d91ba3236c4424dc7822204540114dab8ed23cfc4758da991a2368649b8934921b153c39483270f4123be4688f3e91d7153c394832b0f4122f627b8560911b1e84430c935126e21f41a6485d84d639aa428c3af07d9212e3608786908f24ac4944845923622f241fc49d09d612c4416cf6f1e7d1fde2a7876907b61e84494892b12711fce258812f0fdf22ec49588248f2705e426487a08e13044c0a246f98f0e1584360cf69125118ee08b81448c4702dc07345c98e021c242cc45c591b620e22d1c05f01cd166e3a4857791b2236c48f4575869a15ce418856f926e21f22b6c1170e720b421edc7690f0d0e1e2a987928577140425a420b871212d20fcc2eb09fa04c20fac5e10bbe13a20d9c1ab0bc223aa000c0011bc201f46e381b303c237ea0d9c07d1b8e06840fa81f90b3616d40d980311bf107e66d581f50416374415d8de90bae01f46e381a1005a3e4c0d98dfd0b5a38043ae86c70c0107d60fa8df5000237840fc8def068e1fba1afc2010b310aee0008de100fa07746e3427b923e084e46d882a83f300046f0807d1b8e07e40ee8de8841700046f0807d0392371a0fcc0031bce01f46e381a11b5600b407682991c0216b436c81b304fe1fdc41e41f78b621802022c2130c4500060018de703ee380436c807d1b8e16b40d0820b1bae01146e8823b06be36a404281fd10aa244c41f885f000101161058dd70006379c0fb8e010db201f46e381f51bea0684159827b10c223d44258857008a36a41218dff0c2617340fc4045810a011431d81fc8417000c6f381f71c021b6403e8dc703ea37d40d08235046208dc6d48dd11bfe0acc02285cd04f63ea40de41f780fa371c1ed81f70b3616a42d18dfd1bf61b2415d820b0c361e5433042bb87b607dc0fa8df50006379c03e8dc71bae15b46d4823b1ba20aec1598855122615bc0d083868adb07d42b6807d1b8e0f6c0fb85a31bf616a46fe80b104c21d5c79a456d87b607dc2b681f51bea000c6f3807d1b8e068411b823d0486375c6e88da9056601140428faf03790f6e0fa8df50006379c03e8dc7034215cc1af8dd105660f6c6ff82370486375c6d48045010a1fcc0de43db80fa371c0d0835f1ba215cc0018de703ea37d415986131bae08d46d48045037a211c492885d0aee09ea1afc231047a20b46eb41f783ea37d40018de700fa371c0d081f707b60acc1568dd11bd208c411e823b1bae37fc6d485c7010a37ec0fe875d10aa3cd44898dfd107e0d7a1edc5c500fa371c1ed8dff047a37442e48dfb0b661b040e5890d0c010f6e2ba80031bce01f46e381a10b9a3744118823b1bae36a404281fd10aa244c1c3c85f04f507de7ce80031bce01f46e381f51bea06840d9883d1246211442881f71f66375c6e8823505660e1c6d441f9911a06f20fac1f903ea375a0fcc07d1b8e08cc1228de1039237420fac07d1b8e06840fa891310aa0f6c6f081c91ba209441278da083eb07d441f81f886bf01f46e381a10df100060d9800104fd07e603e8dc703423e740d941f590be000c6f3807d1b8e0684477400380fa371c0018de903ea07746f041f583ea000c6f4807d1b8e072c11c8dd083eb37d40fa8def1f3e3e6a0fac0031bd201f46e381e51bf607d40fc8dfd0d920d7c13a42cb835e) (q (ReplayFast.packedGroup 6 0x43367b688d30ac1432e2578f6d2193234c2af480390062402863c1190045431638f90c38ed21e82860c6330d6542fe27b8564a17b017c1e350bb8bca1d9285cc28101e942de2df839aa007400c25650b587f6112a7fcc4f10de6151c25887f31eda13247fc50b38a1215aa1e0c72309e2127437985471e86245448b88c51eda0f0425650b187e610ea857c525087542460a887f4a11f157c7b784b0a0fb12e47d682a8a0a71ff44504fb3800601f41504faf9f661d1279dc8c91e763ebc1bc86e9097141263f688189f971bcc7a14f9b82623f0c7cd4fb98aee15927d9c4c507893ebe2f5874c9f3723542b24f939f1223442b24f3ba0be23242f583c5098a1d2a673c3f3087120261918fe2874f01fc1d387f5101124de1d783e492570b8484749258dd21e0a491c0370969246e090891980a213a2489c6330d6d242637486290f05241e08d8022920b1dfc83e48ff8a9a424247ac54b1e752396231904891c3152c7d948df8a963e6a0d2c1a51f71056e2ac815a91b713b4829483f8a7e20fa467c19706a923362438fae9197152c7e548918346224210dc617043522260e98ce68563069c15846ff834a1bfa0d0c1a11f2505ee2a8817a8acb152c2b2427f834e09fa13cc1a704f106f60d181bc83fb06940fe438386da0e0a21dc54d087512c624e84b0895b127425645638a96158a3d0c54f0f4105fe2a8817e82ef15440bb417d8aa205f23d1c54f0f451e7e2a7879e8f4f153c3d344418a9a110221fc54d087d10e62a68438887b153421e484f9112213a417c8db105d205646d8814913b236c44e47f592261fd240ec913103921b6489886c912f249444b47f1924a1fc240dc925103522a647f88a8902723fc409484d91fe2132265c91b0995232648d8918918f24ac463489592562252452c92b1149224e49b88c88a5324dc294487b90f6224a1d6c8cf0759054e4678152903f23d440f4579924615e23f6c9230fd91b6e48486da9193241436d48c7920e1b6a2bcc8df0af122864728578912f23842bc4529919614a244ac8cd0a51132e46384ca905f232426543f991420fe21d6c89707591fe644a83ac82a720bc0a940078ff2001a3fac7f5000d15762a5855ca15b043c0bcc55102f142ae27b855f8a96157a7d0c5011f4142a60aa818b214f044c0c147a58a9e1e927a1c7231e853d062a88f409eb7121c7ad500d8332403231dc2fb0c750aee25082ba8597177c16540ff805e03fa66dc1a519b506062ac81809ecb15547b2439786e60e5a1cec37307391b9e25286e6812706b404940f5894e03d20e3c1ab038d15ae2a9856a8973128425c44b5894212d2202c37708090e661b9839887370dcc1cd444d8aaa11321ddc375077508160d68204889f1554227444b8aaa112a228c55508a1114e2aa84528f6f155c3db4de78006379a144c1af0511061e2ac81869e7b156479e41838ab2060a0c2c559030922f628388bc866306341984f91835a3e42852c023214704440a150a1871a10aa829c46f20a5404e38f9012a13f00dc215509d813203a284dc1552133047c19c81898ab2062225bc503094212da84bc2830b3142561d884e8a1270dec1e3509182ee149421d44b78e2212da847c1091e5f13dc2a581311f8a3cba846c4f721123cfa845c3fb085942262b888dca10f3fd43a45085806601ca841c5b30e3242062c38600879317c41e4507f8aaa0ebc274507d8f361da43f387870bfa1ba43b2507580be41061bc83e69acf0f5427448d98956359a45ec553091615aa44cd041113122ae498889b91b622aa415c5b70c05209e13480e88967152c45e88d911aa236c48d891f104e41321e4c4a100da13f41769075099213140988829105623fc46d889b123e0f243a683790dd212ca83dc8ff098a226c1e5504d89fa0bb403685f1209915862a58560a0f30b8c3918748a0ef0b3c3c35075894213f417685f120e61d2c263891d11fe226c1e48379096941ce27e82ed00da17c4838c13104f61d2a837c481085141b61799010a0d715440838178a0d3117c82250678ade0d42832c87d069d418e3bb87750b31418629d8798a0bf246c44c464b9f8a04aa31fc64b0c7d413682681308c7f18fc2cc4f5b8d163d6a82ec74b122a24d649b854f126a1e8242fc91310bd416e2bb874a9bfb37f425f84bd1e95416625384e8a09301ac824505785c64156391874aa0a717c4035837b07994146282903aa09f03940f480e29eb715640648f5a895f127425750098aa24022826c4c90e95412e1748350a09340b407390479132246c4084b918bda17c45c8504587460f2a821c6b71232410648d88faa047140c811503f85b640f61338350a03b0dec1e2483186521c7c1748551020e13f480e88308ffb001c46787fc9f9315447e4503b8e2a3e9a81cc107025d40de03381309e7315441958f389f5f0ebc7d7503589ca050a819cf79105140a63a586732052247240bc889102d29c67e18810915b24dc456413380ce01ac538412b826612fc09550319b4223da817cfc31101408e25090229f4312847d0420b8942082a816c5f109f201ac1d18463079540ae46e888706a540a635a88fd91fe23f2813c5ed0e9540963898798a0471c2c25b45a38b46051a810c87d06a13d5676981ef1ea9407e33986b4a03b24dc43e891510460d443a581ed026124a624386ac8aeb) (ReplayFast.packedGroup 6 0x1e1c1838875101626825dcc6e921763f3a5dbcb7917671f145c3463196f218c45c18a6f0a1a2e1c5c0818d13462b8a318c63117052e7649d8f388c6318c45ce8a6e974f1c7c3a44b9d97022de43e88b8713462de40c68ae2934714fc23e89a296eb2edc5b68f3915d5268e083899e8c6318c45c0499f80ce0bb47974631971218c4537441d914210741c146318c622e0a4cec00b0e9d21ee033880d05da247c10981308e9f028c10346319e7e2354464899d16f229e45ba874f0c6246f4379880d85da17b43a6463196f20d9c1b08f3f11ae23f446e881711a6211c7b6847d0a8e0ef43e2899f1dda12b42588769005e1e0c3198631070621ec40689a184d2019c07380e900fe027a3a7cb7906ce0d8479f88dd102e234c4238f6d114a23447c4847d133a151c53c8b750e9e268c25684b106da00bc07b91b9025226825b7c6990f6d2686083826905da039c07489a1016602d48e187ed1f1d2bb605b91650879268e3798b868e9f041c79f88d711fa237440b88d3108e3db445288d11f1211f42a383bd16f21f144cf84ad09622ecc1b6802f01ee268c8e18ba50e9e04a413480e7016202dc7af8bac933f1cc4374876522c209a403387811bb60f8c77c492ba3760b84495499d8a8e0ef453c8b7906ce0d6c5dd899d133e2dbc0c6810915da46fc5de87c517721bcc17291070fe63d0c02f806301ee245448b90411f1222944238455175e470c05880b7173a3d7c5d351bf8d3a1da47e8832b1f82437449c8525016202dc4528ba71ebe19945ce84750c6610540678efe977729e479f88d3177646fc1de91c0a38b038c0bb8099029a05b28e1c6330f161e0c293852302ee1054183807f016a44f28e0cb7905da0b845b987c517662dda8dfc47d16f2151c49551bd831a2bc25d7c1770a4e2eba495c0671e5e24ac08391ba8e9f151c3a751bb831a2b82776c18d15e91d3e23e826900ce35447778d4f1dea376479783d30e9e04142744bbb9e7e237440b88d51f8611f45bc8a7916ea3bb45dd4fa3816e038a782c0b702ed3bb6374836706c21a7413482e100ce039c0c680b115c2041c05b812d16d612ac7af82a90cca2da47cc86331e092eee79f88d51f8611f41b3826900ce3bbc6ec812b07b212ac7764bb38ed22ebe4238f6d0a8e12b425887870f0600bc18386330c6221c47d1838294f329e453b84f7175d29e627884eb14f12dd616c8b7514ee2ebc799818d11aa2bac7e18107206d2dd65d982d905e22dd448f8bbb1e9e1bcc79f8b6f14f2019c8834b7585b20bc42f6874d20ae1bcc5ba4bb385b20bfc5dc8a7d1766063457891b9820e46da5ddcb7514fe2eec08491b780ce4232349c06712551a36349868d0b3146d62dd839aa36724b43c151b1816e43a244dc89b127d20be417891ea2db45b40bb51af876e031c35751ad91c621c28d5c83b124146a67b98023234f028c0b351a59e9e15828d1c11500ed468614c816ea33f0ebc225519d9f4e12d437483791f5d466e2918414a333232482f8faea28318cc8a0840ea32f0dec73e519587e614a28c9c4d309ce050a8c8c03b0731463e2738144a31b14e421650cb8a7e13ac235837b2195433686684b0a31706248c4c0bd0186008a8c3cfeb230b0c7c83051838be2415a8c0cf7302d145fe1d1912e9eaf120c7ab517d8d861eda8bdc06b0be23f4a8bccdff0abd45de26884e5028d45d639490c2a2e70fec22951718b8609f210ac651091a028c10a4f81853e3e04154516f9166235a8b6c4c7087545ae22c8ce6a14b045485251698ce6459e21f843d098e45962928176a2c70ebc24b51618bca09a435b515f8cd21eda86fd0df1ee945761808140a2b70de43748f9ca20301a48804183867a060a8acd01b0961455e3fe85e711414556334879ea2a700ec1cd51519f86442287bc48721ed453e24885070ad545360aa914b823e452619c8182a28f0e8c05b9109228b417c1e54fcf879a0f2c2558fcea28710548a0c5230f0544fe14c8168a1bf143427284e707d6437c3b2513d90e6001a881c4fb0dd212e41bc83cd22060f1a89dc4c7026144e601b8074a26f1ce419e87b6a26b012c03a51338ed2449e38f9126a263041c897c0b711fd44b64598836a2571da43cf420b8a02082a894c4c90e91449e339879ea24b02c407147ef8fde04aa1fec3fd0b31448e39a82830dcd4486291879ea23f149c3d0511d811202ba88dc8231fdf3e246d08f399fde3ce288cc4ff2075445e2cc9115880219fc22551138ed2444638f879e91d723ac7fa8f42a21f43b413d9054a21b00cc2154f498b663d24885c5870e3142e634c844e8237046c85c50ef814643ba884c835116223fa883d0ed04f63d0a820c4f1093a041c2a887231e86245448b88c51eda0e8482084aca20b18c43c150dd865643744755103898e1d0c098510189ee17ac1e683cb098e131409684ab0e8943fe3868764a1fb18a435950fb8e3e1e8287cc6e91f4d41561729054a1ef0ebc22650f58a0240ea879c31f0f3143c61bd90d4a1bf1ba486f50ef87fe10aa876c10905ca04c2875c71f1fc543a61d1843aa1cf00dc1cc50e58bd63f4a871c5b90ec943862e182a8a1bf0de425649078242241a86ec93f0b8a05f286dc27d0b7616fc3cc50d99f1223442b050d78d16113a86ac53f0de63cfc7b7cf6f0959434e46890d19f1205da867cf8902f9)))) (q (q (ReplayFast.packedGroup 6 0x15e26ffcdff02f9494e02580caa4a314bc927c31b02d1107e20f81fca49b49346bb8d5103c234ba926d24d1ac20794696524d83ba07ac6994f979f2e18e2925c3d91f5949260cb816ea48f02dc2338f9302f549161d1845f08750676285819d0289490e30a865ea483140c3858f9c8d071a0c1da844aa47f0fec241864d072610a291ec66908a548ee1ef85b5006e0e7291cc199229d3e8e22e8fa2a46f13cc22f855ea42313cc908523589e615920fdc59d03f5489e056816ca33313e42f59198a2df119433992270f3e12f4262855f22de10e2913c93d127e22cc7a784390976157a909c0370b6a0f7c1cd4f1b9e363bbc3558f18a4071c7c90150c985120a9a6e1c4f51b8615926e5c8fd11ad370e90988d69b8311ac8644b93972607840ea81ed1b812e4e5c981e7039e372a5c9d2271b852e465c88b93177d48ce4d589af1fe548c62de8fb686130c247cac8711f2a0e7a847c4eb211d48be40b88dca45b09b4114522b85c648928bcc0cf01ba45e40bb46219f221884049853ca45346fc3a5522783b63aa2912c4f50bda416c2b045d38ba61cf2911c47308fa2ada910c4f50ac1047621e81198a2a157a05fc4e50232047405f844ca43f15042af521d8a8211c42af40c5818a02fe05f8022a43713dc23c80690aca3f14876521991aa3cc290bc03d09694856087872309ea0cac8b28b97972e1582824c02720d605f42908151029e0104265810106de412287cc4550ac93f7e46490f89f7313d423b8fb91fbd069e0d181a7056d484e47e86b2a39b473446952118a86157a28ec837116620d42a8851ca06713f42f58069026240cc1e6451d816e0e8c265851d0875483e27e812e925713f449550f9a1f23d0a904c549241148362918438a4170de41e64187830e14e42728452a4131da431984ff070e11541f9913312722294423840f22b61e0a903c3f30ce6105444d879ea40b1da4901c7491fea1e7a900c403004547fe30c8404a3fb03d401151fb807612d20aed1f1030e061408e815ca3f33cf48f8815509aa04740c28167096a021c01d8022a3bb0264405c47510150eb623c91dc808714741f983f5118a228402183aca3ef13dc2b050c986f614fc7b388a5219147d626a84e507d50e9e1d390aca19b14fc86651ef831a47ba8f9c749059e1e2a8f8c1191e7947be18c91ed82aa05a28f5c59b0ac147a622c91e787e610f2863c11d218d2ab627784f9155920be417874aa3cb0cd40c3501b8de6406a8f1c0c9030947861bd901ba03612b28efc77b0f6d475e27a91d680f7041c03d906aa3bb01a479751db8a2e15826d4c7a51b52157a8ecc10f0212299a8ebc4ef09fa2b1a8eac545096117562ea85d309d1473e8e7844ca3a714fc2584aafa3a232e427a84fd09f22aba8e8c4eb09e213b45574cb9959613dc65c51cf84aa112a8e6c8a50829472e23f842aa393194432980ae9f973f2c2af51c7821204ba8e1c37b095d421e3b490870f4147063a491bf8aee157a8dec71f0e462a3a8ddc71f0e4630128b2c5190a2e3d2a8acc4ef0de6151c8ac5161908e44027e3cfc7127544063c3830502d1421623e8562a0830c94087903791c20d327e7c391057526864d083e49003200431c4fcb926a23427c7c6f30e913ce628685fd07c93bb600580749bcf02440114bbd8cd20fec5ddc0c908a5202e319841486fb2de40cd837d16f2202c3ea8b8497730bb481b4bb79e7e2e5e7f788d0972b120c2274a79809e42124d0c03704f9202e53c880b134229bc5c18b8117123cfc46a88c9170e1bcc5c58b8f8e3e2dd6176874896cf170438c49a186fa2de44b1c7c91709257e7e585771e7d244e03580e690eb237440b80e690172de41be87db170918c63e28b788af314fc2af45138d0e112a1d3cdff1e7d0df65bc819b170629bc318837d17023ccc46a8fc320be23245bd89a1170d0df65bc87d106fa2e0a1d2c6f3220d0df65378b790c62202c2898a7906fa2e0417c818d09aa134c34e8f3f11aa237446b905f102e23f423e83a515ca01a419782d104ee01e42f782691bce0f3435b80e9093612641bc862901320fec21743a59e7e235c47e88dd102e23547e1905f020e2dec034812d01f203dc5c48b7b08fa26644cb85ef04d20e9a1becb8116f20634318880b0a26152c53c849d0a7e3cfc46888d311aa3684423905f1f861f1423e8b6700d221d4579895f12c646ec77681090ed21ca484688c51fc61e7c1d282ad0cd60df437786f71f9e15e434f886f060e1e2243acb790c62202c28987c510ea3cfa1d3c913074d2d9e5728b67172a36ac5cb49a389ce0622405c80b14de18c44d18bb5171e150c25949a396f218c40c68f3f11aa232482f8fc31342268c57249a188fa4402495c0690bd6443a405c63114f2202c53748c7837e008a405cbb7118e2e045bc818d0a7e3cfc46988d511ba3db482f8fc3102e11f4405895f12c646f457282f90e6201a45dc84b1095a03e407b837b074d1d3e3a78022874f01a42f7826913420f2c07383a701d1202e5c38f3f11a623547e1810708fa237440b905f108e22944688f890a7e2de417c873117162dec5c48999132e202a463cb79031a11f479988d11f1236845ba853f177624aa1bec49d108e3db42568787118e0df48d6830697773ccc43ac8d116ca36847c48f391715202e3b48069025a2ee407c80f72386) (q (ReplayFast.packedGroup 6 0x16966b48d631aca1e042d2860d111618da313c1c70c4e4aec6a88d3503b23582313c5550ab21af412c825f03fe032a128cd551ade07ac0f481d11b06335494e8d38841b06dc0d4831b01de0d0c26f84e1065e496416881c105064a1c14a820d04a2189c18d80ef036a06dc1979259037e137c27082d105060a541288343041a07040d485570aa61bfc95285990c861f8237fc5550aae156400f858f06e61bfc34d80cb04b91bfe26e84cf0d961b1c66e83e500ed189e29685570aa61e643f082790b3227fc4fb89e1140e279c38f84eb1e7e1bcc46a8d7d119207ac3a2428d9b221e046c642798a5a14ac340862684a314bc6cb420d8a5e35546b4820d043f365c6a2420d834a33841118d630f02083437f40ef8636155c2ac928101de0a3413c8d5706820aac3ae8b23164e31e414a824504a2087a593cb230ab2155c1a0924d254616cc0e082450c021b1c114475d8ab2155c94082791aae0d0418d828d164e49343ae92a284f3336c940828d04f20aac0778c79048a0944163821f99fa34546878d2701da184c10f8f2c99b74a040778d1e84f3155c2ac834104f24ae2593c31b01de0a3468e928118f22c9c68f4c7981de0a349494b27836e06a429681c1037e09141278251164e448c4e1852d0a56155c2a985990c4e190c7a287e6964f06d40d4852f0a5a14ac08d89c31e6a008c3138223012d1d76163875705410a36077928106360a3459185570ab20bd463c428d851a4a042ab855905362c9c17a875d0682362c0f08d30964f0a6c077828d2502155c2ac8b2705e631e61a08d1e964f0c0c592cb250582347a592cd0d0392342a146cd1301df4a042ab855901de0a345928d5696474a9c958428d81de4a0429684df0aae156459181ab251a0bcc180813b06824a5466b85d703be071c698801900aa06dc146829b0c021b9c2cc82010d020972591c0ef2502155c2ac8b23164b4aac1a04b239a76074c66b8b2182764a32077d28d01de0994940831b1a1209e40778b21164a2c8c6818b27037e06ac174852f0236355c163829f054606d43ab89f718f12c9e18d852f2546365c12d4b2386364a0468480ef164a09e45908d7116464a8c92b9253041e096a592d2630d7a49ca591c2ab058e093c12282511a0a3612590c4e1099e051a077d2811a1209e427084cf01de051c2ac85551646154c593897712ea0c6c29784cf02364954019922708ce31e49098b2100de12d42498b251b2509e62ab85590682336c6ab40efa50234242ab855901de09e41a08cdb9ae207440f4929e84f3137c2708cdb035e0a0413c8d7105aa07740f481bf1a62335c0da9287052a31e491d8a111b22341c2558d8699b7138426f82d3037e06ac18d852f053e046c0da89c318f30c6c01180a124a909e618d84e1099e0b1c9509287052a350c0a38cff2476336c2558c7904f2340e929925499b735cc0e88d3c98f3155405b8c7884f333c40e88cf681df0c6c9408d090aaa155c2708559099e35546ab834101de0b1c9519287052a35a40a38d032476356c2558c7924aa494c05b8cf481df15642ab8d5706820aac26f855309c20b4c93d8d4d048a094467a8d451aca4a5c66d8855182a307442f85430ed209e40778dfc9a13155c2ac8d091aae35446b0834103b20aac69a824f048a09441638cf51a8a35946a692bd1a0534262ab855925720d0415592bb049e091412882c71af634140f58d6d1a96342495e8cfa9a0b341467b8d471ad64af60768cdb043f087c13c52bba57634dc0ea8d76a57707440f58d3ea57335c40f58d8aa5274a4c68952b78b12070c01152b5809e01ca959c5d7038d4ac62a985570fc94ab6027804b04b54a06941831b255a49c41798323251a4a02956d28306460c6c29784df09c2270c95682d505a206ac0df828102da029c957c0a100454ab692892ab85e64a32463c1ff118d4aa61008228a54f14b42ab855324bb49743cc52a5863614b426f84e105aa0b440d581c105063d143cc82950e260d7c1144b25964a0dec58f52838aae156494192a524f23072952d28317910a9616382c105494a8e9508d511a5a072c69a52a1a54234a40ee8d36a54307440e48d2ea53f34ec66b929d8bae4a6e02781c6a533183c0fe4d97841e05b267fcd0503a233fa6bdcd9703d635ea838c10720e14a5e1068cdaa52734340e88d1aa4b3137c27092589a8735f40e88d42a51f1e046b14cdda5264a3c66e529599ae07b46c5529383da07a46bb5291a52207240e98ccca523333c0ef8d288c73183431c528f83d607b4669528d8aa615640cf528b86b6346a6cccd410f02350a6cacd950f023662944d26100e5215e42b8873060d4a1e26782951f4d49c69388d55068a3542941c55925064a16194832715ed4a0e2ab8bdb0aae15641928b1c9a3b3474689834b1a354a0668e8d13068e347a93fc0190b3136166c28d65069635ea93ec7691bf949ee26f855709c215641a0824f05a549e61958b0aa4ef1d943f25275868208e416952738a5a155c2a987e70fd21c343cc52538aaa15649295271868e0d246b7526f8602067a936d26d047e08e4678526d99f249ae11d8d3aa4d3013c011526786b6344a932c2730fc1498e2e885550aae185435c869aa4c3065c928525f8c92166292ec6530fd1496e1de8492a4b30bc416a525786364956297816ca4a7021c929457989d6) (ReplayFast.packedGroup 6 0x29bc5c385570ab22e2c4188ae2837b00140b28d1e800b07dc106888b000a33b468f823f049e4a4a002c88b03ee08341a184dd09be154c2708559099e0a4410f819f047e08d4121926d024a35c430f8d071a92363c2e680290106184c0fe88551092207407d800505b606f210fc29124aa222c0fb820d068633e418f86ff043d0a4692a888b03ee08341a180ef052233dc67a85dd1646239c0ee8cee8bbb33d467b81eb19f50a462ee82911aad17761a184dd09be155c2a984e1099e0c7c148861f0fca1f9c06e85dd0eca1b3c6c442918686155c2ac834124f60b1c14892a2848b35fc6ab834b1ae107de10681f7048a33e4445c0ef0583155c2ac888a848b09140fb834301de155c2ac82c111172e2c3b1c32915c50b0668f8d311642335c0ef81cd24d6355a122c52f048907de29781f7048b0a5c0b641f7841a0d0c0fb8245047e33ba122c343041a07dc191824519da2c8466481cd24d909161a1820d047e07de16081f71a2633d45908cd1039a093c69a41f783ee0912152c6d904fd09160f081df039233ec66482a519e107de19181df048a2c940fb8cca8583342c6778d2d048b093c5909290841b0d0c2ab85530ab20914106888b24de1f92152c2c1253908361a1876324aa083426f85570aa6133c18f87e50eca0a74926420da4aa0c7c122820d0ab2155c1a18763164603bc47383410aa61f943ab82a525452c9e27c8dc091cf16dc4734b2389c2133c0a3928c94f314b426f85570aa6133c3cc927691cf00d47db47638ec6222e18f92548ec70d0c106821f24aa1bfe149862789be155c270855924e908361a1820d19d2338c1a4834519c2339418f8ce30aae154c3f3821f0da20a7467581e519bd0836106862724e20c7c37f475d86522c3a37fc20d0c4e1bfc1a184df0aae154c26787e50fce1d94367826501a2357237fd2710686137c270829305a24a0a313c20d019e355a2eec29d0eae4932106c34309be138492a831f041a087c14982d1250603446c445a59a620d1469742518a5a1e6410f42458a5e059a10fc4df0aae154c26787e50fce1b443b2420d8aae154c36987e681df03bc136826f0636495410e9272834b08040ff92b724fe071a077c0ef034a0d9492841f79a1607240f08d0d253a34920d2c52f063603bc2aa84df0aae138426781f7041a06a40da821f0eca0a543ed80f5034a35446b08d4d03b207bc69a8cd1009e09141688d57038e0ab42ee8bdb179e2f543398d64834b138429780f509be0d0c95d8cdd009e091495c82d1038e177495b81ff04ba494c12881a503d61d8c6a541a5834a338a122c04f0a5e14ac270832f06b6091412781c71c024adc53c8096843f1bfc2d280ef043e0cbc2eb8627038d06960d28d468dff03bc933821e8b4b03bc591821f841a03bc26f81f70fa20c6c2708757043e0b54128875d0b4a222c37f8d7103a234ea2d2cd571ad216946b1475d8422498c12c46378eba354466881d71a69087e0fb87570bae087c0e3801500aa0c6c07781f70fb6083429785550aae0a8c144858d0d36365c12e45a58f021bfa13cc3f30ed245ba10fc21f03ee03bc18d87db041a06dc2eb8603036a06a429784df09c206fc1688281250e05b426e84cf04f20f9c1b9827d014a008a13cc5550a5e154c9138496843f03bc10681b5009e4a22106c1f7063649343ab82a883ef03bc18d820d249a4a8c2eb821f009e07dc1178033251107de36381f6843f087c13c8d2d03c6334213cc1e903ba333210fcd511a5e077c669420d81de0c6c1068251043e084411182790b4a351c67186372576033c67b824f11ce4ae231bd28b0c6d215e1f180768ec7239c6754637a4c61b1c3b182588b4b08342d282ed05c603bc9308a828b4b08345eb82e101de498454f4279843e088c108831b041a094407783431a8a0694670421f86360834128852f01de0d0c13c8d63043e183c42b8f2c84f3169414a84e10a5e03d418d81b7036a06a45938c790c6e08ac667827919aa175c95b85dd19ba1b54052924a99ab0dcc18d81b7036a06a429785990e0e489c13e4ccf86e6155c2a98ccf014a09f438a87e0999f4adc0118601009e337231bcc7906e62c9c2d2829509c214bc07a81b7036a06a42ab8553040207fc1228249256e008c2cc87070e0a18dc3f04c79964e169414a84e10a5e03d410681b7036a06a418d84cf096a31e411581ff048a092495b81c7009e18dc3008cdc98f303bc0d481b7041a169414a84e10a5e03d459384cf096a06d42aa84dd0aa631e402781c700ee161c2eb92b707ca1c6405287d5092d31e60db8b27099e137466e85d70c02181436783e6964f14bc18d81b702da1d7495d820f24a6096c2e886bd0c011d763ae81d103a6334a3aecd3703d2333a2d2c4cf1f4e0c6c07781b5036e08342d2852d0f3209449338b270eba2f6494582e318c12c9e31381c716470d6c949462786b6346c94981e9009e332a2d2c52d0f3209441a185570aa61f842d2862716461bfc6ab8d712572074435e86371a752c8e591928f1ad12c8e445804f0c6e1af466e488b9a8636643c081d11af118de29584dd099e013c02a8cdd04ba1b3c302820f07ce10b413e45a58d3a1a142d286370dfe1d763ae87811af207ac0e88d950bae35023aecd7d1a8607ac2eb8d948dff155c2ac8bd918ca0cac58d46379ae24ae40e885d71a75))) (q (ReplayFast.packedGroup 6 0x150427a856111aa417c83750718dd23fb2837c989130e065c18c90511fd60bf45a492490282055c0ac8033004601bc46d8b2ea0ab314c79c87bf18bd40d658b8a9d18a640a608390039e623e7e46a8f939f862ee27b2c1070252471279cd21517a93cbe38a907c9e430abc3d04f1b9f8a47da78ccd77063646026c7cd8f0d6d3c568c8816e9e170c945ed4d15a50a2c72428c6330a9223ec49685dd1a2a1e0a426c507090a214238ece850ad23c822b9c57302f916b673d85691e2907ce1948d8b097e3dfa0d1c475020e13f403385ed10f62ee46be882310521314390871d1f1222b442688fd226207c40f986b70d6a068c2d686330c5a19f44fe8f09912e23c2725c3f3016e05dc896843a9c3f410c3a54d899f1236846c44d95864a041c1758d051e8624544908f89110e36526e0c10705d60ca46c590c5127624fc7e185c503f2034c0be4d99865215d4293888c9b2f041c175886b10ca084c2e2887d03f236560be80d306a1364e73a85691e15364673885691e11363e47b88f91b4222943d08d8d8a2e466a6c5c71f06520d44804887d0a4e24d26c4c3291b0f43ec293906a9b0b03944078d839f1236840bd852721f535fe27e82eb0e9535f627e90709af73c5c2558e4a859f0b3c3c14d79835a4014045802297c71c8c38f8be29aef029c6b9c31b02dd35c60ac80a102d535be1ba84a309d134de2778d369adb1b3c3658f0c847b08f411c87b69ad724dc28290b71f4d08ce26a90a4846308cc11882d49ad3133426d81428afb15f42c286049acb133426d81449ac7134c8c74cfb99f6071a6b0c53b02cd35760ac8403012d356e0d781ab05a5355e29d879102d1355626890349aa3012c6a6c03300ed352e49b85051f4e16fc1cd892323f646840a04d4982ae06bc14485931ee5351e287893707b2050a6a2c56b09221f8a6a1c49d0a8a2252401d1e710061ad26a0c71f20511d1e3a384bd0e9934fe345919e9a7b1c7c69dc6730f4a3fa48f34d398a8a13bc2f5837b1a6f400c3a64d3585520a7c37082889a6705a40b3831b015d34c60608f649a5f259c4b580229a5b263c4c880229a53045403781429a4f1c7c19487f69a4b1a2c3564d1f8a0e12142b54d1d8c662bba68dc6e91a1d34563b3915e9a2713442b54d0f89fe3e9a686c5452385342e39c92329a131c8c91543ef87de3c6a683c71f24092ee627e8bb89a0b13f48834d0389e643c2406c4fd101933fe27e910e99fb043c86e4045835a011267dc1ab256d23b619392788b6716cc4764cf98a7e423a65cd1d7197133de27590d4912713f482a47f989fa43b224fc49f11251b6e24f86da87f30dc41fc436f86de1fe266ec55719b933d63b4890c955b13f45564183823e060a466c557119922ee2a788ba99e313fc25a4cef85ee045c0ce4ced8ce648343d14ceb8ed20ca46fe4ce988a2113c1db920099cb05540c5816899c7157423b88d711fa1ada488c4a112211c260c5870899c30aa414f86e10e31337e1b984b499bb128c1ba85110e5a13a266dcf9f068a0d1c733478b8a921e0c3c58523060a105466bc09902dd335617e836899a724e4668c8470f05333e22d9206999b0dcc1bb906e999713fc7ce4cc99e323c1c0e88edc98f30dcc49b4b938efa14f2444c76913fd1e1638a918683bf2e4c3c288891d66077c6e94bb586e60dd428783ea964b1e84591c4c902f12c860338f2e8d03155c25183750e721a0253cc515087924de28284b491331dcc2ab888b86ee128c0aa853c9093150422c83f3239a15e240ec37706ea144a3c2cb931bc63aec0e68ed28dff0dcc1ba8f388d93140c25a46858a22128c1ba87310d03045c2744637816e387a313c11f05a9187e506837b1421184e230904511321ada2eec4752181173624389368b4b427410344df8f0a145c3c542c78de62e02160cf9302f90abe28b85271f910a460cb837c851b00ec2dd82ae84a31a143408598849f0bf40a2424580be03a20fec00501de2de20dec19f02d100161a185570aa615640fe8341000a0bcc0cf81bc841b06b4102858f004506f60de852f02d100161a181fd037a0014077852d09be133c1288d1d0c4e08e4106824500723edc14a85bd0f321d94148420d83fa0d0c0de82511a3a189c191800501de093c10642518ab2155c1a181fd068206f400280ef04a20a3416382c1049e0a7a160d24d00723edc2de85c114f10a360de85590aae0d0c0fe8341000a03bc26f84e105a64a8c31b803911ce3edc14a85bd14f109462ac834303fa06f400280ef0aa6138426786270472067c13a8147006609443649231048909461a186d104a20a54122c245051a34cc0e58d3e851b07640f28d28848b34dc6bb81cf1a5d07f60de80ef048a0a3416081fd000a0d0c07784e1099e35c468f928d04ea051c36886cd006629e46c581e50b4a17047db428d848a06f4002834301de222c68f928d0276335c683828d1a62077c0f38d571b160d0c3688274851b03bc29684cf00723e6414d8fb71f3a361c6c885bd09561e641468bb489bb00e49184245837a03bc1608d7e83fb49c412241bd800a06f40fe800502ca06f468d82e701de29ba148c3432561093e2db821f80723eda106c5570ab2347c6858d1b0682072c1638d0c83fb13842678165028906f607782c1037907de8158f3e837b0d0c07785570ab206f41a082f505e6) (q (ReplayFast.packedGroup 6 0x1dfc39f83568597066c39f877f06260da419187cb02d20534203816f115649ec44d8551251e0fbc16582ed218a49d456443ef8f964a3c2a48e81153a15440838bb91cfa345c41184090a510d5e670829f0afe0cbc14442cb85da2b62146c28d06ca0d0c0b881ef0c660a341ab836106ce101c93d835b05963e441348ef285971dfc332873f0fc20aa415182110b7a197c92186170f6e0b2c12c4357a5120d0c93d81a502e207bc146873f0efe1f841b38407113618cc8418f9106ad0d7692c8739120e008c0df82d486af0fbc1ab8699092d0d5e7798f1d0d4e3c7a146c34302e207bc31981a524f6101c9388e4325123a941ae816f06ae0d8c72192890efe199414682230df9390e3798ac705e217b40338cff17f91bf67448e931cba390c74e8e75005a16bc7ca86fca5130bc49465271880e49ec1a1817103de18cc39f877f0fc249c484e8a9aa4e31dfc332831502de4a247fe509d85da3a02795c20924ed22ae2df803b04f9226e9409270834b15242038f2b033613fc1c38fa719e21f2c22a86e906f216fc44d835d06c605bc0b4809923f6454c0a681591a3e0f641eb80af034a18cc20b88ab11461da47c48aa3188e2afe0838f04834b055c374927b080e4a3c455862905e24a2c3838229035a06940ef489b89fe3e9c67885bf06f21ba40cd838708aa1f2c93d8549080e0c4c0b78169013247ec8a9814d02b2347c057927f113618cc20b88ab114e1da4464880d1545226e04c8cf106f20c8c197889b020e05e441a8fc324de427244dc549157e2b647b3889b218922ae2a4841711561e0a947c76918bd4a2e14d903499a7334c8625289843a1992795c313068605c40f7863324f6101c39f928b06ca05bc0b4815705e24a249468fab0936181c2f684751e554a363748a9b24e62f4a944c77f0cca4a04111828925120a9a945c34302e207bc18984072512423a7c8c2ed1535022e2ab8f91011614f43bd8204a5131ba454d928789fa4a16083887aa50716e42dd84b8a50315fc2c6865ea4ff09b41b4527b868605c434e87df03dd49e61678748a4ef022c05752759a8624e2939c0671a0940d67d59034a4e316e438c4b9d906a2e72937c2e50e4623244348f43056a1ba413b82a2a4db0edc229524d9f5612e413b8fad054d07be0f78b1503de493454d526b8be23092931c555075e2442926c1ef1606493493152678be215141bd8d36a4c71f240838c2518b21c7c839524d83de2c0c92687d518ad49360f78b0305da493437486f31f563122926c7c9020e13f462c9013a0262ee240dcd3108a20dbe063802283df07bc581881b06dd47562bf8288a0fb23547e1902980ce1fe2692c8d30a462294208481b8f92349427a85412051173e3df8aa086df295c0849002809312748ea84ad118a03b41c080490b9e03ec40d836ea0532e5c5514d259e6223547e1810f17712dd60348bca900b121c69241ef83de295c58181ef20522014926840706260bc45ba907ca49b15042598afaa05320147d58b758dd21f2458e84f50a8249342b041ef960620140f78b7520520c4c20382f120fa1ba427a854108e6157c46a8a9324c3232482f917aa4af06d411752558c8616625bac541150612cc5e541ef900a3f3c2808fab21ea337c38b870724ae1f24930871f24b21ba427a85410ac2234446a88dd1b42232440b92550e921d141918b7512a211cc138825114de231c05881eb03de039a5bac71f09ea1ba42a08b74a4c340a4551525982ae046a92bc8051f561ba427a85410ac2495c9268a82a4af1f245ed52558e3e43147908aa0a4a709c41b45251865e0da2402c80524a22c4a463c25f118e0972928c54109ea158446a8fc320de2a62402c7c9100a295c58e92510faa2c6a928c54109ea1584379924c900b40a43ea8aa3100a2a82926c8d511922e3a925c68b04bd20163798804a46723547e1906e9a7f121c69f4b758ac223544648b74a463143c03b4f2f863e3cba915c167010e34ca581cb032402305a90fc71f180d481e2a0920588e61a4a900c18d02aa0c4c0b4516387d6458c1f44fffa55e2de2402c76909ea15042a5856119ee1be446983811eda350c807814f060e201407d4b039606305a65bc31b16f12c0e65b8fff160547ae287900a9fcb065c7f251df8de641e28e6c7390666045c17b8197249205040a291c58a1e00cc8c7c2d522df013c03b4fff8efe1cfc7ff87e0a14b1bcc46490789fff3ffc6294d43908e3db42a484ef0de612b48528d429edf11ac1bd8f6f0abd3ffe27a83132492065c17e814100be02642a4856111ba205c2398ffea18314146a581691a523dca581d0c114ca45bc8c78b02a3371c7c8f5518f96a232dc178831309fa1524203856111aa23247e182ed09fa2ee426487490dd21bcc8478b48a2df2d445328cb70a9213f439f856112be23545a4915f9192224c7ef85011eed43068608c52a21f1a643db8537220f113c22983af093543c62dc924323be197a876c0692205430665b90c1153943760e08598a1ab07046e8508fa11e3e9a860c1070a9213d47cf8560a14b10243c1509da0de2a22847c50120f941be0838bb8996f32dc62e50359f5a12e265bccb720694156239921ea023352474ac1a9053d32de82a819705ee0c6480884072016143c78a849b20de32dc64a846f1d2941be6258c2708d63a5282ad05516a2) (ReplayFast.packedGroup 6 0x43461768cf106f20dcc68786e90a9213f493a927b0f8e305c31984751c96304486892790e92148c48b88a5081d49ee0838c0d249a1f1c60b52759a1e1ba4809c10709fa404c60e52718e72154c83f83af090a04844838f73080614f43d5844aa4a30de420750d1890a0ebc7e789bf0942154c38d87231b922f2409089071ee6100c8cf87ab0a79392e2a4810709fa02dc72584c524f21d2429390d11229392e05b83f30a92392c21d852719a222ba926c4fd00d217ac098827b0e8d48c63b48c1c808f011c0a78151245b001c40f80faa39b1c8c16f8748837b06f454d515784d64022710c10f0ae930162f4915690d30bac4648fc310d247324f1c329064a30120dece21037a3f4c17581071e4a278c3dd8bd318a61c8c135921f86a221f4440886511923f0c8e6c2b91126076c0fc4e21837a3f4c00d8171080e278c3b9833b0f761ce43db8699033e125c6298c3f08ea09ac05b8e6d048638826cbc79922463d124f1c83118b106f662b8fd305d606f47928107080e423c5e987231b2a365c37486f3056a493462441bd98ae3f4c00d81710e7e423c4f18f9518b20cec39c8fc70a7606f28ddc6f31b2945c615485b919c143263798786a13b0d342ba887f0a4e3ed2847c31b1705412629c816ca02f1c4c3828f68a0231c5c7d34fd3803630527e3d0170f6d3e56175810709fa154438f83290ed21e846c3893b127e245441185c50e9207e409786f32091361e7c48da11b0d3e4660a832918b13c961928bd2834b14ec0b6401b8e7e06940cb801b0fae142c2b5900d06260bf47f281451bea4924019811500ee35241ec82a3053e24dc0d485c11ee6164c38c4f1f8a62114a3c5c6330f153c760fa81c69e2716042c486009d4b14d42744cc99af23dcc2c181a90b22197c9164b938b12164c39e8d6e8bff164c2c7837717250d662c085890bfd006e0d281970686101c00d831905fa3f947f592491aca00cc297853b0faa1efc5818ea515b2279c88e83590a1e34a48088f1886b3101c17e87d5063249247f280330e7e126c2f686071e260d6423a8077009e3322789c4751e493a9620387d5032e1cfc805850f093611d42f68e038c0e3a7a2c5c5830b16180265dc795045d006e00d8c5697fb114c361844c8037069417e83131c0606940cb873f1fca492400d87e1239a3ff40198cbb17fa085c10f8fb723aa0a8a65dc033002a0444918814497fb33848ea829e80371f240d28313032e380c00d82a304ee494c1918cbb0de60cbc5fe4cbb834a065c189801b0546494c19182771c060cbc5fe84ef18b22f4c8628ff520f12ff68dd8cbb17fa4314171810f1f8d390e08b82d4803706947f28313249200cc2a48e03032e101c39f86e900360da45c180a1189213bc7218ea51eda12b41bd89e713ca30942878d29028a04440114ea58646245c49c90c520f23012721c19724a1006e7f292490066065c139821f015e338414f8013003615fc03b91eb0511380e0d2819718f214142038e43080e380c0d24e439f9e34a4189816905fa41b480890c09c07065c6a541a59c861f5c0d28e431542380c752819b06c63c4c283856b0bda0bb40338e7f07c636ba789c69d0e7e181c2f682ed1cfd380e752819b1e26141c2b582690bda019c7018e6e9e2701e413480671b593c3e01e91709de70dec54c4ecda0be236a752c7d70fbe3172751ca7101cd3a761db80229c87390c54d4e898e9224547c48da1223e41aa721ce430f7e0bb41a1817103de316438f85ed1d07019c6be4e5d80be17946be4e4d87c6181a721c1a518ad390625c8fab02de4a0c8a94e0387c636b26c7c313211d345e2bd873c80bb031c02e4cd389fe3e9c85b8cf097ff0f64491839a882f06a40d682268827104c28a841695b331641958bd29593019c2f68cfe951306fc16b48eb8d6e23f441446fd89de403a30cc5bb0c32197a30bc4f90bd611b47e942cb8c36197a146c26d24a109fe36f877c83c702dc21d41a5834a0a340f1827f080e1dfc93d819b062605bc0b4815705960bc431986170dae066c1b182691ce11b5e94082232191185e178819b02d205640ab816f0e7e02bc004803900660a9c144857f0b0e18040e3836303bd0d5e025807285971f2c0cd831302de18cc15484070efe49ec1ab80990596085c1b483231d4a1bcc84e8acd0e3e17b423a82691b1d0b2e15486330c2e1bcc740874314ee0b2c4738ea28d4f1da466946178c663a92204cacd06f62aca13fc28d0336069420482d9062605a40a682f10f9609fa1f7c1a9054d09fe93d83ef04fd10260f1828d0336069493d831302de10241548217170910260cd831324f60da420483ef1d05102617682e3065e2a221f7c6f318950d5e111866483c70a340cd81a524f61dfc203873f0dd2226c1898169029a078c178908306ae18cc0cd85ed1d450d5e16c87cb04ff0d5c2a8928f04fe1d2448b8d4317fe2b244758cc086af13bc27e8ac884ff1c8c90f41e3851a066c39f81a50efe0c4c203816f24f6226c13f9083043e0d5c0cd831302de18cc0b48159080e0fbc13680af006617b476681e31c050fbe2f68f1c843f170410b821e86af09fc93d826d17090b2e72081291b7509fe0cd873f0efe0c4c0b48157080e49ec44d834306d20b2c3198357052a170438c86d704fe0cbc17682e3150509fe7268f131e1e03b47dd827e86af))))) (q (q (q (ReplayFast.packedGroup 6 0x10243de88a8917f1c4c382859891533fe40d18faf1efa0ba45518329153a09ac1a8887d0e3e2a4c45488be9f5f3fe40d18f7d05d22a8c54e826b0bd607ca7bec7d3081134ee27c854506f612b43a183c4917f2a743908a96915f1514277849d08ba0fcc2a883a306f63a8c45788b1114a3db426584112386042c086809d013648b2454c71f1b42360c86887a490a311b480e472188ea02dc69d44098346102455046fd82fa44b48094573895a22fc7b68f79122e3eba204c1a30ae649e42b98ff9034622a420482e90dfa2a649388a97153a13bc22e826b10a22a0c3918325021e1c840a6900890a32a7439c833b10a2232447cc5ed0e8d10267fc82e90e7e22a420484850fc615cc0d188f8925f3df43a448f9953249c454e84ef08ea1a648cf85370a723e543908723150522a63e385731ff2068c37eca991546254c4a784ef0df915ce68d8573034623e467883790a922a5c54e83f3016e1174319840f114622a47c488ad125e404c3c184c7250149c618d8a6e8c4b1894202504384d60d4a47cc5731ff2068c3e382e911f1361622e8f6691f32a5c55183f3016e1c7c566893b127a232445987490976404a2b9cd1b08121cfc2838cdf1f9e12847fc81a311f21f8c68790110e0e141c4a88a9d24e21a341358a831eba0b7c192810f016215ca47cc4091ff2152447c8329159a410c49d89410c522324443848505d21d1c1a885e504c649ea47cc7c703462a8a204cff9034623e42048a928dfb1bcc2a485510e3e0ca43b490431a4e2b3449c893b1eda350c46486fd095a053c0a88749005e03ec206840b069620646c28617816a1fb2204c4090c2e49e63798a988c2f185c54e4acd86524312204c7c708121f1c3798acd23630ca4862894122b7221c8a1c2e920eb09941a8440988de2ab42a49075155a2b3420484ad117e3de446d5091a0be0f1247cc1a315263fe48488d1b0c2f09ac23786330bd61adc47d88c91202227447c8847114a23dc7c484f90a92137c3c186170e9a149c6c680cd068a05ea848c1a3153a346c3e3846f09f22a8c83ac329218a498449d504386521a9a819c0b701c9404e22e843a9ff3068c5484ea388de0fcc8d842bd857a13a272ec507075e12141f346fb86ea1bea725c099082535f64348b9c93bb18a426f490f914a211c8a148eb901e039a390c5450c661bcc3a49279122e05b445280991b1918b627f91fb19a5068e0d189dd1c961ef4175877f020e44641358d8b18a20bac083826b1b162804502826b08ea0bac08384fd177217b443d806711d63f0c37a86ed1afa18b4440872111c6243c1a94e4b8fa620c43de8c5e9b931c7c6cc49dd85da27724d0c485075e141c4d0884c93bb068c18f911918261f4c60b89dd0f7a30724eec475020e1c7c4ee8c110ce602dc8f388b7116620ec49e81770a4e1e7a4eec71f020e2774606850708ea15141d784851b9220d449d88a7173a2f247258ea30dd21e6489186291ff21494207837907ca39741f34ff9937e270c0bb80b116f23d7434b8f449d4713f43a48917123e3db410984ad20ea04c2725c7670a6e4444334919e9b9313f44648fc30e9604c42f2805f1099277623a837b206519e6464905f0e9a456c1e241a3a0260bac33c89dd0f361f1c62e826b034534de17581072519277633c901305d6041c27e8c650e3e0ca46c58d871bc2245441188a30dd21d2c0fc920f1a1e179402f8c4f0a8a12ac06c806901be3d9c615884d188919e680981071b9234dc3e38ea30cf21bcc625847504d618cc475cbb90bda23aa33cc6790c6611d413385ed2086203233cc9dd05d6152408384fd189627b44f48c41093a3fe46ca80b708ba392c07b80f917aa18bc33c8f93116119e61f985510876479c26285cb075619a43a486791f2a24544798767212214a293ac31b0a0e154c78c8169076604847524ea38f8e0bac0838ea3090a49d43798c4b0d3209ac8cf85371f2a2f44946c723064a487a944c88106a149d6083848509fa365434c919f0a6e3e5443d8bd49f2b1ce419d87b69d471f1c08384fd1d463e546119275184d3e562a482eb00d207e441288291eda23f47ca86f3189618cc13590b78bd61ada7cac4fd249a3fec6254ea388ea11bc6134e8980d202dc1d1915103f134de6e489dd0e7e31443f181071a6e311c05b845d04ca2ee40338ea29a6f0bac3798a071406152408384fd09123a246168507075e36545ed868b24b2206c69b85cd07ce179402f827b8e9a09ec0fc4d3786f200dc69b85e510993a263798549020e13f41bd84ad11860f3c03481f893bb3e546f086f313b9378617584fd0e3e0ca47444dc9820e13f468786e91bc221ec68786e919e20dcc38b8707216e3f3c3e38d9513d62f547b4833b0e721edc5c2853b1ba20c6c1d8816d1b92484e0508906a16f1ba46ca82eb020e0dcc20390b722a6003c01b87c725123da49095289979649345ea5213820e13f443d8739184e01a4237833b00021edc2b48d609bc31cfc3f1840705d6343c67884ff1b821ba46ca8bdb25123f3c92c8a0306e61c1c38b849104a2206c623845d1c9618a45c5826f0daa099403392131bc1206e1d7881aa5130f2461652818a4e05da93dc68b0da9404e8098c1aa1a302c43348f5ca027041c27e90d120261f1c6098c1724eb1bcc43d507b826235f483d8828a027304c37982ed2025) (ReplayFast.packedGroup 6 0x108c210816f05320a4c14e8e771c7a3a0472a80ed01fa216c0d04d95872a248c9494d479b2a351c61d4d958f8e351c93a8a951b2a2f348dd8c309b2b343c3748d95179949d66a39275252b0bac54a52758e72351c54a8107186a273c4e9929518621bcc9269275183d4a564e989cf252a49d693a8b7ca52b334c6bb8b7c9f6b3ed443f5293a42e00fa41cc83902f14a467b48f94801f003c7b44d8989ea0ca438f81071b120abc8abc8d122ae3d2a947c4f520254a362f88746a5030e2449b526b870e123c3f1526789ae14f2417c4f90bd60e8c24e882e991317b42f88c88a2031d9c29d9100a49f120468990b4a41712042b551e18a1615aa665c3931995470e23c9234a383473448a891f1f123d3c7a091578a321582894c0ad02d5166e38d873917a613d42cd9012a1631954056842ca027150c2b04fd38a863df627a91c09e4b1a247ca4f23816e13e43918325021e14740be4e89820e3a2233cc8bd070e13fc22a848104d60d4c43e887f11023e244568847119219e426f87471d1a308434f8aec9d1b12fc8944445888a13a26bdc6991f2915ce1a185729a8f156c4e04d458d3212525f1c10702ed19e62f584f9119219e42628fe08ae70c8c7e3445988da15ca0f9c723064a21a20dec4592161012627a82df2081006e0de81f30092066420389c10036352c2858199080e24dc2b58fa70b7e2ffc0a1811502820dcc7e7913f137e3dca024c9c10092006c60949c1837a07cc28581990ad6101c80689c1126e44647d38d4b18f23f3c6a3901107b2453c6948105022205046bc82d9251644fc14c814d02b23dcc0b780af0b22197c114826313560c9480449c1837a07cc80680491a8a006c0de81f30332142c2b58049201a2f8c4e08bd09a8b0b7c5e84be3989605c43e386d306822f441928d7a9383043c19281bd03e606640249157029a493c5c048af864a2f52390c26b1cdd012600d8d4503e606f4806819900921c84092850b0ad622bc20384a90e7e1f8c18f8f150c1230746a681710682305c606837b0bd63c8a457cbe3091227046068c11137a22ba390c01b1a8a01240f981bd201a2f8c0cc914f1a3e307460b8d4d0e4230426a6c32b179135167928d45009207cc0de900d003605c40cc83410a1615ac39f8f7d05b205040a281151d1a1f8c18f8d4d02dd3a362a287d30d9e1b4c16f82d906523a3466d87431a4e2f627becf251a8a01240f981bd201a006c0b88199068212a4285856b080e1cfc7be87e3063e3c547e983291d160dec5e54f7d8da60ca46bd4f2585d201240f981bd201a0664785801b02e20d04285856b0e7e3df43f18feb029a3c927becf0b0da635ee1328e6a9a8b06f40f98199201a0124285801b0e7e453c6a28d1f1fd605347be82e90652404c6bd83290e3e1c845e7501397aa3f4e08782651b153df6174804903e606f480681991e161cfc00d850b1a8a3fac0a6914f1e4b317c5ed8d7b821e455a401c37b125d15ce2a2837b0bd615ca024c803009207cc0de87c70a1606642b58455003635ec60b863309de470c5e44d7b83e601243de801b183534e61f9901280930ba40f981bd0f8e1ef40cc880300921bcc5ec8c5d064a043c1359009029a325e0b4886786362e22024c80303e606f43e3850b033204940248bd5135626bc69c8bcb16ca34a478c480383e640340de41f3837a3df43748fed18923f4c1748f7d0de61514374880303e63f4c203873f192e3c945e98723021e3094237837b10ce0ad413b8c57063e0a9c3dd8fad0936181c9358f26992f3df437981bd100607cc2038c9708de0dec37482f318ae0c7c3dd82a909363eb478b4c978dd2101c64b82f3063e1eec154849b192a3eb423a8d7a90cf043c192886710d6219445285c510fa42b40be83510a4a033c2084049864a0b7c39184ef0a8a47840244f7da416200c0de8c2524d611bc27c926700d61d347be8c489007482c401492f89de15142564049821e1c8c2a884ef0a8a1d2448a89171f1221947b6804902f9200e40181f31fa606f4132892f0dd23fb46248f2506a2220446484ef0de62f4c82b8c570bda1eec629492f84ca3c941a88881119221f47c4892f0e8e2f4c2f6810f18a605f405880b7125230fa401cfd305d2200a93ccf9522460aa43cc85bd1ed1200e00d81bd1fa607cc08b850f05e63dd413287390aae1cfc4018f950a661dcc83f84e90fd630fc1e9845d1dde09bc5c1480384ca19a494086890d32314c61f85ed016e200a497c26506a224bc44084bf097649e2497c26506a224bc44084c9098a49e646486fd0e8e17b493c528188ba11d493cc6890d3232ca0f9cc5903e6482e1748fd283e73f4c9058c2504ca17c40f9520b9fa6482c93c8c591fa609946c5810f17a5482e62c8fd305d206f408b850f24161ba47d3801b1f223f4c92c82f31eea01c4037928118921bcc62b5281863e0a8c0d7826503e60d444f385ed10fa081c0118c531b06021c04680b721ee30fa93cc2df17a5482e62c801b1f223f4c17482650e3e362c25f892ea12b1cec84a46fd816e0fcc37e51c38e4609a42f682e31c3d012615c82b5016e0122868c07100de3ffc103501d8ca62de2488c911126d3fe62828d6b1f5f248c0a34f7d923a24dc7bc920a9223155c08b873905e624441e88f748ae713e42b948a9863e05ba204c11705e6051a0dec01b037a)) (q (ReplayFast.packedGroup 6 0x11c48384f0b86523c2a8c1cdcb0d6945661948c2c9f171dcc19287bb184a308c6138bcb1e7e3e5439c88d70cd23e2c8a0c8fd20e12aa600d8aa8a20306d4113509f868a0d2473450718bda099c35a506d99b63a1281bc3211ae13e2e19187b70d323e2a720c715063e39043c25035847e1eda7e4c3a308ae0f1a7cec055038d16e62dd85b91f393f1e45b883b02ed3e3e2dd86609f173e2c23b845f18813e2e6108465184d3d4618992489e9324ec46487449e47150c27a817103de18cc238855f121e234a740c539213e3dca73dd0ef0045394629c816a9c07041c7a8817699b30c8c182836880af015c66c4dc18b3235ce38391229ac3150c7e44d4789de3e3a22cc6f308b1349e2a4914090c713e48c1410189de477a023c6f323990016002804710c6349c023810086bb476c87d40479a4e4034023800506b9349e023873f0f360d0c3f2435d90622a82023c005008e0b7c1ae8bd8992f0c940879008808f011c1ae81018202142c2ad800517b2006c2b58c3908aa122c2408c2b1e463112080c00506862f6455081a318720c940028101106a22047a0834d029a0c140b580ad17110d76023800518ca403400283431542068c3e38c39117a317461585eb15421cfc303806d00f236e2023c00518ae011c002835d10c70b7c5ec435d800a0d7427a800517b2043c420c8e120e90d761928bd8808f0d0c39f804706ba1f923a3c479078d0d76174835c8ae73e2c073435d800a1cfc17981170e72356c836900b0a1e1d1c6158c4f13fe1ce42b98d6106ba30e48c89196808f00140238c649033037c2b24047808e0c141a1873f02d214ec4904047800a011c1758aa0808f13d4002873f1542041c81b87390ae614ec64b400586861cfc02380050f361f92002c00510811d1e19d8e7a800b001440c878b0e8e2f6a3c5c4f52026237444388d511922344432872305be1e2a3a3c2e9008e218c27a901311ba221c46a88c911a221943a387230f170c9408782b90e9607541a8474789ea404c46a88c911a6211c45288d1115a3e245e88b650de633dc1c88e8d0e921d1c1bc8bcd098a17946818473225e2f2c3c58bcf0a1e17345ea486385d213d443183051a4e41c48e04d27935e26ac5b28d7707224302431c50509ea404c46e888711a6211c2a18049069a26bc4d583231fda404437487071ed244042cd87b681fb0ac407688630ffe03f407d802f19ed2066002804706861cfc40c87e4955b11e4074481985d22062490c73906763f1a40cc81912420c1439f8343008e0bcc3f5906d09ea404c46e881711a6211c2a1900b02de050428780991a4e017c6118a8988f2270613280e892430bcc18d8e78903341b427a901311aa23245c086f30e8e402c28785f116f5001600288191083011c4e08c3307222e0a40cc819150613d480988d11f1201247a08305103b05340b4481989ea07ce91990128203041c0f940059242011c1a1873f155a351c3f284fd05d6404c46e888702e20404792853b0a660cec34480051ac205a402280a3060a0d4c131825904ba06ac0df8a890196120c40e410185d613f480988d51f8640e4792853b0a660cec34481070262009c46e888711a6211c4688f890a8600146b0910102d2011437486f30de20c1418d835304c609740588177029e05440808819103e3ec44208b81073e214c81a8e509a8f011c4e089e513ce31646198a899e4a0d7629d833b0e7249646b08169014602a41ae890700460a2c54443938e2e0e4c25c4aad92422ab45514d278de644047924aad9e4a14ec9388168939f00bc9164921808e0d0c472c73f0fd515d67cf9012872302b46b9429d88ee3cea13dd06f1539011e2ad827b024a142c14e81a70722011c8058aac8723142c2b5855b0922006c6a58c30853b09ec28581250ab60a74023900d155a2f5445e8bcb0ad6120413588e5179d0a761c8827b0a1615ac2408455117a403414e8c23187a3c8c5e8429d872209ec285856b117a40346788423053a0b7c192810f02de059c182814d0ae90a760b7831b05390e4613d850b0ad6156c490855b04f6142c63c8cf11f4e16fc5ff81410532352c1c8801b139e4302556c9c1179924864e08c30904b30c461e8ea318451d36443834e8e4309ac1a741a7891e15aa023c6f30a8e13bc24e85510e460b7c192810f239a406c8ac891506da00bc7c48865118a3d040be81a7008d19e640c80fa853b1cfc1a182750c0e2dc45c8872084f709ec6e0827b0ab60a742a386f31a4e0c140b78a6f003602b454a429d84f61e6c1a1873f053a49ac54c429d8ab6006c54a427b9a8e22f414e848f070e1f1c5568aa3020e314461686f305d601b42f8827a853b351c1a1873f0fc622f414e8aad0cf21d3441286f32509209645e873f184617ac23d8e028e9b0bac08388bd184e312c03485470de607e44118825079e3e244568f6d124212b43a683bf078644c47408c408cf30a7454c86f3153a22f47a48678a37702c40bd46798e7e19e45494f49953a22f42408a93152e09ac472c0b711c93a86182816e9d1316bc1cf4e039d12380c2408c3c9d031a649274e77a05e0d4a33cc47b0bd63a847a48e9e853b0e1c14e82eb19e2343c21186e902de0c1418d867917090a761c384ff053a0b6416f8cf119be0e54211816702de056418d8a6d12a238f619d835c853b0e1c2548cf11a1e) (q (ReplayFast.packedGroup 6 0xba43a4459d8f1613d480988d511923fb410586e9179617c43a244c189ea404c46a905f119223444568f891792043c90a8c07183a304c49b8fed04160de43748c0d0e9211e416c917f1822144c1fbc3a1217a45da0f9c0ad16f107be1a580e8821b017c0a340fd8ab605c41a18197021a1a740f781f301fa2a521dfc4790ac903f664f80fc82e73cfc54c40fd83e60fdc08681970b3a0efc3a78aa10216130490a871f09ea15442a190130ed23f8c46888d311aa3d3c0b9894f12a62a646d08f6d108e2324294900f19ee1bcc3cf861101f91d3e1df8aa1041613d480988d51526417c23c85f125890efe38f84f50aa22a842a190130ed209c446888d311aa368442388c90f3e19a43a78a99093a33dc37988c50f061d141df86290bca19f4549474f89ea404c46a905f11920cbc4aa895124b20bc4189820b0e9e2a4c3748f6588f245ea33ec48d0da9167690a8a8281fb03f401787830e8a1b6c07d859d0b8e19f20f9c197021a07cc3ea81070ab60d0c0b8869d03de13d42ba8c3883e7327c1fb84f503e63d925cac3fb17291d3e7d384b909a613541ca82d5037e1d3a7b2c71f1eca041c105907318553d960838f65189d301e27a9013214a23521fbcc07032e0fdc5514f3b8aaa406279cc467016e36564568f890a4e148c8b64c07980e327e3ea810c980f0fdc08384f50aea31925f8cf3f0aca327c66243f78f92043608683f7032e2a72086c55b032e0d0c0b883f703de04346ca8bf11e72041c603921b05ca326c10591b71981365608384f50aea156c0cb834302e20fdc0f78d951e763e7c7cd50618cd20e848b94f9f8eda30d27cdc10718963d967cf8f3e9e77041c38f855b22d6019c1769073211a32641058cbe9e4711e40348f9a9b2b04341fb8c5e9b1f02dc8b44c058152365256fc4f51e3611dc79d88d48dd7485456f43f7821a065c91986eb1506065c08683f7246613d4911856511aa23246028aa30e3e17b43a24c05832e48cc1fb922309ea1594197925905e2235c47e89550dd20d9c602895104d217b435a8a6f0cd219cc7c288c706de2a5a602c197021a48cc55148f386f2349a1b7c0c106dd0fde086873f0ab60fdc3bf87e087ef04340cb923307ee2a0c375d21515450fde91981971542065c23e84f50aca1bac38a8a990a7e1ba44698f6d095a0de4189834307ed1bae189819706861bac3ff837c87ef1e543b583f68fff197483092268edb1c54375476b8a72057c21746eb89720bc418982a90dd614ec9138f988dd71e6432e8f988b9f3d942e7467d8ffe22822e7c46715d910ce05b916687ef489c1be429d920e0b5213dc2ed244904361fb843304f61e6c0cb855b0dd641bc2e784f508fa159446b88fd11aa23244698847152a15044a9894f0686156c319829d1e461e0c04d809d0a4e1db43b5810d22f21adc2ee85e70bd2238c479867c821b1324086810b180a1d1214ec4f50dd21bcc54c8d8f1f560b6414e8a92a1fb3e7c799506f8ab6065c13d92330dd70d0c0b886ea87ef09ec0cb83f68de30bc46c743f78686156c0b883f70dd707bc61a43f789ea11f42b288d51f861efc1fb906f15410fde27a847d0aca234c42388a511a222b47c4879b0686150c919894f12a62a5454b8633256e0fcc1fb912f15da149c0a8814f082a0eac1d4866d0f06027437586f120a5439603490e4a00f0fec23f92bb085a19a487e4f65898e10fa338cf65025909ee13d87bf032e1cfc33886992576401c54985eb032e2a4c1b380790c0e09a4923c06b1bc5401e27a900704f519c627a847d0aca23547e1879b068641bc338523389ea401e23e92330ac919c627a847d0aca235446488d3108e23444568f891542253c4a98a970a8602dc1fb817722fe44bc57685271526131480386e90de63e8454c43f7816e150c27a847d0aca235446488d3108e234445684c70992043c21d843f0a4a148c1fb8671248e401c19686eb0de2238c43c52c7815a196c11785c3085d3a06740816ca58b131c95e5007a00e1d12961c1b7038909ee13d846708f2310461392c18d324aea95fc45304ba138c26b87b70a76489c045816ca57b01ac1e552bb87f611fc8cf427b89ea159446a8fc3032e09ea95cc06901cd046641b8f891166234408c843aa56f119c2a0855f11a23e2445692b187e602dc8b650d78162435a64fc4790416327a855c17715da146445688d121554abe2338ca2823b20dc7c488b311a20472289c3fb0906144a955c4ad06f24a9e824842aa54b14dc4664bf197e24854655516b868605c40f78ca89dbb14dc7ca4ec79bf63b1c0e68edc847b0cec11e82d49faf1dcc7ca44db89b604547eb50e1876a13a282bc2f302812f7e2f286b097bb17b482b47918e361324262872302f22f7419187b70cd21a648b58bde8f1f1e443c78429085a00ec870839ca54716ec13e52a1960631ca94fcd4d18394a7637491cca52f017c1e55293a45a0d3281cc8851e9e48d278dc4770ac90d7648a835d123d01ee03d90390a323c6a942c117068134ee2358d3aa34b4694442505d8e3e417242dc0ed0b5203ec42d839ea4eb448c7a3cf470f313bce7798a94a45b13d4916526b821e0c940be524f9bae3cfa916c87d110a0d766d08f4f06b947060d781ab05ad465e2a08773064a1eec8cb8bd50e3648928cbc4f50a82158446b88fd06460c943db8bd50cd2) (ReplayFast.packedGroup 6 0x164408686e90ffe0aa47cc8610821b13d41df8591021a19446288f3f11a63db418f8f9f06f218463b592271715164607e859117f116760548fb68b2307cc1df888f01f61944194871f09ea0c7c17985910dd21e6415487ff0ece14dc3d0893f1e9e159422a8f9908511646194871f09ea16742b085170f42164449d43bf821a223c0f980fb077e13d43088bf111aa232462f8c6518da1d1e17488f88c230ca427a871f1fc632644688f891b4243ec2938179098e1e943348d830162235482f82f3193e1d1c3088c5d07f6114c23b929722ed327e3a385eb18b9326679f856508fa32fa3a3c3291b0602c43088f5f18550efe08681f3077e32643a3810d03e60efc27a8bf111aa417c4648f648e8f13d408681f3077e2fc43a38c9998ca31b63798c5097e3404c79f8cc48e8f03ec0f9888f021a0efc4698f6d0e8d2d9e5b3829e8e8f0bcc92c811709ea31445038c2d14063e7c2468f7506f201bc0388e7a877f13d438f83291fc62fc41df83290e3e1d1a5f8c4f50e3e0ca47f18bf10ac23cfc2b285190a2e324c23387a1196224fc1fd8c6d21ed2fc619484f50e3e3f8c3a3c8d11b42360c3d280b10cd22e54308c0b71889043644781f3021a41447f686e9250213d4308874717e2404c78d8cc697e34a047f686e9126e0de430888d518be11dc8cc4747a5023fb43748c2d0c2313d438f83291fc616742b2847908fa32622cec4f50e3e23542c8c8c90c2104364479051111e07cc07d84f50e8e04348098bf0821b07cc44792811fda24dc1b980fb0e8e30b42df84a1021a327c623855507f6120c341842d0c8209fc29e816105e61c1c2588598821b235482f81f3111e4a047f6893706e603ec3a38c2d072a13d40af80a30846043462385550b3a4964383877d0b223a7488a4c9f91aa13d422f85f11a15043649b83790a0a045c22f83a3078e0bcc0864747926e0de47f686e90a0a045c27a8329193e0efc27a871f11a223547c48da11192417c87d87490a4e0b640bc8147098e017c3a34c9f89ea1c7c1948fe3250230aa636c5c5237531a6182922696df11e423e8c6c91cb10bc21883fb09311e3e2a183da887719442468428842b304405b8467087507ce27a8215077e31a446a88c911a222b47c4821501fa13d42ad878f0d3a17ac23b81f318360c7c0b6814d0a76327c4728c1d0e3613240bc917f06462dbc608478f98d2234c7b6888f01fa13d43c78c1b182e414418f8651182605b43b5853b06f21e643748f9e8f1f31a446a88d1042a03ec44782f301fa059405180ad01523a543c789c3137e38f460e478f9b420ef4179925909ea11e460d89c3137e305c0118651037e498437487990ece14dc3bb878f0d8643ec10286d30646096274ad0511835342e82f88c90a0a4672634c8d520be232410a888f01fa13d423c917b141f1ba43798fed182507ce07e81f2896306bc74a421581f6223c179811724b203f427a84b120263cfc2b2847d18d2082c7ba8c7f18f6283c508806f00e208540114c6998e2414463444b18962235c47e88dd102e223c07d80fd1a160bcc08b8c0d08fa3dd402f826901ce401c80cc0b7182112c607d888f05e6045c92c80fd0962305c6068c1b042a3dd403890189a170bcc08b9259014602a480c44b191a6342c0f98c13182e303424684b0a033270c4df8c0d1eea01bc0114d0b841630321f7c1af07dd327e39f879b0fd1277618d92268e9f0fec22744b18a7e211c7b684f50de633dc9558379060a277421840fb81f6043c27a874f01f612c407e84f5182e327c67cc47d0ac9327e60b84f516db23544dac8c917b923963a286e90ffe2de2447c0fd1083156c0b8819e8caf0c6c38a87fe8c8b150c80986c10f110e163b5922681f705c42ad80fd033e23948288c9f01f60c7c27a865d0ffe02b49138539085a11542b288d31eda26d207dc31f20a20494258840701fa13d439f855b09822dc423e856511a2234c46e88d71f123db444388fd070a053429d87e910821e6431486570c8a1acc35b86690bd217ac685835116da05e43a1853f19f2042c256802f070603ec40fc81f111d342e1918d0b0f6d210627a84b116e211f42b288d31eda21045b64f9f8a7e12b24dacbd1108314fc4da438589ea13045b8847d0aca237440b831f03fa05b404c80a917f21dcc07280b1016e3e7c3cc8657070a2104807c4a7094a0a227cfc7730e0a1c4c4d589af179e3da47cdc3fb24ce114a5fcc73f0ab61fa24dac6e9095a0de43ca876a91cb03f4258855b11c926ce5ec86f317a121067db82a6898309ac5b844b189ea3e6c4208f9b098203f42ad8171033e414418f87bb17b61eec785865109ea26cc3ff80ad244e1ba429c84b121f210b24d9c7bb1e16194427a8b6d1e7e23442588da10dd243ec3b387988963234425880b51b051fc6233903289631c7c34e88d111a623547c48da11b063db446490fb0f4a02c405b80b30e8a149c28b87710cd2171c33d817911e2042c5ca8bf9136626d425684b1005e1fc27cdcc9f098203f490a87bb1839327e07e8bc8898313043918bd90e461c7c264871b09ea404c4688f8917b62d9432a80ad0636489c0a685390a7605e4216832322f9130607e84f50982306c603cbd91083043c3a7c2df064a21022cec4a101e624da260c1710ab603f40cf84f52026235446484c10f1616745e886f30c23)))) (q (q (ReplayFast.packedGroup 6 0x3dd43dd806f00e2081c01180a1011209d413282e91a9d17d682884f50c9a15042b088dd110e450c1749196847b13d411e85410ac217d434784f50a82158446a905f11a222b482887730ab60c8c2fc87390f6e1d0c46d8f8a8e871a6441245f9a0a22f4446d8bca847b08f48288c310bf23cfa326c743186108f63b9873f0ab60c945e68c1f0f761ce408b82f308f209942f8849b0c0e08f4783459b87ee085418f80fb09ea166c447811705e612c43fd8f7500be01bc038864d0a82158446e88170f22281c13284730b491e4627a87908ff7414432687fb18a213d42a0856111aa417c46d8c2c8ff713d42a087918ac2237444387778652450a326c64d187619de9169142817302e433b90528c9b0ca461d459b81fa03ec1fb88410b3608522ecc5d90e79166e78584f520a219342cd87439e7e17d45e6468f89ea19362a085610bf3456c46e45f591ba221c16f832520e9166e5f69215194d124e2558f0287ef03f410a831f01f60fdc4479051181e166c92c8739022e0bcc6ad87bb0926143c7ba868121a1124e2ad92a108e213d42a0856111a63db439f849b0bea0dcc50883591412187c24945f58ee60c7c93c8773202e3e522cdc0fd01f608541fb8c0f0ab61eec95085411a122f222c8cf8516f10fde07e8215063e03ec27a873f0ab6223c60785410ac2237440b89bf138617d492c811705e6164429b87770eea069404c83f71eea017c019806f0046021c7d187e921ee3042249c92f1e2e1d0c79343f78132414460785410bea0bcc27a856111a2304c4e189bf11aa417c46988a51f121cfc2ad8c0d232211ac7b7837b164e1ba420882a90a4a00e43f4859b092617e41fb8bfc8bf300e4058808702f602bc19192c28b371cfc2ad87e906f6150427a8f6f08d6158446889c3137e235482f88d31eda3e2478b8d3b0e86131c793817718221af40588ce88b23414460785f505e6045c4e189bf063e16442cd8f7500de01c41034591a0a2303c2fa82f3022e49644e189bf063e166c7ba80330b2117d660e92151791167601d90da8b37304c27a873f181a15042ad8f6f0dd21fa480e8798877f17e41df459180de3ffa2b6c4d505ad0efe2fa8598842b156c07e873f042a1faa163c6e911e508560b8855b01fa067c07d8215077e15b408b82f31e4a14dc29d859b058e313c61c8f3f05d2099446a88dd20be221c40b88db06a630ac1828f75119a05b402f8c4501323e8a163c59b0e72045c1798d5b09ea404c46e88870b223c9429d876709ea404c46982c702da237440b888708e61672163c30506360b1c37c459d9e4a1de43b3873f0132167413780a7014238f42c089e10e321bcc17482651de916762a88265170203946a182e902ea0d422cdc2f3022e24447fc45918e72045c179833b05aa07046ad8f250ef61de429d92590d12274c17482650b320d4c5be830504de193c0db816d0452029c12388c68adb0efc27a8c070d1213d42ad854320261e2c46888d511ba2f347c488ad1192417c44384730ada26cc5e88f6f0b222f2a2b6cfed0dd215b42c8c2e904ca1d242cd8e8d06a21314191912f0f6e4a945e7456d9fda1ba48bd8bca89bf0b7c1928350842b05c42ad80fd033e03ec2b685910b3a155c27a84df11a222b44698551022e3c9439c8c130a661d9c29b8c1b181e340c6a18c0d0a4a143c4668fa90429167607e80fb02e2156c0cf84f509be23544648c1b141e41e45e4459181fa0efa2b6cfed126e1c5c3748707077e32dc27a84df11aa232446988a511a222b47c4873f0ab6306c60785430ada05b40a685390a76055c95b8921051230443c888cd0e923eb416c829e8adb303c1bc809922a63cdc6c283f1119a304226fd0130ac2150463b43bf8e7e156c3f241f3a0263cfc627410d815a196c216842f0716126207dc3bf03e603ec08680fd0ab605c40cf82f30e72045c6ad831f0ee60cec7ca868f0d32137c2b686950a72057c141859106e61a04215850f093116462cc871324e9137e1798739022e356c2ab816d014602a471e84a30ff50efe39f80fd03e6156c3f541f3821a1eec0f943478d0e2e520f9c0fd01f607cc08681710ab6067c2c88f3f11ba221c4698f6d077e045c39c82f31ab6155c27a83470c9a137c2ce837306f23e7c37482a90b8600f47cc839d015a489c2878f75040e14d448d459d8ed6167226fc4f50e7e195426f86f317111936182861184ca0d3a2cec16d244e028c054899b1c79137e79f88d3108e18a432a859d060a137c5c4459d8caa193479f88d31eda14fc1df859c868f03f407d81f3021a05c42ad819f0b223cfc46e8887022e1ce41798d5b0e7e0d1c37989ff124214ec174826506a60c140b680a3015238f21a3c0fd01f607cc08681710ab6067c2c88f3f11a63db427a8f9f06f20d1c32a831b07090d1e27a8f3f11a63db47cf83790646237440b884711a214fc39f83bf0e7218447ab8347085e10c429b917c868f026405180a917e23ce43f883470df22e225f8c1170e720bcc6ad89db1c7918462b682830e72045c17982d51ab618a4320864d0c220c1426f89ff21b91846326859d85e645c42ce86cb255516461df84f50e7e156c6278921202614ec46e82e904ca221c1a98c6917010efe08b873905e6155c2508505126e4a040a38395123601da086c0fd0e7e156c3f483bf0ca203ec44782f3063e) (q (ReplayFast.packedGroup 6 0xd9e2a18cea86c3118c28e435b89de0e9218cc46322fd0c2e7c7842a85f3150c465427f8dd2448a031c0fb18c2150c13f806502e2156c0cf83430f920d843b68c5b00c64b04621406391a623444568f8908fa0ef463089f513e213dc08380b722622bb40bb867107560ea43368151029e018c3fe820b104a313213fc4f7020e01940b8855b033e03ec6148eef08f2232c47f8c4307f60d6c1b383610ce202c434c92be823313cc23c80b702310196320827f02e2156c0cf806505f22a8c62f8f3308fa082c628853f06260c2c6f88c46861711f405b853f0e850be60b8855b033e082c1858a99153a13ac29f8f3f08fa2e5c46888dd11ae2a0c7c488ad102e23f417c8d8f111e2a5a185c20b02e2156c0cf89110616115423e812d13de27ac5ea8c4b07f63d7c95d82f90e623cfc33488d119c60c8c060825305aa241c05490a0861713dc10581710ab6067c1a1856506160df44688f89020e3d7c058879086170d8427b856511a222b47c4830b1b1e30f44ea89d9193d0c2e3fd8c40825b11f42338c4080cb19040b8855b033e370418c88d511ba3f0c40b85f906162a8c5028a0118a2317c616810709ee01a4032812d01ee0c4c33880b3016a1fb44038407155d0c2e13f81710ab6067c3e8830b0c82370418c88d1115a3e2454e8d8f152e17e454c84eb11ba205c46a905f1b422a843b483fb15261a0c3cec2690bde039c1e580b11e351a0e0358a92861709fc0b8855b033e1f4420381710ab6067c3208dc1063217e44688fef1e06041c3418ef507f613dc46b88fd11aa3f0c82f8da106860c4c7838069025a19c405880b3016a209c62e89f913fa313c03280f7065e1fb4437830b04d217bc03c83cb0d6a37b43ce8f1a904f13dc6e0831300d219c405a80b3016223441fd88d711fa237440b88d51f86417c46988471b420d0c3b48f1b078e041c27b8069025a00bc1bc836d0ed2150c6e0855b1c5e03dc25587831e2e18a4438876b0fea209c4f44f1b874213148aa84529e2f0c1c3c74e2f80d2312c41382690bde057c1e68e2f0d6d3c1e1898dc1184e27144e48c23193f019c27b810711ba205c46a8fc3080e04b433880f701f2327a781c4f7020e237440b88d51f8637045ea8bd117962dd44d489ad00ca04b407b83130ce2327e05980b5193d3bd66e0855b093230840348e9d80f2000230bc0b30c2d370623e8479184d1a0e4568f891b1e45fc613464182e2156c0cf87db04fd17e625b827e8633470c2b284f7152509fe07d85f904fe234479f8c4c84ff03ec0b8855b033e0d0c13f877f063217e46e08683115a3e2454f8c4d18b61db4320853f08fa37c67af80b10e851a0e3418c28993f1fb44038aaf84d2027c07446838ab62abc64f88d51f8611e454f89f113ea313462d8eef0d06041c03280f70ce202cc05a87ed10de0c2c2f780790c0e37c26e0c1710ab6067c3ea827e8edb2a7c7998c5a8c83318c62d8c4308fa363a2fcc0fb02e2156c0cf827f0eda3a721bec31506f909fe13f855b0fc109fe0b8855b033e03ec2fc83fb090609fc69f8a0f0ab62abc2b08c2908f20c4c54f8eef21ae19c213fc1710ab6067c1b080fb0bf23a740b8855b033e09fc3204683953e3bbc08384f7025909fe2aa84a10a7617fc24182f124b212c40b680a30152008c1db911504fe1df437282a28c8348fc25083fb09061a0c79d815f085610b41b9864105e212c46e045f982e2156c0cf80fb1886119c2fc83130ff62a7a777cc2900d22a7a74eca9f17ae24446314e95865219cc67145c98d2e1a442e48f46920b043c48241e3816e119c68585650a32145425d817b225a078a71ec4bf1c7939ee28c85629c7b02dc7e3843c94f302dc53c85ce9c5f0de4705c62911c937fe79d84d71f3642d405884551bfe158a2e7c0b708ce342c2b1832311a21edc7c488ad0cd2173a3a6c74d11b932fe7f78cbe82330e8c08c4d978caa10ba6c3d23b006e0e742df87649a9f119c19485650ac612fc25e91648f270ca43c94d4388ce1a5269dc17b02fa149c2614d0b88ce158c34a88d09a131954246842c9a071a5c22948ff88ce02dc27988cb0746234408c88ad11fd24d649a887c99c73e246d087a30f4a149c5914cc7865221f444288e11b423d3c8ed84c2998b17bc6714cbf91a2158a653cfc50259327e79f856508fa32f264cc37706e610ba636c7690f1131a61da90b4980f382c06c8e2e87b71ba41ed4bf985b60d425f6c7a5098a33b25d7c4f705ba4102593c7690f45246e4118fc31f12235448d4b2187f649b2507c5430a7e330a420c067108126ce23e8692925f3d3c2e2891ba3ee1464835491189ee041c1958729172e0abc28c8f4a920b1ca47a548f38a1a2412413c16d0132209a032c06501f204b2447c2691ebe4aec23f90070162090c7778099209d21061708130904b2ebc37786f7114119c608388dd102e23547e188d11f1219c409847fb816e119c4688f89020e1e463a1851902ed1d0e27b810711ba205c46a8fc311a23e24033867116411a564568f89016e05f40bd84c7215d1a3e083817c8c9b13dc80945f98aca158c27b854315b517d639c833b23824a421aec4f506b9166e157810709ea1c7c6c3915687ef139416a423d8ee63e5480b86951b2d03ee10a859b0ee60fdc07e831f03fa03ec2ad8171033e08f428785f524b2045c17986810962) (ReplayFast.packedGroup 6 0x145425d84388df315342a091948c8311e495c45c98e721eda21ec43f087a1314890417f8b921e8449d893f09961714290817e8b93149c28f8f8702fd168e46a871f02120c9c434444188ce21ec4688e7b0f2105ee0be817b098e1324292852708823fa43d34591831e3cf21a3cb6f18d611ec64042f9864e230467a420384d640ac84241e396ce0a8a096c6f30df10466194882680cb0464032819723863cfc60692811825043608b87310219046608c812d032e080c3dc8c1b0232065c02d812d0406078c60b872d11aa417c469884705f2045c17d83470b92303217cc2030232065c02d82f90d324aec606434785f61a641a38f9485f313cc2a18119032e016c096820303c6305c23e872d0a22235482f88d3108e23447c4855517921a6417c8533068e04dc274806b0bde3f321a3c53b0ece14cc34c854308fa1cb40cb89bf138614442aa83471a6213a40888115004602a40b683050f0e1ba42c843478ef613cc39683a1076a0d1c3b285e525790d1e4df89c31e690be608785550f6e0c8c856814d1bfd078e1fd8513068e23340f142038232065c60e812d11ba205c46a905f11a63db4468805b1fde2f2408b873105f6080c17c85a30b933d7c95d825304aa0b522d1c1972046304c2758c1708fa26fc4e185110aaa30342d187650bca172429984e907424af22e4c19716f2169632e83210f31168e28885550ab61ba4380878d0f2e1e5428e85c906f2051c472876b00be02648928f9a85f3156c3f3420387f6120c3458d3f216a113c0f1cc0d074202c423c84f30c8104b608c819701f6306208cc0650ab605c40cf806301f61f1454f405b80b604b408c87c100b6119c0968119188e201c3e68c44821b0bec6ad40979ba24a4202dc05b0fda046404b8579187a408c17c4097812e016c3f68197182204640f1855b0f8223744438b7f015a23447c489d713b63104135834f06a20c1416c9227034a053429c81591e8204345e78bf125221c0c7c2409780b61fb40cb8c110232078c39685110ab60c8c19287b9179e311408b82fb096e0b4416a8543037e07042b1826511ba235c40b88fd012e1f042d1409784ca0bec08b89d713b61cb42888f7500be01c407380e91ee61694058809905062fc414983ff012e1d9410185fb0b31168e610849900d603a40018099111d016e336811903c61fb43dc805b05f315e42b191c30a8630ac9408c4e80b704640f183230f720be4192872d0aae1fb428888d111ba21ec40b86690f821edc29985370a76168c5ec89ff13f6016c62e45a382321fb40f182f90e5a234446e8817064621ec33487b711a612dc3f884eb0a7614dc29987c11eda22b47c480b70aae14442a185a30ff6045c17d8d5b0d0242544ea8dd10e1e1d923fdc325135e2f544d5826b06022754073805f21bd168e3e083230a22168c08b87fb1169168e19280b70a222f2c5ea831904d60c0408285a28fe314ec29b85330f820c94191872d0aae14444f089df17a2312c02dc11705f60b5413588b503ea016c3f88dd1077602642fd838b21c610ba3fdc72d0aae144417d82d5028e013c0fa83ba85f31fb40cb81190ff615e460990232502306c17c8c0c8ff71fb40cb89bf138604640f1872d0a22156c46888d31f1222b434a887b1eda0c8c33487c10f721edc60d85330a6e14ec2a187fb2502304c27589d513b222d41d88dd1021a2de24ecc137026a437a4eac5fb0bee37423fdc72d0a22303418c8105021e22d45e482fb05aa07040df83ba83c71fb40f187fb0af230f494091c318411fee46b88fd11ba205c44388d10fda065c0f187fb023214442ad8c11188e276c4eb8fef179e045c39882fb100e311481187cd188209ac1a78305028e017c074809902da223c038806f1ee5223e6208c211b0e17bc70586b6904f36847c48d3a900f1fb40cb8c1106ce2dfc0a689dc8ff730441948c4683c71fb40cb811903c6408c3fd857918a2353c60947fb91a21a5446e881710f6078c05b81190fda14440cb87fb022e0bec3e686ff04ca168a37fcc1d0ce6305a0f1c6ff0af21fb40cb811903c612dc628832918251bfe08c87ed032e234434a87fb05f61cc4191811705aa0b446ad88dd102e02dc2ad87e7037e209c37f880690f722b47c48432904f234445680b7074613cc92283f1104d1bfe288848d0bfa1bfc3b2814700be01c40718f7301320a4c0b6482791ba205c320882584ca244a320c8dd102e235482f8640900f456460647fb9e164a7a3f6c11900ca156c0b887c5033d047641b811d116612ec21f47918ac6159428a8e3c8edb150c2b1464180d6038c1e3809906f2365c5bc41198eda19040cb80fb1832310c23380b70f221fb434a88d10af231349408c291196046428c817a8fdb1dcc05b8467064a2f5c39c8f950cd229e42e788b7115a146441d88d102ee12fc2b24791816e119c0cb80fb1832155c2ad8c610a86342c2b1832511ba2f5c40b81170e722484299826501ce017c0358c290a1e13a417991768edb19040cb80fb18c630646218743865219c6233866d8d2a23440f1464180c603ec54f4063824a01942ad8171033e1f142ad8171024a067c03287bf00c518663698d6c8bf33c2c68a45b389d6474a28ec4eb1f3d106e20d86188a3713b468643c18a1e34a21d5c6bd0b65010e28d8042875313f443d43a589f245ea1bec1090781))) (q (ReplayFast.packedGroup 6 0x114c0d98225092a02a4056820c844b06642858143022a47d45da803b1af106ce0d68f1321063c6415382050b1a0a22051c557033202146b4809f0f5a0224806850b0286044c3d9811521461f1c3e191e1044a028c30392b3090a06ca112c0a9090233ec0d9c0cb04b5028e0cc91e1201a021428590a30286045404f81130aae35a43d680890f8e1ef43e181250146125406591f5176a00ec12b40a3890a18b40518665044a022a0b1c5df1cdd028e0ef81c719f6161c01280a705122e4420f409f8f96027c18d8b79010a066404f85571ad201140b1850b0286045480687c70f8647840518607256622f42028258814702140cc809f0aae35a402291e10a16058c0a18113022a06cc24080a30832032c1cf853c836702140cc8141013e0a2c14b85571ad201148f0850b0f7a1f1c11281630286044c08a90a3201a1f0c092840504b2097404380cb19f61214012841f1eee06cc4578ddd03ce3ae20d9c1b30bda17bc1928be8883f392475d8f0d10b63ba2202c5570f560224202853c83673bf4780869f1dfd027e0cc80850a1635548c990a3201a1f1c3de87c323c205a429d87b7013e47ec01d8039015206cc1f58d448367420c2e882a723aa180204fc199010a464c0b4853b0f6e05642858143022a40343e387c323c2155c6a48395013e1ba415381a9046616045da8fb70722351204fc199028239bc73a8dad0536079c729408d9f4a027a042c199010a05a40ac8157033202140b791e1083e01c40d98ef5201a121445e806f0f96142c6998535015e023436b90191cd60c9405b8bce8daf35240aa85350aae34bc3108cdb1cca39ac09c82b31e3a397a310c15512ee25d47b940858332478420f8071036622f43e387bd06361994042460f822a24622efc01b1911107e0cc841f0f8605bc8f087c706363afa20fc1990a1600cc6a88077022a014402785571a223c1c27441b3809601dc45e84852456023e04781550195024e0cc91e100960c6c6bb8ce51ae201dc24280ca811b06648f0831b02de07d449b816902ae14ec6b8900d0f7a1f0c3d986210bbe35e410781390b023382045c89b0dad02160cc91e10f861f1c2858eb70aae024c0b3808501160f4c45e80af24ee02340d98d65223a1eb41cfc7ab04b9022e4488c6b00ee02bc09c829700a2106404541b382720a5c045cd2b116902160cc809302ce47843e187c71c9a3bd40d98d5f1c923c340458ee3010a183c20f81a08367024c0cc81670a1647843e187c71dea40342f281b283eb108c1ec8d4b073106ce0d885571a2238ec738808b005a398c1cf8ebf1cbe01bc38081c7027207d2049c1990f861f1c75b85570a763c2c0498e531c7639c40d98e628c431ecc12d92ad19f5024e29d8535201a155c31080930bbe163c12b4f0b8332142c0d482971f6e05142c08f029d6f01c46bb86071d6d177e285819923c2155c2ef87b109d20f4c7ee45df8f6e097c2ef929a9e0f1ec43d7825e84af155c12b8f030f6618721cacf130b163c0a007c50b0332155c49b8cdf001e1ecc30e8f0702860504781839516dd3c1e7f6850b202224dc0cc91e112462ffc7818f06801f3fb4383850b0332337c808893723c2155c007892317fe095c783c42323420512007c1990a16155c8c981430f6e003c12bc111022a06647818d790356095a781c199022a136c802461d835606b412d44258de62c4a112c4250449136e08884da880b187422184049deb066470e4ebf8c123ade5c88e6e9d0717b41768e829cff045c17e900b1fca3d4426991c49cf70444144479189c21e4233fc67f233d04fe09f813709d139e633984690ed2177447b88ad1b42339c262879e832b06540b44e5b88e2158a72ac335031a0da271ec4f521d538be8d2834e9c170bd408b8511053e051c16981b522dd276605889d89c0312043a74dc7832e3d446f68d770142371a6ffc33f215137c60898ded86023802663c7ed11a1085610a800491bf21f466388df1b4212f488f4dc1823e1642675c33919d5361e08a806f1ee1218616e88609adb1c7c175888c9347268c3db48598ffa21626a7c32919c6419269ec92319a5029605280ab004510761b6841c99b741b466d909f1cf120f694184b91f4e109c28091528db316d41ce45ab87ae0e5a0dcc6d901da06e20d9c1a1107a3ec42d540598366071c02c84e89123004c00580768d47004c0058072873f16a41cf883d1f62183c44846398d4618e2371c6dd0dc60a9a69dc357009642a40654d31801607fc7db4d2985ba471a68ac10f02f9343627d8fe69a170cd48f1424f89ca13441274ceb823e032464fc1550311320620384a906f63c546da47ef814e05b228dc7ef0a3531ae0a291a302812fc6211816e96df3fb46a582991f9e43025b3cfed126e16fc282819902822ffc1c34aed867242a2557c9df22c6126a53cc5bf22a5277e286850909352776200845293b3116c69e49d78ce61fb2466c4f524511dee91780e48e031c043bd4191822606448f2488f87f6120c858488b88ce1db2263c4bf098e0f2a413c26b1efd201e2ac888a8ff7132449a47f189ea15923f6c8ad1b4210f23d3c6f31bc11e5e27e82eb0e911e4629d815709b51e1e75b8ebf03aa3aaa3bdce531caa07ac72d418582aa0612380c70103c2077473f47019cde079473342b98e520ae221cc8f7120222b47a785630aca) (q (ReplayFast.packedGroup 6 0x1fb65d188bd0a0e06542ad8d1f0ad633443e787bd16fa2dfc5bc84550fda2f1c00d8af502aa3faa3f6cd1d0fda1c7c3948e529a3b041c05b8329087a05f23f6c7ed10fa19cc13587a5127a22cc8f380b11a3a0d4417582dd1ca72bc48a68b728f4b1e941938b6519cf453457147ed8ce622b46d08e950fda339c05884c50f4a3476191818515c533465c48507117a2df45bc826b0d3a19942b584550c662f1613a8d909747453c5c24ba1800a294a0cacb7b174205540ca4ba18fae22f45d08af315ce1f748a785491a3e2bc45778d1d0f962ba457a920922661da457589390de633425d0c5070fae22f45e28ba30fba453c68f856b17422e7c3e58b9908aa2e9405b9133087a24f44599168978b1f5c2ad87dd229e006c68f87cb178e2f145df8bab1c9b09a473c4e498ce6480a1b0c361099614847824e3b816e118c1d1810722a2343270fc4fb00d2451a707caef15e217ac5724ddd8fa62bba6bcc72324d6043c1b041e19dae07847684d69862612c26afc1091a19351634a880f10492926089818b0302055452481429a8313dc420c109108134ce2c3860491d702dc43dc87b11d534be7e28d28858b13a41628f1c81e700ec079911c820712ac08142a5809a04e403940ed81da0a9240fc0372369040e40f810297f309945fc4d2b820e13f417585eb08f601a483d4ce18e4621a2263c4c71a191eae0aa87aa82b746240ad4cc782aa1882644c77f0429321e1948ce2873335ac1cc483b8332478221ec83b128220dc45980b70ce610f263ec32919c64082633c06709922e4625e813096df01d4019816696cf14140a34b2b998e15e258fd22f10492ab627a845f155a491445688b311a224f42af851721f52ab627a871f0a4614547e54a499aa2059a50bd03906a1282e27786f30e3e421a4c8c325182d1dd63ba9122931f1bcc866498d86f20f1a4c3c3651a3d0c46188927e92ff01d40004975890210aa4b3c26501cd22be2888301028d226e1bf840e91231174958485b8baa180a3d9c77b0ac51ec61bd8fc88f5f01a455647ab83163faa380c113080a08fc85446d7831637c2325c10705d6362a310c1991fd518064648d468bbf3f0c94445bf82aa05a418d816723f2128427f8cf1070e1f8c8fd84230f5a447220fc00f0fc50f564ef844c832b0c4c0ca414989d20f540a44419835e06ac16641b183623ac40ed8ec6836306c40f38ec6880b062c0c0439f8652041c37e43978e3e23321cac0fb00350a5e19f80c90f6e14dc29d845309ca062212ec5470de640020d9c1111bd9058e3258560812711a46a0408b832e39fa007c557033247843e187c70f96003c042900d0366024c08a811101160c140b781690a7609d40b18d77042e12541ca8d3502722ed44f98f1881271f1c3e5800f0a1606648f081b3201a155c0a1827502c60c6c6bb8093092a05bc0b483c107a63cac29a8f1d09d21ec43d7826081171f0c04281991bfe0454045898b131a3c64578408b8f86003c045808503324784806826308aa058c12b834f10fa1a546214257864a2f5a106c19901161ef40024085810a022c00787cb0f8e06643de8dff000a2c3c0d9c19904190216285819923c2156c203801b010a24dc66f8fed16ce16fc5ff8143022625bc5b74085810a058e00787cb0f8e066413a8699063637d429c853b02c6464c6aa87b7047e114a0b1c31b1bea14e40cc8d7723c21214049926d00ed02162ad801b080e003c3e587c703321ef48f08495010a0f0413a8dff1322263c78c4085833247843e187bd0f8e1f2c007808b0ab6006c0d980850e460b7c22a82570147028c04c816284af06648f087c70f96003c2ad801b080e12541e082751bfe26044bf8f18810b101c24a8dff010908960aa8182836737fc0cc87c70f96003c20391e1092a156c00d8199201a259c4b581b282c715143198d470de6243c48b4085810a261c0d940a38a8a13bc31986f31d4247ca04fc1991a95022e007819923c211543e587c70f7a156c806808b013e0c6c1c88ce5181e089405185ed04c6006c4bb8b2b15f206cc319872305c6058c27c8e1e844b25d400d8a0a811740340cc800f0f961f1c3de87c3011608361c882748117285c50c81b30c0e2de463a8c6f1a9631f41bd8c85190e18cc50c8a1706363c640b78f15002a022c2f78f2883670f0478c827482c7319c00d8b1e814731cc00d8b28810b26240028a48801f003c3e58199010a05bc18d8044810b003c3e587c70a1606648f08557010a0f0408a81431aa201441328b7906360e446fa84950a6a14e422987af0c1d027e3e58b78810b1f1c3e5800f0f8609940cc855b16f20c6c6bb83911bea1884042801b04d23212042c26918e501161328b78801f142c0cc91e1010a050c08a8113001e059c0ac80450902027a022c085001e066428581430226059c0ac811523c2155c3e187c7201a428c8c98d69028205bc14b82991fda0114242809f81963bd4044ce0f019a36b2022c607008a00fc1cb857b00b2077a022c60719f6077a007c0850332050416c850b0286044c08287cb0f8e1f0c2ad8557013e0c8c3d6800f03520a5c01c8169072a3c0c0a68581176a3edc1c88045143240244c6404582c63ddc923897a801f155c0cc80851ad2027c3d68089201a142c0a187b3022a355485187c70f7a1f0c8f080a3008a092c0b4800f0a72) (ReplayFast.packedGroup 6 0x19b4194863699c3237440b80e29117276c44580b712e5222e445855b092e006400f80cb13b6119c2c7858913de1ee434d8e390ce6281a445c55b092e006400f80cb13b6119c3d8c5810b1e197c4e989ff12e627bc05b86331c6d06464fb821b032118de3ed89c2832318dc4ff87cd03211a0646e843f910e2fe20c8c9db08ce156c1b9801106ea006424b89ef032210fc4e588d70a1a0f9c1f288fd0bca01cc6f88269203e281a31bc55b13b60dcc0088375003218dc24b89d313de064413c89cb140e14341f38df100e518de31b89db0ab2274c4e1888b11a223546d0905f0d0227842758d43135e3384342850d12aa272c03487b09a8733d4676c7c1140d1a061b986c88c6f274c2a18331119e26bc902895484f3150413c421b843627da159cbd5149a243450a421b8ab6276c1b983770946007c2c0801908ce3ba44f78191139610fc46888d51f1222b47e182b312aa18dc0658973016e04740838d8f1d6e3c1450389c3033e053428c855704d614f43d98e1d013210bc10d816a8c6f14346708d41135d0ace4ed8ee913de06444e58467087e234428685930b12008400f801919da281c6f88681019625cc14489af038e02dc6a1805b0c6e0acc70d4ced915a3e246c7887b1cd625ca4bfc6730e521e7a21fc3730af22784920876d13fd06462ad89ef13b60ef424c897f12aa064446891c283230e8c23388ad032210fc92286731d6e145450389c31d8e3b8a0c8cda1115a144405880b712e637c46708191140e26bc67689c292ff0ef4233801100320494034897e9dd3365c4cd4ec79116234405b88ff0232041466e8a069117119c1b9888b1d8d3b8e6f889729d8f15e44ff8ebfa482278275bc6730f8a281a676c32719d93ac62f7904492cf019c4b3411d820e02dc233811d21553a8617e83109d2b0cbc0454e7f8fae17fa5c9c559022642a419f8b929ce30dcc00883750032141c2488e709ceb261400d8a2c9ce7047c64f4e7180e60f9a735c323215139962808cde9cc713fc66f4d9786e60ddc0568d969cbf13ac7b74e53896e28da70fc14d1ac1383e2ac84a302aa1f3c3e185fe9be3044c66e4ddd896e28e26c5c37306ee10a26bec2e7208534760568c989a2f0bac38f8d4699ff1e04207498f89ea263a673c31306e6164c17e893703c533863988559023e35ba663c5330a5a13a25dfc4f320d12ea60338aa297471dec2af4b71820e387a595c64f24a91ae611486b903bd1b7636e8d170e312bce08482e5241e3f149104a7da02612f486144c188ca19cc595417f971205fc260818f198e06543eb8b790f7a1f4c3e78a7c95c304245704a7d94de29f44348aef178a2e1253ecaef14fa2efc5e3810904d60c9c5b44aef85ba0b7c53e48698e521c8c5e344c182fe2e8c5c484c116f2063c3e78b73032a1f4c3de8b7116ee1c7c4348cc714d921a61758bc489831f5c5c4417f82fe066c571817f17462e240cc84c116ca21a43e98a7a90d32de44348aef0fa61ef45e14aef8e460c940878d7c90d31f3c57944c196f21a74577886914da130432587bd16ed21a65bc87bd10d12e66670888090d30b7c3918325021e09ac26f8d8b110221a45404b6b85ce2da61a8902f1a192bbe3e78b8695c301a427d82dd0bbf177c0984a7584d60c9c43d9020904f0b940848723064e487a0bfcb89174633fc285856b08aa1f4c3eb8b790f7a1f3c2ad817f15c22f545bb8b7314ea006c5b5848116d105fe3e987d716f21ef40ca83bd0f9e05fc5788af515de383c27c82df064e209a0bfc50b0ad61f4c3eb8b790f7a1f3c0ca8ce7170e043c2a8855b09f21c8c68e8b99178612045d483a3016e05fa68ec72305be09ac7f08f7b09bd33fe5c48ba314de06541de87cf00d234745788ae119fe1f4c7074d1d8f9e06543eb87d30f7a2de468e8a7f17aa34ac5b94a7f820e3fbc16e8a7e9a3b2f1c5bb8a8112562f0a673c32506522dda5d1cb8917461ef45c54ba397462e22668c3a308c219cc9069110978b01a42f5847b1fc2247448f8f790426131a5d1d00d14de1f5c5bc8ba30fa62f125f6c01b16f92f163e78b85170e2f06135864a9747339c5d0c18f15c52e7e0e58ef097332efc00d8b9e8eeb1c143ba4af38fa62efa574c05f22c52b9e1928bf88e133fb4282818b02aa44fc38448ef990e23ba53fc8231a1927661938fef05ba40824a6c46914e91c463888d0e90f73684456867308d22fb23f6c33301150d5605b867304d211a443d4195832a003c5c5819516f60d545bc8d1f247222f44ec8a7f129a1fb45df8df115dd25365bc8d1f2472003c4a687e31be22ba4579826b1cf129fe5bc8b9f17322b9c1358673022642a40c0823f04aa39ca4ecc83b08aa2e1453a8b7e86ab22f42ad87dd06aa27645be801b170d276645e89d90fae347c0078af515ce2ba47268af294eb0ca40bd49d98ab61f7491c8bbf173e006c4678aee929b347c3e78b8b170e2b8c5bf81132152060419189d89297044c20247ed96f622f40ca87ed229e156c5cf8bc10036331c6ee47ed8e7e1dfc3d2d239083d05ee339843d016e05ea2dfc47504d62f120cacb7b032a2e8c3f6894b129a22f4539869d0a0e2de42a98d1f0ad629d422a826b0f4a29fc73c8a810f8629f45d0822514da0b7c39180a30b7e29da3d2c56b08aa29cc2ad87cf0f7a29f4540801b0e3e19cc3d291411279)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc2e087649cff114c0234e7781564402738cbb9099209ea734c649040208aa732c72d0f6d397e211822e9c930d947344861864e13dc1a68e4910c1206627b890d05ba38dc084893b127e3f0c7a788190261392628b91a49baf33e46eb903c8e9b09ac3a64e3984d640aa118c11705f608c271bc90d05ba419a70ecfad0969386e27d806d1d61064e28581930226050a707c46b246934ce39188cc8aff15fc6994df18bae3e726e9c25104b12b661ba83770896011a463cad9162915162a288c69b9b3bcc54946e7820e4232128c68b008e0942143c5950e6a008c14386e682bb46240ae441388da0dec2094d8f8e620b526c2c26301be034c603457b8af6442a6b7c145022234d243ac47d10ea3cca3bdc47d0ef63cca6b4c47d0d6d352614f8d3502d200546a44d4d85fa01e26a1c5370f6a114a69ec65d11c90ade2b585090fc503b607681db056d33b6089818b02853386670857899cf3cc408390d28d6344ac81886b099a3151c3b482eb0e3e1bcc83b8d4695df0d3c43e888514fb36847a78a7c91832304862425784ae2c62108c21115de2dca666c11f0672462a65cce77026131fe27d905f1f8644ec1e34b9f86ca0e1a5c9c2850dcd2d4e65c91d709d613c45684b47835606b412c46c18d821e0a58fc00d00ed0c2e1858664808b0d0c58f82ab05b6003c3ec804504ea0d0c36b83010bf20d047754b238dae2b8a58fcb65033218ea2d4cb23218506862d48f9703412b3e154879522e116ae2da85aa87b30f64873461b84961eda108c2eb15de29b2102c61b042216f47db800b04090ab61568fbb05612ab6365865e93b700dc951499d877a01e2120c24108a523ce87f87e691bf14d40b648c789da3fea458c11911a1222e2aa84d7089214f2406c46f1bf115be1a8856f0f45200e638837b18fd0076009801d003e021c10347ff8de6200a3f6c0b1193d1ec619488de8f5313ec791443b8a8e10ea3c3c4ff1a791cf687a8f2e8cff150472f42f7803e0bda312c2fd1ad11376200867e849f065c12740058efe0012111c22309b9025604a862486e3333402340b98cea02e2021c371008519b63ed88f28c6f13e4872461d8c3a231a2ffc10924dd071620c81c4847b0c7411e445f88d2363a21dc4ef203501ee27b807a8853128c2ff42f7803a26720f6c3210ffd07ae1948d4c83d32c7c46541e1832e0bdc1b441dd84d6325c1a88519110a3d3c84241c183820b520ebc1d703ba3d540f581e91ba507760eb8dcd1da207b476b41d783ae07740e981d51bd507760eb8dd903b63bc20ebc1d103b2075c6f141c983ba07243c381d103b23aea0eec42903c207740f28ed288533aac75481eb1d6507260e481cf173d0eee9118acf08ea2ad214bc42d09320e342174215877a0eea106cb4716aa1bcc5a941918afe420207ec699052d021619f869901920a5c3d489a2808f011c0c88085042a08343eb80fc841b0644042820d042a1cfc214819b0fc110a60428191008e08543ef80fc842b08345038085008e276c10a87d70faa279c4f78673088108560c88047010a083410a89af140e27fc21487df13ce38f419182f10622266a214c20d0b1e281c0c8873f13b616244f787e10d3619cc73189ff0e7e164c2c089e10e321bcc7534215940e0ddc2c78593094648544f385530fae27fc3be8fc1029a14f2106c9db032202143e587bf0f9208344aa89e713de119427a89ff0a86157c46a88c9042a2784379880c842b276c0c88047010a1f2c3df820d12aa279c08389ff0a86337c28088ff1395083639f859300421fb41448ce681fb03f44f340859386011c0b8819113b6007c00c80cb010a279c233866d08820ca41928669140e26bc7ca8773042902164e18171010a25541758e3b139639c44f7894d08d2281c3de80050ad210a43d840858a16156c00d8199041a274c50381a7129a27ba023c191010a255402389e712e605540c788070ece10ec4e182eb08be1dcc0c189ff1cc626bc4f087230a8e1bcc6a39161122d117e4b9804713ce201c0c781550ab2128c6ab85fe887725cc02389e702aa156425187cb1cfd02164b980470322279c042858903221cfc08985590a1635bc2c9873d02aa044c0c9914882c722c449d8cd0808f25cc02388cf0322058c4aa89cb0662486c4d744058e4604244624163832225548f789ff1cca2784198895f135d011e4b9819113b6270c0238955080a06444ed806705d613d41b9837702c6145c2a0853f0a86274c4f089ff1f4210ec44c86e913de3924503416382aa0bac27a837306ee15840b188d111a623546d088a511923f0c15d81f913c213247468d47095627fc18f889902da281c40380990ece361489389d3087627ba202c9c312aa0bac4e5845f246a23547e1905f11920e8c27a80691e460f1c0958e8d0956440c4f0404792e6270c0c884f513b60dcc0898155126e42a40c5840513c20c8c058853f0c6e272c91b8aad11aa281c4648899030627fc02389ae8c6f25cc287818b03221cfc8a68b92832318dc0c889728c6f222c31b89f719da1f0c503442986e60ddc2c78581085210ac330c0ad0cc133b6676863713ee1f644f74ced929a276a0bdc46902f510f6234843c832306444f38e0f13ed29d616e8a74911727dc31b87dd138518de0c889e6843748d464388d08323086c4fb89db0322222c676846712e6) (ReplayFast.packedGroup 6 0x9fc70083db050e2cc42378b38850f0a1c17cc2e705f10f6e64e846f19590be60838329069e22047e1895c850f2aa42378ab884ff000413f89931686118c598427f993a118c65a42398302063c41d82630ab60c14174835304de000443e88811b4223247e182391c0209fc7ec904d15c909fe00d8dc918762b3455d4239860a0ba41a9888120be20ec11c8ac31ede2d1211cc2e906a622047e1905f155608e4562902d156508860c0818f02ca20ec56c83051eba0fa41f683b1076609fc131826f00022cb45a18a6713162d7c5b0845d05ce0be459c8353160a0e341c48221085a0ff443f8b4b07fe0a1c423854707b52cb65e3899386520d3c4408fc3153e0b9c083895d9722366213fc3ed07620fa47ae818102c2063c0b2883b15b2098c2ad830505d20d4c44088c91f8600044ae8ac3168a29ac4c9845d03f21fe459e8e8d1612088413f83fc958723241748a571ef22c4c68b8b1a92bb0ba41a988811f86006c5558c3b071a08e421683ff076213944ae83fd0df60a1407a4aab85d20d4c43e8da110622b341948d4f158610dc6c14239820e07e20c0c83b229e08e42b584d503022aac13780011b7a368c21b8baa955700046de8db91b4610dc2f88c91155620c459642399a2611420d8cc6f08de31d2099c6d30da209bc0d88f9907d220ec09941b184de1b4c36881b1047205947028e35019a385a702c0d501b6383211cc83b229e04ca0d8ce050fbe079c36986d10f8e06c411c8ec31c223b540f38e589c231b4c713914f02ca3842702c7df03ce076c36987c71c0a035471182391c4a386476ac83b031e3ea2702c0d5229e059406d8e049c2303347084ec184de3af63ef8b789d5b02847b991fc8ca3194488e4c9588c63252709c1550681320e1ba83771e552c860098eec8b8705bc0b68155033d036606c85c292330ef424d404d809a24621c1c06b18e1079601a838307c6126403b882b164107662c983771de2320a0e5c1e503b23c440e58ec083b307940ec81cf1d79079676c8ead03ca3b526edc4ff1c39170e6ed8e12807b170c01e4fe7a18e060273fd0c70311382601a92b485a7241c1694da7822a183c457463d8122032e0658e7f0c7900f601e84b70739367e9458f0e81b303646cf80cf1b4d036606980d91c1139fe02980ca811b06fc04642a5809e00cc1524dcb877a1252641c3751cfd0e6e1de839a8d7f057c29e438387c60e0a1f0c3bd00ed0e0e35f8382858b372c90e42a5854a01dc1e983e10589215e0198856811b4964011402b80560232415c04b00ed0e0e2e8882a811b02341c14153827605ba040c08102a516ee2dd915297c32aa452d49e393c6320c1958be09fc300cc1ab4f179e2e31627eec15501093726083801b05d6372461d4aa995522ac27ecca5d08de296a7e6c29505a52a9e7e68b14954b2a9400d8aa69f9b30cc00d8c549f930cac0bd4fc796660dec5a64b4f84d60bac1a98881113f23247e1889e966b2cd45a74fbb8a9231b27d4cfa91f6301ac5864fa99f4a4564194806d15453e960338a909f3f3e7c61d4fa1962e317c1948c169f3f0ca46074ab5956a298c00d8ad0966b2cd45b04f9d982630643798c1a83831cec0e049058656241222dc67308b5058e0b185eb21213e6e5e284c924991bfe37f8c109ee31da46314b63890e3dc49314187866a342c0648186966b2d8c5ae8b3d08b22cd27cbc7bb17093e3e2f28d7e8517047c19e873905153e2e39182df0e951e5630286d4863b0c743ca92a9117d376e6ed80cd1c5919f632a867c9f0f1dcc6bd4f8385be375a7bfc6e90e8d3dbe8168b3499d3118485b428b8516189a43dc32310f520de7b78836973304245cc41e988f207a23f7cad919d108c63988230803b0c6c3f7400b801600725ddc37517750bde00982f689bb141460240bb890e137205cc0bb01710526287814899030ef4640463788f618da0fac03703e9136e27084da90372b6440d440589fa10120d8c05f03612dc62318b709ef71cec7b84f7989fa232468d8ba69eeb01a423180009ee3138c39a91169edf22cc22b40938bda024a7b4c2931a1d332e38b8cca85330a646874f658aaa1cec870445787e6115a5ddc5810b262eea7abc37506ee39fa7aac3d100ed36be0338dae9e970b740eec32503b93cf62398cbe88af115c8744f3b86763e5420c8ef09c6f0c9c71b4f3988f63f62797c06705ce04c26f4cde911e9199e39882f50ec916e625085b90ccd3cae22680469dd718cc7754f2985ea056a791c53b24b93c6e1948b189e2f0c9c5e94bbb84a20ddc5dd804697d711cc2338bea85a317f428685cc850311f4074410b8216414a0adc33905a20b5414081bf02b53c3618e8f8290c30b744304f0b9dfa0ff6218842d07160ff2783c48121693c0e85d86b69e030b9c1014eff8bde0f3277ec65b24bd3bd6240908a85170a2c16b46278e720cf43134e479c8e1eda425c84b20253bc634c80471ed13bae23886b29dc701a423180e69daf0c9c5704ed39f2a391e3b987ea9c3715a4723445b88b6479a44fc5ed177213246bf45719c3601b42b8889e9da31ba485d4ec7898a451275dc73505a13ade40980e89c0701a47014eb38bda312a758d107092d23ae33988ea9d570cd49294dd789ea375a754c2e706a51d363a690849d4f14dc215427b8e3e09ea055c0ab24ad15de2bb91cc8b83)) (q (ReplayFast.packedGroup 6 0x1cb4044830515c62e145c0899b09d63cfc46a88dd20be221c1358e2f06a60c8c19282d916ca0a4c1738a6f0a22402c08b87650812059416a85e50bf6175c02f923b16f6180c5df81e90b622dfc05888e5221d01560c987c106362e2402a81930dae12dc18d85bf060a29ec5d8924f0a9901562df8193063612dc36b87210516055419e811f03120154112816505ea106492c85430e5a022418280fd04a602f402387b700461d9c29b882f1e7e234c46e8847110e1e246be8629052e29ca417cf0114ed1c865c2830516ca1c8416e8a6e8e43150c10141938e42064a3fbc54310950a4e17a833b08321c3c149882f0fed17ee17a833b083217ec4ea87f785ea3cec3a0c70322451c863a0872110cd1d063688867067e42a494788dd110e16fc182831b0a9a29ba390c5bf0da232241ed46d18112423a31bc49d0a8e2252304c33d1ce517e623d80691192417c7e191030c6d164600d8a9e8a9b099475443fd89f202dc6bc43e991f633a21edc31b15c50c2e03484fb05d60c2a0f5c5f903d50d861d184630a9a13f408380b71c762dc4884874106c10c2e23d9043178a17ac763888085f344e488642d380a21aba14cc54707d1097623488ea811302242df41619ab649a4169408f91822b6a044c161011e0c6c04487c30c1205fa0b0c31b02c202243e18305169e2e1a0b0c31b011e2e12044c31b01122e2a047c08906361f1c5c54089863e1e6c044808f02c1069e0ff8d5c82c30c4c3f1831b00890226044808f05f2069c18d83130f361f8c52983290a120c143688a9d1566482c240816502c20c2a0d3c3130f36023c3f1831b05f214240448305053215ac57181a70902097214cc08f06360be404483050ad205940b08ae3034e0c2c12ecb850e4218cc5be41a795d62e12047c08f07b50226044818f002e0ef418d8194811f09740cc850b14921cfc3cd8313060a0c7c18d900d0fc61e942fc81a71a9605fc002808e84bb0c7c12e83130f361cfc3f18a49060a0c6c562817f000a0ff212ec79b0aa60584214856714920224182831b02fe0974491830514920c6c12e8d0f0dd23da414c87690e3e1e6c0448591111a1fdc2a4807904164a522c8c3230bf20b3420c86a3011909763b48acd04ba1642566c32907f9292639f879b1491005e0aa801700322dba524c155031e0c4c0448553063e1f8c214914f002e142c524401782aa2dbc5908009002e012c7f34ac5870e02242488078957b13fc7ef462388d2188a52cc6991dba112a47dd19911f523b6535801b157920be86a82cc8b7f0c4c65b41eb983a07ac2df40898626022465b47638a9a20ba331c7231a8d05768f8815c8b7f23b457c418385ce36ba044c2f9011216fc56681830ad2159c33183430efe107c938466382c2059418d877f060a3ce45c382eb208621f44408f89115a23240c78ae316f60e54083876316fa0c2c5628b7e83070be404485bf0636060c304c3430efe107c5374211953e001452b41838cc6055417c877f068602242df87e303062b3420f831b060a065410883bd2086182444085eb1f86357c5b9466385f216fc18d861595c600145c345bf86360be43bf80890f8616fc5668ae50ad206640b2818f02c20c2c5828aeb188e11a403380008617154c1fd8ef50616185452c866295cb0c6c572915d24e12b965728194960b1b445404aeb95c620e64a68b7e8e431da41358329020e20e439085191f6916fe18d82f901122b343bf866516fa18cc1a185be95cb0d0c135806915af09d46d64acd81120c6c5c24ac588d244ba304c47b0c112b0e614820b18992a963198aa49317262c56b4a738c6629ca55dc6331f752ace5598a94955718cc555834e95671c843198aab90fe211c7dd4aa988d21a524ebc46913ad2a960348dba94b3135c85a460980d236dc3048db8932723ec35b498b94ca006c55b495d96b6006c65448c19576006c5344763874213147c783ec8da3295c54e894d152d0e3e1c78b628d8b1aec56c408986363af404483db8fb2064e18d8b8682cf02dc62140898112064c3e3816704730c6c5c5416785f202240aa83db229e0c1418d8239091e059c3628cd117011b161748a770e3e373421d4239870e08e4191825d0ed216466b68a7682cf18b40b343ff9faa2f62099cff50f2d02261ed914f0f8e1f4c182831b011220ec285900b091e17e46a58b89000a2bac12e8af4811f0974575408987b61f1c18d817f000a2bd41ed830502660c6c0bf8005229e0ff41c3848f0912334c316800902ce023c1328fb1011236921feca5719a22c4a1f4c54918610f6e2b4883b031e0c6c1ed40dd81ae03746cd43db85f21f1c1ed8b8b060a1da43b18d6c87b72a041828a530652099446042f9863605fa06dc0db1c0d0a1e5528a5882673b0409986d30f8e1f643e9828705f208fc11c42f9907602c4131826f178e0c1417c8769060a0f6c173830507b60d4c4408fc31e36319c44643db94ce0ca41a7887d1f123684261817c85f32d7c56d806705f10a1e3e987c704c61b4c099826f047e08e45c4828715ea1f4c3e382630da604cc137823f047220ec5c48287060a2a045d48180850f0c143b188c084ff346c5894239831e164426a856a8443151c864418189fa0bac0838cb882671b4c36886cd0d8a1f1c3ec87d302663b040c0856710760604000818f04c6156c18282210472) (q (ReplayFast.packedGroup 6 0xbc463280a317b248543ef8c56933f1f2405143c19f9e0f02425c0a305e20bf416c884a91f32a7c07d8a569097212c47c87c9133e1f7c62a499f933e1f7c58a499f89fa1f7c4c3cbd318b2446c42048f98fbe2a6a425c5430dc613dc80988d51f86019c6a08b2d15ed1b8e54f8a57150648543e48aa281470bfc05143d7820e0eea051d20105e2028a1ddc4f700ce422479943919e662eac46a84c91f250d6e2a18add15c90b1e5818c3481470d6c5eb835b05fa476405187cb153e0b6462d8b1918c60cac7f7817b1046310c68689871851028e1ad8c6105fa0d6c54f91d901460b642548c5518b613dc23e90130f52234c5618c29114a211c61b82bb058e3eaa1b1c6e91a4d0d6e05182fd062a0d6c5ea83bb033613fc5cf8363150633c480885ed04d2019c0b7839122a60f5c3718de287770d6c5ea82fd062a0eec4258b01160e3ccc2a18b7290970c5417e835b17aa0eec083884b21fa300a425c31505fa0d6c5ea83bb020e2f4c2a1847d133d0eee16c8a8d150e13d467c88d511ae232447e85ed04d223e46b4878110950d6e051835b03362e7c22a83bb136a245e6788d0f07220de43748b1b1e86245c42388a5162e349c58749b58336156c00d872307222f1a1ddc2fd14ae066c2ad82fd00360e4454a435b86b60eec4da8ac916a126d61dd835b10ef21dc62943bb86b60eec4da42979e6624ac46a8297166526d64da8b7116b526d64da88d51e6526d627e89b487770d0c07d82d907220eec5b188778e463a0a1ddc7230a8648945818bc686b70bf416c835b14c62994534847d0bda2b4a1adc2fd06860d6c1c880fb15350d6e55a83bb09ea21dc55040a381460d6c630474b833622f468f8b390f962d0c73c8b6086b7028c62d82fd01461d2c62a831506b631340cd8bbf1a9a3bbc6148c81186d2efe0cd8d1f0f96310c6318e4d186d0d6e051874b17763152051c0a315ee028c3a582fd00360d6c00d8bbf18062eec5fa4bbf80362f545df836586ca0e425dfc10718622a1637983a886b70d941c88a8481471d2c17e872305b20d6c58a8b1716362c4c0cd8391161e11d4051435b8e46006c5df8bdd17be019c1ad4bdf9d0631725eece8318952f1e7418c34977f2a6c54a8bbb83360e423a5c2fd0e96283c2ad8b5317631584433c8d51f86219a3a5c2fd05b2156c5a9874b15062f448dc8af68e971c8c5d8901311aa23246a38eb30e950f061e08f7297632eac62e4acd88e62b325d5c4f50bda416c67c4b739f8a39c25b8cd411f8a4a3a56ecfc520252b4e2a18d3291db23b456e4ad18842397a563cad115a62b1c5058ad496df11cc9574b63a40e32a25afc06701c51bae3758ada8c034a3c07d88d50c022bfa43bc543237e21da55bc0fb1a8e298243bcbdd16062ada400c71f09ee1da42a1812d0de60b3c21d83071a0e3f4c306840b0b4e200443b42cf8e3e1da437982cf1a8d2d3e0338b2c96972c2400d8bf6968b36c46df87811b75075674f8e6103aa39b2596c4f7020e42248fb4b2589ee041c65391f696431f245ea4b1f94ae2c6458b827b16392c1617882a295f3070404b4aef85163352575c56111a22c647f78bd686bf08bc11581b706bd2b9658b8e7116312b3e00a8b1e959b11f459b4ac5a3061582559c6e90f022f7c3b2479d80d61e72489c269122529f6595828b036e06d412885990b6208046e9822b037e3fda0ecc58103b129ee0a08a77806a0aa2539c36f0b610dfe1bf86f50a3929263ba828b0cba39a4055822f045606dc0ff8599120e07024eac6f7220924c638782a891f701ac77f46b18c661ac23a9c8fb028102ae14580aa854306bc0d482a08ba71d4c6b34055851201520aec33502b9052630381910ba6052247dc1450a1e01dc00680350e3923ae0d785830352165438c82a09183019c1348874912b017c43a488d86060a8a42fc2831d7503b642f80ec90cf2a7c6a08bd690a335045ed484b86c63922417c6691dd5206637482a88f6313b44284721864e206238ec28b1a691b8e5ff83d88da30a2c7d9466d851639da30ec28b0dc517fe0448df4854f0a2c15342a385160a8a154c28b05510a8614582a08b77109c2dd45fb8b2e2eea258c28b0961056e6ad815a8ae313ec2b845bfa01635ba18dc31b1c1516c67ab861c8b3b0a2c860454d851617fa14fc28b053d0ab61458ace83c70d14156405580aa078a1edc28b0b390d4e1459170869f01547c0431f81121c72189c0c9008e462214bc5011fbd0a2e18f8054847331fc46a422586520a2a021c043081d07c6194822480ab015443341878d16061a02ac0550da1064e6448c6280ab064c18281f100aa0f6c194826515dd07c611c805503e20d3c18982970ed20c1425b8c1309d63cfc6d587f711a623545e486e9108e417c1a9434f86262c2a11cc5bf24e20c1402a83db0a861ec42a6405580aa08e41a7831b0dae42a41918e3d170d0d3e2df927109ee404c46e8887069d0d4e27585110602150c04483050e62199c33685e50d7a1b3c606847900d60f3482283cb06f630441d090b5181d0d3e182854c852f015404487e48527249c53e893085170d3c112c87d0f623e246d085190a2e2c920f8c05501120c4c3f341e9896e2a7a0c9c05504710596176902680ab015436840fd8dae2a6a036c5ef00da07c202ac1930f820c6c5c48055032616fc2a184b70636) (ReplayFast.packedGroup 6 0x9c0cd824f02ba0cdc2858c6a866f028c0cd8d1f1b0e011c0ae87df03360c542ff815719910c462ff84b11ee5093e5dd802683ab02b40b74127815a3d42013c255049e2f641278bd3049e009c09387db066e2bdc5ea84f72026235c47e88d1115a3e241a1845f135a26a45e784b717a212741888bcd03aa2f545e686330ed2150c2a588c104d2331405881750bba2f2c29486690d5a0fc47584311862a028c0568063062205ac1b1c3231c3d0cde54189ab135e371a093c24f024e2f6a195c0f901ee1fd20eac7690a8613dc2b088d3108e22944688f891ac21a3c292814f02a202d40ea424f849e315c12a832b049e049c01384b7162a312427889868657095401387db049e009c1958337130626146e38a62866f009c093824f066e0d8c1e0c19715350d8e3b48fd11272211c54d84b70532028c31281b31b8e164c51f8a2d051218cc49282a2866f2b545238a451b8d0cae0568f511535093e12a832b049e2c6a195c24f004e095419584f7066b404c46a8fc31a810cae52b862512e6371a14bc3c102d1093e093824f052e24446324297849e049c2a1891123ee23547e18850849f049c0138297096e2a847a8824f015a0b1a14bc0270fb6009c2a1826d024e0a5c4cf824f832e05741278f511bda18940d98ea1014204540118377008e473c22a8cbf140d0a5e2a1831501460d0c056806522520da40a6853906463f0485683a71f122344465856308aa11f42158cc10712326a106c8190a89075629f84710c661e242078307070244f2093c7c5004d01ee05686bd244d009e0138c55004e3184013807b03aa13dc433901280f7075454f802784aa009c5e98027041a028c03d812716ae2d5446381b9936a4312093c07b004e08342e5407b866a009e27a820d024e009c03d81b916122c1c38f901311aa0bb446484f50e921ba47d584b915f63ec41bc847918fd06e6013807b041a0c5407d88010646283c2cd8c0a80f708340ea8315014629545478a8d01f638f419183d6804f083409384a9052e009c5b8921b166614041058fdf24322cea013c10905ca1c8c18a80a301f61f8413983690646246c497807b0ff2247c435802711263d0c15a81690b3e05346b081b8852f075410686e30fc1083609381d5041a0a5c5808a870146006c5f7820b17ce01a41b08bfb00f2223c17685f110950a5e0ea8127041a2a6c17287230f922a9c629820b178a3092106c127041a0a5c19b8b07164213d480988d3108e229446a847d0bf22bec15d820b1f560de41b18afc852f08340ea831506562952106c127041a0cdc14b87c909ea404c8af88d4852f0a5c3e48b5a866f0c54195c0fb014609b47fe420d83aa0c54051826d066e23e41b44127824e31541068255862a028c12a420d824e2f4c093859d03aa0cac10685cb8146231c2a68b9d18b10cae5318ad506560b8c563459d824e31542ce812717a6172c093820d0f9221da106c20d24e5172e093833583aa2a6a093c0a3024e0c5412ac26d1ca9049e09382550669127e5758c08824f0954093818d062a028c75587e0824f09542a581d516a60d0c375875301f62ad45848b0715fe25a44b2871f1fc61da42a190130c0212744c78cf70de604b446888d3024e078c6d088c5108e127c8898783060e172c2d3860d23592ad608482e5156a46dc5a64ab5a0fa404a3a9c2550dd607545a9831501461d4c3f0827306d20c8c5078c0b0b362c1a507c3231c7a2f6a3a9c0a310020c8c2a6883511aa4a3c2b08f3f0a3241ac5a646eb83aa2a0c12a81d5237a2d4c18a86eb0a86158446a88c90ea620041718ab69003028c1eb4753864638f455146eb8dd629a235ec6552319095612a859d831a200212ac1d504aa2d4c5078bb084ab075440080fb04aa2c1c5348b4d02120b948db425583aa2d4c80988d51f8609548148b210a8639c212ac80103aa2d4c80988d5119203ec52a91df14c107560cb815d1ea2189405681d518f216720eac26d156a065c05183150fc22bbc7a880a1015a3f94312815d04aa2a9c0ea833484ab252c089804b0ea507565698255158601dc567871d041e4ab436186bd0d162fac0ea4ad3809e33ec088875295871c8c27a82c70646095403b8acf0e3a083c95686690d861af43458ac316de36a46324ac3958611cc0ea4ac38e460b1c61882e30de6282c7be8467194909566b18d6501de143c561814501960954088848710352b0e2878d870b7e0514107811104b6008c3458046956b065c40046c18c661b0490e49b58a9a24ea489c5cb0995216e6a8825e9097181c6f5480181460cdc18846fd81460a3235cc47b1225174e2e9885a87af49941b44365814649fa0c2c71f0de63d2486240a3830a47bc05142ff8a823df20c2c1850faa028a163c5410a7e30c20c2c2ff01461f5c1638b15030a0d9416382fd05b20d0c58c8391072f2c0c59b439188fa17b41c88a5d14d615041cb42c781461f5c1b2818505fa0b641a18aa7058e316c1eb8a9e858f0b1c5d584c90e3e0eec55144bb815a3d4a19acc4d18c613ac29f8aea830b1efc051415d862a029c92440a3814612ec0c688cf1aee063413983150bf60cd40ae8185035606a40d68b4706ae1ae234acb1514ae2c6458e8801162512ee17f884a88bb041c22e86950dfa208c25d8130933f150c5518a831e7a2a52425c84b18c2212c58d884b133e)))) (q (q (ReplayFast.packedGroup 6 0x238c0e842498e4e244c89541d193de10643988855253207441b784971882360477288ff0c7a143461341d19c5a38c471585b103a20924714429d88e61e3c41f851d060e03e420688710fea0184670429993de27b44f4876901460cbc20c826d09ee49641a180b1016e078c6208871060e1fdc3748f850b621a4434b827282eb07142a1809b0ed2028c013832f0832059c3ed91f711ae23f4469884711a222b47c4808b02ba496425b873108fa117c0ba89e1186230f43198abb0f061ba47c2836f0322100c0eac08d053905d62a18769065e09b48fb88d711fa234c4239259014605d431987830dd23e1446080b10b6219a413485dc82eb150c8fb832f04da234c423834313a227340ba81d518d905d62a189cd13a21da48fb88d3108e275446888ad1f12117c18a83430c560a64460854323ee23440ba81e319c623a44388639060e3bda14cc54323ee23447c488d3020e15440bb86370166078c1fc409b804e059c3ed81c50116057425b82ab0686026a139c0a305522c140db909683c702cc05a85430656019c592409b8a8647dc46988a518a228145008c3b18be11cc31981e30a4e0abc6c68ce7065a026c04e80b5019a21e43fa80f71649078e5008a050a8647dc46988470f1207561838873000d07160458167004e496425b87310a86154402a82ab062a028c1a1826d065e0a343ed81e108320194911876d11a2234c46b8f89115a368442388fd15461da454c8a9d12aa2a5422f863315762a5c3c183070dd221c47c2886d06de16c417781910cd2110c1f887a31c6605d431b415d862a0d0c0e2836302b9001e03388c1164a02d405980f901ee001a0e2c065225106468838669156613441ea4185815608ac2d881ff04920a720b3c08b00aa009c18a80a302ce09b4197815d0fc230dc23984190a863dc48fb88dd102e234c423812513ee019c0c28191055224241174191883249640da81b7032202347048d3100fa1b2c1154191836e06d420c82cd050629f46e9858503fe07120c2c06713ee026405380a116be3e8c04680b12496310a0b3c055004e0c540518127153d022e3e287c900aa316c01380550666022c0ae83150f921ce423e854323ee235c47e88dd102e019c13488c10c4603a40588099221e0694650882f0f6d057618a806306c9022e013833300aa022c54f4127832e0a3202ac12718ae015407d8127004e0cc458d4127804e049c0ae83310e7e2a9a096c2ed1d1a2ee2093c16700aa065c0ae812701f613d480988d51192150c39f802706620d0c58e8b0f163e1a7409686f10dd22e3a096c4f5202623446d08b1d222638f438f876912e225b446a88c911a6211c7b68f4f0a861cfc58986950de60dfc4c7812d0f061d140f183070c5e171c36d91ac82cf009c02a819701f6059a093c15d0e7e009c1988127154d059e1988a5682bb009c1988315014602b40c8815d030a0bdc0d284b11ae607544c2816704e619540558907065e07041af41d5830a082c0ae81910532059c44781d485330644127c3c100a9075661f8361184906160ae80ad0e7e009c18a80a324b223ac136832f1cd21f8432a8d97045e08ac05581b703fe06120aec02703aa02b418a80a302b90756013819106622c5402a81910f920f040838c53150a31220c8c0ad004e0c54051812702ce09cc32a8d97082e08bc115832f1cd207fc92c80ab036e061604681c5120e1cd416a41678e7e1f820aec393034a35cc79d41278f9213d402a80fb032e1cfc013833106b623e202ac027062a1bf2013c255004e01543ee8bd700aa2f64013805502ba06445dd855b01461f7c5ea87cb169613f40cd831502de18b404c8299024e09b43798369064606140b386a90d4d0646013805502ba156c05187df17aa1f2c0cd88bd1696141c2b58455062a05bc04c826d06d20c8c8628939114a211c0b38d0f05761ba41bc8d271799059e862893d102613f414c812711761bcc50581850d4e04a435580e882bb028c01380550fba06444dc815d1515049e618801b15fd015612a8055004e1f74630812700aa009c3ef819b0ab60c543e5816703aa257458d801b125632320b3c7df0336156c45e8d1f12ba2c6c00d8caf1f92328a093c055004e028c3ee8127149e2b6c0aec15d062204540ce412780aa009c0cd80a302ce29a40ae850b024e0cdc635416780aa009c2ad801b187201540938aa080ab009c3ee819b062a1f2c02a8167163220747e041678fba318a02ac055004e093c09280a30fbe1f740cd831505ca059c0b4814d1f82181c03c8f7700ce37aa1ebc32306c9059e1278055004e1f2c5dd87df0fba066c2ad8167166a2cf45ae8475122d059e00d8cab1256323a02ac0270f962eec05187df0fba066c18a8d1f00aa318c394876904da0da41919175127a22cc0b38b3916b22d0c2a4863308b61d2c0678cce82cf059c67e4055849e009c3e58bbb0336141c2b584551a3e011c18a8d7101461f7c3ee816902de05340ab80a709621c7478c86fb042e083c1b4832300aa153448b883520d5015638e8f0f00a9093e013824f0f961f7c3ee819b0ab60c541eb88ed13161da40c88a6715723f442a48633127224f4452884711661e0c3748d0f15960fac5608d1f17c2104e66b841287d702dc22d4191849e009c1eb855b152a006c52b405580aa161c2c681910d364ab41f543d78146) (q (ReplayFast.packedGroup 6 0x2e2c3e38b851a56082c5bd4175a36205fa0b2cfeb171105265378b85170e09ec5c540ef8a0a3eba055c237046a3d5a051c7690fed02762a1876905261e0a032c54324f900ae3bc8d72800f001c3e8802a80c714cc29685d520c500ae00387d70056063404e8c55013a2c640518007062e09b403180ef24b200ac0cb87bf06862a7c032873d058e30dc27b856111a222b4051832f083209b43ea814918b627dc1f580ab188505263df8c62815729cc34b8691117e09ca04ec00700c6028c136832f0156106455389e7013902ae0518063065e00ac0cb800704da1f543df834301f6052407d80ab14ad052620c839713120272055c4f519f202ac46a871f00c3232403040ef814e3e140da8cba815703ec4ca82ed0722106404ec0ad1491018e015818d013a018c57b409d8056018c04e818d16310276015818d013a018c0038ac90faa2c5a04ec02b013a018c0c68a5680c7018c04e802b000e1efc055819b18a902ae015819b153613f44c3406382e20274015800701f602ac54584f700c62fcc2a087bf093d02ae015809d02e203ec00387bf18c6244447c409d832e00aa02ac517120900ae00387d1000e1f5c003802b04aa0152030c4fd02c9015625d8aa6805700ac12a8b19000e0c5c05187d500561efc136828d04aa0da425d805506460d0c2ad87d5072e2b342f6806105c62bda030c71f09ea233428b905c80ab2b345848b3d16ba2d842a084f516da157a015c0070fa2028c0038317051a001c3eb802b00aa3152015c05517ae0154003802b1fde234447a84bb186d00ae02a802b18c5015600387d700c22f4c05180070faa01845ea8317005611f427a856511a23e244568da1013a117c0558bcf150609b42aa8369064643ec2938179020a0152055c71f07ae3c8204ec06100562f6a030c00700561f541a180611606314c90a84bb195501860038061003612ec619406188fa13d45b687f080ab09a42f68d11029239ba015c7bf000d009e2b9868e800f028c0038027062a066c1464007804e0cc40038b1b004e001c02a833100561f6c58c402b800e009c1988b1500c2009c04e8731000e0cc418a80a30a8613dc055826d065e158446988d7108e23f401580ef06ee011c4ca897d13122224566863315761e0c0c8812781622302077d25908320494398816702ea022c00981ff0456089c03981b7248616c453980b1092e23045a0846700ce01f2045c41903a901fe09280671d3900ae03084f7004e0c54051828d065e09b4055809d000e0cc40568e6900562d744c48769096e2d2407786e901162cbc23c807e81df150c2b088d3108e3db4256878306f218a41c2408b8a1a028c20c87310eca17dc139402b800e027403080ab015a13dc2a18027062a028c2b088dd102e235482f88d11b420cbc136833108fa00ac1bb8373008e2654444842b08fe1e744bd402ba4b212dc23e80ad09ee150c2b088d711fa10643988b1d00fe00ac46082690162401c0c28fbf167d01fe0568e69024a01e4033800101161262015c7690a8613dc2b088d3108e275446b88fd11ba205c7b6850d077a11f420384190e62019c4608269016203a40c2807f005618a428e8ed11ad1022e1fd92c701150186003802706620c540518061024e298a030c027013a1cc40038331062a028c2a180ab00c22b34136832f083207845328a6b129229743b6876904f218cc4698a5f108e1e0c37492591f0a069a030c0270e620cc418a80a3015a01845328a6b1292251c23e876904da0cbc3b688d111aa237446b8da120be205c47e84b724b22984275826901de297c1fd90070f3a296a077c4c10ce602c43598629030902ae3e2809d80aa009c19880071631026e3ab8a76800f001c4f38027013a496405580a3062a0cbc3ed84190f8a09b4398809b000e059c0ba80ef034f0dbc06c81d481df03bc62c4175836a3e14113822f0e1e080432f41678832029c050815d011a0b520aec0a72425036605081a6815702740518315004e0cbc3ed87c504da026c0928007015a39a462c815d01b20fec96389e701171064398807901562e6c34b8f350b32022c3b240aba4b202b420c8a73036a02ac7c2803f1e6a108463440d9824a1264033807901b2000464a8cb282bb4964056841901de0fec95d8f5f08fe0934215866d06e60dba077cc5301b3019c1aa8c3e813b001c02a8c548137001c127408b89aa217a030c1970c75001e02a8027062a028c1a180610116026c630809d04da0cbc20c87db18721504798847311a2237462e88ad102e0fac62284b7189e31744ff89fd13f21cc409282ab00ce09a400388c1164a03a47de887301620ac404c830f1dce036477c8d5300f21a8c4ef83e320fe241c16481b50391027601383150146018c146409b80c2026c3e28c64813701540308c608117018401383150146049c55040618aa20d0c2a1808b02ce12dc0e2810709ee47dc0ae88d111a623547c48da1114a211c3ed809b0ed205d44f489ed186a312c239849d049203bc6368783060e1bdc377887103c6238c0bb83f5029e054420a840f013a12ac3fa8061164903be2a881c5020e13dc2a191f711aa23446d0809b004e0cbc0b3826d0fb612dc045817518961274124833102ba30d423989ed13d2234c4238f6d1f124964077831501460d0c31a862f053205dc0a78151053a1ba43c086ef1f0a) (ReplayFast.packedGroup 6 0x4b20bcc505126e0bf47a881970c4a47ec1b981450f2205220bac83d230d04be0978ae282cb404c5c44149851605a2097c12f05163394537412f80822e0425b8b8700822e049008b79002e04942ad819116ca13dc085c7210b46476a020c04102ea05245bc801715c60554097810b170e1c7c0208ae302aa05d400b84eb214e0c8c7f181648217005c020817502922de45718155021604be537819d22962d92085cb230083042c0cd87cd033605245bc8329002e13ac29f856111a236840bc87a10e4a1c9c2628793029e05444cc8997172e2d9408581190162235482f88d3108e3db4477866902ea2e2414582f50c7629bc09781c516fe02e437b84ad00821e0a0e2c01709d614fc2b088d520be12a44948b9516f62df478a846b21960dec73e8129078d04be00b84eb0a7e05245bc856111a236841948179098603e4097419b8292005c3cd855b0fce005c0a48b7909d614fc2b088d102f21e4c0a681751fd505fe145816a82f3042c00b814916f214fc275856111a23e2419481750a4e0abc0bc8a6f020a37b2020c60d0b4e0db427590530172225c02088f10cf61a8434f819507961072085c01709d614fc0a48b790ac2234c7b6817f0dd212b41b685b3005e235446488d1023236847c488ef0652265c5c3871f21f61d1429387710ede16842e380b3016a042c0bc417f802e13ac29f814916f215844688da1172e0ca40b881750f36156c5b28b870c2a362487d8b8914de1d9c454828b03fa402c1798799099a29ec32887e882eb005c0ba817f038a05d40c58ae3002e066c07d870d170d066e00b817f02ea066c0e2c1c501f6078608b82f3170e14440f188ae838b05d40c58ae283372e240ba818b0dd22b8c00b84eb0a7e15844698f6d095a1da442387830b4e0db42d9802f02922de4468832911de04641b38fe30c1a02cc05a814f0e4e1c944cb905282ff05d40c5801709d614fc0bf8b6482eb05d40cd8a6d02922de4193801709d614fc3408560833b13ac29f856111ba221c46a8fc311a2219419381c4833705d400b84eb0a7e15840c2c8d51f86005c6a08b6482eb005c0a4855b033e052400b84eb0a7e158446e8887102e047c5bc801714de0b9c1328351064633ac64f8b7f0162119c4b3412f802e13ac29f856111aa3f0c0a48b7905ce04ba0a4c4a906860a440ba8b7b030a47ac0a4419589d614fc3604149833629bc5c3818505e20a2c0ca80170a7e1e6c2cd832306d209c40a4419b8fb62e14145816f0132061417880170a7e29bc8fb88dd102e0cbc1b4826300ce0a020cac18506622b8a0c3c1d10f0506160c2801716ca2e145db8ae3032a061c5bf4195802e119c00b853f176e2b8c467869314dd06165b2818517121da400b84eb0a7e11f45db855f15c623440aa8da11a1625fc5bf4185802e2edc8f78ae282ff2e5c571417582ea005c29f855d11ae23f446e881711aa417c23b869d077a13ac2ad82690bde23ec0358d6901d20de41bd8629013223945be417582fe05d4537417f82fe005c29f84b282ff2e143ed8b8682eb2e1400b853f119623444698da1108e1f6c17e82710faa2e245c38769218a33641104017970605d400b8b790336065411c808902d205bc0ab815502fe269c4d28af500362e9405491a9030a2a041b091af1759061611c817f002e2de45c18175033602240b4815515ea006c5d287df178606140ca87dd0a1633bc9058b77175a21a408782e30ec505fe5c1801716f2066c044816902aa2b8c5c1801716f2066c04481690a7605bc0bf80a903c229bc312850b05fa482c0ce804709b507865c181750e3e005c5bc819b032a041c839417f97da05d65c1801716f21f745c3401782ea005c5c340458d2e3c1a00bc0171706011453740179706093c00b87d902fe07841358b8483c307840ca417f82fe15a45c1417f97061f645c28017024a093c4a6825502fe2e3403c8f3882ff05fc1358017020e093c194826d02fa02c413c874e84db005c127832904d905fe5c1824f002e1f640bf877f0cca09541358125068609cc03f806700f209d43508de484e709ac1394255802e093c135810706520954136817d01621ab413cc66904e70b9c63e426d9f1221f4173835084ab005c41c824e802f2e0c5d08b83032a0ef412a8ae3002e09b45378b830fb206541a18069170a09ac56b426d82ea2e1a12acb8302ea02240228ce515e1093e11c8b8a82eb08e45c5817505d62e0c0bf81850f4e282c191832715c637045b24175970605d4537808919ca2b8a0bac239170605fc002819902ea2a0211cc23917061f1c5c28b8302fe093c0c286f304924a1c571424f97061f0c5c34249811205540c7816884732e0c0078a6e846f0a2c0b741e38552239c33341e18652041c5b541d5a0a22e220e9c8e1207d074637487811e05071627b810905ba0ae41a881d3026106460aa828b24b205b40c886e9038906460aa828b02da49640c881c589720fbc1b9803b1999069e03491c308f208e20c8c71517122e0c94788d511923f0c0968a6e830b2e040448185034e31e40e2896103320a5c0c8816e838b069c0448ce4834f069c0ca818f030a2b8a0d3c185077a069c529818f0319069e27f83c8830b06145bc819b032a0ef40c641918c5a0e1c0448bf119e106361c3808919e205bc211862c830b05fc00281990ab6006c0ba8a6f16fa))) (q (ReplayFast.packedGroup 6 0x9b613684b7147909b627b8cf911ae23f446e881708fa08ac0cd83730c6612dc508826b1ad21acc2f286691eae02c40738ae9049d02b6023837306ee02b48e5422b815e143400b819b04560d1c504806904da14340cd8a09015e004400c80750a060dcc4ef861f1bf108ae05780110032143403a850306e608ac51f8a39144a11e4034827113be3e345174271802e066c057826d815a095614585c2845714342818017033602bc023837504d608ac0cf824f04aa288c23e8f3f11ae23f413680ad193218a45de86b284db0044010859713be0c4c64142558a1a02bc0cd822b033e004400c807509aa005c034847b04aa277c3ac87610da109562cb8373002200840568d3d100e0c4c02383770b1e164c1ba8453193e1ed43be424f808e0ddc1ba8a21146e01a423d8f3310ea237446b80b1102e23f42298c830f5e19a424d80990d6618a464c422b815e004400c850d00ea1d840c142198ed238da0ebcceb033d071e145822a8337001c00b40af833602bc11b416b811205aa0cdc18b032e011c2aa86850b2600841278017038e066c56c41c78332005c0e380af051606941b98937008e1554342845503ae086439682550456164c2cb85811de2186c0ec42558b26165c2c08ef1206a076210cc25503aa23446d0821904e225da10cc1d511ba221c46882c7008e0ddc1ba8219136226ec1398c87016248f212ac985136e284c52389e31fde095210cccbf15ce28720ebc58f0b022ab20e3c30106e602bc02385550d0a00441bb80210b12160400c888f193210ac38e847f0432071c03b860303ad090e0f08089008e163c2c08c8315b21f3c345824d0486197c115c22b002d0786023837306ee25d2057c0af02f302b400b40af83c2011c008817915b202bc0cc84850a220c0463540af803e0044057800704da270a139c1d511a23e246d08271023249ac4dd42718022008400f801912d634b467a899484db07840bc8f5701622b6422a801f002202bc0038373126e011c2aa86850042162400c83010e3a085c10781c704b20c8c1a08cdd020a25cc867825590fa23440ea8bf9136d093e144822d86021c3415141e1802200842cb8313129505e600f8011015e011c2aa86850b2600841808179088e066c38681e08337011c345883b0d32001c3f3417999060c04288804700220ddc0bc8f59033231aa0bcc19b08aa0c0402386990d16007c00880af000e144400c849b02f2457442b88f282f3007c00880af000e011c345869906ea14442aa84a309d219a41b989370d0a0ddc09a86bf176a1d9c2f2822d02f2093c0ea88d111ae368447e82b304d21ad2127c9b70e52291a0bcc17903aa291c5168a3f0d62290a0bcc8d111ae368447e879f056605e435a422d8602011c2aa86850b2600843c681e185120a8a0cdc4550602011c34c868b0cd2007c00880af000e0dcc49b80990aaa1a141bb84a309ce1c6c6b188af03321afc02f8767033607544c289b7148e284c13289e305b615ba0eac2c70ac5066e46888dd1b42205c3cf82b301d205e61358a1c82eb290c2398a3281e71a2c56c4041845a005e14580411716005c6ff80f282a313d42bb928e802f2b8c0ba80f302a2066c00b8b8701f607544688f8902f22e247f5814d0f7e2de47a08b6482f303cc0a88175170e05e45c081d511aa23240808b6482f3005c8288179171232245bc41d5802e3cfc94781d5170105d60a88b8715c6066c07982f3022e1ce400b80fb201605bc0a0850f00660cec8c740f381e629ba0a8c19b01e605d40f08a6f096e2e043dc8b890e5a14441808ae302a21f045c24151802e3cfc46b88fd11a63db44688f8909d6150c135847d16ca265c4cc83251e8249ac3a68151029e02d40e8883f139e12b211cc70f0b820aa20f0c631033505d6079819b05ea12c439f8a6f1336045c0f0870f0e060cec57c412d94f205ba079c12d16f203cc0cd833115c62ecc083801709ee04b45bc819b0f7e15d45c4412d825a041c0ba8017032313dc48d8f2e825b01045c580f3025a0cf45714175802e13dc0c8810702ea088646a8fc31e5d0646191812d95c603cc0ba88dd102e23547e188c9002e047c64f80b1025a2e1423e8966825b04940208b8b0f762e240c88b81025a1f045c3412d8de604b20c8c0170ab612dc0c88b8682eb01045c5801709ee404c7998f97171103ce0ba8b7916ca03cc110832515c508860ba8b6501e62de457182dd0212005c27b891b11c204c41a8818581a6037c16041659a5e3cfa079c155002e13dc0c2888501e63d3c0b24185833605d45bc8b65002e13dc1108b89030a404a110c7bb0f721dfc16e8109002e13dc5c28b871e66410c39188d111aa0c3443288c91f8621c444991cd1a5203b409840f383361dcc0ba8557002e04942ad88851e9e3cfc5c085c3094203cc0f1c7150971071678788ab0551066e0208b8a82eb01045c58b6502ea005c27b82e503362e043df8b89202623547ef850116f62b7c4b1419b802e257c3df8b8882eb2e1c02087c5171504be0f88329069901060208b81002e12dc09781c503362de409780411702005c11b8149029a0d9c5c4871502e9066e0208b8102f229bc0208b81025e078c38f819b0a02041c8398b7a83c701045c084b7170d071607d8b868337005c0208b8120762e242a18fa70dd205e425b8a6f170e47dc46a88c91f86) (q (ReplayFast.packedGroup 6 0x3332159c01123150ac60088b2a853b004431f4299802222fa149c011218d0a4600884da851b00441df428980224a42140c0110be908f6008823c84670044119427b80223c6213cc011120d02fe00880be84eb004434642718022418a127c0111e69090e0088ff2848300446e842078022081a115c0111ee508a60088f4483c700442cc40238022008a0f0c8a50825076617682ce83ab14443b241039ab2236468040ff820603fa0e9c653002d06264b78c8913e505d671c8cf881e71ce40d581af067a047c16b40af86520c9c4b78fd5135502ae3ad87e48107105c00b40478452005a010cd71002d007e00881ad1bcd0066087832509d6074a003c2fd0516001c7a88feb1fca14ec0198d491f6e088c8124011803e008400883730336011c00c8a33143624dc66f8e6312b61404521817505d63cc451487a911aa1324464905f1f8643b43cb4019803217ec0088373126e337c2808e63008e066c01080ab0a86020c50484b312ad020e0cd801106e624dc7318021008e02ac94788dd102e067c66f8501003200141218948803300447318018808f066c008804718f2398c013819f01920044023819b18f2398c013819f100e055466f84d50aaa0dd40c48d430851009e0bc82368043009c4fb401f80220dcc0f140118022011c00f802109121b12010c01f0b02020c2c780210cbd007e008802706e202bc079801f06b103ce00883710b02011c4d089cb00220dc40578083004e274c1b981d5149e28f452585eb06f611b40798f2683ab009c4f789f708b22782057c0af0021008600880830b1e16041b8866103c1007e2c08011004e011c78989a08023020c013804706ee066c11582410022286c50c8a11141a1bcc33f8a091a7e076200cc19b004e1faa008c2410456011c00881d90bf61a2c56c845503aa237440b8019003e3224127401f808e1a2c7ab80b115b211541bb8d3f004e209451340198456090400881d90bf600640138a31191225f200cc04706ee34fc13840118106009c0cd87eb010609045198945147a009c527822b008e0dcc1b5801106ee008400f80190bf634fc3458d2d14522b641ca867f06f61bb474d86cb0d9e3a640fd8e9684e7062c11b42718456272c33f89e084db0b14775424f8de62602120cee903b108ae013808303361fac77480ab0bf60766013808302d7066c3f540f38ad23a5a057c0f3008d020e0238083015e03ce24480f2815f02bc503819b13860764041855b004e011c4fb89ef003609ac4e9864b090220ec4aa40ad813208da041c19b02d602bc0238083015602b423e845515b219a43458a15131229344778a38815b020c0b580ab015e0764503819b138627840ea88ef11a219a4056811883b305ac4b940838106005a0b5c16b02ff005c0c78155064205a20b5c017000e02bc01385fb0fd1049e0aa817e81f305540c7816a815f1dcc023855509460ddc29e814d11321ef43df8017015e020c05540af92e6011c2cb869903b22b647ca80b108aa02bc4688f8902ee03e408789b081f33d044d740af804e1fc42bc8a3a8157009c73a8a40804f009c05589e6804f1f6401340ab804e17ec013822b033603e45048479015601a42ad80af0022006403a804706e6067c6da8db709061b2430f40f9815613dc0938241202603e446e8817004e08ac0cd80af0bf6090e023837706ea2ff4058855b0022006403a8373033e25ec03484791dd23f6c0718db512fa1b2c2068dba8483049c0cd82410a86009c11580ab008e0ddc1ba8a2b143a01a423c921111a223747c4881717fa02c432085fb132a2cb41a4868e84831f040134127824e009c3e680270f822942093c027008e049c2418ad90d76362a093c4b7004e049c3e68a32824f049c01382410bf62602120c0ab0ab602bc0088019004e08ac03a819b06e60904034837b1b6a17ec0cf4241804e08ac3e68a288457011c1b982d0824f02ac0cd89c301f313dc194892f055e24fc3d1866915b23d5c22a80b111621592056c0b11ead02ae05789548107197468e4027815e255405687c3015a011c2aa802702aa1f3c21440278336270c04180ad024e011c284855506ee163c2c984a3004e1f3c2b582430efa1afa013c26b06e6011c72e858f0b02115424087cf0ad2197c05580671b76009c1948a350c662942013c04706ee0dd46d680271b6602c412040ab8022008400f801912f625f45528d2c81070dcc02380ad024e3974044819b06d616242c08a15128628940348603045609941738455090228bc6ee837b1902146c6ef8c7f031e03e407b80ab102226246ea80e901ce020c42980b510b108ae1b980471cba2894284837706ea15ac3e1818f149a262419491cf000237cc1e18df6824f02bc008801900e502b64f780ad09e2279c23e8cf911ae23f4093862904d21acc3348f570162019c43a4127802e347413489e7015a13c467c88dd102e14fc23e80af06e6004400c81270cd22b142f2822b01ce02c46418073155d08ae4f3847d015a13c429f81270cd22b142f2824f19f2237440b822b002e066c057837300be01a48b18aaf143e320c31980b11452039419080990b85049e4f381271ead093e4f380ad09e233e446b88fd08fa0dcc6b486b30bca19a456c8f57155e02c444a40ad9ca6005c0cd826d015a12dc508826b049d09b6138826d096e30c2138c3731d7d) (ReplayFast.packedGroup 6 0x1f4c0478059015e2c64065c55b0036295c175855b00362c6c07f8a0b04fd02be02c808f0fa61f641948f1b14ae2c6c38f82eb0a92019c13280af1626345c167843b123a10342058eb6815f0ca4191809f011e1f4c58d87d91e36016452b82eb0ed202bc27e826500ce4964137871f09fe404468783c90dd21c1c5868797240609447e78915123a0dac18e88ad102602c458880e7086a34e204fc7d90fa6023c02c869d013e0b640658c6116322a7c3b48bd714fe33f405880b707a9032e2ad801b16360d0c3cd81eb1416431449d8a5715ee2af4589409f8fb21f4c04780590f360d0c0f5855b013e006c52b8af703722c6a04fc79b06860d040f58c6116321da454f8bd719fa0b7471b80d70b59016604787d30fb201ec41d92390d86122436586d304920664044809f1e2a142c3cd8343201a07ac1a085ff0a6a056402c8e931d0a3a2c74781451c7d01662a9857b0dba0164065825e828b1e042558c011962324c7e383fd198504ce158826f032d03fe38f81332189023e03d808f0f360d0c34e8089031a049441d819924721b0c36586d31e2a092480683210682336c7478e911d1638fc306802f01fe0684749829b1cad01de29a8e13022e050c0a2803300ee0b0c307418d849201ec0478c310fa61f640c68b3916762974175875d1415063603d808f18621f4c0c68c390f4e2a520c6c07b0fb230da047c7d900f630dc0c6923904921f4c3ec807b0ab608d459d808f1a36378211ac24900f646c4587418d8fb201ec1248235031a15a404f87871a1e1ba4587824719162ae47ba8ca0848f378454a4235803e13fc03d80891c3a18b4107c26f044d052e0a590c2840b1f6461440dd839e373a06dcb9906a103462ca8719054d03360bc8355086101ee247808900f5031e6388c7710060e0c40640918122000406880dd1b49024606680da803f1a2c244801f089e100c29c8451076a0edc5ca880510761f7c3ec81ad01220074063802281231f4c3ec826f003a024466982ad069e1b52063d2590605024618c82050f29007e3ec820f046a091c12580c701221a2c24481ad050a007c19e82c105ae0e1c15842d789120cf416082f909ca0a0c16b42f9894a1a2c17c8489067a0b042a9844b0a72159c274801d04f10be6244833d05820e1c158828305f215aa1c3c3b50d8e178a00fc089045e029c92c801e850b08040cd820f046a031c345848901120f0436a822f0fa60fc41818285070e0d3a142c553035a159c053801f069e0a7c15484a70e2e03c414285d503c50fc6244883a8783083c11a82470d8e122441d819b06060722107c0c7041e02240d681b5040d0c662de83c085f3134c2b640dd9b0a0372169cc19182a03ec58541d58e62075206fc3bd024a0fec2408f3901be0be403a40df80960b4a06ac623101e3e24456831881a3035c0688d9c819b035406640db980e037c06d43ef8aaa11121f5c4cf09c2050a12cc34104b10f8e2e885d704b10f5e239847518a50f5662d8c29100a310a1e5c29102850f1e1d1898c8787094c89b40a389ea028a066cd85180e033470a43c18b6e1b521dfc379072f20b428e416d851605b21c9c28b1b010dce0aa832d85160dca182c179066e3bd2031c4b70fd1001e03180071d2a018a138c7d100c7305c031832d02e21884806814d1f422f547a08f89045b21f45fc40638fd2018c0d7822c80c70e4c18287e90a2207f4116870d06020aa41ba81b7072e403c114876500c61e641118da7040d018e3728e7b00c508a6395872f04e208a43cc43978e1a0c041548511022e102433380630ba61e6429a822302d90e4e3f49023065a314c0b88fa107263304275853f04ca38ba1c9c32d18a605c47d081f10c210e466398b031909005e81b801681b3036400b415d82ba005a18ec31d002d0c5e18b801682cf059c00b438f9a12005a03dc07b002d02960528016870b2b4400b42ef85de005a162c2c5002d0dfe791801686ef19f400b42bb8576005a1bacf0d002d007600e801686e744a400b42b18562005a18dc31b002d0dc6447801686df169400b436d8cae005a11ec23d002d07b60f6801686d716c400b43699aee005a13dc27b002d0d96913801686c73e1400b42298452005a1afc649002d0d6e3238016836b06d400b420f841e005a10bc217002d087610e8016814f029c00b42098412005a100c201002d07fe0ff80168143028400b43598c86005a137c26f002d0d5632a8016845f08bc00b434d8cb6005a1a3c659002d0cf63278016836f06dc00b4227844e005a19bc65d002d0c560d781a906020a7a0cbc315002d001e0cb8006866746ac93543319c8e1fa2197c3310dae0cc4467832f05c7107c3f540a981520b8a198c33103362ca204bc23910be025a198c32d1bfe2c5a196c32d06862d743d582490fcd0cb61a1879b065a1f9c197c7ab162d0cb61248b16864309240f542d58e6209e416a42978ed2315a008c011052d0576008815c80c70044031431d802229ca18bc0111e15022e008808a82cf00440b3431580220d7a188c01106dd029600880a4861f00447a340c580220312183c01115f1025e008809685fb0044794416180220582178c011071d0bbe0088eac85c700448c042d180223a02046c01101190b360088fe68593004473f42c580220c72160c0111ef50aee0088efc82b700440ad42b98022))))) (q (q (q (ReplayFast.packedGroup 6 0x9941e441f1850a309459981f10eed0ae639f879b184a0a4c142c155184a271c33b8327050a2f2a01dcc2505722c346118c250e1200ec71e431da4b2062c4a5831d04e50bbe05382ee8147028c58642b98de60d12051c19b08260ae43bf873f0fc900ee191832701461ba40cd81551f4e12e412a84d50076327c0058bcb138e496403b43459c7a028e27a854301460d148cd44138572104c5e580f381e6105e0aa8284882730940aa8c210a864a3c0a888d30dd21bcc4528c23097205b41bc8467013205e47b38c1e857309245864285803a0ae2071c28501c510362f7847b25790ee616e827e85931b9436f82a683870ee40e141ff82aa0b2205ec0a1017a07fc7b5433183362f5423e8bd705d21fc46eb8bab11ae0c8c38d88fd20e219a419843bf8dd20efa1e4c32903e20d42022c3b500890b36060818f01f2032405382cc8697041c27b8185165a0d2c1e4440b901242a2201c111028d0ff60bc88a88327066c7c8832907fa2a8c631819305d6041c63287a922b243d48db8c5087fb0ca4192832317b6318c07d82f3046e358c0b343f990663db41f5428b85164a9a0e6c28b03990fde1459014835b0a2c0d6429d85160a721fac28b23d90046145801087830a2c1e0430f85160c3a0e5c28b0395054e1458152812b0a2c04a4133851604ca114c28b04510086145802083c30a2c0f040838516020a1f8c28b1ca10e16145838487df0a2c5a242d185160b420adc28b02b5002e145800a845f0a2c11741a5851606921f5c28b25550f561458cda87970a2c67242278516089a103c28b040d01061458040808f0a2c02343c9851636c21d5cbd701f62bda1b2c32f13222f52190c28b1d0d02a614580a88637189c38e416f851605bc3b5836486231ce419d82f31c850c2625a871885f3066c3f142f7805a3f82159c02d15390a9600387e685272c346148c2d1b122a4a130c44f0896222c268815f0ad508fe08a804d028d08ce14582f6843f087c26e8208843f05648d342098942464c6aa83eb0a0a08cc27440878066021c18d41e78e82078a0c3c87d11ee249c0c3835083b7177c3fd835083ab48c460d419985f607520b4c1690d521a9476741699d921a7c765413989ea044e087832501bb23845fc4055997e146402a40d98b6a242a044c113250901de14982b2805b00b40cc800f011205a48068e12805b0a9403b81db005a066411b829b1aae088c06c402d81ba003c285819900ee1f4c003877f011208dc81d8d57004e0f6c09c82691dee3ae47228efb0b5e00b4184413980ee066406e800f0fa6217400340dd8332037410e823681bb076c007850b033201dc3e98311107602242a9801703ce05a411b900d054a0da46ab8027230e14d40ab8e130412085c38280dd035633ec02783ca81bb09841d585d9043e04e406e421f82860fbc27483d30929079e806819900ee1f4c11f823b002e1c04007831103d608dc1b48d57230e087c0f3882b1a3e34ea0f3c50b02860a442c580dc83b712c40ed4077862220ec044841f03ce1b2c0d6807703b7066428580890aa605bc0b48d651ac6050414682f8835b06a40d6804680ef076c18887a50332142c00780890aa605a403b8236854b003c806832083b70664188841f01121e9441d86c303ce142c2a98169046e14d40ed8143054a216a0edc199022a09ea06ec0dd03b50c460cc808902d208dc1808ded096214ec1468290853b1e6414e87e8825b0c44936802280233fb449b8011025902a6054816e878305bc0b491fb04550e7e7d2805917510e1e17a8d8e8573496415c438386221fba15cc15505710dfe08b88ae86a70bcc1a941e78da620ea0e6d049089d06be58d80fb18c103460d780d081bb037476d81cd1bed03760f380dc83b73b1475781db1b890dae23980e91026235c47a425784ae30621a7c0670d050d0e0bc842e861f021419f87730aae1e643148dc30cd2391c4d184d90e661cdc05e853d061e47fa18ec2f3010e0a340a0831b8096008a18cc53505f3013411540bb822e02ec6b542f1842e0b52177c0a100450b5e132826918f50b5614588de859f0a2c1b242c38e760fdc2f141c38386178a156c04d00e50a360198140850b02c484c427f864e0d4443e88851b423d3c8ed890c845b0ca47f7822c812b02548ff804684bf0b9c686424b85ba3fc2123c3811e6d08d630b8678841f18cc30686351e1219ea0c3c2d9030d02ee05d84a10a02498c7b2873505e20a342e642058a82396a0fac10706520d44804887d1102149c6d08fc317221e82047c10f011d018e88c806283b3106416a41c98a8e07620dcc47b11f506860fa8236806300c474440d981121e62060c0c101b1065e0d786e103c5063605382ee82b7066c1bf414b88c215c20a2c28b0b7d03fe398831a811b06ac04640d7823e056a065c37b114622e467f8544815f20dc347409f9852006c60f408f811e148428f8904811f153c39484cb173901661248059011e1f4c3ec8089013e02bc06580d7153e318492c814504de03fc00f8c43016e0e7c34784c5029505163ec87d318c2016454f808f24b21da408389f305b2019c132845d0ade40245b48c430cd205341028489003a206a07fc9f3153e1a7407f8047041e1b1c05080a700460b9c03382650392013c6ec40ff953e041c0da82e700ce099422e8dd916d20d5c1ea40d78fb2) (ReplayFast.packedGroup 6 0x112c29c80530ace0522029c19b091201d44268249005a1aec0cb844b0a621b343e9822301ea020c19e85bb0fb2154c0ef82610c3a13a4029812301e206ac14f426182ba0b0427441df8336088c19e82b106120aa4181815d1ec906ae0cd8302832f01d4366822301ea020c35d8489076a112415881970a7609820cbc44909ae154c164853c8107088c24480750d761b34228844f076e0ed429b8539010603d60d581de8107138c272833d06b20ac41778b93032e03d203ac19b0912020c01986bb055e00b403a42af8336020c35d82f71251020e0cd84890d9a1aec04182af006a00b403a89290096081a03ac075226a0edc22842af8d9a0a4e00f822683fb066c0fe429183360e7a142c29b1f9903462c181a901a109fe0cd8b0b05d6295a125c53902f20e3c29c8179068610b441086d30709089645e800e8417082c00740ff833601ec15b40a3a08e1ae204fc57d0afe175c2db81e281130e8420640858bd609ac27c806905d60c2c7cd87810c2500ee23c8320801f003c044809f01fe0554007803b01120a143e08085014630a207fc03b1619003e0078c268077003c61382850076309404487c11852322404fc7bb185500ee04487c300f6156c04f400f801e2c3401d8249184900ee07f8a930d3a08940078b0d02aa271c01d8f63048305b404c80a1014e1dec110c0b103fd03fe0078b0d1bfe022203fc24b217d003e04480ff001e01fc142812785b6077203fc07f179503fe142807f01fe30947a58bca81ff02243e18c29050a09ac03f8d37179501fe03f8089807630b203fc285024e022411080051912309407f8c21048211a42b4807e84830a14093808904423224007cc25001e2a4a07fc285024e02241108c890036307c0bc80ff02d90226044822181e62c3207fc53b1af5022604487c3185102266148c2501fe0c8c1108a93022e0bec0e0851105f6271c09385430e7211f484288d11f1222b40448239048108861428c25024e075e27b864d020e088207fcc25096e308c79f88d11f1203fc549868f033602c40938c25152635840a681710e721a74338819f18420cb419d910e81ff0bd44e38739022e03fc288828304720cec18341279856049c3dc8c28824f30ac079812712f208f2093cc2b0f7a1ee43b98c250d3a03ec6bd8607184212642f684651d3d02267ca8d7b0cd210cc610403b811200ec61287cf1852066c13f869d007630940938285005a089454981d7104e0ce213fc03b184a0ae4142403b833600ec044869d0f36018c148827f050a049c6118b0d0a7e0ca41578dfd029a0522148c12707e900ee142855b007630a41628c2684ff0a142ad803b011209fc1488ab10f9a2a72148c27f050a156c01d80890f36001c3e68c2884ff09fc142855b007602240938a930f5625e4598915d1bda3fac11b83010a761c3453b829084ff2a4c142869d0ab600ec093827f184614fc2758c29172e18ec5e5427f833602243cd8062811309fc1668089184e0a4c586819b005a0a1413582b28527066c1494089985609fc093828501121da41128e37067345345e5408983360b3407c827f0f36049c15b802d12b205e404442cd833609fc3cd87e684ff09fc162c26f058909fe142805904fd0b160cd81270f360a1416286d70c760c041a083d4858b0a1402c8c25058a12dc0938c2323a22a4c1dc8bcb05ea0b9c73342c584ca0a12138c73105ea04a608f8d5b02510896142826b184d049e1428265024d07963e68270839b0b9c03381f4824f0a14093818f184a062c0aa8a9309ee07341dc8bca839b2a4c6128ceb21323084058834f08ce039c91790be82530ce40b381c110be04ca093c129096e066c14282c5005a309458683c905b2089419481290a22049c615854306ce27144e48c23029a14943a18bb709d63cfc47782cf18422f2c7f188d111a6235c3348c1f0e621c9c3928119114a23f4239820f0162027420a86e903a202640cc8c27039a179430c41279846066c094879b062a0b643e68271050a00b46128511024a13ac29f88ef172e19a433981271796308492c8409033229dc154838303ca126a162cb0d050a2a4c159c2e7050a2a4c1a781f483af0a14586864b152504a61428129031e09fa094c28503ae0acc09482b980b2309a159c28504fe0a360cd80590565075e0cd81d7051a0a4e0168a92851b0a1413fc03b1851075e5868285178230a2094c79b050a04941498c24824f066c1428127025230940168a5b129a3084182870d17c104a6142855b00761c346144127824e0a341e5870d1561049e0cd828d0572309423e828504d6049427b8f3311aa23747e18817024e0b1412a809901d204a413f8b74824f055484c819b051a0ae46128f3311a20494142826b01621dec4eb80991842075c09342c589ee0a14374883f1a522fa43858be485731f3c614428d850a092401d4289a1e61b543b39154850b066c60641f18c6a1bdc04e40cf819e17720e1cf25013206920b0c5470de60faa0a0c6e906c500ae01581a50511022616684948077066c3cd873f00761a743f4403b984a02240f88c89007502261428b0d0f360ae40038285184a0ca41ae80fb0e3e13d43cd82371fd605641a2828d2392461437487450bca066c7f591850e2605640ab84b1046e0a340118d63028209bc1ea8089068205843ba829504a2070c162434585b2)) (q (ReplayFast.packedGroup 6 0x2c6215ac007021a0e440418b1480eb13f439191cd056a1ba403a439184d60b740928171064a325c4ec8ae106a21464292887d10fe2e647c48aa9114a1a3c058833f033e316462a8c3f0f721a6413b8c5722e6114c61991dd07e10cfe192826b05ba0d4444188131732325c0a689d902da0264167833f08ea019c074433f98761f0c61b42838f86310c34c827708a1090615f8fde821b042400382dd0775020e0aa816c8057055412040078506317c0158bd505060cfc0038a9d021a314c041819d00c6312a070c06705ce03841a880b10646327a015c02b13d6105a19fc10d02360a0e015833f005603cc141438f85ba042403382650bbd0a0e01590a9153a2f547ee810d18a6310423381d79a823f1485f40ed9f1603b48e6410d849200aa03fc3eb0dd20a0a015c08300fe317458b802b18a604340eb8a9c821b0434015c08300fe00ac62e438d8d3242e422580b11c0609da1c5c549121d00f61aa803c82c313bc0b040cb8a92032a18cc52f0631092e1aa824a843f087c00841c58e6207120eac79b03a90e261de8498870b0ef41ce400f87da003a1adc3e5001d0d2e1f3800e868f11fc0074333890e003a197c389001d0c5e1c6800e85fb0f4c00742d787a2003a165c5fd001d0b1e1c5800e858b0f7c007406f80de003a038c071001d0afe280800e857b0ecc00742b78762003a108c50d001d071608f82fc81a708440d8402b838a1f0c58b802b17aa0c940168a9d18b62e6426f82b71a0a3d0c069833280572c5c0168a9d020e07143e18c5b13d6068c00284fd186a0adc0bc802b1896151c0d282cf1af605342b48c4107f23c12015cccb00550ade37486f31a1e312a12ac64d09ee042416e9088838b020c12a8265005a2a7403382e7038a13c403f82bd16b62d743b482b703b50af60418255005a2a74132806705ce07d462f41c5810609540168a9d162e071466082d70399071612a802d153a12dc68786e90389095608d807f80fe020a0c8c3b51a0501fe03f8c5f03221f3c2ad807f162e316c0038a9d057a0b2c6f041c598be378462d419180fe0adc58b8007153a041c0c88c5280ff2c5c3b987b90f7a314c0868a9d04aa43cc0e7834706b6067c4f58c5b186a090c17583d70a8207145968bd500be0c941a5807e84ab1ba43de810d153a1ee43b98b1704aa314c61a8c5b07ae150417582ff0e361c8c0e28bd484ab05e412a42bd803630d2153c4d71e3d079e29b840103cd0a96248800e839f0cdc18b419b8916003a086c08318a60cbc086816b20a2073c0f682cf004e0cdc374876b01f60de41cb8cbc821b04340cd8c52821b0a9404bc10d012d066e0cd8bd5065e12dc62583a7054e05341678c34854f23d446e888717aa066c5fc41cf98b6314c0b582a5065e0b1482882c709ea03ec2b0814911a205347c48f4117aa0bcc258823c838b173c6bd8c4082a7156c61d88ed163a068c631407980f207140a9813b029214ec82883da838b01e401b839900de12c41039051038901e603c83dd03fa0e3c1c2803721ea09f438990f30a660e440e781ab0eaa0ab20e7c037070a0e3c1ee83d121ea09f41c8871321e614cc0fe82bd054d05a60b481cf1dbe1a7c77042bd857e0af21c8c71305510e3e4ed90f5103d0e167878d9f0e790dde4a68a5686cb17bc3d8409389fa0bb40494349890a003a057c0b71d4638ec05788b70692205c771435d9e5e29c44b3434f82f205ba1a2c50f001d01761db805c86830c047a6433d836a023219cd18d02d90cb6246800e84eb09d422943218d96046a18bc77321e50c3e29d8148861743d40074309822a008a165c6e903d90a8e08a82ee844f08bc165822685430b3c119871d0a6a06d411f802285070bd415083630cce05e418486d90bee0c5c14182a2861305e4753843121de10ac3a082bb04f214c42ea4307806608da181c36901150bde0aa82ce85833fc485f4277875e003a04bc33b05f6045c0e085110e72025a126c7150f0a08dc25c84271c81071e283800e807b05e411781c70bfa00f20e3c179038e08bc1268377007b00f40b7407584ee0b02029c5250a2a43647a04047a4b20bba00fc01f00ea014c137804685c709bc36a824d038d066e0cd8364854b066c15241d58336075216bc19b05ad095e0cd8256805b066c016429d83360a72169c19b061d02ae0cd80aa859b066c16940638336018a164c19b05c50b160cd839084ab066c12a42c1833622320f5c19b03d50ae60cd8f9c856f066c7d042b383363e7a158c19b0dfd0abe0cd8ed28527066c49041a38336068a148c19b1f21067e0cd819e850f066c60842618336304a12dc19b183109660cd89bc83bf066c5e441c98336303a0d8c19b152106a60cd8c14832f066c4df412383361f9208dc19b0fcd03d60cd87e881e3066c58540c983360d02063c19b1839027e0cd8c1a8107066c60b407584de01d4244805324f501d60cd85b70352014c3e384890aa609bc345801f038e00e41c184a700ea24a41d785071eb609846f8825880eb007c345826f0fb206a403a809f04b501d6029826f003e071c3458489035200e41c187d90f8e03240cd81570b6e18141f1811b0681014e36386cd00a60a4c03d8075109a3eb402980f90fa61f643148ddb033600b400787c7091201ec2ad8291000211bc61d8c3100b20a1c06381c90361014e35d8489032e) (q (ReplayFast.packedGroup 6 0x4a74169403b8f9a1eec005800d061a21c401d8aa3153e0c9c9168bf880771f343dd800b05ba042427b87a90616012479f819d211a00ec46888d518c62194464872301d9012600584f718a2042c626403b89d60592006c00d00761c24006800b009202ac00381e909ea0b7c0ba40ab801601240558aa10f9a1eec54f8aa305be0c9c94940ab809200340f4800b007601240aa800d09ea4a3c0a888d111aa1ba41378da111923e9c67a8f8b02da0afc55185e5059e20f47ee8689073101260058861021a13dc08482dd007600340aa87a9057e012425b8fa702da12d4374809906f20cbc04a8c61186e150c32687f708e6349204ac00b02120b743d482bf1fbe054446a88f51871012615f800b0f9a1eec6318fdf11aa23d485f8c3b08aa0cbc066403b801600ec0248a57021a218458e87bb001600ec0248a5701fa2c64175800d163604bc94786e911aa3f0c52b81091f4e343415f4049807603f40058baf00922a7a01dc0fd001a002c7f686e920a204a416c80ab007602540b6814d025e0c94710412f9632054458d403b926e04ec00881a100760cba055c18913f5025600689370a0a47ec07e901102f20e6c050905102d63fb4094829b051e07f4250821f02be04dc0c682bd027e09bc0558243116a100404a4129801a141407e82ab096204048fd812916ce100c0508308825314148fd84b103fa404449b84a102521c7400a811107c20b1478e81ca825314147f6829502520f0409a818c825314148fd893700de05e41cd4101801612c47f686e90a0a0aac0b6814d02ae1c7490b8207022a2d9c03784f32386234446a8f8911923d048e68b1881fb12dc006c2db001901d628883d5046e085c0a2400d8556002c07e800d020213ac8208b1b00ea07ac6f74075801614fc3dd807482032c4c627812f009231443dc8c4c801b03f4005800d02022a64627810d10c21eec62840fd801603f40808a990207019c12a4101801609940fb40fd8016150c0068203000e03f45898c89025e31343e08c5081fb0aac00584eb1bde3cfc82081eb11aa1f044648663163101d61018006801b062c85483231bde37a41b98c308017002c4f280fd153601d462a800d0f76001c564823d17a5036e1378006801b01d407e800d0356315c1cf8100801b315c080800d0186036a080c07518aa03f40d48b15033e001206dc013001201d462a81a901fa2a6c132800b13ca07fc304832301b62f4a006c0fd00160404039800d060e00cc01a81a5033e1c7418d83c30c11040603a81a901fa2a6c173806704ca3764137816a80eb06a407e8a9b05ce019c132800b0e5a01d458a819f020e12dc62484f10bbe0c8c1928bd305ea060c1818369002601ca03ac075073e2f4a03ac155035203f454d800b0f820b3c03a40fd801603f46ff8b1481fb03f444088c9001606a40b8810318aa2a9c1748129189204043dd81cf1efe001a094cfed126e1ba4946832e8203315c62a88811192002c0808bd3052614ec167410380161f0400385110e5a06a407e888311fa21fc42382650f72315c0818bd305b60c9464b810f029a14642938301059e30cc1eb86330f06074484e4103812e002a07ec1a901fa2c540818323064a2f4c00589e50e720bcc04b8167047a069414941038352002c5fc914317a6025c62a40fd9bfe002e0d48c5904ca092c081829700162f4c1168e3701fa2c52005c1a900162a6c173826518b2040c14b80670176073458a811f0646327c0aa824b0e62279417a81c506c61c3c1c3816702520b3c0da823b044d02ee0ed8351097a24d2005c39d04de0e7405d8c3f022e092c0d4826513ca496418e88af162a0a4405b83b100e2093c0378023001633ca127c117115e1cc417d8511047207f4274823f075e06643818251056e0bf412783590da90ec605b84631a890ebe16585f304290e76081811a86eb062c1b940bb820602ec1b8811a8177092c288811705f6040c4f2811b0176051c0198035053e0aa437082d505e33d9409940bb8206046c4f280bb1892092c17d81170a22051c081811b0e622794254823904fa0bc416585f307c2079c025805117f90bc62aa85110e62052c1f0804d009601442988bfc82970ccc13b835a8207092c0d4826518b21f34003814b162a08b44a68bd3187e1cc42aa81cd15360bec08b8511204631243868239115e06641ba82a903da09f42e982f102050d962aa800707ae039c05882a709d20e841b28276839b09940e6414b849606a41ce839f17a60f2c54d814b071d0e764f281a9082e3c5a125cc59035231541258a9b10622c541ce839f93ca105a125c24b18ae0e7c191829121522c52125c24b0f562c521cfc1a904ca31648628941110e412a1cec1a904ca31645e9839d045a2a6c1e58b14873b06a45e98f1701b50e6692d86d4849705c439f8aa720a20b3c12580f4856b1f0400340758f36043415a8c551866001c1c88b1505ba04247ee87b9187e315c1f9854900ea229c0338fc30262052e25b84f11891036e16e80da80eb043462c8007029601d404c880b0f72315a0a5c10d000e0e4458a847504d60b7408483230f723f7462b8c3f092e18cc20783790296084425b8c4909e221041ae8829016223f464f86b709ca17941ad42b59592001a03ac007021a0e4413582dd02120aac092835110fa220443288c9056a03e458e87c300ea) (ReplayFast.packedGroup 6 0x295a069c379152e015c551832f03d20e8c23084f902c5015e0bc8057059e034c8c64057824e06c407682f714ae044c55087c304d62a7c0bc869d12a218a41af834d083610841218129152e015c54c85470de605844618845110e24b426f878315061d9c6bd40578aae12841678d0f09fe3014115870700ae0edc13a4129824e10843148379036203b417b8a5702262a843e1826b153e05e405b846902522a64687832f0dd20fa2094c5470de6058445c88451b2a46ca093c1790516034e07682f714ae044c55087c30ad2034a076c1b1001a2a0c39c82f714ae044c550800b19122a7c4a8833b01da067c1b4411b813205b2089c17102f2042c0cf88a8821706c43de8aa302162a541828179152e043e07c83768217042c3e78a9e821b08b4541410b8ab6006c0bf8a56820706c41358aa3155604060d8832901fb092452b40ed85ea0714045819f0041039e3ae8c3a81bb1414204408981e2003457b403b857a13a200cc00b003200bc2a18097007618ec11b80990111025e18083150a22003420488af0806139c08a871d05de06d40d28023012e03045e74097801a002c3a185cf17b500ee0058019005e150c00681350076025c0448bcf01321d0c0d28bdb0e5a173a04bc03b001600bc18084b703fa0c54288873124b2021c0d282d50e8213a411f80c3056e025c099811a81871cc428884e90016470c10a88d30baa176c2f08f6d03320b0c37483230ce230bc2a28c3c810f017c04c82ef00de01348e1847924b623741c98d75102e07ba01dc00b005e07f418a85110076026401980a101121cc492c8087004601bc028804d0a620a9c226868b1231022602f800d00162f3423988f511ba205c4e0403b80be002c00c802f096e07f42888171001a0b5401d8bcd17a211cc47a84eb11aa417c02984e90e361cb40f58fe317b5014e1d0909304ed00ee28883010e6208e40d2874124b2002c01781fd062a08fc7b281e300760304011403b836a00ec1ac92431f2a046a01dc22f04620102017c3150a2205e401d82cf004e069408b873108121d0429a805b06323d9401b82bb02dd006600584b7189e3cfc46a905f001a2f6431d84eb0a221024398811703fa0c5400c8c3900b60b3c1b885350632001c274808900e100660058511001a2f6420484b7189e3cfc18a826511ba205c00c81a50e82235482f805f0e62045c23980e7016202dc04b8c4518ca23bc33482a705e20d9200cc5110812017c31d809902be0b3c61c847313810036017801900160aac00684b70dae014c58d8b130f723cfc0f5868080a7003400580530f9a049c0034053864a002c087800d096e313c27580dc801b0064005800d0a0a40ec3848c6102722c6a006c00b001a030c192830d10de03b44fa89f1189a13ac79f83a700a62344469814d029e3e24452816d059e49ac04c8c37048e185a076c1390015030e00c800b0186313c58d8f3f21522374191843e8187006400582ab0f562c6458982df0e463cfc46e888717562fe400380ab8f7607aa024c7bb000d00be3bf801900160aac0178179059e0f2c0a6803b009214147d381010dd20b640978265192d01260058049064a1e2c1d38c4c80931dfc58c8425025d00ee167815702f207f425b83150a220c04150871d09ce1cac39781b5036e22bc15d8207069e0e14037402f801a0064092800b00761e0402484b70dae02ac4e889cd18622c3c79f883f072e0c94468802f074e3e240a7823524d502ae00c8511001a1e0400582ab11ea18cc46888d3000e36847b687c119ea314458e81eb072e151433883790596052c62340498016003401d878102a200641558c3711ea234446e8da1110e33d4055403b8032002c01d8049186e13d4391878b02a22c3c379870908163d8485440498076006400584b70dae30c458784eb022500ee0058543003223d446888d311ba3e246d08847110e33d401d84b70dae01243c185270ece3d045898b1d09d61f04003826b04da19a4732832317f1012600c803b06021b5c00c8511001623d446b88fd11ba221c239800d05562fe413281eb0f821cb40e880068077002c47a88d11b4233d446e888700320aac01d80490de602ae6318bf91bfe095a024c00b11ea234c42388d11f1211cc2a1801902a21e0c1c5852701323d041398b188077002c47a88dd110e234c42388a508e600642a1803b0dd205443c18c4d0a46494449b403b8032002c7f68c4d0f162fe47358b128033002c006803b0092006454f8c8902a24a3c52b86e90de61e0446981551532229416784b9152a05b41bc84731c950066055800704d6002c23e8049007612dc54c8f3f11a2368467a8aa311ae23f446e888709d625442a1801917f2295c1918155018639943348eeb059e2a52061c1550a6e007405e81ff0162030c5d18099040d02ae024803b001612dc54c8f3f11a2368467a80958f822a8a024c03b0206002a01dc03b00922a82031c32f065a10c2024c00b02120b743d4804918c2018c62782bf096a3e9c19786e90129018e08482dd236d012600584b7236e313a01dc00b001a00ec003810d08fa253c4a9830d10e2012455180630e520c9c54c8f8309d614fc79f8a9f1b523f2c469870d0cd619bc29187670ede22941b790f311c62a54314889a8093002c0868951000e09ac23e87b9153e13d416f87f103ba235452b88c902aa)))) (q (q (ReplayFast.packedGroup 6 0x2561328351012a064a04ec18b012e0cdc0f683bf069d025e61b80fb161d02563b987390b9e35ec621407fa0ae01540c5905100b5012658c8b0f11ea11cc17f88d50e3e232458e87470091016e62680fb16250156008805501ba415c627818b189a3224589405580aa12a40688f3f11aa417c464831d0812415c1a282c9035e11e402d86f30749016e61b8b1906e2016a02ac4a91e7e235482f88d31eda13ac008840708120bcc1a2837b041a3c3c132806b0372036c6ef402f805200bc02a85410ab6025c008402f805200bc02a405795ee0dd45e640558a22156c36b8409011100be014837f0027156c008800d005e2f32008c0570ab6004c1668511002203c425b830106fe22bc130840303be1c7427381150a7e2edc063819705de06d40d280230b9e030414340138022065c00981c911ea2354464823700aa044415140138022065c05480090026045410482611e7e23544648055a0ae0d040a181df04b6218c1a2401180aa004401381c8802301fc12d8055032e101c47a801111aa098482f827b0107236c037407f80aa08dc0cb8ded03660a8a02ac05701e2156c1668055005e072202ac0570ab60b3425b82610276017c078805500e201fa02ac4731e7e235482f84eb0cfe0dec37483cd0bca06643a881df00aa031a03fc13b00ae156c16684b7080e01fc23982611e7e237440b813d00be03c40cb806f0456046c02e407f9e1e24c413e405d81d23e8c1348287000e0b2c0a540578e12098479f88d5119213ac0cb87ab063a1b5c0ef825b057241e2022c34519d900a60148a9500ae002c0228aa106da01740b9404580fe2a7c0228aa30e3e015c00584f503620034541925900522a544a88c891fc6295c1918155023e327c1fb8312808b01fc54f81b100ae00a454a800b008a001c3dd8aa11912020a03fc045000e025402b800b096e2a640d8807f1e7e234452b8045000e00a454a88ef023219a40588b950e862a5a03fc057008a001c0d8800d04e22a0a014c05700160114003802915421f3454f84f520aa0176022800700ae1f3454f87bb1546074c0d8800d1506254446888d51b42232402e86e921e61d9c87d8329082e295a02ec1b100ae011400387bb15461f3454f800b09ea0ba45d3402980ae06c40148a57001a2a0c4a884168053015c005854112a6253c0d88c89153e01fc551832906ce14940a784b7153213ac79f88ef03e23f8c46888d30e4a04644528f6d00ba10dc05c8381095e00a4208405d8362015c0058c89153e01fc5518329008a001c25b8a9909d63f8c393872511de003454182f524b225444a9894f152e1a2c060820f013a1ba41b18023011a09e41c1805d133a0cca03fc0450569015e02280070362156c124828d00f6295c5518a950f861642022c05701fa015c0858aa10362156c0228a9500362a7c3e18aa30206142431985490aa6254403f86690ce62a5c1358475021a03043b4832924b21cc40c38f891b42430c2d484c9029a05f400e80b1011a008c13c82a7009a017203fc05702162a840d8855b008a2a5400d8a9f0f862a8c1948b27127a23f413385dc80af011454a8057152e06c40068a830016150484288d11f1222b405f8a5711222534220807f154619a47eb8aa0817f015c54b8045152a002c2a081b1210a2344456800d15061a740aa811f213202c422d8457037a47a455183a10cd21ce489b82af0422331a02bc1b1001a2a0c02b8ceb14ad015e0d8805715420034541800b02e2322454f873105ea01fc1b3819f15460da419d80c1011501fe00581b119122a7c25b8a9909d6011454a820511ae23f446988a5001a2a0c17a87310c6611c42a085250a4e103c0ca86451de6084413381d080af06c40068a83018a015c0cf8017036209ac52b800b008a2a5423880bf153215e446e881711a201fc13b800d1506254408c8c87016219a4229925906d20fc40118279011a0264122805c818b3e1c551407f80fe02fe02b8a57008a2a548118a9f072a093203fc1b100ae295c0058045152a383c46988a511a211c42a08a991de60e5c3748065029a4614314840f03c2148c1ca8793153e1ee45514065833e052202bc1b1001a33ac5414045808a03b45504045836201140068a8300fe002c23b80d307f6015c551895124b233ac52b832904360194334814d01820074096404580ae1a7408582f900ae034c240810b01fe06c40c78a57154604340bc80d3090225448458045034a1d0415d407f81a60fec2aa805715461a7413b8347216a113433480b1017e042c08081c7154203fc59382f9031e24e449f84b714ae3db42e28a991a2a05f42a38a83097e05e403f40bf868e0fec13b844d154606c4005800d150603d41088731017e0d2c7f0842a817f0d1c13b90b50cd20fec226855512a206c41978317153223bc52b80bf20b20312069c05715462a5c069810f024e04a454c82bf0969043e02b8aa3152e19cc0d88461021e002c13584390bde1ad2087ca9700ae2a8c0d88179021d034e54b805715460de40698a990252044c093c10b00ae1a7409382f8825319cc0d8800b001a119426088ef0af22a0c0588a5711a2047c43d8c9e824f015c55181b1033642cc0c783768227015c551867308c213b41d180ed1542044c0058101164e24ec82f85ef0789044e02b8aa30ce606c4477808281db044c041c1790106) (q (ReplayFast.packedGroup 6 0x205c0718067001100a617584f70ab6041c0c988e112360d440c281f88033002400c80470ab600345eb89f3082d00662ad800d0012008c09282eb1b121c7c0148b1b033e0ff400c847305fe1ba40ad80648053002417580290e3e2eaa014c00702aa1c7c0048d8905d6156c00684f7004609bc01481d3035a105c00e89a9135a012c1858bd1093a3cfc46888d51b4223245d38d7f0dd21bb437a85e521e60a243b3853706660cb487d879f017a2f3c5e683230b8e07ec03b86750df2212407580811141012e00484f7238611e403481a711aa232482f8fc3174e43b409584ab17a101260bc806280530554004855b001a008c5ec8ceb213231140588467009242fa011c0230051012646e881712cd011e0e68b188047011c011800700120494124807b00b2054a023c023000e096c01480458ab600ee124807b01e2006c0e440298efe048a011c77f0d3a0be2010cb19039a002200ccb0f229a2f3200ac69d0efe05ac00a80050052002400c8c37009634ac024802f08d230ba00cc03b0032071c00a855b003627cc39c8557004249641b482790046052415e8ea4807700542ad801b008900be13b834914b1006600a80290ab6006c022855b003600240578c43061e35ea00ac029000a00645878b190096002423a8046800b00a400c8009024a00144b78b1904fe012c135802f02f208cc0b6853902ae00ec2f5806908f61adc00a89008077071c0cd842b006a0c5c011402f8d3a013a002c0290d3a00bc002804f04d600ea027c77f02d500ee0048107044a01a401d404b8c6600a400c800900962c3c135810700ce0ea43c08180809705e411b8009005205e43148019024a00bc0cf8ef5162202140cd8338809300a4004804784d6227c2f68992808b00a41358009024a00640cf802f186e11d431980470bba01143348e1b1f2a15a40d2821d1c9d011e61b8475005209ac00481071202084c40a806704be259c31180b118860d241414045805e30dc31980290d3a1dfc23a8009024a00640cf826b0e72155c2ee86b70cd23e5429d81a5014e0cec2b48567008a364487885b92546364c2498c4c808b0284053821d042e02340b4402f80120064092819f0012041c014826b005e01a4695803b81aa037c621402f838e066c0174035858e1ce42ab8121057a331c27484a5050100be39c85570efe08cc01780d102f205b416a828b02ae0c5c0118279007500a600c877f0012096c07881070052002c00d81c9006a071c01782b9075100d6004836101be0a1a017c32f096900b60048107157e05dc14380b104ee1aba014c69d0efe156c0b540198d3a1dfc00bc24902d50056109889d098d004e379849d0e463d0c682843b122a017c1be8379080a0e841a5400980520024016800a802301ac23d8569000100262ad802900220034017805f002e144418a80090dae022425b830100322f443e687b90e1a079479f81eb01922f6c00982a904d605ec46888d511ba01d464381b7179e417c40b81350cd208a41b2400980522bb4014802f002e1cc417d83150a22004401a855b00de470c46e881708f2002418c80510096005402f81fd009a14c416a809901d209ac00382cf17fa021a01ac029005e005c18a8047008a005c18a803500e2081a01ac017096e156c47a88d520be11cc17d805f00220f8401a8a7716261c3400c4045802e0114587816d002e1cc417d8117062a1444008855b0a6a14bc29d822b09d203bc03883a109e6470c06188d520be10346bd81e50031011618a855b040e06941688071006e05bc19b83210d9635ec1c4403589e619fc1bd86e9079a17940cc4017802e015492c803500de01c41778206806b01140298049002e015418e805b1e7e234c7b682f3009e0f8401a8033006e0d4c106816f012d013e2ad80450246013c188801680a7011400b805f0022156c179900b046e0d1404c91c308f2237440b80e904c6048c1ea87ad052501260fe8505124624dc2508045002e045c024804d1eaa13a2024c55b0e72048a022c04500921eac00b805500220bcc828805b201609ec6b18345009e390c23c826505d20c8c50b4049a0a23132022c01700aa045c02f80110ab613ac79f88d111aa417c0248aed1632011409e809d08e61dd411e819318c619c46718119188619a40588053054e27742298f650a6e0a6414e4045802e01540224049802e012402ac2f30961012679f88dd102e017c0088045013a11cc024806f00e2081c04c89c080933cfc76688d4808b3cfc46e881700be004411b8149013200cc1158a8900dd005e02f855b002200345eb804520a22f4479f83cb11aa0eac82f8017135608dc0a4803302f2055c0118083179901162ad8011001a2f5c5ec8c8900ae2bdc239894b0e12062c0588bd1015a3382017c55b00520044006802f00922f5c02a8bd919124a3c02b8af711a61c247b68bd10ffe011202ac55b002200340248bd720a22f4479f83cb11ba221c8a180ab0661012602a807f20ae027479f88d520be012420488db0689012602486e900aa01fc82b809d08e6156c79f88dd102e235482f84eb002202541a2837b04ca01ac0dc80e9000e02643dd815b02d9025682b818b1632156c03f8f3f11ba221c29f8055022e00440a382d90129012602a807f20ae0274203818b0ab63cfc46e88870a7e045c008867f068a051c16c804901f6) (ReplayFast.packedGroup 6 0x1ec0038269001203e4078806704ba0a1c1fd842b06f2142400681df024a3c1c35791cf0162003c27d80a30371003e129817907f610ac18b8357001e1d7c06081d88027002400280130036470c46e881701622304320800704c600f200dc013001204944ce8fdb0ab6470c46b88fd11aa417c23c817909ee019c00681df00360084003837106aa0a1c1e3834280431a7413485ef081a0e2483086b4802705e42ad800900ce001400681df0e620494009800704d22304799847d0162237446b881711fa006c0108347050e188c84d80f08043001c134800504220024033800d03be0494000842d085618a418b82d70d6601cc22680350561006e29c83f12132067a009c21102f20b2c1aa832d04de0b8c066842d01220c5c298852b0559003600280090026003400d824900161f3427b8335013d006e0068005001203c400d87c30f72002c04f854305c22d3a00dc00d01e20024063801b1222002a00dc01300331f64002400d802600143ec800c8027001400c800d0f86004c1558009096e006c01081eb162613c41c74021800a006400687c3000e00243e7818f04d631948598a751dae0d24622401b800a006400687c30026001c004826b04322c74124800c8033004c00380f1009e002423e81d6802f001425b826106f23c3c40c83968027001c00480050026002c0068911018e1ee404f85431365005625b82608027001c0048171055600143e181eb067e031c7f7817b114623dc1438013069209dc3e7809f03aa3f0467e85190a4a02c43578451039219a4067880a8027002419f8171055600143e181eb018e05ec1438fef019213ec23d808f063e0e843e78711013e07541308fc119fa149405880cb0d5e0722002c0090026005c002800d0ab600541c88006802b004c0108005802e005400280130032008c3dd8bd91912002c00d807b1799008e00280170012004c00a82eb09fa0064003802303462f343de8bd91a56066c1058bd10a8e1bcc0bc82cf07d6053429c88b9071a3e2455f8bce8047001400983310015005e0048013002a0bac0028019002e008c5ec89ab15ee1eec3de8007001609ac6eb83230055008e009800d0492004c006801700321ef458d40178026006400b80230f8e0032011c00515ee004c1328249001600140aa80090026005417584fd2026237444382cf179a11cc2a189ab06a20c8c0b68099014e028411087b2802f1dfc0028023002e2bda011c00700122b2400ac00500262f5c006801504922c6200ac013000a2f5c00a8013000a2f5c010c00d0f8e006200ac007001a156c1c88008800b008400c8009024a008c00280271e490016002801913e6001c00a823d18c1008e00280190f8e1ef4003801518c1001600481250042008c00c8005000e1eec14980278a760192011c019000a1f1c00340058032008c3de80190046004c00484fd000a00840058027161e415423888d711fa3f5c3349070804f002400982eb0012041c1dd800a8047005400480050042006461c8b1b03460e541878292800b0064011800b00f61ef40038015000a318200ac01500310016011800b00f6001c00c87bd0042004c00484fd000a2c6c0838d2b005e00a462240238ab600240928021033e009a010c0f30031004e010809f0032004c0cb823c80430064009802101e21824058815504b60054003804500164a3c46e8817005a07240e1825b0032004c00a8007008a002c01080f108e61824058928f11ba205c011402d82da0264011847908ce0a1c13b851280472d7c004402184b600640098015000e011400580fb001200843348687023a0a1a010c0090292053429d8d6106461722009c00904b6077c172872309fa0064011800700263ee4010809f0ee600b413082bf1fbe235467c402d80120b943918fb90042027c08484fd04b23cfc29f908d11a2234c46a8af3114a23244498f430bd2179c37486ed09560dbc87981c90c5211c4021401383be008c12d802d0016071c004825b05ca006412480f10aa2006c0e487bd0336027c009820b04c100b600380091256077a011c25b004600ec00540238032096c01187bb013e002417281090a860eb2011c7bb013e1f1c0058021801213f4809895f11aa090413040198012008400580230032027c016800703a6096c1768067008e077c084921b240e42340e4804904c1011e00c80470097065c20b40478042002c0118019013e031c12d800901e20b34083859b07fa400c159402d8042002c00c80c704b61c7c0048f3300c22352010c0230032027c12d8021049203c2010c7d3000e156c0638009003607241828287056210f41b08469086600b44598527127a449a00cc0190016011c02582490041012e01180190016011c0048059000e09ac025864b00a20154182805280ab0024023801900160164003802304d6192c02882eb0e3e2f140e3804b161e11d402a805b162209dc02b85e51afe247440988fd0d6a19a4228844b016214e408d80e480b7001c049800880af0d6c03c800e80ab002438f8bc50692014e0498b1080a30064027c2490015012e0048c610c96209c1ff8b1a808f002400c800b18c6008c6328249163a041c092815300f6001c1828c4709fa00a605b846906b90066004801918c600a458e815502da00640048c6300522c740aa855b001a2f6c27b809902f230ec82a847311ba))) (q (ReplayFast.packedGroup 5 0xc8c3e78b1b0a8e49644b78001001213c43e181c1070e06fc00b85dd01ce08cc0cd80a507d60504046401792de003457b80050cd219cc588834904ee079c2254015801e002c00c8007000a14243e184b703fa0004132800905ce0034443884f079e092400984f11e5e04140838af712de2c7439882f50f9e08e458d83510646059c0e0838710be05b416a81e303760564274820100da0cf413b804116220d7c73c875c8027002462881f51625003e00284b700020024007801308fa001c3e6801711ba205c00a4017801213dc0f9401580120004007815509ee099444383cf1e5e041408d80e0802713dc13282e7217e0b0446a88dd06463f0c40b8f2f12ce04143f6400f8ab6001425b800900020b9c092819f001e0bd40018183133a0842007c00d00122f443738af6800707f417381250e620bd40c18d19002900060028009024a019c00781c90002002c27b847320aa237440b8003002e0984009899d07b2084400d800d0096077a00bc4b70009004e00781c9001200040058067000a00340ef8731032e04940098017013200e4111836b04d2001c050815d0f9a02340e2809f050a067c1f74017802600040048005001a077c17a8731024a06d411b80d7033d004e000800b001e0724239800909ee4154002800d03be0bd400b88dd102e234c7b68067024a083410880130037067c07880ad00b9004e00780010016001400681df05ea005c009873101ad004e053803e8007003c0e480090002002c2398067001a077c0028013000601f417a829e8027003c0e48001001611cc0048005001a077c3988125133a08440098d211a460056026830700e5004e0028009024a2674108800f0392000400584f720aa2344456800d03be1cc40cf855902aa047c0098287213202c41ab88c1037a00dc00383a105960d6a009c99d002a09dc01982d509d1000600781c90012019c002800d03be1cc409285530f86142406380130fb21f3c003809f08ea09a473c82870002267413b8015006e0d6c3af809a802b267413b835700e61134298804c8027002403381250026007c1a48007133a17bc00a80111b710056002800f002a12dc2d5401580260d24002800f0392006c1bd8014803700240338013024a0d244ce85691b69004e00287c3018e003c0e4828700260a9400382691cf21f3c04f4013800a003c3ec8dca801f00240338013001601ec003826902f203e40788107001e066c24080d5050d003e0048013001605e407c80f100f6001c13480050f86031c2a98067001a077c398812504ba0a1c1fd842b001e139426b8277076a03644ce847b0bde37ea007c179000a004c00587c3018e) (q (ReplayFast.packedGroup 3 0x1e00a88c3001e002c00c8007000a14243e1800104ca0024173800d09e200445018bdb140a280439882f500061f3c0c78c65163a151c08381310bbe208c41483231f12204c3118c470182022c01281b5003a0d8c11c814d0a721ba43818be30fe612b405880b3016a03dc0c8832b0ffa078c42a88430c16080479680311d690046007800b0492002400082e7001e002c00c800704ca07d4002800d15ee1f3c58d876901760054284800312de240c49988c30f86049400d8017133a004200dc547000a0bd400484f1000204840ae820706c61ba4256878306f218a4319834f01cd005e002800d15ee0bd428487310472) (ReplayFast.packedGroup 1 0x900ce0004132800905ce003400284b7001e002c3e18509000e2f44009818f0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38893 : (runProg 6 (evenMask 217) (s38893,get4 s38893 0) p38893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h64 h74 h78 h84 h87 h90 h93 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38893 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1072 87),(R (R Z4549 u29 29) u93 93),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1930 109),Z5696,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u84 84),Z6872,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3616,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1283 90),(R Z4965 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2077,Z5779,Z2077,Z2077⟩,⟨(R u87 Z2817 87),(R Z7358 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3831,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1455 90),Z5253,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2270 107),(R Z6186 u74 74),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2973,Z7664,Z2973,Z2973⟩⟩,⟨⟨Z772,Z4232,Z772,Z772⟩,⟨Z1749,(R (R (R Z5458 u22 22) u29 29) u93 93),Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,Z4600,Z1139,Z1139⟩,⟨Z1981,(R (R Z5718 u29 29) u93 93),Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z7062 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3665,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1355 90),(R (R Z5010 u29 29) u93 93),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5820,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2843,(R Z7386 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z558 107),Z3864,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u78 Z1565 78),Z5269,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2308 45),(R Z6270 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3007 43),Z7770,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4357 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R Z5485 u22 22),Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z6725,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1183 87),Z4700,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2022,(R (R Z5734 u29 29) u93 93),Z2022,Z2022⟩,⟨Z2763,(R (R Z7184 u16 16) u74 74),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z342 87),Z3713,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1391,Z5039,Z1391,Z1391⟩,⟨(R u43 Z2218 43),Z5859,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2873,Z7456,Z2873,Z2873⟩⟩,⟨⟨(R Z612 u74 74),Z3886,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1621 u93 93),Z5294,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2331 45),Z6388,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3061⟩,⟨⟨(R u87 Z980 87),(R (R Z4515 u29 29) u93 93),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1841,(R Z5504 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2557 113),Z6779,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3559,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1200 87),Z4931,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2055,(R (R Z5750 u29 29) u93 93),Z2055,Z2055⟩,⟨Z2782,(R Z7314 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3767,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u20 Z1421 20),(R Z5210 u22 22),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u107 Z2237 107),Z6056,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),Z7554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4194 u22 22),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u128 Z1667 128),Z5311,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6476,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u20 Z1002 20),(R (R Z4532 u29 29) u93 93),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1881,Z5667,Z1881,Z1881⟩,⟨(R u113 Z2617 113),Z6823,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,Z4556,Z1124,Z1124⟩,⟨Z1949,Z5706,Z1949,Z1949⟩,⟨(R Z2680 u84 84),Z6892,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3620,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1306 u93 93),Z4998,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2083,Z5792,Z2083,Z2083⟩,⟨(R u87 Z2822 87),(R Z7368 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z522 43),Z3840,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z5257,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u107 Z2274 107),(R Z6216 u74 74),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2983,Z7674,Z2983,Z2983⟩⟩,⟨⟨Z776,Z4240,Z776,Z776⟩,⟨Z1768,(R (R (R Z5462 u22 22) u29 29) u93 93),Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z6608,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3436,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1143,Z4616,Z1143,Z1143⟩,⟨(R Z1990 u110 110),(R (R Z5722 u29 29) u93 93),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2734,Z7086,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z291 78),Z3675,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 (R Z1359 u74 74) 90),Z5021,(R u90 (R Z1359 u74 74) 90),(R u90 (R Z1359 u74 74) 90)⟩,⟨Z2155,Z5833,Z2155,Z2155⟩,⟨Z2852,Z7399,Z2852,Z2852⟩⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,⟨Z1582,Z5273,Z1582,Z1582⟩,⟨(R u45 Z2312 45),Z6296,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3018 43),Z7823,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4469 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1801 43),(R Z5490 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2529 49),Z6742,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1187 87),Z4712,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2035,(R (R Z5738 u29 29) u93 93),Z2035,Z2035⟩,⟨Z2770,(R Z7233 u74 74),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z346 87),Z3722,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1400,Z5043,Z1400,Z1400⟩,⟨(R u43 Z2224 43),Z5960,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,Z7475,Z2879,Z2879⟩⟩,⟨⟨Z616,Z4056,Z616,Z616⟩,⟨Z1630,Z5299,Z1630,Z1630⟩,⟨(R u45 Z2337 45),Z6420,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u20 Z990 20),(R (R Z4519 u29 29) u93 93),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1861,(R (R Z5653 u29 29) u93 93),Z1861,Z1861⟩,⟨(R u49 Z2579 49),Z6788,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3575,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z4935,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u8 Z2059 8),Z5755,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2787,(R Z7334 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3813,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u20 Z1431 20),(R Z5215 u22 22),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u107 Z2241 107),Z6072,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z7638,Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u110 110),Z4207,(R (R u78 (R Z720 u74 74) 78) u110 110),(R (R u78 (R Z720 u74 74) 78) u110 110)⟩,⟨Z1672,(R Z5446 u22 22),Z1672,Z1672⟩,⟨(R u128 Z2481 128),Z6488,(R u128 Z2481 128),(R u128 Z2481 128)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u20 Z1006 20),(R (R Z4537 u29 29) u93 93),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1886,Z5677,Z1886,Z1886⟩,⟨Z2639,Z6842,Z2639,Z2639⟩,(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z4568,Z1128,Z1128⟩,⟨Z1965,(R (R Z5710 u29 29) u93 93),Z1965,Z1965⟩,⟨(R u49 Z2693 49),Z6940,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1338 90),(R (R Z5002 u29 29) u93 93),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2092,Z5801,Z2092,Z2092⟩,⟨(R u87 Z2829 87),(R Z7374 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z542 107),Z3848,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1556 90),(R (R Z5261 u29 29) u93 93),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u107 Z2278 107),(R Z6246 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2988 90),Z7736,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z809,Z4248,Z809,Z809⟩,⟨Z1772,(R Z5477 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6624,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1175 87),Z4640,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1995 u110 110),(R (R Z5726 u29 29) u93 93),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2745,Z7128,Z2745,Z2745⟩⟩,⟨⟨Z300,Z3683,Z300,Z300⟩,⟨Z1365,Z5026,Z1365,Z1365⟩,⟨Z2178,Z5841,Z2178,Z2178⟩,⟨(R Z2861 u64 64),Z7405,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z3878,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1604,Z5282,Z1604,Z1604⟩,⟨(R u109 Z2322 109),Z6320,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨(R u107 Z1818 107),(R Z5495 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z6770 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1192 87),Z4732,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2047,(R (R Z5742 u29 29) u93 93),Z2047,Z2047⟩,⟨Z2774,(R Z7294 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z357 8),Z3758,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1409,Z5048,Z1409,Z1409⟩,⟨(R u107 Z2228 107),Z5984,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z2884 128),Z7502,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4078 u29 29) u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5303,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6456,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3080⟩,⟨⟨(R u20 Z994 20),(R (R Z4523 u29 29) u93 93),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1867,(R (R Z5657 u29 29) u93 93),Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6800,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R u128 Z3303 128)⟩⟩,⟨⟨⟨Z182,Z3601,Z182,Z182⟩,⟨(R u87 Z1236 87),(R Z4957 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2063,Z5759,Z2063,Z2063⟩,⟨Z2793,(R Z7339 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z446 65),Z3820,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1440 90),(R Z5219 u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2246 43),Z6116,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2957,Z7647,Z2957,Z2957⟩⟩,⟨⟨Z724,(R (R Z4211 u29 29) u93 93),Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5450 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2494 49),Z6540,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u20 Z1014 20),(R (R Z4541 u29 29) u93 93),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1890,Z5683,Z1890,Z1890⟩,⟨(R u20 Z2648 20),Z6851,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,Z4580,Z1134,Z1134⟩,⟨Z1973,(R (R Z5714 u29 29) u93 93),Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z7053 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3654,Z247,Z247⟩,⟨(R u90 Z1346 90),(R (R Z5006 u29 29) u93 93),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R Z2100 u72 72),Z5812,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2833 87),(R Z7379 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z551 107),Z3860,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u78 Z1561 78),(R (R Z5265 u29 29) u93 93),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2301 45),(R Z6254 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2993,Z7754,Z2993,Z2993⟩⟩,⟨⟨(R u78 Z816 78),(R (R (R Z4327 u22 22) u29 29) u93 93),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1779,(R Z5481 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z6684,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1179 87),Z4680,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2017,(R (R Z5730 u29 29) u93 93),Z2017,Z2017⟩,⟨(R Z2757 u22 22),Z7160,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z315,Z3707,Z315,Z315⟩,⟨Z1385,Z5033,Z1385,Z1385⟩,⟨(R (R Z2206 u74 74) u110 110),Z5854,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2867,Z7426,Z2867,Z2867⟩⟩,⟨⟨Z599,Z3882,Z599,Z599⟩,⟨(R u87 Z1615 87),Z5289,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2326 109),Z6368,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z932 u84 84),Z4504,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1830 107),(R Z5500 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),(R Z6774 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1196 87),Z4927,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2051,(R (R Z5746 u29 29) u93 93),Z2051,Z2051⟩,⟨Z2778,(R Z7301 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z365 8),Z3762,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1413,Z5053,Z1413,Z1413⟩,⟨(R u107 Z2233 107),Z6006,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2902 49),Z7534,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4086,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u128 Z1660 128),Z5307,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6466,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u20 Z998 20),(R (R Z4527 u29 29) u93 93),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1876,(R (R Z5661 u29 29) u93 93),Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z6819,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3609,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z4961 u22 22),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u8 Z2067 8),Z5768,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2809 u23 23),(R Z7353 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z474,Z3827,Z474,Z474⟩,⟨Z1446,Z5248,Z1446,Z1446⟩,⟨(R u43 Z2250 43),Z6140,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2968 u26 26),Z7654,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z747 u16 16),Z4218,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R (R (R Z5454 u22 22) u29 29) u93 93),Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6556,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z4545 u29 29) u93 93),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1913,Z5687,Z1913,Z1913⟩,⟨Z2666,Z6863,Z2666,Z2666⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1084 87),(R (R Z4550 u29 29) u93 93),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 Z1931 109),Z5700,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u84 84),Z6874,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3617,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1284 90),(R (R Z4991 u29 29) u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2078,Z5782,Z2078,Z2078⟩,⟨Z2819,(R Z7360 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3832,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1464 u84 84),Z5254,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2271 107),(R Z6188 u74 74),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2976 90),Z7667,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z773,Z4234,Z773,Z773⟩,⟨Z1754,(R (R (R Z5459 u22 22) u29 29) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6584,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,Z4604,Z1140,Z1140⟩,⟨Z1982,(R (R Z5719 u29 29) u93 93),Z1982,Z1982⟩,⟨(R u113 Z2725 113),Z7068,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3671,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 (R Z1356 u74 74) 90),(R (R Z5011 u29 29) u93 93),(R u90 (R Z1356 u74 74) 90),(R u90 (R Z1356 u74 74) 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5821,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2844,(R Z7388 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z559,Z3866,Z559,Z559⟩,⟨Z1572,Z5270,Z1572,Z1572⟩,⟨(R u45 Z2309 45),(R Z6272 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3009 43),Z7798,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4365 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5486 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z6732 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1184 87),Z4704,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2025,(R (R Z5735 u29 29) u93 93),Z2025,Z2025⟩,⟨Z2764,(R (R Z7186 u16 16) u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z343 87),Z3715,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1393,Z5040,Z1393,Z1393⟩,⟨(R u43 Z2221 43),Z5860,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2874 128),Z7462,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z613 u74 74),Z3958,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1625,Z5295,Z1625,Z1625⟩,⟨(R u45 Z2332 45),Z6396,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3067⟩,⟨⟨(R u87 Z981 87),(R (R Z4516 u29 29) u93 93),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1849,(R Z5505 u22 22),Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z6781,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3560,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨(R u8 Z2056 8),(R (R Z5751 u29 29) u93 93),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2783,(R Z7320 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3769,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u20 Z1422 20),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u107 Z2238 107),Z6064,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),Z7573,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4195 u22 22),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u128 Z1669 128),Z5312,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6480,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3098⟩,⟨⟨(R u20 Z1003 20),(R (R Z4533 u29 29) u93 93),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1882,Z5671,Z1882,Z1882⟩,⟨Z2626,Z6824,Z2626,Z2626⟩,(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,Z4558,Z1125,Z1125⟩,⟨Z1955,Z5707,Z1955,Z1955⟩,⟨Z2681,Z6895,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),Z3632,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1334 90),Z4999,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2086,Z5793,Z2086,Z2086⟩,⟨(R u87 Z2823 87),(R Z7370 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z525 43),Z3842,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R Z5258 u29 29) u93 93),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u107 Z2275 107),(R Z6236 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2984,Z7676,Z2984,Z2984⟩⟩,⟨⟨(R u78 Z804 78),Z4242,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1769,(R (R (R Z5463 u22 22) u29 29) u93 93),Z1769,Z1769⟩,⟨(R u113 Z2514 113),Z6612,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1145,Z4620,Z1145,Z1145⟩,⟨(R Z1991 u110 110),(R (R Z5723 u29 29) u93 93),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2736,Z7098,Z2736,Z2736⟩⟩,⟨⟨Z292,Z3677,Z292,Z292⟩,⟨Z1360,Z5022,Z1360,Z1360⟩,⟨Z2175,Z5834,Z2175,Z2175⟩,⟨Z2853,Z7401,Z2853,Z2853⟩⟩,⟨⟨(R Z586 u16 16),Z3875,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1591,Z5275,Z1591,Z1591⟩,⟨(R u109 Z2319 109),Z6302,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3028 107),Z7833,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4470 u29 29) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1802 43),(R Z5491 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2530 49),(R Z6758 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1188 87),Z4716,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,(R (R Z5739 u29 29) u93 93),Z2043,Z2043⟩,⟨Z2771,(R Z7251 u74 74),Z2771,Z2771⟩⟩,⟨⟨(R Z348 u72 72),Z3733,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1401,Z5044,Z1401,Z1401⟩,⟨(R u43 Z2225 43),(R Z5968 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z2880 128),Z7476,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z617 u74 74),(R Z4062 u22 22),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1636,Z5300,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6432,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u20 Z991 20),(R (R Z4520 u29 29) u93 93),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1862,(R (R Z5654 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z6794,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3578,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u8 Z1221 8),Z4936,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2060,Z5756,Z2060,Z2060⟩,⟨Z2789,(R Z7335 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z406,Z3814,Z406,Z406⟩,⟨Z1432,(R Z5216 u22 22),Z1432,Z1432⟩,⟨(R u43 Z2243 43),Z6084,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2947,Z7644,Z2947,Z2947⟩⟩,⟨⟨(R (R u78 Z721 78) u110 110),Z4208,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1678,(R Z5447 u22 22),Z1678,Z1678⟩,⟨(R Z2483 u110 110),Z6496,(R Z2483 u110 110),(R Z2483 u110 110)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u20 Z1007 20),(R (R Z4538 u29 29) u93 93),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1887,Z5680,Z1887,Z1887⟩,⟨Z2645,Z6843,Z2645,Z2645⟩,(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z4572,Z1129,Z1129⟩,⟨Z1966,(R (R Z5711 u29 29) u93 93),Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z6973,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3641,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1340 90),(R (R Z5003 u29 29) u93 93),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2097 u72 72),Z5805,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2830,(R Z7375 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z545 107),Z3854,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R Z5262 u29 29) u93 93),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨Z2294,(R Z6248 u16 16),Z2294,Z2294⟩,⟨(R u90 Z2990 90),Z7737,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z810,Z4250,Z810,Z810⟩,⟨Z1774,(R Z5478 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z6632,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1176 87),Z4644,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,(R (R Z5727 u29 29) u93 93),Z1996,Z1996⟩,⟨Z2748,Z7131,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z302 8),Z3684,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1371,Z5028,Z1371,Z1371⟩,⟨(R Z2202 u110 110),Z5843,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2864 u64 64),Z7406,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z3879,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1605,Z5283,Z1605,Z1605⟩,⟨(R u109 Z2323 109),Z6332,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4485,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1819 107),(R Z5496 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z6771 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1193 87),(R Z4922 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,(R (R Z5743 u29 29) u93 93),Z2048,Z2048⟩,⟨Z2775,(R Z7295 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z359 8),Z3759,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1410,Z5049,Z1410,Z1410⟩,⟨(R u107 Z2229 107),Z5992,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z2886 128),Z7507,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R (R Z4079 u29 29) u93 93),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5304,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6458,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u20 Z995 20),(R (R Z4524 u29 29) u93 93),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1870,(R (R Z5658 u29 29) u93 93),Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6801,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3602,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1242,(R Z4958 u22 22),Z1242,Z1242⟩,⟨(R u8 Z2064 8),Z5764,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2795,(R Z7340 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z449 65),Z3821,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1442 90),(R Z5220 u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2247 43),Z6122,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2958,Z7648,Z2958,Z2958⟩⟩,⟨⟨Z736,(R (R Z4212 u29 29) u93 93),Z736,Z736⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5451 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),Z6544,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u20 Z1015 20),(R (R Z4542 u29 29) u93 93),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u45 Z1892 45),Z5684,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,Z6856,Z2659,Z2659⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3413,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1136,Z4584,Z1136,Z1136⟩,⟨Z1975,(R (R Z5715 u29 29) u93 93),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z7054 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3656,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1348 90),(R (R Z5007 u29 29) u93 93),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2101 u72 72),Z5813,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2834,(R Z7380 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z554 107),Z3861,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z5266 u29 29) u93 93),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2303 45),(R Z6256 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,Z7755,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4328 u22 22) u29 29) u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1780,(R Z5482 u22 22),Z1780,Z1780⟩,⟨Z2522,Z6713,Z2522,Z2522⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1180 87),Z4684,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2018,(R (R Z5731 u29 29) u93 93),Z2018,Z2018⟩,⟨(R Z2759 u22 22),(R (R Z7176 u16 16) u74 74),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z318,Z3708,Z318,Z318⟩,⟨Z1388,Z5034,Z1388,Z1388⟩,⟨(R u43 Z2212 43),Z5856,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2868 128),Z7429,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z608,Z3883,Z608,Z608⟩,⟨(R u87 Z1616 87),Z5290,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2327 109),Z6372,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z936,Z4512,Z936,Z936⟩,⟨Z1833,(R Z5501 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z6775 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1197 87),Z4928,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2052,(R (R Z5747 u29 29) u93 93),Z2052,Z2052⟩,⟨Z2779,(R Z7302 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z366 8),Z3763,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u20 Z1418 20),Z5054,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u107 Z2234 107),Z6008,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2916,Z7541,Z2916,Z2916⟩⟩,⟨⟨(R u109 Z657 109),Z4116,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1661 128),Z5308,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨Z2435,Z6468,Z2435,Z2435⟩,(R u128 Z3091 128)⟩,⟨⟨(R u20 Z999 20),(R (R Z4528 u29 29) u93 93),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1877,(R (R Z5662 u29 29) u93 93),Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z6820,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3613,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z4962 u22 22),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u8 Z2068 8),Z5775,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2810 u23 23),(R Z7354 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3828,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1449,Z5249,Z1449,Z1449⟩,⟨(R u43 Z2251 43),Z6152,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2970 u26 26),Z7660,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z748 u16 16),Z4220,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R (R (R Z5455 u22 22) u29 29) u93 93),Z1742,Z1742⟩,⟨(R u113 Z2506 113),Z6560,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R (R Z4546 u29 29) u93 93),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u109 Z1918 109),Z5688,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,Z6869,Z2668,Z2668⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1093 u93 93),(R (R Z4551 u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1939,Z5701,Z1939,Z1939⟩,⟨(R Z2678 u84 84),Z6886,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3618,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1290 90),Z4994,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2080,Z5783,Z2080,Z2080⟩,⟨(R u87 Z2820 87),(R Z7362 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,⟨Z1519,Z5255,Z1519,Z1519⟩,⟨(R u107 Z2272 107),(R Z6196 u74 74),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2979 90),Z7669,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z774,Z4236,Z774,Z774⟩,⟨Z1755,(R (R (R Z5460 u22 22) u29 29) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z35,Z3433,Z35,Z35⟩,⟨Z1141,Z4608,Z1141,Z1141⟩,⟨Z1985,(R (R Z5720 u29 29) u93 93),Z1985,Z1985⟩,⟨(R u113 Z2726 113),Z7074,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z283,Z3672,Z283,Z283⟩,⟨(R u90 (R Z1357 u74 74) 90),Z5013,(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5822,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,(R Z7393 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨Z1578,Z5271,Z1578,Z1578⟩,⟨(R u45 Z2310 45),(R Z6276 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3011 43),Z7803,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4366 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1792 43),(R Z5487 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2527 49),Z6736,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1185 87),Z4706,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2028,(R (R Z5736 u29 29) u93 93),Z2028,Z2028⟩,⟨Z2768,(R Z7230 u74 74),Z2768,Z2768⟩⟩,⟨⟨Z344,Z3716,Z344,Z344⟩,⟨Z1395,Z5041,Z1395,Z1395⟩,⟨(R u43 Z2222 43),Z5862,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z2875 128),Z7463,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z614 u74 74),Z3966,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1626,Z5297,Z1626,Z1626⟩,⟨(R u45 Z2334 45),Z6404,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z982,(R (R Z4517 u29 29) u93 93),Z982,Z982⟩,⟨Z1858,(R Z5506 u22 22),Z1858,Z1858⟩,⟨Z2575,Z6785,Z2575,Z2575⟩,(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z156,Z3572,Z156,Z156⟩,⟨(R u20 (R u8 Z1218 8) 20),Z4933,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2057,(R (R Z5752 u29 29) u93 93),Z2057,Z2057⟩,⟨Z2784,(R Z7332 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3773,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1423,(R Z5213 u22 22),Z1423,Z1423⟩,⟨(R u107 Z2239 107),Z6068,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),Z7599,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z711 78),Z4205,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u128 Z1670 128),(R (R (R Z5443 u22 22) u29 29) u93 93),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6484,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3102⟩,⟨⟨(R u20 Z1004 20),(R (R Z4534 u29 29) u93 93),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1884,Z5674,Z1884,Z1884⟩,⟨Z2628,Z6825,Z2628,Z2628⟩,(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,Z4560,Z1126,Z1126⟩,⟨Z1962,(R (R Z5708 u29 29) u93 93),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6896,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1335 90),Z5000,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2087,Z5794,Z2087,Z2087⟩,⟨Z2827,(R Z7372 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z530 43),Z3845,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R Z5259 u29 29) u93 93),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u107 Z2276 107),(R Z6240 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2985 90),Z7678,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 Z806 78),Z4244,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1770,(R Z5474 u22 22),Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6616,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,Z4632,Z1146,Z1146⟩,⟨(R Z1993 u110 110),(R (R Z5724 u29 29) u93 93),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2737,Z7109,Z2737,Z2737⟩⟩,⟨⟨(R u78 Z293 78),Z3680,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1361,Z5023,Z1361,Z1361⟩,⟨Z2176,Z5836,Z2176,Z2176⟩,⟨Z2856,Z7402,Z2856,Z2856⟩⟩,⟨⟨(R Z587 u16 16),Z3876,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1594 u23 23) u29 29),Z5278,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u109 Z2320 109),Z6304,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4471 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1807,(R Z5493 u22 22),Z1807,Z1807⟩,⟨(R u49 Z2531 49),(R Z6767 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1190 87),Z4720,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2044,(R (R Z5740 u29 29) u93 93),Z2044,Z2044⟩,⟨Z2772,(R Z7253 u74 74),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z354 8),Z3735,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1407,Z5046,Z1407,Z1407⟩,⟨(R u107 Z2226 107),Z5972,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z2881 128),Z7479,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z618,(R Z4064 u22 22),Z618,Z618⟩,⟨(R (R Z1648 u16 16) u64 64),Z5301,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6452,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u20 Z992 20),(R (R Z4521 u29 29) u93 93),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1863,(R (R Z5655 u29 29) u93 93),Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6796,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3583,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u87 Z1229 87),(R Z4954 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2061,Z5757,Z2061,Z2061⟩,⟨Z2790,(R Z7337 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1433 20),(R Z5217 u22 22),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u43 Z2244 43),(R Z6108 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2949,Z7645,Z2949,Z2949⟩⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u110 110),(R (R Z4209 u29 29) u93 93),(R (R u78 (R Z722 u74 74) 78) u110 110),(R (R u78 (R Z722 u74 74) 78) u110 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5448 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z6516,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u20 Z1008 20),(R (R Z4539 u29 29) u93 93),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1888,Z5681,Z1888,Z1888⟩,⟨(R u20 Z2646 20),Z6848,(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1132,Z4576,Z1132,Z1132⟩,⟨Z1967,(R (R Z5712 u29 29) u93 93),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6976,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3644,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1342 90),(R (R Z5004 u29 29) u93 93),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2098 u72 72),Z5807,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2831 87),(R Z7377 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z547 107),Z3858,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u78 Z1559 78),(R (R Z5263 u29 29) u93 93),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2299 45),(R Z6252 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2991 90),Z7742,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z813,Z4252,Z813,Z813⟩,⟨Z1775,(R Z5479 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z6676,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1177 87),Z4648,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2002,(R (R Z5728 u29 29) u93 93),Z2002,Z2002⟩,⟨Z2751,Z7158,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z305 8),Z3686,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1383,Z5031,Z1383,Z1383⟩,⟨(R (R Z2203 u74 74) u110 110),Z5851,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R Z2865 u64 64),Z7413,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z596,Z3880,Z596,Z596⟩,⟨(R u87 Z1606 87),Z5284,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2324 109),Z6356,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u90 Z926 90),Z4487,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1827 107),(R Z5497 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z6772 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1194 87),Z4925,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2049,(R (R Z5744 u29 29) u93 93),Z2049,Z2049⟩,⟨Z2776,(R Z7297 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z360 8),Z3760,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1411,Z5050,Z1411,Z1411⟩,⟨(R u107 Z2230 107),Z5996,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,Z7522,Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4080 u29 29) u93 93),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u128 Z1655 128),Z5305,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6460,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u20 Z996 20),(R (R Z4525 u29 29) u93 93),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1873,(R (R Z5659 u29 29) u93 93),Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6811,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3603,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4959 u22 22),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2065 8),Z5765,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2801,(R Z7341 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z455 u74 74),Z3823,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u90 Z1443 90),(R Z5221 u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2248 43),Z6124,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2960,Z7650,Z2960,Z2960⟩⟩,⟨⟨Z738,Z4214,Z738,Z738⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5452 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),Z6546,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z4543 u29 29) u93 93),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u45 Z1898 45),Z5685,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2660,Z6857,Z2660,Z2660⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3415,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,Z4588,Z1137,Z1137⟩,⟨Z1976,(R (R Z5716 u29 29) u93 93),Z1976,Z1976⟩,⟨(R u113 Z2718 113),(R Z7056 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3658,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1351 90),(R (R Z5008 u29 29) u93 93),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5815,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z7381 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),Z3862,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1563 90),(R (R Z5267 u29 29) u93 93),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2306 45),(R Z6260 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3002 43),Z7759,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z822,(R Z4349 u22 22),Z822,Z822⟩,⟨Z1781,(R Z5483 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2523 49),Z6719,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3226⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1181 87),Z4688,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2020,(R (R Z5732 u29 29) u93 93),Z2020,Z2020⟩,⟨(R Z2760 u22 22),(R (R Z7178 u16 16) u74 74),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u87 Z340 87),Z3710,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1389,Z5035,Z1389,Z1389⟩,⟨(R u43 Z2213 43),Z5857,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 Z2871 128),Z7444,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z609,Z3884,Z609,Z609⟩,⟨Z1617,Z5291,Z1617,Z1617⟩,⟨(R (R u109 Z2328 109) u110 110),Z6376,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3047⟩,⟨⟨(R Z962 u23 23),(R (R Z4513 u29 29) u93 93),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1837,(R Z5502 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z6776 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z139,Z3555,Z139,Z139⟩,⟨(R u87 Z1198 87),Z4929,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u8 Z2053 8),(R (R Z5748 u29 29) u93 93),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2780,(R Z7305 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z369 8),Z3764,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1419,Z5055,Z1419,Z1419⟩,⟨(R u107 Z2235 107),Z6012,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2921 113),Z7552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4118,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 Z1664 128),Z5309,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R Z2456 u64 64),Z6472,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3093⟩,⟨⟨(R u20 Z1000 20),(R (R Z4529 u29 29) u93 93),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1878,Z5664,Z1878,Z1878⟩,⟨(R u113 Z2614 113),Z6821,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R u128 Z3309 128)⟩⟩,⟨⟨⟨Z194,Z3614,Z194,Z194⟩,⟨(R Z1278 u26 26),(R Z4963 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2069 8),Z5776,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2813 u23 23),(R Z7355 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3829,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),Z5250,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2252 43),(R (R Z6172 u16 16) u74 74),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2971 u26 26),Z7662,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z749 u16 16),Z4224,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1745,(R (R (R Z5456 u22 22) u29 29) u93 93),Z1745,Z1745⟩,⟨(R u113 Z2507 113),Z6564,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3153 u93 93)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R (R Z4547 u29 29) u93 93),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u109 Z1924 109),Z5693,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2671,Z6870,Z2671,Z2671⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1122,(R (R Z4552 u29 29) u93 93),Z1122,Z1122⟩,⟨Z1943,Z5704,Z1943,Z1943⟩,⟨(R Z2679 u84 84),Z6889,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1296,Z4997,Z1296,Z1296⟩,⟨Z2081,Z5786,Z2081,Z2081⟩,⟨Z2821,(R Z7364 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z519 43),Z3835,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z5256,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u107 Z2273 107),(R Z6204 u74 74),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2982 90),Z7673,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z775,Z4238,Z775,Z775⟩,⟨Z1756,(R (R (R Z5461 u22 22) u29 29) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6604,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z4612,Z1142,Z1142⟩,⟨Z1988,(R (R Z5721 u29 29) u93 93),Z1988,Z1988⟩,⟨Z2731,Z7076,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z290 78),Z3674,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 (R Z1358 u74 74) 90),Z5018,(R u90 (R Z1358 u74 74) 90),(R u90 (R Z1358 u74 74) 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5827,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2847,(R Z7395 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z568,Z3873,Z568,Z568⟩,⟨Z1579,Z5272,Z1579,Z1579⟩,⟨(R u45 Z2311 45),(R Z6284 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3016 43),Z7818,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4368 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1793 43),(R Z5489 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2528 49),Z6739,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1186 87),Z4708,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(R (R Z5737 u29 29) u93 93),Z2032,Z2032⟩,⟨Z2769,(R Z7232 u74 74),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z345 87),Z3719,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1397,Z5042,Z1397,Z1397⟩,⟨(R u43 Z2223 43),Z5871,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z2877 128),Z7474,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z615 u74 74),Z4054,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1627,Z5298,Z1627,Z1627⟩,⟨(R u45 Z2335 45),Z6412,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z986 u84 84),(R (R Z4518 u29 29) u93 93),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1859,(R Z5507 u22 22),Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6787,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3574,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u20 Z1219 20),Z4934,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u8 Z2058 8),Z5753,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2786,(R Z7333 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3810,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u20 Z1430 20),(R Z5214 u22 22),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u107 Z2240 107),Z6070,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z7634,Z2942,Z2942⟩⟩,⟨⟨(R (R u78 (R Z719 u74 74) 78) u110 110),Z4206,(R (R u78 (R Z719 u74 74) 78) u110 110),(R (R u78 (R Z719 u74 74) 78) u110 110)⟩,⟨(R u128 Z1671 128),(R Z5445 u22 22),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u128 Z2480 128),Z6486,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3105⟩,⟨⟨(R u20 Z1005 20),(R (R Z4536 u29 29) u93 93),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1885,Z5675,Z1885,Z1885⟩,⟨Z2633,Z6833,Z2633,Z2633⟩,(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z4566,Z1127,Z1127⟩,⟨Z1964,(R (R Z5709 u29 29) u93 93),Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z6920 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3637,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1337 90),Z5001,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2089,Z5795,Z2089,Z2089⟩,⟨(R u87 Z2828 87),(R Z7373 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z531 43),Z3847,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5260 u29 29) u93 93),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2277 107),(R Z6244 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2987 90),Z7693,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z807 78),Z4246,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1771,(R Z5475 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6620,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3447,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,Z4636,Z1147,Z1147⟩,⟨(R Z1994 u110 110),(R (R Z5725 u29 29) u93 93),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2742,Z7112,Z2742,Z2742⟩⟩,⟨⟨(R Z296 u72 72),Z3682,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1362,Z5024,Z1362,Z1362⟩,⟨Z2177,Z5837,Z2177,Z2177⟩,⟨Z2859,Z7403,Z2859,Z2859⟩⟩,⟨⟨(R Z588 u16 16),Z3877,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1603 87),Z5281,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2321 109),Z6312,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4472 u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5494 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z6769 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3515,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1191 87),Z4724,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2046,(R (R Z5741 u29 29) u93 93),Z2046,Z2046⟩,⟨Z2773,(R Z7279 u74 74),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z356 8),Z3756,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1408,Z5047,Z1408,Z1408⟩,⟨(R u107 Z2227 107),Z5976,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z2883 128),Z7483,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4077 u29 29) u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5302,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6454,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u20 Z993 20),(R (R Z4522 u29 29) u93 93),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1866,(R (R Z5656 u29 29) u93 93),Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6798,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z176,Z3598,Z176,Z176⟩,⟨(R u87 Z1231 87),(R (R (R Z4955 u22 22) u29 29) u93 93),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u8 Z2062 8),Z5758,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2792,(R Z7338 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z423 1),Z3817,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1436 u26 26),(R Z5218 u22 22),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u43 Z2245 43),Z6112,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2952,Z7646,Z2952,Z2952⟩⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u110 110),(R (R Z4210 u29 29) u93 93),(R (R u78 (R Z723 u74 74) 78) u110 110),(R (R u78 (R Z723 u74 74) 78) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5449 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2492 49),Z6536,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u20 Z1009 20),(R (R Z4540 u29 29) u93 93),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1889,Z5682,Z1889,Z1889⟩,⟨(R u20 Z2647 20),Z6850,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,Z4578,Z1133,Z1133⟩,⟨Z1969,(R (R Z5713 u29 29) u93 93),Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z7022,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z244,Z3649,Z244,Z244⟩,⟨(R u90 Z1344 90),(R (R Z5005 u29 29) u93 93),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2099 u72 72),Z5809,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2832 87),(R Z7378 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z548 107),Z3859,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1560,(R (R Z5264 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u45 Z2300 45),(R Z6253 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2992 90),Z7748,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z815 78),(R (R (R Z4325 u22 22) u29 29) u93 93),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1778,(R Z5480 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z6680,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1178 87),Z4676,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2006,(R (R Z5729 u29 29) u93 93),Z2006,Z2006⟩,⟨(R Z2756 u22 22),Z7159,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u8 Z309 8),Z3688,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1384,Z5032,Z1384,Z1384⟩,⟨(R (R Z2204 u74 74) u110 110),Z5853,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R Z2866 u64 64),Z7424,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z597,Z3881,Z597,Z597⟩,⟨(R u87 Z1607 87),Z5288,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2325 109),Z6364,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u90 Z927 90),Z4496,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1828 107),(R Z5498 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R Z6773 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1195 87),(R (R Z4926 u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2050,(R (R Z5745 u29 29) u93 93),Z2050,Z2050⟩,⟨Z2777,(R Z7299 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z363 8),Z3761,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1412,Z5051,Z1412,Z1412⟩,⟨(R u107 Z2232 107),Z6000,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2893,Z7526,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4084,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u128 Z1658 128),Z5306,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6464,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u20 Z997 20),(R (R Z4526 u29 29) u93 93),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1875,(R (R Z5660 u29 29) u93 93),Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6812,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3604,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1254,(R Z4960 u22 22),Z1254,Z1254⟩,⟨Z2066,Z5766,Z2066,Z2066⟩,⟨Z2804,(R Z7343 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z463,Z3826,Z463,Z463⟩,⟨Z1445,(R (R Z5247 u29 29) u93 93),Z1445,Z1445⟩,⟨(R u43 Z2249 43),Z6132,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2963,Z7652,Z2963,Z2963⟩⟩,⟨⟨(R Z746 u16 16),Z4216,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5453 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),Z6552,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z4544 u29 29) u93 93),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u45 Z1904 45),Z5686,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,Z6858,Z2662,Z2662⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3417,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,Z4592,Z1138,Z1138⟩,⟨Z1979,(R (R Z5717 u29 29) u93 93),Z1979,Z1979⟩,⟨(R u113 Z2719 113),(R Z7057 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3660,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 (R Z1354 u74 74) 90),(R (R Z5009 u29 29) u93 93),(R u90 (R Z1354 u74 74) 90),(R u90 (R Z1354 u74 74) 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5816,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R Z7383 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z557 107),Z3863,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5268,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2307 45),(R Z6264 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3005 43),Z7763,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4351 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1782,(R Z5484 u22 22),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6722,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3491,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u87 Z1182 87),Z4696,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2021,(R (R Z5733 u29 29) u93 93),Z2021,Z2021⟩,⟨Z2762,(R (R Z7180 u16 16) u74 74),Z2762,Z2762⟩⟩,⟨⟨Z341,Z3712,Z341,Z341⟩,⟨Z1390,Z5038,Z1390,Z1390⟩,⟨(R u43 Z2214 43),Z5858,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,Z7448,Z2872,Z2872⟩⟩,⟨⟨Z610,Z3885,Z610,Z610⟩,⟨(R u87 Z1618 87),Z5292,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),Z6384,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3052⟩,⟨⟨(R u87 Z979 87),(R (R Z4514 u29 29) u93 93),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1840,(R Z5503 u22 22),Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R Z6777 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z141,Z3557,Z141,Z141⟩,⟨(R u87 Z1199 87),Z4930,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2054,(R (R Z5749 u29 29) u93 93),Z2054,Z2054⟩,⟨Z2781,(R Z7308 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z372 8),Z3765,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1420,Z5056,Z1420,Z1420⟩,⟨(R u107 Z2236 107),Z6044,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2924 113),Z7553,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4193 u22 22),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u128 Z1666 128),Z5310,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R Z2457 u16 16),Z6474,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u20 Z1001 20),(R (R Z4530 u29 29) u93 93),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨(R u113 Z2616 113),Z6822,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3615,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z4964 u22 22),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2076,Z5777,Z2076,Z2076⟩,⟨Z2816,(R Z7357 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z483 u26 26),Z3830,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1452 90),Z5252,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2269 107),(R Z6180 u74 74),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2972 u26 26),Z7663,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z750,Z4230,Z750,Z750⟩,⟨Z1748,(R (R (R Z5457 u22 22) u29 29) u93 93),Z1748,Z1748⟩,⟨(R u113 Z2508 113),Z6572,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3158⟩,⟨⟨(R u87 Z1071 87),(R (R Z4548 u29 29) u93 93),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1925 109),Z5694,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2675,Z6871,Z2675,Z2675⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38893 ok38893)

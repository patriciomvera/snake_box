import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32123 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 212283) (lf 9023990731434034) (lf 3589)) (node (lf 14645746219) (lf 25010140206) (lf 14645746219) (lf 14645746219)) (node (lf 5912387943877872708) (lf 16522784849966) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31332864681) (lf 15961199507464) (lf 31332864681) (lf 31332864681))) (node (node (lf 13766479907972) (lf 197999) (lf 13766479907972) (lf 13766479907972)) (node (lf 16518490709160) (lf 53540940) (lf 16518490709160) (lf 16518490709160)) (node (lf 13040393805) (lf 15418158792762) (lf 13040393805) (lf 13040393805)) (node (lf 8953355324476622) (lf 8596276678510612) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 28493292676) (lf 32263453726) (lf 28493292676) (lf 28493292676)) (node (lf 16255315509) (lf 7261196016713758) (lf 16255315509) (lf 16255315509)) (node (lf 31769177) (lf 32267890772) (lf 31769177) (lf 31769177)) (node (lf 64874167) (lf 16377276037156) (lf 64874167) (lf 64874167))) (node (node (lf 31050256007) (lf 32267929172) (lf 31050256007) (lf 31050256007)) (node (lf 17062194719) (lf 14041354377256) (lf 17062194719) (lf 17062194719)) (node (lf 117443) (lf 32804497468) (lf 117443) (lf 117443)) (node (lf 34560926401) (lf 27938289706) (lf 34560926401) (lf 34560926401)))) (node (node (node (lf 83591) (lf 209221) (lf 8601229312710712) (lf 83591)) (node (lf 6589009423) (lf 58769460) (lf 6589009423) (lf 6589009423)) (node (lf 8177645701663940) (lf 15418152481844) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248651) (lf 9021511193108488) (lf 62248651) (lf 62248651))) (node (node (lf 105093) (lf 219513) (lf 105093) (lf 105093)) (node (lf 16655124874386) (lf 123000) (lf 16655124874386) (lf 16655124874386)) (node (lf 32405562061) (lf 14044575602752) (lf 32405562061) (lf 32405562061)) (node (lf 34557254377) (lf 14313536387092) (lf 34557254377) (lf 34557254377))) (node (node (lf 49100427) (lf 15416559452206) (lf 49100427) (lf 49100427)) (node (lf 50426550) (lf 7895889108576286) (lf 50426550) (lf 50426550)) (node (lf 128735) (lf 15348101308424) (lf 128735) (lf 128735)) (node (lf 128635) (lf 9023988852385828) (lf 128635) (lf 128635))) (node (node (lf 14103629321) (lf 34142485624) (lf 14103629321) (lf 14103629321)) (node (lf 17070641) (lf 7259960945171500) (lf 17070641) (lf 17070641)) (node (lf 27576901) (lf 5851894024521736) (lf 27576901) (lf 27576901)) (node (lf 198921) (lf 16248963387434) (lf 198921) (lf 198921)))) (node (node (node (lf 39129733) (lf 221525) (lf 16383181627452) (lf 39129733)) (node (lf 32124526247) (lf 25818595386) (lf 32124526247) (lf 32124526247)) (node (lf 11687544482993220) (lf 17484844941364) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 32408721069) (lf 15962004804622) (lf 32408721069) (lf 32408721069))) (node (node (lf 11978432910470) (lf 51199006) (lf 11978432910470) (lf 11978432910470)) (node (lf 15718443557) (lf 11840987879454) (lf 15718443557) (lf 15718443557)) (node (lf 6128983214411523092) (lf 17480549988416) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 124531) (lf 22027981860) (lf 124531) (lf 124531))) (node (node (lf 20003) (lf 15417633194038) (lf 20003) (lf 20003)) (node (lf 8740173357) (lf 7189591663598632) (lf 8740173357) (lf 8740173357)) (node (lf 59095765) (lf 29973575716) (lf 59095765) (lf 59095765)) (node (lf 6849983639570143292) (lf 8597653483974694) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 23800925833) (lf 41482270) (lf 23800925833) (lf 23800925833)) (node (lf 102083) (lf 13767012290604) (lf 102083) (lf 102083)) (node (lf 64342693) (lf 8314937528044552) (lf 64342693) (lf 64342693)) (node (lf 208165) (lf 16378886649904) (lf 208165) (lf 208165)))) (node (node (node (lf 43848327) (lf 197987) (lf 17620136927294) (lf 43848327)) (node (lf 12868137) (lf 50393152) (lf 12868137) (lf 12868137)) (node (lf 106063) (lf 15417621921846) (lf 106063) (lf 106063)) (node (lf 12886153764576302) (lf 16374323247118) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 75283) (lf 58769443) (lf 75283) (lf 75283)) (node (lf 5586648824694721558) (lf 21238933534) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126681) (lf 7895482965728332) (lf 126681) (lf 126681)) (node (lf 16807930421) (lf 8597240898675748) (lf 16807930421) (lf 16807930421))) (node (node (lf 11842341913732) (lf 32263471168) (lf 11842341913732) (lf 11842341913732)) (node (lf 8740697631) (lf 7261197358891048) (lf 8740697631) (lf 8740697631)) (node (lf 6345578553394901072) (lf 28374507562) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17626477227230) (lf 23638597674) (lf 17626477227230) (lf 17626477227230))) (node (node (lf 8174891678910600) (lf 34135407656) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8036632260609156) (lf 6768204634420270) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60657319) (lf 8315624722817032) (lf 60657319) (lf 60657319)) (node (lf 208177) (lf 8601228238968880) (lf 208177) (lf 208177))))) (node (node (node (node (lf 5639) (lf 199997) (lf 15967641958456) (lf 5639)) (node (lf 14645746213) (lf 27694505006) (lf 14645746213) (lf 14645746213)) (node (lf 31327621831) (lf 32257929262) (lf 31327621831) (lf 31327621831)) (node (lf 8460291869348008) (lf 17610473240584) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 71179) (lf 205711) (lf 71179) (lf 71179)) (node (lf 15449483827) (lf 63020110) (lf 15449483827) (lf 15449483827)) (node (lf 13040392777) (lf 17487008169018) (lf 13040392777) (lf 13040392777)) (node (lf 8953355323415726) (lf 12114507882516) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 41758343) (lf 13770111881256) (lf 41758343) (lf 41758343)) (node (lf 8739121705) (lf 13215377424414) (lf 8739121705) (lf 8739121705)) (node (lf 59093705) (lf 32271036512) (lf 59093705) (lf 59093705)) (node (lf 17487962426550) (lf 7331840444631076) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 8104935117636742) (lf 32271074912) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 98881) (lf 16521172658216) (lf 98881) (lf 98881)) (node (lf 118467) (lf 34418262076) (lf 118467) (lf 118467)) (node (lf 34560663744) (lf 32779565098) (lf 34560663744) (lf 34560663744)))) (node (node (node (lf 99979) (lf 212301) (lf 31703727164) (lf 99979)) (node (lf 14911036943) (lf 66649140) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701663880) (lf 25802342452) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 121453) (lf 8601222870259720) (lf 121453) (lf 121453))) (node (node (lf 20717063) (lf 212349) (lf 20717063) (lf 20717063)) (node (lf 7664330261) (lf 66649208) (lf 7664330261) (lf 7664330261)) (node (lf 16522794081484) (lf 14182014557248) (lf 16522794081484) (lf 16522794081484)) (node (lf 34557254321) (lf 17612083853332) (lf 34557254321) (lf 34557254321))) (node (node (lf 81439) (lf 25007256628) (lf 81439) (lf 81439)) (node (lf 95803) (lf 16522780655646) (lf 95803) (lf 95803)) (node (lf 108187) (lf 15352396292104) (lf 108187) (lf 108187)) (node (lf 66975475) (lf 16240104985638) (lf 66975475) (lf 66975475))) (node (node (lf 7661177353) (lf 23395327006) (lf 7661177353) (lf 7661177353)) (node (lf 33849913) (lf 23117981740) (lf 33849913) (lf 33849913)) (node (lf 28625445) (lf 11288263542792) (lf 28625445) (lf 28625445)) (node (lf 199957) (lf 17623895037994) (lf 199957) (lf 199957)))) (node (node (node (lf 84613) (lf 218455) (lf 16798721298492) (lf 84613)) (node (lf 31990046374) (lf 28502960186) (lf 31990046374) (lf 31990046374)) (node (lf 54893259) (lf 32567348) (lf 54893259) (lf 54893259)) (node (lf 16524545476812) (lf 8597100506931214) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 14179607584390) (lf 51207214) (lf 14179607584390) (lf 14179607584390)) (node (lf 15719492117) (lf 7048852832017438) (lf 15719492117) (lf 15719492117)) (node (lf 7755433910044820) (lf 14045649344584) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65923827) (lf 16377276027940) (lf 65923827) (lf 65923827))) (node (node (lf 85667) (lf 13219146793018) (lf 85667) (lf 85667)) (node (lf 16793237037) (lf 11979769011240) (lf 16793237037) (lf 16793237037)) (node (lf 113365) (lf 15348109172774) (lf 113365) (lf 113365)) (node (lf 6849983638762731580) (lf 15965226039334) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 31317118601) (lf 44066856) (lf 31317118601) (lf 31317118601)) (node (lf 5840189336936548930) (lf 16521173706796) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 29151847) (lf 12662652032008) (lf 29151847) (lf 29151847)) (node (lf 204071) (lf 16241447173168) (lf 204071) (lf 204071)))) (node (node (node (lf 52240007) (lf 209251) (lf 9021519246172228) (lf 52240007)) (node (lf 25950510765) (lf 27701320776) (lf 25950510765) (lf 25950510765)) (node (lf 6020685853485730830) (lf 17479207809078) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32409245359) (lf 14312731081742) (lf 32409245359) (lf 32409245359))) (node (node (lf 47000211) (lf 123043) (lf 47000211) (lf 47000211)) (node (lf 24878343831) (lf 8949358694788126) (lf 24878343831) (lf 24878343831)) (node (lf 108183) (lf 15420574711884) (lf 108183) (lf 108183)) (node (lf 32946899156) (lf 6908803342692388) (lf 32946899156) (lf 32946899156))) (node (node (lf 15691169481860) (lf 17480969944128) (lf 15691169481860) (lf 15691169481860)) (node (lf 17062723127) (lf 13216720650280) (lf 17062723127) (lf 17062723127)) (node (lf 17622443342040) (lf 32804497450) (lf 17622443342040) (lf 17622443342040)) (node (lf 131713) (lf 16241447165994) (lf 131713) (lf 131713))) (node (node (lf 7931189803) (lf 25009615916) (lf 7931189803) (lf 7931189803)) (node (lf 60658375) (lf 7190829419495470) (lf 60658375) (lf 60658375)) (node (lf 16267907625) (lf 8597237140579336) (lf 16267907625) (lf 16267907625)) (node (lf 211253) (lf 8597655094587442) (lf 211253) (lf 211253))))) (node (node (node (node (lf 4650039322884967428) (lf 205119) (lf 17616915691576) (lf 4650039322884967428)) (node (lf 62216869) (lf 34136980526) (lf 62216869) (lf 62216869)) (node (lf 31327621829) (lf 17478134069294) (lf 31327621829) (lf 31327621829)) (node (lf 120427) (lf 16785836375048) (lf 120427) (lf 120427))) (node (node (lf 19682827) (lf 205173) (lf 19682827) (lf 19682827)) (node (lf 5516420955041973266) (lf 63023188) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 28105874121) (lf 7895069038252096) (lf 28105874121) (lf 28105874121)) (node (lf 32409246417) (lf 12251946837012) (lf 32409246417) (lf 32409246417))) (node (node (lf 81563) (lf 32263458856) (lf 81563) (lf 81563)) (node (lf 10981929802819624) (lf 13765133242398) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 42571) (lf 17484844953696) (lf 42571) (lf 42571)) (node (lf 16271069753) (lf 9021514951204900) (lf 16271069753) (lf 16271069753))) (node (node (lf 7661178405) (lf 30115952736) (lf 7661178405) (lf 7661178405)) (node (lf 17331158589) (lf 8952246255009832) (lf 17331158589) (lf 17331158589)) (node (lf 120483) (lf 17624968783955) (lf 120483) (lf 120483)) (node (lf 199555) (lf 31703727146) (lf 199555) (lf 199555)))) (node (node (node (lf 68101) (lf 213327) (lf 14319978842172) (lf 68101)) (node (lf 8468059663) (lf 27428165686) (lf 8468059663) (lf 8468059663)) (node (lf 54368971) (lf 15421642156084) (lf 54368971) (lf 54368971)) (node (lf 16805829165) (lf 10189557213198) (lf 16805829165) (lf 16805829165))) (node (node (lf 10615537167) (lf 210303) (lf 10615537167) (lf 10615537167)) (node (lf 15719492147) (lf 6766965536346142) (lf 15719492147) (lf 15719492147)) (node (lf 58963) (lf 15418964099136) (lf 58963) (lf 58963)) (node (lf 32407659185) (lf 6203878945082404) (lf 32407659185) (lf 32407659185))) (node (node (lf 29838095510) (lf 28505319476) (lf 29838095510) (lf 29838095510)) (node (lf 8471209515) (lf 32253736990) (lf 8471209515) (lf 8471209515)) (node (lf 8811378329097370) (lf 17611278558734) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 65918651) (lf 7330466323521574) (lf 65918651) (lf 65918651))) (node (node (lf 14107828777) (lf 25811255326) (lf 14107828777) (lf 14107828777)) (node (lf 50688176) (lf 7260510700989484) (lf 50688176) (lf 50688176)) (node (lf 62247653) (lf 8314800089090056) (lf 62247653) (lf 62247653)) (node (lf 215327) (lf 12668022321200) (lf 215327) (lf 215327)))) (node (node (node (lf 51726981) (lf 218459) (lf 17623895038012) (lf 51726981)) (node (lf 31989779598) (lf 48822330) (lf 31989779598) (lf 31989779598)) (node (lf 54893253) (lf 7471893155181622) (lf 54893253) (lf 54893253)) (node (lf 16317982808236) (lf 7331012858114062) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 25103) (lf 48842298) (lf 25103) (lf 25103)) (node (lf 5552520258781464596) (lf 11978426833950) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 61017) (lf 16522791665736) (lf 61017) (lf 61017)) (node (lf 8813030826419378) (lf 12116655366180) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 13569905189) (lf 25007288378) (lf 13569905189) (lf 13569905189)) (node (lf 16793233965) (lf 22580062248) (lf 16793233965) (lf 16793233965)) (node (lf 65119) (lf 28366102570) (lf 65119) (lf 65119)) (node (lf 6886012574028586078) (lf 17614499772454) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 24874666633) (lf 26887622696) (lf 24874666633) (lf 24874666633)) (node (lf 28642218693) (lf 15416280793132) (lf 28642218693) (lf 28642218693)) (node (lf 29150759) (lf 15961199498248) (lf 29150759) (lf 29150759)) (node (lf 199979) (lf 8176266991667248) (lf 199979) (lf 199979)))) (node (node (node (lf 70153) (lf 204137) (lf 9023993147353156) (lf 70153)) (node (lf 32397157039) (lf 52490312) (lf 32397157039) (lf 32397157039)) (node (lf 32132402831) (lf 13219135520826) (lf 32132402831) (lf 32132402831)) (node (lf 34288819919) (lf 9021511998414862) (lf 34288819919) (lf 34288819919))) (node (node (lf 76309) (lf 61507) (lf 76309) (lf 76309)) (node (lf 24608853655) (lf 7260783699850270) (lf 24608853655) (lf 24608853655)) (node (lf 102039) (lf 27412983884) (lf 102039) (lf 102039)) (node (lf 32946899156) (lf 8386546981433380) (lf 32946899156) (lf 32946899156))) (node (node (lf 5299825684777029154) (lf 14595960645708) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8471211567) (lf 7895065817026600) (lf 8471211567) (lf 8471211567)) (node (lf 54885) (lf 15972895346736) (lf 54885) (lf 54885)) (node (lf 17347441249) (lf 16241715602474) (lf 17347441249) (lf 17347441249))) (node (node (lf 5372024290913567754) (lf 27693980716) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 60657287) (lf 16518489866286) (lf 60657287) (lf 60657287)) (node (lf 6489412817325690920) (lf 8175436989231112) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 210231) (lf 16241715607602) (lf 210231) (lf 210231))))) (node (node (node (node (lf 83589) (lf 198981) (lf 9020693001832504) (lf 83589)) (node (lf 8468586027) (lf 52465716) (lf 8468586027) (lf 8468586027)) (node (lf 31329723081) (lf 24460160052) (lf 31329723081) (lf 31329723081)) (node (lf 29152811) (lf 8177086256685064) (lf 29152811) (lf 29152811))) (node (node (lf 53288587) (lf 213369) (lf 53288587) (lf 53288587)) (node (lf 32664020627) (lf 63029344) (lf 32664020627) (lf 32664020627)) (node (lf 32401366729) (lf 8950600208781376) (lf 32401366729) (lf 32401366729)) (node (lf 32409244337) (lf 12664264224788) (lf 32409244337) (lf 32409244337))) (node (node (lf 41760403) (lf 17477338463272) (lf 41760403) (lf 41760403)) (node (lf 10985779033827368) (lf 8950870523287582) (lf 10985779033827368) (lf 10985779033827368)) (node (lf 113355) (lf 34154282108) (lf 113355) (lf 113355)) (node (lf 6777925770117427256) (lf 9023164218658852) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 6587436553) (lf 63014524) (lf 6587436553) (lf 6587436553)) (node (lf 17331158577) (lf 22581145640) (lf 17331158577) (lf 17331158577)) (node (lf 8530729332999330) (lf 8172550771186696) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 205711) (lf 17618526308394) (lf 205711) (lf 205711)))) (node (node (node (lf 9710085) (lf 212309) (lf 16793889441852) (lf 9710085)) (node (lf 14914706983) (lf 63007798) (lf 14914706983) (lf 14914706983)) (node (lf 105037) (lf 17483234322484) (lf 105037) (lf 105037)) (node (lf 12815647313008684) (lf 7329638468569102) (lf 12815647313008684) (lf 12815647313008684))) (node (node (lf 23529856647) (lf 217471) (lf 23529856647) (lf 23529856647)) (node (lf 8202250789) (lf 6133921711937566) (lf 8202250789) (lf 8202250789)) (node (lf 108179) (lf 32262649920) (lf 108179) (lf 108179)) (node (lf 8495820645179568) (lf 8385310030842916) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 33311) (lf 42793012) (lf 33311) (lf 33311)) (node (lf 33603544218) (lf 6415535471877160) (lf 33603544218) (lf 33603544218)) (node (lf 32817757) (lf 29973566500) (lf 32817757) (lf 32817757)) (node (lf 17346914877) (lf 12666679619622) (lf 17346914877) (lf 17346914877))) (node (node (lf 24874667685) (lf 28495620126) (lf 24874667685) (lf 24874667685)) (node (lf 34410426544) (lf 12530062748716) (lf 34410426544) (lf 34410426544)) (node (lf 64346853) (lf 6485350165793800) (lf 64346853) (lf 64346853)) (node (lf 199973) (lf 13492657616944) (lf 199973) (lf 199973)))) (node (node (node (lf 10231303) (lf 215393) (lf 15969252575294) (lf 10231303)) (node (lf 8737021481) (lf 27699223616) (lf 8737021481) (lf 8737021481)) (node (lf 58038981) (lf 13218599698486) (lf 58038981) (lf 58038981)) (node (lf 17074789935) (lf 13488094214158) (lf 17074789935) (lf 17074789935))) (node (node (lf 41481) (lf 52528712) (lf 41481) (lf 41481)) (node (lf 8470687271) (lf 14589757515806) (lf 8470687271) (lf 8470687271)) (node (lf 60951) (lf 32264745032) (lf 60951) (lf 60951)) (node (lf 15733664309) (lf 8315628480913444) (lf 15733664309) (lf 15733664309))) (node (node (lf 5263726380768838660) (lf 14182024780864) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 11126790997698604) (lf 7894103744345128) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 130783) (lf 55343146) (lf 130783) (lf 130783)) (node (lf 34560931575) (lf 9023164487094310) (lf 34560931575) (lf 34560931575))) (node (node (lf 31321318057) (lf 30108860456) (lf 31321318057) (lf 31321318057)) (node (lf 30791801541) (lf 23118016556) (lf 30791801541) (lf 30791801541)) (node (lf 61198023) (lf 12112897269768) (lf 61198023) (lf 61198023)) (node (lf 208171) (lf 8317829114798128) (lf 208171) (lf 208171)))) (node (node (node (lf 9293627404848132) (lf 200045) (lf 9023448223373416) (lf 9293627404848132)) (node (lf 32397157033) (lf 28507678796) (lf 32397157033) (lf 32397157033)) (node (lf 8389164252630158) (lf 14181209250874) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288293551) (lf 6203739358644244) (lf 34288293551) (lf 34288293551))) (node (node (lf 9716666117399556) (lf 66684542) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 16929735396502) (lf 12803061609502) (lf 16929735396502) (lf 16929735396502)) (node (lf 25473621) (lf 15420844195918) (lf 25473621) (lf 25473621)) (node (lf 31254071) (lf 13491047004196) (lf 31254071) (lf 31254071))) (node (node (lf 24607806119) (lf 27431596108) (lf 24607806119) (lf 24607806119)) (node (lf 17062196783) (lf 7262021992618024) (lf 17062196783) (lf 17062196783)) (node (lf 6381115388755739682) (lf 29985120316) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17346916929) (lf 16242520911914) (lf 17346916929) (lf 17346916929))) (node (node (lf 8200149547) (lf 45150252) (lf 8200149547) (lf 8200149547)) (node (lf 10890807817) (lf 7895478939196462) (lf 10890807817) (lf 10890807817)) (node (lf 32407670441) (lf 9019861925654536) (lf 32407670441) (lf 32407670441)) (node (lf 220471) (lf 16791473519666) (lf 220471) (lf 220471)))))) (node (node (node (node (node (lf 5637) (lf 215355) (lf 24712345656) (lf 5637)) (node (lf 8200149541) (lf 25815449646) (lf 8200149541) (lf 8200149541)) (node (lf 5912387943877872648) (lf 15416548180014) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32407655081) (lf 16236078462984) (lf 32407655081) (lf 32407655081))) (node (node (lf 13766479907972) (lf 201071) (lf 13766479907972) (lf 13766479907972)) (node (lf 16518490708136) (lf 34144844876) (lf 16518490708136) (lf 16518490708136)) (node (lf 21274189) (lf 15418159841338) (lf 21274189) (lf 21274189)) (node (lf 8953355324476590) (lf 9018489146722324) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 14433815) (lf 22591334440) (lf 14433815) (lf 14433815)) (node (lf 8739122729) (lf 7472302250819614) (lf 8739122729) (lf 8739122729)) (node (lf 31765065) (lf 32267892820) (lf 31765065) (lf 31765065)) (node (lf 66973415) (lf 16789594470436) (lf 66973415) (lf 66973415))) (node (node (lf 6415535501558918) (lf 28505337940) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062190623) (lf 8950871865464872) (lf 17062190623) (lf 17062190623)) (node (lf 117411) (lf 34393335356) (lf 117411) (lf 117411)) (node (lf 34560918209) (lf 31165806634) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 99975) (lf 213321) (lf 9023441780922424) (lf 99975)) (node (lf 14911036967) (lf 122932) (lf 14911036967) (lf 14911036967)) (node (lf 7614145052117128) (lf 24997033012) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65920747) (lf 8319473013542920) (lf 65920747) (lf 65920747))) (node (node (lf 105133) (lf 199555) (lf 105133) (lf 105133)) (node (lf 8527424342803602) (lf 123004) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32405562057) (lf 8950875086690368) (lf 32405562057) (lf 32405562057)) (node (lf 32408720081) (lf 15962810120212) (lf 32408720081) (lf 32408720081))) (node (node (lf 79509) (lf 32263461934) (lf 79509) (lf 79509)) (node (lf 48589992) (lf 16521170036766) (lf 48589992) (lf 48589992)) (node (lf 114331) (lf 28355622920) (lf 114331) (lf 114331)) (node (lf 33356411) (lf 12116920652838) (lf 33356411) (lf 33356411))) (node (node (lf 7663276581) (lf 34142485628) (lf 7663276581) (lf 7663276581)) (node (lf 33849917) (lf 12804923353132) (lf 33849917) (lf 33849917)) (node (lf 27576869) (lf 11288258824200) (lf 27576869) (lf 27576869)) (node (lf 206089) (lf 17623358165034) (lf 206089) (lf 206089)))) (node (node (node (lf 43324037) (lf 210263) (lf 17620136927292) (lf 43324037)) (node (lf 32124526223) (lf 26892341306) (lf 32124526223) (lf 32124526223)) (node (lf 11688643994620996) (lf 62976052) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 32408718029) (lf 16236883760142) (lf 32408718029) (lf 32408718029))) (node (node (lf 14177456166022) (lf 51204136) (lf 14177456166022) (lf 14177456166022)) (node (lf 15718443541) (lf 6415534129699870) (lf 15718443541) (lf 15718443541)) (node (lf 32940337813) (lf 7895344989902920) (lf 32940337813) (lf 32940337813)) (node (lf 30729779) (lf 14315683861540) (lf 30729779) (lf 30729779))) (node (node (lf 22051) (lf 15419383005238) (lf 22051) (lf 22051)) (node (lf 16794286651) (lf 7259960408300584) (lf 16794286651) (lf 16794286651)) (node (lf 59095757) (lf 15972892200996) (lf 59095757) (lf 59095757)) (node (lf 6849983639570135100) (lf 22296426534) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 31319216807) (lf 34132786206) (lf 31319216807) (lf 31319216807)) (node (lf 104131) (lf 16520099960876) (lf 104131) (lf 104131)) (node (lf 60132005) (lf 8385306272746504) (lf 60132005) (lf 60132005)) (node (lf 197927) (lf 16791205083184) (lf 197927) (lf 197927)))) (node (node (node (lf 52236935) (lf 200035) (lf 16799258171454) (lf 52236935)) (node (lf 17064493) (lf 50395200) (lf 17064493) (lf 17064493)) (node (lf 14919441935) (lf 15417622970422) (lf 14919441935) (lf 14919441935)) (node (lf 12886153763527726) (lf 16786641680398) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 6040083) (lf 58803808) (lf 6040083) (lf 6040083)) (node (lf 5588619561984091158) (lf 6556821374921758) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111255) (lf 16520376785996) (lf 111255) (lf 111255)) (node (lf 6705727369736931380) (lf 9019453366887460) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 15691170269858) (lf 26222850112) (lf 15691170269858) (lf 15691170269858)) (node (lf 17062723131) (lf 7894516061208616) (lf 17062723131) (lf 17062723131)) (node (lf 34553049809) (lf 31193878570) (lf 34553049809) (lf 34553049809)) (node (lf 17626477223134) (lf 13492657610794) (lf 17626477223134) (lf 17626477223134))) (node (node (lf 8175441434724488) (lf 23398997036) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 8036632797480068) (lf 7894104549651502) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 8671741968485542) (lf 8597099701624840) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 197939) (lf 9023440707180592) (lf 197939) (lf 197939))))) (node (node (node (node (lf 9735) (lf 203069) (lf 16242520913976) (lf 9735)) (node (lf 46488229) (lf 30110433326) (lf 46488229) (lf 46488229)) (node (lf 28104298121) (lf 32257931310) (lf 28104298121) (lf 28104298121)) (node (lf 16042568028328) (lf 13487288908808) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 11279883) (lf 209263) (lf 11279883) (lf 11279883)) (node (lf 15450533427) (lf 54063182) (lf 15450533427) (lf 15450533427)) (node (lf 21273161) (lf 24997064762) (lf 21273161) (lf 21273161)) (node (lf 8953285932850350) (lf 12114508406804) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 48053911) (lf 14044989790248) (lf 48053911) (lf 48053911)) (node (lf 16257413685) (lf 13215378472990) (lf 16257413685) (lf 16257413685)) (node (lf 47691) (lf 32271038560) (lf 47691) (lf 47691)) (node (lf 16271600233) (lf 8176265381054500) (lf 16271600233) (lf 16271600233))) (node (node (lf 8104935922943110) (lf 30107562080) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740698681) (lf 16522783277096) (lf 8740698681) (lf 8740698681)) (node (lf 118435) (lf 34393335358) (lf 118435) (lf 118435)) (node (lf 34560655552) (lf 34393323562) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 83603) (lf 216397) (lf 31972686908) (lf 83603)) (node (lf 8468059687) (lf 25012237366) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701662856) (lf 32264720436) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16805844557) (lf 9023435338471432) (lf 16805844557) (lf 16805844557))) (node (node (lf 12336655) (lf 213919) (lf 12336655) (lf 12336655)) (node (lf 15718443571) (lf 66649212) (lf 15718443571) (lf 15718443571)) (node (lf 16522794081480) (lf 14594330372160) (lf 16522794081480) (lf 16522794081480)) (node (lf 32408707761) (lf 16787446987796) (lf 32408707761) (lf 32408707761))) (node (node (lf 16530967) (lf 25812566068) (lf 16530967) (lf 16530967)) (node (lf 8471737907) (lf 15414400696350) (lf 8471737907) (lf 8471737907)) (node (lf 128715) (lf 15972884860936) (lf 128715) (lf 128715)) (node (lf 66975467) (lf 6486041387098150) (lf 66975467) (lf 66975467))) (node (node (lf 14107824677) (lf 41445406) (lf 14107824677) (lf 14107824677)) (node (lf 33849905) (lf 6556823253969964) (lf 33849905) (lf 33849905)) (node (lf 30722629) (lf 6907425195051016) (lf 30722629) (lf 30722629)) (node (lf 205077) (lf 17624968783914) (lf 205077) (lf 205077)))) (node (node (node (lf 100997) (lf 210267) (lf 17623358165052) (lf 100997)) (node (lf 16378903743630) (lf 30113579066) (lf 16378903743630) (lf 16378903743630)) (node (lf 31863445189) (lf 34124394548) (lf 31863445189) (lf 31863445189)) (node (lf 16524545476780) (lf 12251141530638) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 7689) (lf 83508) (lf 7689) (lf 7689)) (node (lf 15717386773) (lf 7189590321421342) (lf 15717386773) (lf 15717386773)) (node (lf 8600134121530516) (lf 7895482428857416) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64349875) (lf 16789594461220) (lf 64349875) (lf 64349875))) (node (node (lf 91811) (lf 13426116558906) (lf 91811) (lf 91811)) (node (lf 8740170285) (lf 11979770059816) (lf 8740170285) (lf 8740170285)) (node (lf 113357) (lf 28363487270) (lf 113357) (lf 113357)) (node (lf 130687) (lf 16240104994854) (lf 130687) (lf 130687))) (node (node (lf 24876765861) (lf 24471694376) (lf 24876765861) (lf 24876765861)) (node (lf 5840188786643076100) (lf 14591646017580) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 31248999) (lf 18269361160) (lf 31248999) (lf 31248999)) (node (lf 207143) (lf 16791205084208) (lf 207143) (lf 207143)))) (node (node (node (lf 43855495) (lf 199017) (lf 8319481066606660) (lf 43855495)) (node (lf 32392961709) (lf 28506630216) (lf 32392961709) (lf 32392961709)) (node (lf 6020685853350202382) (lf 17479207811126) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288819943) (lf 15962004814862) (lf 34288819943) (lf 34288819943))) (node (node (lf 47001235) (lf 123075) (lf 47001235) (lf 47001235)) (node (lf 33200369331) (lf 6768202486936606) (lf 33200369331) (lf 33200369331)) (node (lf 114375) (lf 15420575760460) (lf 114375) (lf 114375)) (node (lf 64349412) (lf 7331015810904100) (lf 64349412) (lf 64349412))) (node (node (lf 85543) (lf 15420057501768) (lf 85543) (lf 85543)) (node (lf 8740691487) (lf 8950047231737896) (lf 8740691487) (lf 8740691487)) (node (lf 17622443342032) (lf 34415116330) (lf 17622443342032) (lf 17622443342032)) (node (lf 17347443321) (lf 16791205077034) (lf 17347443321) (lf 17347443321))) (node (node (lf 5370334616419582986) (lf 25814925356) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 52792967) (lf 7261198164197422) (lf 52792967) (lf 52792967)) (node (lf 12674634408839240) (lf 12662653087752) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 212277) (lf 23907039282) (lf 212277) (lf 212277))))) (node (node (node (node (lf 69253) (lf 209815) (lf 15967641959480) (lf 69253)) (node (lf 31721609892) (lf 47737908) (lf 31721609892) (lf 31721609892)) (node (lf 28104297097) (lf 12806265531444) (lf 28104297097) (lf 28104297097)) (node (lf 29153899) (lf 7331836686534664) (lf 29153899) (lf 29153899))) (node (node (lf 73355) (lf 207221) (lf 73355) (lf 73355)) (node (lf 25146779283) (lf 55636052) (lf 25146779283) (lf 25146779283)) (node (lf 30253883085) (lf 16519568330816) (lf 30253883085) (lf 30253883085)) (node (lf 32409246385) (lf 8597238751192084) (lf 32409246385) (lf 32409246385))) (node (node (lf 79507) (lf 26216558632) (lf 79507) (lf 79507)) (node (lf 5624718865320142888) (lf 8950595645378590) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 63051) (lf 17484844955744) (lf 63051) (lf 63051)) (node (lf 17345860153) (lf 8319476771639332) (lf 17345860153) (lf 17345860153))) (node (node (lf 5513169417) (lf 17484854656096) (lf 5513169417) (lf 5513169417)) (node (lf 8740696625) (lf 32256356392) (lf 8740696625) (lf 8740696625)) (node (lf 124611) (lf 9776430324744) (lf 124611) (lf 124611)) (node (lf 201607) (lf 14319978842154) (lf 201607) (lf 201607)))) (node (node (node (lf 5509637) (lf 215375) (lf 15969252575292) (lf 5509637)) (node (lf 14914706987) (lf 27696602166) (lf 14914706987) (lf 14914706987)) (node (lf 61710027) (lf 32267872308) (lf 61710027) (lf 61710027)) (node (lf 12815647313021004) (lf 5851894829828110) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 23529856651) (lf 211867) (lf 23529856651) (lf 23529856651)) (node (lf 7126927893) (lf 7892865451577374) (lf 7126927893) (lf 7126927893)) (node (lf 109267) (lf 15418965147712) (lf 109267) (lf 109267)) (node (lf 34557239985) (lf 11429460593700) (lf 34557239985) (lf 34557239985))) (node (node (lf 29838095502) (lf 30107549748) (lf 29838095502) (lf 29838095502)) (node (lf 5660817894048293914) (lf 17487000828958) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113245) (lf 28358759444) (lf 113245) (lf 113245)) (node (lf 17488499299514) (lf 8174891259944998) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 14105727497) (lf 26885001246) (lf 14105727497) (lf 14105727497)) (node (lf 34410426544) (lf 7471616935095340) (lf 34410426544) (lf 34410426544)) (node (lf 64344805) (lf 8385168833792008) (lf 64344805) (lf 64344805)) (node (lf 217375) (lf 8175442357940272) (lf 217375) (lf 217375)))) (node (node (node (lf 69127) (lf 207763) (lf 17624163474492) (lf 69127)) (node (lf 90673) (lf 34140126266) (lf 90673) (lf 90673)) (node (lf 58041037) (lf 7894105623393334) (lf 58041037) (lf 58041037)) (node (lf 16524543891628) (lf 8316175283941390) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 41487) (lf 51213370) (lf 41487) (lf 41487)) (node (lf 93751) (lf 11978427882526) (lf 93751) (lf 93751)) (node (lf 45591) (lf 15420037840968) (lf 45591) (lf 45591)) (node (lf 125557) (lf 12116655890468) (lf 125557) (lf 125557))) (node (node (lf 5262036981152760836) (lf 25007290426) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 11122667829094444) (lf 22581110824) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 48671) (lf 29976715306) (lf 48671) (lf 48671)) (node (lf 6886012574028577854) (lf 9020690585913382) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 31321313957) (lf 27424495656) (lf 31321313957) (lf 31321313957)) (node (lf 30789702341) (lf 8952246791880748) (lf 30789702341) (lf 30789702341)) (node (lf 27037223) (lf 16236078453768) (lf 27037223) (lf 27037223)) (node (lf 203051) (lf 8317004481071152) (lf 203051) (lf 203051)))) (node (node (node (lf 19141127) (lf 207209) (lf 8319482677219408) (lf 19141127)) (node (lf 25950509737) (lf 52492360) (lf 25950509737) (lf 25950509737)) (node (lf 8389164252632262) (lf 13219136569402) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288819887) (lf 8600948797657102) (lf 34288819887) (lf 34288819887))) (node (node (lf 11422411283) (lf 99960) (lf 11422411283) (lf 11422411283)) (node (lf 12668992310422) (lf 7471889933956126) (lf 12668992310422) (lf 12668992310422)) (node (lf 126615) (lf 17482160601164) (lf 126615) (lf 126615)) (node (lf 64342228) (lf 8597653215539236) (lf 64342228) (lf 64342228))) (node (node (lf 5299825134215644166) (lf 15420585984076) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471211551) (lf 13766475419688) (lf 8471211551) (lf 8471211551)) (node (lf 58981) (lf 17620552187952) (lf 58981) (lf 58981)) (node (lf 17347441217) (lf 24711819306) (lf 17347441217) (lf 17347441217))) (node (node (lf 5372024291182003210) (lf 28499290156) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 102985) (lf 13217524908078) (lf 102985) (lf 102985)) (node (lf 12674634408824872) (lf 8316174478635016) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 213303) (lf 16791473518642) (lf 213303) (lf 213303))))) (node (node (node (node (lf 99973) (lf 200005) (lf 8319479455993912) (lf 99973)) (node (lf 6589011471) (lf 53516340) (lf 6589011471) (lf 6589011471)) (node (lf 29180138121) (lf 17479207775284) (lf 29180138121) (lf 29180138121)) (node (lf 28087851) (lf 8317823746088968) (lf 28087851) (lf 28087851))) (node (node (lf 88715) (lf 214393) (lf 88715) (lf 88715)) (node (lf 12806297306258) (lf 58781792) (lf 12806297306258) (lf 12806297306258)) (node (lf 32405562063) (lf 7895343916161088) (lf 32405562063) (lf 32405562063)) (node (lf 34557255377) (lf 8597651068055572) (lf 34557255377) (lf 34557255377))) (node (node (lf 41760395) (lf 17480963652648) (lf 41760395) (lf 41760395)) (node (lf 25952612009) (lf 14177450105886) (lf 25952612009) (lf 25952612009)) (node (lf 128733) (lf 34124396664) (lf 128733) (lf 128733)) (node (lf 6777679273082794040) (lf 8390120394250276) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14105727527) (lf 34154317438) (lf 14105727527) (lf 14105727527)) (node (lf 8740172337) (lf 17477328760872) (lf 8740172337) (lf 8740172337)) (node (lf 117349) (lf 8594763239398408) (lf 117349) (lf 117349)) (node (lf 206083) (lf 15970863194154) (lf 206083) (lf 206083)))) (node (node (node (lf 18098693) (lf 214357) (lf 17618526308412) (lf 18098693)) (node (lf 14910508559) (lf 47771702) (lf 14910508559) (lf 14910508559)) (node (lf 14649955909) (lf 32271024180) (lf 14649955909) (lf 14649955909)) (node (lf 6561611424266754092) (lf 8314800894396430) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 27824823943) (lf 219519) (lf 27824823943) (lf 27824823943)) (node (lf 8202250773) (lf 11840970053662) (lf 8202250773) (lf 8202250773)) (node (lf 109141) (lf 17487009741888) (lf 109141) (lf 109141)) (node (lf 9023792654426288) (lf 12116652217380) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 49695) (lf 51181620) (lf 49695) (lf 49695)) (node (lf 65631898) (lf 6556272961281064) (lf 65631898) (lf 65631898)) (node (lf 24422989) (lf 14523474927652) (lf 24422989) (lf 24422989)) (node (lf 17346910781) (lf 12666680143910) (lf 17346910781) (lf 17346910781))) (node (node (lf 22726658697) (lf 30106239006) (lf 22726658697) (lf 22726658697)) (node (lf 34410426544) (lf 16517684032556) (lf 34410426544) (lf 34410426544)) (node (lf 62245573) (lf 11425702497288) (lf 62245573) (lf 62245573)) (node (lf 202021) (lf 14317294483504) (lf 202021) (lf 202021)))) (node (node (node (lf 18632199) (lf 218465) (lf 16793889441854) (lf 18632199)) (node (lf 12869161) (lf 28504533056) (lf 12869161) (lf 12869161)) (node (lf 62233285) (lf 8950049110786102) (lf 62233285) (lf 62233285)) (node (lf 12886153764588622) (lf 14312731080718) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 21258761) (lf 53577292) (lf 21258761) (lf 21258761)) (node (lf 7664848407) (lf 15414394382366) (lf 7664848407) (lf 7664848407)) (node (lf 6165082517612825622) (lf 32264747080) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16808995413) (lf 9019315927932964) (lf 16808995413) (lf 16808995413))) (node (node (lf 5263726381305709572) (lf 14594751899712) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 11126791401138220) (lf 8949634914874408) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 114335) (lf 58488874) (lf 114335) (lf 114335)) (node (lf 34560931567) (lf 8601226896791590) (lf 34560931567) (lf 34560931567))) (node (node (lf 31319216777) (lf 63000616) (lf 31319216777) (lf 31319216777)) (node (lf 8036632798268098) (lf 6556823522405422) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61197991) (lf 6908249828777992) (lf 61197991) (lf 61197991)) (node (lf 198961) (lf 9021516561817648) (lf 198961) (lf 198961)))) (node (node (node (lf 27022135943) (lf 203117) (lf 9023585662327912) (lf 27022135943)) (node (lf 13217941772456) (lf 30118297676) (lf 13217941772456) (lf 13217941772456)) (node (lf 8389164117101710) (lf 7895892866672698) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288291535) (lf 6274108103346196) (lf 34288291535) (lf 34288291535))) (node (node (lf 9716666117399556) (lf 21918935070) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 94777) (lf 8949633572697118) (lf 94777) (lf 94777)) (node (lf 23374409) (lf 32266317902) (lf 23374409) (lf 23374409)) (node (lf 33353271) (lf 14315683870756) (lf 33353271) (lf 33353271))) (node (node (lf 31050257063) (lf 27431598156) (lf 31050257063) (lf 31050257063)) (node (lf 17062196767) (lf 7895340694935592) (lf 17062196767) (lf 17062196767)) (node (lf 118501) (lf 31193878588) (lf 118501) (lf 118501)) (node (lf 17346904641) (lf 17616915689514) (lf 17346904641) (lf 17346904641))) (node (node (lf 14642600491) (lf 45152300) (lf 14642600491) (lf 14642600491)) (node (lf 14112033289) (lf 14179597589550) (lf 14112033289) (lf 14112033289)) (node (lf 31333388969) (lf 18269894664) (lf 31333388969) (lf 31333388969)) (node (lf 201017) (lf 8598479728314418) (lf 201017) (lf 201017)))))) (node (node (node (node (node (lf 9733) (lf 219451) (lf 13493731358776) (lf 9733)) (node (lf 14642600485) (lf 26889195566) (lf 14642600485) (lf 14642600485)) (node (lf 28104298181) (lf 15416549228590) (lf 28104298181) (lf 28104298181)) (node (lf 16524007557320) (lf 16373517940744) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 26887656070) (lf 203119) (lf 26887656070) (lf 26887656070)) (node (lf 91699) (lf 28508203086) (lf 91699) (lf 91699)) (node (lf 21274185) (lf 8952248670928954) (lf 21274185) (lf 21274185)) (node (lf 8460704723606702) (lf 12114504733716) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 41758355) (lf 13216730873896) (lf 41758355) (lf 41758355)) (node (lf 16257413687) (lf 7894514719031326) (lf 16257413687) (lf 16257413687)) (node (lf 59093717) (lf 17487014984788) (lf 59093717) (lf 59093717)) (node (lf 66973367) (lf 17614231336996) (lf 66973367) (lf 66973367))) (node (node (lf 8104935923207842) (lf 28505339988) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 5730834862954798110) (lf 7895478133890088) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 120551) (lf 34415116348) (lf 120551) (lf 120551)) (node (lf 34557248193) (lf 31703726122) (lf 34557248193) (lf 34557248193)))) (node (node (node (lf 75403) (lf 214345) (lf 27938290748) (lf 75403)) (node (lf 8468585999) (lf 61492) (lf 8468585999) (lf 8468585999)) (node (lf 8177095005538440) (lf 14594320924724) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772939) (lf 8389841758244872) (lf 62772939) (lf 62772939))) (node (node (lf 27425576068) (lf 201607) (lf 27425576068) (lf 27425576068)) (node (lf 8202250803) (lf 66707582) (lf 8202250803) (lf 8202250803)) (node (lf 15421268400328) (lf 7895481355115584) (lf 15421268400328) (lf 15421268400328)) (node (lf 32408720049) (lf 16237689075732) (lf 32408720049) (lf 32408720049))) (node (node (lf 113301) (lf 23396675630) (lf 113301) (lf 113301)) (node (lf 25818393768) (lf 14589768017950) (lf 25818393768) (lf 25818393768)) (node (lf 108235) (lf 29966235656) (lf 108235) (lf 108235)) (node (lf 32831035) (lf 12666678563878) (lf 32831035) (lf 32831035))) (node (node (lf 6587435529) (lf 22590017566) (lf 6587435529) (lf 6587435529)) (node (lf 17068593) (lf 13217241786412) (lf 17068593) (lf 17068593)) (node (lf 30726757) (lf 6203737748031496) (lf 30726757) (lf 30726757)) (node (lf 208137) (lf 16386939738154) (lf 208137) (lf 208137)))) (node (node (node (lf 51712645) (lf 214359) (lf 16248963387452) (lf 51712645)) (node (lf 32123997839) (lf 27429214266) (lf 32123997839) (lf 32123997839)) (node (lf 11688645606021706) (lf 62978100) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32408717997) (lf 12113702576142) (lf 32408717997) (lf 32408717997))) (node (node (lf 14179603649670) (lf 45172268) (lf 14179603649670) (lf 14179603649670)) (node (lf 8201194005) (lf 6556271619103774) (lf 8201194005) (lf 8201194005)) (node (lf 32939281045) (lf 16520107300936) (lf 32939281045) (lf 32939281045)) (node (lf 6669628066400871474) (lf 15964957594660) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 26147) (lf 24470417462) (lf 26147) (lf 26147)) (node (lf 8202775085) (lf 7893279110618152) (lf 8202775085) (lf 8202775085)) (node (lf 115421) (lf 16246159497252) (lf 115421) (lf 115421)) (node (lf 6849983639568037948) (lf 13491315439654) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 24874667657) (lf 23129511976) (lf 24874667657) (lf 24874667657)) (node (lf 100933) (lf 14041890199596) (lf 100933) (lf 100933)) (node (lf 8601235784829092) (lf 9018624975064072) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 200999) (lf 17615841949744) (lf 200999) (lf 200999)))) (node (node (node (lf 39657095) (lf 202083) (lf 17624968783934) (lf 39657095)) (node (lf 17064489) (lf 34141699136) (lf 17064489) (lf 17064489)) (node (lf 6020685853485732934) (lf 8952248134058038) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288819947) (lf 17611278546958) (lf 34288819947) (lf 34288819947))) (node (node (lf 13380115) (lf 58769475) (lf 13380115) (lf 13380115)) (node (lf 5588619561984085014) (lf 6767927609027614) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108231) (lf 14595940984908) (lf 108231) (lf 108231)) (node (lf 6705586425683814452) (lf 12666411184164) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 8033879178167428) (lf 25812596800) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740695599) (lf 16518488293416) (lf 8740695599) (lf 8740695599)) (node (lf 9022690991124688) (lf 31730751530) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 17626476174558) (lf 14317294477354) (lf 17626476174558) (lf 17626476174558))) (node (node (lf 8175442375036040) (lf 45115436) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 20746823) (lf 8949635720180782) (lf 20746823) (lf 20746823)) (node (lf 119401) (lf 12250336224264) (lf 119401) (lf 119401)) (node (lf 202035) (lf 9023990462998576) (lf 202035) (lf 202035))))) (node (node (node (node (lf 34311) (lf 205117) (lf 16379960391736) (lf 34311)) (node (lf 31856089765) (lf 63003694) (lf 31856089765) (lf 31856089765)) (node (lf 31325523593) (lf 23386452014) (lf 31325523593) (lf 31325523593)) (node (lf 16524007542952) (lf 14311925775368) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 19668491) (lf 218023) (lf 19668491) (lf 19668491)) (node (lf 5514450355327091730) (lf 54065230) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 25469517) (lf 17479744682042) (lf 25469517) (lf 25469517)) (node (lf 32409246441) (lf 8597101312237588) (lf 32409246441) (lf 32409246441))) (node (node (lf 48049799) (lf 14594745608232) (lf 48049799) (lf 48049799)) (node (lf 16255314473) (lf 8950045889560606) (lf 16255314473) (lf 16255314473)) (node (lf 63069) (lf 17487018130528) (lf 63069) (lf 63069)) (node (lf 17345866345) (lf 8177090014781476) (lf 17345866345) (lf 17345866345))) (node (node (lf 86569) (lf 30115950688) (lf 86569) (lf 86569)) (node (lf 8740698673) (lf 15415742873640) (lf 8740698673) (lf 8740698673)) (node (lf 124651) (lf 17623916806252) (lf 124651) (lf 124651)) (node (lf 17695059853504) (lf 27938290730) (lf 17695059853504) (lf 17695059853504)))) (node (node (node (lf 99987) (lf 218445) (lf 32779566140) (lf 99987)) (node (lf 6319525391) (lf 25817546806) (lf 6319525391) (lf 6319525391)) (node (lf 20748875) (lf 26876088372) (lf 20748875) (lf 20748875)) (node (lf 16805844525) (lf 9023572777425928) (lf 16805844525) (lf 16805844525))) (node (node (lf 20725263) (lf 215421) (lf 20725263) (lf 20725263)) (node (lf 8201201189) (lf 6133646834028574) (lf 8201201189) (lf 8201201189)) (node (lf 16522794080456) (lf 14594331420736) (lf 16522794080456) (lf 16522794080456)) (node (lf 34557252305) (lf 8600949602963476) (lf 34557252305) (lf 34557252305))) (node (node (lf 16530959) (lf 26886311988) (lf 16530959) (lf 16530959)) (node (lf 8471737899) (lf 8952244912832542) (lf 8471737899) (lf 8471737899)) (node (lf 104091) (lf 28357186574) (lf 104091) (lf 104091)) (node (lf 66975419) (lf 12116923801638) (lf 66975419) (lf 66975419))) (node (node (lf 14103628297) (lf 24469072926) (lf 14103628297) (lf 14103628297)) (node (lf 5769115597764849712) (lf 7049404466883628) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 30722597) (lf 7329637663262728) (lf 30722597) (lf 30722597)) (node (lf 206101) (lf 12255704933424) (lf 206101) (lf 206101)))) (node (node (node (lf 43330181) (lf 212315) (lf 16386939738172) (lf 43330181)) (node (lf 31990046350) (lf 63009850) (lf 31990046350) (lf 31990046350)) (node (lf 53843653) (lf 34124396596) (lf 53843653) (lf 53843653)) (node (lf 8460567284127916) (lf 12663458394126) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 12852745) (lf 99892) (lf 12852745) (lf 12852745)) (node (lf 5552520258781471780) (lf 7893277768440862) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 8600133718083732) (lf 16520375737416) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64874163) (lf 17614231327780) (lf 64874163) (lf 64874163))) (node (node (lf 84517) (lf 15418170064954) (lf 84517) (lf 84517)) (node (lf 16794286645) (lf 8948810281147432) (lf 16794286645) (lf 16794286645)) (node (lf 49759) (lf 29974100006) (lf 49759) (lf 49759)) (node (lf 17347436095) (lf 16377544472614) (lf 17347436095) (lf 17347436095))) (node (node (lf 23800924809) (lf 25008567336) (lf 23800924809) (lf 23800924809)) (node (lf 5840189336398889988) (lf 16522784325676) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27577927) (lf 13487288898568) (lf 27577927) (lf 27577927)) (node (lf 208167) (lf 17615841950768) (lf 208167) (lf 208167)))) (node (node (node (lf 52252295) (lf 201065) (lf 9023443391535172) (lf 52252295)) (node (lf 25950510761) (lf 30117249096) (lf 25950510761) (lf 25950510761)) (node (lf 32132931215) (lf 7894518477127738) (lf 32132931215) (lf 32132931215)) (node (lf 32409243343) (lf 17611278547982) (lf 32409243343) (lf 32409243343))) (node (node (lf 47003283) (lf 61475) (lf 47003283) (lf 47003283)) (node (lf 24878337687) (lf 7049677465744414) (lf 24878337687) (lf 24878337687)) (node (lf 126687) (lf 8952251086848076) (lf 126687) (lf 126687)) (node (lf 64349396) (lf 8175440747327524) (lf 64349396) (lf 64349396))) (node (node (lf 7394316839) (lf 32264783432) (lf 7394316839) (lf 7394316839)) (node (lf 17062723119) (lf 7191378370007080) (lf 17062723119) (lf 17062723119)) (node (lf 17622443339984) (lf 28366108720) (lf 17622443339984) (lf 17622443339984)) (node (lf 17347443297) (lf 17615841943594) (lf 17347443297) (lf 17347443297))) (node (node (lf 5372024291182269986) (lf 26888671276) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 60661447) (lf 7472304398303278) (lf 60661447) (lf 60661447)) (node (lf 12674634408839208) (lf 6908799584595976) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 214325) (lf 13492926052402) (lf 214325) (lf 214325))))) (node (node (node (node (lf 71301) (lf 211265) (lf 16242520915000) (lf 71301)) (node (lf 89647) (lf 48788532) (lf 89647) (lf 89647)) (node (lf 31329718981) (lf 14592978742324) (lf 31329718981) (lf 31329718981)) (node (lf 28628555) (lf 8176261622958088) (lf 28628555) (lf 28628555))) (node (node (lf 79499) (lf 203659) (lf 79499) (lf 79499)) (node (lf 32664022707) (lf 55638100) (lf 32664022707) (lf 32664022707)) (node (lf 32401366733) (lf 13769696645184) (lf 32401366733) (lf 32401366733)) (node (lf 34557255401) (lf 9019451219403796) (lf 34557255401) (lf 34557255401))) (node (node (lf 79499) (lf 22591371304) (lf 79499) (lf 79499)) (node (lf 10985778093516840) (lf 7262020650440734) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 6237280849675981850) (lf 62978168) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6777925770117435480) (lf 8389845516341284) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 14103629349) (lf 17484863044704) (lf 14103629349) (lf 14103629349)) (node (lf 17071673) (lf 32256358440) (lf 17071673) (lf 17071673)) (node (lf 124579) (lf 9776435043336) (lf 124579) (lf 124579)) (node (lf 201987) (lf 15969252575274) (lf 201987) (lf 201987)))) (node (node (node (lf 9703941) (lf 216399) (lf 16244131530812) (lf 9703941)) (node (lf 14910510607) (lf 28501911606) (lf 14910510607) (lf 14910510607)) (node (lf 54367883) (lf 28485658676) (lf 54367883) (lf 54367883)) (node (lf 12815647313020972) (lf 11289064130574) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 27824823947) (lf 213375) (lf 27824823947) (lf 27824823947)) (node (lf 15717393957) (lf 16515264434206) (lf 15717393957) (lf 15717393957)) (node (lf 108227) (lf 8952249476235328) (lf 108227) (lf 108227)) (node (lf 9023792654438608) (lf 8174203796737060) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 29838093454) (lf 42790964) (lf 29838093454) (lf 29838093454)) (node (lf 49112218) (lf 21238968350) (lf 49112218) (lf 49112218)) (node (lf 25475669) (lf 15346766466084) (lf 25475669) (lf 25475669)) (node (lf 16809519725) (lf 12254362756134) (lf 16809519725) (lf 16809519725))) (node (node (lf 14107824649) (lf 27421874206) (lf 14107824649) (lf 14107824649)) (node (lf 67207864) (lf 7893829403307052) (lf 67207864) (lf 67207864)) (node (lf 61196997) (lf 9018487536109576) (lf 61196997) (lf 61196997)) (node (lf 218399) (lf 8316179847344176) (lf 218399) (lf 218399)))) (node (node (node (lf 3936775) (lf 211297) (lf 17624968783932) (lf 3936775)) (node (lf 8737021485) (lf 26893914176) (lf 8737021485) (lf 8737021485)) (node (lf 62235341) (lf 8949636793922614) (lf 62235341) (lf 62235341)) (node (lf 122479) (lf 9019862730960910) (lf 122479) (lf 122479))) (node (node (lf 21258767) (lf 50415168) (lf 21258767) (lf 21258767)) (node (lf 8470687283) (lf 8948808938970142) (lf 8470687283) (lf 8470687283)) (node (lf 60999) (lf 15420038889544) (lf 60999) (lf 60999)) (node (lf 16271074901) (lf 7330466055086116) (lf 16271074901) (lf 16271074901))) (node (node (lf 5263726381306497570) (lf 13770118172736) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 5696917197384345644) (lf 6556822717099048) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 115423) (lf 28366627882) (lf 115423) (lf 115423)) (node (lf 6886012574026480702) (lf 8177090283216934) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 31317117577) (lf 27692932136) (lf 31317117577) (lf 31317117577)) (node (lf 30791799493) (lf 32257404972) (lf 30791799493) (lf 30791799493)) (node (lf 62771943) (lf 17610473231368) (lf 62771943) (lf 62771943)) (node (lf 204075) (lf 8598479459878960) (lf 204075) (lf 204075)))) (node (node (node (lf 19141125) (lf 209257) (lf 9023170124238928) (lf 19141125)) (node (lf 32392960681) (lf 34143796296) (lf 32392960681) (lf 32392960681)) (node (lf 7825252091006094) (lf 8950049647657018) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32409231023) (lf 8601223675566094) (lf 32409231023) (lf 32409231023))) (node (node (lf 11422411269) (lf 99964) (lf 11422411269) (lf 11422411269)) (node (lf 16929735402662) (lf 7894102402167838) (lf 16929735402662) (lf 16929735402662)) (node (lf 8670640303869078) (lf 16522793238606) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33354359) (lf 9019865683750948) (lf 33354359) (lf 33354359))) (node (node (lf 5299825683971458054) (lf 15420594372684) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062196791) (lf 13766476468264) (lf 17062196791) (lf 17062196791)) (node (lf 54887) (lf 17622162800688) (lf 54887) (lf 54887)) (node (lf 17347428929) (lf 14318368223274) (lf 17347428929) (lf 17347428929))) (node (node (lf 88621) (lf 30109909036) (lf 88621) (lf 88621)) (node (lf 14112034313) (lf 13217525956654) (lf 14112034313) (lf 14112034313)) (node (lf 12674634408300584) (lf 8386543223336968) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 214327) (lf 17616110385202) (lf 214327) (lf 214327))))) (node (node (node (node (lf 71303) (lf 202053) (lf 8600954434801720) (lf 71303)) (node (lf 14911036971) (lf 54041652) (lf 14911036971) (lf 14911036971)) (node (lf 31327621769) (lf 13219120837684) (lf 31327621769) (lf 31327621769)) (node (lf 62773995) (lf 8388192490790920) (lf 62773995) (lf 62773995))) (node (node (lf 105099) (lf 215971) (lf 105099) (lf 105099)) (node (lf 16655125669538) (lf 58783840) (lf 16655125669538) (lf 16655125669538)) (node (lf 30253882057) (lf 16520105203776) (lf 30253882057) (lf 30253882057)) (node (lf 34557255345) (lf 19880507412) (lf 34557255345) (lf 34557255345))) (node (node (lf 49102491) (lf 32263460908) (lf 49102491) (lf 49102491)) (node (lf 25818393768) (lf 14177451154462) (lf 25818393768) (lf 25818393768)) (node (lf 113307) (lf 15346490689544) (lf 113307) (lf 113307)) (node (lf 6777925770114281528) (lf 8601226628356132) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 7661178377) (lf 42793080) (lf 7661178377) (lf 7661178377)) (node (lf 17070649) (lf 17477328762920) (lf 17070649) (lf 17070649)) (node (lf 28627557) (lf 10188751906824) (lf 28627557) (lf 28627557)) (node (lf 207763) (lf 16245742149674) (lf 207763) (lf 207763)))) (node (node (node (lf 18106885) (lf 217429) (lf 15970863194172) (lf 18106885)) (node (lf 14914706959) (lf 47773750) (lf 14914706959) (lf 14914706959)) (node (lf 14651005509) (lf 30096277556) (lf 14651005509) (lf 14651005509)) (node (lf 12815647311435820) (lf 11426507803662) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 27829018247) (lf 221567) (lf 27829018247) (lf 27829018247)) (node (lf 15719494197) (lf 7259821627168798) (lf 15719494197) (lf 15719494197)) (node (lf 15725791765) (lf 25802371136) (lf 15725791765) (lf 15725791765)) (node (lf 9023792653377712) (lf 12666410128420) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 49729) (lf 14044993460278) (lf 49729) (lf 49729)) (node (lf 33603544218) (lf 6767379195386920) (lf 33603544218) (lf 33603544218)) (node (lf 32815701) (lf 15348108648484) (lf 32815701) (lf 32815701)) (node (lf 16807942717) (lf 8175441015762982) (lf 16807942717) (lf 16807942717))) (node (node (lf 31317118629) (lf 62995486) (lf 31317118629) (lf 31317118629)) (node (lf 35395) (lf 12804939609132) (lf 35395) (lf 35395)) (node (lf 62245541) (lf 7329775102217224) (lf 62245541) (lf 62245541)) (node (lf 204069) (lf 15966568216624) (lf 204069) (lf 204069)))) (node (node (node (lf 37556871) (lf 220075) (lf 15970863194174) (lf 37556871)) (node (lf 17064495) (lf 30115151936) (lf 17064495) (lf 17064495)) (node (lf 62241485) (lf 7895067696074806) (lf 62241485) (lf 62241485)) (node (lf 12886153764588590) (lf 15962004813838) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 41521) (lf 54101582) (lf 41521) (lf 41521)) (node (lf 15986880039) (lf 32253700126) (lf 15986880039) (lf 15986880039)) (node (lf 111315) (lf 26876112968) (lf 111315) (lf 111315)) (node (lf 16808995381) (lf 6486178557617188) (lf 16808995381) (lf 16808995381))) (node (node (lf 23264053893) (lf 15418975371328) (lf 23264053893) (lf 23264053893)) (node (lf 8740697655) (lf 7050091124785192) (lf 8740697655) (lf 8740697655)) (node (lf 115297) (lf 55344170) (lf 115297) (lf 115297)) (node (lf 34560929519) (lf 12668020744234) (lf 34560929519) (lf 34560929519))) (node (node (lf 31321313929) (lf 44101672) (lf 31321313929) (lf 31321313929)) (node (lf 7473132551373956) (lf 6767929756511278) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62770855) (lf 7330462296989704) (lf 62770855) (lf 62770855)) (node (lf 201009) (lf 8319478382252080) (lf 201009) (lf 201009)))) (node (node (node (lf 22584560772) (lf 207213) (lf 9023997979191400) (lf 22584560772)) (node (lf 16516476655784) (lf 63019084) (lf 16516476655784) (lf 16516476655784)) (node (lf 107089) (lf 16521177376826) (lf 107089) (lf 107089)) (node (lf 34288291503) (lf 6485214337452052) (lf 34288291503) (lf 34288291503))) (node (node (lf 55913107) (lf 15415081746462) (lf 55913107) (lf 55913107)) (node (lf 8739122741) (lf 7050089782607902) (lf 8739122741) (lf 8739122741)) (node (lf 31765077) (lf 27681419342) (lf 31765077) (lf 31765077)) (node (lf 31247927) (lf 15964957603876) (lf 31247927) (lf 31247927))) (node (node (lf 24607805063) (lf 17482178690124) (lf 24607805063) (lf 24607805063)) (node (lf 8470158879) (lf 16520098912296) (lf 8470158879) (lf 8470158879)) (node (lf 120549) (lf 31730751548) (lf 120549) (lf 120549)) (node (lf 17345856065) (lf 16283690) (lf 17345856065) (lf 17345856065))) (node (node (lf 8199099941) (lf 34136456236) (lf 8199099941) (lf 8199099941)) (node (lf 14114132489) (lf 14179598638126) (lf 14114132489) (lf 14114132489)) (node (lf 32407669449) (lf 13487288907784) (lf 32407669449) (lf 32407669449)) (node (lf 205113) (lf 8177091893829682) (lf 205113) (lf 205113)))))) (node (node (node (node (node (lf 34309) (lf 198973) (lf 14318368225336) (lf 34309)) (node (lf 14645748269) (lf 27426068526) (lf 14645748269) (lf 14645748269)) (node (lf 31325523653) (lf 8952247060316206) (lf 31325523653) (lf 31325523653)) (node (lf 16524007557288) (lf 16785836374024) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 26887656068) (lf 204143) (lf 26887656068) (lf 26887656068)) (node (lf 7933291059) (lf 30118821966) (lf 7933291059) (lf 7933291059)) (node (lf 25469519) (lf 32261075002) (lf 25469519) (lf 25469519)) (node (lf 8953355324464302) (lf 19879973908) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 48049811) (lf 13766486691880) (lf 48049811) (lf 48049811)) (node (lf 16255315497) (lf 16518485671966) (lf 16255315497) (lf 16255315497)) (node (lf 56994505) (lf 28486725716) (lf 56994505) (lf 56994505)) (node (lf 64868023) (lf 16239836560420) (lf 64868023) (lf 64868023))) (node (node (lf 8104385361822854) (lf 17483252431956) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 5733016363415923758) (lf 16520367348776) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 124647) (lf 34393341500) (lf 124647) (lf 124647)) (node (lf 34560663776) (lf 31972685866) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 83595) (lf 216393) (lf 31165807676) (lf 83595)) (node (lf 14914708015) (lf 63540) (lf 14914708015) (lf 14914708015)) (node (lf 8177644761352328) (lf 25801293876) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17211874989770) (lf 9023160460562440) (lf 17211874989770) (lf 17211874989770))) (node (node (lf 73231) (lf 211325) (lf 73231) (lf 73231)) (node (lf 7664330277) (lf 63608) (lf 7664330277) (lf 7664330277)) (node (lf 16520780028104) (lf 14182013508672) (lf 16520780028104) (lf 16520780028104)) (node (lf 34557254353) (lf 16787446986772) (lf 34557254353) (lf 34557254353))) (node (node (lf 57750676) (lf 23396677678) (lf 57750676) (lf 57750676)) (node (lf 50426536) (lf 8951420279105566) (lf 50426536) (lf 50426536)) (node (lf 128723) (lf 14527762571272) (lf 128723) (lf 128723)) (node (lf 33355323) (lf 22295893030) (lf 33355323) (lf 33355323))) (node (node (lf 14105727525) (lf 23126890526) (lf 14105727525) (lf 14105727525)) (node (lf 17331155505) (lf 32257370156) (lf 17331155505) (lf 17331155505)) (node (lf 28625477) (lf 6485212726839304) (lf 28625477) (lf 28625477)) (node (lf 220433) (lf 16799258171434) (lf 220433) (lf 220433)))) (node (node (node (lf 76421) (lf 217431) (lf 16386402865212) (lf 76421)) (node (lf 23668280462) (lf 27697650746) (lf 23668280462) (lf 23668280462)) (node (lf 11688645606021700) (lf 34154282036) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32408705709) (lf 12113703100430) (lf 32408705709) (lf 32408705709))) (node (node (lf 14179607584394) (lf 51206188) (lf 14179607584394) (lf 14179607584394)) (node (lf 15719492133) (lf 6767377853209630) (lf 15719492133) (lf 15719492133)) (node (lf 8600134121530564) (lf 14045648296008) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64875251) (lf 16239836550180) (lf 64875251) (lf 64875251))) (node (node (lf 84643) (lf 26220230710) (lf 84643) (lf 84643)) (node (lf 16793237045) (lf 16516072365096) (lf 16793237045) (lf 16793237045)) (node (lf 58043085) (lf 28363478054) (lf 58043085) (lf 58043085)) (node (lf 6849877879488034876) (lf 14315952306214) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 31321313959) (lf 23397948456) (lf 31321313959) (lf 31321313959)) (node (lf 11428729413) (lf 14179329154092) (lf 11428729413) (lf 11428729413)) (node (lf 118375) (lf 12112894120968) (lf 118375) (lf 118375)) (node (lf 202023) (lf 14317294484528) (lf 202023) (lf 202023)))) (node (node (node (lf 43851399) (lf 207203) (lf 8317831799152708) (lf 43851399)) (node (lf 10700453750265896) (lf 27432884296) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 6020121941324106766) (lf 24460193846) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409245391) (lf 13488094215182) (lf 32409245391) (lf 32409245391))) (node (node (lf 39660179) (lf 58820192) (lf 39660179) (lf 39660179)) (node (lf 24878343847) (lf 7893827524258846) (lf 24878343847) (lf 24878343847)) (node (lf 126675) (lf 16522792714316) (lf 126675) (lf 126675)) (node (lf 6705727163172169780) (lf 12666411708452) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 15690632610948) (lf 26222852160) (lf 15690632610948) (lf 15690632610948)) (node (lf 8740695583) (lf 13216719601704) (lf 8740695583) (lf 8740695583)) (node (lf 15491736383696) (lf 31999188010) (lf 15491736383696) (lf 15491736383696)) (node (lf 17557085609182) (lf 15966568210474) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 8175442375035016) (lf 24472742956) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 54366919) (lf 7050091930091566) (lf 54366919) (lf 54366919)) (node (lf 16267923017) (lf 7330599735944200) (lf 16267923017) (lf 16267923017)) (node (lf 205107) (lf 12668290232370) (lf 205107) (lf 205107))))) (node (node (node (node (lf 34323) (lf 201023) (lf 16792278825016) (lf 34323)) (node (lf 62218925) (lf 45674542) (lf 62218925) (lf 62218925)) (node (lf 29180138181) (lf 17478134067246) (lf 29180138181) (lf 29180138181)) (node (lf 16524007018664) (lf 15961199508488) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 11286027) (lf 210291) (lf 11286027) (lf 11286027)) (node (lf 5516420955310679586) (lf 30120394836) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 25469513) (lf 7261750335934528) (lf 25469513) (lf 25469513)) (node (lf 34557255405) (lf 6486176410133524) (lf 34557255405) (lf 34557255405))) (node (node (lf 15482395) (lf 15415754145832) (lf 15482395) (lf 15482395)) (node (lf 16257413673) (lf 16519559417886) (lf 16257413673) (lf 16257413673)) (node (lf 47643) (lf 30097338464) (lf 47643) (lf 47643)) (node (lf 17345866297) (lf 8317827504185380) (lf 17345866297) (lf 17345866297))) (node (node (lf 6587436581) (lf 30107564128) (lf 6587436581) (lf 6587436581)) (node (lf 17071677) (lf 15415743922216) (lf 17071677) (lf 17071677)) (node (lf 120515) (lf 17623919951980) (lf 120515) (lf 120515)) (node (lf 34556985536) (lf 31165807658) (lf 34556985536) (lf 34556985536)))) (node (node (node (lf 6836920372497540) (lf 210255) (lf 34393324604) (lf 6836920372497540)) (node (lf 14910510631) (lf 26891292726) (lf 14910510631) (lf 14910510631)) (node (lf 20223499) (lf 32265771060) (lf 20223499) (lf 20223499)) (node (lf 16805841485) (lf 9023985094289416) (lf 16805841485) (lf 16805841485))) (node (node (lf 20733455) (lf 219517) (lf 20733455) (lf 20733455)) (node (lf 8201201173) (lf 6555859302240286) (lf 8201201173) (lf 8201201173)) (node (lf 43603) (lf 16522789568576) (lf 43603) (lf 43603)) (node (lf 34557252273) (lf 11429455875108) (lf 34557252273) (lf 34557252273))) (node (node (lf 5155429569463331854) (lf 27691621428) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8202774059) (lf 32253734942) (lf 8202774059) (lf 8202774059)) (node (lf 128667) (lf 28357195790) (lf 128667) (lf 128667)) (node (lf 65922747) (lf 12116924325926) (lf 65922747) (lf 65922747))) (node (node (lf 7663276553) (lf 25005945886) (lf 7663276553) (lf 7663276553)) (node (lf 34544644785) (lf 7190141956287532) (lf 34544644785) (lf 34544644785)) (node (lf 26511909) (lf 8174062599686152) (lf 26511909) (lf 26511909)) (node (lf 213279) (lf 12668021796912) (lf 213279) (lf 213279)))) (node (node (node (lf 51718789) (lf 215387) (lf 16799258171452) (lf 51718789)) (node (lf 16378903743630) (lf 48820282) (lf 16378903743630) (lf 16378903743630)) (node (lf 62233291) (lf 6768205708162102) (lf 62233291) (lf 62233291)) (node (lf 16524545464492) (lf 12663458918414) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 21241353) (lf 47793718) (lf 21241353) (lf 21241353)) (node (lf 5552520258781471764) (lf 16516069743646) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 45639) (lf 8951013599386696) (lf 45639) (lf 45639)) (node (lf 65922739) (lf 6486041118662692) (lf 65922739) (lf 65922739))) (node (node (lf 7125357093) (lf 32263468090) (lf 7125357093) (lf 7125357093)) (node (lf 16794286637) (lf 32256321576) (lf 16794286637) (lf 16794286637)) (node (lf 48719) (lf 15972892725286) (lf 48719) (lf 48719)) (node (lf 17076903487) (lf 16789862905894) (lf 17076903487) (lf 17076903487))) (node (node (lf 31319216805) (lf 25813876776) (lf 31319216805) (lf 31319216805)) (node (lf 5840189336935760900) (lf 15416279744556) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 14311925765128) (lf 27577895) (lf 27577895)) (node (lf 197931) (lf 7331842055243824) (lf 197931) (lf 197931)))) (node (node (node (lf 6977933276680327) (lf 202089) (lf 9023580830489668) (lf 6977933276680327)) (node (lf 32392961705) (lf 63017032) (lf 32392961705) (lf 32392961705)) (node (lf 32132404879) (lf 16518493012026) (lf 32132404879) (lf 32132404879)) (node (lf 32409243311) (lf 8317824551395342) (lf 32409243311) (lf 32409243311))) (node (node (lf 7400970914441363) (lf 83576) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33200369319) (lf 7190414955148318) (lf 33200369319) (lf 33200369319)) (node (lf 126663) (lf 32265793612) (lf 126663) (lf 126663)) (node (lf 32946899156) (lf 8316178236731428) (lf 32946899156) (lf 32946899156))) (node (node (lf 5298136284355380230) (lf 17481641819208) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062723103) (lf 7261747114709032) (lf 17062723103) (lf 17062723103)) (node (lf 52837) (lf 29976721456) (lf 52837) (lf 52837)) (node (lf 17347443265) (lf 23906509866) (lf 17347443265) (lf 17347443265))) (node (node (lf 5372023466279846922) (lf 27425544236) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 54365831) (lf 7894516866514990) (lf 54365831) (lf 54365831)) (node (lf 12673603213496360) (lf 7331012052807688) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 220469) (lf 15966836652082) (lf 220469) (lf 220469))))) (node (node (node (node (lf 75397) (lf 222127) (lf 16792278826040) (lf 75397)) (node (lf 6589011495) (lf 50364468) (lf 6589011495) (lf 6589011495)) (node (lf 31325522569) (lf 15417615608884) (lf 31325522569) (lf 31325522569)) (node (lf 28628523) (lf 8316999112361992) (lf 28628523) (lf 28628523))) (node (node (lf 104075) (lf 211321) (lf 104075) (lf 104075)) (node (lf 32662972051) (lf 34146942036) (lf 32662972051) (lf 32662972051)) (node (lf 30253883081) (lf 13769697693760) (lf 30253883081) (lf 30253883081)) (node (lf 32409244369) (lf 12664263700500) (lf 32409244369) (lf 32409244369))) (node (node (lf 95899) (lf 26216560680) (lf 95899) (lf 95899)) (node (lf 10985779033828392) (lf 16520096290846) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 113363) (lf 34154282104) (lf 113363) (lf 113363)) (node (lf 6777925770117435448) (lf 8600951750447140) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 7663276583) (lf 63014520) (lf 7663276583) (lf 7663276583)) (node (lf 17071665) (lf 17487003450408) (lf 17071665) (lf 17071665)) (node (lf 100003) (lf 7328125834763272) (lf 100003) (lf 100003)) (node (lf 203659) (lf 16244131530794) (lf 203659) (lf 203659)))) (node (node (node (lf 18092549) (lf 211285) (lf 16381571008572) (lf 18092549)) (node (lf 8468057615) (lf 30112530486) (lf 8468057615) (lf 8468057615)) (node (lf 8247326714725514) (lf 28486707252) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12814616116631596) (lf 11289068849166) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 27829018251) (lf 215423) (lf 27829018251) (lf 27829018251)) (node (lf 15717393941) (lf 8948396622106654) (lf 15717393941) (lf 15717393941)) (node (lf 124627) (lf 32262647872) (lf 124627) (lf 124627)) (node (lf 9023792654438576) (lf 8314941286140964) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 15277104901262) (lf 51179572) (lf 15277104901262) (lf 15277104901262)) (node (lf 65631922) (lf 11842312230952) (lf 65631922) (lf 65631922)) (node (lf 25475661) (lf 28362953764) (lf 25475661) (lf 25475661)) (node (lf 17346914925) (lf 12254363280422) (lf 17346914925) (lf 17346914925))) (node (node (lf 23800925861) (lf 27690310686) (lf 23800925861) (lf 23800925861)) (node (lf 67207856) (lf 12530061700140) (lf 67207856) (lf 67207856)) (node (lf 61196965) (lf 6203875186985992) (lf 61196965) (lf 61196965)) (node (lf 198949) (lf 23638603824) (lf 198949) (lf 198949)))) (node (node (node (lf 10228231) (lf 213345) (lf 14319978842174) (lf 10228231)) (node (lf 12869165) (lf 27430787136) (lf 12869165) (lf 12869165)) (node (lf 31867640517) (lf 7894517940256822) (lf 31867640517) (lf 31867640517)) (node (lf 17074804271) (lf 19075201038) (lf 17074804271) (lf 17074804271))) (node (node (lf 25097) (lf 51216448) (lf 25097) (lf 25097)) (node (lf 7664854567) (lf 14177439082526) (lf 7664854567) (lf 7664854567)) (node (lf 36375) (lf 8952250549977160) (lf 36375) (lf 36375)) (node (lf 16271074869) (lf 8174890991509540) (lf 16271074869) (lf 16271074869))) (node (node (lf 5263725831013024772) (lf 14044996081728) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 11126791401141292) (lf 8949360036965416) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 114383) (lf 28368203818) (lf 114383) (lf 114383)) (node (lf 6885977045520137278) (lf 8389845784776742) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 24876765833) (lf 28498241576) (lf 24876765833) (lf 24876765833)) (node (lf 28641168005) (lf 17487004498988) (lf 28641168005) (lf 28641168005)) (node (lf 64869095) (lf 6486037360566280) (lf 64869095) (lf 64869095)) (node (lf 207147) (lf 8177091625394224) (lf 207147) (lf 207147)))) (node (node (node (lf 19157513) (lf 199021) (lf 9023994757965904) (lf 19157513)) (node (lf 32397157037) (lf 27702369356) (lf 32397157037) (lf 32397157037)) (node (lf 8389164252632206) (lf 13768892387386) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288293583) (lf 9023985899595790) (lf 34288293583) (lf 34288293583))) (node (node (lf 18973560415236) (lf 66668158) (lf 18973560415236) (lf 18973560415236)) (node (lf 16929735402646) (lf 16517680362526) (lf 16929735402646) (lf 16929735402646)) (node (lf 111193) (lf 15420843147342) (lf 111193) (lf 111193)) (node (lf 31780407) (lf 22027991076) (lf 31780407) (lf 31780407))) (node (node (lf 5299825684776764422) (lf 32265832012) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471207455) (lf 8950596987555880) (lf 8471207455) (lf 8471207455)) (node (lf 58983) (lf 28374507580) (lf 58983) (lf 58983)) (node (lf 17346916961) (lf 15967641956394) (lf 17346916961) (lf 17346916961))) (node (node (lf 6588487205) (lf 63002668) (lf 6588487205) (lf 6588487205)) (node (lf 14114132549) (lf 8950048037044270) (lf 14114132549) (lf 14114132549)) (node (lf 32407670473) (lf 8597649457442824) (lf 32407670473) (lf 32407670473)) (node (lf 219447) (lf 16241715608626) (lf 219447) (lf 219447))))) (node (node (node (node (lf 75399) (lf 206149) (lf 9023166903013432) (lf 75399)) (node (lf 8468586023) (lf 55617588) (lf 8468586023) (lf 8468586023)) (node (lf 31329718921) (lf 14593515615284) (lf 31329718921) (lf 31329718921)) (node (lf 65919723) (lf 8599298724896776) (lf 65919723) (lf 65919723))) (node (node (lf 88709) (lf 217465) (lf 88709) (lf 88709)) (node (lf 16654588003474) (lf 34150087776) (lf 16654588003474) (lf 16654588003474)) (node (lf 32401365705) (lf 14044574554176) (lf 32401365705) (lf 32401365705)) (node (lf 32409232049) (lf 13488899520532) (lf 32409232049) (lf 32409232049))) (node (node (lf 49100435) (lf 23396640814) (lf 49100435) (lf 49100435)) (node (lf 25818393768) (lf 8951007962242078) (lf 25818393768) (lf 25818393768)) (node (lf 114379) (lf 28355613704) (lf 114379) (lf 114379)) (node (lf 6777925769845846072) (lf 9023439096567844) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 14107824679) (lf 51181688) (lf 14107824679) (lf 14107824679)) (node (lf 17331157561) (lf 11980288056364) (lf 17331157561) (lf 17331157561)) (node (lf 30724709) (lf 7328538151626760) (lf 30724709) (lf 30724709)) (node (lf 209815) (lf 17620136927274) (lf 209815) (lf 209815)))) (node (node (node (lf 70277) (lf 218453) (lf 16245742149692) (lf 70277)) (node (lf 23802498703) (lf 34139077686) (lf 23802498703) (lf 23802498703)) (node (lf 5984586550283113540) (lf 30097326132) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32408721101) (lf 19074667534) (lf 32408721101) (lf 32408721101))) (node (node (lf 27829026447) (lf 42810398) (lf 27829026447) (lf 27829026447)) (node (lf 7664323093) (lf 16515801307166) (lf 7664323093) (lf 7664323093)) (node (lf 6128983214411523140) (lf 17480549986368) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 9023792384942256) (lf 22027457572) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 18979) (lf 14594749278262) (lf 18979) (lf 18979)) (node (lf 33603544218) (lf 7048854174194728) (lf 33603544218) (lf 33603544218)) (node (lf 32815693) (lf 28362962980) (lf 32815693) (lf 32815693)) (node (lf 6849983639570143324) (lf 8316178505166886) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 24876765863) (lf 41480222) (lf 24876765863) (lf 24876765863)) (node (lf 101059) (lf 7191378906877996) (lf 101059) (lf 101059)) (node (lf 64342725) (lf 8174200038640648) (lf 64342725) (lf 64342725)) (node (lf 207141) (lf 16241447172144) (lf 207141) (lf 207141)))) (node (node (node (lf 39654023) (lf 221537) (lf 16245742149694) (lf 39654023)) (node (lf 8737020457) (lf 63012928) (lf 8737020457) (lf 8737020457)) (node (lf 8318658068976836) (lf 7895892329801782) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12885122300288046) (lf 16236883769358) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 18702447680520) (lf 55674452) (lf 18702447680520) (lf 18702447680520)) (node (lf 8470160935) (lf 21237884958) (lf 8470160935) (lf 8470160935)) (node (lf 111303) (lf 17481623730248) (lf 111303) (lf 111303)) (node (lf 16271059509) (lf 12254094320676) (lf 16271059509) (lf 16271059509))) (node (node (lf 30781297317) (lf 15419385626688) (lf 30781297317) (lf 30781297317)) (node (lf 8740697647) (lf 7190828614189096) (lf 8740697647) (lf 8740697647)) (node (lf 33866321) (lf 28371355690) (lf 33866321) (lf 33866321)) (node (lf 9024756340350174) (lf 23638073386) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 8175442375036068) (lf 44103720) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 8036082504795268) (lf 7893829671742510) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64868007) (lf 8174887233413128) (lf 64868007) (lf 64868007)) (node (lf 203057) (lf 8600953361059888) (lf 203057) (lf 203057)))) (node (node (node (lf 26879528068) (lf 209261) (lf 9023998516062316) (lf 26879528068)) (node (lf 16518490709164) (lf 53538892) (lf 16518490709164) (lf 16518490709164)) (node (lf 10892384841) (lf 16522787995706) (lf 10892384841) (lf 10892384841)) (node (lf 34288279215) (lf 11289874155540) (lf 34288279215) (lf 34288279215))) (node (node (lf 55913093) (lf 15419376713758) (lf 55913093) (lf 55913093)) (node (lf 7664855593) (lf 7190827272011806) (lf 7664855593) (lf 7664855593)) (node (lf 25473609) (lf 15421649502292) (lf 25473609) (lf 25473609)) (node (lf 66973427) (lf 16239836559396) (lf 66973427) (lf 66973427))) (node (node (lf 31052357287) (lf 15421668114516) (lf 31052357287) (lf 31052357287)) (node (lf 17062194735) (lf 14041353328680) (lf 17062194735) (lf 17062194735)) (node (lf 124645) (lf 31733897276) (lf 124645) (lf 124645)) (node (lf 34560926433) (lf 26324531242) (lf 34560926433) (lf 34560926433))) (node (node (lf 14641550885) (lf 45639726) (lf 14641550885) (lf 14641550885)) (node (lf 14116229641) (lf 8951010109725742) (lf 14116229641) (lf 14116229641)) (node (lf 32407669417) (lf 14311925774344) (lf 32407669417) (lf 32407669417)) (node (lf 210235) (lf 8601228507404338) (lf 210235) (lf 210235)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x360a2693c9cc2e87e42d33d69bde07ca1966de9b9e0a1801a0c69c1a16c82e23e28f263e882d288e865a6ff62bf2dba2098aec2863e18f9e0b980120f74f5b6f79b7a3d6801a0b49b7a07ca1966e782860c6a2ba00482de3e28f266ff8fa2895a2398aec01a2ba9bde07ca1966e78286892831a6ee83de3e78f223ed9c1a1c984cd0b4c09207c801a0a383ca2db82d18adcfa63cb819189acd8689a62b330c9c39113c44e13362af3659c3d8aadbfe1c684cd8a9d12a43d62a30faa2098a7c97625e9c268a6c77e8a3c8b61f1610f1de8b5625e879d22bc28e843489722b8896298401b0248019449d1463f14f3b19686a5373cdce07d8f3a449585b37388728a342cf0a38b6e0b3401b6ffa1c270f801a0a3a1ca0b38b6e2de9c322129c3639e96a66168bd262456a338896a18a5c28e0b362933e78f2240386a58a3c97625e87c6709628b1df87c58a1d1124486283033830d89fcbb670c61c72e082c70a382c586cc28e8714b4b0a3a1b1006cb4a006a27b6e7a2776ffa2571969c1943fc1d28794f3f3cf90fd88fd1463e14b4b0a19b9d0b0c28e0b0401b0a3801a2d282c30fa82c12d2c01a0a38b4a2de82ce0269bfe6cf85921579c3e5d49bcd2d2c01a8709c3e8899b9e70d8b4a07c9bfe39ea13643ba2563c88f9e88e61cb0a380a22e182cd870c28e2e080920b350132ea8c0d006d0126f3a1c289ea24a0e99c320dc9b7a2e7a1ca4049bce0c69b9e88fa23a1448fa23c98f8a0b9801a89f9c362cea27589fc42289ec0924049bce0a382d22e09c3e1589bfd3cbcf2e3e3627789b8c2e3eca2732bc8f3e434624b07c9bba0a383ea8929b9d872d0126f381f28658372870dbde1529bfd404c1f26ee828e8729b3e026a1c20b48b7a2e09c3670fa25a89ca25640462731039bfd404c31a1338fba3c990126ff8e7a1ab626f30b83d9896c1f26ee9bfe1c69c19870e1ca6cf81d2026831a07c828e6e7a1c28969bde0dc83a688f9b7a8659c32169a23a2e7a1063e88b263978f263e282e6029805e090867589acdd670f6267324a26330f8c42298625b6e781f2895a23a3e78f223eda25a6ff625f3c49c41896c3ea0c681f26ee8736133623b0faa239895db9e894e2526ee61c38729b3e074828e879853670f85a688fa1c26f7625310c9c1988fdb9e0fa831a07ca23d893c4ce890cf864518fb5872e242872a209892c3f687edc36024a1f9891c28e2e08d960b4802e14f62430af9bfe164a1e188fc3720e99b7a8659c322e782e23e28f263e8a23b0f6a22330b842270d61e370f97533658dd507cc28e105a1e26f797526cf81f2161a22188dcf8a88cd14a3e841f307ca22f0dba22b105a2270a382c302482c1888dc3e2e0a205887c1ca146621b1159b9d885cd5232562132e0a209883c28e0b441f307c9c3e2e08416882c28e881c0920b441f36de81f2105a1e26f78f5b16c9c193d4c77e0288b861ef4f331df80a22e187c107cdb7a07c839e70c8b9e105a1e26f78e222cf831a3d48ffa3cc90e22f64f5318a9bdd07cd7526cf84168789bde8769c262d5807625ea20670c8e222e7833e07c88573e18f224358bd907cdbde0cf8b9e0a09b3e21580162f690da3c98f5207c4f3b3ce8f59881c416880c28e2db82c587fd1463e75753105828e026975270da1fb2de82d15d4c09a105a1e26f7828e0b48b8270f9b9e8709c3e6ff8e7a100975187dc9c617c61f3283a1ef2a4899587ad12a40e61e73658541878c0920e5a1df0a382c1876c28e0288b860b261d743da1d344a8f75873cb5201c82b5872cb8270f85926ff61c72e08d96150802e0b461c315e9bfd86fcf2e4328af186ecc6e86dcf9e45190ed86cc53614e802e2bf82d1329ca822828acd327cc9e2be8ca5064c28602c845a0b9418f063803a06459f7597815a67d61a36d69bfe1629b3d666e1a2662890666661af187860a4e561ab3b58ef265d61a70a5822608b8541868c91624299c5866ce1a866619f02b8b9e0b9619b39b9a29587c8da0634c1f307961d44fd13e413d11a41361976de9bba864c42e6e74c1f55a8bd25974c1b3078af6306618f3598501862caaa2598a0a27a61870cd831e6d761832aa892621888e9851caae851617f0a0827e0a19d5d85ec82a20389e985dc67a85cce623978b3185bc23601748572e782e9212c85626f884985ac77e2628b7e1f161670a38b860b4615f10a815685761633128c46298615f4d4815e4db615b089822a017615742b8beb45590712f9cbea2b78be5854d15642b48832168881853c86a23d614b2ab87ce218892223a61471f388f1850c7ce2aa892e23a613f3968ec584ecaaa24e8a862b24d1321888bd343db6e6eb833e6ef466f3448b0a343466b19b8a5e19a613730b8c6984ccb9230c8cbd84bccee33c818984ac48a0c5612708e8261848c50e171611f847827a09c9655847d61209d9961846c2220986117530947617e9449844c12a04b8a61843c09a0b4610b0a1846619683d9841c1d214f610309f82ad) (ReplayFast.packedGroup 6 0x3778c0e30689862ec8845878c53a1739b7a018852a3e39bfe0069b5a1049c1a169865209f9a526e7a29e3e79146403822e19d8e5a1c786a61ab858e39d9c3e7108f163298dd9693c08e05281266cb871e09687091ade1e270c453b0069b5a6939c3614e84126ff453b6939c360069b5a1ada2e270f8b5a018865209f9bfe8b68e7a14e9a4e70d9b9e30b86b68b89c3e6ff8e7a8b6801a6d68b5a018865209f80060f88fa63e7912a4518f7640382aa1aa831a1c4863d8b3e1fe3db5a4f018a2ce08b9a4d8b8c296365853d8b3c6b60a58d9e14f5a4f6939a525cfa2cd40fd0a640f62cf076841e8b362db0a5801a6d6858e8ab853d8b4e23e3db42d30069b5a2d1827e0b446b30a58afe14f453b0ad8f7644a90161ac42d30ad82ae0b485398b3c6b60a5853e879cafe2c68ca11ade2ca1ad61a3006a2c26d6573f22788ba2984dcb1f488511adc1d2006a1a20768642191837e13684e67069b7a886973d14ec32a6de424b2dc8dd5018e2ca076801a6d680621c4875e7069bfe710824a70c83b214e85d217585ce6dea23a70f858e1ad47c72d98dd51adc01a6d6827e6939a522d68e721ad9016403912a4518f7644082b68b6807a306a17a709453b6ff82960069b5a14e85363608d9607081d270f9b3e8688b5a39c80721f18dcd092c1da018875e7109bfe8b28296006824a14e853636581d270f9b3e8688e1a372424b0069b5a2d19bfe706a2ca16985ce6de832a0928f6e451a1e5092c01a6d6827e0aa824a0ab61e70069b5a09f8f863e7a29e6e740638b2801a6d6827e19085a61739c1a6de8062092a1e670c8b462e7832a0aba2ce3db61e7076a1e30ec864d092c2960069b5a01c9b3e074a1e66ff858e70f406319085ce6de9c1a17585d2169a2ca07682960069b5a09f9a4e694a1e2150a1e62bf8b263679c3e2d6a2d20ad82aa018807a01c832a7099b3e70ca17a09282461efa2df2268a618b4c01a6d6827e3db91463e1a2d23db91464408b0e2bf83b2303a2db34c8d4a3579c3a70d9c422e88c2611ca2d73a68cb9878c6421739b7a70685d617485a68b2801a6d6827e00b805a07081d214b9b3e01ca2d670fa2da378897607d8f564448f7a87882b58b6c01a6d6827e2cd8b660ad9c323db8b9e0caa2cf4518f868b362d70069b5a01c827e2d682b63db8f7a45191123e18f5607d897625e9c268b58b6a8b462d70069b5a09f9a4e69487c285ea2d370c8b9e0caa2cf88682e18b2c01a6d69b9e0fe9bfd8b0c3fa6e7629f115865a0f683d62ba80120bb47c76e7897a709801a6d6827e2d680720ad8f7644a901643d87c62dd9c3639ea2561ac47c725e9c2625d805a00b801a6d68b5a1f1a29e21c9c3639e8c2e31d51231f5805d372cd822c68afe0069b5a09f8b5a01c82b63de91124488dc63728e7239e897a7109c367098d5222d8c91892c77a25e8799076dbba0069b5a076831e6de831a1738645864c29600f853d842cc3284241db6ee81da173a1920069b5a7069bfe101a24a1c68895864c42a0a5a1920c580ce6cb84366e761932ee9c3a10e9b9d076dbba6dea1926ee81da4518f6e6ffa24b0069b5a09f84066169c3e365a24a70d8b520aa82ae868807a709a28f2df898a377624b0a58d96892801a6d6827e6939a522dca25a0a982ae8688b5e2d1a1067099c32175877e027898a85e87c1896cb720069b5a018807a01c9c266cf877e262a28d616c27e2d6858e0aa41db6de9bba61681d9894cc2631a585b3e1801a6d6827e169a2520b78ade70680028b282ae3dc914a3eea2a9076dbba0a5801a6d681da14f8d9670fa2c60069b5a2d6827e7069bfe1c6858e0aa88973dc914a3ee84cd076dbba0a5801a6d6827e00b805a07081da0749b3e01ca25a8b0853a2bf8d823678d9670f8b5a16582b23dd8f7a44a911243d8f56448a2ca6ff801a6d685962d6889670d8e7a6168c75225c01a6d6859601c9a4e69481f625d897a70988961f162cb006a2c66d662c30069b5a8b0a2c71019bfd8b0c6520069b5a6cf807209f9c1a6ffa1a21c6a2ba0a9625b0069b5a3e78f866de827e2ba82e6004a2598aecf7689dd12a89ad0161a9625b6ee801a6d6827e6e783ee89d83d5894c01a6d6827e16985ce6de831e0b8624b17481d614f623b2d99751888ca0e27a61e30069b5a2cd8b5a87862072ed82920069b5a09f82b60a98b362d48b5a2d7831a70d9c3e7098d961df8b323208c0d85adc262628de53c9c0da0c44f23027a1690b4c2920069b5a6ffa1a2156858e6f39c3e17381f3365a105006c1f26ee801a0c6a24a6e782860b483726f78f268819bfe1cd9c1a1968f2288e62076e781f2894619704981813c9db9e0a38f268659bfd87ecfbe437d12a437424330e8c9508fc24208f805d865c1f26ee801a0b483726f787366e78286892831a706843219683da3c8cf9e3c88fb613342d3006831a8929b9e6de81f286582d20e99c322e7a1fa8ae8f223ed9bba89684cd87edb9e30b9c362de828e881a2226e74f5b)) (q (ReplayFast.packedGroup 6 0x11f889670e9b2e04583e63e9912a3dd8fca4328522002801e0ad8af20ff8b9270d90fe70c42a36e780626f3800e70f8d860069b5a15a9c1a10a827e16f851e3f391123e48faa0a89b2e1219c3a30c8ba21ab42a304580b28b683e5003c3d60039c1a10a80626f3801a6d69b9e1988c226cb847e6de8f3a16f8fa644a82a13cedc1a0189bce198842a8b99bfd0a8cae62b7827e3e38fca0b882a21474c23308801a6d683d60038b4670c8b5270d814e43f84a1308c3d60038ade706842a0189bce0069b5a09f84821219b9e6de9b2e19885be02c81160bba2360f943d7706842a0189bce0069b5a09f8c222ba88966de85be4349c3a1218f3a6e79b2e70d866202c81162dc8d260bb8f8a4528fa20f583ea32550d330c9b9d225c4828ac9b9d003dc1a0189bce0038b8e22585a616f85aa6de9bde120837e70e8b9270c8b6630384e218f48972e39c1a10a80626f3801a6d6827e2259c3a12084866e79b7a6cb86622e780b20459c320f98b6634c8fa644a8f8e0b7831a30348972bb9c1a10a80626f3801a6d6827e2e89b7a11f9b9e6cb866204583e63e9912a3f28f9e147400f706842a0189bce0069b5a2259c3600390d24098fb255d4f3b706842a0189bce0069b5a09f84821219b9e6de9b2e3ce85be02c8fa63cb82ed55dcf3a6e750171959bfd3e7c55a6ff4f3b09f86620ffa26d0f6cb0e375400f0069b5a09f9bfe0f6800e01e80722bc9c266cf8d828a343db00683da6d64897896801a6d69bfe0f6e2c20189bce0069b5a1569c1a195842a09f82b63db91463e783da6e747272c68dd51abc2ee00483e51a9c5a618f41f32d69c3e2cd8b5e85a406370680626f781f26ee87261a98f3a0069b5a0d19b9e0fb84321ab46a70189bde0069b5a07c9bba1949c1a1c99bfe15c84068ae86a5076c5b22e881d91abc8960189bde0069b5a07c9bba0d1a1791a9c0626f7801a6d681f26ee834615c900d07ce2ca0189bde0069b5a84ba10a07c974a1c4865270686ae0189bde0a5801a6d69a5208b9bfe1a9901644a8f7685e83220d59b7a70c85e26169b2e09b825a55d41f35d2a10a59b831a1c4865207ca17a3dd912a89a9bfd07cc0626f7829600681f26d6566f5d286ae86880626f782960069b5a07c966d868c0626f782960069b5a0c883566de9c322ed830a0c484e200f853e2bf8c0d85ed00e6ff41f315f858207c9b3d5d2c01a6d69c1a1ab80626f7872a5d2a12f15c9bfd842dc1a1ab9b9e6ffa1a219693d143fcd4a2d88bb60e18c0d3cec0626f7801a6d6857e1609b3e70f870f0a590fd1adcc3211a81160f746af1c39b7a1ab80ce11f86b66e783ea0189bde0069b5a6ff85724038f7644a901670687163ce585b11f8bb60e1a2811adc0626f782960069b5a0c6835689f830d1abdb9e6cb86ae1189c191abdb9e04580626f7801a6d69bfe15c86ae1ad500f0069b5a09f98591adc3ea0069b5a09f9c1a19683d63e9912a3dd82aa2d4841e70d46af0189bde0069b5a6ff85721c39b7a1ad9b9e0fa829609f835670c8bb6706871619683d63e98f9e44a91463dd900e1ab86aa01e841e7099c361df8b6a39ea2ae2cc470f6e780621c39bdd693c0b2116827e69382e62b78aea0aaa2ce2615a4f09f8f863e291464528f6e3e882aa2b889851c3c01a6d683220fa870d616c2aa61682a62d49c3e8969c35407c18203289e907cc1f270f501b4449019265c1d214dc29614d4987045845a0f746b70fa9b9e1ad9b7a0189bde0069b5a0c8870f09f841e70d8b526ff85720aa8f6e4518f863e79c1a16ca29d1adc0626f7801a6d69bfe15c841e70d8b523089b9e0fa827e1ad82b60019c1a1c5865a8a483e11addbfe0fa8f6e4518f9e1ad8f7644a90163db91463e780626f7801a6d69bfe15c841e70d8b0a0fa829604481166cb80ce11f830e13984ea7068716842865a1aa9c3a39da12e89746b7308801a6d6827e89583e11abc3ea0189bde0069b5a09f82b60a98b460c89c328819b7914eca8226542d385e8c09076c27e0c884720b8406307682d21ada2ca14e80621d79c421c49bfe1739b7a16986526e79c1a0069b5a09fa2ea451900e1079c3639d86ad1ade2ca14e806207682d21d79c421c49bfe1739b7a70685a6194a21a6e793c68b98fa2452901e1c2870e0968e9a6cb848670e42d314e85ce6de9c1a16981da1ad9b9e0069b5a6cf80726ff827e0fea2ea4518f6e0b446b7076a1e21079bfe0069b5a6e783fa076806287889867099b9e14e85ce6de9c1a8869bfe16986520069b5a09fa2ea4518f6e69382d30b486b5693c01a6d6827e00183d63e888b6452901e69349878789bfe14e85ce6de9c1a018852a16981da0069b5a09f878a2d7807a6e783fa2618f6e451a2eb3e18f9e8a749876ff801a6d6827e0ad82ae0b4858e0c69c3270f8d4a2d889858b9c01a6d683fa09fa10a0f59c3a04584866cb61e38789c358b6caea0bb61e36ff801a6d6841214e85ce6de9c1a018865209fa1e244a8fa66e7845689b4987) (ReplayFast.packedGroup 6 0xa2a21d433c34286750bb0a1a26d40bc27e87342df0a082dd2a7c29284a451f0a2851d146c28a14642e70a082e50bbc2820bb42e30a082e10f7c2860f743e30a183e10f9c2860f947971de87951e6c77a1e647931de87911e7c77a1e742ab09f82a90adc27e0ad48cf2a788cd260c95e260497f257897d2b0ca9a2b04ea72a88ea5097caa60974eab2a88ea93a8caa23a84eaf2a88ead235ca9e23548d32a788d1232ca9e23242b309f82b10a9c27e0a94fdf40b8fdd425d0ba4254f2b42e8f29008d12a008509b452909940dd14a40d4f734528f71431d14a43c50574469055422d13a42250c344e91353f6d13a3f6508f455908d414d1564144fd74558fd5362d166362509345990913ffd1663ff50274099115429d02643a504340990413d1d0a63d1502344490213fed1123fe4f574448f552bcd1462bc50a34519101362d11e3624af34308af1427d0ce2bc509b4318af128ad09e28a50974288a29424d09628a508f4268a2926dd08e26d508b42289b53cad09226d40233ca80218c8cb9e0bac2820ba47a32838a8e1e842372ad82352b8c9662b8610f01da10d1adc2861ad62830a4a28184fcab284f614f2aba14d1edc77e1ed47c31df87c1368c96e36841df25c81dd0b2c28e0b243130a483110c5c2920c54ad72aa8ad52b3caaa2b34acb2aa8ac90c3c2920c3430b0a483090c1c2920c1499b2598999264c966264486f1e1886d1eec77e1ee47bf1df87bd23acaae23a4adb2aa8ad923bcaae23b48e72ab88e523ccaae23c48f72ab88f53b3cab23b34ebf2ac8ebd3b1cab23b15b5b0069b59150c29615045470a5854514fc29614f61070a5a10509acab609a42632ad82613b0cab23b04ecb2ac8ec98a9ca128a9585b0a4985984eca1284e631f2a28ad32aa8a122b4631b2a28aaa28489462b36317085826f2ad826d846cab6846631328d824d8c3c03e080630b08e82672ad82658c1e20638c626b2aca2698c0c07e03e62ff2c38c0d8b2ca723918dea8b262fb2eb8c158bdc5861659dc98b6c81a27a62a72aaa2d940ee2a640e62f3457905b42e90598bbd07e45762eb2db8c118b9c2da7a862db2a1893a2b362cb2808eee8b262cf2a1892622f62cb4548e85412d13a41262c732a8491458d1662a891623a962c33938aa21ba8df63a962bb1838dee38e40632ad80616f3caaa2b44f3700890a63cd41f32ac81f16dac36a6da5b871f39bcd41fd0ba41f4f4f40b8f4d6d9dc4a6d9832a6e1505f459905d1e8c9661e848072f48a0603b87ca2428805343de660da8d0d8acc932851515338c85eb17a91518abe27638c62ab3398f1d17ad15644c45e717989e617a629f3928dba8a4c68e3a1628f3c0876926ac9aa38a627f2578db62604f8f2ad8f8d89ec8da06362772fa913189ac216846625f185a25b36f8e3187cc96687c62571718fe71998fe6400d1564006237257878e25f4fcf3918fcd3f8d1663f84cf333ca1ed886c1260176207405912d421d16642189b587bcdfe3818b31878cab26cf89e63b061a3259a1ed85ecaaa2518a122b2616b45c906b4469069854cdba38c612337b8602848612f85c8675849c22241c610b25b8a61734cbb63045c3f059805d26ac9aa2015c3b2ada125709c9da279a12514ec96614e5bdf1639dc53fad13a3fa5bcf33888e56decab23b08a5e0985b3f2aca119694ce563948b315d2c46a7e0498f2ac8e5a3b347a31e8898d59bcb623255577259898d42dd0ba42d510f2ac8ce63b2410f1f589e9042c10a009810d434ccf233e8b31432ce4a1a18e8541ccab608582613fcd02e3fc4ca71a68ca53dacf6a41c507742a90174599161403caa237d86d23a94ff708e8ab68498672082821614f4fcf2a88df61c08ea53f2c7ce2144fc745591513eac50e1674fa341c91564114f9f44e90753e3c2168494f872a88e463b78ca63a98f774548f6b45591693d6e1524544f3b42e8f693c9d0b642e9141329cede308ce463a14ae72aa8ca508dc23609842af01e82ad2b8ca0e2a48991225c86a85046af10d9cd1148cbc22ef89e907cce5a018ce0a3b0400f0a48bc23c9400b0069b5a0039bba8b188960039bba0069b5a0029c320d3a17a3dc914a3ee9c1a10aa2a9002c8960069b5a09f8f3a0028b362da82b601e9c25002c8963cea27a1ab9b3e2b880626f3801a6d6827e2b9852200281f20ad4ae70188f5a6f34ae30039bba2259c1a6ff871a89ea2763f246af2258f3a1ab9b7a3089bde0e38bb689e9c1a10a80626f3801a6d6827e01c81ca87382b670d8ade2b88ae61488fce4448c0e4438d423469c428b59c393cec896706800e6ee9bfe1c6a27a8ae4c23706800e6ee9bfe1c688960189bce0069b5a16a83464038f724528ff618848970189bce0068f9e6d646af0039bba0069b5a0c780626f39c1a16fa27a10a827e85e8f6e4518f863f182de00585190f5cbb60a8cb62303401f2d98c0d003dc1a0189bce40580626f3800e70f8d860069b5a2d6856a10a827e6e782a26de8482))) (q (q (ReplayFast.packedGroup 6 0x78876e13c986629e8db6260906e417943250e93fe8578de561ad17a3c1983f136876d60dd17a3c18a8a6f389c22b5947e8c3a4c23b288da061583337ba47160ad8f614398bd609c63651da48a527982614394493a2cc623a258275538dda18da48a265947e51295263709ff21b9937d51fd17a9189b3d45ee48a18d947e553899645e944951fe48a078863617d982660a986a60c8ed660f983651f583f3b5952d60dca8a3b49bce27b8a7a92089824208fde3eaa43d60cc6369228dda609982a61a8a8a3b49bce28489967fd9546027a45a1ee582b18da48a17d982a54a9872513582b92281e218d85f660d8dea91c982a51a943e36e8fd160bcdba912582b17d81e237aa4729229491609c63692281e217d98a2939982a6098dee60b983691ba48a60f8dba919582f628982637b952a611991a8e3990560ac636078a48a93985f6628982a54a982e61f9a2636f8e4e91d582f29a983160ac636078a48a93998a217d983637a982e29ca49291a982a8b2cdba1a3a2c991ac5f60788636922a4e6628983637a982e29ca4929198dba50f582f37a982e8b0916e4308e3236e8db6618582f60ba46a62f64e7939953a3b89555939ced63bb953d938ded67b68e1a7b364df0fb840a1019f09936c3fa0ff9f7d8c3c0268c364d7026a4d32e0a20d933e4ce1c186f257164cf56186f65ed64cb93286ea1c09589932c6fa1b886fe57d64c300a804a080582762a8dea609582f62f8dbe60b58a3280a4c1609d82662998a262aa38f36fa38d41dd0762b064c7081937d930c9fa54764bf20c881227a64bb2ec8bae27a64b729a89818e3cee28e364b30a183ee0ab64430fe84067b65bdf910a4b26f79fe992cc56215a9e09910de42910a0a9458d1622b064af2de8422883638f29aa38d8bbe2ee30859cb29e8a7e67264ab36ea307391a3063a9583360c8dee927583327e98326358dbe37aa38d929d0b62b064a338c8f273c98ac1927e38e924a49b36f944d925cdea37b947d924cdb68e3648f4df827654d4d9b366a105922c08e080a4870748669920ced65145c931a88c628275b3772481ae6cd647f1e3a3d591ec9362b56443156a00145ecdda5498dc29104ff33fc917991dc9fa37a8e3244b90163a9987261186ea60c647327ea46f36da46b29ea38d919d43e07885f63f49491918c20a917c08e0804fd33eaa2c24058fd160dd52e27e8db629ea38e2608dee3e7983662a915a8a75ff73b4952a5139556528947a3b8850e54e95467fd8ad685e8942539878e540645b2508ad5915c6ea8484fab1a38fa9910e442512586b913986a914cdb6513644f36f8dba54a4e371fa8e3561cd47a55395565288dee27e8dbe61c6443910949d912d1528a7644706b9fc9910d55251d86ea1439ff190fd4a63b5949d61ce3068b0586b61a98723b5986d90ec7ce24c885190dc9be2b2640f903884190ccf3e31b516345890a990bcdb638c642b00a80fd909c17e23d64233558ac9907c93633a8d79906ccea905c92a23b6413030a3015dfc91a247977d903c08a8a2640b1e18a61901c63613c8765900cce684f63ff33888e58fec9e609b63f76948ebd8fccdea38c6293392a2918fbc48234263eb2a58a618f9da523b063e30ad8cf74108f8133bccf633b8b318f7cb761ef4e3737b860238d63db2a29bcd8d1c15a8d1505725f905622363d729d8882415897d45dd05a45d63d325fa27789d8e298f3ce4a42463cb422916d8f1cb7e1ed63c33648dd58efc60238c63bb27788518edc7ce23963b302587b98ebc0968eacb7e1f0514b1f291498e9c16605c805d2a7c0ce2a762bb2f4a2b98e8ca96856824d344c92a34449ab03b8bd226a62d737da2d58e7cb868a2639b28b824d326cc3a326639703083bd8e4c9de23d63532bda3518e3e2ae260638b02587bd8e1cd9e84163838bb8e7d232c8ca85a8ea18dfc126052634b2798261427c9328d24c2b30a909d289c88a2898e7d8dece0a3b3637702e80fd8dcce5a3b0410f032810d26cc9b238c636f22f80961f0636b844814944aca0a44a63672cca3632198cce239635f31b90c6436633f37a8e464228f2a45b915a450a33d8d6ce4637a8ea18d5c08203f63532c38dd13e8cfa225f634f01f814a00e80fd237e162237886d8d2c7ce23a63471f288cd8d0cbda42690d9086cb72325420f086820d8cfcea238a8e7e32aa33b2f28c5235c63373918e7d8cce15625f632f85a88c921fc87e415d05641e632b3f8a1213aac8d285a8ea98c9c20a01762f737aa2d73918ea589bc9c609a62532df87bd887c8622394de71f288d1376cde62bf8dd9873ca8a2b3619f2d1a101861ca6a3bb8db62b0a156260616708281dd84ad08641b509f3cd909d6e1ce4e3a9561f3828ec1459cb6a1ef51570bc85f1452c85a2325147020808a264513b086913703189e944aca822b2420f083805d447cb928b5511b024a165445c5928bd511324c9b850abcb5e0ab51032cea251261c28226150f30cca18543ac486587428b) (ReplayFast.packedGroup 6 0x36f945637b8e3244b91324058fc637e91a646894a25268f02529a4aa3f38c221bf935e1a8940208893d2059826537eca6a3b48dee60b8dfa3c09545515ced2515947a623982d51ac2764d741d705c811a0758eee551900b13c876d3f8e11a279910d075c63605c811a16698a23fd96423768dbe0758dee51a9455075ca6a36f863617d8e3244b8fe263d947a518900a075a00163dc5f660b98f61db84e64f4591b06e9fc963dceee1a8a0a962fca3661a588f9258f0251c5873246936961ac22e19d582b3b88eee5554dfb9258df954bcb1a377546b376947a3bb868e82a4ff38b08ff29154ff705c952a29c811a3bb8dba16698a2379863617d8ff651a8dee38c912e450901642d8ac223e982a4158a322a5937253c8fce240891254b950a54894d61f3a3fd60aca723bb98a260a4ff729c8eee088824e3fd982b51a949237b982d3fdca3614dc22219d411b046952508cc2320828261046cde6166811a5538dc2376905628d8a9692394fe55391de479822e70e95ae3fd82120998afe2c68126017813e60a93f1046c6365538dda37085f651d853604658633b6955114dc222527868e51d850e098820a14d9fe505cc59a05c953560dc13e017582b3289c9105cc59a05c951d609ccf61e5564b14f8e5e19d41d714d81d608c8261519c2328594fff3ce95393f9dede0fb9f593cec21e1a38e4a3f941731668dbe590949618d946e3ce8fee4dd86e605c815606894161368dda7e54fef08882653cecdda18d8dbe590859a51b949605381724dd98a237ba11a279946617d8f3a1ba86e254f941654e8a7a60b8ed244395313cee11a7fc820a14d41731b98f39059c172059a11a04fa3253cec2063ff821e3fb8f3a097564337995bb08b905628d867556cdf9606b9c2156bc20a70e547f3b4876d519d46e1439495518d47a14394a150ecf4643951e33969c263b051db2368951425ca563b15083084a325402d00a5284fe714386e63f98ffd3eac9fa28194d53cacf0638d9bce3a3c9c22719b7938dca3a28da34a3b04df32a1a45930aca122518ad9170c17e099459b37985f638d859a37b85c227e8df230a8f2a379905e38d859a1708df230a8e8e3768a8a2b488728ec943227ea4521e38ad623ea3d682d86e656ea47a56b4e8f37c89fa37b85f63a38f2b3b48f063c2944e36d8e3244b90168b0988d3a3ca8a50da45a5114c2b18d8de638d859a1708dbe37c89fa37b905e2a2905617d8dda3a38f2a29d8faa1e3897e41b8fe230a900b4e08fff081946130ac50e4158c293caca8a2b5850e36f89fa257905e4158ffe30a8dee4e095022a982061b98926848951a3fb87ca3ca4e8f3b48f063a38a7a61c4fff2b494ce91694dd3eac50e36f8dee2a2905629d8e8e2b48c2a5394e8f27e8ed23c18dfb60b987137cd05e2a2905617d942a27e895e37b8dbe528935e2a9820637e8e3244b913240590862fa8fce5298f062b58ad25218df21f289265234dfb36f89fa2578ed22b4949a521a47a916948e37c87ca84a4df329e897e521878e52245c31668e36379905e2a2905618d85c256c95e61438dda5928dba30ac68e0939fe60898535170ce363798a8a415863654a824e0898536524943e14386e61a39fd5166d5263798e36512905e2a2905617d811907ac536089824d046c95e93191e2476949e4df954e143821e1b98aa629e8dc2392868e19990064028ffe3f68fea3ce90964538faa16685c2171825e3a381ea0798df237e811a02c8b5230a4e3718d947638d863651a505f2a282220934e373798a8a415863638d9425415c22e0934fdf29d878e4154e373798636376947a18d945636f86361a38e363f784f251c4fdf1a38a8a18d824e7e1822614d9fe606b856670383a27814e3736f9d4d379cde618da48a6098e3651a98a2078946e5098a6a36f89823e7915a51e8a6a3bba29e5154e3760998a251f8dda18da48a26581e217d8dee38d8fde417943e54a8eee29c982e524505f61899fe63d982a36e905d3f7cdee17d943a91c8eee51085f637b8db629e89824208fde91c8eee3ea949550ed46661f990636f9439519d44e29a820636f898241b8fe252894631b9a12138dcdee628946238d9381518d64a56c9642579917b3bb8a7260b4e3737b8a7a36da4722608eee42095ea56d8fde3ea4de7379982660d947e3768636922899638d935a36e986a4d74e372a98de6609983636e917a3c18a8a6f389ee92281e218d8e3651a94562578a7a392821e260906e424947291ea45a519885a5184e372a982068c38a8a45e8f062b4a356379982660d8dba6f389ee51f8dda930863692289960788e366f4850e52684f291e9bc606181a26cd4e3737b8dba61a9492521895e29e898241b8bea421913238d586b1a3850e7f95837379947e6098dda18da48a2659382528947a913943b143905f1b99ff1379d44e60d917a3c18a8a6f389be9308de6860876e139808e0524de745e8f062a29bce2708eca61a8caa27b8ad623e8ad251f9826)) (q (ReplayFast.packedGroup 6 0x625c08662551132ac91110abc27e0ab49932828991977cdea3a95bd323c88ee1f79bd1975cf021d96223259a2218abcdb6237e2ae25f413304c88dd454cdea4548c21810c77e2c98b022a4a5d57ecdfb23bd8eee4b15fb34b38efa4cf530b7ce9fb20fca07d49dd2764c2857a1639ddd4c2e016827858277f52778109e3a15ca09d498d30a4988db649d530b36f8dba4c2523b4bb8c6248e65db45a8fc639f62cf1df87868b35d732828a8255d5b671df8b262c08a0a2a0a5d56b7dade6d983420d69d71975cdd655d65d33998a617abcb022c78c9678ac1463245d6b36d900d712c39a0b25b4309d91cd6b7dc4a7ab832678a50f36d09ade43c9d6a0d29b7d93dc9163f7638313b8775861c2222985e671e187828ff5adf6d09bbe76b83267995ab70e7a2014c3d2ae1e392b54b7d2fa4b7878e4c35aa793d8c9230f8ebd6a0c9f22b0500f29ea38226049932a089913a4c98a1f04e833b7900d286ce822868e915d0c15a055974169eca028615a7369e9a826ad840669c5a830fc9a8169edade69e83fa6a965cf009a5cb00e81498a6c0962dda299971c91664865c33378cd22cc65bf32c994d95cc15e58e573b95c973996eda1268a8eda68b4c4f3138b31433c2824335a431a796e968eda3a69065b73798bd96a0c3ee6a065b32ed830996bcb6e0eaa5ab02182c9966c3929665a870ed9a573588505290ca46290867568eda3a695834a6a15a3b0d39a39969cbb635082a16b8c83a04043032c483020175a4369e9a420d69ae1968cbb60c4560703080ba12555fb581878e57e655b9569619967c6f6627659b2ed80c20c4659730b83dd68ec36668e61b786d86b5964cbba0c2658f033830563ac70663a658b05697d5961cc2631b6583231a13195fced66015a9b6a09ade0c79a9995ec0c20c35a9f03083056a4cbb60c35a6b6a4a57a69a834e6a7657b0cd831e6a15a9369e9ae20ca9a9195ce5723b6a5773b5971995cd7323b8971d95bd68e32c970d5cdd71a3b6973595ae2d294f4dc72d68d8637165671b786d21b195c5958c7021ba95d5957c0ae94a655b1b998e9955cbba0c3655302b82e9689cefa3bc9a25953c7fa2f7654b30c83dd665c91a241891666565472d18b9237e82a9950cb922f7653f02c847694a653b117a52994dc902458653313b8f0d556d6765a686f6556652f2ac8aaa65d99723b6995d94acba20b965270498185948c0b22e782e5947cee2685651b0b9a5172f790a63e6651302e8185943d34a09d93b1942cbba8a0650715d857e781650301aa10193fe1d631b64fb2b78aea31b5d1f93e9d1e1629db993ec55e1569cf993dcc3a32464f333687da23962f73b5a2f593bc82e2da808a1f04fdf27d8fdd93ac08a2da882e1ef64e751285fe4ee64c718686024e55ff754d860251b5b6f1f98c096d0db6e0d383360d99b416dbdff60d6832a6db5ff77fd9b4992be4ae7c19dfa0fb9f7992be4ae0fc840676264af76b83fa7b3649323a8d09922c1d215164830968c1d91dc32a0aa646f349876d91adf460fe9e31919c32a0cd9da1918cd1a0a8645b0b69389769dec276983fa7db645751a9495800c11a1914f271e8864538ecf2638e5ff70d09d61625c39a877545361e990214398c1466cb7a0b14a9f2ee8a9d384ca822829bcd2ebcbae384500b24694f91e8c11a18d85f67fd9442800944a50993562808dee4028ed21d782325118f02513945229c8e4646688fa1e88da68b88e32708912e44c8caa4058fc68b08e7e50a8c5208e867235c8bfe8f0519b40294463c094525138e467fd944229ca0024d58ed218d94265128dee280919a465811a45886fe70f93fd1e8c91a50d87a22479431402d00a51158936248eda6254ccb332a4533b18e073b28e066944ccb3328cd6912e1ee8f9643f301a4396e1cdea6e163d729b8ac18e3cb062ca8dd58e1c17605a805d8d2c94a8cbcd7e2368d6d8c9c2920a383c1886c09a266620702680a2264616f2c48b1e34261672be8d0984ac3d27c261232a4957582dc15a23360037fd82765105253283a4393d9ca924154f630a5866a4944a233d9906a3d88aa605687ca4228a222335ff70468a0a2a09bce3c294457fcc232846822207f8212886826570fc232590a11a088826607f821270f5c933758b7e2645c233b58e4638ca2063a85bd321a805d6f1ca0e2145b7b3c0876d6cdc08e02589913abccb21f2885a8cb8ead67fc69261f49b7233906a26d591b19da38619a58f708c826a099821285b588f87b8ec9590ca92846823208889c608482662648126025805d51ec09292b54573928e85500c1260624ff76948cf33b08cf23b14dfb2f78de74298f81166c2222a5824d046cdda046859a379863617d944a510943e509944e6288a6a37b8eee36d8e3244b913245090162fa8fc642d897e2b0944613c991a3c09452391a2c239f942a21e90562a59435075ca5622f417327189e221341672d1a1028b482e5046c1723fd811a16698a218d85f659081d63b48a6a) (ReplayFast.packedGroup 6 0x7fb8e3126bc4ee1d848d7235942a3a293c9235cdba8a78a1a4f448cb2a9a37251b88ca54f8f0299e8e0a525910e3b28ec254e821e5058caa3388e4229f86ee5439b1621681624238f5e418825e26b88d5232d53a5109d1a5259d5a5108dba138a2c617da6563918dea32a8cea708950e267885a24188c98b1c4e21d85d5b36e8e4637a94161c18156977916a45b8fc64308a1a4fa84ee1d885f618d89a238c93b22f28bd227b84b65369c8e04d818e06080ba90e5d1b510953a73cca7e992515745582f255d85e60ef852a2e1a5c21244a1b31886a22864fff2e0a2952b8cae21bd87065f14ae364286ee603491337aa4a90bec9124dd82fa244a3723ff8ae160dca9287ca639424cb723744fff403953e3ff9539403cf0284f8ce6338941606386fa8579cd93ffd4421699ff637b870292a8f666284bcf7c59eda1019d992b8d4963ff94410bec9120be9375258ca9229845276259e090bec91251b953a29f8aa68dc94420be953e3c08e0a99e8eca3b0910e5258ce23909416087a29e54386ee453885a6c590910bed44236e8a7e47291c28dc8dea391a64a525822e14982fa17d861a4ec84f22b88dda5478bce301983673c854a15d900e89f9d567469d5a3178c5641b870613390162588fbe3a88b9286f5cf33918c22816914e1c190165058ea20bca2c560dc6a23189d4e827947a9364bcf510861a29fa64a5258e4637a8dba21c94da8f4878e2f28bce25f906e3e79016456a2f63a8a3363088e7e1c1857215d8c523159cf12b8e40613c88721498a922b898369a4813e9a5583753689163918dea5108dba29f88724faa34e1a88c629838c229179c0645787f6416888d149ca066288ae253642fb992949637a8dba47191ce92a915270887061a88caa50593ea138866a124849a14982fa04998350a7c29e78161a32a49c93724a1a142dc25a73b4ae387c8ae21eaa67d400cdb63f74f5b0f49ee5244ca6e2808f5a37b82764d5860240093662448ac242c90c238c8dba4e0500328090b638c9002369a1f24dc4f5b8dc8f5a09d935a4e08a0229b93662448ac242c904a43090ae3f19356929938637aa68a4dc887236e8a268a78e3238a89aa4d3935e17d8bca4d284ee9a4a3970f3807e8e5669f109814973cccaa35c894a2308cbe4288fb61339d1a73ca69b2e0a63d9a5e3962ffa67e8e289999a4ca923d482be99f89998e5e3960f3668f0bc84919a2ca0229b8dbe8cc4f5b09d935a3d693819a1c3d27c54f5b4d5a4a64e18a0236ea6864dca1f22b887aa4d58a6e99f891a4d78ac23d6a2919a1ca6e2468dba37a8a022b09a7a42b90b23f190c2308857640064a72808a6e3c08e0a99e8eca4e0935e3388dba8a4936e4578902929664b36ea64a8a46647991914d9a0c87645aa2f599fc22e98f667b3c081f13a2ce4a3a266773208b3187dc9c287d63978e580fd986e61a7d05b871bd9b853a2c6923a2667336d8a258cdcdb6318a33599bc4e21db666b09d9359999cc62222660324ca60198dc91a458637398c95328dc954636e9445073c222846826604981cd8dce12698d8a0251c8dee8dc66630bf8bc58dcd0b638c5143270a37142dd14242d891a8f563bf37ba3bd997c38238fc0c204048773f18bea29f89fa36d897e21d8e3d8ccc9121e3a3322b0663398c9379996cb82375665719a85ce124665323b88f61f38959993c706506664b45386f6991d0168bd66433968675619cdb636e986521dc87639f4a273f1905229f8c62289663f8f08dd614a867198ecf522666637511860251c663309d9531237d54a2379521455c9c22719155959c61650c58ab1b386c262a55d395995d257d662f1a68dba3a1662b009802a0606627284892e3f2662313284c64e2661f07e81fe01763d32818a761e38dbe8f4645f38a9fef17a8e7d7b8cbf22ff9a517b4e45e0935e3b76ca4ce7b45c877d3a09e0fe9e39656ce5a61a584b6568dba36d9849656d85236f995971ddcbe71d83fa721465f7b89f227fb865e8145ee39879f0a1959ee1987c6621969fe1986def23889f4d985c4823b366132be8b0a30543030c08311983cd4251e83cd237cdea237474b7dc9f8625e9d111c7c71e1ce872a1d29f6d1c7c71e7d88742801471f1cb871e7d755d31b095d1982c8522118b6a8a2660702ea2ab01f8101896e3728aa898d400c9fa8964fa345a90021994e3f2578a764234e2f2818a7e1e38db6200cfa220049a338b89a238f660333aa3b53e1cdea29f8dba1a68f858f3c21e8f35d6b27e9d6997fc16e85348df2818a761e38dbe23765fb1b1868697e552f2be952d97ecdea29d8db63e165f7284892e2b365f309c938197bc9be2b365eb09c934d073c212073805d574c6ba1b195d1979c27209e9375958c78a75c65470d3a545708cdea708413328c81310c0c2920c065071b4a56191dcb4691d64db161a505933c3ee93664cb6289525362e4ce3a5a4c9258c9623625a8329a9a813a4cb7e3a44e833918e81978c38290464632eaa461)))) (q (q (q (ReplayFast.packedGroup 6 0x24b8845448c78244863832dd84258cdc0962115b372a28a0a6cd85398bcc92e1f38a12903a6258b1cb762d8884189fce0a44360cb04d820d82dcefe4436037137893680accea35c60273bfa479423cdb688d4f5f4238f5d7fdcefe85e5fef0fb9e0979dcdee1828e31773cce61254e8736d8e851f8c7e22f15d6b298812e21b5d5b41a9079747c9c681043db2bd83d9746c22a52e82529795cab807858a7795c9f7479dca7f3856674b5c236198dbe6815b2314883116c5cb022c48c0d19ccaf619c5a0b2c98b1e1e1a5d163ecb022c48c095ebc4d28df84a15e4cb062c58c0d546c026052550b049908921dcaa60878e4a21d50b71059895422c0ba0604a1703b93ad08ac22a42d908a28548830468881534c0a28e751cb3488ebd422ca8a551952a3c2a31a91e89fa29d8ad6539951a23e878e216815a1f288ce4188bea926897d28ad08a28a516720e8c19450c09a17150eb0748541286ca92266a1f2286a38942dc22a2858e123c2954541fc3060c280d6148505b3fc955514eca0a14ea2522644a1708a9539223c7d688848872218a16223500f40386f61b998c9403d90a1c098a53facf064509bcd208c82245942fb2e188ad08ac2fa08a4af327ea27d237c65e9154883139877519ecb6230286732c28c910bec8822bc986619e88821c482520be86722bc85f62a2a4c23fa8ad66f38ad227088de1db8eca83290ea42d48df51188de5374feb19e88821c482520be8af253485f60788a7e3c195225528dea9274f2302682012bcc71209482fa2a28f0a220a47a19c8af2094a4c28c3a0ca06190b519ec71209482fa543867a220871209482fa2a2822e9219ed1390c4d21d8467b1c482520be867a3fa88d73c2a38119ec71209482fa54388822359866220808e08081e222088d60748679267cc625e448d719c871209482fa2a28f0a91e8ad61dd84e23558d6226788d6388a09639ea0f1235c252063a0fe2359ced220c6721c482520be8a8a3848ae675c8f063c288fa1e28f2217d875e4038fea08b94465528dba390905a18d8881416e1ca1094e433148e7e3908675403c71209482fa384867275c878a2b988fa3c28f06511954a4fb8dba3918c6239f4f231c482520be86723848f0a3c18f224038762139907d403d4465528dba403488351c87022448882281a5f6537500f1d8a02e134a64d3c8c71209482fa3848f0a19c9d7221c8c9e44694464fb8c6249d467319c8dd919ed00e08b867a3908f21403ca7e2a9905a4038c625eb97760879509403d05a75a9a0a63e86f61444f2354893ee3189d69267c252063a04672a88d7318974119cc8723c8871209482fa07e8a0a384a0423c18f0a235899e1d791ca08b900e04d91d2552a61e19c864698f8b82109467351185f618da2e251c86721c0a3c22448b6628194de1f580f6213500f1c482520be899e472822e384875e3c281fe2598872935900e8f08b66052803a19a991a173863603e90f24ed51cb1c482520be8e123c28f063fa500f2a28aaa8da47272be8725267c71209482fa2b988fa3848f0a3c18a0a810900e04d8fea4749446552a61e267861a1d884e64ed499f1c482520be8a8a51191ca51c87023f3891245c899e281906a537a5f6544885a82d51cb08b876298f841613484e62d9941a4ed8706055a0267739c9e0ca80ce79d48d72358249403c71209482fa3848f0a3c181fe29f88724038c624fb500f3698c9e1d8814a04991ca40384da41fd3b61869445403d54a50687061444c5702e80f9144ce46315422b144907e08a8a8a0938a5e0469056191900e587cf06587422b1448a8a415822a3fa950f3c18769542c6f65eba6825e454d327e95214d6e036777835a6f951cb80a825a72951c31068c9d45ddff6510515f2df80968a2507f1448e123c18f66403488329f9512552888245da2f539fca7e223a2f239f505b3928e46644500f08a8feb29f949a511a64a55245130948511317ce0a3b24c57976a2f52c6c41e3274a1b2dc8b7626648d72bf8b1a32448cb510868e525422b1c482520bea31a3c28e122a28ad623e905691e8dda2bc824e08a8a1a046810a71788ca13ba445232cdda3ea8a7e094887205288d6009915e061907e73b815a2324a1b2bc877613b8a192bccdba36d943d286cdda3ea8a7e6c888d6453915e416907e232885a286a6664f44a1b2a9a3cd232d50a88d94d10bee3720be85124dd88ca4e049af1f58851232c8ca26b822e169991926bca0229b935e4d58dee180982d232ca0229b935a232a67a4e18dea2468ac242b90b23f190c24d58dba38c8a1a17d89ae4d348cb2808a6e4d7891a2b090ae3f1a29e4d545cb283a43d144c276232a3721449539171cb7a88345130818dee1698a7e47091ca543900e54f87023f38e4645a916e3f190c23fa94427fd8dba92a8a1a26885c61728e7e28193ea1448b9e3178c5613b8af24358bde0c683361919f61543d4963ce9441232c27623251574558bfe2fca12d455c2f2455a69a0ef4e8b) (ReplayFast.packedGroup 6 0x1fc879592fcd6292f8c19003c9c6176800d9ade6b69ae43e330b83e18b6c83e8b6400f003831203589e995ac59640b5fe735282a17ecdfb24af93223bc9319601dfe695a98063bc97dd95acef63bb97e57f9d81a6028efa5fa5dc395a82b138ecefa38e5d277709fe69c0858e1569d25770e7067709e0615b9dbd770c55e1649dc19c1dcf673f856274067037f99d2215a9d4d7f9c59616285667f966ff54f953a3b595359bec03a00a80f974fe6fa01c807a74f66fb73f807677c66f7177a5999bcc83e04266ef20c8c199bacb460ac66e70c882b19b8cf9a3eca6df0b980120f766db297826d8fdcce287ba3f59b5ca122b265e73c2a479771c0ba5005d2b979936209d94b9741e6d674a9d061579dc574ac58a1569d299b5de0a75485667fa66d370487f681d66cf014803605266cb013803205266c713297e19b0c03e01281899afc48a2a78bba063a16e19b8d0a0188afa69466bb65b9a123ba9a2d9ade6b665d8ee265766b73b98efa6864f5f0878e4a097885a3d766b35c98eee5ca50473bb904538eca0238e5a3b41f830a2ed9a399abe1ca8a58b6e213504736e90459aac3ce0ef80c20c566a73bb8ed668651730a391728a566a302182cd9a6cee23bb98995a7d69e2f49855097c21e08186e609763ff2a5a3fd9a5cb3a2e7a54d9a4cb42433a68f1e5a68b40d8f899a0c0ee24580197f4e6827709fe615c9fd19a0e682781854e8076683152855a779667f2ad822290266733c18e11992ca8a56b64b7088a37e09b5ff323988ee1f7818174dc0b211082e5041c0c20dd810539fc71239fa11574bc96625b8de13c9cf2619055af08895ae4159ff27b45cfb1fd879564cdd2e74d858e73e517b280917964bd92e3b68ef664c5a379928ef668d6003010804e06058ab8008641574d8aa574413329681318cfc9f292d497f27c897d2a8caa28cf4a232428a218f9ce0a8f963938e48ec95fdc15a05597f566fc386140592f64b8eea66f5a3765e8eea68d66670748f211ece4d21eca20d993c97225b853d992d97e3b6997998fe14a121a49d98ec046014878206088e9983d42e180945997bc61650d603380c87f680f65db1bb989d8a7ca728a7640b25aa409975cce290565d38279f120fd9f85472cd4e47258e71a298e5308ca7230863bf21888ed36fcdbe8ef497f29a897d854c616854659f3018841905c8629056047808a0461009ef5958c86298064c32ab886224aa4f23448c8631fa109906c86290661a3078a1a192ac4ee97564a722a889e23964a340d90d9927c862248a3b5926caae93ca1098ffc92a218a4f22ab87ce8d8a10a32187a6344610b2cca1728426277218892a8ff5eab70c9e1a0c99ea945ae2762604e932dda289186d39e186942d027c09e3a446cf1b39169921d0263e6645f05b96f5911c09a877461f185861e4e458ab1b798a9533c16e533643f0cca55d87ce61e87c643b0a5866990bc09a3ff640f0338311901cb762dc95758f4cdba8ef63cf1bb97ed8e0cb0a325635745b90c238a49a318689a18d1e2f63da8af18aecb2232562af3578f1d3a2cdea391a2ae3f3887a3a2603702e805d756c9fa90b5d1b281a2b9708c46a0f95b3701a82b1698c8a28ec57f328ca141504c15a5fe50cb36d90c945ccb02017516b1b597b51ecc7b226651572a189422b351532d782b541bc0ce0604a271e38a2641b514b8098ce2423c93628c8a3623989de3af507b52388fe521506f23f91492bcca7a2bc49a32f489a141ae30e8d550676628bd25be504f2a1892697ba21d412d0263e0504729c8fcf280a4a13abc3b23064ea73bf8df105ec9a605e4e7f18286165094e331c0a59d289dd5a2894da71e38a2727e8a7625f49b326c8ce233997f126cd9ea33f980126ac4ca5c548cf0faa3691edcb761ed48871e3a07108ac156056941105bc22a05b9d1921dca1224b8ac91efcf528e087bd1e2ce0a82d416f09c816d05ed0c226c416f52fa31a53188765208a7e52a8a0624588ce62294ca37a8e461e284d605b94b61e38db625f906e41e8bea405904e44c8fce3a889aa5168caa9a3939d05bd4c62338876520878a135988a5328dea52a8916281822e46a91ae2a288726cd942e36e816e52c89b6419906a430904a45c8e3226a8fce17d939e455945905bc1fa07f893633a9bd205e816e987478b62294ca52a89164f58c62221906245a8fce51689b652c878a40094b51e2d88a532878a52a49b7245885a8d1478b24593d6221904644c8c623918dea2818a7e50b8dba1a8915291789aa39f85f62f2939e1e2a03613782f226491420ef48cf52a891628188765208a8a2a98252501815623394ca3bfa02607c94b2063945a21687ca6988dee08189b5233d4aa2458a0629f8dea39187063ab8ea652c916a24d8bea2b9908e52d48874148c62289a6722218da695894b521de31a2a294aa2459c225328efe80994b2216815a1f288ce418887673cce1252d5c2373c942d622cefe90058677089866622639f28487ce)) (q (ReplayFast.packedGroup 6 0x122818976ee12651c5cd727ca331729dfd27299dba1555ca77f4857a1555ca30c484a1720ce4e39293456cbc18a09a5a271df87862a588bd688ce5a2aa8a8a08ba4093a2cdb629c8eee2808e89672c3aa9a859833098b5231aa1d6940596b13f82f214157ff05697fd331d80e1af9909330ccc22ba8cc55ecd7b268d9a21644c6c264457b368999823bb99695e8cc8a99d579711fa2815e3d0263ec530716093055e2c3a23ff57831069ab55deca8a9795773271a3d95dbdbb25d9c1a26ca551b049951a500540b4e380ee50249133b589115d8cdc28cf575f5d78ee23bb98215d7d81e3b698195d6ced68c157430a08ba289c561f6d48332759514718293f144ed13a45180f9452cefe4525583380852a17b508f12184fd3d7c9462b94aa71218fed289e2d29404a234f6a31a4fb425f4fc825e4fe8ed64fd48032a29bce1bbc9c6846425f5e88aa64f88aa64fb825e339a79e3ca88023b48c2a3d7818e4d3974232a86ee2429ca22508d2238493e62899ca5097e79e3ca934e3b48c5e84f93f22a98f5e281a79e3ca93e205693ce4f4a7a237b8a220974aa72a993ed3d7e79e3b493ee30a93d92a9cce272048034fba7c69e78ed213c938a3848c2a9c68aa63898e1e1838f5e317908e5dc97665d6975e20097613d7e7c613c938a2a9860e9e78ed234f8ad658793cd2a9e79e9c68ed230a84e24f184f24e28f2a56097825e280ee05589162a98d3e338818e0429b2d2a9e79e3b48e125e5895e3ca95822a997b29c699ca5e2a13e317908e5de976e3d7978d720e79e3b4908f423a025200ca7e200444b72084361129f1d720dcd610c9c81289d3f64fc93da4f793e239b8a25881e206934480327d878e23f87ca20067d320e89599f3c2764d35cfb01b9cf99f2ced21da67c71bb8ed21dc67c364c9b759efde5a722845a7af5e6f0b69e6d9eec9722598a527b467b70208201099c26a09989e62978ec19ecc30a96383062c4802663d5e6f1b89e6d9ebc9328ed67a34f382064d3579f2c38c151bbc6ee5e7864592dc22292d9c2b023824d453c78e70a46ef9e893d61bb914e4f167ab9c68ca1453d3f24fd8ed64fb914e4fe46ef9e7a7a24f58ed210a93f24f293f63b593ee4fea67a3ca8c5e4f4934e338868e1bb818e5d09cad587ca3658767a723ea7999e7d3f69e793e99e8d79e1c4864d5e7d79e18d97a34f593f23bc93f55e7d79e3b48e1262a579f9e8979e5e88ef24f5979a13c947d9e8d3f69e7ceee4fc679b2a28ad59e5ce1204667932d88d1a325678f7fc818d9e2c8a220867872daa3899e0c482955462b16986299dfc06603c677b27a85de6c867772e48bde435a23e11790cd8b7c0968b7a3699dcd0a232f676f1948545945cd663c7624b0d0a2493d2cf4a03c624b2e787f62d3a516433407701da2499dacd32128676702f80f9946c32a2e780b2946676320980fd734c386734675f2e78855712c086712675b022a3dd50ecbe250e80f19d5c72632867539288be5373c7e603f456f25e80760728d8615b8dcd41bc47e41b674f2d7879a33dccf60ab674b2838109886c07e03f40a3028a2199b7d08227a48d31f2890a2344eab32c8ea98c1cdb637aa3058e4c0ba8c05097425a39191fca0636da47d312ccfe3b1486f312886d990c5f61da63839ca964155bc8da19b555f55786ee1bc956d557d55e1c196b55d4cb825d486698cae32a1bc87061bf955e84996a98cad69a5c896b609d86e255ba1265ab62570a582921795cfb2d09cf983dc23a9904aef2bb82e9837cba230c845e9b75f2788fa1fe0648aea2615e137c19e921169cb9215c8560b95c5b716a0f61fda0dd6e7df261fd9b9d60bc7f678455c78299f161179ea1561c17e3b38a5629788f6278826d453cf0289f513f65b8eee65c5007010804e0624a1f30ba2b5201d13e201466712e981105ece4a36e869a185850e37b817a287a62e60b914e269a32905ecdee199a25605e900549be6224f584c25b25263124818d1b3d26249b46cb1b386ca57186be56146cb1ae86ca562530f4c392a9655d9561e399296cdd0269b85a0341999dd1b3c6c21b358672bda381613d52e086584b612997a6558dc261353072d69b3549bd30649b8dc24cf57bb6199a2a6218dc268046e75f0958e1b997b95edc66211585be5ed674735984fd933e746937a4ce7af67477689dfe0fd9d7d9d0e02278283227a85cab72a8e26387a09172ae0aa388a09564cc3520ce9d65445d9324459ca976ec58e76e5fcf1589fd1155dfce155858276f5fcf772856a7f3673f2ac8e0a27a8a4e3b0673b0e3a5a19cdc0662cf87f625e879a9288be1954c06a954a2d2840673302083ae315672f1118cbd9cac08e07367270e19a919c8cf0a30a671f2709bcd9c6cf0a37c67179b09ed13e8c50e3e8a2c19c4c392040670f37b91799c2e0a2782a7070ff9f158fee3fa3b367033218b31043c48647688da2b1940219b894e3ae810d8ade2b62614c4f25a896e2928a4e3134a1728594d59aec87a) (ReplayFast.packedGroup 6 0x55ac83a8aa55631469a8e1209ace11f9a5a2319ac217b84da13889d2294826e55a83560d49ac64599a3d17bdab21469a8e6ae87162948a4e19d89d211f826e69684826b389ce985896e25c85aa15182f2096956258683563a69ac66b58d5e58345ab6ae871617d89ce2749aaa17b865616a989d80dc7e61fd87fa6af9a626b0602774b851a6a3a5460669ace4859a595a8dac65a89ad17fec1966965d2f15c9ab12d6cb6674b4aef06b9a3d2b7c1b66b0451f2cd8b5a74b9ad1146c9661468b5e2d49abe8a69ac9146c51a3e28f7227385f627482d617c851e0c889669b982aa01e9abe8a69fce6ac451b27385f627482d617c851e6ae85b20c8896614691263db8aee8c882ea6b18ade9b9807a01a9abe93b9a3d2bbc322259800202ba6e69ba9a3e2d79ac693b9abd147c54e9939aa9146dab26ae85b227385f627482d617c83222948a4e25b897215c86761519aaa195851a14780162bb5fd301f896a25c812680d5a8b7f39a8a1009a6d7f3c4120fe9ac97efc3267c7cba294f9eaf9218cbd37ecdfa8405e7b359895979bcaf62be8d05662c91e66249632598961799c04601481815ecd7b27298ee23b59965753c9f688d5a2f68b9d033b79a29669d9ba3bd99a5683c78e6835ca75ec8eea3b98ede68751174459d029369cfe1609d4d155dca61559fd1795ca06244585761789166155de700f804a0605ca77f39ca5740d116936857215e9d0149fc38249f5413055941141dca7228090766664da736d8da570dc7f670d52474b084ba491479b1fd87991aacd4a2c6462718986aa169a76d739c12623680ce7c75cd734f91d9003c9e600346e71b286e505ecef205e5c8301ba6914a1c2929af4b5701e928515bcb5615b5be301ea74d371cb4e9ae456b15a8dc56f1ceee8a75b7f180a70d6dcca6e7354ea32d78ea1473c3f647353070d493056cbcc3a9e45a0b0eea6f101dcb5601d599b3b5a359041c0860414d8f36387c5308c786308413329281315e2c0865e255871059ab5466c422466532b79981714bee2ce05c516b12e84ae4f54aa33b58aa12a3c9fa45a47b32a387b14bdcef285445133b585110c0c3020c152e33bca62d36fc9fa36f4c2398e8171187ceda308461b187861938cc6de38c4ea301e879d234cea285a88d10bfc2fe17c444f1cc844d4a3ca962a4a2894a1cb5e60982ad49fc0c29e0527b2458c6d488c0968a688b66f1a3dd485c48a94251e72d4a101473c436045a595343ddea7768e1a779432f0cb91ce34383620d79b7d473c32e6dc9e560d99e790cbc32e47383320cd9be1473c32e6eb83427d9432f0cb833e0ce9bbd46fcab629889d2098500b402953146ecb5294042e3133a2420b841cf088809a0a382322ad826227182020738a922c0877e902a3c255d51b72bfa2fd46bccfe5614eb333f817e42595863aca3f9469c42a0c29e6d3a2ce8a3bb8ee24d14e8b4c88ed64ca49033a2932105cc1722409b41443c16e4ba4903443921505cc17224091a5461c96a6824903240910e4734a673b592d1240d18246b81724699c3a271a0428c28f8e2408052011818a00d80fe2ae91e646e8b122c091b613684e211f84d23059186299895624382ca7aa51b762a8761240e28248591e646e91ea46f922246d890269e81e256e522347a859a078890e69e521705c91a5484c9c670e51af09e91ad263dc2626352033968ab21e1896a08ba3e9475c97a752510f6d9822e2a2805a7b4417305c91e53a2cdb64bf4aa73b592f905cd10e46e8b260148b122c0804605c82524758aa62a2a0266d98f0a9c68ad6374818623ea6ce13b88823058e89419c4ee0524e8b3a291be46c8bd247a8db67ef81a27394e8b484921a485a47e48b4aa76d08171299d2da2f492211bbd30236d933105cd18205c910e46e805201186ee29984e20628fed299db7a84982222ad865225a9a0a7208a662a48a9662887621db85f63b491f237a8aa64a393224bd86ea94d4aa72a992864bf86ea8c14aa72a986ea49f8e8a49e4aa737aa30645889024b847737c09eca1019d851bbd10e0888ab6194896a2a28f2a6824173443865225a81722aa8a8a4808f2a6cb4173480910e01480461bba0423fb8172046a6761d84173443a6a26cf89e684981723b2a16e2a986461dc41732c08b12303a6a27ab9b3e194805a2c9a126151877e00d80463b480fa05c8956689999a419a0ba7fe865681e50678dc90659e7c14632566a3849a6a2191910e3c387699a8c6ee810910e3c3811a01480463fb877299dc4da062659f96790c98ccca0e84860271df80361e08046284a026251a331967c5ea7565b2f0889a09443d1d646b91ba0148046967a67644381863bf8b262c09b6637491ea47991be4608ef236d815a73b510f3bf8052011a3da27089c64439b2d99dca8a2c986522c78e6699f8272460659f46b827a473633f7c59f8a0fda0a18ccc0fa2116283283a04189ccdb64ad61d7264a4d675c60271df87822848946967406301882169b65f1f))) (q (q (ReplayFast.packedGroup 6 0x9a58bde6a38b8e0df979519bda3e7fe85ee6a88d3e6b19a3e0d6855a19b91d917bda3e2b79a3e17b819a69645ef68f871a32b9ac617b8d2e1f9855a236895517bda3e1c68cae06685ee696471b68f834a0669a5a156871a6b1866e17b8e3b34b91d917bdac623e9a3e01a834a1478f723ee8f6e88f855a0a983ea0989aae29389666b385aa17b9a8e6b5838e2ed80ce9ce830e356971210aa37a5c5972e5c98a6a6ae84ce3a78e3919bc2a60fa866d1c6c34a01a851e0669a5a3e090a62d1a5426b39ce66a386272e78bdd156c55a1899a3d19bc8722288b566af462706b9aa117bc06a0d2851e3dc8fba0a983ea1139ab916ac44690f455b68f82626ab855a17b85aa0c683b20df9ac66a38b9e01a851e3e090a62d18cae2f745ef28b89ba1d79bcd156c06a17b9aca2d486266b1835a1478f823cf90a61568d3a3599ace6b08b92953455b1899ac617b9aca0a983ea2598a2e26e9ad62b28d3e6b3910239b8559189ca2e26e8d5e3588ac916ada3e14085aa0d683266b19a8e6169ff916ac06a1478f6e88f858e7fe451f0a983ea147a101163c42a121847e6b3a55e6a342a7163831a1c6866e18982a628b89ba4388505163c58e01a807268f8742699458f19b862616a82a60989aae4069ac649e850613f83ae0df842a68f9a8e4338f8a3dca6ea1639ab149ec71a19b82a628b89ba438cd662b3501b0ec8d5e1414fcb2da884532bc96680d474325989729ed471b0a9862619b8a4e2738f1e3c58d3a3b3466f1899ad619b871a1ced7b27299a36658471b29389ce3b0466f28b89ba6f346331fd9c81189c5aa0a982626ab8a522938a4a2738a2e1d79aba3b0867646f9ad66ac8e7216395c262686f661145ef28b89ba354a42116adad22598dd9156cdda6b442a70a99aa1146c97a61b42a70a99ac60d39ab210189660989aae4e2811a1d093d50a9dab210182626ab89660a99a8e0c7938a04693d61c69ab90a9dab210182626ab8a52293838e4e2834a68fa59a1739aba19d9aaa15686565d142631469a8e09882a66a8829216a9a5a06b9fd268f45ab06681aa68f9ac215ac07e03083926b842a70989aa20d19ab2101851a6a3829217d829a0a984264e2856a0f342a70989aa21469a8e0a482a668f856b7f481a269642a76b182626a89ab210185f60a6896603883ce80987f68a69abd098dd2e1469a8e0a4896e25a82626b38bba49f9a3e01a835219b87120a98c3a2cc8b362d88b720ac9ac66b48f7a38886310a9c66e1c4851a6a382626b3927e68f835201a85ee6ac9d2e7f382a63de8ffa15a8386438a5b115ac51a6a382626b3927e68f806a0d4866e6ac9fce74b82a63dea2864068ffa6b2871216a896e25c9ac61ce9abe32b9ad23888e7a15a86266aa4caf25989ba45780962288fca8ea473b1469a8e0989ace49f9a3e01a9d2e0d49ab27f382a63df903e6b28dc6558466f6ac873a1469a8e0989ace49f9a3e2ee829225b896a27289ba19b8c3a2cc8b622dc8b766b19ad26af884e38887f664a466f1469a8e0989ace49f9a3e0d485ee6ac9fce6b293d619b8d3a66f9ac632b9279558dac27399ff949ec51a6a382626b3927e68f806a74b83520a98f823cf8b5249e8aea31a4caf17b89ca6ac9fce4f5851a6a382626b3927e68f835219b8d3a66f9ac601a9d2e0a98f823cf9aca25989ba39e9ad249ea4fa21c915e6af884e1fd992519bdaca6ac9ad639d96d213a997116ac51a6a382626b3927e68f83522ee85ee6ac85aa6b5873e4a19fce0978cae27289d226e84e613ba5929cf866d4a1cd2630e8d0932bdad66ac9aca39d97ea5b4995213a815e4a19a5916ac51a6a382626b3927e68f835201a8bba17b9ab274b8a52293896e25c8d3a19b8d0a30e9aba19d9fce1c582a63de8ffa32b85aa15190e3169862132bca522938a4a2598a2e3c191be54ba50e9239ad20e18e226b1426309882521469a8e6ae825a55e9a59098c26232a8a522938a4a2738a2e3b391be4e142630988caa6ac8a4a27290e26b58cae2398d661ce94bd32bc2624389ad617b9ab21469a8e5589ac60d58b9232b95720e0873a59e55730d5927b2d19d2e259957132bd5626b18b920d58b4674b851a6a3896632c8cae49e838255cda3e01aa6ea3e090a62f68bde38887e61fd9ad28eb9abd49ec3562d19ab274b970e3598d526b09fce6b282aa3e08f3e429927a2f7556317b851a6a38bb60e18d5e95e9a3e0d4a56d438c5ee6ac851a6a3873e43895622ed838695e9a3e0d4967a32c96c1558dac6389a5be5f950e36ac873e32a9d2e1469a8e29289ca23d985a6b18b460d58e262e48bda43886333fe8631098daba17b9ab22948a4e2748e9a19d9ad609895621bc959e13b8d527f3957155ec12641b556332a8a4a272958a32c95e257b8d6623945ef1469a8e2948a4e29289ca274848211f88f66969aba09b867617b825a55895e117bc51a6a3847e6ae9a5a096851a6a38a526ac85ee13489d211f826e2728a4a12088f6558957a1a49639) (ReplayFast.packedGroup 6 0x5b18ee25b556773be8ee65c856730fb9f111dcc77259d83fa59c567759d9df55a8cafe5e74b3f6ec83fa6e3471b2cf8e1a1c64fe75a885663f956a374483ee743458b0fe84061629d092f1c9be2708bc5114df0e1149c7d5a6d55e12456771dc83f276a56737c083ee7dd4bcf2f396727fb9f8959ce4420fc9db5592c7821e188e605c55e393395e259283f21039d8d592ddb21009d75578e4ce937841278e559f0e9a201403d00e57395ea1ba965955eca76753557755d9dca7b983ee7d7557755d9eba1019d7955dc3fa0fc9d9d55cdd5e75883f275955635589e4e0fb9e59558c4060fe9e45557ccea05ca5c12b8d55e2b8959a1bc9659368c442793452f2ca8e02017852e368555f2b895e9556e3a663d543b021837687745871619f954ebe20655d527b0dea201451c08687751273cc9389148c52295e494f8c7894d43ace1208050e305b93b9406c23208e8f8e3fdd64a19a4fcb24696f9160e00677b8fca160857e816870e74e4fcb8019dee1539fd53eed55e5564f433d0967259d86ea5a64f433d086f21b896ad3d0d6aa1bf96b53ccc4e613b93b53c8c4e61914e9f9ac97153a4caf62c2988d395ce560d4835e76b4e577d9834a7764e2b3c48ad525fd0b243090ae2fa89fe25f87f638a46fb24986e72a18ad51b2c6ca1b98e561b886fa5754e5797695c9181ce5686b860651d4e574e7a1ae4ee4ddf3b38d3a3b04d03667815a5894caf236894d313cb460d6a1012f2d9da3b799d50b4cb6a0b44b8f05c8d0a3fd8d012d6e4ca62889f254d4aef109a4ce0974adf6df93f125cdbf66e586626f2496f3948e56434988d25acb9e8ad495744590ea15548577039c1239b9c051f0cfca306473781787367fa47433bb98751cdc6627c5467f19f9b751c6c0b22e78442215467f19f9e911a9c45a11a9e9919fc35a759465724988628db462765d99723b5996d16bcee6740458f45193cd158c3361f0455f3fe8f91147cc3a086451b2e48b3e0d88e222f6436b0dda5790bec43a95242a79288bdd005ca52293867625b897215080166aa40670e982cd005c0666a880162bb428b25989ca26e884e21488a253440170199aa26ac801669b947a6b2840e024828e6729fd26b19a5a0a9828a6ab87360d882fa0dd9a8e2e7844216b82e10bec0666a89ac60d8801669b8ffe5a8428b6b29ab20059a6e25983a25e2828a8729ad26999abe39e85190a9c01669b854a0a983a26ab42eb25989723c840670059a6e10580650a9c01669b855e1589a6690b9ad1019c01669b82fa87182a668f801669b82fa9359a66019831a0db83960e79a8e6ab9ac602b8b9e0da9abe1fd80f23d0a23e0ba85a616ba2466aa436b005911a69b42fb0a9801669b9ad20da851e0c6836e0e5839e6a39aae6b18b3e38882fa6b18b9e68f80ae6af806e1fd9439156cf4603c451f005a44669b436b0059a6e0da9aae0e5851e8809ac5147da660059a6e0da9aae0e5a1da6af897a27289ba0a98bca2139a3e6af87f625994d50dac2a668f9a66019801669b89660da831a0db839e6a39ac602b8b9e2cf8e229cd9abe3cc87e650e436b0a99a3e0059a6e0a389668769abe25e93ae0ce836a6a39ac62db8bb616395210a9c01669b9896005841669b428b021896625c8201005c96625c855a005a7b669942633538c91005c62669680160689aa1005c0160989aae15683ae1899a5a01c871a6b182a613b828a6a3832a02c851e3dc8f8a1a9a3210a2c2a613582626ab855a0eb828a6a7401729489d2189826e69680166b4855a0a982626ab8a4e25c89ce2559a8e1d084d29859aba096828a8b8867e574960d0a2daba01c871a6b18b460a983ea0989aae16985ce6aa85660ad8f6e449828a1959ab11d0c0c20eb896e25987420c349571899a5a01c871a6b1832a2e780b21478f6e88f89551f0cb9e74d47432bd8ddd189c0166b4855a25b896625a8ddd07dc08a3a440170a983ea01c871a6b18b4616582b63e090a63dba23e15682626ab80166af81f66a386260eb8741189c71a6b18b9e0ca855a0228f824298f6e88f89666a89d36696896a18987c125acb067f447431c69ac62e7832a1d09a5a02c89570b9846e6ae4743156808a1c69ac602e8102189c7e607241f725a8972156808a0a480c201781360a941cb2d1832a18940170a983ea01c871a6b18b4616582b63df903e3de8f563dba23e15682626ab896e25c897a01d87e6042831a0e29a8e07d8016072a3226aa85a614f471b15682a60fa82626ab89660eea4ee6af807a2d7871a6998b5a6b485960ad8f7e40f85ee01d471b1d0855919bca528e645ef1f98109163cd4a34c8c4d156c55a6b081b268f455b17b9aa20989aae19b83b21569a3e01a8a5229389ce358871a6169a8e6ae83261478f6e88f858e140875e3b086768ca938d1c6da5a0659a3d19bda3e6b18cae6b19a3e01a835a1478f824298b461c69ac219ba5426b3471b68f806a0d6851e3e090a62d185ee6a882a60989aae0679a5a1079aca)) (q (ReplayFast.packedGroup 6 0x13b8d6213a84165be939d05dc67a84989a21cb81765e98cc681757b30689f895e9e66e52e576b0fa8149268c67a05d872e26856b38d39c11268e126268876e26884ee13c8fee9639f167a897a65ec96b291697695ecd7c65ef86ea817472f19ea12619e81763f8867a05d90665ec98ae7e2872e817590b7719c1162bcfee505949662b84ea9a193e962bd46e963a2e64ec57b35f798da62b86e28175067088826638d824e1db808e0499065564c3ea1414eb39b4a095170ca125ec417719e8802170867a05d8eb265798fe68686c68174cc7681990a1ae98c9268e05e3318ae226897dd3acc1760888eb265798fe564980105dc176170c95282199ce24199e905dc17608885c28499eb681789a26445eb72b8a05d644d7c61ba97bd2b8d90a63286e26034177849822238d82665b9813609381761db876a08c8f32139808e105a7320c09e0a70483267a8467b19e8ae264454cf53394e16aad4aa03b939d6a9d36603b9349680da02055a589680d602057958d181c606192a021644dd2a8c68e128eca07658995fb59395f9589ce128eca07609c98dd577c64e808463f137863d564c6be81751c306881ae732a6067044ae3644867a2b88a8a91e91c299b9625470e31e8f68a0a8eca0762a28ad691e91c2577a66e0639cca0689f8a13c8d62042a05e825a6d21bc95912b8d91219e8ae21389f8a06e81a206ba0867329c1202e812601f818624ca375655e45e4ee591319e991257956270639cca8579625644d14a2a2a3da2708ad682d818e73281a27e28d3e3b255e73079375577d5de579564f52b816e5305633190a021589d40e05b941d470d632593878e5894dc3370a0a919ed1c2591991219e9651644d646470867a30756e73278e0e8284c1f53d816e923467b384a31e8f689c2685a0a2327867a6a996e62208b7a30756e7327867a22096e5637d36a4dc878e4d95647591966709c9379591dd2a576ce12591a31e8ec95d9591d4ae384a31e8eca07605b9955576d5fa81d539b59193624e686c66aa539b4e695d9591d6461b79aa9591d4ca1bd948157bd5ee591991265d55ef58396661b195ed591c6de1bd98dd470d1c254c8e1253e9a025839666598965e57ba5fa5915a0305b9541438c1a27324c1f825810a30796fa43856e7680a095470d532685a0a24709f8a3278e12220a31e8ec867a042a0967048c1e680a6d20d9816e5b951c33278e1222091c23cca31e19e810a5be5a17384a31e8eca0762678882685810a7a0df8a791c1ae704499f53e899e1e399b6318899e1e38a21685cf3238488828c797b70428c1a10596f9383ce0e685579b2cea75d383ce0e5e64ae32b8a05d57fdf4e7ffa0c65ed9eb557ed5fa57f4e0f31899cd0bfce0e0bf5e3b1bfa2d576dd54631894f976ccdc2913954d76bddfe1539fe13f7cc623f758a794c87695ffc1565ff49a31bc86fe629480720189a176acf0a3845d8f376a0a975ddf0681384567a449b3055815a26c5d630669c0d753cc3202b8ba21179d2f0b9a48632e56b30f498a60b696b1744ce227de5d0b3bc9a15740c6da1b195895a6c2f65a65ca75e288bd4f0c0ee4f0539b03b9399720c6da3e15ac329e9ac1199c66665b5bef2e8a72d6f4c3269545b376d9a6496b8d64a6f456ab1c496a96b5cb3a96146071c486051e6cb421e650773bb9075432ca7a4324a2f28ba7b95d6c9fa5d6400f274800d6b4c3429a551cb1e091c9313c06a313451f347851d371c06e3714a3f025a78904cca3e04c5acf121a2796b2e6f69da5ac704d8c9d043cd3e0435ac33bca59d654c3429dd4cc76548cc5432cef24325abf0a4a7b16aecb469465ab32dca7556abc46a96048ff23fa47d05ec6ba05e4e033838e01448d1222145aab52986c24e14e032778e028d959bf23184767c757f7446a1d5568d7f6568815e58d51cb2c08b2666f4fa387b91c933cc7821e18fa125bc96e33c5aa38069ee611a9c9944ec96644e5a8f0429c1169bcd3e8215a67259a40689957a7642980e0f497a5696c2921235a3f8988c9568dc74e8015a071b486c662959bf55787869098171667db3632e596381e9df60ca9e8d654c6da1b197c5577d5da1e395dd195ca8619557f35fc8875649c9268874c132da8c11628e2ee26051af46b823205c955946bd1ae05f89e609a589f2eaa166404574b722974a7af48a73b28ec6279a6d9224c8922298a61626d71610945fb51085fa51b507b41e9489434ccfe05c90d133bccee063588f28da71d61de23e433586f0c79df55ecc92e2b6499f2679a055e7e652254578b31fa7015d1c576164a3f13e8c8f605c421f1bd821e3938fa156bc11a1d84fa31a38fa13aaccb223441631c181623aa521f90e95ad33dccf63a8520f0a382928c9884a43c920e247921d5cbc53e749571702482cd5c4c2960a39d255bedc12782835a82556af7b9845a72656ab5be96ad59dd3ba59d96a95c3dbee0d09e814e5d39e17e93955bec61a18493b95adc61a84556af18694495aad6ce) (ReplayFast.packedGroup 6 0x3cd9cca16a91ce8258d6e3e98cda33a8f2e0da88a516ac3aa55a8d2e030a0a657194cd071df8a1569b0a6c49e0a071831a0d1834e0c7a0228259ea2030a59a9bd85da8b6a2a9071e0a27e29e0a15680aa16a81c62ba4b9706a9cc92badf8a07bc1ba82141c71f9840a2d49b066c388fa209883a81da09601e82ae6f88f7a3e089f26a08f563cf90a642a90b22f78be64308aea2e58b9a31a908669e9d5a071857e07b45ab8289f8a782840a16aa0862038d7e425c91a662480f93aa07621e891e2d545ab2ae895a252a0a201f9f8a78288c220385aa5ec9cc9203c40a93a8d2e81da0a60ab8c263db90a26fb9ea2030a711156c80e4258559458c31a8775097704a0a2561a09610580920529f160499cca88b9ea2116a24a39ad11a81d49ff0dba1dd25ac96a7a8455b203809270480aa7e2855a0c683660b3a095156e33e15648130faa2bd156df8a7048aba156882a7e29c1220487e627f8e17828a0962ce9f8a7c58c2e2eb9ea2739a0a635ba5422e4843a25490d6230a7712ebc42e2e78bde429a6e1204df8a2eb9c1116ae34a256455b7e29c12828882a7e29c1227f8aba7048e1620c88121f98a3e81d806e0248e3a829855a7a8837a9ab455b02b85aa1568f95385c9fe2db80922528e3a230a0a630989a27a8837a8a549a316aa4866fb480f70480aa20389a12ebc95a252a32e27fc19a732482b06da085203de0a828a7067828b527048aba203a0862eb91ba20a8f6e3e08a3e02590a23cf90a68259f1627f87e647049ff30ba0862aea252256894a82a8d3e230a1368298a7239a8b92950a1322f68cb627f846638591612ebde0a7049b0a6c4831a5be83260d48d627a8a022254895a6168bb69bb800e1f389ea17791b641f8bae120909520ae0768218b527048aba0ab8f7e3e08f46429882a25687e65ed813e023938a75497be82591c3950a0a673591c15efc3867a880ae9df57b781da0867048b520ab8f82429882a0659cca049827a0528f3252f482b3588d3e825a0a61fda541203de0a7049b0a6c488fa5eda07602597be0c696fa0c983529e18b6a20a880e7a8a0229828bb6003a2221778c0e41f9b22135a5c95efcb5270491ba3e08f3e2e9c91a2e98c6d5edde0a2d49c1201a87f221e8dc62d5903e0c696fa0c9835243e8f7e7a8a02296182b62eda0a634c848296c85ce0079bdd5e9c43610b9cca7a8837648557530fa91195b9cb7a1069c495acc3ea625563334891d957edcd649f9cca7a895df0ca9f263db82ad171c3ea1714faf1fb87953cdc08602ea32e0ea8101331cbaa0eaa2e92e9cc2e7c54acb0fa8c9d181e0868288d7e21e8605267cb768e246079e1a07517edc1278296fa0c98b627349ea10f8c32a825417716ca32102ac5fa2a281762678aca85e810a70483e218180aa7e28cc64e295fa2e94cc70d2835e0d99e0a808959e8254ba710a86522e940ab02a8d569e640ab181842a2a2a17a0429c12194a0a233195de7a8847e1209cca8299f1602a811630982860f98fae3ec8f3e58ca1da5d4a076875a0aa1de806e2858f3625e81c20248202754563378296fa2d483fe358a78631ba08621ea075577c3260d09e0a561a095331d38a7c583fe782a202876a0969b496ea31896d9181c4d618143e317e899e2a281762b2a17a0429c120f895de7e28cc64e2a33e57ed19a2f355df2a2a17a0429c1213da5e654691c30659cc9331c34a0cc83667829ea28258bb61cbcb6e30543e305d85fa2678aca0f886077e28a8a85e91c10f8c41e13b8a8a85e810a0f884167049e0a0d495dd0f8c4168289f1613b83ea2a2a17a0429c121949e0a46e8f6e87f83e20459cca2b5a47a1cb818e3e386052b2caca327a0a2685850649b9f892b2ccc62b2842a194841e7c583ea82890ba3e9a1d28c783ea0429c121059e0a46e8c1a5be4acb2b284fa7e2876e49b4acb2b28cc77e2a31e4704acb140a31e5ed8f31267c5fa2a2817608b9b0a6c4899e2b284de5918cc658c93d68cf8bce8988b7a32855db24d81852e9e0a27e29f168cf90ba3e9a1d22e99e0a8d38092704814a06692130499cc92e9d1ba5ac4acb2e98a8a5768cc657e964648493d624d8aca26fa3628cf8ca22de8bcd57eccc65769f8a57ea33e51e8bcd57ec71245a93c5331ca8a85e8ba63318e1222095f9576cba613c8cc6576499f17e8176267983e3318ba657654cf7a88c267c7499f17e899e53396479e58775533c17617e8ba6591499f05d85fa2e98a8a2679632533963205d85fa2678ba657ece128ec95fa81d563305d8cc617e56270e6839e3ac499f8c784e6384a3b281d8c9e267a0a1533c876484c18e6809cc9331cba63314f235339365331e31e5894ba7484a3d917ed5e605d8f8e17e45eb17a92e126ac7e625245fb26a85fa1da876e13c864517ec5fa52e49ab57981763e395e626a8ba617ec5fa58c4ba765789ab5b9a1261da8f221db40b72e980b60b948a71589ea1200c9aa657467b33988a505dc67a2008175268c1ae7e2472f))))) (q (q (ReplayFast.packedGroup 6 0x81da6d22d082a70a99cf9217c0120d182b60db9199149c0120d197820adc34602a9e0a0ada0961499ea222a88b620da08681d903e1fb90e607248372d1887222a88b6821a07601e8fad149e0a60ada0962e49e0a2d1834600480aa21c9f1622a88b6821a07601e87ee1e5903240f90a24399aae2f79cca21796f90adde0a1498346829801202a887235290fe7a895c622a88b6821a0760799c120ed81c1079cb5e01e832602b87f29a3a529070c4fa8e484a1008e1ea874827e1de8b5e3a880220ad897607081e69ed9d51149c34610780110d1c01282888360fa83467c583fe149434720d83ea829a0a200480aa21c9c122229f1602495868258b3a26a91620d149ab561a09687688a20dba0867a8896b1fe9951222e70a20d4347704834681d4837829a0a200480aa21c88368259ad643ba1fe222896a704839a0219f161ad8c56732496b222a0a602a88726b590f687a90ee88f9cfa81d896a7a890ce11ca05d25ac0120db8416876488b82980aa21c9ad643da1d243ba1fe88f80127828c4e7049f161ad9cca2179ea20caa0dd217c47e0e080ba500a49e981483720d95860044837828a0a600480aa20d9c120ed9e0a2d48c2621c9f162179cca86e86b5217cb5298187e620ba076961807a40e879520dde0a2d4a0a600480aa7c588367a895c602b83262e88a260b948372d488726169cca1ad8fb23cfa585004c0122ba480f43590da88f90360b980021e546ab1fb9ab907bc3ea6cb41231fb81221e5401315681ee0049e8202aa0a2825a33e2ce9f8a21c86067a883362e780b67c5460702180c20dd80f916ec3ea87741ef00499ca7a041c702e8101047c83a07140b730b842e90ca6e1004df8a07ba0a27e29e0a1028b527a080aa21c88a281d807a004a0960d391e633d8f8225d8f3e429a4fa31e8bda36d9d8d004de0a01ea0a27e2840a6c19b0e15a9ea20c791e62d58cf63db89f688fa1fe7c5842610b938a96580b60ee8012047a021156c8aa02a43479b49cfa048e4a2950411f30b8b4e3db8f7e3e0a23e87f903e3cf82de96590ba1e78c7616e85b6047812229e8e4a28a41c734b8cc502ac0aa0718346107855a01f814a049860682181a673246070d1855a01f86050d1d47a0d143df23089a90d1c55a0f7a0867e2807e0d1814a0498b950d1c55a0f7a0867829f8a01f83ea04d9f160d1a0960d386aa1f9880e81d877e8a68b764a3885e20d9ea1217c34e10b882920dc292030a15a987824d20acb462e781ca43590da88f8f720b9800284046ab0d3a75a81d87ee20340070be800684043477c583ea93aa0760d1a0a634686aa0c6a4611aad0961f9a4ea203a0750d1c07e6c29b121aa87e6206883e203831a0d1831e8089ea29bda76627a480f2468b551aac07e1aa831a0c781020309ea11aae4b23dba23e87fa0de1ad9ea2732839298143df7829f8a2ae83de7c5880e8298d2232743df2ae86aa825834e23e8c520fa9f16203a0a634891da2569cca1f9882610d811681da4b26f88b563db8a6a6a0a1fe42b83de4148c36222480f1aaa0962d1834e20387e6209a54281d90da3dca4b1203c43a1aaa0960d3894a9d688c281da132412a4b11aacd469f4455b51e8559181c41e3559ac6052455b78286aa8258b465be86068219c12156841e6c29b12203884a0258b764a3a36a30f8ca1203c7fa425899e349a0768298b922f790da40d891a73e46ab1aa8559181c55a3558b19156d47a7049f8a20a9c127e29e0a2ae855a82586061f9880e2f38c4d203cb460d28f82429819a9509cca58ca0a5181de0a2d19c127e2834a2568d22829899e81da6d295090da3dc8bce0ab455b7829f8a2f38a3e81d8b5e2ae8d4625687e623e834a314a5026f88b563db8a6a6a0a1fe42b819a4149cca2229632217a0a60be9f15071c0aa15681c642da0a278286062038aba7828836821831a7c583fe2d4a4ea81d807a21e896a1f9879640f90fa2e9496b93aa07621e9f1630b90969818d327328c6e86da0a520dc5aa203e0960caa5e27a845df17789e9181e0a27c583fe2d48aba20da086203a09625a87e61818fca35a927e7a881ca43690c62e9460720da0867c583fe30b83827a88b9e181900925ae096821a0a27c58c2e5df909613a8d6a981927e25a9cc920ddf160ff8b5230b85aa82588361f9882681d95fa0aba0a6229cf82429a54120dc5aa825807e7c5895a34fa0a62e48606981810273280c28ad9ea1181c07e7c5838213a9ea2052a2b648445ab358a7d1071c55a82880aa2ae9f8a07185aa07b831a01f9b0a6c49f16181a0960cd83627a8a02203088179d9810220588369de460730b883a55a895a252a6060308d2e2309cca7a8a0a6473978e6fb45ab8289f8a2ae85aa8219f168cf8c2e18187e6229a09635f8b3a2eb8fca0dd9ea1229e0867e2a0a293a83aa81d8fca21e8d765e9890e5a08cea5bc46072ae85aa821909635f86060ea891e5b645ab7e2a33e16a87e620e8e1643845ab7c59f8a828895a25288c2) (ReplayFast.packedGroup 4 0x8831a1569c1249f9ea20caa46282545fb01fa765156de0a30e8d2603883265be85fa7a88baa616a14a8fb402300082b600480aa0089c127c5927e7a89e0a107855a7329b2e8258b9e20da68a064455b1078d26121908e13e85270eb8769008c0220aac1b2821402315680030ad801202aa0a2008a0960009e0a10582aa6259c110aac002782841621c82aa7a8885e149a085217df1621c88a281d8632116834673245276b490da40d9cfa39a43471218d3e2369ace55b94020849b3d0aac4820db9216732819e69b84f9000df1630b88720ff8346704927e7a8832a49f9ea22e79f160ff8c2e2cea2b67328c6e43b90f688fa1d243791e60aa8bda00080728c89d52180a73280843472ce887293f8c4d008c2b600480aa0d19ea22ea8d3282888725619e0a7c58c2e0ff85260c68326704a39273280b204589863e98022217a075008c07a00845275619e0a7c583fe2ea8d321499cca7c98f6e46e82ae704a0760ed885f20b8c11149cd32121852682181b270483b64498501149c4865619e0a2ea8d3221c88a2236a0763428b562be9b6d0d1c2b60048d3202a84820e1814613e42b700480aa82983460ad96e67048526825885e7a883422e49c1221c88b6)) (q (ReplayFast.packedGroup 1 0xd082ca7a880269e040ab004800200880aa5b99c1221c88b6561919a81da0960db962601b9cfa7a8904202b8f49008c2b6004800202a9e0a) (ReplayFast.packedGroup 0 0x300482b600080225b9841a2de9c126ada09602a831a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,67174460),(1,1409960439649960800833573),(2,14317174956040),(3,8107686178672279),(5,108074),(6,14315832778760),(7,16868545252520),(24,17626459618958),(25,31321311876),(29,22280832846357),(39,32935873173),(40,16797136145029),(45,515680534697786913607719),(65,26887408265),(66,52514953),(67,2374719880105242485391),(70,28504847017),(71,16455282543241),(72,1025689331948080877572),(76,32131618447),(88,1182883747329690066463),(89,496790094862269765913604),(91,8812358572575),(92,105667),(93,5299931857844981254),(94,4406370307436085),(99,27694546063),(100,10351220562611727),(112,4331841709309774985),(113,13766481482372),(114,24753123380773),(115,43335317),(117,8847524773337796),(118,10351841726713381),(119,12252775786643),(121,1025256141130255059465),(122,15143297181332),(123,32140284461),(124,34426681015),(125,16315023723145),(131,6838365632402564),(134,16868546303148),(135,2310320022336858655),(138,27694480911),(140,81555),(141,41757835),(143,6838640511356036),(144,16524814698668),(146,64349421),(151,45154860),(152,9058701609640652),(153,34426666638),(154,41757838),(155,21381065870),(162,15971291318920),(167,4401291452862454313),(168,16524545215656),(169,970295056187289522185),(170,17620136917001),(171,20075359784997),(172,10280715587439108),(176,44124717),(177,30646816933),(178,15691170269828),(179,31316855428),(180,2273281190502578358934),(183,10347922430381574),(184,941938772593326706727),(185,10351220965264902),(186,55397013),(187,10351222040579590),(190,10492577332614666),(191,15898943250070),(192,3284542999021292676),(193,12530342776454),(194,15829952975015),(195,15828877659782),(196,15829951401606),(197,15829952974470),(203,8175442374234153),(209,32132915855),(218,15828877396617),(245,16524545183911),(246,125671),(247,15421267811913),(248,4619857596908850725),(249,10492234943714826),(274,15962004808239),(275,5480923567212484648),(276,8383646788771370),(324,2292234987869616190),(326,12674429056479793),(327,17693851638444),(328,2051487102957728377993),(329,17618136552073),(331,2310247085608601717892),(333,65631903),(334,7931148401453188),(335,32528492178),(336,32529540754),(337,16655125669522),(341,16792295131189),(343,160551),(344,20217631886863),(346,31327604361),(347,8536936703509),(352,6556959620233269),(353,4401709954073124885),(354,6202628171389477),(355,12530047283756),(358,53821076),(362,8213379964560009),(363,32246136385),(366,22591899693),(368,34418826953),(369,31852922925),(370,8494098757800584),(375,2051487104609281724054),(377,24744125606),(378,6795834684626469429),(379,44110409),(382,44117641),(385,43862665),(390,25813905977),(391,13378805574976060),(393,17487009743424),(394,10990115877054504),(396,3699591022661129),(399,8492652691022511),(405,4259435575464794824),(407,31722100795),(409,16518489894961),(410,95922),(411,108180),(412,32274501324),(414,9024755113737870),(415,4185192348230111782),(425,8385296055686671),(426,1894366525462956559),(427,3751996576701373995),(428,30783661714),(429,20493313791503),(434,6768205737049151),(435,55674485),(441,34418827469),(443,16521179755125),(446,34418826957),(451,32932193941),(454,2327981201389800975),(455,48324673),(457,125675),(459,16042560671909),(461,17616110385211),(462,34150121601),(464,8459659811025460),(466,4402421487757457456),(476,14317316513837),(482,17555872116399),(484,11406619798704197),(485,11406618723912196),(486,11406963394220548),(487,11406619798702596),(488,25952604724),(492,7508381876430980),(493,16315023724741),(494,14595962014340),(495,7191382288587396),(496,2217814715790440091784),(497,64349417),(504,8671741968469127),(512,8459668278001713),(513,2310108300318108201),(515,1705716888382521411653671),(516,61164077),(517,1050306038854765380963460),(520,16039743163012),(522,1894048285298019877),(530,15970888681608),(533,4620287241299982344),(539,16451657373322),(541,17622442811081),(543,6146716136868451396),(544,17620690885289),(545,4402417356131045948),(547,8670639898832007),(548,8811376986659482),(549,15489718099083),(553,10316663003058216),(555,30646815381),(562,15418160103485),(563,4511425704498366509),(564,1182883749945193304590),(565,16591643570349),(567,8318929986993260),(569,16383207118022),(570,14321487285390),(571,16383207117966),(572,16383207115918),(573,16383071587470),(575,4406372997044809),(576,7895894081202784),(580,2292234984099442741),(595,9023722183040204),(597,8601641915861045),(600,17209721459866),(602,2003299476452429321),(603,9024753373896354),(604,12250336228872),(607,1668178143975662226280969),(608,11970670340647444),(611,34288006815),(612,30254925972),(613,25012299413),(614,16797136160916),(615,31863181509),(616,3912760048242185),(619,8177645701632135),(620,8988468927544847),(621,22962928652831),(639,12186476694148),(645,14595416696841),(646,16799417866388),(647,1967161272925441551),(648,30244114476),(651,211),(655,61186757),(656,114363),(665,4582531385452196416),(675,1182775522678407211540),(679,32125832847),(680,153009814998457154985993873951766),(681,4582848250959426124),(688,12393708111573072),(690,32274487341),(691,30256771280),(692,34418833609),(693,34418833616),(694,34418831568),(695,3102881263864539692),(696,2346778279450777272383),(697,59091664),(699,16241461887548),(700,23381431069204),(710,32274487473),(719,6201801790736904),(722,12806297311397),(726,58828889),(739,2365515122253315021986),(747,501541105224551053938727),(753,16386434642598),(754,4583552556868868161),(755,17615851421741),(761,24755145314344),(762,213845),(774,32273436840),(775,7895339361157151),(776,27968494750),(778,34423030473),(786,17626477207215),(787,20080191621641),(789,22586135172),(791,34426707127),(806,8460705125734572),(807,32274487468),(809,6849948454386434613),(811,8460701361344655),(816,25168269057070),(818,9024755127649442),(827,1206439822641313962605711),(828,62490254),(832,4582918967193538575),(835,2365586930111887994916),(836,8495681052187332),(866,6556823548657215),(867,64875241),(870,33199580821),(872,5844735524361231),(873,11971292707461705),(879,13238136261078581),(880,4620279818109614133),(881,22279761463817),(882,8178677569393288),(883,18423023689),(886,125652),(887,17557085610673),(889,185125),(892,34423030477),(894,970295055908645915140),(896,2282522399502236216994),(897,4620675313902388386),(899,8459669889669728),(900,67224277),(906,8953353441747136),(907,1155104911853104697926),(908,6768205724679711),(909,34426698399),(910,8425106686974095),(911,13766487773828),(912,25952345773),(917,4185826495331062281),(927,47743545),(928,26267918565943),(929,3507191623460580272700),(930,17484863046265),(931,34426696351),(932,9024754725782690),(935,16522783293992),(936,22276404709925),(937,34288812749),(938,1182883749941030968846),(939,16523999670961),(940,4619862280056640060),(943,17626477227246),(944,34426713334),(945,34426713326),(946,34426711278),(947,34291182830),(968,7191377041473608),(969,48589876),(970,34284602015),(971,203559),(972,25950509608),(974,4406369501080095),(975,208749),(976,4582214044959669800),(977,207625),(978,14289808241462276),(979,221969),(980,27432946341),(982,6478055566499373),(983,32405564105),(984,42759220),(985,55932564),(986,196437),(988,201509),(989,196477),(993,2292234982623837237),(995,49114783),(999,215893),(1000,1206513645965821207741602),(1002,28506649177),(1006,4582213494395928104),(1009,213885),(1010,8458290648621608),(1011,1182775522677467684920),(1012,605636533941257971198484),(1013,213813),(1014,215861),(1015,2255887052760715821),(1016,17626474831519),(1017,3212765562724964901),(1018,17553723327163),(1019,81550),(1020,2310319747458951702),(1021,25146504338),(1022,204601),(1023,32927468164),(1024,2256064555841002057),(1025,27694548623),(1027,4583551327048089663),(1028,16524813650088),(1029,211839),(1030,95903),(1031,1163753641890540521332362),(1032,204607),(1033,208751),(1035,10281334063778325),(1037,201541),(1039,207685),(1040,208709),(1041,2256065244646371381),(1043,32002907853),(1045,57767572),(1046,2345046711555455740438),(1047,59063956),(1049,9024755121357471),(1050,28506663561),(1051,12185803234954),(1052,48053914),(1053,4477021459104336),(1054,7262026315899450),(1055,4006810749039628455),(1056,6836922120737924),(1058,11978432910473),(1059,8460699072551055),(1060,32946903764),(1061,16520107311697),(1062,7083676930625537058),(1063,16589230019214),(1064,199535),(1065,208745),(1072,215929),(1073,201581),(1074,13378667591008827),(1076,8988677133917858),(1079,203625),(1080,17611278546993),(1082,17622424167556),(1084,8174891275718697),(1087,31870771879),(1088,12815647582245420),(1091,4042416295539687455),(1092,17555867407561),(1093,16792291452981),(1094,51730597),(1095,6597816280586419758),(1096,1097585026463819270525060),(1098,34418830032),(1101,4439367835568378503),(1102,2272956472969282801801),(1103,16518478086720),(1104,31854774933),(1105,23129574025),(1106,34288812751),(1107,2143357926891024847368),(1108,10278585284708868),(1109,32405565645),(1111,32939022533),(1113,16524002021513),(1114,25814917679),(1116,5922332856618116),(1117,30112530489),(1118,2256065244640866357),(1121,8952115813512346),(1126,62214309),(1129,1087826157248697011297833),(1131,17546997218948),(1133,32677941928),(1134,10281332988987913),(1135,17209450118810),(1138,16587612308639),(1141,4256613390003505724),(1142,8460703375923343),(1144,34426680991),(1152,34279360187),(1155,2143864869658508988497),(1157,32122162831),(1159,29578851999),(1160,8354667072948872),(1166,8458294292183661),(1169,16518897294385),(1172,8495405234754184),(1176,8388060435266703),(1179,16518489395249),(1181,8601229325293621),(1182,31317905061),(1183,32124522121),(1185,8425382369387182),(1187,30659676804),(1207,4583130353959238725),(1208,6849877880154915381),(1213,6777820216993808949),(1214,31734471363),(1217,20081805642249),(1218,8317829114798125),(1219,3826243866034473536),(1226,34288804035),(1238,2180901626364667392041),(1253,6767928949369384),(1254,2346346145266863209993),(1259,7755433906362533),(1264,17477328736777),(1280,27694538374),(1282,13767293295625),(1284,14179598614031),(1294,23129311881),(1300,7894105629704243),(1301,6849983638758520891),(1304,12806282832435),(1305,23932512403),(1306,25005965882),(1310,121509),(1311,50684033),(1332,28507736741),(1346,23395376777),(1347,34284602040),(1350,14183638325391),(1355,64345812),(1366,6837815878689924),(1367,8531211577286306),(1368,12116919864357),(1370,16039733695110),(1372,6203878944295972),(1373,12668049059885),(1374,23380213668425),(1376,16723979890326),(1377,61170341),(1380,16518490705965),(1383,31321315493),(1384,14179607572495),(1387,28504842409),(1388,16791210354750),(1390,95892),(1396,8949636802314815),(1398,4349400908119741574),(1399,1893942594608318991),(1400,31721605165),(1401,15420584689760),(1403,8953349003623487),(1407,1154437494714825107368044),(1409,16378903728775),(1415,2996169743511343652),(1424,14663329332884),(1425,17622435717289),(1426,62496963),(1427,7190823250722847),(1433,62995521),(1435,16524545479340),(1436,8592966314908197),(1437,8952249487262248),(1446,2236405646241302401698),(1447,8458015777018420),(1448,32676090024),(1450,44073529),(1451,6483690697809447),(1452,23799861805),(1453,25817600057),(1475,2253823276285522374697),(1476,32791930933),(1477,61165733),(1483,4404040383354446901),(1485,4583550082975330344),(1486,8952246255810600),(1487,8812409389685402),(1488,7335878853892539431),(1489,3470298205608748542485),(1490,8385994259718191),(1492,51726893),(1494,4477021452532792),(1495,17478134841902),(1496,11971289486223892),(1497,9776435061256),(1498,27416660013),(1499,12113722505224),(1500,67224215),(1502,32405561025),(1506,4367980190407951522),(1507,188203),(1508,32273420451),(1509,15829280312975),(1510,2165570139425099270),(1511,4331844944100693134),(1512,4367980190405057186),(1515,4294617743824342148),(1518,63023221),(1532,17622439400078),(1533,30254913701),(1535,8951010109701647),(1537,15418978271790),(1545,10315903189158404),(1546,34125181537),(1547,1921997983236976035849),(1548,2310249382204698132),(1549,16796194261652),(1554,28504549952),(1555,16868546291884),(1557,16520107303476),(1558,31319215759),(1560,17472094007393),(1561,32274501292),(1562,128187),(1563,3752770632618889767),(1564,14040005124638),(1565,26745981390345),(1570,17555872118447),(1571,34425663201),(1572,17472092684852),(1574,16249115466408),(1575,8460704583081128),(1576,605636533943530016765972),(1577,8952249625698989),(1578,55669430),(1583,113339),(1591,7473132541086238),(1593,3465317336850131501),(1594,2346201810574659575327),(1597,13353363512452),(1598,32273436867),(1602,4618945975493359624),(1606,25146504341),(1609,16385488820934),(1611,8950600209580616),(1612,5851883828957705),(1620,2003299475244469769),(1621,4042414440107233311),(1622,130747),(1624,4186670233060145193),(1626,8457468049184935),(1632,2237698376816675337),(1637,15420864111181),(1638,26267918594670),(1639,596043884255881147994151),(1641,7895060588826689),(1647,3912760448536079),(1650,61164169),(1661,16520364748815),(1663,7887904620439597),(1664,7261198185168911),(1666,31329710729),(1667,7467624224297541),(1672,34284603067),(1673,31730014915),(1675,17486993223745),(1677,6482798017280049),(1678,523249332865300922278940713),(1679,2217886738614036551834),(1680,3608795632949811752),(1683,938299795181423119),(1684,8989294401258658),(1685,8212346883627176),(1686,23668278926),(1688,28509049029),(1689,2217886527369828997274),(1690,8178122433841193),(1692,29976774701),(1696,24206461151824),(1697,8212346883627145),(1698,16246159473197),(1699,9020965732251656),(1700,16035036089990),(1702,7858231926880297),(1703,12530342776457),(1704,8386544015536175),(1705,13766485359625),(1706,13769709223945),(1707,12885122160547343),(1708,32945576108),(1710,3699313055910415),(1711,12530342776479),(1712,2256065243031828024),(1714,2282522573839517162633),(1715,16452052925583),(1716,12673878489058825),(1719,4295601049061874729),(1720,4294759441364491396),(1733,32273434280),(1739,32140284588),(1741,15490519745695),(1743,66928278),(1744,58820127),(1750,14311925762056),(1753,59091651),(1754,2364142396675182580260),(1756,4511584128113225),(1758,34288796336),(1759,4406374602403381),(1761,13449243308357151),(1767,3753900386864370218),(1777,13378667594151477),(1779,34418833624),(1780,1840990801943611913),(1787,12885122293981735),(1800,5372203513187933706),(1801,64845471),(1802,57750661),(1805,2180467588098120782405),(1806,49102486),(1807,14663332742303),(1814,2365478844541708590153),(1821,8314800894401038),(1824,2292234982623832623),(1825,8601226628356141),(1828,16659698002580),(1831,6486178581737525),(1832,4295531781314124934),(1833,586260312361920717789430946),(1834,9023997977327673),(1845,8424486197093007),(1849,32132910735),(1852,17622435407936),(1854,22279223282185),(1856,3356811078247153182),(1857,9019453372170293),(1858,8459659809964097),(1860,4185541234463371824),(1862,13238136257932841),(1863,55936663),(1865,16791486146613),(1866,58818718),(1867,1164148211437266816518),(1869,10351221367918095),(1871,13491067975685),(1875,4440864526978569),(1878,6777926045398510136),(1880,8594348223521295),(1882,2310066204542041168026),(1884,32808217284),(1885,15965226039343),(1897,12116655890477),(1898,32405564097),(1899,4257672150975017525),(1900,28484872757),(1901,32265787949),(1902,62996022),(1904,1025597568283200200196),(1905,27694538377),(1907,8988599944825998),(1913,23395378831),(1924,8174200843958319),(1930,16524545476781),(1934,13449243309403695),(1937,17610473240625),(1941,2292234982086176821),(1945,26218151055),(1947,17487022115502),(1949,6777925769841639991),(1950,9057804894703793),(1952,17615844081724),(1962,2143575159334322085929),(1963,10387031881980974),(1972,29583553682),(1976,4602519490029769378),(1993,13689750181400079),(2028,30115987585),(2031,1025706569880248262153),(2036,28362481289),(2041,16317849100968),(2044,4294759446740548746),(2045,17555872135369),(2048,23396695183),(2058,4349789523488366767),(2060,2365369490687534592009),(2064,56732355),(2065,9023441780895789),(2093,17556547420847),(2098,6838367111687812),(2103,5378642594998538279),(2109,66942623),(2112,10280714513697284),(2113,32528492181),(2114,566865534806481813436712090),(2115,22280833894933),(2116,17209723298955),(2117,25817575481),(2118,81558),(2119,30115183736),(2120,32805857988),(2121,93855),(2122,8310941585006125),(2123,8108099708470426),(2125,12815647311419435),(2126,34418825929),(2127,34426707131),(2128,15489718391438),(2129,16383207117454),(2130,27836912270),(2131,16383070510219),(2133,181077),(2134,13353362459780),(2135,27690294799),(2136,8425243860378778),(2137,8460704186473646),(2140,8847113526539938),(2141,4151347050741056666),(2142,17624591612105),(2143,43599907),(2144,15489719176334),(2145,8811378329097375),(2146,16935246204054),(2147,9056771813760168),(2148,32528492167),(2149,23395376774),(2150,16510019230313),(2151,10281058111080964),(2152,32537422357),(2153,63530651),(2154,8953348988664441),(2156,16861283309733),(2159,7155734524663464994),(2160,64311461),(2162,51728549),(2163,59093200),(2164,203557),(2165,15490522110117),(2166,26486067365),(2167,23129574020),(2168,34426713247),(2169,32677140652),(2170,203589),(2171,8989020060222626),(2172,4403021346264126598),(2173,29173575334),(2174,185137),(2175,199467),(2176,31317905573),(2178,59857061),(2179,30646815364),(2180,64313509),(2181,9058701609624236),(2182,52499078),(2183,16383207119558),(2184,8670639898856598),(2185,45174949),(2186,46485669),(2188,201515),(2190,64344755),(2191,199463),(2193,16860746438821),(2194,3842321375841801),(2195,10383794401466408),(2196,16863704746628),(2197,48328355),(2198,8988949989127855),(2199,3470297994296363876917),(2200,8354875116201114),(2201,2217886738614036568218),(2202,66940575),(2203,56966798),(2204,3825926647516031552),(2205,17555867409094),(2206,16452052139151),(2207,17626474835631),(2211,34288796344),(2212,6849983638758520373),(2213,30645766788),(2214,62236869),(2216,59853357),(2217,59087561),(2219,17692237070513),(2220,16593392079502),(2221,1913118077396995599),(2222,16524543875235),(2224,26268053304887),(2225,8354461990884038),(2226,2292234985306615861),(2228,151333),(2229,13449243309407287),(2231,4511425704496552090),(2232,32931145362),(2236,4187377981426866377),(2237,26267918594622),(2238,17005043355816),(2240,44110470),(2243,55650951),(2244,65877140),(2245,24603604110),(2246,63292105),(2247,67224265),(2249,15966585308808),(2252,32805065412),(2253,7614145052086405),(2254,8495816872352361),(2255,9023440707156013),(2256,567737355584182770225186),(2257,4477021452532756),(2259,27432933513),(2260,64343764),(2261,6904026559683809368),(2263,12709063000365100),(2264,16592989691590),(2266,4511425704498387076),(2268,16522772804173),(2269,26881102468),(2270,34291178679),(2271,27425578628),(2272,28639315103),(2273,3735817413582200452),(2275,125603),(2276,44113545),(2277,8176542962242212),(2279,15489718126728),(2280,7226149638835332),(2281,3500961729889246852),(2284,28507738309),(2285,16383207118025),(2286,8706511870202504),(2287,16383207119502),(2288,65923812),(2289,16864779538629),(2290,6903672856501586966),(2291,2346201392622937601567),(2292,6777926045390630453),(2293,12393708110520397),(2294,67224280),(2295,16313948932740),(2296,11441799867419140),(2297,4620673869442281122),(2301,1211282129203047132136610),(2303,2226568868008444118170),(2304,17626474837679),(2307,15829951401615),(2308,44125833),(2309,16593392081550),(2310,16589230792334),(2311,4620181425272742063),(2314,26880053894),(2317,17622442811591),(2318,95907),(2321,23129574037),(2322,4620674144597542050),(2323,28485937717),(2324,9024754724996258),(2325,30113610810),(2328,32140284584),(2329,6203733590430247),(2330,4619860079953345069),(2331,17624595290817),(2332,2310249386641485844),(2333,10281059185872421),(2336,4330504082799492623),(2338,16655125669525),(2339,58801272),(2340,1135576565281500757056654),(2341,34139075191),(2342,298910405483810527054027113626),(2343,31998188233),(2344,185157),(2345,16387099433670),(2346,17555863728301),(2347,15966583967789),(2349,15145710468758),(2350,8213862748890262),(2351,2273154701308775977110),(2352,1140123200426475392943258),(2353,12529525092917),(2356,32928516740),(2357,32928516757),(2360,4620286971789729834),(2361,22580064823),(2363,31328406153),(2364,16592452820682),(2365,7985977137737),(2367,10316525698324524),(2369,6768202503454263),(2371,30108892200),(2372,14177456166025),(2373,17691025178801),(2375,8459659811551353),(2376,10351427123695119),(2377,27690344070),(2378,10351839440555526),(2379,16522655367744),(2382,10351839037902342),(2383,20218434833935),(2384,12674015933009960),(2389,16447352950406),(2390,2346201817042747686455),(2391,10351839440555529),(2392,16589230805679),(2393,13760154599993),(2394,10281891470002709),(2396,7258854982958095),(2397,4041145122525855784),(2398,15828877659785),(2399,4041356228758388782),(2403,12530342776463),(2404,16448428265639),(2406,31320526473),(2408,16036109831814),(2409,17692776288423),(2410,15691170269833),(2411,31317904009),(2413,10317281478887464),(2414,17487018132088),(2417,4042275347587439168),(2419,53565575),(2420,8601228238944301),(2421,17555867409038),(2423,13449243308651070),(2424,46485129),(2425,16591650660033),(2426,23126901292),(2427,14035033555513),(2428,41482305),(2429,30256766665),(2431,16383070527115),(2432,16589230019247),(2433,26887659145),(2434,1996074744839839223940),(2435,13218598912057),(2436,31602348200),(2438,4403832715773007914),(2439,7507624615810182),(2440,23129522737),(2441,15973171958408),(2442,23395376773),(2444,63029406),(2445,605636479971047367547454),(2447,14252499100335),(2448,67207737),(2449,26199199117886),(2450,15487969608863),(2453,8386755977633967),(2454,64349349),(2455,13767695733380),(2456,4439931887864606383),(2457,28501166741),(2458,24469094966),(2459,34423014063),(2460,34284612289),(2462,17555863729847),(2463,33612203679),(2464,7329706381972009),(2470,17472092946996),(2471,8317554251601028),(2473,8953353283631737),(2474,2143972110662565974692),(2477,17487018164353),(2480,27694540431),(2481,8457466807606313),(2482,53565603),(2483,53577388),(2485,17622442811593),(2487,595841864647958121852769412),(2488,3746602165178009931815),(2489,5263726725977360900),(2491,16524004139688),(2494,44111497),(2495,34150089312),(2498,9023439096543277),(2501,7755158083155087),(2502,32405560001),(2504,32405557953),(2505,16035440316038),(2506,26080788117),(2508,12736898866825),(2511,9024751764336278),(2512,4618171372370163753),(2513,9056771813760172),(2514,29181169801),(2516,22349963628584),(2519,2165429058339360262),(2520,14388847512708),(2521,22588232324),(2529,31326310597),(2531,4294759099380866698),(2533,17622435721897),(2534,67224272),(2535,16524545476813),(2537,67224145),(2538,4349824847988490924),(2539,16593392080073),(2543,6203875995443247),(2544,2996169743513440806),(2546,50688129),(2547,23126917676)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32123,get4 s32123 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32123 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c38dda21b871a15ba16208890b515bc00e0008d162c38e661508a6215b82221d59a0131dc73a2a283ca31d8bba7398222345875654b8c110bcc73a2a2a17a3848aaa08b8c7235f893605c8d764318cde33482f20dc848e024828e04c812684282be05242f30f2848a0bc8d0a27d8e2684550c708b831a1ce8a8a2aa8c760dc8d8e4128d168d49bce27190bb09a90b71d58c11412e16254b8719363ca8a9c54d7708b80922a280fe00f9ed131dc73a2aa83ca2ee9ce63458d0a858952e1d39caa6be9b0239b997931cc7521ce441b1068c752ffc3be2eea6a90b8c756612a0927a78b9e0b8471b6bd9a96697871a6c0475334ba79912cc75212c8d8d1d4c4b641242e72ff8cc9003c2e6003800233d87527de8c7235d4fc38669f863cde3da2828dd935ddf7e866a1c27e14c737de9f7e35d964631c85ad35ddf7e37f8c738669f862e08c7299640130048fc26848ef668a47530b9875235da31e3064d770038cf60de9e5a0ea9bb21d496460c682e67e0800235d8e9616b4d777539ebd1d4c00e0b98cf600097160e987767d787520044bcb2f28f350b9c2e633d8d6e35d971540ecdda7e14d770e987750b9cd6e35d800233d82e6250892a05c8b6e0a38cca1ce42e733d8d6e00380020b983a619342e735b8b6e35d9f7e7d7903a25190b6305810a2ed9bb2796833a0b950b735d903a2519f5e35b8b6e7df831a0ea837a6ec82e77e09e5a2e8828202b8f527dc8b4e1de8c260249ebe753845e0b98f8a431909a360908684d83ea875814a37481267e184963879819421cede3b594c1414cd8e412d6c636396d23bb96cd40ecd6e2db828e402c73a7ec8cc93ebcba274b400f000800e3eb4fff02481468774faf1db8fad3f0cefa7424faf1d594bd3dfc9ce2938ebd003c00e33d8d6e2db814688246278c380f916bc62616b9a2e3bc9a313cfd92e6484bcb2f28ef63ba99e53cdd9426518eda64d43630d8954d304d84a6809cc5003cc120038cf60008d6e3cd80921db8f3d3dee31e0424f3f03e8c5658184529b1968d3cdc3a21dd8d6e0e883760c68f363848b553cdc0121318f352d5d7ba376a0922d5a01d3cde6b60048e961d384ba7b9a01a8049e7230c8b926674c1300399ca33d48235ca96ca3bc97250cccc12605406730999bd004d13e657400f0038cf60008012019833270087330cd9b750ccc3660cc9e91019c00233d800e1cc801302480661258452004968e0b38d6d004c06611484960048d6e6058d6e114849630496465f884c63b788220669c7e7309d4e71e4c136008eee6044013019845212583a6342874e3048d7628f8c0601983a6342874e11484963cd893659197d600497d25f397e65fa813623fa1d65f64f371dd9805385d75e603a57e6024067024812605283ea01981ae208db967019c0a7009b76208845e2ce8c2e2e4a6e23cf90a64408ef22f64dff96ea6a69479a3131ce3c237f8ebd019cc720248065363c88a5c68ef65cc4c73024812605283ea31c8d8e06b8821363c74e12e9bd6806a01679c9ee68048b3a02b9d4e3b9a75d31cc1261dd801131aceda5bb48236e59c0a6dd842e1338fbe3ed8f2e113e1fe83743636189535004c09205283ea0d880120b343631d39bd6806a01679c9ee67538c261118ba29b88ede2688f3e31a8c722d389068028822803401300499722db996e0d8a1aa363a3c23af40132db8d763018bf20a38012531836306b8361004c7263768e12004400f1138cf6000800e3d5456f72f9cb27189cc67258e6e15b473302487310d8dc0639b9c0d003c0920d884ca1db80921cc8d6e0c68ffe65ca52e12d8f369b180928a58af6903800e317a65684695ed0d8c7320d7c362700835e80443630d983626f547330c682cd113ccf6000844e3858d6e1cc4f5706b97651ccc0923ff972a3cd87321db96c93cde05a39ba05139ac73268d4e171139715222cef23be971d113c0920de8372113888a27d8d0a1d38e260de8d6e0dc8e15222c12605283ea2229bd606da00d222cd6e1d3a79a1dd995e64e891a81ea07e8209f022ce843a222444f0de8d6e0dc8092113814a049812e27d8d0a1d38e265e7964665b444f0de83720a383ea0af844d385c77665b4d0b6f5819a7264453114843a10d9cc127ddc020669cb9113cd6e1d98d0a804a01a805a0067b98c2610c844e27d911d342c74e3428e2665b4d0b4b09f06823a04e10e8e9a5f8896e65d4cf72bb8001331c1a6722483777f883677d4817030807e2054c7b01f831a3154c776ca81aa6ff4c6f31b9b520d99df931bc34e0d29c0130dd61e0d2831e6dd4c131dd97e12e9c1aa72e4b9b01fa3752e5c1ba81f4b57389874e65b4aeb389a01928ac38a1d94a271f9a375072cb5e01e879692881c927dd0263f049ab2e48ba27a449870689cbd222cb92389874e2f6a1fa133455b1569f75217cb5293f91b920dcabe383455b0679c89106c1b60669cb50adc76e1ce40ab2e89eae95740270659c89008c19a71e4013252873a7eca3f5) (ReplayFast.packedGroup 6 0x16b835d199d41256945af13c818235aa5ce0978cf6342866631783061a982668c0a5ce317830684f825e4e385ae23d825a56248f73b185ae28d8a5e394825a093a48a56595a6318865d199e5ce38586a60c1830e8498bc2055815e23d893258d866658e48f725288f68538d1728c8a5a70a8149342cbbe72f4cf713ca5ce865a12696390661198e15304d92e3048ede66b435f1d4800e00098060d78cf68269f0a11a9cbd33dc00200387520d7980613d86a60e08bfa09781962efdc6e0ff9c7d0d7c73a06084f69738126865814a0888c5e023807e0d783162efa3123af4cdf2d1835a96d8c4d2fedb96702846a6ca4bef77e9c020c99e91119cbee1199e9a1159f0d2fbdefa815845e7a1475300384ea13b80021ce98061d486a62b8cf7e2ac8c5e3b289c241f475300384ee000873a60184ea414813e060875127acdda2e24753317a58e3159ade16b846711c846679345af8139e860d09bf50d7c6420f14183358835e826a07e77f9f0a30c85ae13c84ee138a5ce6a49e96117818272f88c67efa302701418313ba5ce138a07e8268182865a126088906619da0522af8e9a2b845af7c28c32358a07e6bf9afa16b842a13584de97387527a58bee72f88c666f9fbe0c89c06805807e040881a20f85fa6b289e92fbc42a8e49c06814832602b8e9a3eb4753137a5a289f873916bc5ae13d83861d445af358a07e13a85ae1d4de96117980516bd85a2eda57a72f819e701435f35887522fe84f213b84e20978c723b1a5ce097835e2fb8e160c386a6049951a865814a9eb82220238a32093435f9e18c7621e85ae24799da0d799d12fec7522bbcec61ce47533588a561d48c068ed8bfa2fb8aee0a4a6ca13b84d660190061a9c6a67a69e4e11a9c792bbd64a694873a13b84e2097a5ce0608e160c38cde1cb47531d48b062c5a6ca13a8c151d4ca56358875233d84ee138825e0608c7223b8aed33dcd625929ee22958cf6135825e31c8aee23989de3b24cf729598063348aee23b985a317864a5ad9ee6806845e79c4cd38209f0211a845e72d985a7a346a733486a61179cc1337ccd211783fe7804cd37c3847671f4c7777c83fe7bf4c737c083fe77d47532958d621ce84f213b84e20978e1631ca5ce0c3872e06088ee1d48aef6658aed060e5ce2958a36500812606088e6278a4b531cc25e93c8bb6546872e1d48aee2468c6224599a92bbc5ae247890a6704753820847672d472f75983fe79341071388739003c7520b98106000800e7df8c722ea872e2bb4c733f09f791cbcb6e1cb47530b9875235f894225181067de9f7e0008aee3d49f72384903a3868e6e31c9a0e6784c733868e6e66e475300387520b94c1364b99a92d5c0b29d74afb919a75d1d5c1566a942e700082e61d549f70c99bb11d3debe1159f6d0b9c76e000800e1d382e6041800e00089f67de873a33898064149ebe2be9c8a1189f6d2bed2167719e5a0d09bb127dcd2e7dd873a33881b26ec81a67719c890b9c00e00082e61db874f33987390b9c76e0b946673b5963d0d7ced667542e7041800200384ca0b98aee1999f860d78146884435f33882e62bb9f7a601874e7d78e26208815e0d79c89208d9fa6538ef667b474f0dc835e9ef46677de9f7e3868e6e0d3da1e09e99790b9dfb20d382e516bd9866638eee66444cb1ce80010d3c28e2bb431f0d3831e0cd9df90d3dd660d39e91041c00204184ca1db814609784c652f44cb16b810600380021998aee1d5876e1d3828e20884ca12d92c25f8896e2e18b8275c864e2d5494f06a9c7a0c79c6d199c756591866621bccfe253a799199c66621b84ba52f486f5f88ef260547571db801116bc10616b80011d3cb6e40445af1db85ad1cbe31e302471b988916a1309679169c2ca87684b32bd8afa3448d1510bc22274a43cb2ada6dd09ad08209a426f420826d041c00e00081060f28ce61db81460978df212b98050f2c106000876e37c8739041c76e000800e33d810610b8ce610d8a8a7fd82e235f8a8a7fd810a0b8800238483ca2a28ce233985a510dc4b2601442f3388ce6024842e0dd9dc60bc98062a2a17a38480fe02f8dda42e442f3d5835f3388172339828e54682be33242f30bc9c7e10b9c79041c76e04142f310d8da1041ccf600380021ce8a8a85e810604282e2193835e39a82f1169e27a9b0856f0889ed10f2c64e0d78d0a27d874e38996cd0bcd6d25b38ed65b542e32ea872d041ccf6000873a2a2a17a0038e120bc8c7235f893604182e20f283a21d58dda6129cc6376984a75843cb1ce8a8a85e8e1231c8d7e0b8842a0c6856e0f2a34e0fa8dda1d584ce6128fb67c49e9e7c99cc515bc37627d8d0a39a8e2665e908665f42e310a80920c69ce68dd81260f2814a0fa864237685a60b84107000873a384831a2a28aaa00381060dc856e1c682221d58dda304471b4128d162c3a352399871a75a456f89e82223634107000873a38480920c68f522a28aaa0038c768dd81068d380fe04d803e)) (q (ReplayFast.packedGroup 6 0x33f8a362979c2a5eb459b00380020bb82e6166833216983ca139825e31c904a3cf45a7166800e00082ee0b985a613983b643345a7000833237f84fa306813e1198baa404989e0078b6a1f3a33211b8c561f089c23a38ec27798a362979ed1166c00e0008dfe0bb82e613484da097a6ca9b38e9e25b872e1328cf60ca8835132c002134825e31c84ca1218fc1132cc721368eca3f089c2277a3921f043cb13e813e3a7846e31581110d7c4da8e481123a742ef003801200042a77a39f02117a0810a2c3ca4074107041a7c279c4107041832664c9dc9041db520c89bd5003c00e0b9828a13c8146050a1de0b98002003813a051825e0a284f2138810624f8c720a98fc242282ee16642a70038146000825e394810624f84c9041c2e60a284f20038142051a1de00382e60a282a61698146000825e05084f238f8e520418d3e4859085041ccf63bd84e213c887235a892a22885160418d0a73e87f640c903e42890fa2bb835a77f9e020d79dee2088c5a4474aef59f815e5b7482377f9d7e30b8c65169c00e051800209781420b9828a13c82a638f8e52358985a42142a70b9828a13c800e050814687785a60b9828a13c8002003814609782a634c8d3e3388cf631c8c120448e521fe96e224396dd169c2e60a284e213c800e05081462a5882216982e62088d3e34c828a13c800200381460978c7233d8aee304e6063f04aef097811239487fa5b88c6a5ba48230b9828a13c800e050814687782a70b9800e0a284f20008146097882235a88a204282a5208c4f2358810a43647a73f08c71132c1b231c42a721c81120a9428b000800e051825e0b98aee34f828a120927e13d836e31c8e521ce8ce20678516342428b304800e0b98aee34f9a2634c80020518a96132828e1ce8ab23358ce613d839a212828a1e99a5210ba2dd132c00e05182e62bb84ca33984f633880020978d3233d8d3e60190e60eb9dc6342867e0578e2620850e700090db05190cf0978f3f31c8e9b06c8e51304c00e0b98aee34f8d3200081460978e9a3cf836e49f8c7233d8e521fe90ce3044f3f0b98e9a1378aee34f80021328ce26018f3e26cde8e7c0845681245fb17e89b1433cce23cfcf3e247890a20899f23bc99493cfd0ba647890e6484c133048f3d3a6caee00381460b984f633984c9334c96e1ce4aef00381460b98aee24f8d6a3019586000825e0508c7206c8e9a3158fc12bbc002003814609788720b98aee35a88a2334831a433836e0df83823948aeb33d81063bd87f673e903e4398bde2f98b922ba50cf0b98cd21378002431c46660142a73948cf61cb81063bd8b9e1fd82a542ed9a63be8ef266a4cd300381460b984f62bb8d6a24a817204e8142334829211f826a74a4cd3003810a0518aee0508cd2877811141fd1ae74a4cd341480012bbc002003814609782e635895862bb83b61378e5260181b23344aef0008aee2da907e1ce50b7772832679c508731c819e342507f8be8ec92bbc00e0b98d620008a9622f8a562bb506778083fe7c34e9b0b99586000800e0518e5209745170339401041cc7681a400f00381061458d8f13c84ee8894d7717ea06626cc7fa6fe45fb1fb87f27004517041800e105809227f8002041800e105851613785f919fd6ae79c45fb024814a049980611bc46e3634517041a22a0034107000800e0418d7613884ee13ca5ce95584ee0978d3e31c84e213c8d3217e90661458ce25468e9a19f89b1145c25e1458c71419c25e412c07e05281263f04b57245891a5b849b31cb8cf63bd8d0a3a68b55145c516246971e95d972117ec25e1cb8cf6044832a01f85fa75f9dee052823611581262af8e1634289b25664d77000800e35d810540edcba0ca9c6d35dcd7613a825e34f8c72137873a338951a3f0c1a63424ef72ce8b4677f4cf733da0893a6c72e342845a0679b9535dcd761ce8ce69649216018c06274a4e6b81e9df60d69bfd35dcd3e1ce8ce23398d3239a9dc641498067848d760ca9e8e0699c7939acd32044905111bc46e71e845671f446f11b84627934e536d49c060ff9b95154cda276f855273f4da3153857e7484d8f72b9e861169ef935ddd7e759845a71b4c7331ca07d186c61a5aa94c12fbe08e7c1846a72e48f77be9dee0ffa051145d7065c08ed65bf4107041800e105809214584f287747535a4867f5a28eee5a5451704180920038416052812614545af105a1dd145c00e105800214584f60db86a66014517003847b1058092137a1dd0d7de0271b847a77b42ef02e818302080f9044c75219f4107000800e0608d6a0d7842a13584de138825e9b3a6ca97381063a58c5e9008bee3428d2e85f872e16b80b201fa762052810201281121f988f631d8cf62ce877a2e79aba7809d7e3098cba44291063cba1be88c82ee36083e614585471519dbd34bcc5e3a483112fbc25e11fa39216bd0522fb85ae1cbc72e7a54cf777e83fe7c148f78229dfe6ae9e951d4cbee16bc32a0d09b510d7c0020038752) (ReplayFast.packedGroup 6 0x34890064ca8cd630ea449054c0da00384ce3468d26070831e1a98ce63388d220bc83be5a296862439f7672da07a77d87727a381522d184423be8af90efc00e03684ce34982f2169800e13381c20368d1a34983c222283be0468506348825e1dca4ae0bc8c3a32888b606e86a9141cb762dc8c86141488b00384ce0368d261a98ce60bc888a493924a3bb9241222c6a603684ce0038c8a348932a33244cf004800e03684ce1db841e2c688b613e9b2e22a83321da83ae75d89b221285fb17e881d208defe743897a7c444cf1a9800e0368cfe33e888a1db84da12184d26cb888e3a784ce208488f003876e13488aa327488b30e828e2de8b8d1aade5a7229da27dd86aa7dc483381e9bfe1fda0611a9cdfe003873a91b80d9189c0868a545078cca34d12dc3ee7bf42a300ea429070d47a00340db003947a036876e4318492036c1c20a880d9119e15a898443700c805608041c307084da00482a307084de13c90c5070c1c20a884920708e9e070843613882a31198751070c1c20b9807e12d800e9d9831e0b99a9a5e491660a888327f49a5e06a9ad90a8c2a2306883e92e40830208625070c4b6003841e070966e2c29fe5070c1c204444b714182e6124807e9d984b61a99b3e54246a700385060c78d4620c894e33144b738584b6222450700384363528d5613884ee04499621198abe4908e1601f964a3328eca32189c2277a5ce8b1810110dc5061a9980610d888b7969ebe1179f8120cdf7661b9e8d0c7c31e796a4667de42e70b98c3679646a712485070048506414800e352a39204445071a98506601482340e9c79141c822003841e14148231a9800e3528d562089c7a71f9cc271b9cb672e8ba230c8b460ca88322228e9659d488b32e910a22290de2f6483320c96c5208c00e3558d4a1a9882222389527a6a08e78080b22d1888a9d749531a989527a39df67c0a07a02c8c322d1a75e3b98fad254c8c6254970a906a2b25bd89165b849532318eea3be891e330910a4378f2e2f9a53e7a4488f1a996c620c9e8e77d9f0281e80b22d1a75e3b8a08230c8fad20cc91a24396be90596c1208c00e3528d56133c1a6658400710e84ce3ef8fb6874a1fe001481f66c99b63bb99a1114c4525d247c331b9da26ec835a7de455b0e38775106c41a1569bb11e9c37a20e808638f467f11d8c263eb45bf72f83f671f45af2ce9ad230ba35d009c0265db45a71ce8ce660140273d58025166c7f69d49cf9158d1ba3799ad1151cb3a02c8e2611da75d149c1b281f44cb02f9135110c442893856111bda0a9d9a4b90bcc2f29ef435f5ce97363bb835d0f2ce26337435f3b597210b9cc3627d9da1099c32670440d749f8c5e6a7403f09d9379003c2e600f80d6051800e09984fa0e580021da80110bbd54654c8eee55042670b9800200380d600f80121368ffd00fc2e6035813a00f82ee051800e120830e000825e13e838633d837e16a8e260cc826637f430f41ba1262a7426734282660c342ef00f82e6978800203581460978e5200f887200382e60bb84fa0c683860df8aea2288f3d0bbc002035803e051825e0b9847e11b403f0b9835e00080d6051825e0f28cf6003803e13e82ee0cc8dfe208834631c85263a643cb00080d605182e60d7800e00f825e13e83b61f083463cf435f000800e00f80db119833100fc2e6000800e0bb803e0d780d6051825e3428cf61cb84da3a78dfe044832a09981c277b8cfe09699f65988eee594403f00080d6051825e0b9800e0bb84da306a63e6c5979204e8e9e37f896e00f848634285a645984c900fc00209788f61cb84da46da13e3178eca0369472279a39216f9b3e39481860c9803e15140db1368d0a3f085a64598c71035c2e6035841602489fe0b980d60f28396036841602495860528126003800237f8332099867e7848e26684827659743cb035809216b82e5036c0d602482e6105800e000a1de1368011035c2e6036800e0bb83ca000859a1e99cd62ee80d613983860df825e9738cf616a8d0a0c58e2684998120c3c15659740d7003859a0f287a62ee80da2548aae25687ce964830e03580460a4800e0008dfe382a3e69cf888e207883227a47a716682e60bb83ca00087a613983860df825e33d85aa389800e00098126778dfe68aa13e318a12a64347a716687a60f2459b0b980da003895225687ce0bb83ca134848211f979e97f8d15036c00e0b980020f282ee1668aee49f8dfe03684e643340db2ee9216964830e38280da3b08a56311a4912bbc2e600083ca0bb859a1e984e60e090cd1e9c00e1e9800120de58e849906d1e9cae237f459b134847e16645ab7b9a0160ff9dc9169c196394459b1e9825d0f2c00e0008dfe16682e60bb85a60cc83ca16a84e60978cf620891da119482300084e609782661f08d0a0eb815619f8e2659745ab0b982ee139a5ce9b3a6ca000825e003895a16a8c022fd9a52878a1961f0ce5211bc19634243cb0cc83ca1198e3a11b45a7254800237f8c4a))) (q (q (ReplayFast.packedGroup 6 0x37a8ed691c4c4b0d781462ae876e3b48f0a16947671d99551300ca12982435f31a8c010c2c35e31b43070c283062c3a191311cc4643c9a6a9d9913603e4c033198c4a54e937654d8c023b48ed607c953d31bd9565594a43123812662f8a420178c6e45c8b02899842531bc4921238cea0614c673198c6b8498c49319cc5e31285f609d937e4d58c664e18dea411814661c4c6799e9379317c2764e04c5b8dc94f9312cc121914c476a79a3930ed8ca3b598c530dca9270e9d1e4874c13046863608b991a3d94c0305b814653d4bff14f85552fed69e6214bf72fd8eee2fd8eda6344bf76358ee26334bef9a698910d8caba60a83612f9cc8a109488f22395412eec38203548170e2881520ac32a20a4b8f022a7612dac97676c46f739f86f50f5ced60f5457315c8da11c6c3ea1c64afb2cea541145c47e145499f22d899d2bbcb2e4724aeb4e284f24f54a9f0c691a5162c58a3f94a2b23e920d14bcb2614b4a1b558957127fc17e05ca3a5003c00e7e249f73b4800d1a9c6c61a949eb09e94c5277d44a50c900250f49b309c936925ecef205b449b1269929254c9369e6494f3bc9381229c8a65548ef255548a73b98ede55346735748671223d5463b59549031c0c6860446329e8461222c702553484f09c963520cc6de740481f60982b102fe11a02fa2191e6c5fe62c47674e1875305b95051c0d38205b95011bde60e84546f3420a1191a9c6f61bc958d19cc67295698b519cce3219c43173f1831519ec232556467394195c917ed49a05e9541168cfd616845a7169954117ac2724d545df32c9511169d37a05b94f9166c222396898e46f81323fb455b1c08602244450725092fa12dcd1e592449b09c9621119ce4637a85ea4bd446329f94f10f5c9fa36d8a7a628438f59393610ccca8a84689c62b3431729e8e850c3ca8a89b8acd0bcc2724d242b709c937d08dc8f223b89be070ca322b340db580961a32c958d018c0ee53840132d188a63134003000800f0368062070847e00382360048d260cc800e0708012349823601880da11f80ce13a873a31783162bd8bc23558d2611f8516929a36232840130048237018800e07080da11f80ce0ad8d2635584f213b97969638af62c28bc2328a21e063818a08582350adc0da01881c211f82b6485a58e3178dfd0adc0da01881c211f80ce00384e637f98660c58c5e049830d070c2b601881c28e442b7036806207092160bc8ae20ad42f31db80da01881c2485849a00381c246680da018876e0338292903a5a22bd8b121f0896e59d41c30bc80da01880ce0a483d607094021ce9fb23388c5e3a48315070c3d607082f20368062033829200381261d9838e18d87a20468a9e0c58d7a2c38b1222a83da110805e07e8a19110c02e023972d0f5c012036806203382f2500800e1d986360c58bc22a7a4a619c43bf361a3410e4cd7620c42f301880da0a4800e12282f20e4838a1d9807e049801235e88aa1ce9fb20528c8a25b42f303680621228292003876e00483be0e383721ce9fb23b2896e27089de2dd8b72322884e097a4ae0bc844242e8e1a64a43bf01880da122876e004829200383be0f38b62351964a33443bf00480da0a4800e2de90090cccae21ce40630cc80da97880da0cc83d6018a57a2ee9a9e3178505018c3d601883be1149805018c332036838a0dd83920f58bfe0ef80621ce43330f580da0038462119833243f8ae20d78dfe355919a12d433311984620f5800e0cc841a4668d461148599141c452385433311983d61148331133caf614144b739a81b20699b29119c4620f5800e1198d2610784f9119e462169855a3a744630f580da0a4800e0c680260e1837e1188cf217e84ea35584f2601873a1778ab23df8bfa6a88e26133a5ce1198bfa21284b61fd90ba64a45fb11880da009837e0e1831a0f5800e0cc80121398c9e2fe8bee6a88e26133446303680260e183d60038c3a2ee8d264a1833200484e63258c9e2dda14a1a985de17e9f0272d846281245df72e9c02067a079169cd2210643d70f580da169848233c8292003841e17784de1ce8d2e9148c8697345df00483d703685a61208cf20a484e213683d60308d2e37f43d716984da13484e20f5800e327919a22d88aa2128e9e39a8d7620745a70f580da00385a61db919a414a4121f045db17685dd169c3d610a80da00383be7ec80121ce85a635e867a00983760e28752097a4ae55d8e2684747533228c820a48e063e846ab2de842232843bf0368a2a00942f30efa4ae1fd82f1156d19a1f044672dd80964a38466328449b31787390f5c00e0f58d1a35284990f5c55a00383d6036455b036800e0e183921568d46106455b15680110efc3be6ec455b036838615646a722a8959166c7c21d445072c28ca1133c87222d859a12de06e72c846a7bf44437e1967278143bf6e583ee6d442f377c84b67dc415301b8799036c00e03686a61338ce633881520bc8c8a32195190bcc6a603684ce3388ce6054800e) (ReplayFast.packedGroup 6 0x29e89d2078858e37aa3463198a8e17d8bd21d8938a2ba84da4f187061bf9dba55f49d327493ea2a2824e088934d274d3ea26993d64fc825e05b93de9c693ed269c9a64fc49af08c89fe3fb49a74fa93f607f8a7a27e858e11993c9163d3fa4fa89a64f5a5ea2a2a0f6088a26a093858e07893f24fd825e07f8af260c8f9e5d5915a43249a74fa8a8a99c8f063fa93ca4f993f60978dda26993d1235d95a3c341ff4f98a221f988d64d393ee07f9daa4f541ff2828a824fd82228f680be2b991560938d664f281fe8df869a00948d709c93d676a93ed220c40e0fd9f067c48e227b947438cf83f21039f511c0e70a1c09e3e1009d991c0c3fa1049f5119ec67a757846a719467b11d845e71a46031009c69177d11a4eb45733169541152dc9e15c85761529cf5134c5de50641eb42584d1073e0027998ced034c0d207a950e235888e07380d207a88d62aea12631241eb07a81ce139e12692344d36688916673428b04fa0c907ac1ea034a7c9058c7ca242816107ac67a05181ce034a1268a3a372673827658b41cf03481ce235947203481ce235954607a81ce3ca80d2235888e07380d223595420738a8a07a822209381e23ca80d2235954a0a2949a084c212511428b2a28222646824d07ac0d207388d605181ea22381460738aba03488d6169421336e86023f441eb03488d699c8f068c782122208f7a8ec8c1a07a9541084c0d23cc8775073c1ce08484d230d867a2a48222093899604f81361d08ab625980d26cf8fee1d889c627889e63cca0420a28b164a8924a49a928a1438a9d134e48e084c1ce274867a04f8c3604d87422ad89660348cd26cf8fee1d889c627889e608484e63cc8416107a0420a29abe03e84ee5e4a38e1c0935a13489ae39e9271274c9d219ec0d219e49d303489d292a82ed274c9d205195e5274c27633493791d0c0d239045d3174987d073c0d2073867913be4c61839425134d70e80e41cf034876a304841604f81463cc84e613484ee2ac8a2e37680d23b4995a26b81ce0888fee6cf82326af9ed231589c627889e628d8ece043a60a3068bfa6159ea9073c1465798dda10589ae05189d20738c1e09d8c4657c41cf3768742073841626b4c1f09d95c1304c0d21d849af1558996445491303d89ad232e6466f1470342d9bd51b8de3280f8352713467b62987610c2cdea36da3568bd421f2468a6e3f3420729b8a6a53c41eb53e952253780ee2f4914d073e37261740d307384ee07a9b7a05180d219e82060c286e2555954e528953a5408dea3b88a0208746e30889b7a2ad811a2a4918608187a20888a92093a1269ca919e46891c66df91dd0c2c1ea19e811a2a4813e08881ce13b9b7a2ad80d2461824e849a72a468830a467467b32781e90c2c6e21ba91ee50891f219e421f3938cfd07ac70207381ea4ef8c5e081cf0a9e541eb07384ee335870207a86360738cd208181460c242072aea50d07ac1ce03485f6191811a1e8821e07a8c1276a965659695ea5738ed624441eb2a48f0299c81ea23295ea573868e27d8205232e4561a389f6081a669087c8ca191811a07380d23079daa0874c1f17d8c1333e94692f9c2be2f948cb191811a99c87a20348276304421f525953e51b88ca51089f60874703307954e30787024e04cff29ba6351c0c1ce13b947e307814609d8701334c4ee6de4c1f33481ce13b814651f8cfe345944a1a3937e0c68c1e9c88f0a3de8d09345c31a3458d1a33595b5346c68e4dda7223c28f7a6a99c11345c31a05b8c1e3c28f7a7a0868e50d4d0b0189c1133fc5f66de8cfb2aea48e09d93568b29385335cf0a1db4cd307380d23348a8a979a7223c2a71a523948641e949e384948a1f28bd238b9491334c0d29154207143868e7fa41cf3348f32081a12662a8a92088824e0518ab684681ce2719a661094cd30c68206327e1261914207550954698c8a8a08186360348c9e3b48e126f38ad68c794465ee93b65268dda9bb94de1a38bd28244cb33849371327e6322ae8c4b05185a51d0c7423124c5f31795391d0c9f61a38741081c20651d820662a80d23278e123b4a672553949e4df95520878f25327c2069234c4b3bb98fd081d47231298aa3848ed299c80d217d82064d793824e189123c9420762a8e123b4a6722ae80d2081816e19187a2327905a5284c9f3ce948a529a2a61568a065214c4b03486461e88c1209d935e6df9381304cc1252541eb26581e9311d4726df82765984c3b09d95f1304d53a4dd946e3ce9535290c9f682549d309d95bd269c68e37049131ba8ff22698911174d87a3b59881123ce76714435f30e98c1034c9d219a98be134a43a0d78c1208b824e051986a074813e293991a84985d217585ce2909ed212380d286249d30d78c1217d8c4a3e3823a3caa43a7099c3a27189d29929b362a28c9e093a3da2c08b1200d91920738f0a3038c4648b922648d921a5d686fe51c4c4b0d78c4a327ca8a08b813e093875e19a8c6f07490e931ac16e5034c67)) (q (ReplayFast.packedGroup 6 0x258811a02041d72af931d073c0d207f8b220a38b06578a7aa32541bf0a5866a468404705f814a03481fe1a2829619a828e0158032198858277b875e159804643a9d3905fc14a03481fe1a2828e01580320a59ede75f854e1599ee6743875e1cd90ea27d414b51192723d880d207f814a48f84ae0a380320a480421a483d27939d7e7af84f2481832603e9b95052c0d207f828e00c804e13895e205288aa9c68772499890e247925e958925904dc13607f41732bda165016ca36075405391aa095011c9f6817403700d9b66269803681089c62a48b1e2c98c366cf8e6699f403705f805a00d80463bc932d011c05a4cc4037016861e05c81be01480360118a8a21d80fe2c08b120168c0a2c98dd21dfa0fa717a0e21fd91b1014c1be05c8052073893612d41cf01481ce2c08b1e78a405306f81724be805a12a98fa24b80520cc8c2112ac05a06f92fa2c081728bc92da06f92fa016817e1c48f124bb9a2247a817e4a786862c98b02374877e4c0861e221405b05c81be24d964a33a8c2201683172a2856d073c1ce9b3417f05f92ce0348316073c1be2c78b024be81ce325431705f8a8e4b3417f05f831606f80d22c78b0232592fa9b3431705f81be3c2831505fc17e89c92c50c5c1be2548171073c50637c417f06f8b262c08dd205c831612a817e24d964a07385064bea0aa7d58c8e34981fe0fc9fc9073c1be2c98b023748b1e4ab80d207f8f0a328a0aa7d5840283f417f0c5817e0738a8e4ab41cf06f81722c78b022a192fa2498c960348e2905fc1be2c98b0237481722c7878212e81ce4bea18205f8f2a32586d6107a0f67e19f967b5865a4a544bb12a831606f8b262c08dd22c792ae32480d23c1923a83f44ab0c581be3b484aa4bb86fa06f44ab05c914a12ea71a2a992f10c5c1be2c98b02374817200d8b1e21c831612a914a12e80d207f8ca23189f4e721a09e0fc82ca13c9fc112eca664b144ab4b080d221ca6cd014cb022c78c9206f81721df80361e180528e7892e850a2f259284866c583aa9a7431721c83162a392c10c5c1be05c914a24d964a32a831612a8f0a4b192b64b492aa6668f6a36944ab0c5817206f893621c8b262c08dd21df8b1e838a0ee21ea0fe32880d24c343178c681bf05c878606f9fb20c584aa12e92ce4b192b64ab8db66dc92aa1bb91129eb8f1632a86cd1bbc1be12e92c11b3c4aa0c581be7ec8b262c08dd205c877e83886ce83b907624c92dd1b3c91a0c544bb09e831512ac4aa1ec919205181fe12b817212a892a68986ce1bb44ab2c78b029e786ce06f8f1e7ec8b262c08dd283f80362c0814607f9f560ffa20e79043174c481be0c58a964c689024af81721df81461ec8d1207f919212a86ed0c5c1be7ec92fe4c689024af8b262c08dd205c877e1e18a824ba93122bb919212e86ee0c588ca3c591124ca92d679e878e7ea48cb05c877e838887a1e3a0ee24c92d51bbc1be7ec8b262c08dd21bb89f27f246ef3c58d4e4ca431706f9fb22c98b02374a0fe7f08f16359932906fc1be2a388ca4c441bf0348b1e2c08a9e3258ade29a81fe0c58f0e06f923a2cb41bf2c78b023258b26374817268988fa24881be2ba461f1bb932d06fd3364cb93024b68dea41d86ee6a0897e32a90ae42f8cf23f18f4e053861e10381bd0c5c0d22c78b022a78c962b78a6a07f8a8e689920223e932e4c0929e6a08e4a1a4831642b4bfb3889fc12cbcb262c08dd22bac6ce83f4adf4cc8a9f0348036014814a232c17224a8a965929a262328d1e1db4a8f034a6cd29ac0d207f80360148a8e2a7933e4cc8ee229a81492a7c0d205c80361e080523bb8eda4cb934289d81492a3c1721e187824c692fe4c889024c48e8a444a2764ca92d64ba88fa3f74a834c6910e47f41cf05c8b262cb87822c0992686090d207346fb1be817129ac1721e0a2764d14a231fb9c1d27ccd563499649269db4246048cb05c877e1e08d12349a4a51ecc17224a8cea59247431d0a33e7b684027f147471d189f51b6dec2797845a72346d7464924603484ae07f457780b9d5615da0591b0c6c256297ca1b797c11b0c6c21b598e91b0d5f61b695d5097c6c21af95a907fc25e4fe89a684993ca07f93f61ec93ce2b793d11ece0f6269458f024a2121ec9835097c58e462918e09793e62a481fe4d3822241c9c3e4f393c64f2921e1bf93d24fd88ca4fc425f09793d609e81fd1c1cdea897425f163825e849934d097d3f61c190aa40593ce0979e3a4f193ee13889f24fc470709781fe6a08a221c1822e07f891a243918e46293da4f793e28ff93ed288d3d24f3825e8b0916e43093f236f93c9274cdea2fa913227449f337a90b243089d31d885f6756470726993f21c1871207f89f229a8976097822241c93ce2478ac242c90c2746938a2ba95ad269e7ce07f47075ea93f63a581fe2ae8f0e163957e1c181e29908c651c1ddba07f8aba097a3725e18a9641597766df974d163c27607fc25e4fa93f626993d628893f207f8db6) (ReplayFast.packedGroup 6 0x54c8a6a320947255180d200f954a3c181f25268692550a672548950e36d86365118dda0b0829e4ed4c83550803e552827654c8a6a5518a8a3fa949a3ce944529ac27252f403f00f94be59991d229a9532316c7864174a6b29a803f5518e9608491d231684b600f4c5b3a582123b68aba15c4a6b09e94bd0fac3ea29a42430fa824117fc3ea879428b0fa85fd07fc28a07f4be72f981fd034c0d207f44cf0fa84cd312c3ea8df4c470faa5cd30ec3ea96a4c370fa8e0d308c3ea5fd4c1f0fa9a3d304d89a07f4c0b0fa91452fec3ea5674bf70faa1d52fbc3ea8844b6b0fa92792d2c3ea50e4b330fa966d147c3ea1474b2f0fa926d232c8ca07f4b2b0fa99692c9c3ea9114b1f0fa95192c4c3ea3264b030fa9ab12bbc3ea6954aeb0faa4b52b7c3ea4234acf0fa984d2afc3ea9d14aa70faa6c92a7c3ea934421b0fa82191efc7be07f4a8f0faa5ad282c3ea6a14a070faa201274c3ea93549830faa34d22bc3ea22b48870faa1d9208c3ea86c48070faa2451d2c3ea2d2442310881fd0aec2ba07f46570faa20d105c41607f441f10781fd04fc13e07f42c70fa82c50b2c3ea0b244f70fa84f513ec3ea13e44ff0fa84fd169cc8207f44eb13a81fd135c4d607f455b32381fd136c3ea32842bf0af81fd134cc8a07f4213223953213495424de91d2552954676e905e221949a0788211134d5322a2855a2b38a1227b89be2b9825203481fe55085a6552954654894de13484da29e8db6195904e860905612181e22748981156d5460949532550874a16989261349549136d5225268a7a36d86926e18f7651544d337a8e46281944636e855a51c9512056880623493b613484da18d87611d2d532169893a53745df27da021168c9f67c5458f005858e0fc83ee69f458f6b683fa69d450f417867110fc74a20883f6475a0690dcc84a24f8f1d054c3960e983a20dc85f60a383ea04687a218d911a2d289762828a8e0548036163a4d6450843e0fa8a921778a0e27b858e450a4d60788ed25fd829a2a7850e51d8dba518443f8249c0e7e19e9e816a072827843e892450f1438c3a527a3d236e85a244c4a9f0fa911a5148a9e143990636ea5d12a7d8c662e8dba8249c0e1fda071054df5a7f59fda6f29e6a7f7815210f987640c4a8f1e88a831a286a25284a0b0fa97f60008a82282858e0faa4d645089f21d0a4e238684027f04a0b0fa97f600086a21a2911a0fc840e2a485de28398ee16391422829f2e1fd9ba52a0c68a1a8991529ac08e091973e8da406301893b9299e016388a08928ac4027b049f328289f27ee4a0b0fc840e7d046131848a0a100a5d27449f5d282ded67ae8e227b349f31009ecd113e23e11349a727da0a1098c26250a43630d8a6fd00dc0368e0428b00d828925fc0368e1426b00d826909bc03609b496f00d8e01258c03625b495700d9ca524cc0365e2490300d8cc9232c0365e8488700da64921fc03687c487700d921d216c03693047b300da1091e3c036926478700da7291e0c036987420f00d820d08fc03608f477f00d96411d6c03663d473700da3a11bec03684b46f300da1ed1bbc03669446e300da1591b5c03685c46d300da1751b3c0362cc405f00d805d198c85a55e878e318887d134c4d255246574139e6e0908655196da2a2f499b5187c3f298646137ee8bfa7da45ff2c1a2b90d4db46757833a75e432310483526f983226e043530d4832679f45d31749e260fe9f41174c4121009d89160c6e216083560d69bf1160db6a77a456f0fc9b45159c4027b1435f2fd835d154c0d2889454f9e68739152d39617f861251645071a9a3ce58644bb1a886965b444b704e814212ac0361bc44a72da952510dcbee1744427915868a0c5d44209d9355098c69251341cf073890624399cd073d9ea24699c5015d46627f4047011805646a417f6a0a1565d8414b29c8a02119414705181fd015c27a015814a011828e0a5a38e4658556190827289a917d015c04601591a9052c04646a4057052817e015827245f4057015803241790ea0738ae635980463c441cf015831505fc0464ae9326073932605284a649980464ae817e4c7869a3b78e461d6902a405a5de4c541cf1b786d21b191fa4a08f8e4a6414b05293264c780464ae92660a582624b981ce1b1866a4a642630a380822c88b060518c960a38082011814a4ae93264c78ede32381fe3c58bcd073cf864c5414b0a380822a280462ca8b060528a0a37884365c4905e495827247d414b2c88b062b3814a6f341bf152855105fc6164c5414b22a8261020c42657881fd011cb2a0a3805600c8b060a5814a011808238490ea3789d25020c046073814a2ca828e2c182961d78dd6155404703481fe052829619a84aa2c8828e2c189f602081be05f80461cd9dbe0ffa216197408303481fe052829619a84aa27d828e0208bcd12ac6a21a292a5020c28e03481fe5788b062c88ca222a877222788b63259a720a5866a0528b2a3508f020928e665c489560918a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x75744cf17a8bcd0c5c31610083fa783431776084127c8426322b820b2bfa10500dc316166820a40680360888a2e2ad86de03486fa18382623c984f21dd8d429aa8b0a2c384ce399973d098c59a082901a4ff86de191859a034944a4e4942a09884ee3d6470767f9841183c59a1be808213c86de034864616a9426939860e4e446fb16680d208293fe12b855213c87a251e88122fb861251246df849831616686c79c886c676a8f0a034a79a51388fa31889dd1b1c0c650d459b166942d17ad47a1d0420b84984e23c9876100dc2220118f026cf8e3608280367b4459b16694420a785e9166c712166469b1a786826114667311a301196cee61c145d713a8be5110c092110433f1969729036cb16036415305480d105dc33e05d44ef0c684ed167c07a45445130a48725142c5d636644bf90e86f911bc29636586cd02dc3f602d43ef0cd8bad001c3ee00143bb0ee846d126c47e20d4467114829e97c4453114829e0318aba12682723a588a64da9c824d5445309c83d60a78a8a85e8ede11484d6119869a4d544673b79f8a7918ede7e2a21a02e90e1114c69e1319f8a1379aa66a343d71148aba3b483d6126816e0a79355114c49a0a783d63b480c62ae845229d89fa1198889114c49a2ae8ed20f5816e114829e4e086163918a7e1a68dba4b8846645689ee61a866a3f69372397850a868859d126c29e0ad44530a783d63b48aba0ad816e11486c64d744532ae8ed20f582b605b93823e185e90f5c29e031936a03183d653c8ed22ae86de53fa5ee5d688890f5cf5e0318ed20a7936a53fa5ee2ae86de3c8888a79594350cce3460f58716319430b2a280c60348f0a5dc8ae90a7d05e095c0461e140c72508332031415b2cf9b49036cb0e2bd84de5a640c70368df2031a18226f9155031c0c633a904d031c126250815a03188622a1a78e98aa0027798d3a3478d2a1c98d120a781465d483c1056c8622508a1285287ce9808cd65428851036c94203684520a784de05682568c68146131869e7dd849a4db4257056a71a4d8415b3a98452250a71a12f8666036829e13787b23918dea09c8ae68c694b252d94aa3ea815a1f2895e29e8db62348aa232a8256144a33a0c247b309c8ea69c694c9199cef23b594c912fe71a0ad94c1126c90a4d9445397c8499036c452036849b9c694c5114c0da97c41631148665036c146058894237c8f0a3a9849a12f93863b484be0638e4637a80da1a7936e242822a72d40db68080da234960112fc7e609c9a0212f449b12682728c69365126c16237c8f0a6808f0a3a9a31a12f41632508df23c28ed23a981628c684991abdb2a1009b25058c1621ab869a51246af568818e72d890a213416365f994e58497e6391816112fd4ca50194b252a8ed63918dea3aa4453504a57108ae15e08a93510a7cffe9c68942051864e9e6829e354861a16a429f9c6829e25081460cc8452193822e45589c62a18aaa02088863218c7e227a2560bf87b1114c1464558a12042a71a25088563cfa71a0519156284885604289421149b526e583ee12c9bb1114c1464558a12267a71a21584522509aaa4e686ae1dc8cf212f9da533cc1b67dc87f24e846af25084b3354a799114d1560a789c282d429f4558a1204289be9c68a862508ea69e6814613d81420a780821dc8d1e929888635084523e384b21ab87c1221c64a5ad957512cd3a20bc890a5b0429f22182c646684b20a74453051a71a13d89424558a129e689be02087722678d1e92983321144ca31fb87fa6e683fa6d5445313d810a063885611487c235d967d1abc10a186864e3289aaa1ab869e1a596a516ac5aa33c9d7a1049ef133cc3fa1009ddd215c856531868252848571a7869252040176a280166be83fe69f448f2158cf21239c5d33cce7239e9c5533bcd2a2b54cd79278d2a84e47531d4981d326cc9a2394cd324d823531ac9be24da1cd1d4c75256a48a74d4941e2298c6914ec78214e4ca36d384066eb440b334840a3289b49102c40a1039b51334dbc26d884067014ccb5ae89165af4ca31049bb1327c936350a799070c1c22394c9b26fa1cd325c3b61404c8f30c8116708472704980ce01744db1c984d9302c3a230240c788680ba03145871619d1529ac5061b0430717383051abce5629a835a76742cb7c686ae0b24c8b25d9091320cab68614a6b0d98e5528ac91a97146bb8988b7613645fb01184b5166c27a50b455b2ce8b9e0d08bdd115c4561569f920fc9f21156c40e28a44578149efa0fd9f6d0b2df8e79884567b2429f0a782ca2db8d710a7cb7a0b2855907cc9f66c241232d0812100fc29e03494be00f8a8a29a403f00f829e051403f0a780d252f954607c937a00f954a89a859a51c85fa511457322aa7990a7c57252f829e07c937a00f954a474a26a83d84b651c949a2b29db61aea05115cc29e07c937a00f954a4748f2a27d84b615c429f07c937a00f954a0a795461a4a0f65264a6b09e95310a7d54603494be1a6944507cc276) (ReplayFast.packedGroup 6 0x6e943430d084ed1bec9f677d8d6678246e716a8d568039dd60fe9ee91b7d06618344bb1a586a21e684b9002c00a6aa8a2a2f29bf1002c10a6aa800918cdd6e78983426d8459b68a84f265e43db0268abd05ce08a18ca069037d50e034859a03783d9018e31e01840df5438e1204686de03780d21be8d3e9e640df1b9950e037817284e8a8603185723ca80d21b78e126f38ad60c59ace046a6ee0c8a48210246e703781720f6c572020417302483d9037c6e62498b0684e8a8603185725438f2a0348ab21db86de3849bce6b3817204689ba27089c6120a4be04280de1bf840a0c5a4820c846ff384811a03480922c98735166c59a02486c704685b91acc062123c48e0cf826115cc57207b466f1a898e506fc1be72746037dc9bb27de863279645ff042818e6809aaa6ca45e7031803d162c0ba01744cb29484ca1b8456f2a68df61bf8eda8f2a2d5157cb3a2e780b514fc53e6c642eb0ba866d14fc40e6b9451f343851e7908e2678b451f3888e1e78c44db0d481d2129c55600d449b27da0a90f6c65603441ef0348aa607a81ee1d783da1e18aca355a79a00082d200d446f6d783fa6e843db56e80d22b285fe00b947a2c080361509d250b4c6a2317421b02380d200b90e907bc046086947a1db8786041415b056840607b424b7498035086c0d251e802e17f8aca00d8b02749853e84981061db41ef15b9b4907ac49a1da41070b483da02680d204182d21639a7207a8b72092a3c25cf85fd07ac09a034810607a8d4e1dc8d423c282d22dc851e1639a7228e8a5e0fa821a21c88b631f846e00d858a92b822e07b84267809df274f8121086cb7213680d107ac09a03481060b48aca22d821a30f81ea1639a720fa8ace264a631126c09a1d842d30b486c698c82d302682d21d8435344580350b4c0d20268106350a4ae3c282d20d481ef0c6a4ae10987c291981ee8c0435303498be19a986a4158d9e84180361738c5e28686a291942d33c282d262f866a61a9056367a10618da50d0b4c5f60348f023c2a50e1e88636317a48e91584269258dba45e900e81641ef0308a1907ac8ba2b2416b91384a5041c082026c09a0d4875e03485e6157874a0418f0205a8fee84689c627881ee1c482d231281ea01fa3350b4e11a27882222a588628878eb646f41ef2c6828a12d416b2ab816a1c98b1a0a28a9621881428ef88ea3ad89ca1f783ea1cd416b13e8aae049a196542906e0328c461f783c62a588628878baa07b8eba00582d222f41071ac816a1d2860202683521d780d213e8d520c587123ee8716049950a41b810505ac602157809a0d4875e0348fee849816a1ac84fa8e4849a35483160418f411acc4f21ac474b1798d663c3874a35985e698c8fee84683462798ecd1d2ca36297824e0958d66179a631180c55e179835290e98be61a995a4158a56398878618086223598f0d188c8ea23b87da34e8d05180c1263c38d3a3599ff1157c0d20d4855e3c085e6188455f026835218086b235980d215780d21c9c7161c4455f1578b1d1c5c1a60c846b31798f0d188c6222c786b1188c55e1ac46031798d523c345e73c286c5157c18e40184b5026cd8e026828e1b182df12da631098dc4670084026e841cf02b85b2188855e0b7409b51e828e034809a07395ba1d280923118c4a1b8875a0938a8a18041cf034802e03485520db875e179809a56e85422bfa2a1026c5520db875e03489d202681ce179a1f607497528488201073c0d2073826219a41cf03489d21c585520db835226581ce3c18c3619795fe641990236e9841073c0d2026828e0738c4a1d641cf0d487163b481ce3628765073c0d20268c4a5da804a04b81ce3088201073c0d20d481ce79ba2a1073c1ce5e79f1a82f8402812471703480921c58c4a3fb47172ae88d602480d25da804a2aea2a22bf8542180ddb623741cf23e81ce85181e90d4c4e200f433b3f29531037c9be27180dd0c5c31623d432371d8bbe1048601041c5aa041832219883520ce840275b471331c8712100841276147137ce83fa78746b33fba631198db461009b61180c60271d46477bba0120fe919a776430b0c28aba191876a38486b20c280d204686621b786fb21b84f91b7ceca6238ec51acc6b21db46c72ae86451accf06198c30a2ae8211191cf06084460f7d2a09a0fe9e35174d7fe58f815e56a446372184021049d950c2cf0a0c28769102c5d233d430b1839daa046a7223c280c60c2977a9e68f7a191840a1388d621ac818e4ef816203b8bd26cc440b034846219884c203b8bd26ef8d462fe8409198c11a4ef446323e811a03484621b1848e03b8a164e993aa36d86611b1c11a3148d461b180ee28593a636da4f51b1c0d21b186a200d46473c29daa0468f7a9e6977a0c2860e9c886461ac876d1b1dc027048e1a70346b31388d56063848e50287562858db67319cea39d9ced191e722539460f76a8dd9166cc22034403716686c600d402f012802e5da45eb16e82c600b86b113bc402)) (q (ReplayFast.packedGroup 6 0xc840bf00a808234e8d661c4804a04e800a218a7ae7fc81b202f8441012c0820128c4a0c8802a359851d012c08200a8d66012403b00e871100ac08200a81561c089f61188e72058844206c8712358840a386834d058c4f619883b616a840a1cf8e261664157055a7a60318156311829e00a80820028162865871224d81d5058c7120a780c6311800a86589360588321075c3221c09a023bc95a1055c29e00a80c62ae8ed20e38efe3b480c60a78aba0f5876503bd7ea5f98ed65fb404f14a98a900ac0ee0208062358809a1c4870227d846239c804e0758029013c08203b8d62012c71201f803b06c844100ac0ee020800a3588d3202680621c089f61188e7200a976a12d8c5d00ac2c61c4808200e802a012804e049a7266b8832223197fa19e847611a841279440ef020840a002809a13c870201889f60a6846200e802a012804e049812e3868e720c8981a5cc8156057966a67e84e204099ba03b8441018c08213c809a03180610a6c082026870213c840a27d87761188e1a39c97320a6a5e20b684120ca83fa79442db01f808213c9732002981a026870227d835e10083d275b991665682d90d7c08213c9732002981a1099d5e0b6c08202687020b684e60d7442702084f25cc800a606933a026870227d8bba75782da633a67a109429b1108082026870227d829a06581b20c8871224a85150a6c29a1024777020809a1c08aa65da80962e289020d8475f1fd9f45162c07e04985891bfc23294446b3030a725189c46a1ad88c65e38cc1155c3a218944d72c18b22324854d123c9c28ee433f11985d10c2c0c600b421b1838106384821a034a2a215c830a123811a01880c60cf448f034821a8a8810615591160238c6d0c2c1063cd4063034830a0188f7a110433f0348702037a13a0428c1a123840a1ac84d63b5833d15cc10615c421b08680d230887760b0421b08681ee0118af62bf875e0418a86034854a2b5421b04187863848a8a2bf86fe3768b8a1e080c608682491e1ce122a28ad26988ad51e0c1063848ad2306877704681e91dacd5635491291d8d82e6d6475f24c81ed19bc66e60e8692614475b4a486924b2442712a84251d5c756706a0ae1fda0b91d5c75670587fa82c47571fc8a211d4c1063c5473b1a8860d1c9deca1009f75041c09a04187611b1c73a1c941070268106020809203486c608b815216e46c70268106020875203480920938a921b1475303482462c9811a18d815207e8ff51d2c3f26e9461f06e9f7d184c6121ce88821878a651c9e5d21c99fc11cee5d210383f27d347271009ed5041c1ee17e810509dc276547410751e81051c5c0ce86546ff869824e0749ed1165c5921659dfd1b9c08617146af09e939d1a9cc2e0fb46831f7823d198c3ae13d464734c8c95037cf06037463f35783b256445871619f6118ecd5e3ab460f00d944513dc4f60029591160c6c214186be1a98751153c28e020454b22a8ac9138c97e427447b04e8781002c47a00244df6aa8466135d3c253a44bb72f887a72c442f0248c490b1c60e1b784021049d91002c2c61389d2a10ba1263f8800912cd6e224696d910bc42e35984d635481b21c4442f0b184e210b84de1358d5212c84e20b184ba002a31674a44bb13784e213582c635484428c0807e010907d12ce39211042c7138829e0b184b23b480c62ae838e0318aba119876512cc2c613784d60318c468c08a8a0a784e285ea79a355893694983221109aaa11993c23404443394866210483fa6e9431327089be99842c713584e2137878a19296b616a8d5612c41bf5c189165bb405b1c889f5002c00a0a78059002c1be0028d5213584e2137803618e854a16a400b002a11a016400b06f84e2002873a1c084d5002c9e2271831206f82c613584e21378d4a3558b76321a2c6042873a19296b61609bf2002a032690431313884de00d863a1528f1617741bf13784e213582c62de873a3c5864a5ada045016c47a0b18afe2bd84d6137805a3498b723218c460c480361108c4a128405b15382c62bf805a1368bfe00d405b18f84d613884de0168d6612e405b0b18b7e13584e206f805a0c5986a19c41bf00b81be091991a19c831506fc0368b881bd18fc4d613884de191854e18f96b612c85a918fc6461a08d3a0b180c62c18af613584de00b80923129ae218f46839e6864724d8d3e03182c613584de2bd863f311a52672844bb1c085aa00d84ba27d463372e9c7a1aba24a72c454f138863d147c1a61c443431a0869e63c890e641429b0a686320d0866113bc6821a792a50b1c4e213796b619284ee3548d560b1a79a17742c713584de13896b619282c61bf84ee1b986463558d5210a87161478aa6258854d147cd521c58d2621c80c622d873a4148e961c99d7a7789dd20a18c322e4877a1fb8b4232e910a437a1ea86f8bd61e48d82322851d1c9c32a0fe835a792a5e26e447177bd83fa77a44ef13784ee13546ff13584de35284ef0b185a90a6c4120fe829a102835a) (ReplayFast.packedGroup 6 0x269a79a2ae80de34f821101cc39601c4087007a09a7c280867a5809e13d831a0389cbe0698196116a07e7018d3e282807e19884fe822a0162e7a052064825a1ca85b23e490221c2865e0a589ae58340e3027801e82683462b78d3a104409f0219e96007a09a0389c06027a07e0699cbe02e8486500810e13a8d3a98185c2269410f0219e96007a09a0389c06027a07e0699cbe071a08a2e7841677f8b46121810e01f85020eba016139a4763e090a62898bde82241c71218645043c01e826831a0ca850234ca089027c41677f801e8269f0a0439cbe027810a20e882682295de81a409f77f831a0eb9f26693a0163db927615f82ae752a06a209809d043c0ba12188da50040e3007a09a6be9afe06c819681f9cbe34f81464768cae043a31d021c01e826927e701808673980e1021c01e826927e1499c05007c01e81f808608c81b270140877df8b96007c01e701832606b9f7d007c3267df898632a801e02181c5058cb42058408703480860a3812610ba37692784aa94441c700780860bea3760c9801e07183aa82283367a582fa7df9f0a10e8c320bf87e62098349071c3367a582fa02e83267df9f0a10e8c3200780860bf81c655a87e6209a08a0d2e06a2d081620fb887210b4337181801d0bec3267c2801e0219f7e0bf9cbe04583367a5837638f87a61f98826822a06a2d0a542435a1fe2d282f90cddcbe7df9f0a30c82fe0078caa0b58ba274d84968ad8f9a1c68a8e42983a2822a0161468bee82743277c2801e0d2801e0248232701839e0db9e96117819672f8126105976a040887205c4233007839a08c42ff0bf831a0d2801d0bfc31a7df82fe70183660f58c1282242ff0079f7e0bf9cbe0c686060429e960cda08a20e84250bfc01e0bf9c060c683267df834b12384150c9c31a0d9971682242ff007831a0218c5508cc4b201cc4f6105401f77f83b6007807208c9c0602e831a6be9afe55aa08a0ca835611a9e9508cc35a0d28326150420f08c871501cc07202040f3248a375022c1ae701407303c8072701801e0ed9dfe08380d21288f6e3e09f0a429844e7a58292033985a145a08a2d18b92022837e13aa0160f2a0a20bf8be2945a016034892e95994a90bfc1261f987f681a88a202587ba14e8959022c5028638089083c47613f8abe26980c624d8b1d03cddfe01c9c0601a801e0ed827e10a847e7a59f0a2e8a55e30c81263e28f72128810281a877a2d7909a0ac8d82011847603c927613da0160f19dae15f8b66752808e841870e869820e0bf84bd03cddfe10a807270183b611f9e969578f8a3dc801e128810211d8f9a4098f963d19f0a30ca05203ca0a2447a08a0ec8aed03ce06a02b806a026863e82287f603c4103228809631240730ed8072147408b24d89a501cddfe0eda73275280721388662007808a1f9883a8228b462e48df9022c3ae981401f0ed9dfe81f852670180ba14a8c7a01d84e29cc83ae0078662752a08a01c8b462e4a19e3e090a62f787e61fb8102022a06901dc61e81f401f77fa732752807213886626be9afe682835e81a8b5e01fa6060ee87e6118a0a2357801e82785968f88075150df7e822985a7a5452b0ed8526701851f805860e139ddfe76b857e0119d4a074858912dc45e9578f963d18c3202b80f224280a9128cc4e0aba08a28fa06911ac816805442706aa07d0edc3b62619f7d0eddcbe77f9afa6bf80e2701807e12d9f0a1ad8fa68748f2e0eda07e11a84261289e9615aa65e205a08a209a0162d1a06a0d5807a84044270c6838210944a394f832a459a08911acd6613a89a625181090edc4b672f9f0a1ad8fb2409846a30c80e270188c66aba08a0ed800a32f86b22e89e950edc0e270184b67c29cbe1ad8fb24099aae82283b63e9a1d2138807e77f9afa6bf85021288bb6966a65e206883e20b85da81a801e49d859d128ccaa12844b70389c061389cbe13d84b60c6838281f9e9666f8c327c244e302684b226984f22ae80de08444b70389c0672f9dfe09f8a0a13d8662822831a0e0a0162d18b927a5a53e3e2a23212d802e3119f0a2e38c32323a06a194877a01e909a7708d821509dad12dc31a72f9e9694f8f8a40da01677f8872228a06a01e87963a89dc21f9897615f906a75240e30389cbe0659c0512cc09a3de89a5123c4f611dc09a08689a50d7c82e93b863a0d744633b48ada27d442794f9e95104e79a26943d70d9834a8228a0677f43d33d494d2123a2210d7d12a269434f3498d523af405b0168a690b6de2282183fa7cf42c72d584b224796f50a6c5be722406f024947a2fb85ba20486565d4831a824a08a2bf8b36819829a0e596b20dba0127009e9201b819672e406f01b81b281e82c6410877a312834621c9f06823a10e1e78c2e1179d465d0a55e36c8d8636a8f927f78ffa18aa1050b1c0ae3e6819672e83467c1a53a823429b204947a075e08a7de83f67c141632e7880e2f740bf0418f1d00ac02a0208d66002871202f815706c81a61109dc6))) (q (q (ReplayFast.packedGroup 6 0x4a88a2092800a2978a5a2948a3a3209ff25d481561c4424b22d9752020423301884ee1d640175d488b600a88b2005898a093401722d802a0058b7e3648de1005c8b608c82ea005423322688b20318a620188ab674a421b27d8eb1082c062137415b05681ef212817907ac8628ed8179071e6125a88bb62db86cd05ec1ea52181ee539860e07194e205e945d071c1c689a820907ac20a90e8c5a07a42130188641082d36609c81ed071d4ea01894e607a8e960828f1238481ee538827207141eb07a81ed082c1ee11981e907cc46600f41ef01894a907ac27a53641e30188f1e00041d301891e22638f1e34e86421c741c73ea8ef2535936636d905e07883322bc94ea2faa26a44c9e7651741937dd9bb21fc9f71056c77292b87fa0568391060deb21fd9ea505cc0624e7415f15d857a1649d31043c22e1b441077bf84b67a240d31799501028dd2a018c106018857201881ee03480a20a282dd028c06207a81ee031810e04e81422a5905699b8c8690e866a1db986a074850a3498d4a13c86d60c187e2017406302880d21c0815e03480a2018810e27d98be656843621d82d1057c0a20348702057821a043415f656888d048c07a04840a30288551054c53e07c411b6ba9b121039b1d028c11a19a81ea18d80a1046c15207a40a3034975220185ea0468a92028899a0828655047c7061a8868a641410f041810e034811e1a48001047c10e03480021a89429043d4a204180d2513868a00040e38c0a3920108269037c0de1d29bc1037c4021039b8d035e07a7cd83fa78640b722a8081027c29e576409b7ed83f27cf40230089c7e06a9f01008c0920c6809e7a3802206a8099027c09e2e9a079027c01e30b8b3a2e783ee02da2b61f9887272d87be12e409b71e836a6ca408b1d39e59004c0760078e960228012026809e3c080268ab8d3a94584f606484f604780d67029b2a6ff86266e540d713d835a3138f8242980d67309cb61fe8af9035c0d6067a081035c4f63138f6e4288c262e48cba0578cb5027c076000409b0268012027808a01d89f63a580820358d3a3c0a51605c80de71e9e9a7a3862679340df2ac9a9e95e8e0a2bd8b0e2f08dde28d8a4e037852217685e2129913a37440df03081829d2a35203740d727d80d67a8409b0438082004807627d801e038809a732a0961c08b9e28785a1026c0e2004809e022807627d8e960078d3a3c0a51605c811e2e781c60269cc22879f0d026c09a72d9c7e117968a2478829071dc6e0269e01043c07627d8082038810e34e807627d80e204380120228e9605c80d2945811e0ca81931be9c6e780862675f411f72ea08e81e86267c1410f0f89e09038c012022807627d8e963578d6234ca0a6732a08605c86267c5401302080760278012047819202289f63a5801e05c80d20719dc6230810e0b59e0a829a7420ca80e29cca0964429d52874a56a40ba0aa88e9d05071c2d60448d5e0999e09064c2d627d8ce20648d3a34c9e0a0ca8a41047c012027808a01d89f60478ce24859ea234e819377182e5047c082004809e022807627d817206480d2043e18e357a3920718111004c09e022807627d80820438172034811e064a18e357a3920719d667a69e8e7a49b761fe8011071e58e5e5851693c8a568de41932b89ea105cc4f63c08701047c10e020807627d8e96007811e05c88fa3598d621bea0a67048a4230991ba2178f6e3e0887242890a603883de1564173047810e020807627d8e9600781c635781720648c260298fae1179d7e3098fae1179b963098fae11791ba2178f6e42880e22419f01071e0a67049d4e7c54193047810e0278e9600794022308172038910a4418f2e88ca0de7c09d7e7c185626e54173780a082823856270240e330980e1047c08a8e4410f020809e022807627d801e3388d3a34c8d3e4859e0a1c08a428219ea21589909038cba232d40df09285ce0d4408b022809f0028081026c0b219f408b020808713a84f2021831a01d89f63a5801e1c08d3a9458d5e1b787121028c262ce8b9202284421fe8afa43590a232e8cb62318322145872e25a84727be408b0078c260c68382771832266f872d021c07627d8ce2021a5d602084f213a8aa600b87020c8a5166b8807e1c4819e110408702184ea020408733888c20c6807627d8e9600786de02087023098d6635787121028b9232d910a4378afa1f987fa2e6844101dc08609c8a8a7fd829e4d9829e01d914a031809a58a8916022409b242808b3bfa0862a29ff60318e1269898de81d4087037829e0318aba0e38077037914a0a78a8a7fd80760078efe53180c652b8e6e4d894b252a89b64188bea55e9cf101dc29e0ad8ef297c401f0219f7e26180860208076007a09a02689a634d91da02188a27399e960499f7e8149f0a10c88da21c854e022817270186fe162408b01d801e82680867df811e022409b0219f7e26180861538c5a01d801e82688da0219f7e049a512022407701d8087007a09a021809a) (ReplayFast.packedGroup 6 0xf80c60288146050813a0b5801603882a213084c60dc82e10a8dbb27dc81b27dd893e356817a1fd9f79064c3724ec407f06482fa01f8025030c7f67dc407f0be919a8c0810a03082a20c7883a20fa6fa01f80e287380a10a8e6fa01f80e205c419306482fa466a3921f0a5a60b941938e482a2064a29a22d80962dd928e05c89662ad822289941930be81260a8819222a830a04f84d612a81730bc81710c2c2a22b241930be82a2064817a2128b620c281460d383137dd81b26ec430b064817a212830a21187d2303430b284833a0dc83127dd42fb0b5841d064c1920afc1ba06b9bfd0a8c2a235482be06e81b28e49bb10afc2a23548d4e7dd81ae8e49bfd0a8cd5235382a206e81a272d42a33319f7508fdf767de87ee7dc41f7702a06e1fda08d04cdb767a287f67a4412b7dc85667e9410f0c2845503fc84a0e4817903dc3662a0869903bca122b640cb1fd817901cc0f605e404f2b48179008e6d605e4007001801b8c68179001c7e6008801a001808204a84ea042402324d8ae624d80c6008a3b202587ce3004023376801a0018082008895234e8d5e8e7817a002914a24d80c62ae81360a79ff20138a5661a4023006800600a401b2a2828e001914a24d80c62aa8aba03b802201c80fe1058d720a78cce04c88e2865950a1c580ca98983d205e804e08b878e0af81f60cb801903fc00a80a407300880c610b402303b89360a38006031802203f8d72333810e0248c465da823e21a88960a8878e3d4841a2e08bf61b180361a582f9018c06201c437301886ad0dac06218f4367018866d0d7c06217f435701886190d4c0620dc434f0188b2d0d2c062141434301886c10cdc06227a433301886f50c9c0620e3431301888010c3c062680430b01886c90c1c0622ca43030188aed0bfc0622b742fb01898490bdc06289642eb01892b10b8c0625b142df01892b90b5c06213d42d301884fd0b3c06252c42cb01896010aec06265242b701894b50abc062659429701899790a4c0625b5428b01894ad099c062530425b01894c5092c06252e423701894c908cc0626384213018948107fc06263641f7018864d071c0623c641c301897dd06fc06250141ab0189611057c062582415b0189615055c0624d8410f03b800624d80fe35c8cce008828e04382be0ae815623a86821e3415700880ee001893603f8d72336828e04382be1b58a5a19d410f03b893604387ce284a1ca210410f018817a03f80ee24d914a031810a043801a2f4a68264f8466541401b018914a24d80c6082801a06f8466332410f24d914a0829bbe6cc81aa70c40ff24d914a008800a03f82ea0318aaa02488ce10540ff2958e6223a862290d402300889363348d3a2b5402303b800624d8d7233a8d7e3b4914a03180220188aba0c38582115402303b800624d8d7233a80c6008a5f63d4817a45289360318aba0c3810a013402397d80620318f5205e803603b800624d8d7233a85d63368d7e3b4914a2ae830e1608ae60138dda0da855641a8586057802103bc06224d828e45280c62aa8b6e97d80fe03b810e2928a56296886a219815a2fc83a60ea839e1b380922338ae60c38dda19d81568c381c21c7867261295b1055c39e055415b2db8c160b88bb223c41570188b6e0a3914a24d83a60ea841a00d8dda057850e25b81fe17c410f24d88ee23a8d2a90d40ef24d8cee24d80ee0498ae60a79de69e38a5a7b440ff0de81c503bc00a33a80920b3837a12440073278005013c0620e4804e1d5400724d80069e6404f160872229a40073478d52013a62624d80c6267800605686aa3108c99001c04e3478d52452893610880ee04980fe31a88e628c8a56296813e0a78ae6055824e001810e232a30e070cdda14b410f2f183121c54007018815624d804e9898ae60a7813e347914a354842203f80ee049899e00188ca424810e2f1864a03384da0c04007018829e989914a2c382120f3a40e5ad820a43c9b4e6eb9bea6f69b920bc8b5e001415724d8d1e31a81c1043c3c20bd871503fc0620a4a32643c922a482845248c40ef24d8d1e08d404f24d807e0138d1e03b804e34780fe13480c624d8ae68bc40ff01f80c604a8c4a8ac404f24d80c644a80fe013a2f204a842103fcb06134830a16297f204a40ef03fa3761f788f1013c93644a80c68bc81f604a85a6107893635e8cda01f912a031a2f205e810a8dd80fe8e5838a0a780421b380ee013810d03bc062907914a0318aba05585821b080ee1af8505055e41e24d914a05580ee7e69cda06aa0c1055c6da055844903bc06203b84666088ef260741570b286da1fb81aa733412b0318981005c0620058a5e2968a5228e80c63209d29016d752018812a0318f1622d800a04a801603180622978a5a2948a3a320822e1c0805a0c5412b005812a22d828e004822e08c412b0928016297812a2dd8c7e1bc834d04ac12a338806200588a2092800a2978a5a2948a3a0318c82063822e5d4871200483220d09a0104ac016)) (q (ReplayFast.packedGroup 6 0x1a8b5e1fc881d00ec066003808603f8b6201d803a06c9af26bb9cb67508126023976a22e8246307403b0538039021c06622a80762b24067009800e000801e11086de0ff9efe0199f1602183da016842a0b5831a1de801e0ff8b52309827e11f872e02ba24a2e8a52a1028f8a0da8f7242685aa36093061f19f11021c01e0ff800200384420199f167bf80fe7c08d5e21e80e261682d21cb842a07940673b489f6019808603b8179019c9f601980ab05e894600f406702a8d6200f40277809d7e30c800e77c80260078b4e03a80026d481021c483020e1872e2e8877a0a1831a02b80660b4842a94a8f8a4268d823e48ffa0ec85aa0c585b21ca81ce18b8dae1f19e05040c0660078dc6067903271ba23e61682d60b4872e0c6842a95740673588d5e77d870206789f60199c6d03ac00e77c80260078b4e75f9b5200080fe10288fa1fd8b920b5817a654831a7598afa435a1fe42880ea25186f903acc320b4830610a847e51c8cba0c883161ba8c8d009c00e6d4807600980cf15280fd009c1b20099df5030e00e802a01a0799e71025cb62090408b4108f4901dc00e0008d5635280fd006c31a0db83960e7801a022403b06c819672d400f5d48076228800e00e40775d48075022c01217740770258c4a0038442016c1960c8400f00088b60038aca3558d4a488400f8a6899e22d80021f587ce2028aca0028d521da940227d9cca821819e7044003000805a22d8aca0338002016899e22d800d016c05a033406704980c6001829e3118185016c00222a802601d80c205e800e1528001009c8aa3518ac9003cd4e251800d000c02601980820168b6a02280c205e80ce10b893a0d48001022c0ce0408025019c0820168b6a0338076040829a0668065016c082007805a00981ae204808210b887203381020228076180405b0169bb1021defe1fc9f0101dc0fe01d81ae02188aa01940872b2806501dc07603180060a78c46949802501dc9f603f81ae7048d4e019c01e016c3f66e5404b24f8179003c9f60039c122f3819a10b9cc900ac42a0b583da0b48d56021802a0128006251829e0598b1e05e813e6ca404b10a83da0b48d5627d870100ac93e031821a05e401b0068d6600a801a34d8d660128006009829e498404b012805a012801a3598d4e0078d3601987e606b8075012c01a3598d4e0078d366ec9e5a7e09ebe1178049030dbb20309f7902adf061fd9efd016c01a228893e05e813234d81f61118872353801e359804a01640776ec9b767009b962ce83f61a9406705e8f52252813207d88c230989aa0199bb26e584466fb90260fda6e1019c0aa268845e7af404b30980ae3eb8e961d4401b00680fe1068096049804a51e828e2e18d720198f525349252283885244889e21f5822607ea6c2077887e365955d019c0fe51e801e21c801601680667de9e5a7dd85ae7af406706d9e8e81e855e7c0405b6ec9b76700855e6e5404b006802b0f0807d006cd3a354801a0b5801e00a87e603a801e06c817100ac01a0b58146012801a03f87ba016912a00a405b03f804a1ee801a0028d3a2b982c66ff82a6502404b02580fd00ac9f60b1a085006c0fe13a805a00680963d4a3de8948029006c0fe13a805a00694d28a6915e012401b2838852275891237280fe1eb87aa25984ea0168aa65da928e1b8a1121bb86ba8c680fe13a89f600687521c0401b5d484e9004c00a17d8112006801203f807634e8d52007810a0b5805a0f194d23d485ca1f981762c7806604d819e73041776ff81737a3a08281e8b3a6549f01042c01a004807613a807d03adb767009c0a2be90d61139b9501dc9f60aa9c11004c01a27d811217d88fa3598d5634f8a427049ea2007a0a602b801213a83c601d8afa435a23e05da05d01dc7e6086805a3d440130078b3a2e789f670480ae6c182d601d87fe03a87ea10586fa0048cde660810a6f4860a16d82e215b829101dcb3a27d9c126549f15006c0760064167001833e0c341370679c7a72e8b3a25a9c7d019db767029bfe0199b2901dc0760448d6603f80c617d87e63d483c60d5407700180c604485f60028a8a0a7a17a063817a04d8f520f1835e119816601d820a1749b29059c0c61da87b504dc00a063811203f8eb204c8d5634f801e07d813608a813f72e87f672c413770085466ca41130028d4a3588d32044801e00181366dd9c0a6ff8c2666f9b2a0a7818d04dcd4a3578076358912a031800a04d84ea0e78c0600a817a8f180060a7822a0639cb61fc9cb104dcc2a082411335789f67048d5e27d8d620aa410b2e7832a05940e30679c7d027c1ba331407f0a8803e01f82e604f8136027810a038a31a028409f00f817201f82a20b9813604f809e359800a357841604481926ff81a66ca820e144419306c9df60d6a07905cc1720a78191027c09e033c2be0c4409f009854e35682fa06b9c020bc81ae0a7809e05c80ce1cc42fb1539bb20bc807625182090bcc4aa02842e70b58666009842e02042a3) (ReplayFast.packedGroup 6 0x1dc837600e8751032c4c612b81bd02fc0ca24780be068800201b873a72d40cb00080a602f84c613085e60b882ba24281a272d80ca101837671c40cb13185e612b81c2000805a7389cb61039cde01e849d02fc0ba0508dcd029c4c612b85e6020814202981c228980d5029ca960058002050808202f85e6016891e28980ca01e8065020c0022a5801602f85e601681ea01e84cd010c222095824d00dc14601080a600d881202040a717988120254043179805a01080a65618702051408b67c869e0ae4003000814500fc08a037402f00b803d008c02200f40e703980dd043c652047403b00e803d042c1d20374017005803d041c53603740f7136803d036c0da00f40f356080dd03bc95600f40d7906803d033c03e21680dd032e41600f40c700f988a03740bf344803d02dc53203740af3bf803d029cd5e00f4093354803d023cd3a00f4087349803d01ecd1e00f404b339803d010cd4a00f4037350803d00cc22e037401b0108032373400322a803603d801e0008142024801a10a80b6204809a03282c22d28c0a2ce831a04086129d7803e0298dce0124037179822e00d807a00682f608b803601688aa02480862248752046408701688aa0248752054407b273808d00dc05a000814202488aa0068e5a02187420128d365818dcd000c14202488aa153801a26b803e00080361a88079024c00a006406f17e8079006c01a0b48d560318d66016870200682d2031805a005804a3588d6635596b2000806e1009f321d79ba9006c0b6006809202d401b171801a00080ce02f88a20fc840e00f80ae7cb40bf228801a033812a00f80af031804a01687f61d08d5a026408701681c61d0401b22a80b62a3810603b801a01280ae02f401b05088aa153810603c813a09a80b62a380ee2288a9617b83a2042824e08b80de006810e3828a9e01e80d626686c61a48ac610f8085042c0b627488aa18485e692340f305080f2771410717988aa016874234d803d040c01e79683f6793408f2768891022c23a696826d00bcd7e00b809501ee5f2096400b002803d01ac1ee0238089001c00600f402f2de8c39009c02600b806900ac07a00a81ed03bcd6e00f40eb65680dd039ce5a1d440e335f803d02ccd7200f40232a28efe02c8021037c212037803e0848aba0a780c64d7948a527897a52840df09e9495035ca4613240cf0378001032cbee02040c327e865901dc07671040b3251817902bc93a05e401b0068455026c9f207540970168bcd023db9e1fb87fa6e6408b7cd9f2a1fc9ba1003c84a05e808a023800e6ee408f1fb87fa6ed408b212817a7eb9bbe1fc9fa1021c2764dc407b00080d6212817a6e783fa1d8407783a87f6834402f00b800101be0f271587f6836406b7cda0e6100a07900ac00200a806a1fc9e160fe9f2901ac46e000402b3288001009c002009826200a87f21009f29019c09a82140631c99309016c06601683623b4a48e4788061019c05a1d18295016c05a3bb8335016c05a1d180620ab405b1d180660d8a0f6016406709480a1016c05a05640631d182ee00d89f61a381fe3bb8231016c1aa3bb815d00ec00a773402f6e7840270da0cd00adc461fca0d5009c7fa1fb9c2e1009b99006c01a0d28341006c8320978341004c1826e2400f7e787f67eb400300481e20098002003958603f80762e08bf600a887224e817a006803a999806900ac00e0098bf6004809200b8202019401b0038002009958601882d60db80120b4842a016801e00a807601b8b820c6813203987f65e68e2281c40130008026003958603f82d60db831a018801a00489466f5a00a032a01101de2a2009403b016801e00e8002009800e56182d60db831a0189bfa7029bd67009c0e6ce8b4e26a8e22843a4a22f6406b016801e00e8002009800e56182d60db831a0189bfa7029bd66dd9c027039bca1de8b4e26a8c260a08e220ef4067000800e009958603f803a0248c4a5da812e5e78a8a0a38c461b8824d016c0020038026561807900ec00e000802656180fe34f803a2de88aa2c4403b000800e009958603f8d3e0b4842a0d182d60db831a018801e18c803a6e59bd66dd9c0230b811602ca5223e2a2320f9865225c88227038e225e6403b0008026003958603f82d60db834634f82d210a801e065863100ae012802a24a79c40270038002009802a120803a03f8d3e0b4403b1208d320e184f900ac02a000802634c809611082fe016402b000802600380fe34f854a00380fe000802a0078442102872e8928c75009c00e0008026019807600e9c0a81b80862d7806a0b58aca0c6838621c88aa7a6a08202b87f20228795021c00e019807b01d80cd00ec06601d8026003803a033800e6fe807a2d79a4a691807600082d62b2831a0ec838622e9bd66dd8b3230f83ea6ce857e0ac8f6e88f81da6fd403b0198076009800e000808603f803a01a82d60b4831a0ec838610a8aca21c80c2023857e8189e8e2d780ae94aa2d29b9408f01a80c215f8106))))) (q (q (ReplayFast.packedGroup 5 0x7828a09682b6099891a5d1817d007c16a329952a030954d004c0020018b5a00582060028ac22468011006c002006823609680160a2891a29b800a18382662808dba2b090ae3f1a29203a401b09e8017005a1260034017001953a001953651b8dee45d824a471800e09580166b0877e5474017001953651b8dee45d824a003800a0068a925479d5a44b810a005401b010800d005d0163a0953d004c27a0a2400f0288007000800a2ae829e00380120c981f21d9802202b890a82180060318686005954d001c002004800a003829e2ae832607c8766008890a02b8006063822a7384017002829e2ae938205b80d1004c0020a780062ae800a4db801653b400f0a780062ae800a004800e4db801705b9515003c002004800e0a7800609c9629004c002003829e26c801200381f202a829e4df938602b938223f8cb1004c272003c0020a78aba0c9800b003800a016829e253937d003c00a016829e055400b000800a3b4805a2a2804e09c828a26d90622fa825a0998da638482b5002c05a00182ce09c805a0a780060b2963a3bc9635000c146003800a00382d600d80021798016016801203f839a00a8142009801a37387ee02e81a672c401b00385e601680120b58002005803603f839a0e0802e009802a04e887201c81a600681ca007402f7a880921cb40270148092102401f81d9efe02483fe007401b179805a0009c6e782818a02381e9004c00e0b580120eb839a0068072011814204e805e1cd80f611e8dd9006c00200385e601682d6004839a00a801a009402b0b680921c440272a58016179891e242810e00c80ce022401300385e601680160b5803600081ee00a806a009836e021809201d8012716891e1179415003c06e0058036000802e003873a08f400f000801600d802e003808201b85e600e80b203880621d4804a77180ea1a4809d00ec01600d800200b800e1b9802e01b8016179803600088720259a72163a4ae1dc807a00e869200c80e65cf403b7dc807e7689f820c6812100bc5e600084c600b828e15382de025877201e891e24381ea0ba402f01b801600d800200b873a03f402f05080be032802e01b80a6000813a02e818603e803a1a4803e06e947a1dc403f12b84c20058036000887202c809a007848a0fd81020589efd00ec9fe2a58016000825601580b600e80da03b403b295810500bc0ca130800204e85e600d814200e802e019803e943406701b869201f403b03281ba179805a0008066) (ReplayFast.packedGroup 2 0x540030058002001c27a0994003000860e00680160028dea001825a54086160874007000801a37a801628080062a4860e003800a29c814a0a2891a8f5904642b85f60cc8fc609582168a480f27244007000801a3a580061d4860e005800a0818dda2d6801242b90b23f190c205a849a)) (ReplayFast.packedGroup 1 0x2271a11a0034003005860e000800636e8335001c006)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  intro h8 h12 h16 h56 h70 h76 h78 h85 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32123 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 28 1 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1104,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u12 12) u76 76),Z1104,Z1104⟩,⟨Z1858,(R (zp true [22,47,55] [] 0 0 (by decide)) u56 56),Z1858,Z1858⟩,⟨Z2670,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z190 u72 72),(zb 54 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1252 u72 72),(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2051,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z2051,Z2051⟩,⟨Z2834,(zp false [9,17,57] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [14,55] [32] 0 1 (by decide)) u56 56),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1417,(zp true [14,31,38] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z981,(R (zp true [41,55] [32] 0 1 (by decide)) u56 56),Z981,Z981⟩,⟨Z1591,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3299,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u85 85) u94 94),Z3299,Z3299⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 33 5 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1154,(R (R (R (zp true [11,25,47] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1154,Z1154⟩,⟨Z1884,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 59 4 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1305 u90 90),(R (R (R (R (zp true [11,55,59] [] 0 0 (by decide)) u12 12) u56 56) u76 76) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2089,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z2089,Z2089⟩,⟨Z2877,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2877,Z2877⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [22,47] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(zp true [14,41,47] [] 0 0 (by decide)),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,23] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3105,(zp false [17,57,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z999,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z999,Z999⟩,⟨(R u16 Z1639 16),(zp true [21,22,38] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3351,(R (zp false [20,51,53] [] 0 0 (by decide)) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 5 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z1181,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u12 12) u76 76),Z1181,Z1181⟩,⟨(R Z1965 u6 6),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2764,(R (zp false [6,20,51] [] 0 0 (by decide)) u85 85),Z2764,Z2764⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [11,14] [32] 0 1 (by decide)) u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1322,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1322,Z1322⟩,⟨Z2178,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z2178,Z2178⟩,⟨Z2893,(R (R (zp false [17,20,30] [] 0 0 (by decide)) u85 85) u95 95),Z2893,Z2893⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [26,47] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1521,(zp true [19,22,37] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.2.2.1.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3180,(zp false [18,27,57] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z1021,(R (R (R (zp true [11,14,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1021,Z1021⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3496,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 0 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u95 95),bk65.2.1.2.1.1⟩,⟨(R u8 Z1213 8),(R (R (R (zp true [11,31,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1996,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1996,Z1996⟩,⟨(R Z2811 u56 56),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z406,(R (R (zp true [11,47] [16] 0 0 (by decide)) u12 12) u76 76),Z406,Z406⟩,⟨Z1381,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1381,Z1381⟩,⟨bk107.2.1.1.1.1,(zp true [37,38,47] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2965,(zp false [17,24,57] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [31,55] [32] 0 1 (by decide)) u56 56),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1575,(zp true [19,31,38] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2456,(R (zp false [20,39] [40] 1 0 (by decide)) u85 85),Z2456,Z2456⟩,⟨(R Z3260 u95 95),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u85 85) u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z1038,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u12 12) u76 76),Z1038,Z1038⟩,⟨Z1781,(zp true [22,28,31] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3551,(zp false [23,53,57] [] 0 0 (by decide)),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 29 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1113,(R (R (zp true [11,22,38] [] 0 0 (by decide)) u12 12) u76 76),Z1113,Z1113⟩,⟨Z1869,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1869,Z1869⟩,⟨Z2677,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z194,(m.conC 3 (by decide)),Z194,Z194⟩,⟨Z1258,(R (R (R (zp true [11,38,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1258,Z1258⟩,⟨Z2060,(R (zp true [28,55,62] [] 0 0 (by decide)) u56 56),Z2060,Z2060⟩,⟨Z2838,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2838,Z2838⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [19,35] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1424,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1424,Z1424⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3047 u124 124),(zp false [17,33,39] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z986,(R (zp true [47,55] [32] 0 1 (by decide)) u56 56),Z986,Z986⟩,⟨Z1625,(R (zp true [19,41,55] [] 0 0 (by decide)) u56 56),Z1625,Z1625⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R (zp false [20,29,57] [] 0 0 (by decide)) u85 85) u94 94),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 37 1 (by decide)),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.1.2.2.1.2⟩,⟨Z1158,(R (R (R (zp true [11,25,62] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1158,Z1158⟩,⟨Z1888,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z1888,Z1888⟩,⟨Z2734,(zp false [3,53,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z307 8),(zb 61 1 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1310,(R (R (R (zp true [11,59,62] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1310,Z1310⟩,⟨(R Z2099 u72 72),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2881,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2881,Z2881⟩⟩,⟨⟨Z724,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),Z724,Z724⟩,⟨Z1466,(R (zp true [14,47,55] [] 0 0 (by decide)) u56 56),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [18,20,53] [] 0 0 (by decide)) u85 85),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1003,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u12 12) u76 76),Z1003,Z1003⟩,⟨(R u16 Z1644 16),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3413,(R (zp false [20,53,63] [] 0 0 (by decide)) u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 42 4 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R (R Z1196 u85 85) u95 95),(R (R (zp true [11,28,41] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R u70 Z1973 70),(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2781 u126 126),(zp false [6,23,57] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z351 u72 72),(R (R (zp true [11,22] [32] 0 1 (by decide)) u12 12) u76 76),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1326,(zp true [14,22,35] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2203,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z2203,Z2203⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [17,20,54] [] 0 0 (by decide)) u85 85),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [28,31] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1528,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1528,Z1528⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [18,23] [46] 0 1 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3184,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3184,Z3184⟩⟩,⟨⟨Z1025,(R (R (R (zp true [11,19,25] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1025,Z1025⟩,⟨Z1752,(R (zp true [21,41,55] [] 0 0 (by decide)) u56 56),Z1752,Z1752⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u85 85),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3503,(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 5 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1229,(R (R (zp true [11,35,38] [] 0 0 (by decide)) u12 12) u76 76),Z1229,Z1229⟩,⟨Z2021,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z2021,Z2021⟩,⟨Z2817,(R (zp false [6,30,39] [] 0 0 (by decide)) u95 95),Z2817,Z2817⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [11,55] [16] 1 0 (by decide)) u12 12) u56 56) u76 76),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1389,(zp true [14,26,62] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk107.1.2.2.1.1,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [17,27,33] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),(zp true [31,62] [32] 0 1 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1579,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1579,Z1579⟩,⟨(R Z2484 u80 80),(R (zp false [20,57] [40] 1 0 (by decide)) u85 85),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3264,(R (zp false [20,23,53] [] 0 0 (by decide)) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z1044,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u12 12) u76 76),Z1044,Z1044⟩,⟨bk107.1.1.2.2.1.2,(zp true [22,31,37] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2648,(zp false [3,24,57] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3563,(zp false [24,27,57] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 30 3 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨(R u70 Z1140 70),(R (R (zp true [11,22,62] [] 0 0 (by decide)) u12 12) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1875,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1875,Z1875⟩,⟨Z2681,(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),Z2681,Z2681⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 57 3 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1279,(R (R (R (zp true [11,41,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1279,Z1279⟩,⟨Z2076,(zp true [31,35,47] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2869,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [19,55] [32] 0 1 (by decide)) u56 56),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1434 u12 12),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨bk45.1.2.2.1.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3067,(zp false [17,39,63] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z991,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z991,Z991⟩,⟨Z1629,(zp true [19,47,62] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk113.1.1.2.2.2.1,(zp false [57,63] [40] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3318,(R (R (zp false [20,30,53] [] 0 0 (by decide)) u85 85) u95 95),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,(zb 38 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z1162,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u12 12) u76 76),Z1162,Z1162⟩,⟨bk109.1.1.2.1.1,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2754,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z320,(zb 62 0 (by decide)),Z320,Z320⟩,⟨Z1314,(zp true [14,19,31] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2885,(zp false [17,18,23] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1477,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1477,Z1477⟩,⟨(R u109 Z2328 109),(zp false [6,63] [40] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk109.2.2.1.2.1,(zp false [18,23,39] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1007,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u12 12) u76 76),Z1007,Z1007⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(zp true [21,26,38] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨bk113.1.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3463,(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 44 4 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨(R (R Z1200 u85 85) u95 95),(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u70 Z1982 70),(zp true [26,28,41] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2785 u126 126),(zp false [6,27,39] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R (zp true [11,28] [16] 1 0 (by decide)) u12 12) u76 76),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1333,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1333,Z1333⟩,⟨bk43.2.1.1.1.1,(R (zp true [35,47,55] [] 0 0 (by decide)) u56 56),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2942,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z898,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),Z898,Z898⟩,⟨Z1537,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1537,Z1537⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [20,23] [40] 1 0 (by decide)) u85 85),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3232,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩,⟨⟨Z1029,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u12 12) u76 76),Z1029,Z1029⟩,⟨Z1768,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1768,Z1768⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,20,51] [] 0 0 (by decide)) u85 85),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3519,(zp false [23,33,51] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,(zb 51 3 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),Z141⟩,⟨Z1236,(R (R (R (zp true [11,35,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1236,Z1236⟩,⟨Z2041,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z2041,Z2041⟩,⟨Z2821,(zp false [6,39,63] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z459,(R (R (R (zp true [11,59] [32] 0 0 (by decide)) u12 12) u76 76) u124 124),Z459,Z459⟩,⟨Z1400,(zp true [14,28,38] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,27,54] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z958,(zp true [37,41] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1583,(zp true [19,35,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.1.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3270,(R (zp false [20,24,53] [] 0 0 (by decide)) u85 85),Z3270,Z3270⟩⟩,⟨⟨Z1067,(R (R (zp true [11,21,38] [] 0 0 (by decide)) u12 12) u76 76),Z1067,Z1067⟩,⟨bk107.1.2.1.1.1,(R (zp true [22,31,55] [] 0 0 (by decide)) u56 56),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2652,(zp false [3,27,51] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3572,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 0 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1150,(R (R (R (zp true [11,25,35] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1150,Z1150⟩,⟨Z1880,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1880,Z1880⟩,⟨bk49.2.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 59 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1299,(R (R (R (zp true [11,47,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1299,Z1299⟩,⟨Z2081,(zp true [31,35,62] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2873,(R (zp false [9,27,30] [] 0 0 (by decide)) u95 95),Z2873,Z2873⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [19,62] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1439 u12 12),(zp true [14,37,62] [] 0 0 (by decide)),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨bk109.1.2.2.2.1,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u126 126),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3075,(zp false [17,51,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z995,(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u126 126),Z995,Z995⟩,⟨Z1634,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1634,Z1634⟩,⟨(R u113 Z2521 113),(zp false [3,6,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R (zp false [20,33,63] [] 0 0 (by decide)) u85 85),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 1 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z1166,(R (R (R (zp true [11,26,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1166,Z1166⟩,⟨Z1943,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1943,Z1943⟩,⟨(R Z2758 u56 56),(zp false [6,17,39] [] 0 0 (by decide)),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z343,(zb 62 3 (by decide)),Z343,Z343⟩,⟨Z1318,(zp true [14,21,22] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2889,(zp false [17,18,54] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R (R Z1515 u94 94) u95 95),(zp true [19,22,26] [] 0 0 (by decide)),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [17,20] [46] 0 1 (by decide)) u85 85),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3171,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩,⟨⟨Z1017,(R (R (zp true [11,14,41] [] 0 0 (by decide)) u12 12) u76 76),Z1017,Z1017⟩,⟨(R (R Z1676 u80 80) u95 95),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3489,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 2 (by decide)),(R (zp false [30,33,51] [] 0 0 (by decide)) u95 95),bk1.2.1.1.2.1.2⟩,⟨Z1206,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u12 12) u76 76),Z1206,Z1206⟩,⟨(R u70 Z1987 70),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2807,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R (zp true [11,35] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1365,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1365,Z1365⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2956,(zp false [17,23,53] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z907,(zp true [31,38] [16] 1 0 (by decide)),Z907,Z907⟩,⟨(R Z1544 u14 14),(zp true [19,28,47] [] 0 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [20,29] [40] 1 0 (by decide)) u85 85) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3238,(zp false [18,51,63] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z1033,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u12 12) u76 76),Z1033,Z1033⟩,⟨Z1774,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1774,Z1774⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3525,(zp false [23,39,53] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(zb 53 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),(R Z165 u12 12)⟩,⟨Z1245,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u12 12) u76 76),Z1245,Z1245⟩,⟨Z2047,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨Z2828,(zp false [9,17,23] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R Z483 u12 12),(R (R (zp true [11,62] [32] 0 1 (by decide)) u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1411 u95 95),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z967,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z967,Z967⟩,⟨Z1587,(zp true [19,37,38] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u49 Z2505 49),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3277,(R (zp false [20,27,53] [] 0 0 (by decide)) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z1097,(R (R (R (zp true [11,21,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1097,Z1097⟩,⟨Z1850,(zp true [22,38,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2661,(zp false [3,27,63] [] 0 0 (by decide)),Z2661,Z2661⟩,⟨Z3579,(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 28 2 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk1.1.1.1.2.1⟩,⟨Z1106,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u12 12) u76 76),Z1106,Z1106⟩,⟨Z1862,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1862,Z1862⟩,⟨Z2673,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R Z191 u76 76),(zb 54 1 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1253 u72 72),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u12 12) u76 76),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u8 Z2053 8),(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2835,(zp false [9,17,63] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1418,(zp true [14,31,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u126 126),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z983,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z983,Z983⟩,⟨Z1592,(zp true [19,37,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3300,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u85 85) u94 94),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 35 1 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1155,(R (R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76) u90 90),Z1155,Z1155⟩,⟨Z1885,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1885,Z1885⟩,⟨bk113.2.2.2.1.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(m.conC 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1306,(R (R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u12 12) u56 56) u76 76) u126 126),Z1306,Z1306⟩,⟨Z2092,(zp true [31,37,62] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2878,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [22,55] [32] 0 1 (by decide)) u56 56),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R (zp true [14,41,55] [] 0 0 (by decide)) u56 56),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [18,20,23] [] 0 0 (by decide)) u85 85),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1000,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1000,Z1000⟩,⟨(R u16 Z1641 16),(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,17,20] [] 0 0 (by decide)) u85 85),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3357,(R (zp false [20,51,63] [] 0 0 (by decide)) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 0 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z1184,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u12 12) u76 76),Z1184,Z1184⟩,⟨(R Z1966 u6 6),(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2772,(R (zp false [6,20,53] [] 0 0 (by decide)) u85 85),Z2772,Z2772⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [11,19] [32] 0 1 (by decide)) u12 12) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1323,(zp true [14,22,26] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2197,(zp true [35,37,47] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,20,39] [] 0 0 (by decide)) u85 85),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1523,(zp true [19,22,38] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3181,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3181,Z3181⟩⟩,⟨⟨Z1022,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u12 12) u76 76),Z1022,Z1022⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,37,55] [] 0 0 (by decide)) u56 56),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3498,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 1 (by decide)),(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),bk65.2.1.2.1.2.1⟩,⟨(R u8 Z1215 8),(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2006,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨(R Z2812 u56 56),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (zp true [11,47] [16] 1 0 (by decide)) u12 12) u76 76),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1383,(zp true [14,26,28] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2968,(zp false [17,24,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1576,(zp true [19,31,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨Z2478,(R (zp false [20,51] [40] 1 0 (by decide)) u85 85),Z2478,Z2478⟩,⟨(R Z3261 u95 95),(R (zp false [20,23,33] [] 0 0 (by decide)) u85 85),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z1039,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u12 12) u76 76),Z1039,Z1039⟩,⟨Z1782,(zp true [22,28,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2626,(zp false [3,23,57] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3553,(zp false [23,53,63] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 29 2 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u70 Z1133 70),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u12 12) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1870,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1870,Z1870⟩,⟨(R Z2678 u124 124),(R (zp false [3,30,33] [] 0 0 (by decide)) u95 95),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 54 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1267,(R (R (R (zp true [11,38,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1267,Z1267⟩,⟨(R u8 Z2062 8),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2839,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [19,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1426,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1426,Z1426⟩,⟨bk45.1.2.2.2.1,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u126 126),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3054,(zp false [17,33,51] [] 0 0 (by decide)),Z3054,Z3054⟩⟩,⟨⟨Z988,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z988,Z988⟩,⟨Z1626,(R (zp true [19,47,55] [] 0 0 (by decide)) u56 56),Z1626,Z1626⟩,⟨bk113.1.1.2.1.1,(R (zp false [30,63] [40] 0 0 (by decide)) u95 95),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u85 85) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 37 3 (by decide)),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.1.2.2.2.2⟩,⟨Z1159,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u12 12) u76 76),Z1159,Z1159⟩,⟨Z1889,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90),Z1889,Z1889⟩,⟨Z2742,(zp false [3,53,63] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z308 8),(m.conC 7 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1311,(R (R (R (zp true [11,61,62] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1311,Z1311⟩,⟨(R Z2100 u72 72),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2882,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),Z2882,Z2882⟩⟩,⟨⟨(R u16 Z730 16),(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1467,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1467,Z1467⟩,⟨bk109.1.2.1.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,23,27] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1004,(R (R (R (zp true [11,14,25] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1004,Z1004⟩,⟨(R u16 Z1645 16),(zp true [21,26,28] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3417,(R (zp false [20,57,63] [] 0 0 (by decide)) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 44 0 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R Z1197 u85 85),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u12 12) u76 76),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1975,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),Z1975,Z1975⟩,⟨(R Z2782 u126 126),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R (R (zp true [11,25] [16] 1 0 (by decide)) u12 12) u76 76) u90 90),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1327,(zp true [14,22,37] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2204,(zp true [35,38,47] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,20,57] [] 0 0 (by decide)) u85 85),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [28,31] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1530,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1530,Z1530⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3211,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z1026,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u12 12) u76 76),Z1026,Z1026⟩,⟨Z1754,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1754,Z1754⟩,⟨bk49.2.1.2.1.2.2,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u85 85) u94 94),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,⟨Z3505,(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 0 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1231,(R (R (zp true [11,35,41] [] 0 0 (by decide)) u12 12) u76 76),Z1231,Z1231⟩,⟨Z2022,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z2022,Z2022⟩,⟨Z2818,(R (zp false [6,30,51] [] 0 0 (by decide)) u95 95),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [11,55] [32] 0 1 (by decide)) u12 12) u56 56) u76 76),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1390,(zp true [14,28,31] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [17,27,39] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z936,(zp true [35,47] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1580,(zp true [19,31,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R Z2485 u80 80),(R (zp false [20,63] [40] 1 0 (by decide)) u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3265,(R (zp false [20,23,57] [] 0 0 (by decide)) u85 85),Z3265,Z3265⟩⟩,⟨⟨Z1063,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u12 12) u76 76),Z1063,Z1063⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,31,38] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2649 u56 56),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3564,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 5 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u95 95),bk65.1.1.1.1.2.1⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R (R (zp true [11,25,26] [] 0 0 (by decide)) u12 12) u76 76) u90 90),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z1876,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1876,Z1876⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 57 4 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1292,(R (R (R (zp true [11,41,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1292,Z1292⟩,⟨Z2077,(R (zp true [31,35,55] [] 0 0 (by decide)) u56 56),Z2077,Z2077⟩,⟨Z2870,(zp false [9,24,57] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1435,(zp true [14,35,62] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3070,(zp false [17,51,53] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z992,(zp true [47,62] [16] 1 0 (by decide)),Z992,Z992⟩,⟨Z1630,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1630,Z1630⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,6,20] [] 0 0 (by decide)) u85 85),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3320,(R (zp false [20,33,39] [] 0 0 (by decide)) u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 38 2 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z1163,(R (R (zp true [11,26,38] [] 0 0 (by decide)) u12 12) u76 76),Z1163,Z1163⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2755 u56 56),(zp false [6,17,18] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z340,(m.conC 6 (by decide)),Z340,Z340⟩,⟨Z1315,(zp true [14,19,47] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2886,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1489,(R (zp true [14,55,62] [] 0 0 (by decide)) u56 56),Z1489,Z1489⟩,⟨Z2329,(R (zp false [9,20] [40] 1 0 (by decide)) u85 85),Z2329,Z2329⟩,⟨(R Z3153 u126 126),(zp false [18,23,51] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1008,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u12 12) u76 76),Z1008,Z1008⟩,⟨(R (R Z1673 u94 94) u95 95),(zp true [21,26,41] [] 0 0 (by decide)),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3464,(zp false [23,27,51] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,(m.conC 4 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z88⟩,⟨Z1201,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u12 12) u76 76),Z1201,Z1201⟩,⟨(R u70 Z1984 70),(zp true [26,28,47] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2786 u126 126),(zp false [6,27,53] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R (zp true [11,28] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1360,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2946,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),Z2946,Z2946⟩⟩,⟨⟨Z904,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z904,Z904⟩,⟨(R Z1540 u14 14),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [20,23] [46] 0 1 (by decide)) u85 85),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3234,(zp false [18,33,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z1030,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u12 12) u76 76),Z1030,Z1030⟩,⟨Z1769,(zp true [21,47,62] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.2.1.1.1.1,(R (zp false [3,20,53] [] 0 0 (by decide)) u85 85),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3521,(zp false [23,33,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(zb 51 4 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R u8 Z148 8)⟩,⟨Z1238,(R (R (R (zp true [11,35,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1238,Z1238⟩,⟨Z2043,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨Z2822,(zp false [6,51,57] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z469,(R (R (R (zp true [11,59] [32] 0 1 (by decide)) u12 12) u76 76) u124 124),Z469,Z469⟩,⟨(R Z1407 u95 95),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [17,27,57] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z959,(zp true [37,47] [16] 1 0 (by decide)),Z959,Z959⟩,⟨Z1584,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,⟨bk49.1.1.1.2.2.1,(zp false [23,63] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3271,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u85 85) u94 94),Z3271,Z3271⟩⟩,⟨⟨Z1068,(R (R (zp true [11,21,41] [] 0 0 (by decide)) u12 12) u76 76),Z1068,Z1068⟩,⟨Z1837,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨(R Z2653 u56 56),(zp false [3,27,53] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3574,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1151,(R (R (R (zp true [11,25,37] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1151,Z1151⟩,⟨Z1881,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z1881,Z1881⟩,⟨bk49.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 59 2 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1301 u90 90),(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2083,(zp true [31,37,47] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2874,(zp false [9,27,57] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [19,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1444,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1444,Z1444⟩,⟨bk109.2.1.1.1.1,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3076,(zp false [17,53,54] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z996,(R (zp true [55,62] [32] 0 1 (by decide)) u56 56),Z996,Z996⟩,⟨Z1636,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1636,Z1636⟩,⟨Z2522,(zp false [3,6,57] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3325,(R (zp false [20,39,51] [] 0 0 (by decide)) u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 2 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z1167,(R (R (R (zp true [11,26,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1167,Z1167⟩,⟨Z1949,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90),Z1949,Z1949⟩,⟨Z2759,(zp false [6,17,53] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z344,(zb 62 4 (by decide)),Z344,Z344⟩,⟨Z1319,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1319,Z1319⟩,⟨Z2155,(R (zp true [31,55,62] [] 0 0 (by decide)) u56 56),Z2155,Z2155⟩,⟨Z2890,(R (zp false [17,20,23] [] 0 0 (by decide)) u85 85),Z2890,Z2890⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R (R (R Z1516 u85 85) u94 94) u95 95),(zp true [19,22,28] [] 0 0 (by decide)),(R (R (R Z1516 u85 85) u94 94) u95 95),(R (R (R Z1516 u85 85) u94 94) u95 95)⟩,⟨bk45.2.1.2.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3173,(R (zp false [18,27,30] [] 0 0 (by decide)) u95 95),Z3173,Z3173⟩⟩,⟨⟨Z1018,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u12 12) u76 76),Z1018,Z1018⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [21,28,55] [] 0 0 (by decide)) u56 56),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3491,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 47 4 (by decide)),(R (zp false [30,33,57] [] 0 0 (by decide)) u95 95),bk1.2.1.1.1.2.2⟩,⟨(R u8 Z1207 8),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u12 12) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u70 Z1988 70),(zp true [26,31,62] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2808 u56 56),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u8 Z372 8),(R (R (zp true [11,37] [32] 0 1 (by decide)) u12 12) u76 76),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1368,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1368,Z1368⟩,⟨(R u43 Z2225 43),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2958,(zp false [17,23,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z908,(zp true [31,41] [32] 0 1 (by decide)),Z908,Z908⟩,⟨(R Z1545 u14 14),(zp true [19,28,62] [] 0 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [20,29] [46] 0 1 (by decide)) u85 85) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3239,(zp false [18,53,57] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z1034,(R (R (R (zp true [11,19,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1034,Z1034⟩,⟨Z1778,(zp true [22,26,28] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.1.1,(zp false [3,23,33] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3545,(zp false [23,39,63] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z177,(zb 53 2 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),Z177⟩,⟨(R Z1248 u72 72),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u12 12) u76 76),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2048,(zp true [28,41,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2830,(zp false [9,17,24] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1413,(zp true [14,28,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z969,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z969,Z969⟩,⟨Z1588,(zp true [19,37,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.1.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3280,(R (zp false [20,27,63] [] 0 0 (by decide)) u85 85),Z3280,Z3280⟩⟩,⟨⟨Z1099,(R (R (R (zp true [11,21,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1099,Z1099⟩,⟨Z1853,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1853,Z1853⟩,⟨Z2664,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2664,Z2664⟩,⟨Z3582,(zp false [24,33,57] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 28 4 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨Z1108,(R (R (zp true [11,22,35] [] 0 0 (by decide)) u12 12) u76 76),Z1108,Z1108⟩,⟨Z1864,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1864,Z1864⟩,⟨(R Z2675 u124 124),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(zb 54 2 (by decide)),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1254,(R (R (zp true [11,38,41] [] 0 0 (by decide)) u12 12) u76 76),Z1254,Z1254⟩,⟨(R u8 Z2056 8),(zp true [28,47,62] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2836,(R (zp false [9,20,23] [] 0 0 (by decide)) u85 85),Z2836,Z2836⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [19,31] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1420,(zp true [14,31,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [41,55,62] [] 0 0 (by decide)) u56 56),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z984,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z984,Z984⟩,⟨Z1593,(zp true [19,38,47] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3310,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u85 85) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 2 (by decide)),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.1.2.2.2.1⟩,⟨Z1156,(R (R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u12 12) u76 76) u90 90) u124 124),Z1156,Z1156⟩,⟨Z1886,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(m.conC 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1308,(R (R (R (zp true [11,55,62] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1308,Z1308⟩,⟨(R Z2097 u72 72),(zp true [31,38,47] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2879,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk45.2.2.2.1.1,(R (zp false [18,20,27] [] 0 0 (by decide)) u85 85),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1001,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u76 76),Z1001,Z1001⟩,⟨(R u16 Z1642 16),(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3359,(R (zp false [20,53,54] [] 0 0 (by decide)) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 2 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z1193,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u12 12) u76 76),Z1193,Z1193⟩,⟨(R Z1967 u6 6),(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u90 90) u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2773,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [11,21] [16] 1 0 (by decide)) u12 12) u76 76),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1324,(zp true [14,22,28] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2201,(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),Z2201,Z2201⟩,⟨Z2916,(R (zp false [17,20,51] [] 0 0 (by decide)) u85 85),Z2916,Z2916⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1524,(zp true [19,22,47] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [17,53] [40] 1 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3182,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3182,Z3182⟩⟩,⟨⟨Z1023,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u12 12) u76 76),Z1023,Z1023⟩,⟨Z1731,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1731,Z1731⟩,⟨Z2574,(zp false [3,18,63] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3500,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 2 (by decide)),(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),bk65.2.1.1.2.1.1⟩,⟨(R u8 Z1218 8),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u12 12) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2017,(zp true [26,47,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2815,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2815,Z2815⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [11,47] [32] 0 0 (by decide)) u12 12) u76 76),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1385,(zp true [14,26,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2970,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2970,Z2970⟩⟩,⟨⟨Z932,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z932,Z932⟩,⟨Z1577,(R (zp true [19,31,55] [] 0 0 (by decide)) u56 56),Z1577,Z1577⟩,⟨Z2482,(R (zp false [20,53] [40] 1 0 (by decide)) u85 85),Z2482,Z2482⟩,⟨(R Z3262 u95 95),(R (zp false [20,23,39] [] 0 0 (by decide)) u85 85),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z1040,(R (R (R (zp true [11,21,25] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1040,Z1040⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,28,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2628,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩,⟨Z3557,(zp false [23,57,63] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 29 3 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.1⟩,⟨Z1134,(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1134,Z1134⟩,⟨Z1873,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1873,Z1873⟩,⟨(R Z2679 u124 124),(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨bk1.2.2.2.1.1,(m.conC 9 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1275,(R (R (R (zp true [11,38,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1275,Z1275⟩,⟨(R u8 Z2064 8),(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2867,(zp false [9,23,57] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [19,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1428,(zp true [14,31,62] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk45.2.1.1.1.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u56 56),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3063,(zp false [17,39,51] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z989,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z989,Z989⟩,⟨Z1627,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨bk113.1.2.1.1.1,(zp false [53,63] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R Z3315 u124 124),(R (R (zp false [20,30,39] [] 0 0 (by decide)) u85 85) u95 95),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 4 (by decide)),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.2.1.1.1⟩,⟨Z1160,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u12 12) u76 76),Z1160,Z1160⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2743,(zp false [3,54,63] [] 0 0 (by decide)),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z309 8),(zb 61 2 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1312,(zp true [14,19,22] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R Z2101 u72 72),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2883,(zp false [9,51,57] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1468,(zp true [14,47,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.1.1.2,(R (zp false [6,20] [40] 1 0 (by decide)) u85 85),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1005,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u12 12) u76 76),Z1005,Z1005⟩,⟨Z1647,(zp true [21,26,35] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3418,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 44 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨(R (R Z1198 u85 85) u95 95),(R (R (R (zp true [11,28,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨(R u70 Z1976 70),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2783,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z359 8),(R (R (R (zp true [11,25] [32] 0 1 (by decide)) u12 12) u76 76) u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1329,(zp true [14,22,47] [] 0 0 (by decide)),Z1329,Z1329⟩,⟨Z2206,(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),Z2206,Z2206⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u85 85),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z883,(zp true [28,47] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1532,(zp true [19,22,62] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3220,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1027,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u12 12) u76 76),Z1027,Z1027⟩,⟨Z1755,(R (zp true [21,47,55] [] 0 0 (by decide)) u56 56),Z1755,Z1755⟩,⟨bk49.2.1.2.1.1,(R (zp false [3,20,33] [] 0 0 (by decide)) u85 85),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3506,(R (zp false [23,30,63] [] 0 0 (by decide)) u95 95),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1232,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u12 12) u76 76),Z1232,Z1232⟩,⟨Z2032,(zp true [28,31,47] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2819,(R (zp false [6,30,63] [] 0 0 (by decide)) u95 95),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [11,59] [16] 0 0 (by decide)) u12 12) u76 76) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1394,(zp true [14,28,35] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.2.1.1.2.1.1,(zp true [37,47,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [17,27,51] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z941,(R (zp true [35,55] [32] 0 1 (by decide)) u56 56),Z941,Z941⟩,⟨Z1581,(zp true [19,35,37] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R Z2486 u80 80),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3267,(R (zp false [20,23,63] [] 0 0 (by decide)) u85 85),Z3267,Z3267⟩⟩,⟨⟨Z1064,(R (R (zp true [11,21,35] [] 0 0 (by decide)) u12 12) u76 76),Z1064,Z1064⟩,⟨bk107.1.1.2.2.2.2,(zp true [22,31,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2650 u56 56),(zp false [3,27,33] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3566,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 31 0 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),bk65.1.1.1.2.1⟩,⟨Z1148,(R (R (R (zp true [11,25,28] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1148,Z1148⟩,⟨Z1877,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1877,Z1877⟩,⟨bk49.2.2.1.1.1,(zp false [3,33,51] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(m.conC 2 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1293,(R (R (R (zp true [11,41,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1293,Z1293⟩,⟨Z2078,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z2078,Z2078⟩,⟨Z2871,(zp false [9,24,63] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1437 u12 12),(zp true [14,37,38] [] 0 0 (by decide)),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2312 45),(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u124 124) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3073,(zp false [17,51,54] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z993,(zp true [47,62] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R u16 Z1631 16),(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3321,(R (zp false [20,33,51] [] 0 0 (by decide)) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 3 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1164,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u12 12) u76 76),Z1164,Z1164⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2756 u56 56),(R (zp false [6,17,20] [] 0 0 (by decide)) u85 85),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z341,(zb 62 1 (by decide)),Z341,Z341⟩,⟨Z1316,(R (zp true [14,19,55] [] 0 0 (by decide)) u56 56),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [31,47,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2887,(zp false [17,18,51] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R (zp true [25,59] [16] 1 0 (by decide)) u90 90) u124 124),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R (R (R Z1513 u85 85) u94 94) u95 95),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R (R Z1513 u85 85) u94 94) u95 95),(R (R (R Z1513 u85 85) u94 94) u95 95)⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3163,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3163,Z3163⟩⟩,⟨⟨Z1009,(R (R (zp true [11,14,37] [] 0 0 (by decide)) u12 12) u76 76),Z1009,Z1009⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(zp true [21,26,47] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3465,(zp false [23,27,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 0 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨Z1203,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u12 12) u76 76),Z1203,Z1203⟩,⟨(R u70 Z1985 70),(zp true [26,28,62] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2787,(zp false [6,27,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z363 8),(R (R (zp true [11,31] [16] 1 0 (by decide)) u12 12) u76 76),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1361,(zp true [14,22,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2949,(zp false [17,23,39] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z905,(zp true [31,35] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1541,(zp true [19,26,28] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [20,24] [40] 1 0 (by decide)) u85 85),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3235,(zp false [18,39,51] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z1031,(R (R (zp true [11,19,38] [] 0 0 (by decide)) u12 12) u76 76),Z1031,Z1031⟩,⟨Z1771,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1771,Z1771⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u85 85),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3522,(zp false [23,33,57] [] 0 0 (by decide)),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(zb 51 5 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R u8 Z154 8)⟩,⟨Z1240,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u12 12) u76 76),Z1240,Z1240⟩,⟨Z2044,(zp true [28,31,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2823,(zp false [6,53,57] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z479,(R (R (R (zp true [11,61] [32] 0 1 (by decide)) u12 12) u76 76) u126 126),Z479,Z479⟩,⟨(R Z1408 u95 95),(zp true [14,28,47] [] 0 0 (by decide)),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2241 107),(R (zp true [38,47,55] [] 0 0 (by decide)) u56 56),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,27,63] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z960,(zp true [37,47] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1585,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1585,Z1585⟩,⟨bk49.1.1.2.1.2.1,(zp false [23,63] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3274,(R (zp false [20,27,39] [] 0 0 (by decide)) u85 85),Z3274,Z3274⟩⟩,⟨⟨Z1095,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u12 12) u76 76),Z1095,Z1095⟩,⟨Z1847,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1847,Z1847⟩,⟨(R Z2654 u56 56),(zp false [3,27,54] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3575,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 2 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1152,(R (R (R (zp true [11,25,38] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1152,Z1152⟩,⟨Z1882,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1882,Z1882⟩,⟨bk113.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(m.conC 8 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1302 u90 90),(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2086,(R (zp true [31,37,55] [] 0 0 (by decide)) u56 56),Z2086,Z2086⟩,⟨Z2875,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2875,Z2875⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [21,55] [32] 0 1 (by decide)) u56 56),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1460 u76 76) u90 90),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨bk109.1.2.2.1.2,(zp false [3,17] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3077,(zp false [17,53,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z997,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),Z997,Z997⟩,⟨(R u16 Z1637 16),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3326,(R (zp false [20,39,53] [] 0 0 (by decide)) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 3 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z1168,(R (R (R (zp true [11,26,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1168,Z1168⟩,⟨Z1955,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),Z1955,Z1955⟩,⟨(R Z2760 u56 56),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z345,(zb 62 5 (by decide)),Z345,Z345⟩,⟨Z1320,(zp true [14,21,38] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2175,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2175,Z2175⟩,⟨Z2891,(R (zp false [17,20,27] [] 0 0 (by decide)) u85 85),Z2891,Z2891⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [26,37] [32] 0 1 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R Z1517 u85 85) u94 94),(zp true [19,22,31] [] 0 0 (by decide)),(R (R Z1517 u85 85) u94 94),(R (R Z1517 u85 85) u94 94)⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3176,(zp false [18,27,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z1019,(R (R (R (zp true [11,14,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1019,Z1019⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3493,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 10 (by decide)),(R (zp false [30,39,51] [] 0 0 (by decide)) u95 95),bk65.2.1.2.1.2.2⟩,⟨(R u8 Z1209 8),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u70 Z1989 70),(zp true [26,35,47] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2809 u56 56),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (R (zp true [11,38] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1369,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1369,Z1369⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2959,(zp false [17,24,27] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z921,(zp true [31,47] [16] 1 0 (by decide)),Z921,Z921⟩,⟨Z1573,(zp true [19,31,35] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨Z2435,(R (R (zp false [20,30] [40] 1 0 (by decide)) u85 85) u95 95),Z2435,Z2435⟩,⟨Z3242,(R (zp false [20,23,27] [] 0 0 (by decide)) u85 85),Z3242,Z3242⟩⟩,⟨⟨Z1035,(R (R (R (zp true [11,19,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1035,Z1035⟩,⟨Z1779,(zp true [22,26,31] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3546,(zp false [23,51,53] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(zb 53 4 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1250 u72 72),(R (R (R (zp true [11,37,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2049,(R (zp true [28,41,55] [] 0 0 (by decide)) u56 56),Z2049,Z2049⟩,⟨Z2831,(zp false [9,17,27] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,47] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1414,(zp true [14,31,35] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z979,(zp true [37,62] [32] 0 1 (by decide)),Z979,Z979⟩,⟨Z1589,(R (zp true [19,37,55] [] 0 0 (by decide)) u56 56),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3283,(R (R (R (zp false [20,29,30] [] 0 0 (by decide)) u85 85) u94 94) u95 95),Z3283,Z3283⟩⟩,⟨⟨Z1100,(R (R (zp true [11,21,62] [] 0 0 (by decide)) u12 12) u76 76),Z1100,Z1100⟩,⟨Z1856,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1856,Z1856⟩,⟨Z2666,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2666,Z2666⟩,⟨Z3585,(zp false [24,39,51] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 29 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.2⟩,⟨Z1110,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u12 12) u76 76),Z1110,Z1110⟩,⟨Z1866,(zp true [22,47,62] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2676 u124 124),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(zb 54 3 (by decide)),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1255,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u12 12) u76 76),Z1255,Z1255⟩,⟨(R u8 Z2058 8),(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2837,(R (R (zp false [9,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z2837,Z2837⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [19,35] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1422,(R (zp true [14,31,55] [] 0 0 (by decide)) u56 56),Z1422,Z1422⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z985,(zp true [41,62] [32] 0 1 (by decide)),Z985,Z985⟩,⟨Z1594,(R (zp true [19,38,55] [] 0 0 (by decide)) u56 56),Z1594,Z1594⟩,⟨bk113.1.1.2.2.1,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R (zp false [20,29,54] [] 0 0 (by decide)) u85 85) u94 94),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 35 3 (by decide)),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.1.2.2.1.1⟩,⟨Z1157,(R (R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u12 12) u76 76) u90 90) u126 126),Z1157,Z1157⟩,⟨Z1887,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),Z1887,Z1887⟩,⟨(R Z2731 u85 85),(zp false [3,51,63] [] 0 0 (by decide)),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z300,(zb 61 0 (by decide)),Z300,Z300⟩,⟨Z1309,(R (R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u12 12) u76 76) u124 124) u126 126),Z1309,Z1309⟩,⟨(R Z2098 u72 72),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2880,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(zp true [14,41,62] [] 0 0 (by decide)),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨bk109.1.2.2.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [18,20,29] [] 0 0 (by decide)) u85 85) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1002,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u12 12) u76 76),Z1002,Z1002⟩,⟨Z1643,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1643,Z1643⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3399,(R (zp false [20,53,57] [] 0 0 (by decide)) u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 42 3 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R (R Z1195 u85 85) u95 95),(R (R (zp true [11,28,38] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R Z1969 u6 6),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2776,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),Z2776,Z2776⟩⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [11,21] [32] 0 1 (by decide)) u12 12) u76 76),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1325,(zp true [14,22,31] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2202,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z2202,Z2202⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,20,53] [] 0 0 (by decide)) u85 85),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1526,(R (zp true [19,22,55] [] 0 0 (by decide)) u56 56),Z1526,Z1526⟩,⟨bk109.2.1.2.2.1,(R (zp false [18,20] [40] 1 0 (by decide)) u85 85),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3183,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3183,Z3183⟩⟩,⟨⟨Z1024,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u12 12) u76 76),Z1024,Z1024⟩,⟨Z1742,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨Z2575,(R (zp false [3,20,23] [] 0 0 (by decide)) u85 85),Z2575,Z2575⟩,⟨Z3501,(R (zp false [23,30,39] [] 0 0 (by decide)) u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 4 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R Z1223 u56 56),(R (R (zp true [11,35,37] [] 0 0 (by decide)) u12 12) u76 76),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2018,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2018,Z2018⟩,⟨Z2816,(R (zp false [6,30,33] [] 0 0 (by decide)) u95 95),Z2816,Z2816⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [11,47] [32] 0 1 (by decide)) u12 12) u76 76),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1388,(zp true [14,26,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [37,47,55] [] 0 0 (by decide)) u56 56),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2971,(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),Z2971,Z2971⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1578,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,⟨(R Z2483 u80 80),(R (zp false [20,54] [40] 1 0 (by decide)) u85 85),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3263 u95 95),(R (zp false [20,23,51] [] 0 0 (by decide)) u85 85),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z1041,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u12 12) u76 76),Z1041,Z1041⟩,⟨bk107.1.1.2.1.2.2,(zp true [22,31,35] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2636,(zp false [3,24,39] [] 0 0 (by decide)),Z2636,Z2636⟩,⟨Z3559,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 30 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.1⟩,⟨(R u70 Z1137 70),(R (R (R (zp true [11,22,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1874,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1874,Z1874⟩,⟨(R Z2680 u124 124),(R (zp false [3,30,51] [] 0 0 (by decide)) u95 95),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 56 0 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1276,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u12 12) u76 76),Z1276,Z1276⟩,⟨(R u8 Z2067 8),(zp true [31,35,38] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2868,(zp false [9,24,27] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [19,47] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1431,(R (zp true [14,35,55] [] 0 0 (by decide)) u56 56),Z1431,Z1431⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3065,(zp false [17,39,53] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z990,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z990,Z990⟩,⟨(R u16 Z1628 16),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [53,63] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (zp false [20,30,51] [] 0 0 (by decide)) u85 85) u95 95),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 38 0 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),(R u65 Z34 65)⟩,⟨Z1161,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u12 12) u76 76),Z1161,Z1161⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u90 90),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2751,(zp false [3,57,63] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨(R u8 Z310 8),(zb 61 4 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1313,(zp true [14,19,28] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [31,47,55] [] 0 0 (by decide)) u56 56),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2884,(R (zp false [17,18,20] [] 0 0 (by decide)) u85 85),Z2884,Z2884⟩⟩,⟨⟨Z750,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),Z750,Z750⟩,⟨Z1471,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1471,Z1471⟩,⟨bk109.2.1.2.1.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [18,23,30] [] 0 0 (by decide)) u95 95),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1006,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u12 12) u76 76),Z1006,Z1006⟩,⟨Z1669,(zp true [21,26,37] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3462,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 2 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨(R Z1199 u95 95),(R (R (R (zp true [11,28,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1979 70),(zp true [26,28,31] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2784 u126 126),(R (zp false [6,27,30] [] 0 0 (by decide)) u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u8 Z360 8),(R (R (zp true [11,26] [16] 1 0 (by decide)) u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1330,(R (zp true [14,22,55] [] 0 0 (by decide)) u56 56),Z1330,Z1330⟩,⟨bk43.1.2.2.2.1.2,(zp true [35,38,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z894,(R (zp true [28,55] [32] 0 1 (by decide)) u56 56),Z894,Z894⟩,⟨Z1534,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1534,Z1534⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [18,51] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3229,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3229,Z3229⟩⟩,⟨⟨Z1028,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u12 12) u76 76),Z1028,Z1028⟩,⟨Z1756,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,20,39] [] 0 0 (by decide)) u85 85),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3517,(zp false [23,33,39] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,(zb 51 2 (by decide)),(zp false [33,54,63] [] 0 0 (by decide)),Z139⟩,⟨Z1234,(R (R (R (zp true [11,35,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1234,Z1234⟩,⟨Z2038,(R (zp true [28,31,55] [] 0 0 (by decide)) u56 56),Z2038,Z2038⟩,⟨Z2820,(zp false [6,39,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z455,(R (R (R (zp true [11,59] [16] 1 0 (by decide)) u12 12) u76 76) u124 124),Z455,Z455⟩,⟨Z1395,(zp true [14,28,37] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [17,27,53] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z957,(zp true [35,62] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1582,(zp true [19,35,38] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3268,(R (R (zp false [20,24,29] [] 0 0 (by decide)) u85 85) u94 94),Z3268,Z3268⟩⟩,⟨⟨Z1065,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u12 12) u76 76),Z1065,Z1065⟩,⟨bk107.1.1.2.2.2.1,(zp true [22,31,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2651 u56 56),(zp false [3,27,39] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3570,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 11 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),bk65.1.1.1.2.2.1⟩,⟨Z1149,(R (R (R (zp true [11,25,31] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1149,Z1149⟩,⟨Z1879,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1879,Z1879⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 59 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1296,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u12 12) u76 76),Z1296,Z1296⟩,⟨Z2080,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z2080,Z2080⟩,⟨Z2872,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1438 u12 12),(R (zp true [14,37,55] [] 0 0 (by decide)) u56 56),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u124 124),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3074,(zp false [17,51,57] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z994,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u124 124),Z994,Z994⟩,⟨(R u16 Z1633 16),(R (zp true [19,55,62] [] 0 0 (by decide)) u56 56),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3322,(R (zp false [20,33,53] [] 0 0 (by decide)) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z1165,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u12 12) u76 76),Z1165,Z1165⟩,⟨Z1939,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1939,Z1939⟩,⟨(R Z2757 u56 56),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z342,(zb 62 2 (by decide)),Z342,Z342⟩,⟨Z1317,(zp true [14,19,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2888,(zp false [17,18,53] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R Z776 u95 95),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R (R Z1514 u85 85) u94 94) u95 95),(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),(R (R (R Z1514 u85 85) u94 94) u95 95),(R (R (R Z1514 u85 85) u94 94) u95 95)⟩,⟨bk45.2.2.1.1.1,(R (zp false [17,20] [40] 1 0 (by decide)) u85 85),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3169,(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1016,(R (R (zp true [11,14,38] [] 0 0 (by decide)) u12 12) u76 76),Z1016,Z1016⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3488,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 1 (by decide)),(R (zp false [30,33,39] [] 0 0 (by decide)) u95 95),bk1.2.1.2.1.1⟩,⟨(R u8 Z1204 8),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1986,(zp true [26,31,47] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2802,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2802,Z2802⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R (zp true [11,31] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1362,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.1,(zp true [35,47,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2950,(zp false [17,23,51] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨Z906,(zp true [31,37] [32] 0 1 (by decide)),Z906,Z906⟩,⟨(R Z1543 u14 14),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [20,27] [40] 1 0 (by decide)) u85 85),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3237,(zp false [18,51,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1032,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u12 12) u76 76),Z1032,Z1032⟩,⟨Z1772,(R (zp true [21,55,62] [] 0 0 (by decide)) u56 56),Z1772,Z1772⟩,⟨bk113.2.1.2.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3524,(zp false [23,39,51] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 53 0 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),(R u8 Z160 8)⟩,⟨Z1242,(R (R (zp true [11,37,38] [] 0 0 (by decide)) u12 12) u76 76),Z1242,Z1242⟩,⟨Z2046,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z2046,Z2046⟩,⟨Z2827,(zp false [6,57,63] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R (zp true [11,62] [16] 1 0 (by decide)) u12 12) u76 76),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1409 u95 95),(R (zp true [14,28,55] [] 0 0 (by decide)) u56 56),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2242,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z2242,Z2242⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z962,(R (zp true [37,55] [32] 0 1 (by decide)) u56 56),Z962,Z962⟩,⟨Z1586,(zp true [19,35,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3276,(R (zp false [20,27,51] [] 0 0 (by decide)) u85 85),Z3276,Z3276⟩⟩,⟨⟨Z1096,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1096,Z1096⟩,⟨Z1849,(zp true [22,31,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2660,(zp false [3,27,57] [] 0 0 (by decide)),Z2660,Z2660⟩,⟨Z3578,(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 4 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1153,(R (R (R (zp true [11,25,41] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1153,Z1153⟩,⟨Z1883,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1883,Z1883⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 59 3 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1304 u90 90),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z2087,Z2087⟩,⟨Z2876,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2876,Z2876⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [14,38,62] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,20] [40] 1 0 (by decide)) u85 85),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3078,(zp false [17,53,63] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z998,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z998,Z998⟩,⟨Z1638,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1638,Z1638⟩,⟨bk49.1.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3328,(R (zp false [20,39,63] [] 0 0 (by decide)) u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 41 4 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1180,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u12 12) u76 76),Z1180,Z1180⟩,⟨Z1964,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),Z1964,Z1964⟩,⟨Z2763,(R (R (zp false [6,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z2763,Z2763⟩⟩,⟨⟨Z346,(R (R (zp true [11,14] [16] 1 0 (by decide)) u12 12) u76 76),Z346,Z346⟩,⟨Z1321,(R (zp true [14,21,55] [] 0 0 (by decide)) u56 56),Z1321,Z1321⟩,⟨Z2176,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨Z2892,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [26,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1518 u85 85) u95 95),(zp true [19,22,35] [] 0 0 (by decide)),(R (R Z1518 u85 85) u95 95),(R (R Z1518 u85 85) u95 95)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3179,(zp false [18,27,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z1020,(R (R (R (zp true [11,14,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),Z1020,Z1020⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,35,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3495,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 47 5 (by decide)),(R (zp false [30,39,53] [] 0 0 (by decide)) u95 95),bk65.2.1.1.2.2.2⟩,⟨Z1212,(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u12 12) u56 56) u76 76),Z1212,Z1212⟩,⟨Z1990,(zp true [26,41,47] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R Z2810 u56 56),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (R (zp true [11,41] [32] 0 1 (by decide)) u12 12) u76 76),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1371,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2962,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2962,Z2962⟩⟩,⟨⟨Z922,(zp true [31,47] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1574,(zp true [19,31,37] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u16 Z2455 16),(R (zp false [20,33] [40] 1 0 (by decide)) u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3258,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u85 85) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z1037,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u12 12) u76 76) u126 126),Z1037,Z1037⟩,⟨Z1780,(zp true [22,26,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3547,(zp false [23,51,57] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 53 5 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1251 u72 72),(R (R (R (zp true [11,37,59] [] 0 0 (by decide)) u12 12) u76 76) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2050,(R (zp true [28,47,55] [] 0 0 (by decide)) u56 56),Z2050,Z2050⟩,⟨Z2833,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z503 78),(zp true [14,47] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1415,(zp true [14,31,37] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z980,(zp true [41,47] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1590,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1590,Z1590⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3298,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u85 85) u94 94),Z3298,Z3298⟩⟩,⟨⟨Z1102,(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u12 12) u76 76) u90 90),Z1102,Z1102⟩,⟨Z1857,(zp true [22,38,62] [] 0 0 (by decide)),Z1857,Z1857⟩,⟨Z2667,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2667,Z2667⟩,⟨Z3589,(zp false [24,53,57] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

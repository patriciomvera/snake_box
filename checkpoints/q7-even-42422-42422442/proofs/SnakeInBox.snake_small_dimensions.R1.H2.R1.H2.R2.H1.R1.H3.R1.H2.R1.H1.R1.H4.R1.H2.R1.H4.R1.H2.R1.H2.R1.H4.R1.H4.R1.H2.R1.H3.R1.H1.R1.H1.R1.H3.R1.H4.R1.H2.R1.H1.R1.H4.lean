import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s29261 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033720928) (lf 90119) (lf 90119)) (node (lf 1974445) (lf 9371954882630858309662) (lf 1974445) (lf 1974445)) (node (lf 1080987069898670280) (lf 6936615359831718608908) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175177937) (lf 127554355527716) (lf 16175177937) (lf 16175177937))) (node (node (lf 13624270987) (lf 1008916280780783688) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 9371873840927309676616) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 8781713105571002810380) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121530463204868280) (lf 9002947954557074407474) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269899) (lf 113261777895476) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 127558315409512) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 9002866873271107174420) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 129757942218856) (lf 3473693) (lf 3473693))) (node (node (lf 12416524455) (lf 1008900880973791260) (lf 12416524455) (lf 12416524455)) (node (lf 119311039013061) (lf 16376389748) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960491) (lf 12751994942) (lf 7449960491) (lf 7449960491)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 109964249595932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538661834789) (lf 8264952087519248678956) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 1071944681640542220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676557187076642734132) (lf 7231979452087373643814) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671480967) (lf 10603446300) (lf 10671480967) (lf 10671480967)) (node (lf 1116998273120764072) (lf 1004403881100640264) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 794717) (lf 7674611224670521081870) (lf 794717) (lf 794717)) (node (lf 68727329366077) (lf 8560226100085774745656) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191075032088930599054) (lf 116561655005256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047702584) (lf 14966620196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 846766900637040676) (lf 16443580645) (lf 16443580645)) (lf 3326251)) (node (node (lf 15772000427) (lf 1135012667535654940) (lf 15772000427) (lf 15772000427)) (node (lf 7315480645) (lf 846764700003172360) (lf 7315480645) (lf 7315480645)) (node (lf 8389500973) (lf 15973220462) (lf 8389500973) (lf 8389500973)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 954870333990141982) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 7822284277342989189172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023641) (lf 6789167508031340363788) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618513076) (lf 8560118005998136262698) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14027071629) (lf 105563719991326) (lf 14027071629) (lf 14027071629)) (node (lf 16845791403) (lf 1004407179904008204) (lf 16845791403) (lf 16845791403)) (node (lf 778271) (lf 129751902421006) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 8707800054874742849596) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 139652204838996) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 950367285460631602) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 1098969579281874982) (lf 16577847527) (lf 16577847527)) (lf 3506497)) (node (node (lf 15906218155) (lf 1144030862041055260) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644900102929432590) (lf 6789149491433807593480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735143) (lf 93469494558756) (lf 8523735143) (lf 8523735143)) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 900825489529700416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460773) (lf 8855365002464456196160) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967257) (lf 8707709956493916209164) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 114360618450986) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558232961156) (lf 131952670539816) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570810909) (lf 950350790772703252) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976446263456) (lf 9002749779680795328532) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3514795) (lf 8560226106682844512324) (lf 3514795) (lf 3514795))) (node (node (lf 126455112851618) (lf 954849988058529820) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893181639) (lf 14966816828) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 1098976176351641650) (lf 136904835915977) (lf 136904835915977)) (lf 3359055)) (node (node (lf 4228210727) (lf 7084360459103108497438) (lf 4228210727) (lf 4228210727)) (node (lf 62127843434569) (lf 7674692286165279014920) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 8560136017098110894116) (lf 62129856946281) (lf 62129856946281)) (lf 1597468)))) (node (node (node (node (lf 1204357) (lf 16107724912) (lf 1204357) (lf 1204357)) (node (lf 1974465) (lf 7600923341861002149928) (lf 1974465) (lf 1974465)) (node (lf 1990867) (lf 81373255860236) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 134151425392676) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 1008922877850550356) (lf 1155085) (lf 1155085)) (node (lf 4362543145) (lf 9298239987019668127816) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 7010429358823966933006) (lf 1810587) (lf 1810587)) (node (lf 8523833451) (lf 7010609525898806263864) (lf 8523833451) (lf 8523833451))) (node (node (lf 10478164998020038606860) (lf 136351522422836) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823350956063) (lf 1004393987374891044) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 9002947938064399990804) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 130857722298476) (lf 3408159) (lf 3408159))) (node (node (lf 12416524453) (lf 927840484519739420) (lf 12416524453) (lf 12416524453)) (node (lf 119310502109321) (lf 7674476113383164837896) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 13154648132) (lf 15906726059) (lf 15906726059)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 123156241842204) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 9150485875051465343020) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 6272631652368769122316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 8707745999584586399782) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9597722761) (lf 12885426204) (lf 9597722761) (lf 9597722761)) (node (lf 1116998273120764072) (lf 1004380791624548364) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389369941) (lf 101164599672846) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 127555697705016) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8191210140077751713934) (lf 138551887888456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223011896) (lf 1044957720237375526) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676933) (lf 1062939682751217700) (lf 15906676933) (lf 15906676933)) (lf 3506485)) (node (node (lf 24741897609229) (lf 1080973869248479260) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315431437) (lf 10738532360) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091565) (lf 6936723459416915230756) (lf 139104396091565) (lf 139104396091565)) (lf 3178869))) (node (node (node (lf 13221798021) (lf 1144021518340046878) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740181) (lf 9371810779537410097204) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728663) (lf 8707628891700623392780) (lf 1728663) (lf 1728663)) (node (lf 9298276040562678857908) (lf 7674692304856976687146) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1712289) (lf 123155906297886) (lf 1712289) (lf 1712289)) (node (lf 1126004373065121946) (lf 1062965519932293132) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1826975) (lf 765699907515662356) (lf 1826975) (lf 1826975)) (node (lf 14093884494345342271550) (lf 8781695117560772362300) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88255274378863047984037892) (lf 139653010145376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 950362887816708152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 846770199171924010) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 130303739125901) (lf 1144037459110920220) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967695) (lf 8707610875103090622472) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 8707664933691781955620) (lf 140203907735783) (lf 140203907735783)) (lf 3416479))) (node (node (node (lf 11342520453) (lf 954870336271843392) (lf 11342520453) (lf 11342520453)) (node (lf 9002857885867424759956) (lf 9150539929242110165056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885013) (lf 104463000387596) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543862660726840) (lf 129753781469226) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 253975) (lf 98967589650476) (lf 253975) (lf 253975)) (node (lf 12953559221) (lf 1098994317488193556) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 7674647256766074994708) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 127556503011396) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 1134993975837704220) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 1062965523690389572) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899561) (lf 1044936279357980728) (lf 136904835899561) (lf 136904835899561)) (lf 3490127)) (node (node (lf 7449600043) (lf 7379562407478526738462) (lf 7449600043) (lf 7449600043)) (node (lf 7584096337) (lf 8707718961494147710984) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510992464) (lf 8560145024297365651492) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (node (lf 12148170899) (lf 9298023796645367906344) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 801728703997820940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415221) (lf 7010591501604692099110) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11610988677) (lf 1080987068958376032) (lf 11610988677) (lf 11610988677)) (node (lf 66524816023605) (lf 9298239990318203011150) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056403) (lf 846764700405825550) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 103366441533496) (lf 2072827) (lf 2072827))) (node (node (lf 10551960965571011592206) (lf 113262583201856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 950373881590972452) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 9003074038853966594068) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 128104447385737) (lf 1135006070465789980) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 720654014831771656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 13959954512) (lf 16846250155) (lf 16846250155)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 136352529055772) (lf 4630618117) (lf 4630618117)) (node (lf 64325524332597) (lf 9150539918246993887276) (lf 64325524332597) (lf 64325524332597)) (node (lf 778263) (lf 7674584201973245181964) (lf 778263) (lf 778263)) (node (lf 139104933028021) (lf 8781695105466144456742) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171593) (lf 15033171996) (lf 1171593) (lf 1171593)) (node (lf 12685041835) (lf 950349690724188172) (lf 12685041835) (lf 12685041835)) (node (lf 8389369885) (lf 8781505941087655018510) (lf 8389369885) (lf 8389369885)) (node (lf 139104664395965) (lf 134152767569976) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15101075617) (lf 131955220676686) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389089) (lf 14966636582) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369543845) (lf 765703206855852070) (lf 15369543845) (lf 15369543845)) (lf 3506487)) (node (node (lf 59926403964941) (lf 1008919572671741980) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285802479628) (lf 6936714436824497684488) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1080994218402152620) (lf 8707610890496253411364) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 1080971124496269356) (lf 9597689991) (lf 9597689991)) (node (lf 134702322573477) (lf 8855392017465150701620) (lf 134702322573477) (lf 134702322573477)) (node (lf 1630359) (lf 7231952416195958210572) (lf 1630359) (lf 1630359)) (node (lf 1040503) (lf 104465013653546) (lf 1040503) (lf 1040503))) (node (node (lf 12013723795) (lf 139648580960286) (lf 12013723795) (lf 12013723795)) (node (lf 35738221977645) (lf 1098994316951322636) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585320401457348696) (lf 1044923084413141012) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555359906676926) (lf 130854501072956) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99517145063557) (lf 138555109113976) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182341) (lf 1098994319904112696) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642281) (lf 1062942981286101034) (lf 66528037642281) (lf 66528037642281)) (lf 3424585)) (node (node (lf 12684992653) (lf 1135043453861691420) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125297806) (lf 7674611221371986198536) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 7010591500505180471332) (lf 140203773452495) (lf 140203773452495)) (lf 3359103))) (node (node (node (lf 1006739467) (lf 1116998268757737507) (lf 1006739467) (lf 1006739467)) (node (lf 4228325427) (lf 9150593972437638709312) (lf 4228325427) (lf 4228325427)) (node (lf 761931) (lf 107761535320076) (lf 761931) (lf 761931)) (node (lf 136905641238713) (lf 8707691962986127622194) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 122606687879206) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 8560117993903508357140) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 134153572876356) (lf 3244301) (lf 3244301))) (node (node (lf 31338833174537) (lf 900812289282998300) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 15570985064) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835670185) (lf 882808891795603516) (lf 136904835670185) (lf 136904835670185)) (lf 3473749)) (node (node (lf 7449403407) (lf 8855301933377975222302) (lf 7449403407) (lf 7449403407)) (node (lf 14027448521) (lf 8707908112678497615880) (lf 14027448521) (lf 14027448521)) (node (lf 1657386792527921232) (lf 8560172045895129923620) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 12886237248)))) (node (node (node (node (lf 1335435) (lf 107212987154460) (lf 1335435) (lf 1335435)) (node (lf 33538930286643) (lf 9150593959243499175976) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206597) (lf 882793497290637324) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 7010609516003201613862) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301854223) (lf 1117024662070427760) (lf 5301854223) (lf 5301854223)) (node (lf 136902151184565) (lf 9298276037806919712880) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056347) (lf 8560027918612425900046) (lf 2056347) (lf 2056347)) (node (lf 2056435) (lf 104465953177656) (lf 2056435) (lf 2056435))) (node (node (lf 86441664369572064459407374) (lf 136352327729216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 1062972118612672548) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 747687708834709540) (lf 7852564549) (lf 7852564549)) (lf 3260709)) (node (node (lf 8560118005452542083208) (lf 954868679756480540) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 647243) (lf 747685508200841224) (lf 647243) (lf 647243)) (node (lf 68727060930661) (lf 15570567272) (lf 68727060930661) (lf 68727060930661)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 878307491057238046) (lf 10000343173) (lf 10000343173)) (node (lf 33538661720085) (lf 9150666019036560490540) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038938879508502) (lf 6936723446222775697420) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 129753513033766) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1712271) (lf 17046683676) (lf 1712271) (lf 1712271)) (node (lf 12819259563) (lf 950357387305697292) (lf 12819259563) (lf 12819259563)) (node (lf 138553499295956) (lf 114358739402766) (lf 138553499295956) (lf 138553499295956)) (node (lf 1139548161054572732) (lf 8560172059089269456956) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 417827) (lf 123159530176596) (lf 417827) (lf 417827)) (node (lf 12953526433) (lf 1071979318270083114) (lf 12953526433) (lf 12953526433)) (node (lf 16040927463) (lf 936839992696242214) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 59927477723149) (lf 1144027563506122780) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028331806735) (lf 8707601867903835865096) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 6936741473815424745508) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 1116999922052169780) (lf 13356032135) (lf 13356032135)) (node (lf 134702859493557) (lf 8855337980866691924032) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288981) (lf 7010609501709550452748) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 107763548586026) (lf 17114783987) (lf 17114783987))) (node (node (lf 10182981059645083369476) (lf 109962437656616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311917) (lf 1004393985898496014) (lf 68723839311917) (lf 68723839311917)) (node (lf 1013431976714764496) (lf 6789140490831622602772) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227907) (lf 114361960628286) (lf 3227907) (lf 3227907))) (node (node (lf 8412526037914533249156) (lf 810734797835190300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 1062972120223285308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751456828358694338600) (lf 846774597218435122) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391821)) (node (node (lf 130304812884133) (lf 8264898036627138740254) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465225) (lf 8560117987306438590472) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374734) (lf 101166076067876) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3473791))) (node (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544570687526) (lf 9372081002112122585152) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 679963) (lf 114358605185036) (lf 679963) (lf 679963)) (node (lf 1121531563521933496) (lf 8560136024794692288562) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671579283) (lf 138550008840236) (lf 10671579283) (lf 10671579283)) (node (lf 139100905971885) (lf 116011094507580) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892515) (lf 7674692292762348781588) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 8781713142954398154832) (lf 3293461) (lf 3293461))) (node (node (lf 57728185999397) (lf 1134999473395925020) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 15839420524) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150634525732254580904) (lf 1071960076145508412) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490135)) (node (node (lf 1417385) (lf 9298059819944828796958) (lf 1417385) (lf 1417385)) (node (lf 132506252353737) (lf 129751499767816) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 8781587017975575740452) (lf 132507192074449) (lf 132507192074449)) (lf 13825761358))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1581225) (lf 9150666011339979096094) (lf 1581225) (lf 1581225)) (node (lf 696403) (lf 8559928838321111941132) (lf 696403) (lf 696403)) (node (lf 16175145169) (lf 8781713118765142343716) (lf 16175145169) (lf 16175145169))) (node (node (lf 11476885643) (lf 1080973874818842696) (lf 11476885643) (lf 11476885643)) (node (lf 4362543157) (lf 8265096218100487585864) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 129751768203276) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 8781713126461723738162) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 116560312827956) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523358271) (lf 129756533358700) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 104463537258516) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 130857453863016) (lf 3490077) (lf 3490077))) (node (node (lf 11342766217) (lf 1080958476085461020) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035269) (lf 720652915320127496) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 936856485370658884) (lf 16040960235) (lf 16040960235)) (lf 3440993))) (node (node (node (lf 1089541) (lf 113260637044764) (lf 1089541) (lf 1089541)) (node (lf 33538661834773) (lf 9150395803058917769260) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 1098966279404814348) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028083) (lf 8560145025396877279270) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 11274616860) (lf 13892706439) (lf 13892706439)) (node (lf 136352328261812) (lf 1044957718224109576) (lf 136352328261812) (lf 136352328261812)) (node (lf 8389402717) (lf 8560054940210190172174) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 8707800052675719594040) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843104918) (lf 123158724870216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047702584) (lf 1004403883113906214) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 882795697656070180) (lf 15638241477) (lf 15638241477)) (lf 3457327)) (node (node (lf 1053936882281627786) (lf 1144019866924613660) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7315529797) (lf 936836692550746120) (lf 7315529797) (lf 7315529797)) (node (lf 139104396091627) (lf 16375873652) (lf 139104396091627) (lf 139104396091627)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1080971123556745246) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593222676) (lf 8265006135112823734324) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777815) (lf 6936741460621285212172) (lf 1777815) (lf 1777815)) (node (lf 9298276040563618382004) (lf 8707691958588081111082) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1712269) (lf 109961766567966) (lf 1712269) (lf 1712269)) (node (lf 855787295240175770) (lf 950367282910494732) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843423) (lf 130851414065166) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 8781587031169715273788) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1062965522482430002) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 11141382182) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 103915460059301) (lf 1080987063388209180) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 6936723444023752441864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 6789203550022498926628) (lf 8523735119) (lf 8523735119)) (lf 3219847))) (node (node (node (lf 11342520455) (lf 900827140743299136) (lf 11342520455) (lf 11342520455)) (node (lf 134702322458773) (lf 9150512907644345892928) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901705) (lf 8781496932788888633356) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164312) (lf 8707908131370195288106) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 116560313360530) (lf 136350717116456) (lf 116560313360530) (lf 116560313360530)) (node (lf 68723570745373) (lf 950360686377500692) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 90169885884436) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 8707800059272789360708) (lf 3178761) (lf 3178761))) (node (node (lf 1035920284480454790) (lf 1008893184392282140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503794375) (lf 1071979319612260414) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 11946688562) (lf 136904835915945) (lf 136904835915945)) (lf 3408207)) (node (node (lf 2886000655) (lf 7822230222052832739358) (lf 2886000655) (lf 2886000655)) (node (lf 62128917192783) (lf 8560136001704948105224) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 8707709969688055742500) (lf 62129856946257) (lf 62129856946257)) (lf 10940039198)))) (node (node (node (node (lf 1335429) (lf 16644333688) (lf 1335429) (lf 1335429)) (node (lf 131954281644200) (lf 8265006128515753967656) (lf 131954281644200) (lf 131954281644200)) (node (lf 1728659) (lf 738678309214519308) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 8560054953404329705510) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020136461) (lf 1117009268907638868) (lf 3020136461) (lf 3020136461)) (node (lf 8120705081) (lf 9298276015816687157320) (lf 8120705081) (lf 8120705081)) (node (lf 2056415) (lf 8707529813608332689422) (lf 2056415) (lf 2056415)) (node (lf 17114833147) (lf 8560136028093227171896) (lf 17114833147) (lf 17114833147))) (node (node (lf 85837127663780156267462668) (lf 138550545711156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516127) (lf 1004403882979688484) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 114359142055956) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 134156257230956) (lf 3440927) (lf 3440927))) (node (node (lf 11342749833) (lf 1008905279020367900) (lf 11342749833) (lf 11342749833)) (node (lf 128106595131529) (lf 8559919828922833928200) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 1044949473497514064) (lf 16846282987) (lf 16846282987)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 123158389325852) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 8855364991469339918380) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 6789140486433576091660) (lf 729159) (lf 729159)) (node (lf 139104664576181) (lf 8560226090190170095654) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10805698701) (lf 13422362652) (lf 10805698701) (lf 10805698701)) (node (lf 12819341491) (lf 950340894631034892) (lf 12819341491) (lf 12819341491)) (node (lf 6241820701) (lf 7231970431693979353102) (lf 6241820701) (lf 6241820701)) (node (lf 14020088509751603462204) (lf 8781713129760258621496) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12953329823) (lf 139651399532616) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421881) (lf 1062965521677123622) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676901) (lf 1071946882005975076) (lf 15906676901) (lf 15906676901)) (lf 3522869)) (node (node (lf 59926403964965) (lf 1117002666804314140) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802479684) (lf 6125057697579801018376) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 139104127590573) (lf 7010510435711887654948) (lf 139104127590573) (lf 139104127590573)) (lf 3195253))) (node (node (node (lf 1105927) (lf 810740302842593320) (lf 1105927) (lf 1105927)) (node (lf 134702591025331) (lf 9150485879449511854132) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827015) (lf 93467883945996) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 8707709972986590625834) (lf 2023543) (lf 2023543))) (node (node (lf 936836692953890952) (lf 131951999451166) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1126003272882405530) (lf 1062972117002059788) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1843297) (lf 801728704534691860) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 127555966140476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414891845003001860) (lf 136355548954736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 950367285863284792) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 882798996190953514) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661)) (node (node (lf 12684992677) (lf 1117024657037197340) (lf 12684992677) (lf 12684992677)) (node (lf 131405532717199) (lf 8781397851398063046664) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 9002812838871671652388) (lf 132507192058063) (lf 132507192058063)) (lf 3441021))) (node (node (node (lf 13490004101) (lf 1008911880586788928) (lf 13490004101) (lf 13490004101)) (node (lf 9002839869819446395028) (lf 9298113881832055013440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 7674728317161321299980) (lf 15101272265) (lf 15101272265)) (node (lf 13872496542763149099064) (lf 130853293113386) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671546515) (lf 105564659515436) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 14161182740) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 97866467393556) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8781713136357328388164) (lf 3326217) (lf 3326217))) (node (node (lf 31338833174565) (lf 1144001175226662940) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 1098994320709419076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 1062950677867495480) (lf 136905372803273) (lf 136905372803273)) (lf 3375445)) (node (node (lf 7449436175) (lf 7600923336363444011038) (lf 7449436175) (lf 7449436175)) (node (lf 62128917192777) (lf 8707745983091911983112) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171752) (lf 8707718976887310499876) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 11544059948)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (node (lf 16308936883) (lf 9298059825442386935848) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 828750301762093068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867109) (lf 8560118003799113007142) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 94567463469188) (lf 1117015865977405536) (lf 94567463469188) (lf 94567463469188)) (node (lf 66524279119913) (lf 9372081009808703979598) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728667) (lf 936836692953399310) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 7674701319752812838968) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777399830) (lf 116561118134336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 1004417077119418404) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 129752305074196) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 12416524425) (lf 1144013269854748700) (lf 12416524425) (lf 12416524425)) (node (lf 8560262138234951729288) (lf 8707502788712033533960) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 1062977066146562152) (lf 15772246187) (lf 15772246187)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 138549404860444) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 8855446056262632734764) (lf 31339638464533) (lf 31339638464533)) (node (lf 974919) (lf 8560027917512914272268) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 127554489745446) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14026924169) (lf 16107044892) (lf 14026924169) (lf 14026924169)) (node (lf 12685041819) (lf 1004392886252634124) (lf 12685041819) (lf 12685041819)) (node (lf 15101305045) (lf 104463134605326) (lf 15101305045) (lf 15101305045)) (node (lf 139104127525053) (lf 8707718990081450033212) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123158188531870) (lf 136353267253326) (lf 123158188531870) (lf 123158188531870)) (node (lf 12953575585) (lf 1004403883382341674) (lf 12953575585) (lf 12953575585)) (node (lf 9003074085041038983332) (lf 801732003874881574) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244349)) (node (node (lf 33538124849165) (lf 1080977167783411740) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285399777292) (lf 7010501413119470108680) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1135039063399415980) (lf 8781397866791225835556) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3375481))) (node (node (node (lf 11208302727) (lf 954870335466537012) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 9150593965840568942644) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023575) (lf 7674674273965792755724) (lf 2023575) (lf 2023575)) (node (lf 16712130803) (lf 7674728333653995716650) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 94569274638376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738221977629) (lf 14966423564) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585320401457348688) (lf 1062937482922655764) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148553160883421374) (lf 134153036005436) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6641602578041397330052) (lf 139654620758136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276696404162) (lf 1004407183125233724) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129453998121) (lf 1098971778305130538) (lf 62129453998121) (lf 62129453998121)) (lf 3457353)) (node (node (lf 15906349229) (lf 1144050653250650140) (lf 15906349229) (lf 15906349229)) (node (lf 8781650092566125265038) (lf 8560054936911655288840) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 8560118002699601379364) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3383707))) (node (node (node (lf 2885787659) (lf 1116998271643877440) (lf 2885787659) (lf 2885787659)) (node (lf 3825623079) (lf 9298167925027583557696) (lf 3825623079) (lf 3825623079)) (node (lf 1007709) (lf 8560226075896518934540) (lf 1007709) (lf 1007709)) (node (lf 136905641107641) (lf 9002839868166017318962) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2080612379) (lf 123156845821996) (lf 2080612379) (lf 2080612379)) (node (lf 16980091053) (lf 122606956314666) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 8707691946493453205524) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 8707908152260916215888) (lf 3293453) (lf 3293453))) (node (node (lf 57728185999399) (lf 927833887449874460) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 15571083368) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 936852087324147772) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490133)) (node (node (lf 7449600015) (lf 9150449838557864919070) (lf 7449600015) (lf 7449600015)) (node (lf 132506252353743) (lf 8781695088973470040072) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 8707745998485074772004) (lf 132507192107241) (lf 132507192107241)) (lf 13087801408)))) (node (node (node (node (lf 1597579) (lf 107213658325020) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 9298239969427482083368) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 936836692819181580) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 7231970444888118886438) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961593097067773902854) (lf 1144046259834699888) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 136901614280873) (lf 9372081028500401651824) (lf 136901614280873) (lf 136901614280873)) (node (lf 9224371956932425629850) (lf 8707601871202370748430) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 7674728341350577111096) (lf 2056427) (lf 2056427))) (node (node (lf 105014166282391) (lf 138551351017536) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650863194270) (lf 1071972720797663268) (lf 139650863194270) (lf 139650863194270)) (node (lf 7852564517) (lf 765702107344224292) (lf 7852564517) (lf 7852564517)) (lf 3309861)) (node (node (lf 1400875) (lf 1008911876090232860) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 765699906710355976) (lf 15772278987) (lf 15772278987)) (node (lf 8389533805) (lf 1071986464424575084) (lf 8389533805) (lf 8389533805)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 900809546275553310) (lf 11074084997) (lf 11074084997)) (node (lf 64325524299813) (lf 9372026947921477763116) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777875) (lf 8560036924712169029644) (lf 1777875) (lf 1777875)) (node (lf 139104664461493) (lf 130853024677926) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805682313) (lf 92369580261406) (lf 10805682313) (lf 10805682313)) (node (lf 12819194011) (lf 950360685840629772) (lf 12819194011) (lf 12819194011)) (node (lf 794719) (lf 8707908115977032499214) (lf 794719) (lf 794719)) (node (lf 1139548160517701820) (lf 8707746011679214305340) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351843) (lf 131955623329876) (lf 1351843) (lf 1351843)) (node (lf 869299194305118368) (lf 14161362986) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577798375) (lf 1044926383753330726) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 11611234469) (lf 1008922871206674460) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465414) (lf 8781388844198808289288) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 7674611236765148987428) (lf 69826572574799) (lf 69826572574799)) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 1135014320561684532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 9150485886046581620800) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 7231970430594467725324) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 8560226092389193351210) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 113260972589096) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723839311901) (lf 1004407180038225934) (lf 68723839311901) (lf 68723839311901)) (node (lf 8302034753247350751392) (lf 6936714443421567451156) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 8781713133058793504830) (lf 3285391) (lf 3285391))) (node (node (lf 8412526040113556504708) (lf 864777994168942620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 1071979319478042684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487591464) (lf 936846589766008882) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440973)) (node (node (lf 130303739076749) (lf 9371702681051725103134) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 8707691939896383438856) (lf 6510223439) (lf 6510223439)) (node (lf 1144046262788341966) (lf 7010609514903689986084) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506559))) (node (node (node (lf 13624254603) (lf 1135014321366990912) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544570687510) (lf 8265069196502723313736) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007691) (lf 8707908114877520871436) (lf 1007691) (lf 1007691)) (node (lf 1121531563521802424) (lf 9002857882564526833714) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671579275) (lf 139649520484396) (lf 10671579275) (lf 10671579275)) (node (lf 1135012671898681516) (lf 122608164274236) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990891) (lf 8560136008302017871892) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 129756331606096) (lf 3375389) (lf 3375389))) (node (node (lf 57727112224777) (lf 1144006672784883740) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 15839518828) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579047833768) (lf 1098981673909780540) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391835)) (node (node (lf 16174653609) (lf 8265096195010743402526) (lf 16174653609) (lf 16174653609)) (node (lf 15101206729) (lf 130851011411976) (lf 15101206729) (lf 15101206729)) (node (lf 16175194345) (lf 114360215797796) (lf 16175194345) (lf 16175194345)) (lf 13826023502))))) (node (node (node (node (node (lf 1106053) (lf 16107044899) (lf 1106053) (lf 1106053)) (node (lf 16174817449) (lf 9298275992726942973982) (lf 16174817449) (lf 16174817449)) (node (lf 1745107) (lf 720657313635139596) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587536) (lf 129753378816036) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624500363) (lf 1135017070347386952) (lf 13624500363) (lf 13624500363)) (node (lf 3825639465) (lf 8855392028460266979400) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 130851279847436) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 129754318340146) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478020865789331144716) (lf 123157382692916) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 1728672) (lf 4362592287) (lf 4362592287)) (node (lf 1597603) (lf 8707745989688981749780) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 134155988795496) (lf 3522845) (lf 3522845))) (node (node (lf 15637749927) (lf 1116987273641295900) (lf 15637749927) (lf 15637749927)) (node (lf 114912455598217) (lf 6051162634893771505672) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 1062957274937262148) (lf 16846266603) (lf 16846266603)) (lf 3473761))) (node (node (node (lf 872488965) (lf 116559171977244) (lf 872488965) (lf 872488965)) (node (lf 64325524299827) (lf 9297969755648862617644) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 10738565132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320661) (lf 8707718977986822127654) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892837519) (lf 11543085084) (lf 13892837519) (lf 13892837519)) (node (lf 136351858458792) (lf 14161084424) (lf 136351858458792) (lf 136351858458792)) (node (lf 6510321693) (lf 8781415869095107444750) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347516) (lf 9002947957855609290808) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191210140627843104910) (lf 131954818023496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223028284) (lf 950362886608748582) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 936838893184614436) (lf 15638241445) (lf 15638241445)) (lf 3162419)) (node (node (lf 1417261) (lf 927851479636181020) (lf 1417261) (lf 1417261)) (node (lf 5436383245) (lf 1044923083607834632) (lf 5436383245) (lf 5436383245)) (node (lf 139104127639725) (lf 6272640672762163413028) (lf 139104127639725) (lf 139104127639725)) (lf 3506545))) (node (node (node (lf 11074183301) (lf 1134996726899245086) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447603) (lf 9150449850652492824628) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728711) (lf 7674611223571009454092) (lf 1728711) (lf 1728711)) (node (lf 9150688575524852891828) (lf 101166478721066) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1319049) (lf 113260301500446) (lf 1319049) (lf 1319049)) (node (lf 1126004373065187498) (lf 950373879980359692) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827023) (lf 738678309751390228) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 114361826410556) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 29140078370853) (lf 136354475212896) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 14161428530) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 801734202898137130) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 95119232770189) (lf 1117015860944044060) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967755) (lf 7010510420318724866056) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735787) (lf 6936777502612443775012) (lf 140203907735787) (lf 140203907735787)) (lf 3375485))) (node (node (node (lf 13490004103) (lf 927847087293972544) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 9298086860234290741312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272277) (lf 103363488743436) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164280) (lf 8781695107665167712298) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 954862087049461892) (lf 138549740404776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11658630518499183001628) (lf 950362885400789012) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 942183) (lf 8707628896098669903892) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 8781587035567761784900) (lf 3211529) (lf 3211529))) (node (node (lf 1035920284480454790) (lf 1080950779503951900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512007) (lf 14966833214) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803301) (lf 846777895753318456) (lf 136905372803301) (lf 136905372803301)) (lf 3440975)) (node (node (lf 7449436199) (lf 8264952079822667284510) (lf 7449436199) (lf 7449436199)) (node (lf 6510223433) (lf 103363220307976) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913489) (lf 9002857874867945439268) (lf 62129856913489) (lf 62129856913489)) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 16644595832) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 8855301938875533361192) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 747685508469276684) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 8707664934791293583398) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997285959254020) (lf 1135023667417153620) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8120639529) (lf 8265096221399022469198) (lf 8120639529) (lf 8120639529)) (node (lf 1826971) (lf 738678309348737038) (lf 1826971) (lf 1826971)) (node (lf 16980599027) (lf 8781496956978144444472) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164998020038557708) (lf 139650057355316) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1040447) (lf 1004406082002976804) (lf 1040447) (lf 1040447)) (node (lf 7852597349) (lf 127553281785876) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 134156391448686) (lf 3473695) (lf 3473695))) (node (node (lf 15637749925) (lf 1080962874132037660) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 8707493781512778776584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 1062963872007028816) (lf 16040943819) (lf 16040943819)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 131954482479132) (lf 1409392645) (lf 1409392645)) (node (lf 33538930286629) (lf 9150512896649229615148) (lf 33538930286629) (lf 33538930286629)) (node (lf 974937) (lf 6936714439023520940044) (lf 974937) (lf 974937)) (node (lf 139104933028069) (lf 8707800042780114944038) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171597) (lf 13825064988) (lf 1171597) (lf 1171597)) (node (lf 12819341483) (lf 116009215295500) (lf 12819341483) (lf 12819341483)) (node (lf 1024093) (lf 8781496933888400261134) (lf 1024093) (lf 1024093)) (node (lf 139105067180221) (lf 129754720993336) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15100813471) (lf 116562057658446) (lf 15100813471) (lf 15100813471)) (node (lf 12953575613) (lf 1071979318001647654) (lf 12953575613) (lf 12953575613)) (node (lf 16443547845) (lf 1098968479770247204) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 33538124898317) (lf 1135017065582231580) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249052440094292082700) (lf 6272631650169745866760) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1135039063399416036) (lf 7674593222366639472676) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277173))) (node (node (node (lf 1006706695) (lf 900827139132686376) (lf 1006706695) (lf 1006706695)) (node (lf 103915996995749) (lf 9150512901047276126260) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023647) (lf 97865930522636) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 8781496949281563050026) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422724115) (lf 136350046027806) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372394033306) (lf 1071972719187050508) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 12986944728738600517712) (lf 828750302298963988) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 8781713131959281877052) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88255274414894044026257412) (lf 138554572243056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 1044957721445335096) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 936842191719497770) (lf 1908841) (lf 1908841)) (lf 3375433)) (node (node (lf 11611185293) (lf 1135039055815114780) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297862) (lf 91268592222216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 97867541135396) (lf 140203907735759) (lf 140203907735759)) (lf 3506557))) (node (node (node (lf 13490266249) (lf 1008913531800387648) (lf 13490266249) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 9371900858127027437632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950553) (lf 8560172032700990390284) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554745) (lf 134151828045866) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10671546503) (lf 109962706092076) (lf 10671546503) (lf 10671546503)) (node (lf 16980123837) (lf 14966489108) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 6936804515414115024916) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 129755526299716) (lf 3178765) (lf 3178765))) (node (node (lf 22542605918217) (lf 810740295393411100) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 14161576004) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 1098979474886524984) (lf 136905372803241) (lf 136905372803241)) (lf 3391829)) (node (node (lf 4228177935) (lf 7822284265248361283614) (lf 4228177935) (lf 4228177935)) (node (lf 123709085573321) (lf 8560226073697495678984) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662171728) (lf 104464611000356) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 17047249022) (lf 1597575) (lf 1597575)) (node (lf 1089970077883973778) (lf 8855364989270316662824) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726248130400632852) (lf 846764700271607820) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 8707691956389057855526) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 1135030264486920288) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 9298240000213807661152) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056395) (lf 1062937482520002574) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 8560145035292481929272) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960982613777399822) (lf 123158187999296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 1044957720103157796) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 130851816718356) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 15637881001) (lf 900825483422728220) (lf 15637881001) (lf 15637881001)) (node (lf 8560262142083443769480) (lf 81372987424776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 1071984265401319528) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 138551552344092) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 9150593961442522431532) (lf 64325255864357) (lf 64325255864357)) (node (lf 581655) (lf 8707601870102859120652) (lf 581655) (lf 581655)) (node (lf 136905641205941) (lf 8781713119864653971494) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1319055) (lf 16643981340) (lf 1319055) (lf 1319055)) (node (lf 12684976283) (lf 950350790235832332) (lf 12684976283) (lf 12684976283)) (node (lf 16980386013) (lf 8707745986390446866446) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 104466221613116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 138552290541646) (lf 303139) (lf 303139)) (node (lf 12953559225) (lf 1004407181917274154) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 828753601639153702) (lf 7449944167) (lf 7449944167)) (lf 3277117)) (node (node (lf 59927477723173) (lf 1117005965339246620) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285802430476) (lf 7231862342004387381256) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1135037413930598572) (lf 91270471270436) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408249))) (node (node (node (lf 11208351879) (lf 1008913530995081268) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447589) (lf 9298167918430513791028) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002143725928598) (lf 8707691942095406694412) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114800375) (lf 8560172049193664806954) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (node (lf 68723839311925) (lf 122606285078542) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585320401457315920) (lf 1098966279941685268) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 8781532989073698357310) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113757855906) (lf 139654889193596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954873085387358340) (lf 950367286131720252) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500509225) (lf 11409817642) (lf 66527500509225) (lf 66527500509225)) (lf 3490121)) (node (node (lf 15906218125) (lf 1144052852273938460) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092016033906830) (lf 93467615510536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374758) (lf 8707691955289546227748) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3408255))) (node (node (node (lf 9597722763) (lf 1116998268757762112) (lf 9597722763) (lf 9597722763)) (node (lf 4228325415) (lf 9150666030031676768320) (lf 4228325415) (lf 4228325415)) (node (lf 761883) (lf 8707800028486463782924) (lf 761883) (lf 761883)) (node (lf 136904835801273) (lf 101167015591986) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2080595987) (lf 131952938975276) (lf 2080595987) (lf 2080595987)) (node (lf 106115557138605) (lf 122607493185586) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990887) (lf 9002839851673342902292) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 8781695128555888640080) (lf 3162383) (lf 3162383))) (node (node (lf 57727112241161) (lf 1080956277062172700) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 1071986468652433516) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063144) (lf 1044938478381236284) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539285)) (node (node (lf 1360147564766478350) (lf 9298023791147809767454) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 15101206735) (lf 127552476479496) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107217) (lf 8560226089090658467876) (lf 132507192107217) (lf 132507192107217)) (lf 13423108168)))) (node (node (node (node (lf 1335443) (lf 105564055535644) (lf 1335443) (lf 1335443)) (node (lf 31339638579221) (lf 9372026945722454507560) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 1044923083876270092) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187077582389300) (lf 8781496947082539794470) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671480971) (lf 1135043458626453624) (lf 10671480971) (lf 10671480971)) (node (lf 136902151184553) (lf 122606285029384) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810525) (lf 6936723447322287325198) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8707746009480191049784) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282383) (lf 139650862661696) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 1071979317867429924) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 801730904363253796) (lf 6778560549) (lf 6778560549)) (lf 3326245)) (node (node (lf 10994736873683535806474) (lf 1080969471201902620) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893197963) (lf 801728703729385480) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 1099008062188847212) (lf 68727060930605) (lf 68727060930605)) (lf 3408241))) (node (node (node (lf 13221568645) (lf 900827138461597726) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299797) (lf 9372062976718496792620) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827033) (lf 8707610877302113878028) (lf 1827033) (lf 1827033)) (node (lf 139104664330421) (lf 134151559610406) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1155209) (lf 94568603549726) (lf 1155209) (lf 1155209)) (node (lf 16845889707) (lf 950362884863918092) (lf 16845889707) (lf 16845889707)) (node (lf 778319) (lf 8781713106670514438158) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 107764756545596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368227) (lf 136353669906516) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 14966669354) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1062940782262845478) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 12684992683) (lf 1080980466318344220) (lf 12684992683) (lf 12684992683)) (node (lf 100948774286038799349235726) (lf 90169080578056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523751535) (lf 8560054952304818077732) (lf 8523751535) (lf 8523751535)) (lf 3506553))) (node (node (node (lf 1122313) (lf 1144013272338382900) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 9298059838636526469184) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901717) (lf 7674692288364302270476) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822310) (lf 8707800044979138199594) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 117110136283269) (lf 116559507521576) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538661785629) (lf 1071979316391034894) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013431976714764448) (lf 7674584206371291693076) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3318163) (lf 129755123646526) (lf 3318163) (lf 3318163))) (node (node (lf 335911) (lf 900806791724777500) (lf 335911) (lf 335911)) (node (lf 1630279) (lf 1098994320172548156) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 1044932980823097394) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457357)) (node (node (lf 130304812884109) (lf 6641602572536254922782) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965263) (lf 101164197019656) (lf 7583965263) (lf 7583965263)) (node (lf 1144045712696983758) (lf 7231970443788607258660) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3539327))) (node (node (node (lf 10403045515) (lf 1144021520621748288) (lf 10403045515) (lf 10403045515)) (node (lf 11437512784544570589206) (lf 8855365006862502707272) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 614427) (lf 8781695091172493295628) (lf 614427) (lf 614427)) (node (lf 9187586568371679461560) (lf 103366038880306) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302683) (lf 105565196386356) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 122608298491966) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 9002857866071852417044) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 130855843250256) (lf 3391773) (lf 3391773))) (node (node (lf 57728185999369) (lf 810742494416699420) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 15973736558) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052578913616040) (lf 12617777212) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3318163)) (node (node (lf 1581229) (lf 8855392005370522796062) (lf 1581229) (lf 1581229)) (node (lf 16174948553) (lf 134149546344456) (lf 16174948553) (lf 16174948553)) (node (lf 16175194321) (lf 8707908128071660404772) (lf 16175194321) (lf 16175194321)) (lf 14228414548))))) (node (node (node (node (node (lf 1138821) (lf 16107044931) (lf 1138821) (lf 1138821)) (node (lf 1974441) (lf 9150359772062875484200) (lf 1974441) (lf 1974441)) (node (lf 1728707) (lf 8707529812508821061644) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 130852890460196) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 1144024269602144328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639541) (lf 8855446071655795523656) (lf 8120639541) (lf 8120639541)) (node (lf 2056413) (lf 134149814779916) (lf 2056413) (lf 2056413)) (node (lf 8523833459) (lf 134152364916786) (lf 8523833459) (lf 8523833459))) (node (node (lf 10478164998020038606868) (lf 131953475846196) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 1826976) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 107762072190996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 9003083094431732973676) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160359) (lf 864790088797028380) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 7231754255613330292744) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 1098986071956291652) (lf 15906726091) (lf 15906726091)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 116561319460892) (lf 1409359877) (lf 1409359877)) (node (lf 29140480991253) (lf 8855337969871575646252) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 6125057699778824273932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641320629) (lf 104464745218086) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 927828394254614662) (lf 12080021532) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136352328261800) (lf 14966390792) (lf 136352328261800) (lf 136352328261800)) (node (lf 761941) (lf 8560117990604973473806) (lf 761941) (lf 761941)) (node (lf 14020088513050675216444) (lf 114361557975096) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8191210140627843072142) (lf 136352864600136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926223028280) (lf 1004407181648838694) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443613413) (lf 1044925284241702948) (lf 16443613413) (lf 16443613413)) (lf 3309875)) (node (node (lf 33538124898341) (lf 954873077803057180) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315529741) (lf 1062937482117349384) (lf 7315529741) (lf 7315529741)) (node (lf 139104396091621) (lf 6789149506826970382372) (lf 139104396091621) (lf 139104396091621)) (lf 3539313))) (node (node (node (lf 13221666949) (lf 1135014319085289502) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740197) (lf 9298023803242437673012) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023635) (lf 8560054939110678544396) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 7231970447087142141994) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1712265) (lf 116558836432926) (lf 1712265) (lf 1712265)) (node (lf 1126004373065187482) (lf 1004417075508805644) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2089183) (lf 747685509006147604) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 8707908141265799938108) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88253503491431971867082756) (lf 138553498501216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5704851525) (lf 14966734898) (lf 5704851525) (lf 5704851525)) (node (lf 16577781927) (lf 828755800662409258) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 130303739125925) (lf 1135030259721961500) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858267791) (lf 8560036922513145774088) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 7674647265562168016932) (lf 132507192090831) (lf 132507192090831)) (lf 3391869))) (node (node (node (lf 110512261111943) (lf 954868685058244672) (lf 110512261111943) (lf 110512261111943)) (node (lf 9002857885867424759972) (lf 9371873836529263165504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368585) (lf 8707718963693170966540) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466033208) (lf 127554758180906) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 116560313360516) (lf 139649252048936) (lf 116560313360516) (lf 116560313360516)) (node (lf 11658900736126696718380) (lf 1062965520469164052) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 106994141370981130044981282) (lf 93468420816916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 114362363281476) (lf 3227913) (lf 3227913))) (node (node (lf 126455045701766) (lf 1116979577059786780) (lf 126455045701766) (lf 126455045701766)) (node (lf 15503843527) (lf 950373883738456132) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899593) (lf 936849888300892216) (lf 136904835899593) (lf 136904835899593)) (lf 3457359)) (node (node (lf 4228210703) (lf 9297969747952281223198) (lf 4228210703) (lf 4228210703)) (node (lf 7583965257) (lf 8560145008904202862600) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695761) (lf 103365099356196) (lf 62129722695761) (lf 62129722695761)) (lf 11275624488)))) (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (node (lf 11289920812058490978322) (lf 9150449844055423057960) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 64327135043605) (lf 765699906978791436) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 6936804525309719674918) (lf 2007157) (lf 2007157))) (node (node (lf 11610988683) (lf 1144030866671910996) (lf 11610988683) (lf 11610988683)) (node (lf 35737953542185) (lf 8855446074954330406990) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 747685508603494414) (lf 1728715) (lf 1728715)) (node (lf 16980599019) (lf 9002857885863061717048) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 1004407181514620964) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 8781713109969049321492) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 101716168319113) (lf 1116991671687872540) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 76974940848136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 1071971071261786192) (lf 16040943787) (lf 16040943787)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 136350381572124) (lf 2483134469) (lf 2483134469)) (node (lf 33538930286613) (lf 9371873825534146887724) (lf 33538930286613) (lf 33538930286613)) (node (lf 729111) (lf 7010501415318493364236) (lf 729111) (lf 729111)) (node (lf 139104933028053) (lf 114360350015526) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10805698697) (lf 14227767324) (lf 10805698697) (lf 10805698697)) (node (lf 12819341467) (lf 122606285062156) (lf 12819341467) (lf 12819341467)) (node (lf 761885) (lf 103363622961166) (lf 761885) (lf 761885)) (node (lf 139104664527037) (lf 130854232637496) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123708011454623) (lf 123159127523406) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575609) (lf 14161330214) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 11007164452) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 59927477723179) (lf 1144024264971190300) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124497688330010636) (lf 6789140484234552836104) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 9298240007368016167084) (lf 8560036937906308562980) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309941))) (node (node (node (lf 2617319431) (lf 1080971124227833896) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 8265096207105371308084) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023623) (lf 7010591487311040937996) (lf 2023623) (lf 2023623)) (node (lf 991351) (lf 103365502009386) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 138549069316126) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 1071979316256817164) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 846764700808478740) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 129754989428796) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 99517413531813) (lf 139654083887216) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571875973) (lf 1062965522885083192) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642313) (lf 1044928582776586282) (lf 66528037642313) (lf 66528037642313)) (lf 3408201)) (node (node (lf 15906218149) (lf 1144046255204073500) (lf 15906218149) (lf 15906218149)) (node (lf 8191291231262545068174) (lf 7231889363602151653384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 6936804524210208047140) (lf 140203773485263) (lf 140203773485263)) (lf 3539325))) (node (node (node (lf 900812293645844612) (lf 1080971125838446656) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424645268) (lf 8855446067257749012544) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885001) (lf 8707745985290935238668) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 6936804531906789441586) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86871553228934) (lf 113261241024556) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685058221) (lf 122606553661476) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 7231952420594004721684) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 130855037943876) (lf 3195149) (lf 3195149))) (node (node (lf 57727112241189) (lf 864783491727163420) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 1062965524495695952) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 12349341752) (lf 132506789159081) (lf 132506789159081)) (lf 3424597)) (node (node (lf 7449600039) (lf 8265006123018195828766) (lf 7449600039) (lf 7449600039)) (node (lf 132505178595529) (lf 114358336749576) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792662138960) (lf 7674728330355460833316) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 13087703092)))) (node (node (node (node (lf 1204363) (lf 89620801110044) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 8265096200508301541416) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 855771899526365196) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867061) (lf 101166210285606) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080497671) (lf 1144037463741677664) (lf 2080497671) (lf 2080497671)) (node (lf 106115288703145) (lf 9372063005305799114848) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 6936714440123032567822) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 8707718987882426777656) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777367054) (lf 131954281152576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 1062965521542905892) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693605) (lf 134150351650836) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 15637749897) (lf 927847081589604380) (lf 15637749897) (lf 15637749897)) (node (lf 8560262142083443753096) (lf 738678308946083848) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 1099005863165591656) (lf 1941613) (lf 1941613)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 139651063988252) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 9371954890327439704108) (lf 64325255864341) (lf 64325255864341)) (node (lf 974871) (lf 90169349013516) (lf 974871) (lf 974871)) (node (lf 136905641074869) (lf 9003074048749571244070) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14027071631) (lf 16912449564) (lf 14027071631) (lf 14027071631)) (node (lf 16845873323) (lf 1004393985764278284) (lf 16845873323) (lf 16845873323)) (node (lf 16980353237) (lf 8560226076996030562318) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 7674728343549600366652) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 352291) (lf 139651802185806) (lf 352291) (lf 352291)) (node (lf 12953559201) (lf 1044957720505810986) (lf 12953559201) (lf 12953559201)) (node (lf 7047274535) (lf 846768000148668454) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 59926403915789) (lf 1135020364117164060) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 8560027915313891016712) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366828) (lf 6789167521225479897124) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1116991674574110772) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447573) (lf 9298276004821570879540) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 101164465455116) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8707746001783609655338) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 105564391079976) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221912093) (lf 1004392886386851854) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709622460577) (lf 10738630676) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162371) (lf 107764890763326) (lf 3162371) (lf 3162371))) (node (node (lf 8412490009117514285188) (lf 756691601501437980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1062965523153518652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 828760198708920370) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375437)) (node (node (lf 103915460010125) (lf 7084306415907579953182) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 6936804508817045258248) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 9002839860469435924516) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3441023))) (node (node (node (lf 10403029131) (lf 1116999922857476160) (lf 10403029131) (lf 10403029131)) (node (lf 11437260579666500304918) (lf 9298276011418640646208) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1007699) (lf 8781587004781436207116) (lf 1007699) (lf 1007699)) (node (lf 1121531563521933528) (lf 7674692309255023198258) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080595979) (lf 136350985551916) (lf 2080595979) (lf 2080595979)) (node (lf 139101174472877) (lf 122607895838776) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892547) (lf 101165002326036) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 127557308317776) (lf 3277077) (lf 3277077))) (node (node (lf 31338833158153) (lf 1116985074618007580) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 1099008065611399276) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855486620552901755048) (lf 1062952876890751036) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424599)) (node (node (lf 12953428137) (lf 9371810767442782191646) (lf 12953428137) (lf 12953428137)) (node (lf 16174948559) (lf 8781713103371979554824) (lf 16174948559) (lf 16174948559)) (node (lf 16175194349) (lf 8707800041680603316260) (lf 16175194349) (lf 16175194349)) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 107215269134364) (lf 1597587) (lf 1597587)) (node (lf 64325255864371) (lf 7822230229749414133804) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 1062937482385784844) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 103365233573926) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706443) (lf 1144052856904466556) (lf 13892706443) (lf 13892706443)) (node (lf 105565532881064) (lf 1004392885984198664) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510321749) (lf 6936741461720796839950) (lf 6510321749) (lf 6510321749)) (node (lf 68727732084797) (lf 107764488110136) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 87421577519247) (lf 113263120072776) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441187619047702584) (lf 14161313828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 828752502127525924) (lf 15906709733) (lf 15906709733)) (lf 3162411)) (node (node (lf 11611234443) (lf 1116998268757737500) (lf 11611234443) (lf 11611234443)) (node (lf 1053955576127045770) (lf 828750301493657608) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194605) (lf 15839002732) (lf 7584194605) (lf 7584194605)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 927831144039825438) (lf 10000375941) (lf 10000375941)) (node (lf 64324987297813) (lf 7379562419573154644020) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 91268860657676) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513108) (lf 97867943788586) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1319053) (lf 98966650126366) (lf 1319053) (lf 1319053)) (node (lf 12013887643) (lf 1004406080392364044) (lf 12013887643) (lf 12013887643)) (node (lf 1040479) (lf 9003074035555431710734) (lf 1040479) (lf 1040479)) (node (lf 1139544861982818492) (lf 8560226102284798001212) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1400995) (lf 138552693194836) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 950362887414054962) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1071947981517602854) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 11611234445) (lf 1135023662652096540) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929465358) (lf 6272640657369000624136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 8707628904894762926116) (lf 7584211023) (lf 7584211023)) (lf 3539321))) (node (node (node (lf 9740205152082650513412) (lf 1144021519816441908) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915996881045) (lf 8265069192104676802624) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288969) (lf 8560136003903971360780) (lf 6510288969) (lf 6510288969)) (node (lf 2039929) (lf 8781587021274110623786) (lf 2039929) (lf 2039929))) (node (node (lf 98966046916740) (lf 123156577386536) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570810925) (lf 950349691261059092) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714698912) (lf 8560027921910960783380) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 130854635290686) (lf 3350935) (lf 3350935))) (node (node (lf 92370185240710) (lf 927828389891653660) (lf 92370185240710) (lf 92370185240710)) (node (lf 5302198343) (lf 14161510460) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803303) (lf 1062947379332612146) (lf 136905372803303) (lf 136905372803303)) (lf 3490125)) (node (node (lf 8707709974640019669132) (lf 9371720695450234617886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 7231970428395444469768) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 7674692301558441803812) (lf 1974385) (lf 1974385)) (lf 1335324))) (node (node (node (lf 11476787339) (lf 927851487487967304) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544167936022) (lf 9298086864632337252424) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1007643) (lf 127552744914956) (lf 1007643) (lf 1007643)) (node (lf 1121531562716496056) (lf 8707746006181656166450) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269907) (lf 109963242962996) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 116011631378500) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 103364025614356) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 134154378182736) (lf 3440925) (lf 3440925))) (node (node (lf 11342766245) (lf 954857684640038940) (lf 11342766245) (lf 11342766245)) (node (lf 114912455614601) (lf 16376291444) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 936853186835775550) (lf 1925227) (lf 1925227)) (lf 3375457)) (node (node (lf 16174817453) (lf 9371900839435329765406) (lf 16174817453) (lf 16174817453)) (node (lf 16175079633) (lf 720654015100207116) (lf 16175079633) (lf 16175079633)) (node (lf 16175177961) (lf 8781695104366632828964) (lf 16175177961) (lf 16175177961)) (lf 14228676692))))))
set_option maxRecDepth 524288 in
private def p29261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ae26183f908d613623a1c7450e8541a63ec87678f461d9a833c68b0d9d419631e84b70d71418e17f8322a0c303cc82fc4c120bd40be260830f205d417e25284d10efe1f4c383905d86163c5282dc461094a134282cc6c51fee134282bc3ff09bd41561538d6ea0a7132418c8f1ca0a3118c2a786689fc312fc1888fe0899b117c1f584cca09f14fc2bb504d87ee0f4a825c6851fd941262b290450a0d409e1769026a07312fc3289038a08f110c81f50458b461a3c35a50438a4a055281fc4c9207d40be342902f1e2941062268453207f0c4c78e4425896e10923e8c7d30fa23fc281ec7390e821f4c3c487070f0e402c089503b861212fc2de83250e721f4c38387d1022610dc3644f8d880a3e32388c7450e2140e618686c4a06f08ec6e650358f721cba819c59b1e1540c632b86530a0d40be7938fec9f5b3eb4089502d8f921f1c354502b8d0a0b6c8105029896a409e34886b8a04b1ce43a087d30f121c1c3c3811308ea1342811c2d31f5d40861818fe51fe13ea67d487d0a03f17341e64499898e0c5c09184990d9d400e80187068d2b1a5434985069ff71024349860c8df3101437c470f8e1e3fec192501d898e1a5c18c86d4a03702941e75019880a109280bc405084140563c48786a027160c2f98f70a02312ac7d1500f81da0d9422a500d896a1ae27dec5651f793cee29c851f1e75402e21784d0a013189c31a85068c5b195426386230c5a1a2c80446ff88061bfa804c6cd200f17142e48506a00b12ec78c877f0fa61c1c78a4fc9897e3f22801c7d30efd3f26268877f0fa61c1c3e88fc89fd3130c7f4500181f602740904fff9e320c8c7fec7871ff71e243a04ff988de15ac33f4fcb9f961db27fbc77f1feb1f4c3e84ff38d0a3fc625f865106061b127f7c0fd09923c7416380eb04293fb625f8651061e1b127f5c29f0cfd3fa623484b309b93f9e3628fe58fa21f4c7f1c73906453f862de86c69fbf19441818fcc9fbb19447e64fdb89863f027ecc36107293f5e3e487c69fab1f2c3b784149fa71db43a7c7c90e9d1dbe3dc876e9fa312ac7e7c40308b210542ae8f189f9b12fc3428fa50d8a1f1c7e5c7c90fa93f2608984370d893f1e38387d30efe13427e2c6970caa3f0e26383150d9d3f062368fb48dff10543b787b90dfe041a7dfc5390d993cde79b87c69f7b1954263855f0a0e1a542e286cc9f771014319858b0a0d3ee6311862d0a0d3ede3c4870e8dfb1f2437e4fb5896a13727d9c4530cf53ec63c387890f793ebe1808f211f5b0c8c7d5c7071f531f4c39c4fa7898e19543674fa58d0a1a9a7d1c0f31e42041c7d0c7070fa61bea2dbc4c30b6d3e7e32a8f9d8c6e3e6e234867a829300d40a4454980f23d522a3c5490a8e11527ccc58f0ba9059609e854902c93e5e01f80929f2b14b420f86489f27147c2ba4f918a4215d27b8c51f0b6107760ee8f709eb315142c78f5902cd1e662ff851f0a7e06142ba47358b06077a38cc53f030a1e3a26bc43f0882135a173c71905ce1e6439a4f8f8a7217527c6c4b308493e2e23785710cf93e2603f81a29ee300fc0498f7105f53e1e03b80929f0b1abc17d4f838a6e15627c0c36500413dfe19e840f06913df62ef85ac9ef7177c2ba4f7988ce115279dc5f30aed059602c81648d03011c79d46798cf211043404f77820203fc01046ef8f861bba36bc6d700053dd607f82c69ee714ac2d74f718d661ab403b4f6f8f561f0c3c947af8276011412f815a8e4b1f0439246dd8dba1eba35bc6b7090e1afa1adc33f06b53db629c85769ed714e42ba47ad8e921bde3cc87ac8db703343a486db0dee03620ebc13b0082075c0a9478f80aa058a390c13b009214c40ac46df8e42139c36f878e9ed316142c3849a9ecf04ec297860902b6002410a4f658c1219027adc17f02763d940ab84e909d63d6a7b2c005000e058c27981a29ec716240d14f618e3e1bb27afc33f009214c41ab4f5d867e012429883588df311a421346dd8dba1be238fc7c10e3d3d6e0b18f59801e068a379c77d0de53d5e09d80490a62055a38bc7b10e2d3d562c781a28b6f12cc23284da8b6716cc27585b69ea71f4c3834f518a521ad27a7c4390e161ee43bb4f4d8c1209443224cfb9e9a3c1266fc3e70a9e3bca514ca2919be08f46f04a29847608fc67d4a07940e154c5144f4d9e1617847864f4b8a0e172c2d84f498c9a19a47a3c3270f6e1ee439e44d78986135c366849507991d4e3d187529e8b130c23583fb09b515f646188cb0a9e23322bdc57d09d215ea7a1c4c308da1372797c4c51e5d3d062c785d68b2316440d14f3f85963cf634d86990a0d0e5e07d802087230e5c21f83909e770cfc20f852d06b5162e2c6858b093515763c0855b8f921db2271c55d09c6156a79cc6fd1e6f1f243c04f3585a60a4418f43ad87320eb2799c1891a451da60c48c0a8dc31b843b44f3188d6130c1f68f2d090a1362218c43708621b12797c36107a53cb61b084c307da0f3a795c6970da1176e34886bc8bb3176c27985d89e531b14793c70f0f121f6a162c59309350b0e162849905853c9607580f902513c8e29085729e4313040798f1a9e3f16942d585069e3b03f40914f1b86023c5278cc4bb08b2127c2684f1792320a0c4844f1581d2044a03bc07700f6126a789c4ff09d601140ad4f11819e0852787c1350291) (ReplayFast.packedGroup 6 0x1b1e25f86c68d8712fc36146cb897e1b2a1e1c4bd07850f0625e83c0877712f41dd43bf897a0efa0a5c1350295051e09a81468e571d1439546d98f121b62381c7890e051d563c4875480071ec400146e78f621b9a3bcc7c30f551d1e3e187468e2b1f0c38a475d8f461d7221cc7b908711dde3dc87b689031f2424047598f921d6239bc7370f2d1d2e39b874a8dd31df437444e78f82139a36bc7c10dad1bd63e086f489cf1e3427344818ef6120221cc77708711b663bc843880071b6400144cd89761332883c0e90227130408944cf8976133a068c24b0c12034410a46c9897e1b2278dc4c11e353efe2638fbea20b04c483d4fb5898e3ed27c4c13f1f111e3e09e878e8a9304fc2a44f4d8a5e3d327b3c2511ecd164609f85909e57131c795415b8276056a0acc13b02b10d4e19f835286b30cfc1ac460d88121832069c40b01a5055609d815482af04ec0ab41538276054a0b3c13d02cd137e26184de89bb130c26e44db8986136a26cc4c309b1058e09e816282c304f40b0415f827a057a214c4050851108e2028422884f1014213439f86860e7a1aac33f06a90d5e19f8356879f13141e744e1898613821b5c34106d5068e09f81a287a313141e843cd898a0f321e9c4c507a50f5626283d48dab131c36a46cd898e1b32368c4c70da108560a082149e23050478841278992049a090c4c902413c762648f1c82471324091412589920492367c4c70d9d1b4e26386d2a2071a2c7d34ffb8cb23fea38cc13d0e313d6e0dd8f5a9e4b132479250498cf619e484e8653209104a62648128a2033764754816f1c2d43fe1f4859b1df543f61b083f1072943ee2d9859b1b3d43e623790f78ad619da839d0730ccd3efe32d8fbea1eb18e43149006a1e7168c83846bf8b4e18ec35f50f1846e08fc6e75001899240027eac61b1fa9439630d90e4a1df1f343afc7890ebd3f5620184b105c23f523b6c7730f991d3e3a7875889a3116c25d84d10f021f243b690769fab1a9c06b8fd4a1db057470f50eb8cf619fc3138fbca1d3154485a50e7813a028401050e589620b8437f50e389761342870c0f320b9437e14690dd8c9e199a86dc0f3205d43663da8662a1af0c3482c50d584ae0a7a821c13b2085434e39c8324a1a31a3c34685068ea31ee43a850cf8a0e3ee43298676a197169c86547058e8a1c12866c4b51f8d432e2d18506a1930bfc19350af896a41aa83fc4c31f69415e1448328a0373ec43344fc99f9210bc2168f289f8f130c09690569f8313241b083f120353d2626485cd014a1b34227904c8e9b1d843a644138806104a396cfc70e5a3cd625a846d09863cd47e0442188420d2c2d8472d8e5a082a79ac0c909b11cb6475872d1f8e12d42618691218e110422b84651e923cd417886bb11f617dc3664f35860a23dc4748f350e761f243b690af11e13d267e3872d096a431c22b906b11a623ac83f88f706123d242aa88eca18f130c1ff84d8a0ff0a5447b47d3898241fa383c4c1064e1ce439e87d30f721c1c3db8113086e19a2862c6fd0e751cbe38587b90e5e425a85cc58320e1289e2a88555144d3ba61a38ee8a15f12ac8574fc79f8e23ca811c0d5084b11a42124fc78e5a23ac85c88d320463f1c22c88f111d212dc8554fc78e5a3f1c47546ff81ae1bfa7e3c4a501e63f1a861c6550cf543061a383769f8f13047e38f1aa0470a3c81150bf81ae041a85bc267216e09a285cd0b911e542f61448326a17342e447b50bb8efe1f4c3838f209eab04fc7aa50b98e5a23ac4698295060a41ba78ac4c1061e3c5285bc04502ad42d6327828d0cd142a625280f3098242a4859c77f21631f4c383905d89824172857c40301ae186420a50a988c2134280fc361203d1cb639690a911791dce3c48772a15b15ec6cc4bcb851e23a25ddcbf3177605bc5e547618fa61d82855c69105e218c435c50a9825a12d426190570415429e25f864d214d3d8e09f8f62a14f16f42f786c920173fd43cd472d8e5a22f23c3c6771ff63ef2396c72d05e21e1c474900b11e5429623f8473020d402e47588d3051e1a448528fa7201623ea852c28f20160c6447d4425880a109213ec42f085a09f2851c40308ba035c30c84ab082942863a183288f0f1cb447582f1059e234c47488f311ee12ec1478786a13f12ec82d8ffd1e691e1e82d87870f121d0419447a18f461e827d9c4431f65427632b855f0ced426e22a86770ad60daa396c72d213622f2837c4bb20dd426e475869106323e9c07e82c702820b2415388d30512131c17f815d1c223d64795472d91f61cb44755099860e0c9a212c62f08491cb6479872d11a5402e181900a8e5b129414483030e59402e252872d897e19440ae83270e721d043e987890e5a1e1c805827ca12f057413e508787de3cba837d06f20b51c8e3d187228337066c1654fad89823eb23e3d0870f8d42567eb873a9e5312fc7945093a0f2199a7f3c4bf1fcd424630786b8a11f037406d8020a11b18a4283508b85a60c8a82cc4bb09461a1482c508981ae12ac30c86fea10f1f243da50858e061e243e64f299e52044a833c4c720cd420e2438489058d42062018615082941fe0898fab064d41f67d48324a0f7130c82b50798ab61ed27e6c64d1f9941de2018347082141d63e9872ca0e73fd43d950718cb2196c283506f9ffa0c9a836c47f1fd9)) (q (ReplayFast.packedGroup 6 0x114407683cf24d30e74010526787a60f442288497025149962338394a4c713cc2b950f1861a43c2899c03f0086108a878c5c306be0e6489986ca872f494c1cb50e78d1643cc8784397a1ce049e9298127024a03b41cb40698b863b7a031c06900c6008290ec04124393f0e34b8fc2a4c31cdc38e525f81e649768598f18a3b703a4079830f23b6044a92dc0fd024949667a990e0a4af110c228839281470da405183cea4ab13ec322522f80da48ba82cc65120b1494e07c80eb0245034e07c80d2a4a30c4c092524f81d640fa926c48921060b2410a80170345492e2ab924980be491e3748794a48b0e641df524381ae335a8a9c45d22a549062d486baa397419c34586590d72472c35d460b8c160852895c0ed22553f861f3839906be3f8291fc3f509bd45be22e8463124112668b784dd0882110c24c46d98db219a291ec46b07f60e528b7c489090e0c5c8b783170d9d48ee1fd806d08d60e5291cc46b07f6138291bc6151b4548d62d486b6a2630d1c6c45093a12610427dbc4fb0b611cc67db87309a03186c6804729894e0d1c8984241882a1ca412052338e2e1bc2918c5a10d5148be2b783fd072148b627a8644a4570114914c52f02b5489e2de8edea14f153c853522188c24882912c47321c53fde7fb84cea44703a4466522188ba24e229dc53d0a76115290fc45908b6248a906c759076147c629091f0a06f483490f90371cf9487e11282291bcd4836704920d1da5487629581db02b545d630c84a722e9486e3b68fa4a0e71a1483986c4a433199c90bcfb1099d485616385910585484e00381a2875b0d1c1d6521187e6137a0e4c1c91ec5483e23a84731e5148361108e86a417068428347298ee61ca2904c6190c2e24fa903c3731b11481618080e909760c8a901d1e30719480636786d10cb243cc80391ff8c761ada8fec6fd021115762af867881cf157485140e381ce002407151fb88de15ac1c651f99f7a19e28f9c8eb026247ca8fbcf151f6e1f6c1878651222d47d67eb86a6a3e723c445288eb025647ca033c067004147ce4798f190efe3d4c87088bca3e3147c35b51ef8d0a3f527b9c5891ee547b624284d8a3d718c48f286b6a3d301e40d151e7a0da1dfa8f2c5ff0cf1478e01e835aa3c30d0c24d51df893e133a8eec5cd0799476e8018f18a3b33c9c36450d78ca2435a8ebc3471d6d475629c8694a0731a1481c51d388a604a28e8cf53220d473e2c9808503454736020815aa397149c32251c98d2e0b1a8e3cff51f9d47160ab800502c51d2e3a5871ca38717442e785069e2b03cc78a51c181e6044a8dfc0d719fd44c6208913107690eb625383ad226210423afc75f0fb546f620890790cc51b6636c87bca37712d485551b98a423c8c8dbc4f50c8146d62968352a3671c443df4f39a34e3ce487151b1a02a438a8d7c44f072946b61b083cca1bb0a1c86e51ab88f60ec28d4c7770ea244228b4c59b22d20eaa8d3c0f3020d469680a84d2a1e7169c87951a38ca618328d0c04306a9467e1af905aa25f127c22c83e5068e44ba8cec6611ad5466e2aa90b4a3331a4417886bca32f195433f50eb8caa43aa8cad003099d464e34591918caa1b328c7c347082546363289126a31715a428351898a620d6a8c3c7670f09461621a83bca3070f6c82d51818b0616c27acc4651eb145fe23583f909c145f61a2860f202d45ee232907ea2f315b433c51778ece1f643645175a12610528b9c04306ad45c61dd90690d8545be2298122a2db0fbc89f516b8ada0a6c33c516988f61a8a8b3c60f082145963ae8700a2c71a4435a5161863245728afc01101bd19ee31b829b0cf5457634b86cea2b71d9c38651598d22126a8abc4370ccd455625a84d8a2a7428c30c9092a2a311ec361514f88fe1b12836cf531fea41b478a514d8a0e452e1cd85c70799452634291478c9a1b0a160c2c10935451600b80de9fa73f4c208514380fe3d528a0c64d0d89162e2e186c88797162c1e5839ea27f0d841e7513d807a0d5203ac075012544ee23684d8a27310fc26c513781fa04a289ac6850d4543f6036846f0ae243f2899d069077544c63ae8770a25f104c2ad8781099d44b61dd85e90dc31b843d2474f86ee1d3c1d5512b81d60082894c64d224f1a14362512581fa0482891c46f0ae241341c951218a5a0d5a324c4b509bd190e32484ed0c85447e23684e0a23b133c2ae841481a703ac069511b8a8a059a88cc68b0da1445e2de86c8a22b11ac26c51138a460d5a884d1090cc54446259846509b1443e2cd85e8a21b0e641de510b809214c40ad510988660dda87ac68b0d9943c687a86cca0b70e641dd504d889e19f281ec47b0d51409680b901f808e0d5a807c5bd061a1b227f0c5bb07753f3e3428fe09f77148c1a94f59896613727a5c03d0f9314a41ab47c3807200f421147c18c6e405a3dcc3dd0b361ede1d583bb0ec21d5a3d8c6251f75108620284208f57160c7a546ff89561bfa25dc4bb20491e8e25d903c8db7087c36d4797893e3f3a3c6c23d21e11e261f7901e8efb131482641498a3a05223bdc4bb20b51d16264900e89ab04fc7ac411589820452107c4bb09a904e609c820e833b04dc0ce4349867a0d220a6c13502990ef625e83bc882b100c20a441188061042269c4bb09a51b1625f86c48233130408c41118982044208bc4c1022d) (ReplayFast.packedGroup 6 0x16bc0a3869d05cd277e56781b3163911360f78b611566277c98392ed0b12122c94182130346001c00d81f300f24c8456941f38a5611340c6815683df2d845bd81f3157e277c98381b9036a07ba0f9cabf13be4c0498384c5099201fc7c480a7015a13ac101800502ae2a820f7c1f315ae2aa47ad854915b207bc56e41f383e607b45658549156d2b2e58e8f5b16592afe5598b6493bf4c1c18584c709920c344ef444d8b1204fc225844d1eb614ac2a585069567131c2648b0706660c6a550caa1157e2acc0da8acaa65b050409f82ca839301e40e452fb8c1a141a5a6c31d26012ca626492fa964713cc0d14b15864e3ea43644b0b96c22cf40d78b7a96132c2c5848b1502d62ca2584c17302f22c22585cb23169a05bc58552ad80824ab2995c4eb02ad4ca629293278082055a029c05301954c9659e81a915a504e63038138a62b00bc98a5323801e068a990c1b316414c7e0db8b7aa63b14842bc4b598a4a0644586c03b02ad2a8658681b703662d6254fca9f16162a840bd8b4ca637017c98cc6e90e352c6627985b0961b2c340dc8b18a62f00bc0389315a466053254dc9ed068e27a2548ca9b0b862a42989c54502c12bce1998af2a623084c3064aa38a7e058202ac05502bd2a7e54f817d02ee2c5254fcaa302f22a7a987c05302c54c36029815ea617014c984c53f02c54c1e0fe930093b70c3418589daa60b3c9c365530386da1002980cb070986132409952ff8c0e1872919d23301194bf6252845f25094bee0998b06a5f31a147e452f783064bd602992e78a8a058a55bd2e7156d4bce26284c70bb14bc629a8556a5df131c264831aa5db131426385f70bb14bae2ef92d0a5cf1314263858f25cd4ba617e82c8a3bf11648ef52e78a8a1772972c4c5098e4b8e2ef85d8a5c315143c74147805e051a96fc22f04663792680cd0102f205dc5f34d019bd205f45d9427981ae340213bc279086e09da96ec46f00dd4b6e0148f0ea5b316240e08f88a5af00bc78752d58b861b1a969c35f07be0ef2738c609042937267388233043a3722738cdd5044e39c253ec3db07ca29f2968c5830b594b3e23484b70c5e405a966c5cb06ce0f32394c45b0e514b2e28f85270ced4b2622f9280a58f117c10752c580aa1b52960c42b086a133c8018112a2ef118c2a791a88777378c361842d0866133c8c383ba9bc71f643ed8767202a0eec21584ce9b5f16ec7f0865122ed15a62b4867c871700f4291838b06ad2f1e2c4852b038e16c20e2c1c50082024a395c82d0a9e20820ffc2ed178e378c0ff868b0d7607f427e801b0e552f662fb85b0978f2f646f181ff178e20225ecc68b0bee1b425e3cde303fe13f427785df03fa16c25dbcbc71ba636bc0b88bb6978f2f640b58177178d2f665ec816d1c254af63d08784a49b12dc1ad50b9801600640494e4b86da15ca6f1c13f05da05041614dbf8a5214b435b4c43935215444b84a0792ea153c4b841ff83fa4af46218dbf20ce0bb4275865903fe42e48418215002e1cae0d1926e83ff1a2c36890670cb613ac0ff84410e564b0417685d70406234c8f8844f220618ec35c86b7090a14ac29492c5140e49bc7c483cf018e289e5d28d3b02da349a503c8d3144e281c51c41ff8d16419c17684eb0cb21b442fb81ff1bc536fe62184eb05da419c32d844f0d161b4472590f30a4e1ae42428dbf24994b162278441258949361768e4b0a4e13ac295924d25554b161f8838ca5574aac6e08c4b0366393a955d2ab035a069c61b52aba556379a961d2c31bbe06a462e52c3835a069c61852bf9c9231140d98dbaa49b1a2c17686b9090a0694833865b089e1b447c481a30bae01e41e780c91afa47f661281b31a5d392e0d284eb05da419c32c868b1bc71aec35b863b249936fe95b85d698870bb4833868b0da24afc8384c2d9b7e378c62181ab1859378e0d891fc9b7f31846f181a91c95312662481ad036636fa624cc49034e30d2960c31d03fa47ca760c1b11d814afe2c1858f24de1aea95ed0670cb6080c0b052bba4de1ae295cc52b0d6d4ade05680c3079d4ad6003801701c14ace2f98f92a563006c0068092a55f420c35d48819126153c44052ad8a56055a88ec4592239406e146901aa55731940d48e4ea55314bc0aa42438c32090a8fec1b71b71472e0208152854b080c15250b985da419c220868b0da2440c8e586bb0e5642e27a8d1fd0e1104468ca81108e5712dc31c8f51202d090e85180d70eea1cac12152a78452345a952cc251b3e06c46aa52a3843634ba90bd2170cd1406e23085512036438a950c18b02a542c625280f3234e42c437d529f802e0392844c45d21114a7605285d6a53714ac0aa410d895e022c0854105820a11d40865299896e169c31c86b4a52f0efc23884cea52b0c5c1cb529389420fa426752918942438a947c04508514a36022804908454a2e27b84fd0bad4a2627585d68dab059c32d85450da94a1e04c8116a41f03a43278461061e483c942d1e721c5439e35d90e70d7128962cd859f144948369068780a5070b0c163810103454a0625184cea4ff050409f82c2a4fb11ec1dd475f873216ec1d8875f0d8549ee86d88bea4f3149c320527788ca12cc938d01724e2406293acf1f0d7549ce80c9017019e49c602380dea4df121c24482c8a3b30c3c8ec8f14a4db0ff42b78394a4d7))) (q (q (ReplayFast.packedGroup 6 0x455a6c5c3471b151d3e1af874ea72f1e742f8539589d2175a7c6c4651f194846235836107da0e3a7c0c3411f01480e1f6836108d6480c961517d8a52147c1c646ef8dde1b92335c7770ea219ac8be83769b17360c7dd8d8a89af17341f9921109ae13629c9d0070d994e461fa80a2a71f0d143078b30a71b193c1458666a717147c2b9538985164e1e0748fac89030e6424053858c2a1a9a9c1c3231f5a40b639d847f20594e0618d82c8a2530c4489452ed895a4bb231cc6390b561af29bfc54f07ce17ba9bec68b24814dee1ee809925bd456e1ee80990232456c96f537980da0e529bbc7670ee146de27491b6a6eb3a3c11c8dd6a6e713bc27b8574a6a713a49a9465d89ee140432e922aa6e313bc27b8572963b13dc1a084fd06862c72278c4f109f215d29b7c18b26952d1e5908aed044e2d1a8c4c04923113ba62a78ee8a6db36fc1a9536b89d613cc2ba5369808a05629b3c527157d4d96022933ca6c7053c13753618aa235a29afc4f109fe16c29aec15f02c2015c2a3535b88ca3e3489086aa908f0f7418888469f6f3fd4807447189da3eda1dac59f1b3d0ebe1d784710769444e1c19112a6b3033c1248214a103117484053578a52161c2d653558b363ab29a9c4f30b594d463508f00a69f0fd41cf5279a09649e2599c68516654d364a0834712554d2e29781cd264d4d260e785b2a68f14b4021835aa68b15ec7804b33966644a29a1c1d50b6510f621e849aa683149c2948428a09713b427d85ac87430e848254de387320f6c2e18de30d914cfe1ed820ea67b14ac0ad47c78f8e199a0cfc19f05914cee2d082df0d494ce6297815887430e843ea533787ee0f42198c3311af94cd634586baa6670c547955331a412242a997c3630a954cae18a833aa6433b1473081af1df544d630a85a122694c1e1b0839c87433f5c2ad84ad08ba1854208848107421a8a92ac4eb24a94c0609d82648843119c21052f9850e241a97ac60f0d794bbe3d0873ea5db0b541918fad0e7611fc7eb82d50c2e1a9a84ac321212a1a92974c5bf25be1b842f64b158c9a16f41838b14a5bf16fc92252d3a12a0c92961c46b07da3f6295fd15b07794ace1848fad08fe3f9a950c6a9235711cc8d5406788d60fb41b0838d072a00f403352838b361a923e3c7c70d4549a693486170c2a2902934ca470c3229aa915c341080e1152621c59f0bd9281e6218555140d48367c9851f163147ee27584f30af1479e94d81550a5e1ad28eec64d2125475e1ca838f104f148c1ad44818806129c2404825904a209c0104fd39fa60dda332c665085a19aa423c64d0b761b248349244908b21144238020a127118c25383470c32424a8e2c3f1227d469e2cd854f07ce0e641af912ca31f0fd426d843f08860f3c8c5c49702414476253918ea1cb15442a788d8a037193c80d4abf8b122afa807c651201d42de24f911c94fb0fa453e5011846e4b7a7ead221127919ee234867a9f9312948d34f798a724aca0e2c07903893ce601d92a08f1311b48614149898e1e2209ac13502911aae23286aa893304bc24c4e3184c648aa6d9c4b522752eee3488b7d85e241925bac2131ff52d961458fae9673117459c4b3781ae2cda5b1c68506123f225a9c70f02292d361e983d106d249a259ec4cd07d61e143d085f08cb3196c32c8695200e1b421e5c4051ef1020624d808107951ede1cc87b68f730e6425687b89673439423f8fd4966f127c22c8f38966b0e64969485b8c621ada429cb3510a6185442d4b358c32185c44648518b3616844284b338faa3f5c351475f87ba1d7a598c4650966405a593c34309fa0d0427b83f5164d2cb619f834109ee13bc23583fb071a0e3c036857496132c245dd817502f636ca593c5d507992c762ea83d4961f062c0ab4b0b8b7e170c44d4b0997e638c40b68dfe910322044484b01a5864afa57ec6c515f710dc0894af3828630b40da8c4885770aec24d4af18e0a042a56ec6910d7521fe1ed83e510fd2b6e25083db073248348ef4ad987ee2b5256bc3d923ad2b561a1834123b92b3e19f834123f52b2e0c690b695830634994442388d2108a55bc2d3156d2afe0e085b0956f035c8084ab3868e21a2557c887068e223a1cec09f073a0f3a554d2d10b5a161436646ab8966108a2b1c56323151a9635284730d552a862ce85ec953f12949424a9d81e64be2246d1e709a5122e38887dd0b15113602181678a520d6a0a3c48d0916051c974816685cf131426481ef800a001c0534167828e11340b381ef05ce4bbc1998a9d015a2b5254eca9d155e06b457d4a9da60e2b5457b80b1153a080c469817d02e22c0438c8af083df059c0f782e795b602d457e41ef865e4bba0b3c167028e4c1c17381ef03d6113659a8af325dd0b9e0b3814725da2c2a0f7cb3916b6078c0d681a7035e2cb45678b1d16ea05fc9564167828e2d3498388eb02ce0cbc0f78b7d03d62cf20f9c53f02fe14948e241ef898a131c2ec82050bf6234c0f981ef03c62ccc0b98b3683e72c2497a8a9e83df2cc426284c70a8a07ba0b3c14702ce2cd20f7c1630bba00149954167a60e2d3447584c5098e07ac0f18b63164e17641029312828f2d34983821709162acc98081ef25b2162497692830346084c0078007003601e40f9844d161e2d4c56d8b63158206cc0f88b2702ce057c2748169040a) (ReplayFast.packedGroup 6 0x50de1ff911ea86b16247c451c38c4e470aa09c117022a10bca0952978e1a4a5c3b3842b078150ce25184d2854b0a9415152df87ba4b7a8c7c12d231d15be1fe856ea23b116c88e509ba13a426a5b1c4a316c543c632890f0a4d703ac93551a988c646a27f7d27f1fdd50c6128942f8c12191a794c0e91e5148961ae83c2a40b11bc2b586770cf215bc14f51f58506481257dcfad064611fc8fa873a89773d4c7fa86c70d9211fc57d443186121ce43a084bb1fea40549128430a0071a1416a828320412cf62a98b3c96b7400c26949df93be2d6aa16c6850d5150ae16c832489cf139c30e54298caa430c33b856d053d293604c8a4c877b461c1de4f298ca23ca2a13c59d0d5150962b58390a84746943ed52d586224b52a10c28711f91ece23087b2a60f0fc498351e1880e4782a0fc54f0bd150766e08e05036230da980c14126013cde79b86a8a837167476754199d8a1a8477d54178e8e1e4aa0ac6150cc5504e23a84ce8e631cc408b52978e1a3d4c3b3877f252d50461b3877ca0f3186485190790cc9503e1f590b381e6129485984ce9c572fb46fa816d1c5550262a78b3ca2a70a1c327915281cf039c78c517588ba035c14391749bc712846f1537ba6f61dfa922c3db248a4bd68c384ce9b17193c14690968e0f002c00e80de87431c1c1d09409096a41ec7a28917121e0f9c2a7940f123a4bd448883f50b6e362a97ac64d08c6153c1f3839906be16ec7f0912d22e21d942cb859f0d061ddc475866305e64bd2a07c4b51e8a243c83d89170a9e0f9c3458fb51eb2137c220891307ea1b343a989110b72183c1cc835f0d6a165c896540d88c22a7aa04d4090e0e42a448a536385f24d8aa05c103075d196634592990cb1502638388a888ef0f9c7f085bb07320d7c3b2917108ee10e29f9d0190852119c7af46598cb21b3a149c8d7052623f29f6c1ab1a9146ce327828b23654e2e7f393fb0645415602280e48e0f0a2c3e987069e472c1c24d49c39f7e26f69c58f230d691c1e32f870727e61cf614888a68e0f41549f683a1060a0a2c17883270e7a1ddc38389bd0c9e4142383c4630e0e153c45949bd86da270c7ac936d226226f2a03c3eb041d4f2e21f83ce8f671ecc9e587bca0ab081c82a51b39e4246cc82853f986be4b1c3bf91838ec2460a383c70727f20c9a8d8d1b10e8150160228152a76b0d7c1f093b4a0ab0a2c32f9054a8070a4414a88d4a8032ea4697816d1a854ff623093fca7ff03a41808116a7fb1ce43a093cb9fea40549e553fb8e761bf485253f98e8211d48d853f5a57a17ba9f6c3a127ea4fb29fbc28b162941ee25a907aa7eb12d47a288ab214303cc074828b21414fce1518d6ea7e33ed42209066a7df183c7c653eda75a22c4079830527de0a5446f93ed05ae07e447953ef8fa622c29f6c3250e761bf40fc93c911e536fe6df835a86530b4419453eb85ae4f221d0d3c50742246a9f4c4870d9d4f9e0818c24a4b30c4408a50b5851a154432790b50f6641d484b43a1a4b24f9c9e289130c2a0e8448b875327d10e8630a93c5115203cc1ff83a1123a4eac8bf84df0882243c24386cd0b7217343e389108743130434283a0a7d348e448753e79eb249623a7c3990e9d4f963668b75200d425e074830b212d4f862948527202d49669e2925912291cbe074830b0e5e417292cd25927c14f8e23090b327714f869e288a8a7bf00fc070537b8ec24dea9bcc59d1aed459684293c922ca46aa842c4b1210915be22784410ade4de2842c2e30b424f2484286a8a7bb07e447553db8a9e1554506525988c24ee492c877ea7af4f5c3de53d9a0e211529ebd01527814f561b280a6a7a718543a95169895a45a28cdc46323354f462a788aaa18b0c948628108a79f00a40a553cd937e0d1c4d653cba44a45029e2c28b278a1f4e07987a9860203a43e944e789ce1ea29e4c4af011604229e3d0bb0ef54f1623c88b6a2af455c19153a5a6ba4e3e0ae8d4288f34e9c23c93a511614dde256859b2705053628e814ca1f70bbc87d47c7868e4ddc8cf46d987564e3c3514479a74e11e48bf8f59115622bc1a386151b1246d46d1447985164e9c459859b095a193c18080e908f222bc22e86150f8d11e62db83d7096611942608f4507ea22ac45684630a9e19ac1af870b0db211e4089470f8e1e044a9e1c4d70b9a0fcc2428487079a4a8622786cc8e031c04382875d0f9e4a828cfc3d9233d4f0623093b8a10312a484053bf87c217ba9dec7a306494eee1fd85b6a773128c87153b7894648662309218a76b17bc37083c0a1430c143e947bfa1421efa9d9c4751f59455e8ab8faca74b12b423093a4966b026459a53b1895a1aa423d83aaa75f0c14976c2d50c2e0a44976832322af1cf421791568cd7153c23187770cd610cc82853ad88c212849d2d0e30f161d0c14593a4a7570ffc270475387ce1d4a9d4c59b13854e9e16d8b64a74b0c04193510d87b644329d0c461051648129bbd37727414e8e1a393a08ea7129c1a3854f0ea54e8622e84a708214e7e2fb86cc9dc33b849cec52906a51d4e2318752a73712b416c92308c7718ec3158506a37b0fcc888510988ba46f2860c3e72181362e6c589129e8f11ac1f684d88ea710443b8855b0ea61ed48844f1b9e8e199a2c9c593073d1f1e3e3866708fe1ecc7a98f1aa7330a8c65451578eee)) (q (ReplayFast.packedGroup 6 0x53e62cf85569a5353e460a8c0f035e307a690cd1b1a5206bc690550b881e36229f6d50b036a4fb2a85cd51034e35da7b8c5ff1ee153f60d894fc974f2e9c0d88b9a961f00ec58755099aaa06a46975507889e19daa82c4fb0c8d36760d28e310f5e097c284852b1b39540e1398d30aa0309740c4929a9b3b0694a518025008a36740a9816902fe53fc0d88d93233a34f429b804f24921562a7fcd5129fb0ea46a554f7831219e28cecd9306e636126cec1a5008a46746ce94f90a564d940ab825b031a53dca7d86611aa606b46bd54fb9a9e06b46ba54f79a8e06b46b24d9d808a1ebc12f85250a56054c0c48d9ca33b01140d281b129ee354c3d7825f0a4a054c6a781890cc2351a6cecd9d233a364aa7cd4f71aa206b46bb54f7837206c46a454f59b4636643308d6ea9e7098491454f181e60b6c25293bca9cb3d5c21354b988d60fb48f691ac8e9714741a4874b02694476a72911ca51f0124947524185ee49029fec30929711e1e32a8786864f0a2c9fe8326a9df1174839c6150c9a41ca918c4b105c648c2a76c28b05fe41baa75c2d7064153a625b84250c5e4b3c35a80470f91539e09983a0a7e30c649f854e58ed61d848cf54e38caa4572a70c1311e85537e0988f58a1df43bc35454dd8ae25312a6dc46d025e1382a6cc6551f15535e097907ea11f423c80c54d5896e126a5b1c0f316c5534e7a991c0a9a31bec37e8ff50f021b14a67c42d21c5511e2e18da09e3f3c7ca2343ad88c618541d654cd860e378a1cfc58d073d532e21793b8a993148c33b54c789d214e43238676a98b11bc1ca51d38a5e474aa61c65527d23d0a715c0fd0d2e0c641644c31986237dc0e68c74986307540e78c309b5b530c6d681751c55530e0a1817b1c55530632686c897a3394c1b98bd0997338bc0f88cb8a97f147c2d654bd9da2393c0f28e1ea97712a430a8fcca9731a1416c907d228152de3079028a96b3d5c80b53cf8e5a4f16318916aa0530bc481448998516408242cc141027e0b32421c843278a2262429c85310b149a65598862913b49a453b8a690c362912445c51b279d216644588590c362272a59c5bd0b8628aaa58c68505b63f9aa57c2f10d7d52b605f80ad024152ae7d090bea9533a446f3816b1c3d1a4e2fd8692a94f03ec0905351a6a23c12a52d35d1c3d4dd676986611d9533660bb81711b511e3666c878d26e9370e11d8dc29cdf08946e54dc59cde087c11a8dc49cdf373c1148e6ea947063482154a1a5b21ada0ffc31503fd067e0108f77033d47fe2d391fea93f171c8d6549d85a60a0c7d750bf895642faa32c2d3094a3e8a313c5070aea3cf431382132345505e013850d06e6103c1a494170ab14e4e0c49464a5af072c79c52518a2e06dc96b50f3825e494235fc68b096a512c35d86bf0c5643cc9c9549b8ec23fd482d84330d85526616e93c8a92f0a34397542789620b8ca135495a91a438aa49c3e909a5524617193c8a91f43cc2fb90f4a1170a0c845548d9f6e1dfaa45c319220552261679062a90f16a4a23548588be46c68d88324a9070c14a40c0f305b61c3a9bec2f926f9418e1459062a8ff0a2c864547d8ca20c0c9c5547b80b2058a7d5c65522c10c7e17f831f1f56517a8a7c65528811a4e7de8693232110c639c84310f463fd4216914e897716f425d54799d9e379c0d58e4ea8ef12d4a3ac5a928e71a4417986baa8e3022c63250d3861212ec869538785064e1a9add0150ef51f0e25987c326b551be28f8678a8db1954369546ba8d6333c6bd82371ac951aea358ccd04623352a35c22f047a35b23d6c5190f5951a61c18352a8cf06942d847ad881e3dfc3d68620a8cb072c12a815480af05940b1805708a93126892831a985b301406c8c10985330b462481b9035e30a20a5c5110295518e6be832d1b0151860969238a8bf0264960c0e9022d44561fd9114a57f0c3c6d75069862e07fa07cc0f902411b761fa9068822b0264182811525824afa06cc0cd081e181c06c86dd0c3d5176a2e8233044e39d2a2eccf7043633aaa2dccd7044e358aa2cd45928b6338c1118dcca8b708e41108ceaa8b3379c67f82271cf9515e5f283731d79094e1298f10a8ab0e6c1ea4af195e21dd27c9d3531f25514e0799004a42f118490b53b78c2e193c9db54518dfa1e04269411181e611842528110a5eb185c9db52dfa5ea4b7aa27c12d1e89513618c80fd22ba3cac229914302514da6230854f099a3ec433152c5807605662928158a533102c20280e4a11b12dc94c908d0d69474e13193689d1f013473dc02500bd39ce285853706ea179c2ab4de5a146035c3ba87050209375e04091d28dab03f434b901d22860b22076c6d5258a03b40944dcb9bae372c73d822d1ce5375e6eb8de504363a3a6ebc2190442375a1e0c7611fea0f029f7c0d527dd07d60ae81f4a67317348c945858b121614164402d805a040c0464d2d84ba4ce2691cd2d198a103c691544b8d164032a24c31d05163c5aa23c2f910b5511625b868b0d69510e68b8eb1046638228c7c4050812191a8a8c31d07410f061e083bf08664542834c0a5231e04b42428489079e1b2e2288120886f045c08a8435086e11f423f83c320d21b2aa20c6970d9950fe0e3933ca847508c8074cd999da33d411d8cd8a87b12dc3179026a8770c0c83e8ff2a8730c0407480f30e1d) (q (ReplayFast.packedGroup 6 0x40d413f46d7802a007c077922a8d9f33645e146218616517a30fc65528da4754367461d898e4c4c9ae84912321181e02383548a8b0344a50451382c201540af84f7000a049a272c3ef2359138e94d92a90d6d135e098923e86934aa49478152826b1c5c09a432d87fe4442126c4b70d16439a0f4c625200d079e26b85cd090e46420c1c36d273a2b5a06cc58317b101860218f8680a7148c8b940278bce19841ba817d09c5008e36b8d2f00a6362403080d900461b5c02481a50a62056c1268f57036205fc01381830186304c60882731819060e6b38d5b04e634e2013c1a51eae05fc0c685310092056c12680271aba35a41398d3a804f06947ab817f0a622c3c024815b049a085c0b494f30f5e06c42f3802703061b8c6638d411a660dd427187910e4a0332013c169004e2e7c1968b9c804f0dd40278e730f221e5439286e9004e09cc66680cd1ad9009e0138cca80c303640298023035e165c0d28d291ae235942988f57161e47340b4818d02fe2e846ba8d37009e030c6b983751ce61e5437482731ab2093c6678027804e018206cc053004606c40d786d70b2e069406c8d210db635c206ccd2f01b230643b48f5681b309548e681d70a623cca029c02303621b5c0d2851300a6036469782550312528c0eb8c1c81b31b5c697834900a6144c01181b1034a07a460e8d6901b21ebc12f84ed03ae05fc69d8f1104e6357206cc1a5008253cc6cb8d6900560d146688237081e03646ae824d29ea079a06cc51501b107a61a4802b0a26145401181b1034a14943d784e52946085c130824d03d2308a272c1a5158103662d080d88693014c01181b1034a1bdc1a48b8315822e921a4c1a516b202f460e432d84e6060a0f3c9090df2240a029c05306de0dcc01181b103ce2e0c0638c1a83d3168461641e7817a030c5d140538692144c01186f70362069427281e7182e0cb41058053181a14dc0f18bff01622e0c01581750c0d014e02a8bff03d630842a285fd00a6058a0f3c1e103d2079c6068c2125c22ffa272c1a50082055c27480ad0186024c0078163074634e40f18c928693008c0d886d7069200ac2728c0b017a2e5a272c1830362062c0f1861e8693187429b84e50a26008c0d886d7034a060c310818902fe34d4606804129e635041a48217046e087c8e68cc71a6613b478846218dae008c0d88c0b0746030c692461d8dd6188401181b1034a1bdc0bf8c0d0c3a323a37bc6d71a5d1bae0b48513004606c436b81e30dd61e543748183009a017a375c1690a2a06942ac8d2f0dc706240bf8d35181a198402094f31a81060e0c18b9902fe2e5a0c1c18303163462310c169004606c436b81e30c0e187c0c58d2e8c3f06945cb8b831722187602080748c0f013c924851529f1144e01181af1af90d26330851502fa16842cf861d1ede138a011c6d70b2e069468d862106da144c6a580231a8e0d2469480410312181c0a9825b19910d260118d470a26352c36b8d1b031209540eb86e28047144c6a585150c420db436b8d1b0b2e06941a480231aa61bac30f815302aa011401d852519922e6c6a7823702fa2352375c5970a26352c69483a301863532303d3291a9e00cc3034023834a008c297861f02ae010469443498dae346c2cb817f1a620d243bc802286931b5c68d83491a9206346a7817f1a6214dc2898d4b03162e6c31081690502165c6a9912304621d1c35086610d6e295a1a4c1690a26352c28a862106da1b5c68d8597034a187c01194a325ae05fc6a98d4f173634c4330853729fe1564a0b8c0f0f26332402083488c3f187c12f80331991144e36b8d1b034a14c42898b0f1735144e3758d470dae346c02481a50a62056c7ab85131aa609446a2817f2a051bae36b8d1b034a1b6e0c48f568a271b5c68d81a51eae144c0bf8d308a27144c36b8d1b034a3d5c0b4862106da013c36d8cc9004e01843758737031a353c3308f828db71b5c68d81a5009214c436d815a8c431b5c68d8621183d1b6e12787488c431b5c68d86db031a353c0bf8d310a6e2e9c5cd850b0312351c0b485970c42352437b87471aa61de6128874984e635123a3c21706e6142c33086a1282e15646648793049e1de497f8d448def165c36b8d1b174e1b6c0b48189031a353c285817f1a6214dc3108d4917360dcc6a380231aa608c43308679149518865cd837300560d146a381a50c3e008c6a986210cc201146ce8559181e1e4c1a4c7470691187e12f82611992354c30f8f7e8db71b5c68d81a51eae352c36d8d4f26521b8a36dcba717361b5c68d81a51eae352c2cb83730db6011471881531aa6097c12d8d491a8e1a840be86b714251b6e5d38b9b0dae346c0d28f571a960dcc0158cc90c0e1b8a310ccc91a8e08dc47f461f84c2354c20786da8c0f3d5c6a5851500824d2c0a98d53042e103c7bf87490dee1b6c6a486a10c42187c33086071a8e091c6a246db849a09546a286db1a8d0d2601583730692103407280171f2d307e7af8d4a974f1b5c68d81a5161e14c46a580bd0dc70ea46074139830a413a066c0cd02711b5e0d58d54804706949548e310a5e48a48e681690046012401d8c1f174e528c0bf94fd1aa2334c6c2919d1a7a04dc039833d009e018437186d7019a3d9c6af4c1f82d2069460f8c191706528c0bf8515183a30341b9950d8a6e013c03086eb0e6e) (ReplayFast.packedGroup 6 0xcfc1a0838d01660e4a094c1290fc9295e25b8d32825304a440a80a70ff61fcc32694cc82531a5c696849d063203f405384610ff6458436884530b7204a404a9244913f0f6c7e9489785da1ada443c30729750456098917e814f045405387e490bf0b6c7ef40a7901a225c23684c3014e217c4438d3b10f9226e0989436910f20347e2881510bf225c406885f0d821fec27e84f7026250dc2e99446910b04c491c485f814e1fca424c4c30686101c25a9158895312a442440a78ff6026418e880d112e11b4261885f1a76005427b801b022a029c3fd84fd0bba0c6c658883690bf1fec04c8301063a3c8438887dd10be3fcc442881490bf203444b846d0986045442f8d3b0036005405387fb09fa13dc2ee831b1962227a42fc01509ee006c08a80a7112e20343fd833f001a13f400f92cf096a42ac07288850bba0c6c6588c89111e035c42f4885912e130c69e880c91070c3c32893051e29212616a8d5a822b045440688491006220c7e4812d1fb613bc27e89bd0b5a1fec19f84f70932174c44d889f24722abc2df859b1dd5220e4de87fb09fa13dc36085d3137a22142e18882910b0f5c1ee94db10dd220e0968fdb09de13f44de85ad11060feca6d8ef910de166c43d4883867e0c3444190f10d061a14696887b09660c4c44683471da9220e4318883110a0c4c2cd8eda909320343fd8849110e225c7ed89bd0fc212bc404881105b62e4244bc1151005221e08a812d100521264248fab1019212608a880d0ff613f427b84ef112e26f4096889b0ba63f6c44f85ad0b7e295a08ac80d022a21247d58814909328ac3fd4115901a045442488870ff60f6c25087e51f8a21bc269877f1ea602649ff48878ff60f6c3f288491f06226a424c7fb07b612843f2937b09a520f61ed8f82822b20343fd8acf10fe045441e8887229e170c4244b358d0a4e6a443c7fb101a2b3c43f8115229e2b3c443845f267e1dfc3b08b34907b20f49fc8acf229e221e7c18886907b2b3c41e4115959e21fc3fd85b9022a20f69fc883c822b2b3c43f87fb09fa13dc08a8fc50bb904562dc93f909420e645679047022a218a823d3f91041363e22f919f0ec2363a7e9c5c3077712841cc83ba9f933eac43e4fa1875231e27cbc46f07253e0e04c85c306224a5c21b411581e604522c5c3030b151a7e34f90a49eff026492c4cc381fa43ca658c5c3061a32c2444c6151111213e04c8cc2909b21342a78555109d2136441855110993dbe30a8d9c9e674a4c8c3919e9c830cfc006801f0d562cc431e80de955f04b47ac8aae9c27381464181a91cd137263558e311661370e26581329b3b1a9c7eb90d895670cfc8888ab318d5363e3bf933e98530f7c8594af395e630a26b4cdcb1ad2370c6e24d699b9608c46e24d67a32a47026afc2331aad35166ac882b096212ac6a24d59894635626aec5bb0f71356e30d8fde9ab3129424f8d409aa31bf49f54acf87fa2b3a6a3d2071b31223e19f888f259e227a6a2c33f112a4b3c4444d41867e003400f801b002a209496788349a7b11b469dc6550dad34d625a8d338d2234b236bd1610dad34c618190589a5b132407e91e0832306449624d21a7da34822a2c12b0a892a761888a9c988330ac62081ab18a933ce34892ae99a716fc5334cd183960982663c2ed05d616ca12fc04504be054a445c2351115329e23686768f730d7c1a387b8992714bca18418f831e34b2647c04502ad30b6a7d8c1c981f116c2a79414981b4ee42169126981716ec6d04bff84ba4ae40ab4a3d9b9233ca51cd21503461fae27d82148a27234c18987eb0256144c9c74a2f807601ba2a2c0fd0d2240fc18982ed024a0cec1638545059128ae32888ef861a378a476c8f908ee04b47ed8ad70dba433425a93f1149623ac17f88ed09b60f5c4778a2b14762e8c5174a2ba966302ca608a2b145b1f64509c767233d23be51e8a2d147123b60968a4b11d64fc47ed8ad70dba43340878443224a02544768a3d147230345ff48ed981e284a3c9c28b11ed1d2634894e888ef11dc09888bd11d623e44528f210e161ddca4e84b511d21d2447a8793218e23dc22b94b727191d26a4e88e9096a445447691b3215623da23bc8f9117a11dc7ed88f688ef130483d8fdb15ae12d423183a109ae137c074864f11ea23bc2a784771b321d2447d4a2d9b5e28b24e1c68b1385284e51d8a2f0a9e284c9da4c1f81c633da608c35f07c216ec93e9146981f303c45e812d15ad211e04c8846981f23d445e8c0b0dba0f8447744e78a32139a606c3e10dba28b2605c307214d2ffe2de85df0d8204b436e80b90bb2363a5ecc12f1eb12f0ea0088d2974f1944a664ba5a036234a5d1c35f07b216fc9bf86e120b52e8631b8f8c973f1a1444c4b9d860203a4a404b9187ba166c342942d170716eca4d87c495af48e447646c7a0fa1b1a565c5bd2291295e2cd8f089497411c83f4a13876e52cc2df8a3a937b04b4a1b479391f21c961ff8db287f311b483583f90ad63fe42598679089e1c923c8c6150f8d1de62c1939523011da694692288e931a2c7df84b520fe3d1422090f50bf226f23a3ce13194e078c7204725871a531437bc52d23c51bae227865322991b8e22d834707b20d7c7e940dd8cf20374889460981e63f247d08112858b0b1416642538c12094a130c26125511b6e565826684ff))))) (q (q (q (ReplayFast.packedGroup 6 0x24a356c40529a9183635786ad0c1949b61fb83ce8c1b18348654af181ae12ac57890a2a4cb0f9c1a383aea493029499b524588c2133a214c4b7085148fe06b89408ed31da480b4f8f8b0617cc7c750858012024a671d45d210a338a06fc007253d00e601c80dea457510c9158235046e338a915ccf7047e3762910c52f2399364e01d81529b0b364c6c2836f1b19481e19b8d9ea40b193c9b451e384ba4aa28f0cfc5062a15d47b5865b0da52e665cb816f173104a6094907ea3ab116485951c981fa0b228e0cdd31ed617646e99202997332e477e460b8586182c164500b825a3f6a2f4d00b0bd146fe19287390e8230367fa901518191efe14587bf0cd146ce10d821f1c11361e0718d8704cd469e0d191cf0202126a8cec289230936de62081b1036e36da6ebc4471bad25f6396897ca1ef11bc32a90f6a03f2cc480f8f8ca32b0fcc88f4d838632360a8c3c8e311be36cc472518591ae0a2c471515f9ff211bc14f82590ced45662fd85fd07294536288817b1e1d451e45883e91165451645985bf115944d6027816d00bd0d6e002835a963313a458c51239ba60362879c6230c1943c609f82b925f543be292818d0aed1fde292818d0ae91ebe3fb8c1a83b314ac0ec87aea1cf1294a288104a1b311f423f90ef07613f567ea922108b22512853c6fb085e534a84dc00522bd42166ec821d1b9941de2bd8ecaa0e7035c489505b800e4512827c469202218cc33b504783c2350a26ec48709b94106230861727ae4372808c5230a42405a7fbd2d30d513f7e0998d7c9fa7195423687890a4219fa0acc04502b138760f181eb1c39372e07191be96cf372c5b38b6e9f93148ca344b6995ce2ddc2078b688e4f0ea45aa4407827e102420385890a56141a379c6f30e4d3e8617788ea9f0710148c44f73880a111421d8167273a00f41ca4dcb874a372a36fc6df03392b861398ae09e6f09cc5954ef9807a059a76ac51102de14dc2ab4a3181921362511c61b0c2e28c250fca230c2a287a752c5f70b06175a740c03f253139be3578e6e887b10ec21e4b6787522d9a737c527231d374e27484eb0ba9372e1d38b689b8b079471e4dc388b641da67ec4850799314e6298c711dce0e9c7764cdb891e0f32629cc531df60e946414c5387463e82628cc5318a231523c6c78d1b86404466d823519f935a66b48dc51b9531461d18c509ad339bc6b447358baa3e6439a4dc38f1a4044116823119c1369e1b687c885770af415d4d87819e0382107c20f09463cda6c1c0fd2391359e1a991b52991357e25184611fee45223d6c615274510c61848430806700cc3d646d586321b526adc12b252934f60878dc28dc7129c371474b806a1d2a3e1c4650f85134625084d09a77071c7b9488b82ee222a525c12f1495329e32a8ca6819b08ac0664d2d8736527a0c3c18715452c7658e80a6964f2c9c053418f8076063a560c1cd1581076e0ed92ac8b2702142c94ad595aa029a56ccad9014d34263c784f31f1132c6053909a99130ff49024c118d2e4f92605c4ad22692c2e1ee92e89567117ca034aaf80da49b2149d403052525b62528d668c1303a430448999e0238140bd8bf89113011412d8152909f010c22692650f9121366e981751b4d2126113822b1c11048e264849b0892048a41ec4eb2a0920269538ce2824f04fc003801b00fe049a3fdce811a12087475247f79b1a0ea46c145178a2e4b6a3d4cc791df606dc6fd46f5844e357a376c6f50dd919760ae896c8bc736846c885e31b3d046e82984532039044618980a524b503c616b8324814f03c440881110fe6029c08d93a70fc10456342908482231fec053811b0fc2045408888028ba7222444a411581e2029c32f850109de0454a6f863e822b029c32f85d3022a2cb22e9c0f1014e1fdc19f8b310ba61ffc19f83470262361a2e9c7ff0c2a204223bc3ff1b2103c608d87fb0ba611dc32e84770ba603c408d80a70ff60824436811188c20e641ed933f0efe1d8404c91850221197640f81ff105620f441b44778ba603c434e811b021e1fec25a90af28ee11dc958910507fe207c431808b07b22aca2e9c7fb01e2174c85783ff22221fdc19f83d91dce0d1c3ff45d38236043c18e94e7014d03c62e981ff01e2046c1d080a68ba703c427e84f70ba620243fd8c0b102904a622090f481e3029c08d81290cba2134145884901e21ea2426d0a1105504a609487f28cbb046c05381290cba21bc9e3882c8cbb04a408d80a708c21fec1f193ad2166207a094c4fd09ee07fc2e98809102a1fec2dd833f1dde046c42780ab016e32141d28efc8237046c094880282372abc44c87fb014e1f9432e811b08a603f4424865f165a4a2c80e8b0b109a21ec43791a710c5213632f9371040621346ca4aaf814e1f9432e811b08864eaa44cc0a70fca2abc07e884911312abe3f2865d10ff114c8b0411b88a603f4424811b10fe457444cc811102a193c3f0828b060652c232ec7e50cba04b4829465d8fca197443f903f0fe521fe09787f28cbb1f9409680a70cbe1f94264865d08ca115c07e88491e3a204417e8815051641cc3ff47658d0a0b6c44c43c18eca1f5c60841298fca04a40958aaf0626496c04a904122c2029c23087fb10fe2054107877f0b860f02557c0a7062604ac92d903f088602cc32f84f709de080c10485748167) (ReplayFast.packedGroup 6 0x23cc2e88f1e8e7f0fa42f6420f841e1ffc467865505b6232c46494e328820bf42dc83250b361cec39f8fd70f424a0c54985ea9023166c7fb47ff841e19540798305173a25344088947101e5104074949d0fa6456c4858281126a1e247e991c28ffb166c2f5420f88b24a443bf8f531e42232c1f4820e8d7f0b4c824420f88b24a443c08fd70dfa233c46582db0b364a0c107869f9fae1d642cd86bf2505083e34f820e8d7f103c9d84327927a0c9c81e8b9f16a62504463811129ce1ffc3fe8b65274e5274167893f0d7e240a5a9c8c70222436c49f8b53026645425a9c8c7060a03cc25a9477218e23c421f82d721a62d4c2dc85c3012a1df4496509f8d3a51dc476476585b63eb2193c93d207a2e7c3fe87ff0eca24e43bd878b0e860c9c4a0869706320bfc831909f059e0b6c4819201127d0c9e18383268ecb1d944a091c7825a21fa3b2c765219a24fa7eac2f124010286050805a973f24ec5cf8fd5207a24f414590a1118e2f0458a894097831a4425a8bc09fab40f449e94ed12712e7e49e903d12763f5449f82db238e2e7c4a051c7927e4e9c46383190b3604b436e925b238e24b27eac93f207a4e9c46382db127624e47ea83e90b3612e41078c5f0d0a250281ec11112250efe2f6879b0f3a1d847eb903d077d471e04a8b0aa1cb0e6c2ca4fcf93fa4f5c4ff4a8587d20f945424eaf8b3e23e2423d1c70f8904464578209022117761b185dc822304444238cc3825e0c4c78e8443198602e4270484782223f3c25a88c712763abc26b94e1125a211c49e4fcf8222231c49d893f21ca25043428fcf0faa3f5c91881fd11e14396098893b127e166c7e2893d247207f410190e50b664d129f6c3ed09c14b2e32a92cb15510446457820902223abc49c84af27cb24ec9ebc3e92845417e06480bf18f1044625c905f1272317c0888940a0733fd481c41118ca204ac08888ef1259417e49c893f118e03cc86d89411f8a3f5482f53c79fae1bf4a48847f24614ee624284950d714e5633c86530c8d4e3e29c867ea71b0c349b8c3331d694c7683a827ca22f0b4c18383250e721d047fa9015299e445a7d8cfb127194bbe7d4900ea58f0bfc936c15d051242f439c874120ea405413e90e2a4cf0b6c8df51a5a34a1d02880c5250a5e19f2528d49d14a141ce1ea80a6a03f0c14a784a9d894a2a727dbcfb70f893d26189830d1d693a6617f8e989d8f51347154eaf83fe250225dc3110975375e2de91d890ff21fc8294c5f8d2e2f025e1c59d1b3d2f0607e84c9063245846eb8f2a9527183c2a68ca694474bbc2f5497d87ce3642433c86712fa37840dc8c3292fb06d40db8c5e90cf31ec6fe81b31d8d21860b78bc08eaf164c15d46d98b761a14256859b0732526c3ab87c50db11b2e2de85bf1525172e232927927c2407a147c8e90b52242a01bc2070d9600dc4be828e8527172ca08428f8256029494b83f70dba02fc10085f70bfe4a6c1e890870efa0e6c8e7843f089e0da41b38163051e23ac5808293055219dc96585b50c5e3ee447e8e4310d621848978866852719fc1498eae851f0a7c33f828f1d5d1b2e01b812b12fa02941fb86dd0d96081c05f82010bf6528c93383d105fa12548e78f4915e62f0c4754a1f9446287a824c90b05b6229a7f5d3b911a9390e83988a89b6f0f949634bc391d2229439682d311f223cc8df88fa8d9700dc095897d07ee02fc30280c50402081c7aa8bc30d962bcc46988e919520b5447c80fd266e39c435b4ca997ca379c0bd8eca9797319476781b11c9d2f0e4758af30d97442c629403792fa02941fb86cb0b9632a40028207041208042fb85fb1eaa058c01b8f390082032a01bc037053e2f2a01bc0371a422f0a149c293124e0f94538428f851e4dc25e5c0cb00762bcc47588d317964402654c97d014a4a5c1fb938f272a11449368495092e4cb24bec0a526fe25f4892845308861b2c2fd82071fd6081c9bf897d055236da4bed37f1c86029494b80bf0402081c17d829f0d2241242e585c70bee17ec7aa908d01c632a48f386b51ce23ee49bd8c4119c625f2654c2fb014a4ed414f86b10cf24dec654504984020bec05283f7040e0a7c94b926707a2421c3be82ab090a0e6c21f844f06ce18348249163263a1812824cfb920914ee614188d6a76b4c4c0b2877ca7470e9c628428f85260a3c4714e43827605049bf8707040e0a7c67187ec8fcf0a243f34db7a6f635ba620cdb71c8631040d48dd4a72b029489246cb814a0fdc1e8877d092e1b2a9c7c0a5004249ac8c5d18b01454dfe0958110a6f70a4c78b537185262422758c691260a409a13bc15d04ed39d67588e751b9a08d474351b39b4608fc66b4eb1a36637641148eb0a6d3169c9679031008e43e43e4534b800a003c049524b809e14dc92553378d220b2a94bc343252d4c1624482ca9953391465481e31c2d4c061a08343079a029a7bac2111ee949f603c927ca5ff4b141e652fba06243e2974c43f2a0d4b168a191cf079d4ae677c838ca50f259c94389b4a55f484c0ab468d8d1a141a956c9090ad623fa953c4a71b853abe7578e4503ca385a346c4b70d1a18a435c529fa52e0fdc3d583d0a52f0d0493680a6a52b0bb456e528f87b626d225ec00b003a03849804481897a1202946c3e512d91576318855ca517125496690d0a10b005c842527d806e)) (q (ReplayFast.packedGroup 6 0x194483e858a8d3f116c8f74037882626f401b468985b61a147a740c18886114c33b403788261a240f3803701823c643bf8ff50f021bf434f855b09561f4406b865106063fc4364847f0b724fac4749475185212143078ba71b86240427288fe8fa33c643c086fd0efe3fd47e8860f18521f4416982d711d11a7e07e8691081a0c74318948705e245ac8ff932d0d6e1cb42d182d71da61f442078ebd067e4bec1a940c186060304497890505a6035c20680e3063a1a7c479808b020a1bf439d94ea8d3f0bcc67681fb053d0306400880301fa1034318948705e2194c47991ff0d6e0b5c04585a3219640c484e90f90886248c9b68347295a316a01bc0c11292116448682d31faa103407184ab063a0a0c897892b1912183c85b824107b6083449b80d3260e00da060c0fd0d22103418e8631290e0bc4329916b215647fc35b932d0e5a12142cb85a305ae252440a90cb2062022c56d90f9126e4db49a692cd18b603046b846898826079c255868906062d944a38459258e46c447281fb0d0d1a26255895505b62d4c4a4468785ae0b6c47c45c18512239a209c69f1e6a104a1e2caeb1a2a126c1e285d88827429c0f3869f11be253c78c878b0e861dfc7fa8459060e1a7425586511bae25b47f886c9100e201448388e10d121a1c2e086310536104c06a936311ea0b5c8d850a791be250a852c74312d9415e32891d891bf1a7c34e81e7214a237c7d482d7201e1f6c3ee901520ae1d0c78c90c903f2434a46fc1e7214a12ac1eb8fa905ae508c80788f30fba1d0c86481f911bd3ea68078fa914254296255894905fe116478c91b10f160b5c3a188fb12da07e44734d519aa21c22329c6910ca6084c8795057a02a3c6447947d1a14a3fc20cdc4910926066a2a3c4550a8e51ea273c73908fe1f42209cf190f02156c22c879709ce104a810d48d1e313f5606b890c9e9f0a248104415a436105225fc651097e3c540748f4e9baf035c549c2d31fa91a7e0f3869f12aa253432881e71526415c6eb88cea0af194418186dd0d961b243ee874301e342f407888f903f2239234fca9316ca1a7a792c68505b63c925b2c2db28751a7e0f38b9d11a21b744a782db095624dc5b28a1307ba1a7c39d4a9383ce2a4c16d8955128e3c643bf8ff50606194436485bd12993f56141947c9a6323244688d31119d333e2de83070d0a1b1a549ca93199d35ee17788f8999f0bfc4a68ccf12852a4e7ea8a931af53f567ea8a9395263c627eac9491e4b16f418386c69af7251c3428948999f116482c894e98530bcc91a4c1f8b9a421a5bac2891f5d2abe16b82db11d925b617f90bc901725b48c3911883cf079c40588c59212035c18e82a32892103460f480b918a079c406880b155e2dd4a57895096eb079c5578b75119a0b6c7908f530e72415c10388e296eb471c4624aaf83ce23142558aaf119a488c1808f210e12156ca408951096a40a488a860f1b86249a557c94b1782254418c812d0dba496c49980950b362c2a462c1e70fea23124b6c6971fa9231617f894528a62332407c0c50162496a3ffcf2504291fd643f80b5051d1bfe6678d71081e35ea316c3191e550b36052828fa2c20c64229913684d70c6407e82cc841f32a446941e7841e09ac23681e70c5a1fd4407828f063a1a5c8c885b929c60bf4a14829f0c1e1bfc480862101320e643ff870d0ece4894557480f841e09ac3fa862d051e538c17e81e708da1e248cb860f0a9a1bfc95686e312011fd6316831d0fea1fe6103829e8feb1a5c8c885b903ce0fe47d588bf1186429c462462d83ce029c23690c70906121c24491910b8a172431681e7014e11b41fc8789232e43ac307854d0ff21b8c3fa462d8c5a096499690088c5b19548b081e7014e11b42638ca716ea3ef4009801d01de32c2135c20f04d625b4407828f8d2e46442e680a7059e0b5c16982db0d7e0a3c3f6862d0d6d203e18e810f02661034071924318520a04a7182fd101d30a634b91910b9a19547fc921f156e24144808c2911fd25b6135840d01c6195418e91610266335c06b88be925f0a0c482480f9ffe24123f1c40d01c60c7409988bf01ae0a0c666426b841e1f8c13586310caa453c8ae85c50b922b6417e9009100253c4407426ba1ee487c32a840d229e457488e8b750b9a2b6417e826b050224bc16d80e9128e24a449a83df12d924be7ff831f125d09ae13591f88fc71f8c10751878b9a029a869c289230d237e14488de84d70504005801d0276038413547e38caa458488e87e305b6233a3f1c65522c2457417e87e30502434a88ed14f0b9a029c34b865505e218c485591ff09124cb460850d39ffe23223f1d14f0b9a029c32a91610b92171486986790fc64022869c5fb229d429e06b911c8dff03cc85f90a70dfd412627a8f1e8d2b1a548c85005891204827fbd2890aed3c7e27d85d6841f3eac1074b6585fe0b6c50993fb1021020625c808096a711648718a938f161d0c509c2ff0649279ea4e8904927b0b4c16d89e68fff3c8455b893c841f1ffc107493d8e1a240450988fe8bdf0fa42f747ffa2060bf43ff8f350956232422c90e30f161d0c85e80f1117607e445e47ffa2060bf407987ff1b6646ec1fa949d01d2241c8ad89008fff03cc88182fd200a03cc88182fd2326250c4018801293a03a4387890522b60b5c3188b75125e) (ReplayFast.packedGroup 6 0x293c4fd82d301e64e1a2cac595100e204c46e8805094a1e8c218848d12da2382246c4a509191e8e07984a506021e8c85e88e6900b237c46584a51176201485e48df860e234246ec8dd084a035425288df23ee3e8c16b81f911e9237e2528689129d237646888cb11b712949eb48138b2a201c2528813128224ec246c3e90919204e2528fce900f19543458807084a3e7412b9064900f440c17e8595100e231c07984a50f4642f446e4807894a18c414d94d921862a1422b84cf0efe3d4c79088c68b2b16544a488c90b8347dc4a145958d1624e4212906504ae3e7a0f4c655229e43dc2b781e886d71b041b5456f88d218cc2b28676851316542429025203103c622f90e2802707ec2b7828901e2004c2e089e70fa22d8ca4e890a8fa3527448645c191a2233c80188be8adf0a240fd80f10026204c40384a50b820b6c4aa8431153e117c494856f11bd17063e8856f0b822dd447245c196c617047d7456f8ade19ea3e8c7d112aa4bf449447d196c642ec3e84807919e23bc009880711b523be009867b0ade230c22f8d3091b740ac468488fa78e1e021b5c94701e640bc4a44013863a223c8a785c90b9a2b6432a84c708d21014a1486250c66401c009801d01de11541b587f91ff1223e56c8655098e11a420286370cee15946088013003a03bc658885f8b9a453a3f1c7e309a520163a0901529251afe2df93be81e307ec078885f100a03cc25286bf060a4ef2402c85f119624f4252880490bf251c5ce88c881e3204c25281fb063a04cc42f888f11b62554181843101e1236e07984a505b62d8c6be83010f4650ac17788fa911f233c16d943b11a1217e0fd88130512217c07984a50c6e407c4a683011e421e8c7a990bd0efe2394559829b29b224a242fc8cf094a0b6c40288ca9027204c5ce8946902707ec46447e9918e1f9ea4e89028e8b27eca4e8a4e851300dc0fd82888dd70b6c49f468987d22d6c7904289918e24e480f893e84fb11a431b908e83f700dc0fd828904f91a1e3438934851304b436e900b137a0a249dd8b65126a2534343c92906970c0c6d74289a0162d9449f427d83f600dc13e874505121a1c16d8813094a0c1c0fc926d11c90a261448813094a0c0c344834b121623941418b5321151a261818651094a1a24485908b0e721d047fa90150b16438c49a845f21fa24a2344c303094a40ac42f900320b20a04307845f1f5223fc483856f1f150d2e18e902b0d123faa144c813060e18dc25284690ca2223c140828911e223943f387e91f52435c470845f11b23fe42b583fd089e195c1c688ef06961bac46d48f1860e19eca1d8fa9129a15bca428928911f1944252832320564e2c39c874101aa3fd480a90190b161b242698485126a16e41eb80a507a1204e40982db128d204ea1d89468e8b295c3a240db94ae036a13ec27d10260b4c481481384fa24e41818651095e240c409908b11de1ce43a0892d1fea405405286c9252216e422f9087124109f613e84af1272223c16b88f1290e4f92447c27d0d2203f4178932d127219443298631095e204ca66948723fe24b485586b7014a121494f427d927e0c0c25789391fe61a2482c87db08be405426983db125a237487e892083f707ec13e8749825a3d6213ec0371f5625020fdc0371f5609f40fd4745884a036c3838421884a18bc25b8405099203f434887490d721ad41798f6926d2108213ec69d111e25244a0842501aa12dc06d84a5121a0b4c14182ff06461cec3a086fd202a0414269808b07d223eca3a894e81b71a4407e82f1265a132425b80fd080a1a4424d8425259e011c317846905e2194c8cc80db0f923da49f090310a0e1d142b080210cfa0214124933683f73eac01b8ab703f62524257890d05fe0a0c84587390e8241d480a90e309a61f4413e83db02ba24dc87e88e6985301241c841fb895e250423486371292255416d82ff03f61704473832316a7057439c931d236107ee2b6829b03f619f447d856f278e1e043e84ab79f5612bc55b8955129e0b6c4024ab79f562522509c1e31c3d248e1e780a691bf25b447248c58696109a409c93b100b0fa48d28a128e7f166c39f47e39ffa422a3e8c4a521c6117c4954765888604820f3d00509b500de0f380371189079e3e88765155e0b6c3b2803703ce51dc4a841e783f2079c01b831d233a252c97790988fa31f440f3803701e640ec4a58765081a1f8c18480f30d0a3ca23f1c95105e242bc49387d3a6da0d1c75e47d183ce1d9401b88cd060e1b743e889328ecb1f4c3f188050eca3c643c58743006e25b40fd88e2900b079c3b28f190efe3fd401b900f12951f8e16b803711ed1f4e3b281e708b212ac18191b08ecb00dc4a241e783ce00dc4a9455d860e3ffa209c0f31aa23c8201bc55d082600dc0f387650fc620143928813063a1c9409987d2900b0a0418e872511920c0c6eb8fff117e0b5ca4393ce8fc72344079831d156e3c844868709290e4f1437e93eb0e591576209803703ce0c743b2855d0e4a04cc40287e31027476c55b8904900b0c743e9d487278a0bc439682d71af915764688813102a2adc48686310aba0bc432990cb0d6d1d960f38037100a1d9446f90db11ca0a243e948df919e40ac403c28911751d9646880f312aa0c042e080e90ec920161038412900311648d844e78606431427383248fa3))) (q (q (ReplayFast.packedGroup 6 0x1b622bec013122a241447982f70d3d0f162ed83c5119223cc4a48013122a0bdc482879306261a4417b80fd058e12dc9c6903f249e110c7389272878b1a74476857d08da0f1417b94d7117e1a7ea1e8792878b004c46080130fe2247447e87f31b6612d426194770d2203f4210891701c6390c2de83c48afb1a7447680130d3e230417b88d1096a51dca3988cb0b7a3b442ec8f8f1e8e15f4765469f8d3e0bdc343469f85e651dc009891d122e16f447e891905460a1c74686dd0bb1176e2ed88f30bb623e4403801311d623ec45e88e9025e3fa456b869f0221201e47c88f711f6104c47445db900e176c17589491e922322403c5db0fd3004c48a47e78b3629ba3f1c7c51fea2b2a3c9cdcb02211c1e2588fcc8bb7176c175870711a20c3439dd3711af91c1e17586868bb7176c00988c10026246c48c891d09621a14328830d224e1f547eb86a9137a166c48b45db8bb60bac34388cf11a2104c45f4687825e35f2334c4b10c2e3f722edc013123623f448e84138962185c1868fdc86430a9c74842d78c9e0a2c334424180aa4ed20c1c2f30b52176a0a1c0a7014a4a5c58e40138026104a01bc685284d004e0c1801305ae060c183803705160c8439c8ff5228211fc3834013860e09040a1801311e61e4c4784183806e050c39d82d703061a1a39dc241028624e44794413927209040a188f308262322343c7f512910906120868727ee00da343c939028608044a1458b890a4922120c8070481105608794e6848324e40a189490fea23220c1c77b0fd21e2a0a1c807006e0a2c0a187e30305050e0a18183082a232c0c18415048242bc461414383061054465836d0b2a004c1938183082a09040a19477155e0d1c45f82f126da3af220ac03705161f8c20a8241096a162ca2789248b171b7420a803727ee00dc326873b12611056866824085b746d49ce86b4830700dc0c184150482004c2ca8b9f08ba050c45f902905fe183c16d4415825a09049f882410dba12d4a278183006e10544cc892a830716540098241064e0ffc8aa8441219a12d42c5868b27862b6487a85c90b8a1a1c9be8aaf215e12d481482f10c761aec41f818310751a1e0a188be8b17090486688d0882b232c5e0894e85b7193c1458f1a8483201c120424388ba185420a424184860b6c12088cf129a1b74a30868685b70b6c1008aae85b7090418380370486193446786dd051624d4169cfe50b15090e12082db006e16540098887064d0906403824112aa471c4674241848200dc22e86150c9e0a2c3f342418b2a004c193414393c61a7401b859500260c9c22e84ab01ae18641698291048208341218143042e038c6f282a519da33d417986af11da06dc51e49e3806e1654009832701ae1864148821701c60c7432182a319e926665d1893687770f6c1dd425584aa054a4a0c4ad172124fe9808b4c927b0c748ce4939a9da00da481c1751ce523c6837803684d71a5c13548ef8052453234cc699262123960e7950091bf04444cc43ef87de34b2009c65f002523762e485c50b9a029c28348c7a32617142e49339014e3ee2380c4ad0e01095612a8bfe83bb3a040ee46d7898e1b5a42bc45f1e65204e02e8dac875b0f641d64811852222fa403d0a1006d20167c083948fd31d0c83147e785fe3c6a3f1cb15006d139e8858dc8806f00dc00984e7064d1cee2e18a2d0b15139e39d874909cd1cee00984e7065a252c18e801309ce1cec466949d28720b3c3f18f210e221f7480789528fc711943458fb5222241941fa80b7149a3c5c9cc473b89ce0cb439d80130fc6488ca41473b89ce004c5018a0505fe0b6c39d47e38026254212bc25704b23e3239dc4b110220c9423f873b0dfa3f5c08393ef2505171e2e381a121c91c1e257808b21890f1e1e384548cb303f434b831910b2295c32c46898f0250ca273c7e300261a244a2870712a61294273890905a61f9c10088f68fcf0c1c252832523621ce439d842d1fea1bf4362847f2791139e01b8013064e12dc31e91990b5223dc04582d709cd1f8e009870712a60c1c4a2926712a11d16a47860115a91c1e34487f515b21d1401b8013064e0b3c16982db12a22eec3834745802650e4466470790ae0932375c341068641ca344c6eb094a1c1c00988cd0d12252a383c6eb0e0e1d14252801312a6252c88b89088e8b0c74009870705463c5c18c8e988e0f00dc0098b9f1776004c3fa895312a23c944a546eb80262512312c62f0e8907ee32a856f0c4a401c8a7401383f6004c2cacf59091b032488841fb806e07ec009848d118e46ec3f3448d806e12343759438891b07ec01b88c68027004c24687070b291f46967862f067e1d16234909d096e41143a284248e0f4b3c19f84690c5e427425b9045084a2eec3838745a6d21a448464595802612340fd80370b2a1fa2396ca8d233e2a0a2cac31d290e4f143968595223a104c04584a505ae139c4ff459585ae27ec5ba8a16891b07ec00980370b2a1d143f187a3084a035440287d1091a5194483480591a22a4c45f47e38f46109406a89e713ca2a4c50047a3a59e0cfc212862f096e11a432a910323261a2ca22904f0cee1ae42c18fbf055643cc38385068e8b16543d18745094a20144ff83030fc51e8e2ca910305fa1e8c3f184a5100b1a2452847e3894a27f44f183e90fc51e8e2ca910305fa) (ReplayFast.packedGroup 6 0x31944f18948804f3b3c06180ad017a3b146578027038a073472781e31c3e05fc7ab88f0804f379c01381a50356393c03c89cf012517d695e92928a2f17d48c043878eea3b42029c5e125e1009e6f38be516be2d841d18ebd004e05a4654816d070e014a013cbe50052145c38d871d0dd21cdc38b84e90a4614b47658ed306ea179c481802700be387c748804b0fce058a38bcbe522e60db402f804d015a32ba373cc6517ca14a41b686e70aaf379c5f281a5035203647278ed10b124b6455f8f71195e177c7658ca90a2214d474792470aad1b9e63288cf1bce009404686f10e2e1b9c4778ecb13f632bc38c91351c3d27ee2ff8abf1c9e379c6328e8f03d605a40b689fb1da1281629581cf161d280e0dd914294030e9476249ff816a35f2467c07300e2233c72749fd93c63b124fdd3131c3d2796294917293330dd41b88ecb00a63af24c1c0c51af90e1e1c394a48d0f3d7ca2b40bb916202ec91c80bf01761a1c1ff8ec5222231944c18c65017648e434383ff1d8a444410380b5195e3cc41d383a51d9e3af42fb85ff23123b4465483b912e523561d28ebc8cd311ac90893d5071d02ee3348be501761a1c1ff89988cd31a1c1ff8ec5222219a463291a11d7a0dc445540bb817635f2343c687018a031c05e8f5924722352343c9e5222a48e41fd84b5016a02fc7628687195e3cc463283a71d9e07049a98e4f1d4a279e0f58ed093cb2794343869d096a1a4435c88ed0d76149c55f8e4f13ce379c0d48c65017e030c26f49e796323d7c8778ecb28ae22aa4f2c66918ca02fc061809103aa3d64762835511e23b3a334c66913c703246be498393060e947678ef91d79273e02188f09333444446a466f82de3b2a02bc66f00ad260e1d48ebd070a25261d38ec48cd344443348ec4928b078c657490580e20232478c3a31d79204640888cc91ab3b146328669874e0e9433448cfa5b232ba464c65125650f261e48f408f271e4c457483f83e23b423f7d4571d951fb625a93348fd311ac9f647018b7a1c02376c3dd07ce29ea04dc6ed01351f9e0b48195032606240c08ecb17ca379c70f851125b6498476a47d3874222d23e7c9af07b226e23c9c8b5117253bc45b477583d6393a3b6c95d068e25823afd3d111691c1e7218cfe8e0b02d46574701939e16fc4dc46d983523192353c7e714e51a7e4cf861511bd1a1e2d9857d1d9d19a6767939d1d7918a6256942c8b83166c4fa457d8afa260c2d089cc8afb166c2cf88ec8917122c7578a9489634ea44e3448b8b42166c5194413881e31ba1b5cc051832103c61143318c9a1a147b7424394ee0e844fa410b895642043ba876f0e0a1f2c085847f270904560118d76821b022c630406780ce2414121811500ce04341b584130f2650f41984413822a019c086836b05da0cc64a384b10b421a1424586a884870454033810d08260bb44a2865122ea0a1c088824311920c3c1984243896e04ac121441380ce04344a28413128d122e81c87c484870bb43488313249e40fc7f784430c5249c208ac0670fd10426188848b1efd019e086836b0212019c25a866905da537c08891150fa623fa033c067022a436c4854115822a0694a6f889b0222038c2d9812f01ae344a08ac0f3048604544854243a9be1702033c067048622fc1768686848719a4033c1a529be019c44d85b30262367c097c59f0b422532033c1110956038c0d28643025e15f4121890b0fda24243f788bf120e2894342864d0c2a1174383808b27a636743af82fd11fe15342a8890124a64c1c03388d4848706942d984ab01ae0f14121859f1a2115f632180e3022245fc2be890b121223fc605876d0f591706088864301c615f606b8d17078b186c904895084872534121894a825f04bc45f88cf16722332084c10d06d60f1407984af011623c408443c586d60f140d28013118223f42be80e31c8604b47ed82fb19fd15f6259812d1e850f1608680131182246447e864d078a45d448943c5878a04b48bd43c5802623f448c891b09621a1430b86a70f9a1dcc8518749122504361b5810d1292230c48685c10afa0f144aa457d9186022c48680f309621a7c088923f0af91a7ea6f88c28b83243446185c10cd3537c17687928b83254c48688c312aa185ca6f8643247e038c68b457d8c36042c38287cf26750436486836b1292230c2e089550afa19a408880d709622344a6d83d70116168438090d9021919a67f4812f11a115f6461857d0222454c4a945c1949623422bec8c317b223421e2c2ed0d3d0dae1e286d90b8225242be836a8b83278c36c83c50b8228dc51a8a21061e0a1c33488f905da0cc61988e908b83278c2e081110db20f144cc864f107d26665298999152d20fe8ba890486630cc475a45c193c61b641e28949107e12dc34892410b8120fe4a28905107e251a4f1c6d90fd124e6115823704f51b661e286d90d3a23b40fe869d11da230c49c8db300261c9448b905707ea16ec488499981e623c485f49399186043c00988fd12320a8c14382f3061e0c6c74446d9878a1b6449c48f1a0da1bea36cc8f10db2436c47c46d9a9be436c36c890a927324341e288f112aa04c4a6f92390222038c91f934d0c36345c8da8d0691e3230c0798013205e246a461c013123920fe1878668907716f42e18a60900f3a4419c8d7c8db30bac3c945db87ba)) (q (ReplayFast.packedGroup 6 0x1674a15870f08ea40b24d3c5bf0f711b86370919e91df1d647eb93b08c53166c314488b8b8624c2443c79f0be120fe03388a88e334b4c9cd47158026221c45746e580262282346c013116e22e4450830925da0bbc45344d5802622dc45c88a127fa22921dcc7ad13290cc6146918483030c9c46f414b802626bc4d589ad110e269a02fc45d06610166014817b06ea4c6c477402793fe009c0f0820b17ca278c762805f1d960dd4657804d004e01640d281cf1bce32a447793191419017e01381e10416016465781c11c9e2a8c509402793fe07845f28027002632bc3468e1f030a3b2c02f8ed113c63b142f28375077229647978a6080bf1a3470f81851d9605fc6f38be5005206047488caf009a05a402c84d51c9e1c64762837500be1b9438a814b111608cc10d8ed319fe094c73e44d58382135238cc027018631940f0801303524f72346ccaf107e32bc0f08027002601640f18e4f03821b9ca3888ea83c308240f080590406279c727868d0e3227f46f38ca9015a07f463281a911a51a3602c81e10406279c3468e4e93cf070438b8abe8d1b32bc4f382032626078602c8e1f03c217dc34641e19c3e01640f0868d8d1a3b420f0c05914224b640f08e4e942332bc02c81ed1d6a07f418a9122941b016473d805f18ca00a40ed8de6941306948c049fd82fe073c5104807945a201a4c1c4e909e616d24a2c589038e14ac95740f981f220a2491ca750026272a467ca7d150e0f6454748079d7e2f841b98eb68ddb0fa437640f9802621aa075c0eb01f11cee1a0834312451c162c487048e37162495747058d22469a0fbc8cf0a9502ee293946e80b302ec3828f5b1bce1c1405d80590e361cec0fb84d48e773b3c382871b0dce31940db89448e37080c05d81851d963b3c38280270026081c5088ed10bc2009c00981bf239e02b40618caf1d8a0f441dc8a6080b302ec98980bb0e0a379c7678ed100b21c6c403873b1d9617841048a1d0b8628544fe8c65036e260a4fec1bf1a12473c06183d08e772a8c05d4187836e319202cced10176379c767818713fa3b3c0138013141a0164302873b040223aa39dc1b70186319202cced1004e004c38c93090c0632bc02c8ec507a60ee450441878176379c39d8e91030e4c3465449fd8bc22a8c7654945804e004c9ee48079bce201c05d47058e0a080c4a2498383fa234a403c8070e7705dc0bc873a928b02ec382817f0e0a3b3c7278027002628d46f3473b9d964c2c5f2470581764c4c7278ed11afa07ac382471ba6264cca38bc4e909d64c8c0b14687834a068a0f0c1e10e7502ee05d82030e3502ee767802700261c6c05d8c650d0e062c38b46878176319470f89451d963b3c38d89830d0e3b2c76785e713f91a1e5f280250a1605a4925836d0d0d260e05d8c65004e004c767871b0e2f260c6f340bb9d9e1c6c70f80bb039a010403a87168177387c6f38a4f1c9e1b9c05d4a4f804e004c51ac1ab27b9251601380131d9e1c6c0c68de7128a28466328983836e4f7238bccaf0e2e20fa4a4c45f25191dd67248ec118b90f2629c83c88e3725140138e1f18ca43b43ba8a4f0e3607f4528471b9d9e1c6c6f38027002628344c181bb1c9e078c65780b91291260e4758a350b3a284238dc027002606dc017925111a61c6c0fe86e9141a282c4c18be5018e25224c1c04f00be0fac4fe4775a1da25146328e1f1d9e293c4c18a6f1c3e35f419c877526e129be0138013141a282c1d48ebd1eae06ec72781e3195e0fa405c8ec494a3022c4694983949e43b40138013128a319470f8ecf1bce06dc92888d30e361ba40fe8a0f14a2260c529c04f1cf52946013801306da4f6c83b4a4f804e004c4a28c650402082404588ea9307260c5f24a4d8e4218f48c44a4b82aa054c2759212947b390c47e4a37802622ca086c5a1021928d635b863109c5251651a8e1f1c9e02b44a24a358dce387c05dced1015a02ea2eec46f298a3f642ee4a338dce4cca2c6c5390bb217546e9858d227e3db2367ca330d9e383a519ca3302da33646e74a33976205ac5eb4a2d945a3ae41ba8bde945b0dbc1b88be2944b28946f08bb102fa373a512ca2502ee05e45f14a259d1605ec5eb4a2182c2057c274800502ad285e0db8c589403057c0b0800f164527ee0ae8978939f26544cf88df0f8e265a4ccc3f51fed240e007800700dd23c627a94c691ab14e42928578919f10fc33b467596ba2d542078ae480af14fc33a80568fcf0db41ab477584ea3a4239bc1bb0b1e4aba38bc6e71c9e27fc4a246e78b1e155a346c1f1195e4b64a5e4557837e47a209cc185154502ee0f88cae804f260c01380bb0a56073c06c8ed1027231944f18ec526021c5c5008ebd23123d5c233818d02fe0e5470f836303ca1a342c48e4e870f4624832910a827314ac0e780d9038a01040ed8e4f00ea05fc70e8cae8177009c4f18ec5017631941c38ecb02721b9c46a438797ca278c76280bb18ca009c4678de706ea0e9438e8ebd0a52155a09cc5ff0a3e04e455f8e1f1c9e0794768901303f23cea05dc9e3004e07540568caf0e6e02ec1c880430a52024c06c8079070d02ee6578ec5004e02ec2ff90131da23cbc1dc83e913651cde01389e31d8a2f9405d899907d226a42ff8207195225c238ec029246623ba38bcf5f11a91a36295813b0d1a16d2013cecf004e) (q (ReplayFast.packedGroup 6 0xb3c17d831f060611b4a7192cb05fa0aac45b834f11520a0c2ca80e31166166c6898e85045642521a7c98d0b3607e430e865d1c710c0e18f91c714de0c0c45b88b5275e22a2181c0e9131e261c4c6899105160c0a18fd1c72786228445488ad11860c7a192c69d146903be17880ee85eb0d1c253841081df0bbc0778f5924720d3c16982f514c2153488f83f51e86121c8c885b90772530c17e82cf0afa0fe419288de87f30fd425f43b9937e27344d689b708b60d7c8cf874d21810bd617482f501de0d3c1dc83a121f6248a1dcc9a122a227421a7c2e901de176c1698f4314c2447c24385f9232103be17880ee84b3153c1f38ee119bd03be16980ef14c211b412c92cb04ae195409882cf05de538ca20857d05fa16e4192899d11be0d3c6b3899507ce0d1c0648ee2869f15c410543258a9a22cc511832481df123412c82ef0afa16cc169813105ea043c16783f901de0fd41a783b90c510d3e4d684d5139903be261846b222a0fec5968483090a4e449838f3129720d8405786690b9e475c0058009069e03bc9ec43b9877222d2314c99d132a267c9e988de84b30b4c9e180a70262176c2368a610fbe09622edc2d327860fe617a82cf05de0fe445a88a90773229418292d307710fe64e889b713420a2c18f43b9a73611fc9c442f585e20bd47ac82d307f219547a18a61223e121c36685b90bf248e41fa83b912c225a44b2895d0f72257a1fcc2f51eb20b4c1fc923910fe25844b4896712ca4f4c4ae43f985ea3d6416993c322fe0ee44b0896912ce257c4ae876d094e18541cc83d90f5a1b8c3e387710a9a16e43ae83ab0b2e0ffc30243b990fe0b4a1a5c8b5116e22bc456879111550bd609688a084b343ac7de8259048a3fea169c3f911720fe42ed82d306960b3c384873d223e3d647ed81110c5220fc1dc82d30696176c384873d059e447c7ed86291eb204441a3829905ea12042d9857d1dd920fe7a1849d1eb2447c1eb8fdb07ea20fc0fe857c8c530f5c4d689a907ea1a143148b8313490ee61fa83b9131a35744c4473d82620d2a384c2d311360d2a2edc885069512fe45988ad115645143dc44a98b7a3c221fcc4cb059e0fe40334481a36a3eec33c43f985d20d2e1a582d307f246ec52d43f98696004c48e834b09960b3c033834b00260b4c16784a907f2246c4608847122d0fe6009846d218e0cb424283ff07f2246c460890f12261a140798f1508b6100c4418709097e16e4240835d079a2442254c34b002612a436e94610bb6245a254c9bd05a50d2e45c88a905a60d2c6d983f508da402c25a90c7222a0b3c39e88c3060e12a47f148c38506229a254c30720da12a239ec2d323760d2a254c96513d236bc4af434b91720d2c45443f9a86e0fe42b5829b22be113c062923c86970b3c1a588c30e7a0fd488884a891870cb4254c4a9116d0d2e177834b116e2284452906d0f8a2cd239ec73d116d0d2e16982cf28c226f436e88c3136e26b41a589cc91871b7439e483f936e26b44e693cd0b7610423b9c0d5084a390a39ec8ad128222ca38cc8a9117222dc167943a877312b41dc44a9914e12a4457471582de2f32193c6030cf10b4e1938a5905a51a7e0098918864f0b4c009832712311a36206801314791866009890e864f0b4c26582cf00ce0bc426582cf05a6019c174832711860b4a193c4cb059e0b4c03382e9064d13561f38efa864f0b3c16984d50c32165419346198d0a12bc9c287cd0ee6004c3d6890f28c2278a26ac2d308ef004c48d42d385a622d2208c35f0f6d0ee61a3845b0c36486c20842d385a60bb416994df07720b4c16788b9110a135445b43b999860b4e16982cf077211dc25a91150b2a22e4454864d0e7a1a341848fe708fe455c4538619115d1a364ac895d2126258223bc2d307720bec26582cf0d1a20fa1dcc2d3059e51840968f590c9e0ee44c989c11426424c4d743b9a8c204b47ac871908ee132c38a869f07711c560968f590e291c66096907f0886400425a84df1eb203f4348843d269e49542c386b488ef26444d089ad13aa26fc14891dc85a70ba416989d308ee259c17882ef133e0c245348685130a0b3c38c447785a6274c4cf82cf28c204b436e89ab136a0f645418ccf08ee248a541c2f113a10b4e17482d289ab0c7446f861508ba12b47d287c50f9a3fd43b9841122521db2169ca8305a622a4177869d09a92a0e17888b685a71d2417482cf05a622e438a88a885a70ba417889a105a62752394ccd72a16368a1e2c909078a1ca44934a7d864e379448543b980ce268446f84a724360ee239ec0130e7929ee00988b694ef004c4554a6f8dca256a534c9d1002629da532c9b700262992531c9f5002625a2530c65508da329c12c867e84af095c7cf4a5b859e132c0334a2d854a190c4859331145a035c67a4a5989960b3c174806694a3004c45c4a4f802622ba181c30126ed0b4e3268013059e1b744db828b06060b4a51ac2f311d91f0e26186ab0f860df41e549ed93da004c4b049e993d2004c4ae45db923a246c48885db123a246c48789131aba2442516c28712152876a108f16942b23041d0891894270a1c4c949a794d2296c4d38a6294230ddc1af8910941b13ac931483b9076334a4ffc59b123527f618789f4913b227432180e319e9279e8a1925a93c7436c4604847908e18a2387c30101d2) (ReplayFast.packedGroup 6 0x11de12292d688e70064a2541d7848a075a0a3c245028d116e469820511d510c62c790f0851313ac1444421848a1b6a208c24527010fe60ba924a858b1a6c16243c594ae10821dfc2ed1d610ee634c85630cf90eb65d288f684ef0a3413b439f87b624c2178c54505e207f4101851286070c344a742f1825609149bf83130bb2203c01382e31b421b2c548424585e20912174c309060509161748013048a22da174c24505d2246a13cc30d231a4f1c3ea42599056004c436424584b2091413c425985d2091412c42ef92d6004c4fb424585de0914528824505de0ba448e42ef85de0b3c18391be85df128c16782ef05d223ac2d0942d061a0d3e3e28c0d0f990d2e62581b71b810cae4f7801312c50c963f1803686071ce42188f531fea11d42398afc85f329e400989d485ef28dc48b42eb88b2435a16dc1331b010b4e7db942c84af004c13c424584ae004c1228279803222c2122c27904ae004c18e82d329c6091417e88b700260b3c2518801115d0b4e12b8013116e095c16980131166004c16788a10e1e0bda169cfab04f1091632a867b048909e612b801304f20b4c177898484af0ba416d825684fb3f04983848504f90b6e17582db0606246c45488c101e60be448b824524ba244a17cc0f3059e0bbc475859d01160fa48b242458caa18dc234856f1f3e43dc86a824505f10c7e234867686073eac17542f9884e0cfc1ab800b0f0d0bae13c8fa085b70ba412b82e912360bbc475827911520b6c31b89131f56497c46042db9152195414d8f8b05b6243c964877f0f0a3d4c3d082eb21c22302175d16b122e195480e85b915410b6e32a829b1f1645ac48783eb122d0b4e16d801905d6004c32f82d305de2602175c65f05a60bac6bd42f785de2292175d3c10f161d0ca4482db8cbe0ba41698fa084f30ba413c8a6905a70b4c13c8a7a85a71fd413c801905d229cc4d090a913e909e6169827911690b4e3fa82e905a609e400c813308f22282169c27905d2006420a87f512b509e6009827905d2246213cc10705d20966009825780322452094c5bf07c60efa08cc0231b3d041e44793c081df119c462401981de0b4c7e280ef05da006203dc5530dc5006608c807b12962544077859b05d6041c07794df05a6006408c8111110a04c447b8fc30116110427083d70789046600c80ef020e537c321811101c628b407794df022204c491b410785d203be00c82d3059e0464077825720161e8ca7182fd002612bc09481071225095e077801905a6046403d8595096a445434b8013173e038c3468619068e287415182db19dd03be00c82d3023201ec16791c701de538c17e84af0b2a04a408380131225041e079868d020e474437d40ef802628741518257173e444425983fb0b9603bc9aa847684af004c206868d11390466178801900260b4c08c825904ae244a12cc01904b21a7a08cc019023203cc257825900f6004c169840d0d3e11b432a8a612596153448b89ff04f2359c48783e7068e116c77183f50e9e244213cc7f10fe6159c30f82fd0ac21a542b889170c4e173c074915b1221046612c807b00320b4c13c82f704ae04644f642f7802627cc3a48b9e84f3096403d801900260b4c206827908da195496582f71ace04644f88a9b0b823bb217bc01900265184460427994ea27cc53494610dba269a12cc07b0032197c12c8595173d096622e840d0032197c03d801305a609e434e84b505f2445447689c3011603bc2cf890f07ce0d1c2a7926504b21d6c1fa8751142109e600c827901e601ec00982cf08ee185448b89ff0d4a1f3438194911f4109e600c8013118204668e382d281df004c48b407b84120064009832d1226006413c807b01de0b4c9e18013059e1a7ca7182fd11820abc48880f301d20264a55811884f301ec00c801312323eac169407b8032004c32f807b065a060203dc2d3003203bc009807b11d6197c20680e30d1a1a5c00982a3143a227425a90af0b521ad48da8cef068e243a077c2e900f600640098fa080f70b4c03d8fc500f603bc1698019059e0c7c1818325062a0bdc088864301c62544484830b04f10c96079808b27860bdc0888af114fa24041d6888511fd0bde17b933286070b4c03d84990606233218fc2ed00f50c0e00c82d300f603bc16793330116126445f8de502220bde2fe9110855f004c47e412980262302077c2e900f70b4c00c808b2786004c167807b01e612bc009891101320c2c0748f51023101ee8e388c0803303bc1698697003204c4a6f807b096a0bdc10481291fb6135c3bc86b524aa175c274922c80f70064a6f813101de0b4c34b807b08da195444d94e32322447c19583f51fa61e2433f86471f7e3c7a03dd4df02222214453807b116a22cc9048753115501ee34b888529be04c49e193ab08821b342dc834a80330c0c00c8db307ea0f5c07782d30d2e46442dc84b5222a1e8c45588af115a0d1c8cf845b094e0bd43b185970ab6459c35a401985a6006418184b5222a270c07782a300f6267c4c39421133a26542ca854f01c6390c678407b860612d488a8019059e165445988b50c9e45bc3af87be80330b4c9e18303096a431c220906701de1a5c21d84c321ea1d5c2e485b907fe36cc1968ad9222a0c9417982af05560a9421e839f000e006403d860d0d6a183c91489cf11863102181c0ef05a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a144ac43ad84de033c133439f861a0c2c468439b8666538a1a7c0f306310c964bd897912ea12b430a859b16650c663279496862f1a5c7bb82c886070fec8e091ac859b118416690dc85e3038c39442d3879e0f441b38f98859b4d6c3de42af89da0852008c01104290a5e95e873e84ff0c2c4a4427d8d0a3fb432887d7206a425a13cc2e100cd067e1f489ca81df286413b897681db118433387bd202a4a42059c20901da0a5c14c80b3062a0b32059c0ed05320a5c12284a5055e02cc13c82e30b6604bc76740b3852e0a6414082cd01e609dc059827f22ba192c39740b38d2e09f4122846700ca01ac077819f0686029c05991c4833f49fc0cf42af81da0a5c14c8245094a132c0fe82ae859b129454e88e712a6406c4a740ef88ce0a6414b824523c213a480880ef0492420a077d1e11f2203ba076c0f301da0b3418a8a9d27c6254a166c20301da091425284cb067607f406282af83c20b8c13c427f91c623644708461281d03b610182771f8a11a420282af05fa0ccc0a38d6f26ba3e7432580ed01e62a7482e88e70e160574074827e855f09dc31b8469048a07f4169824503fa09dc2348405028e4d7431b8fc5055e09bc06a82f129520cec17180c90b6643fc16642f180d2276c46982e30c110b4e84194b504cd0b3686d8a3a855f093ca7242938d4a183c3ac80d5084e0d14a0588ee851f347410e8d1e84f30eb447a4277841209dc088925f00d2232c101828f00d2129413c428f80d2233213ec2451ee909e680d88ba84ef0824088925f0222116403484a51f8a232ca4a88d084d713dc27e85d52601084e3278c0e83331a1444f4183828204ec133412b899a0fac2a993f482534a8c6b1411b9ade358c076c2731a85036e9f38cd6813b2e3c62b817d18fd020682088f880d301a416680690102004c08d80ed1232454c489809d05ee1964820891a813b0204009891101fa046c076891922a6244c32780db0ae201a434b84c9094a02741f1890f25ea4864233891b0c1e12dc35692730b2609aa08dc0db01020aba082c59b148d03b67d580688103082407680db00d20c5ca71812b24a641a434b84c9094a132c07e811b20a64dfc92d88590b72110c2248451014e04146ad8081030604a41a6806b24ae0e3c29c83c90bae1fac13541839296253497c93b6825304a40c182870c9e4bd404e89288307215c4934129926a24cc48f8617240904161f4839e81db036c0768209120d03b606d8069062e538c4848461025612949bf925b120202541f192de80d30414076806901b6004c47e891d0ca20c34094891908c2454c3bd87b312261dfc3c090dd096e3fd437e860f0d8a060c23f949911d504a600987f30fe223f4312877312261e5c897860f1912243a082c12901da1294009891d12361a1432882e1061a435c8c6834f29a210bc3eb87db1f4a1aa481a9015127250cc1d381048253036c15780ed841201a60098069122e236c48e40698a8a01a204ec3eb0a9e485a034c12b01b6129407e831303fa4dfc9278125012a027407682cf0bb204a44a7830300d224c2094c5d90332255409488fa83330c3491341298b3a0b4c094893681db28e430540db85e2004c06d891908c21fc4076821303320c64405891725261e0c3bb90e903f2235a0ccc2f10026036c48c82130c9e03b43f987f1177624740cc830d0b521dec515877f12223fd405282930ade1b2431d85b90b16060a109c0ed048a084c71581a104024584147862d0cb64a72109c2f10026246c06d891901da2474342864d27821dfc7fa86c30b7a080417b40db842603b4178948701b6522c0cc42139f560bc400982131236129413b891d0fe61fc486b8a2b08be244448780a507ee421c1f7856b0bba019413e4277923a4f5c48b421385e2004c48d891308b23eac86b891c823b0a6c13740ed8bf209e400982f112322474109869100260bc4186864d0fe61fc407e80ed11d60914252877b0efe1e0483a8ff50eb2450436485b90b8624440459249090a0e6c8e793370592083413b88d7064a165c0119199023a0a4c31d432588f646ac1d983e5068a48bc487427981fa03b417882450026084c9e286310d22194c25f93b90d6e4cb42d187f3123a432c818830d0ca2378c2af909d122210fc3d5854b00aa0f52109c01305e223ac48e8279123503b617882f704261a4407e80ed00260bc4475824509920c9471591cf0d5a2e7c78c87810eb2004c1f4859f01160ebc56d834712223f04487432585e22eec0cc4213848a3b1c17880ed002623ac00989171232246c192891c81db03b4a4580db05e206660098627122d03b607e861f0536004c17888eb048a129448b87f10fe6246c171859d05a6247418c86971b0638ac32a86d5203a03b410991370b1e110c2b1880f0772066431b8c928c4f244c810891c8c3f0bc4105461998fe315c3308c868c1b4dd474842f184120bc22fcc2451d8d0bc60fe82f1048a0c5c095811b13ce38aa178c4cb05e1176e2ef883a8b9709147c245c78e7649aa0eec24503b9170600988c285eb0f6417a4571a8922872285c6ed119d0096012890480a7142c029456f8d36171a25ec2450979144e12291ea89af006499544d5822227b225fc24523fd09b6122826c84d30914134426f848a09ba133c24504cd0996122826485f7091417d44a7848a39ba246c2451d01) (ReplayFast.packedGroup 6 0x13bc2da80b702b6091408640b783fa0e6c0fe8081066e1292054ce41014f02a406b80130a02050c277826b0c7e13dc14b8831014e15cc3958f04814f02dc053833f0686484479680af0fd102a605480a7016e0fcc98085b92786042c06b80130286003400f801b002a20c4410883702922092085c10b01af09ac06b887b03fa020405b8019014e003427e84ef07ea04c439d930100ea450c2da8d2881af035c0a181810c2a203206bc4ef01ae02dc0a180a7067e0bac12c92112406065c9b942eb89de09ac27e85ad0a02050c31f81fd10a23c2a12cc14310ee21a443193d310dd05268a48fcb0f59035e05480a7016e0fcc280814309de09ac31f833f09fa3bc477f83a31e1616d40fe92688153029c05b83f326021cec19f84ef2422480c05485f318a502de1358143014e0d0c06b8259016e21ec43b88690c2a134443182eb02921332175c26b01ae02dc43d814310ee21a430a850109de18fc27e85ad206621ba05bc01304d620d41a08013016e0a5c12c82eb08c24c041eb8fb1099d02de05b80a70b9a09ac0a185b90682004c12c82eb0a0213bc31f833f052e20dc7788d5f060e0f2205bc2590682118400980b70b72042c416845b8bea1cfa085c013021502de009826b106a1bac980814301ae09ac27784fd0b5a0d04280863f014e13dc05283f1016e15cc42183a119f61854420434182862032175c26b093e128c446429784d6050c006801f0036005441a88310c2a209212cc25901af035c41580d703fa020414b82eb06821674416434183fa13f4277826b05d616bc053834306824adc0fe80810a02050c277826b0c7e13f400d8c831e16214c1228ecf035a068c73442eb852e035c28084ef0a0a0bac46e933285d704441758836852f035c085c26b1069035e0fe808104d609dc44a82e30286224c2e981110a0213bc31f800d003e0a5c12280e510aa056c85180d70ede338408587cb036e1a9214bc1fd010209ac13b889505c6050c44985d30a0213bc31f8ed284d7050c14b85ef002609ac449827710ed09ae2f78013052e116c2ad826b04b220e443e877b01e61dfc7a984bb24b221bc04a929684d717bc14b855b03fa020413b820904d622440a180a709fa13dc27783f10b624ac42b988810b3e022c63d45ef852e116c2ad8143106e20c440c920f10550a5e2ad8b27096a0a5a22dc5ef03fa006c27e82ed0d22116a2f7c5ef1a6a09622f7c0690fc1156e2f7855b1056007c00a800d003620940ff881f1e321e2c3a1814328fe20c22f7c0a72786050c2f784730c1e156c006801f003600544168831104a1d4c410455b83fe004c4348ad910de050c43b845d014e156c2f7825907d2004c03490b3107117be25a8f468ab721bc0a18877067e13dc27785731dd2218a22dc1a30626472214bd1050901050e2ad8fc5052e116c12c81430bde21bc40f83e900d220e419f92cf23aa21a22f7c3430682029c95b869d02860cfc009882d1a820fa48ef87850f42156c32a90f50b7217bc2f68c430b2e020462981f907e2206c2a988208ab7050c135814301722c72266c87d103e21ec0348a9d10710a5e277814309fa16b422d8259014e0cfc1a183410ab60a5c3f98013105a4adc1f487ae852f116c6a28143014e0fc405c8259014e0d0c1a083d50b721334009882d10420a5c41a44cd90de218c43d8297852e13322adc45b014e04cc05280c90e75116e0a1846d164e195436b41438286226c240414388b62b640a1820910f9050e22d8143041221b20a1c55b08b62b640a1820910724bf440f455b88b62b3c104886288b72b3c009882100262b6441b8013063a2b640a1825908be356422d44818fe6004c3f0445ba50a20621cdc4fd0036068c0efc1df15e60202166c30115f50a762308fb127810a661fe9424841f0ba4184832281bb516c697408181ba229400988eb010209dca1e88f91f8a01a447d90db117903764798081114a004c475820f1fd20a7406e839b059903768888299174218dc06e42cd8cba229214ec8a50102083c59886370cba229400988eb1f8a0202107c8a5002619648f9820f22622b5a107c8a5002647cc56b836d010223ac00c84811eba44f47dd91a10c0e0a7406d820e81030b3422d88a5002623ac04094df002623e48f98643143e368a040c08111e50b36040869d11da23ca040c45b114a004c475806904ee23dc2ad89dd010212dc34882ed21220b322adc8a5215223da22dc45b11e6229403486670ab622f2333c01311d62eec13b455b802623ac05988f888b7229447b80130cce10348f98ad711da185422e855b21be084c22d88f48ab7004c333840d23e62b5c47687b50ab61eb21f1c15d07c519a614594ee886f4b5479384368ccf196433394df11d5199e00988a48cbb23b4265827911d1196608888eb002625fa329d4790ca638140d78dc08ca7069c0da8e688c7312dc31c462990d601a440e4627827e482a312cbf502da38ca30fcb2116e605ec553460b90262fba2fcc06900cd17765c78c3702f631fa2ebc9a30622256a2c9d3251641162e590931f15a515be0118d848ac708d46d143bb8d0a0eea2a2d10b0ed112966978d9f036e3092181cf45090a0c0a217c657271d109e868927487ef250c03488b287d7154c54543e39c2e2f340bb8db487930e8c59943b9a72a19fa1d9cb7f16da103c57543af9326)) (q (ReplayFast.packedGroup 6 0x1a560d28f548d27069479c468d834a4a6a33dc1a51c61199e0d28f888a9306942a4465d834a3d5a32cc1a51ecd16460d285908b4b1694040463f834a3c4a0e7c1cf0101074e0e980808397072c04042f385e602020e6c1cd010107460e8808083ab075404041c7838e02020e1c1c3010106ee0dd80808383070404041bf837e02020d0c1a1010106f60de8080829f053c0404155834a05520abc1a502ad054e0d28152841706941054201840202022d9c1a50b6516d60d285b48127069404945ab8b5602022d7c1a50b5d0bee0d282fa83f307e4040408f811e0202048c0910101003600680808c77017c4a1442981d21cc21dfd4a7004109c625a86bc84ab10a40fe83bf0a5e4aa49938b0d0c7a18c47a6825505da020431d81e10c7e06b46aa8e451c7e0ccc1388e508c7f309462b8c4d066609c4634463b83fa0bb41df852f264e10a4954863d0c623d3431d8c2506660b0a31dc2ed03fa09541df8e310a5e4aa43188b0d264e10a404086270c7604c46be463b83fa020431d81b9035a39a42ff920c8c7706b47228ce71cce05f408188a28c4f2f945ea81ad171d10a60fe83bf0a5e055c0038429096a3d8c94a442985da07f41df92a90c7a18c47a6852f161a07840ab8007264e3d8c0fe808119e60ccc61281b91b3d0efe0fe8f57112e14ac0ab80450852076c17680810d2204441df862706664aea1dfc1fd112e14ac38d425583fa0bb48f1825525361ada12ac1fd04aa07f48f182ed000e1adc7b1824703fa478c1df46278dfe0dac0d68d4b1992103c6a94607914e242c486806924f5109e2c782f4801b003421345f5801a189a2f9c00d219d17be006869483d300340f441fb801a07ea2ecc00d2515174e0069030886300342184063801a018a126c00d049916c6006863a8b5b003489545a9801a1e1a2bec00d0d2515de00694ae8ae700347bb4397801a0e5a2b1c00d21a1141e006900889fb00347dc44a9801a1ec21f5c00d1f790d2e0069070864b003479e4303801a3cfa17ac00d0a0d008600680208357384ca0e81ab0695017e104805f06060bd4445894e85eb0c0c442820900be176417a813103fa020419282e309fa080c10481fd01020b8c09883eb0c92030c25443eb8af6286c1f58d9489fb3f6c4a643258412017c2ec8019026235e2181c8850412017c2ec82f50406537c098801906063f6c32480c3018e0c940fe80810953022c610432597524db48568d8906e616f42df8a80860708240fe85b305ea082402f85d9026200640fe808106060b8c9bc43038d96167c6cd405f8412080ca6f813107ea447c181813107ea192488f8209040607f4040857b0b66017c4a7895309fa24aa02fc1fd041204c41fa864929be16cc88f82030af60bd408880810952017c471856307d60c94545456383fa0204a6f811104060bd409883f5223e192410485b30032158c254405f80be236427ec54f0649017e2a8805f064a24a202fc4ab00bd12a6470894b124a12ac2aa894d00bf0b8c02f432587ce167c77942f58412080c09881fd110a0c9417a83f5223e19242bd84fd0afa16cc78042f5864a221445c82090406537c0888131003207f404085d909523f6c324857b09fa030c63f8ecb1e0606e42de82f4895308242ec88851172537c08881fd0afa16cc25482f5935226cc2e182f4864b22e4101820912ea16f4442897129be044409881fd0102167c17a897307ea1b7488f864912ae0c4419243eb87d62a642aa8a8887d715441f5456385c6506a192c32512ed156e0dc8dd51b6205c45dc416b836a156c5ed816b1791156e0bb816d1c2914168808c8e8a0314040da8b8d02ee3152280cb85184e05c46154317801a0c5a27ec169140e272c2a989aa89f3077c0d1c201034513de16f82d1134113be7aa81de8917122c25881fd00261a9a267c36d0aed0a3e26786f5051d133e6658ccd04363312266cd6f0ac634ba25dd0471b0112063948110879338240d48c86824731fc70081a91ccd047e92d8123023e3c721cdc1cd02fe4c9a1a1c2fd03fa0d0c04043418682069c36c43419bce06b461b4187830e379c61b81b91c09061e1a081871d9d0d060da83408687518c69781a71aa90d060d98c82867f08ac6b642eb9a2608747424297998e481c17681fd025e0202135cb111626126a12cc3351ce908b600c900c8433391475681b118ad056e0d48dd8802b046c00a87f0829316a404041439aaa34bc0d48c24827b34bc6b182291b45046e00987de821b4eb440b410b802620ba06bc60103bd02de4248808802b005419a8337027a050408d4015a4fe02dc09f813b02820cbc06b8015045a08646e640d7827605046f38e7d04360cbc74840b7a4fe02dc18a885c816f1b04104890709fe04fc09d813d09f2080c19785d5109600542de8e0702d638ea054c4e92511029e39c87411ea64054a658116803f0e84522401b9486004c4c5401583fa02046ec8e91034e3912006c0a7001a12dc00d80150036120400680a9105607fc41b920f0681006e006848103fe006c00f88148037006c03487e4803f006ca068340803700340548802802b34cc40c400d890200340fe808109fa13bc2da92b1002a225441585a10116320a00ac0a7067e00646e4839a801b0d04230800d003e006c00a80b7106a01a48308844816f1f840fe92b103fa0204171800d09fa) (ReplayFast.packedGroup 6 0x1224270844328c2400409084f90b624f34058814b05b208020a5c14b1d8a0dc45f244f9a73a46248d0835309d613e22d8c12d1b1112c600990cd11410c263d1864d0612043c360801307fe444445785b1114e12c48498793215e22aa2d8c01307fe444445787df0d820c7400c8669096a42bc8aa84bf26da22ac21f83471dce0f64456807f0bb2452c35c85b10822125c9664669802622bc33488b68f7f18040c347bd890e4c1213cc2f904f2268a198c331127a24623dac0e104d91ec60b78bc48f57004c17182dd148d09e6009827914911d264d6801314b91d0602d80208d8f00643c68d6901c6033c93b41a3887e1382055c95b13e6135483c89e080ff01fc0d191bd01550fbe283869881573eec9e186dd01560c1c18e83f306361d0203fc6c700fe0fcc100869b0ec618120d1c6c700fe0fbc0d140ab8d8e1b74055919500260c743d546c78e9229ec36e820107e61b641e887b127860c1c2dc868505b21b1a3d8c013278622e23d5c7d311410c1e18e8305060e0bba3a4c3f322aa1a2421f8749213d1e8e00988b48e833b6476b83a518d11b567128deb02da2fa2344c3d307a210fc8f6460980fe1b52303c06912dd16a64cf806914e1134e626821d1811109e29c8426897718c408e44b180260a4445a42c5856a0b12251cd73183606cc6924475803607f4820891888573d4c3bf870d0ece4cfc215910c861f2304187891c88af2bbc57b821b15e904a60948d6e885b004c05388a08777397462283a91ca50ca6122829e861f2a7448d430186965102166cce300350a4e4d189a113360eec4cb427f87ca0f6c48f40b780361abc05b427ba4663c3a0cfc2cf033e09ec00990b113ad09ee4ab80a712dd07a625d8d54816f02dc6e681e91d0d095e00d820fa36634ba106cdfb1dfe08fc68541e9847e33aa0cfc01913b2029c505402383a209140118557056213ac37180dd0035029e167801b0506067c10780a714a1067e053801b050603a40098019059e23244e440a784ae004c00d801903d2029c4e293af05e6271a053c25705e60b3c9d081e900360a0c1808013063a29a4251832323ea1d04053845f202a02544d584d3033e307c94741e9848a1a5c12b801b050603a41808013002a00641678fad08ea0bcc0f489c727060b34307861b137611a425887b11f4d07a6180801b050603a416783230e82405439c90751f5a11d40098245002a00648fa84d308ae10b413d820d04fe07a48a3427f8602006c14182cf1ffe293a12bc25700360a0c18082cf05263ffc13f4293859e006c1418257041e294213fc293002609fc45782450f450a4e00d828304ae0b3c9d0829300260b3c10789d285270a4c16782572742006c14180e90602043c00991f50646117c39c8f5327fe02544d58c1f250d0a4e14982cf04ae4e8400d828300260ca43a09015033e134a149c2cf00360a0c0748301276509fe18e82fa803f168c2f9401b848a006400f8107003507ee04c81f4820f082414b401f820e1ef403480190266007a0f4c1fb0b51007e3de80690f5609143da8107003e497c520401f8f7a01a43d581070f6a091400f830f0f7a01a43d581070f6a091416781e9052642c20f4c0e9002a07a413f8a3e8527041c3de82450f461ed45238469059e241c1f486891fae0fa42cd8292861f1ef403487ab020e1ed412282cf1492181c3e287bf084a035418786088f8b1ef403487ab020e1ed4122801e8f7f1ed40838245148229243de845900d22a7c3d547bd8f7a041e12288a70f7e3f140fe82ed048a2424083890a8f7f0bb4303c2450c0d1ef63da8245130d1ed612287b38026229a3d8c2ab0b511ebe21591830f351eae12288be8ddf14ac2d740a18b5a028401045c18dde294a24cc5c111510b16162872e87ef16b409042f7989a30241158c86816702cc46587ab129e0bdc24c83f6825f112439740b385ee1ebc4a681fd11660b8c059801929be221449d85b3025e2494045834718c2468475d40b391661ebc4a687ab129e250c05989071f8a41044a547af8f56253c51b81ff122d1eae360863b91660bdc31d806911960bdc31d81fd0f560b8c13b894f241e2534a1e894a8f570bdc31d82770f56253c18790db241e18244a6902312951eae17b863b00d2232a0d2c1a523c513be0d284ee8c7306948e54505834a14121a4c1a50691020631c80808beb17d40404545834a15120fec1fd01011e5e0d289828f2306945254717834a1c5a3c3c1a524f91c160d287048ef706945864779834a28823b9c1a514011db60d29012870f06941c34769834a501228bc1a50a2d139e0d284e68ec706947b1475f834a4aba3adc1a51f0d1d5e0d28d928ea30694842474f834a42e23a6c1a526951d260d292c48e7b069497f473b834a2c6239ac1a51b911cc60d292208e5f06948d3472b8e6a0202394c1a51111097e0d2825e8e370694821470f834a50d2384c1a529e509860d2826089c706942714703834a3dc22e5c1a50b9501d60d2807481b3069406c46fd834a2c3a030c1a500c11bee0d2910a8843069421046f598620202376c1a529451bae0d292a88dc706948e646dba8e6020236cc1a5239d1b5e0d292288dab069490a46cb834a4cf2362c1a526c911c60d284708d8706949af46a9834a4832353c1a523cd07ce0d281f28d4b06945ac469f834a4ca234dc1a52285))) (q (q (ReplayFast.packedGroup 6 0xeb624683ad1571123610e8ae0875b10140198f5d07522d021cdc39b075a09cc55d81b916910eb659f81b915710e6e59281b91569008e0eb813b0926124402081cd091a0eb41cd802305963d6c03c80750e810e6e0eb848d080a00cc7ae8b4f16862da4297839b1e6d12360e680410276124c248840b088a112424682cb0c1a3d6c03c84eb00421bf403a805a875b07349b782690d25008e05f802283af0eb40c481d7039a18e4123804102ae13ac306c4930922155c16543ad83121bcc38b83ad0036072c66887690c1a1aa400d840908160854360460d8812102c10a860c8d530eb40c486f30396054c003939309d606c43438b3a875b06243798717080a102c1d690550d510eb624884830a5e0eb2354c1890de61c5c204840b042a1aa238bc68d039d1bce0c484930922091412d824704ba1aa44a282ca8d53124c20280331eba12442d08230819b1bcc0664619848a1bec0e5426380f20082019cf830065066e91d813283230ea455d40338322066c019824f048a124c248823183760b2a0cdc1910066093c131825b088a10ec1b88393140a0644122819b046206e43934231832208c41228b570c321f847ad8b3a86e314941b84619832200cc12d8b4f049e3cdc5a1419b832200cc1228231049e096c55e8ab915761f8459d8f5b04e62ad2019c191048a124c248803304a21aa438b819b0066186421d8445071e0e4c297860301922ab40dc87e516051f860d781ad15911c5e0c88619087611141c7824501922be2354c1c505951866019852f0dfa066e0cd81bb1675066e0c88245006609440cd4033806608c6222843b158202f41c940338876111411883930a4a0e3c0c882450c0600cc5b58ad116ba0ea43f28b7680671c5c0c8824508761114118838f0726180c10b836d0fc218640c685252692073c3f2869d0d522b940198b548fc306345558ac30fc24d240e7869d0d5200ce32f80328fc31014241811109221af456487e3137e004c53547178876111411883930a4a0e3c0c886030e2e1f840c8843b088a08c41c98525071e180c12286750fca186238bc2450cea2b443f2871716d11f9655f81cf035a2cea118ca0503220914248840509061af42d081fd0fca004c11887e90fc629ac3f080c716cd1fa65648b5702062b9a3f2c191048a124424186bd080a0ecc4df8b790fc71f8c1d48b6b0d422d523f1cabd0d422b4238bcb6b07522b422d0c49109061af438b85a10cea2da43f181b915a1168620289bf11be168416c8b568e2f124424186bd080a08c43f181110e2d1f8e33a8b6903721f86555840f15851c5e2028013011629ac1718abc84632ba4568810316b908be1188ae9045e2d42118c231047a2b8a360caab15a208ac55c460d95ce2ddc1158b4283231834222843b03220e4c1c786ed039e186606486188323111421d8191018e0e3230ccaad16060ea457f460d888a10ec56081cd0d260e4a1d6c6bb231d07a60888a4f122503be0c6867e802f005c19b80ef03d207f410482030b66095495540ef802e04c407742f1963e2c8424d41ff8cc23802077c589002e07a40fe83ad0a56147c29385290d8203bc17882ed03fe082419c92d9018a03242eb860d0c320b4c1c881b30a1637ea360c589075a005c19c80ba875b07f4104946681df0bc410481ff002e0bb429485270a3e14ac0fe85d725b2080c06280c90e2e0e4416990270a1612dc30580ee85e30bc40fe436b800e1d8a1a1c78d075a033c6b4842a802f07f400b82f1841216ca00bc1fd0686162410494670a4e005c294836b096e0bc4088436b86860824360401784120a5c0fe83430b12519c2948527178e07a43b18bbb000e005c08880e106d50d0e10481fd052e16cc0f492ab040609520f4c1e90406076a0f4c1c9020e02fc0f483428fbf0c5416141e9841207a23edc54907a107a60fe873b0e9a0cbc19c82030392058c0f4434386860cea3c6c26f0f1a10aa380c7011ae91f5e6528ca30bca32821b5c36b0dfd16466f58c6703663aca08fc6d9024e164408f44138826301a3e9cd2903f916b678e81270b590dae69181b306d51f366a68d73034e34923e3cd27183a06cc6ba47c59ad635940dc8c128e831124222840b0e811efe63a81ad1cb91e4e295804502ad1c06a7d8d4f183a069c0ed8d268da71b4c62381b91cc51b4e0d781ad18f51b4627084df08824fa226ec6d30da2110426e434186823912360d367204d19a66408ecd0366380a2eccb57159206cc58b45d78b66161c9dc852728cd16c600c84b515b9156e2c4852b0b69150600c87bf22210abe0d78c8282ab1ecc4c3400982a6055400482ae8a031d8c003943e82d714040b5855a8a0b2e6c0d38b96886b1ecc47e442b8f66082447e43db9afa367c0da8d2e877b0e641ed8305013210ac08b9413086a0ef2281cf530efe13e227ed193218610bc2e784fc89f31284a494063a00203ac03143ef8a060fba0fbc65703ed13de3948504897b0c1c2eb414d85ba13da01ac0350299109e09f842684e3006413844b1897a00520c1c183002910de25984d48843150447843718306108218ec7010c75052e00988ac82430c74090846d137a431c0a5807f0d82006418d926e82971b044de830707fe36cc0a58a7b0d0a004c45683098132170c21b414b937a1b92090c6c10026006418483ff222212c43728fc7025a) (ReplayFast.packedGroup 6 0x19c0ac8d2f027a362496782fb03a61d2c6cf83e50752439a0acc245008a106c36b81f882530c3c122812902b2474c32341298032006c12284cd04a60a7c09444cd803204cc00d8245053e1332187c4250026006418789148883344c68a85e11a190ee601981ce845f11048d7422d8d2208b20a6c72508da0534061822e829b0ee4215807b00be16540a684e70026048445c44e78856017c00c87068773038c2a0805f07721c6c32d43b989ce11b40c4856d077214bc8bc465b8dd6191e14f86788b5f149c098c5890b5d017e098805e8c8706cc1e142f58d320bd20d7c7750f7e06e40d78c44883f1d1435b441b831a53da09ec41f083649cc09e433f8d663da2189ce57081e339211bc3130585087e19f821f19aa08746b0421f843e08dc66543c7898a0f1a31fcc51074a4e8c74e450f979e06c45c344318a1e10c231cc2cf048a17e438c4173976e05e40b940e78026039a306c2450a95181e0c4825e8a9718fc2a545e9885a390a2bac9e9014e265219fcd57067e333227ac4f50bce179470144f59bee17846fc4101915201a448a4085817e046203bc10100ee126c04281aa859b0bcc00d85e91cea0b341228f1109ea13b410081f90ae917a61008245059a190c20691b71f2a46e47c8836d02d217a412281fd0ae117a66ec874b1d3d04a60998128859b006c915852103a609141668f650d621b6a2d0c2870506039a2c8c3e906550a1e1418287133d0a7600c8013014e259c195829d14c5156600c899b08ea268226ac01914e211d453440e789aa039a0cfc15d033d152e82d86868a6f0a043fd8237043e33a226ec42b120d05563d5814d02a90ece24d82f1047e2baa115c22b0765135600d8019059e2e7c0798b37211229c2073c01b003227bc4f9895b01ce1352218c3730a6e0e6c2ac42c5855a0ac4162440780524c6c96d43c98862101a188c3c91cd90c26188830889b317a436444d7807630a2253c42b09c605321a0c2a706620d02249cdfb036631e2248c9fd14f112360ba8da486970d2c36644479d5a06e462b442f88de10ba21dc43b1c1605b45e9443b82f605bc5df44318862388c0b68be6886305ec3d8442f8cee4cbc283442782f605bc5e4440b979205bc5f84407880e37a2204c1751a31101e6d5817517650fbe2c883ef037206d461743ef942e376a142c283050a0a1c50743eb8c0e282a1e1ce011b6a05d45de422b85ee06c47858e850456344a1d9ce3f19ce08ac736417382e605f45d543ad9b6237f40ba8bb887370dcc3ca86e914a508be05f84e082630e6c061813103fa0ce419784dd002e0064117858f1a5108be098822f03fa080c1cd8339065e137410483f501521d7c00b801902620ce43e9439b82620ce419786d0845f005c0988019065e0ce426e822f03be3f0c220865b09c217f41fa8f40845f08bc09842cb80f2024a117c01703fa006419c8a331a4104c609884d683b306b46aa41d79e16198478040ef831203ba072c0190fd901ee23680e500f63cd4965407b80321fb40eb80e50caa11b400c807b2222447c26c8131018a02d405f8485090e12248c881d9238a41240548647045e19fc21381df19260b2a117c0190ce2097414d923d03be082c1b185f483b301ec88f80bf0caa44442368d6718a501ee072865508da006406180c907f60fd47a1848723224124054807b0cfe10bc21390ef03bd01ee0eb80e507ea03247a18487232241247ac80a90c8e530c1fd80c707ae0cbc14d81d701ca4124054864704ba19c42dc860f00f602cc009822f03b222ba117c0130e9225c42cd889883b30d1c953876b0ee21dbc3b0875d0f96467c8b48a6480f703940eb860f016607a446b890f00f624420ebc0e508da329c3c4819503ae121c8c88fbf03b2138491c899883b3075c24391911f4e329c7df84b3003211b407284732596195406480bf03b2159c21881df2312314a10ac767078507667dd8c5283af11b45188f42832302fc91c41059066004c43c40e59f8a03948a7846d040e0a7c2fd919681cb11b400c80e5028204fc3de90c681cb19548a785c90b8a141c1f783eb194d021e09881e08047008c20281e8806706341054023810e008c07284a7080a00cc7ae83b2810f2c1401181cf0a56036401181cf010e001c020876301ca008c0e7852b03ae10140198f5d09261244204844708762cec165810504a21914376867e820b19d40d68ac307362aaa043c023140a073c295813b088a111c0ab818d02fe152c20380b5017e021a072c0e50045021e249848f010d039622381cf0d8a093c3c9817f031a19ec0ec84930922111424182cb080e152c2fb86b91a75008e202840b004603940824087810e1d02082c023080a00cc7ae810504a20eca082c215032210140198f5d020a073411886e30cea13ac0d78557167504160c8840500663d740eb82150906041424880230d76324a082c48309221af42d0867503fa08bc21587b3020a241a10ac0230812102c12282148737103c5684191804610140198f5d0812102c0c88b6904a20852118c73103990646202840b01cb011412780e480472de40118493092206440bf8f5b16760b2c00d81cb04be33440d886c0832310142058191008a08c412280e48463124c248823103ae008c1cd41918046124c24881910376072c165419183ae10140198f5d0736006c1d681911695)) (q (ReplayFast.packedGroup 6 0x6495540b78742204450a409d821621ca015c21b03fa00ac7ad80b6805709540fe801b0e520ce406d802b12ea2f0c4bc402b805606e463f8b8f02ea30fa015cbf91e0205d471c401b83fa111c00d809d037205f45fc401b83fa00ac0dc8e3900361bac12882731d09086e0fe8169031a05fc0c48017088e00ac0dc8e39003609cc32c8e84805731c46418c7f171e30fc28a837300565432106ce67035a31fa0f0c01903c107fe49e85a9051a0faa0eec01917c9075e00c866f1bcd074600c8e1e839700646f341c380320cc419041bd8db246b20dac4431ebe462411783ca8363006476741a7803237ec76281a71cc1061e00c86530a92061a0d5c0192835067e10380bd158219741c8418380321ada0b9c0190bb206d40dc8ab082b700641ed415985ba0b7c4e3403f807e19e203ac0190ca5016e00c8d20807f00640ac856d0d3e1e3401f8343030615ac2af85651f66056c2348f9b089e174c19285fb00ea02f40b0828900b6098a0adc56d02b21a7c00c834327be1e320acc56d0c06041c094c65d18a5046661f81b91c71041e00c818681cf00646278e8903723a5a053c0190d6e12e2019c01903be1bb409d85250066157c2be80a7048e037e00c8303058603f418d4033803200cc0ef40d580f202de73481b91895029e0c6865d064e314a03cc1ad055d019e0b9806680ef3744708816f1d29019e5db806710c22eba033c17b1099006e5fc8eed1e02320c71c81d708610066033807903fa029c03c81fd048a006c00c8287054601da00cc06700f207f400c80130201029e7d580d480ef01e406f807717ba39140e881cb18ae0b346ec80730e3a3aa2033c07903fa091400c80a700ce195409986970d9a02dc66b909b2236350c0fc819e816f01e40fe8019014e04cc0ac82ab1ac6006c10e8d6f03f20ca2053c07905e601e40fe80b7116a006c053895b14c6185c14e40a780f207f405b80a705e6156205bc07903fa02dc00c801301ce10544f740e7802601e40fe847501ce0bcc53140e7a15202de03c801303fa0bcc26a407980ee006c122810705f6077403c80e7016e046435786c50b2604a473a823505660aac58f8c37067e056438181ff011622d208cc10705f61a4403c81dd00ee06ac33d86b5096e097c20d820701ce02dc08c85a10035039e03c81dd00ee039c083801900f2046409981dd00ee09143628142823301e40ee810705f6091400a801b059e038c25b83c518be17e414382a3016d039e30381aa816f01dc122821918ae3914362815a80f3039c08c80e703ba037c03b81b10196180403c858728ce14ac0a1407981ce041c05b82fb05661abc359869100f2008c79141b1820e0bec05b82b30d5e1acc3488245036201e4365802305ce126a0d8c2450b0e06c4346852b040e519a0d8c0e703ba01dc0a140e7820e0bec0d886af016e006c0e1922b01ce081c19440e7820e0bec0d886af01be02dc0e181bd0192006c106807703ba1a4435982b300f2161c381812306ea02d41558159048a519c238852926821ffc1c880e70ae9070e05a82ab048a0064346820708e21ffc09941b183ba01dc122830f035502de0ee810705f61a4403b801b043602dc0d581c319a2062410c84d303620baa0e1c0770456006a05bc01b048a006435986af016e1a9c365852b040e062437680b501920364a3384d70b0e0f4428581c28437041c17d86910036091408c86b30d5e02dc3538189043d046603b811883bb077403b808483bb041c00c821b1652077210dc0bf020e0bec122921d0d5e095a03cc01b00f2126c1d98b7e83a7032408c41c38a6e3a9a0bec17d1e0106c630c8077039606c41d48e58837b037c00d8bbd172a08fc5fe40df817a11dc06f81bd18ae006c1228c370466086c6048c4d019e00e20dec335048a064c14f412980ee0c4206fc12908ee037c0d480c51a5d037e09480df03a602c466081eb1e124bdc0f18e388253037c23b808900ee39a40e980c50285037e06380c5074e364203bc077037900be017827a80f3006c5c082f1047e2bb203bc07700f2172c0e14079802e01de00d82b100ee070c113825880ef094c15b82b5055a091436c80770e1214bc00386950d0e3cac27d80d50c821914358843d0a8901de36c8253056e0ad4156824504c21ac40ac843d00ee01e42ab92552266024a03bc2ad04a609840ac86b10db20adc15a82b1048a162c35692550d0e037c00d8b47025201da130c2fb04a70a5c1588335066e081413082530d0e006c122905b051d094e12282ed09d6463c41e820504c20cdc19a82b70562006c22b828f083a0b12113c1c3066a070c158801b066e087c12281c303fa1da4102829683870ab40ac82530562006c1f2821f044e18340e143e5848a089c0c482a084a7091411381c30a96089c0e182450a02094c044830f8df60bde0648c5284a7089c158801b038a0bda113c2b1003639d412282a282b3538c06a413d8896150c254412980362d1458f822715d5035603380d50c72091400a83c481ab019c1228019059e17e409480d5050222c4457855d1171035612280e301aa0b3c03385f9093233da094c0670032040206ac01b1c86091416780670bf2006445888af11721264167855c80cf006c12280190266019c07185e919ad019e033842d1151019e234840d003204cc00d8245059e0c3c06a812902d2) (q (ReplayFast.packedGroup 6 0x137e0048a6289bb002450a44d5801215c2268c0090bb5090e0048242893f00247214481801234f223fc00918911046004841088f700244324475801221d2223c00910e110b6004881c82670024099440980121fc21fec009132d0f160048a66877b002448843b5801227aa1d7c00914bd0ea60048a6c874300244cd43498012268219cc00913450aa600482a88667002447e431b8012256a153c009054d0696004831a82a7080419c83f327860ccc8358f5f03fa008c197913b0646130c36e820702a6001c01d801904ae056c2aa86d30d2a1b641e84153801204ec0ab815309d61cbc208849703490ce61f983330046130c020875b03990cce24a8332865f0fcc89d906b065e0634292857911aa14f41e94333a2720f3a197c3f3065d024e0208092865f02d426f432387e617dc34480b5062b138426f843f19f90ad6004831b05690c2600488c085c3002448e42c18402081c48186948543289c0bd8408853f10b477f41d983b23092147c63d03050a162288546803f002485785df04020a3c26e801f027604fc142874f043d0a3e1fe856b08de085c00a87d1051e168c2d385f306c64ae41ca428f842e08041fe856b040e181423b8186803f15ac23786310ada12fc84e801e850b002431442838b7e116c3d7873e84ef0b640d84275872207f2138c485092a0bea131cdb703f90426184847f0211095e3d18256842b1d9c3ec900e821302641848f7f021211ec3868433042908de185823684af002448c4255a0be36440618c2484a746b40fe424d8d220bea11bc0f30a06441a115c2d10f65086e00483a08417002445442098d162df400a824c8203002408042058c1e09c20feca770012243a0d2c0a30ae5056e00488a30026235a008c01102c50526004829e802f002400b8655002a15f43fc867e802f00540ad885f002e069403d842b229e16e44a382d5002e069423784690caa01ec215915d125e0bf412b83230ce61ce412987610c361cb200bc85f1f561a5c2378469232216e400b89211b1e24b200bc0091f4e0bf40d2846f08d201ec2158015002e231c20a814901c604cc16884d4802f07f416a801714fe0ef44fc41fd85063ffa0d2c00900f610ac7d581a50aea07f40f04203801224520fec00905c222a20f0c0091235069600a815b918e107a0a4c149118e060a08ec14f0239055687b85c90b8a141a0a0c009041504c6004820708560a841428dd8825302fc0ad41038192050a04ec5af0ad204c2043c00902a900760818aac8017002434581410016007409d8015013a18c45be87b4810b158c19d40799d363a8c1d48c50802f134411e912e801307f40048315002e082419983b50c75017e31b803e801304a40fe82030cba017c0428009078a01e41318729034a4fcc240407983fa017c094808500120a3c7ad80170672031403c8086810b04a40e281fd002e02120accaab03662b7a094c1fd002e04660ad80bf020d04460d882590bc20baa03cc02b045609d408c402b888e095a004c009048e005c0fe80d50572098c10180c90251006e06a84b9057e1b641604009803600ac00481fc8037006c0fe869303c21bec10d81fd06921e442a0402b83fa1a4c0f086fb0435006e0fe869303c21bec00d821b04a9006e0fe869303c21bec00d821b0011006e08881fd0d2607840ac849f08b209dc00d86c50e2e08140c485010dde0a3c11b855f107a0ccc23a83ae803707f434981e10dda1bec19780d500f23d6c015820500350cbe0fe832f03121e4414740198032201a20fc019083d035e00c80d6846f006411b457580323f7a253c019094d021e00c80868adb006442d434180320d020d7c019035d159600c8dbe8abf00643ef455d803219a22acc0190f8d128e00c84a287df00641f7455780321f122a5c0190e01152600c8c2c8a8b00642eb4543803218222a0c0190f7914de00c87ee8a2b006431344ef803213ba27dc01914490c5e00c831681030064040400d80320032273c0190d9d138e00c93b8870f00641c341158032045226ac0190dfd134e00c8866899b006465444a98032361a24cc0190e5511de00c84e2849b00641264475803251aa238c01928b1115e00c8584886300644ef442d8032506220ec01924fd106e00c932c882b00649b643eb80324c821f2c01916010f6e00c91f08797006481b43c58032420a1d9c01914510c0e00c8302874f006461c4343803236a219fc0191bc10cee00c86b8866f006470c43358032316a194c01919550c9e00c8ebc864b00645ef43218032391a188c0191c350c3e00c86bc85f7006435d42f380323b0a178c0191d910bb600c8c6285d7006476842e7803232b216fc0191af10b3e00c8db8859b00646ee41df8032077a164c0191cf10b1e00c8e76858b00645b042c3803233e215bc01916bd0ad600c82c88567006416342b180323afa157c01918290ab600c8dde8557006464e42a3803234da14ec019192d0a5e00c8c00851f0064161428d80323932144c019193d0a1e00c8d4884f70064648426380320cea130c01918c9097e00c8ec484b30064765425780323a42129c0191da5091600c8cae846b006475a415982b22954171898a846700646be40d5803203545e5422b9dba06e463442279cc206b463c421f8266050a02dc0bf00b5087600c8d7282fb00643e640278032009a085c0bf01b7) (ReplayFast.packedGroup 6 0x47943cb825101fa0c0a01dc03b02b500261238009001d00ee12b85550a95002647282070bfe1fd429592d90bee04ec02a82a703ee0022007c00f0c022814065400f8276080410380d504ba0304063877b007613ac00782c1022a28ba060c2070196180c89280c1054d0356103820101aa13ac3bd80cb0c06449422184530cfe0cc42ab40d58402081c06a852f0ebe4a9206ac04502760804103826901c2055c292800f01a9038610080070d0e4a9206ac3970582110c229867d05720cc410c400f801e0802022c201040e19743b48793049e096c022867b02ae0dc4275812701c2003e007868701a9038607580450ed2096c3c9865d02760b04221845301c213dc39a8122824f02e405886670722037c0fe412383fe00aa08ac45108861974352838c8207032c05880bd099218042ff8201040e4494221844908a2036c2c486d90ec6001c041812712060af424d838d22fa49342da40539f2e07f2014c02900a6040c56081228207014c08186e702ce17ec0ba80bf022905d628f8a0882cf014c01481228207014c01481030247030c00c410380a6040c0b381288207048c02980c3017e040c0e48185015a00a40ba81a9065207c418841a9836202fc06183a3043905d60ba80528247014c0918175817e0b7a091c053015a02fc13d4103843e009a029c05303e6048c14e8103059e05d40f1834282eb00a40ba8139003105d60298103045a06da091c1a90207040c0ba8122835306dc02981a900520c841d283e5045b0324a8441f382064b640db8053016a54220dbc1b7052e02d415741b783e600a4081801902720e9c3b681f105d9040e0148053036206dc08183a30f51040e029810283e7032415741b7866a06dc166417580a6041c0b3c02902e9014e014805302ce05d630085ff0031059e0b3805302ea0ee401480190a5602e41558abf0a2e0a240f282e682eb014c2958167005205d40f980190192145c15181f103c60a320f9c3b900a505d65e3805380a6009c01481f3003205d40eec3fb03f905d60f980290a6d014e01481f3003217f40d8816703ba05d418a832704b209840e882eb0736014a0f9c0d502ce14940c6873703a20bac0f882870489059e7ad816703e6032408a41f3805207cc00c416782fe00a40a081f30c020062091c0270b664d9c11640298052048c103865d02ce010c165807482cf048c103865d0052041a091c0290362167c059410381921292014c3930a5200a4a33837b050a059c1bc80b30206011c1a6842503fa283412b854f0245040e014837b065e0c8c3e440fb82060f92050c0fb1f0202821c9c37b0a5200a4361873b0ac60e1a1bdc0290b650c7618e801309a10a162948029157d059e294835306f600a61bc86010bfe3dcc01481672312036a014c6010bfe00a412c82c504be07741ba81fd045e119c103828507290de64f2837906f618042ff884e86f716cc197832286f3113420289e5008614a4225836506c60dec1bc83930b661b0c19785630eb50e4e014820702c50dae1c981fc86d30fa41ee83af002626c2080c101061106f634d81bc865f12d40134323a22a009a0e3c55b038d00a601481fd04b207741ba825e839744448c4417584b207740ba81d080530db400c85df0402081c32e82590396077401481d082cf0dac0b3431586da3d7c29b40298a2200a41fc4287816a08ca13dc27b03d60a1a00cc391003207f2160c0eb077d087e88f92390af5027605981fd017a02c406380c503f2064c0cb8559043e1294251854f0db2142c12b83cf05a6195421f84fd01390ad62db918884ef07ac601424386e607f2102c36103f906be33185970409068e2ce827682ab11ac0fe40af876a004c4af40938ad643dc32a846f0c3a055431a842f09e617ba02dc05b018a024a04fc9b900260f12049c3ff223e48e40498605040e080448191fb0d0d024e91c81c10ec6081c481405b818a016a03cc63f00f1016e91c82c080a308041f9832300a2016c03786d90e7a03140d1406f817a077a02dc09300de46f402d805106460fcc37385fb040207f427784d30f52001c1ba836f06aa0c945da81b3170d024e037836108d6456203fc347221101be1f9806f090a0f4405a806f090a13940fe84b50dba016c03f93c3232a095c10d824305de10dc3d6876f0f96302c100406f87e6016c03786d9040101be1e683d1087e02d426d405b80a20c8c0ef805b04010146049848500a202bc0fe809f0966462425a832307e6080403780b507a217ec00c80df00fe054e0f082e3041501be1008051015e07f404f80930966462419183f3062a032c2fd8a0301bd0146049848507e601441e7836900dd0146028806f807602bc0c5806e815f024c2599189090a0fcc235916d242202bc270409f838a024c36e8489090e4f0c15a40938402054c04f809302a60cbc19183f3040e02c405a865d2586136c0fe843f01be452c33340df803206bc369836f06ea143c5f540098012037a10fc009043d02de00480b6838700240e14033801200ca0ffc00903fd157e00485908923002424843b980120ee2253c009094d0d060048340833700240cd4435801210d2082c00902090be600482f881570024055429380120a4a198c0090661140e004937a84f3002413c432b80120caa07cc00901f112f600484bc85b7002416d42ef80120bba280c00914c9))))) (q (q (q (ReplayFast.packedGroup 6 0x4b640598141011600ac00d800f0192027439786ad0892449405492b5003a12ec12b9151015e16fc56681b31635007695a81590976095c00e821b063502a601492990456056424f8332813b131c0a3843104561342007c76301061a4436c808904d6003c0d98ac70e09018e36c8763010610f42c492d9028204fc06380c5031601b426d809d099204bc031408b80360224373858f25e61a44397802301161ea40b980c70051022e01580a9157d00ae04484c500561a4406a808b018e00a406c858f0e5e008c0b993670675036604580b900561a4436c84c501120f54222870505f5022e01580d50d22050400d808901b202d405892d9037a00a43d48f5f031a022c0dc8d8c81b31b6426282d3079e0f442e784450e5d035636c80ad01861f6a015c02b01861d3405684c501121d443a780d500460104010893f0eb60e74347868b06ce175206ac02b018602fc00d817c8057050400d802b031a03ea015c0db01aa031c1f881fd01923d7c01540d58282006c1f2818b044e00a2060c0290182022c0d68bd081830ac463981ad1cb5006e00d81fd012700241f380b280c30224126401b8112445400480b301120da400d80b5238a1514138401b8012024c0a080b306d2471424b8495091e0d8426283d700da43f4065825700c2006c3b2838e812700240598369014a050400d90fd04ad022624284b501120f5c00480b306d2024c8e28fc106c202d4058801b0282537412b409387ce07f2044c0930192095404980c7005206e46cf8093018e095401480930112030406491fc818314ac12a8029012602243008abf014f03240ec409384aa0224049825f0926089c2958f5b25b2036465c409384aa02243d480930316025600481408127095401481b91df5022e6358b8918e60e441214077842a3f8202fc54d0335016e45b801303c101561f681fc80a3021c01440458b66041a01fc40b075900ee296918e8067141c2e982f48057351c5d4401f8a7a14e41e9401b8166086c2af4017970e06e45f5400f958a06cc13540098402081c0ad801b003e00242158477002e05140984009803e003c009801b0056002401d8033021a20a2019c02b001e004c00d801f041200ec019820702b60a5425f841f1016183c31582fd11ba43d43258f1a8067118422e89ba803f003c0158009034a0c1c16d400f805604041038201001e006c0ad803305ba10ac00f834f0077095c00587450ad9007e1858009034a00cc100801f016a02b40458c16803f03a400481a5040e0804007803305ba10ac079815b02261c2c81a801f1b16095a00fc01b0056002400f86310ada138c2fb860102660f44101827f1afd00ce00d802b040e056c00483a1085a05741858033034a0ce4907803b04ae02643e8801f07fa237c0fe841504820d1c710403ba41e4b0412b8f53003e1dfc1314033861610b400d820702b61a2c20f8045118e095c2148d8a8037081c0ad8009040200cc00d800f0d2e00ec01f80e90616011408b830b0e161c3481a87231b1607d412b85b9229d011604a809907fa1734950877c807f0b8c079905d06320c2c38682570e46453c42f85b903f6140201dc4df05c60c6a00dc201001e002401982070402011400d81a502b60ce41a4831b02ba389c13e8779261a2a8c68040338056081c0ad80090402004c01981a5060e08d416c82f909be271c174896c806700ac10380090402003c009808705b2137c4e3810513f64eb412b914f10be024c2fe93130a0204cc0fe83df1a7100ae1038009040200cc01d8013005601ec0e182d9116d00ae0ad81a5060e00ac0ae8029261a0cda01dc03307fe130c103815b0012080401d911f22760534236807b018a02fc241848709120694014935d008a10441598051038e091c128803e80a30fbc2ff83c8807700cc1ff84c3040e056c0048201054e0cc401d917f032211ac83580c50906121c244802926ba014402a816b0cba0e441c785fb089e510202ac5ff045e4e7a028c08702b60694208804501ce17fc4a28076808b12f417184908077081c19882a704ae00cc0ad820103fa155401d80bd0162016c98683410d4a1d1a01dc153005100ce02883ff00120cb4103820120f642bc6d980c5017e07f420a82a7066200a42588033215e0144009812105a210ac2bb81a5060e1f3c74940338302082c045834718d60f641de402b8026048416c89d480370b8c0f0400f80520314119400980360804103865d001e002405f82f68037003c00480bf020e0802007c2070012056c05f80c5040217fc00789450ee600a432185dc801f17fc1008009018a00a410380bf0192003c32e839103fa083411383750a29003e100810b001308041038009001e17dc2ff801b005602f4056802902b61414019817b0a9500ce6468d2b03d6346a015c01b0012050c100401b801e180400482010e1e0724081400f8402002425281290401002610382010cba002406181db158207140cf856f03f90026100820700121d5c25380288013081c00d82a700360974004800f016202e402280230402081c32e829903fa00ac01d803301bd00ee26486d90576047a015c6f9137a029a00dc0090402003c01184c9005626f4289805f254a006c25c86d901fa0aec2a1402b80120804103833100550026100800f016202e4103865d027617fc96c852b072207f4004803b0a26) (ReplayFast.packedGroup 6 0x6ae0d680b303560f5c1a281af0b2e14a43f38103008e10947c682570c1e06d20dcc5bd05c106de11c819e835f16c40d541ada13e06ae0d583ff016504c631b8130835706ac02d83d700520d140d78043008e0fd40fc80b902b6154c2cd84ad0be21e743ac8fd7075645a41cc860f077a3e3416a81031f92142429481ac836b153c8bb8886835f00a43f38529018606ac02d818d05aa14b42849113019207e405c815b0aa606b43508d96835b31ec6fe819f197506ae02d83d7068a07e40ad85530b3623bc9cb4029805207e439040a7a082080a024c0b51b2100a60148531009246243f38f8300b6053c00480b30b36056c0538147039e4d740ae8e38835302cc0d38026826704cc06741a782b6016c12b855126a100de01b9314833f00dc98b402f806e00ba0cdc0370525009601b8024832f00dc8a3408d806e02320c8c0371161063601b820a820305542328100810f016c04381aa8067106c019418582aa050a031c5bb00c5060609684db090a02941e7845103cd05f62428495061d05ee274835a82eb2fdc2f38bf2813b027407941739a5636540b78d3e82d7110c22880e882af14e426740cf819e447c1198157000e016c0a681679b22056600483e90165055e0fc815b019e05440458b07160a4e920a8c0931b21053617182d90741033e0208257019e001c0a68d990aa2054a0a6c0cf0c92001c6c883db02a20da40a6879902ae073c0fc820502b60f4c0589400829b033c2ef83db000e05320a8c0cf07b6001c2ef85e3029b07e47b540cf8bbe095c02d8151019e05342f18d9f0a723dac2ce859912fa1fdc0b48197030a34bc5d48d43009e101a0a6c05b04ae054406785df25a252fc2c3814c82af177c07d8e4b0e7607e20a9c1f902b505466c88d990bce15446cf815b0bbe042c0fc414d829a36441b483cd12fa0812067c2330a3e1484067414d9b2213841f38154829705ec0ad4145806e0b92067cd9f0d42368a01cc0cf049200e2008c4ed09d200420a1c20501b6039a00ec0e9003a03ca0a0c0d908a9049e0aa8126827f081406d83d282770dcc1b541318a5a0402097c20501d104a610283d2824f077426d412381160814079412181e6209c073411f840a0f3a08dc0a10041005e00b8324808b001c022405d80ba0a8208bc2170d8d04560038152822704fc2d6410d883a0c5a028c00700a1021e00380868217001c2d94081800e0202084c0070b49041600385aa82070db41a9410186da0d6207fc36d06a903ee1b6857a81e70e540fe40e9871a07f2073c38f03f903861c181fc81bf0e140fe40db87e207f2035c06b03f903661bf81fc81ab0df40fe406d80da07f2060c56103f902de2b381fc81570e040fe40a9871207f2032c06503f9029e23381fc81430d940fe409d86c607f2045c46f03f9022637283088107052c1de407f94a20b8203ec11b0811004e23d801310450036003800c80ef0f0c312817b0e2901a6108854080c719341af854f08c60f048b8912d0eee1a0c0d7405f8b86042201bc0370083002405940378026177c020803700c601dc12b8b9f0c9e100c22e806900b6185418484dd098203a487090b50e16056c3bb84390426198c1ae805f03f901a62ef8b9f0956095c327807d03fa153c03484730c1e01fa034c01300d101f625a911480ef00dc0098309008201ec00991f705c101a603490e1061101a638887dd201e0b82031c595008100de020946100821b7409684cb002607f43fa84d100c6095c7ed846d00b612bc034855302b600dc1af83e100ee09e42cd87b90f6e0ea41a284b30f8100de02d809f201e1f547eb803703f101a602d801309a201a404f8651061a0f9c2cd84d880d31b8402d83e1221d018e02086dd03fa1fd400980630f36153c35f86dd0779018e26887611fea403c8cf83c480c3177c0134041808201a40304041808208dc030c01304050106009830880530124298924d000e073c1264023863a18ea00ec03d0aca007401480230716002406280b3030600ae0ad862f0552095c2819360805312dc00e803d00da44848b14023807a1594147801d9df22eec7a5803d000e16ac9268ef9003a008c317802909aa03146b740298c5e0a92011c02300da0522011c46724e639d421a401d800e073c0c58a4d0305006e7808bf906e63bb2003c009003a001c00d83eb003a001c0e9401d803a018c36586ed0046018426b4023803a018c04486c30e7614ac2b186fb140a00a411586ed00460104a3380070056006c0fe80c10802032426187351e6a02cc7b482570a9e03f410d80b70155018e00e806302a20502031c01d0a56008c04486c30e76158c0208a0500c601f41c3801d0a56055c0c68a0507f60e4203ec1571e6a095c0c68007003607f41ab80c1016603242a7854880c700742958157031a022401186c30e76158c0208a05000e00ac00d806303fa10041ab80c080c700742959467004602240a38f6901fe0074295815702fe519c01180891ed21b0c39d85630082281401480070142018c03e80a70266032a031c6c3003a28142958157031a3e040308391036a2012030c01d0112008c361873b0a56158c0208a050052001c0534041808248740a3875a803b001c00d80db0186069a007cdfb02da38ba003c00701121a440e482fa800f01845e380890d22018403180290db21d8c04180070b12)) (q (ReplayFast.packedGroup 6 0x64c0c78671107a00bc02d843502b611c4a17801101ba012e0fb8e050472344a021c18f163e0adc5758239086900fe339866d007e010c0858118808707e40a4401b83ee006a01fc0ef23a500be29381f4802f03146c84001810a02dc00b81bf037603040f8800118de37cc288803f01624bdc65a8e2900e205bc017403f83e20f5c2a6818717d5000600b81f9016e06fc0dd80c103e2000461a803f171a0164025804f25ce30f201fc017037606fc0f88001186a07e405b80c125ee30f40b7815a8003005c0fc80b7037e06ec060821f03e206c40008071007e1444017819f03b205bc0bc823b044205d497b80d501522cac70a8e37008638320bad313084d00fe00b81bb03e23812000c01703f202dc0df81bb018207c42a68001193602c497083ad02b5000600b81f9016e06fc0dd80c103e206c40008239047600fc05892e1084e056a01fcc8b0d0232fa000c511002e07e405b81bf037603040f880370002016401f8b93018a325201fc1f10a9a02c4970803f02b503060f381f107ae15347758c8104861444060819f006e32f400080b100b205d2060c1b1047208ec68786811e0d005e0f881e7002e1b9c05f8d9a802f07c40f380b707ae153400b80b10d3602d40ba86d90aba3bac15a837504a6093200bc0b703ce07c400b855d197a3bac32e817f031238d475581ed1db609cc15c8e82802f07c40d880b707ae153404a86d9018231bc0d98df30316005c0c3c37504e903061eb81870396024c08f824c816f15341a283d706de09d405b806d012902de042854d068a0f5c1b7827503ce07c41d281bf0376320461a92f7187a05bc0a9408582160702006c00d016e030404241318a5204c41058252849f3fcc03f40df800e068c02d404181be010206bc0d70081055e0ab8040837306e402041a7834e01020dac1b50081021e043804080c7018c020417582ea0102011c023008103ee07d8040808b0114020424d86d20102125c283008104460888040848b1104020424389ea0102120c55f008108de3eb8040846b13e4020410b82160102117c45b008106be0d78040825704ac020422d967a0102030c061008106b60d6804084571ff40204227a57e01020cbc197008106ae0d58040835306a4020421fa5ca01020d0c1a10081060e0c1804082f705ec020421da83e010210dd0e900810866a048040842b19ac020416382c601020afc15f0081084e3a98040826304c40204125824a010208ec11d0081044e089804084232c2c020410182020102107d00f0081083687f804084174bac020420999be0102103d2e3008108062a8804083ff16f402041fd8bc201020fdc59d008107de2cd804083eb3df402041f387ba01020f8c5e70081079e2f2804083c717ac02041e18bda01020edcf7b008107662a9804083af153c02041d38be201020d1c0410216068a07ec0fd008100361ed86230182003209dc445154a2db409d8b708393171c8c581c88147125c05141c98b8e0b020e1c1c30319071e3bf8f530c41071618592c083872e9c03f416582ca4c3c1b541bda62601da0dbc15501d1037e2ef80de82af177c0ab41b58bbe133a011c5df004503ee2ef80fa808b177c022410b8bbe042a0d7c5df26d506b62ef858c832f177c0cb41ab8bbe3e420d4c5df1ed506862ef84988307177ca5f417b8bbe3e4a0b1c5df26a5057e2ef84f08263177c9ab41258bbe412a08ec5df24f1044e2ef93428203177c55440fd8bbe1752070d35104b1037e29d84ce807b031401e810109b503760eb81d081af095c2a8825881a703cc04e8b09014302840b1403385aa10d40d0803281732a8c7038e3b02da2fea059c4a90011003e0078bee8157031413a40819bf638bc0b78ef680bb14fc04e404381a2092c22a866d0549009e21d8bad091a36f2002c027000a037c07080c9005207e40ad802b944e01745cc4027800a009c0fc815f02f60582013c1f901c2037c0558029080a056c30f935c800b03240024009a45609bc21a4005801200140d580271b4e1f9c07f91130a5a031c0fc81a90d220202013c03d000a06ac1eb802703f203ec0158183035100ae07d82570166153c23183450c1e14b40da91a902061e0c015805b2502122a015c63d0055009e0e0800504ae118c0de83d700520d1405c804303be035c2cb80b3036a153c30781f90be203ec3d2879f07661d543bb843506ee09bc219828120a1001601480270172010c06b80048173369c06181de800b02cc0de802700520014021803d03be14a408181f9084a056c9a9855302c6133c51340278012034c01e8005016600a40fc815b0aa6009c7e4810309d2058c5134027835600a40de80d3008602e40e0930301fa00f4059842506a2016c06e8113073e009c76e8d031bda31a46598599036d044e234840503f2131479585d1099e06ba06ec2b901b903f606981ab01fa029498140fd81fa00f400281bd005204940fc82b902b6057c06e8fc90206019c296826d0291037623884350c6e09b2069c029037a034c06e81130869037606e8470822702cc0de8029028e04c408e815b0aa6031c07f840508d24d748898a2681bb085c738820e81a7034c06e82b929c606b206ec0dd086a04c413640d382260ae406941bd808e03fc20b9113035600a40048405260613140d7c0b303f2031c0ad855326ba289a0d6c39f1b01) (ReplayFast.packedGroup 6 0x382016c05b002a006c2618017005607dc0ad8df71de62dbc0b7820103b238b412b808b26b9006e00b802d003600ae32e80288037004402d8015005600b40ad801b002e038497481d9005e001414f80f3000201ba017c1fb00ea041c3c38898805b00ac00a829b007500ae00a805b0022095c070820103ae056c0368061031207e40a6810701860832013c20500aa06da00dc08b03b2038200bc18d00b6068c0fc80170022016c0ad801b04ae1854017401b82b6004400a805b01c24ba40ec80530116031c07440178022005400b801b03d2056c37c81a701ad005e02d81a303f2005a00dc05b0033068c0fc40178022005400b853300b6068c00c82d5086a09240f481a708d2405c2438541234617d432b831e8033016c00a801a802f005c206801904b6038a00cc01500b600440d181cd037607dc0d882d5086a091c7858313082601cc00c840f1a2500660d88d051cfe03340164017802a004400c80170312095c02d815b0402038200cc01500b6096c21a82d50035005608581cf0029005e37c81e8802b010c00a812502c6042c01e80170032001429481f50b1200fc01a833f022600ac0134035807e006429481f50b12042c01e8005002e010c00a8163022600d411d8026806b36f40f58c99016a349a013c15b0b72146c0138c4704ee02c43c78b8b02da30ea013c19f006e01cc11b80b10f1e009a015c3b304524d641644019821607e400c8113002e010c00a812500b6004401c80508033044c08581c1002a010c00b802b007a058c00c402b8a3614646f84019803237c463680571ca900660158c331b7a01cc01880191ec20232015c0350e261c7c73380198b0207940f5819d00e6300c3c78c3a802f042c00b82570402054a00bc019086a051c01e81e70086042c14d815b03b2022c00b80051ee64d74040401782b60764045816302ca07640f38017018e03240154019807a079c0218015024a016c008861b0c2e095c00c8529010a012c01c82ad047e08a41619359058d012e02d8011009d006602d8015007a079c02181250022012c01c8018809f0b5481e8469009e1be201cc61704ae186c10b83cb26b21be481e80c700ed006601e81e7009607d42c4857f002a016c30885350a1a010c02c823b047e08a400c82c300720b1a02cc10b0b2e37bc6dd86f5067a04dc03986de80970054092810b000a012c156823d044a33749ac8dc6809708ec12f403d80860054085805b00b20014294820b00ca185c12b8087007a012c179403d821614a4105800503f2056c0ec808b0262034c1268ef9096600f2043c2f1047637fa032c0590a52082c089810b0382010c00a816300b610d403282570c2607e40ad82011cca37fc02b8c7c80cb0a6c0b0815b161203140b94059831a042c0fc81130382010c0b1808700b2024c13a806500d602a408682ff03423b7a054c27500ca01ac05880c5054e05ac13a92dd01d211fc102807b0499021e08581f902b6010c0b180c7019205840154077821607e40ad843505aa133202cc10b03f2056c0898043002a058c02d8059086a185c16a805104ae0bcc0ec808b025e3a9202cc1130216070400a821700b2082c7728df91cbe31dc28c805680b3085c08581f902b6044c0e080430a1201640ec8017802e09d202cce5b18e637d402bc073006d0146028823b186637d41d28df080a30ecc00c833f007208a4164404fa02e4d642a0404b847637e2021c1130306161c2c1858909fe147c00a8163021606540bd81b50bde073c0218045004639ac64282eb1c0e3bbc039851d047600da022c0db04a5010e0ad80050716094c01180b8802b00540ad803f821607e200ac169002200540c1817b0b12160c5c08b7f1e1a39b402b8dc4802b042c00880151e0a38f40e7816f1c1100be12b82011e0900560b4802e8023183c14080150a9a004412b86650f761e84290819502f603ec0ed81a902b646dc29f825d0086016c0fb81e303a60f5c01f4043802200540ca81af0a4206a40af8300807f008c7028e39025205b40588bf8802b00fc02d801104ae005414081f90c1e042c06f81fb017e02f4061864f041203b413a82030b6e4d1a01fc015007e097402281f8807f004400a811d0077021c0fc402f82c6058200ac2a70023004412e829b0ce2051c3398015005e056c9ae8076805f031406380ce802b004412e829b0ce22c7c00a815b16e22c7c0b7930d165d00565b8814b1549004633886730022005401d813a802b00fc02d8435002a08c4089804b003707dc0d84015886a016c008803f0ce219cc00a883d005e006c08882450472088c02181f719263a1200dc43500b616e421080fd00f6018416a903d0406116411740158022016c01f866d0ce618cc027820b086a014433880150d56006c030827501b60b54101824b0779005610f80150cda19cc20c802908e2077c06882bf027a1152027c43500a2016c02780052222018416a9441040606e40ac8efc809f016c21186ab090e127403086cd05aa07e410181b90336056c09581428087380470381fd1c0900460088633007e010c0c9818f0cda19c4339805b086a056c23880d10f86013c2cb810102c6082c0fa930f01ba0b5410182e1095a0564116819901020ef406c83c728a9013e0c9815b086a016c02782d5058a4d7406e404f840612b40fb820d045a2dec0a04011807e))) (q (q (ReplayFast.packedGroup 5 0x6340d181f9000a000c01b81f7001207740aa815b001e0bbc018809f030a0314058801a801f063434e80010006055425681f70d0a3fcc0ff87d50fb23f5c3d086a30456183c2a68201036e413412b4009831a07dc049807f1fe607fc01a87d8800b063400881a3000a00a400181f70d3a07e405f80c502b6000400a815500121a0400782d5086a099417f802302c60174019402382c20f8a007c4e7027213ea004c18d0d3a00040d180290012011c05984050006045c21a826702b600540aa84c303ee0bfc9ae800f03e6008c019c1df05721b52011c18d03460054002869d0262020a007c18d03460014014800e802b06340fb809303b2074c85287a680231a74000818d0006068c00285b70052004408180150a5a0022008c18d0006068c00285b70052004401180cb00d61bdc0594023805202449a380b28023063400881a303f2000c0ad8155000a16dc0148037016207bc413812100ce02740504011831a000c0938489090e12140aa81a303f2001401481f70d3a006c0228205026202c405680f30362077c29185390066076a001c0030d3a004432a94410072000434e803b031a068c0fb8ead03f202fc06480b5018a4c4c6418efb19822fe471c8093004a05c42e040118006063401b81f70d3a00040d282ff00223b746c084970176082c76f8023019202d41e84011831a00dc0fb869d034a0bfc76e8457002100ee05d820a806f00dc01c812d032100e60c6869d0002068c0fb80cf1b3e35bc06381cf03f22ea4697817702b500de0c6815928661dfc7fa824f0996000c32a901d0b7205640fb94330f0a00d63d081e080630264108402f819202aa016c1c7046900ae7fa820e8037015426d8485023d00660528019092e0fd49e5818080330fd405287650301005e02d8fdb04ad004605d81f48007095c00b869d002207dc756800302f6056c1008ea880070064001401184ae0a2c001c2030036056400b84ad03ee00ac001924508c21e0c3bb84811ade033c6cf8233021600146c480a7066210d40a2821b029e1ccc09a8d2e800700ac23a84470036056425681f7061608d43bf87811ea61d6488381c508fa03dc07a809707560ec401880030de2023408580111df500ae12b93ad0037095c0ac84ad03ee49143c287a10036056c0f0802b00320c22015c5b90c5a008c0528219027d006e10081d2802f1a740004015808e03fa008c0c91b3d0006000819502b6005402d8011154605740e88e3d0d4238e2000c00103f2005402d80df03f604540d84001812a005c00280150056056c00d802d005e08040ec800103ce095c0aa81df00f602f4091820701a500be00a805b0022) (ReplayFast.packedGroup 4 0x4400482411b21000e000818d01be07e40ad805b001e0314001800b027e047c0028275005206f2002c01f1ef206ac0be40038002063400780bf018a037c0fc815b00b600241db809303b2000c00283db02ad00166398bed196e013401280710135000e000818d01be07e40ad81d90126003c05f80c500b6131400183d3087e11442278547000a004c77a400587a20f4c00184c5000a0034290817c802707640498cb70c16073c0dd802903d60eea007c01102ce003a008c0010c92016a007c00f0196002419580f903920544035400f8012059c044818d01be0244047801901d603e401080a307ed0036228843f0a3e0102004c18d01be07e40ad80090126076477b8001031a002406f81f900b600341ed8004801b002404980488013043c00481328017000402d82050116007432f813f023e06b4242800b00190026000815522aa016a002c01f0369000e2228cda8003063400181a303ee001400081d5037e06c416a800f02aa030c05f808f012202b405e8009024e10d400d80e703e601a4009811a801f024c004c001018602fc6c84001831a068c0fc80090002056c001807b012607dc0ec81d30f3e1ddc8cd825680030634001800900f6068c0fc8005006e1a740ee800102b6095c100829500f205ec0178ea1004e11e40f980ae8013)) (q (ReplayFast.packedGroup 3 0x60088007011212d4002812d024e01fc000801901260052004c1d70019000e06d8002800f001c0098191005a020a003c00700260644250800301b603c43c587430012002c0a940138026005c1fa8013000a01fc1138082802f00440498005000636cc12b807f002b020c1cc806280270014009807f00be020a002c011000a05540ee9154800b004425a807d01ca04243458105069616e42cb807b04ae11cc3078093042608740f4879f08ca18f40028434802701540014007800e0042000c001002d0046000805a801f51fc0c6400d85ae0632005d0bd03190026182818c800b063404982910429000e00180a5016a) (q (ReplayFast.packedGroup 1 0x1c0e14009894249143c58743001d001600081911b6e1dfc002802b00fd0016008800504ae001e003948b0111001600081911b6e1e0c3bb845f0011) (ReplayFast.packedGroup 0 0x206440cb80030012095a001c0110002064400280030106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29261 : (runProg 6 (evenMask 217) (s29261,get4 s29261 0) p29261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h27 h38 h64 h72 h76 h78 h87 h88 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29261 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4102 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5306,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R Z2096 u102 102),Z6892,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u88 Z2882 88),(R (R Z7482 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4604,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,Z5801,Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z7031,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3104 u128 128),Z7721,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4984 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u27 Z1578 27),(R Z6276 u16 16),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2518 113),Z7270,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,(R (R Z7845 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u88 Z1020 88),(R Z5097 u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1874,(R (R Z6712 u64 64) u128 128),Z1874,Z1874⟩,⟨(R u49 Z2694 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1312,Z5438,Z1312,Z1312⟩,⟨Z2202,(R Z6929 u16 16),Z2202,Z2202⟩,⟨Z2972,Z7539,Z2972,Z2972⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1461 u91 91),Z5992,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7101,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3176,Z7754,Z3176,Z3176⟩⟩,⟨⟨Z772,(R (R Z5023 u12 12) u76 76),Z772,Z772⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7298 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3525⟩,⟨⟨(R u93 Z1077 93),(R Z5155 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1949 38),(R Z6770 u16 16),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u38 Z2754 38),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4232,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,Z5611,Z1330,Z1330⟩,⟨(R u107 Z2229 107),Z6961,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2994,Z7592,Z2994,Z2994⟩⟩,⟨⟨(R u72 Z394 72),(R (R Z4927 u12 12) u76 76),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u93 Z1510 93),Z6072,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7169 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,Z7783,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5046 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6506,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7318 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩,⟨⟨(R u88 Z1125 88),(R Z5182 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2021,Z6796,Z2021,Z2021⟩,⟨(R u23 Z2805 23),(R (R Z7422 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3866⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4554,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1351,Z5770,Z1351,Z1351⟩,⟨(R u43 Z2248 43),Z7005,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3067,(R (R Z7622 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4948 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1538,Z6178,Z1538,Z1538⟩,⟨(R Z2486 u128 128),Z7200,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3337,Z7818,Z3337,Z3337⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z5067 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u107 Z1815 107),(R (R Z6600 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,(R Z7351 u16 16),Z2662,Z2662⟩,Z3680⟩,⟨⟨(R u23 Z1159 23),Z5237,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2055,Z6850,Z2055,Z2055⟩,⟨Z2841,Z7456,Z2841,Z2841⟩,(R (R (R Z4052 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4108 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5375,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨(R u27 Z1418 27),Z5812,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2317 109),Z7045,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3119 45),Z7733,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4988 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1582,Z6296,Z1582,Z1582⟩,⟨Z2522,Z7281,Z2522,Z2522⟩,⟨Z3462,(R (R Z7850 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u88 Z1026 88),(R Z5120 u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1878,Z6725,Z1878,Z1878⟩,⟨(R u113 Z2714 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4170 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1316,Z5478,Z1316,Z1316⟩,⟨Z2206,Z6933,Z2206,Z2206⟩,⟨Z2978,Z7548,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1465 u76 76),Z6032,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2335 45),(R (R Z7136 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),(R (R Z7762 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z776,(R (R Z5027 u12 12) u76 76),Z776,Z776⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6384,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7303 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3569⟩,⟨⟨Z1101,(R Z5161 u78 78),Z1101,Z1101⟩,⟨(R u38 Z1962 38),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2775,Z7402,Z2775,Z2775⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1336,Z5616,Z1336,Z1336⟩,⟨(R u107 Z2234 107),Z6967,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2998,Z7599,Z2998,Z2998⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R (R Z4932 u12 12) u76 76),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u93 Z1516 93),Z6086,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7175 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3236 u64 64),Z7788,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z906,(R (R Z5050 u12 12) u76 76),Z906,Z906⟩,⟨Z1755,Z6534,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7323 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩,⟨⟨Z1131,(R Z5186 u78 78),Z1131,Z1131⟩,⟨Z2032,Z6802,Z2032,Z2032⟩,⟨Z2818,Z7440,Z2818,Z2818⟩,Z3875⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4568,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1356,Z5776,Z1356,Z1356⟩,⟨(R u107 Z2271 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3077 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4953 u12 12) u76 76),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1546 93),Z6226,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2506 113),Z7242,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,(R (R Z7826 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z989,(R Z5071 u78 78),Z989,Z989⟩,⟨(R u107 Z1828 107),Z6638,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2669,(R Z7357 u16 16),Z2669,Z2669⟩,Z3686⟩,⟨⟨(R u23 Z1163 23),Z5268,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u38 Z2063 38),Z6859,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R Z2861 u64 64),Z7463,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z4060 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4116 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1286 93),Z5380,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,(R Z6921 u16 16),Z2176,Z2176⟩,⟨Z2953,Z7523,Z2953,Z2953⟩⟩,⟨⟨(R u72 Z285 72),Z4696,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1426,Z5848,Z1426,Z1426⟩,⟨(R u109 Z2323 109),(R Z7059 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7740 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5014 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1592 23),Z6326,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2526 49),Z7288,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3467⟩,⟨⟨Z1031,(R Z5125 u78 78),Z1031,Z1031⟩,⟨Z1886,(R Z6732 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4180 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1320,Z5496,Z1320,Z1320⟩,⟨(R u43 Z2221 43),Z6940,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2985,Z7558,Z2985,Z2985⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1497 93),Z6042,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z7149,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3203,(R (R Z7768 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z5038 u12 12) u76 76),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1657,(R (R Z6400 u64 64) u128 128),Z1657,Z1657⟩,⟨(R u113 Z2558 113),(R Z7307 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3578⟩,⟨⟨Z1105,(R Z5173 u78 78),Z1105,Z1105⟩,⟨(R u38 Z1967 38),Z6784,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R Z2783 u102 102),Z7407,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4356,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1342,Z5639,Z1342,Z1342⟩,⟨(R u107 Z2239 107),Z6994,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7611 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4936 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1530,Z6094,Z1530,Z1530⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7183 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),(R (R Z7795 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z923,(R (R Z5054 u12 12) u76 76),Z923,Z923⟩,⟨Z1777,Z6562,Z1777,Z1777⟩,⟨Z2646,(R Z7328 u16 16),Z2646,Z2646⟩,Z3654⟩,⟨⟨(R u88 Z1135 88),(R Z5190 u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2046,Z6812,Z2046,Z2046⟩,⟨Z2830,Z7445,Z2830,Z2830⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4577,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u27 Z1361 27),Z5780,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2299 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3093,Z7693,Z3093,Z3093⟩⟩,⟨⟨Z618,(R (R Z4960 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1552 93),(R Z6240 u16 16),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2510 113),Z7252,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,(R (R Z7832 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z997,(R Z5079 u78 78),Z997,Z997⟩,⟨Z1850,(R (R Z6686 u64 64) u128 128),Z1850,Z1850⟩,⟨Z2674,(R Z7363 u16 16),Z2674,Z2674⟩,Z3712⟩,⟨⟨(R u23 Z1167 23),Z5273,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u72 Z2082 72),Z6874,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7469,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R (R Z4082 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4124 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1308,Z5409,Z1308,Z1308⟩,⟨Z2198,(R Z6925 u16 16),Z2198,Z2198⟩,⟨Z2962,Z7531,Z2962,Z2962⟩⟩,⟨⟨(R u23 Z320 23),Z4712,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1452,Z5869,Z1452,Z1452⟩,⟨(R u109 Z2327 109),Z7077,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7747 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z750,(R (R Z5018 u12 12) u76 76),Z750,Z750⟩,⟨(R u93 Z1614 93),Z6336,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2530 49),(R Z7293 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3493⟩,⟨⟨Z1039,(R Z5151 u78 78),Z1039,Z1039⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6765 u16 16),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2745,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2745,Z2745⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4216,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1324,Z5503,Z1324,Z1324⟩,⟨(R u43 Z2225 43),Z6950,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,(R (R Z7563 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1503 93),Z6058,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7162 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3207 u128 128),Z7777,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5042 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1668 88),Z6440,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2602 113),(R Z7314 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩,⟨⟨Z1115,(R Z5177 u78 78),Z1115,Z1115⟩,⟨Z2006,Z6789,Z2006,Z2006⟩,⟨Z2787,Z7414,Z2787,Z2787⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4460,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1346,Z5757,Z1346,Z1346⟩,⟨(R u43 Z2243 43),Z7001,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),(R (R Z7617 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4943 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1534,Z6116,Z1534,Z1534⟩,⟨(R Z2482 u128 128),Z7192,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3321,(R (R Z7807 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z933,(R Z5060 u78 78),Z933,Z933⟩,⟨Z1781,Z6588,Z1781,Z1781⟩,⟨Z2652,(R Z7344 u16 16),Z2652,Z2652⟩,Z3672⟩,⟨⟨Z1139,Z5203,Z1139,Z1139⟩,⟨(R u38 Z2050 38),Z6843,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R Z2837 u87 87),(R (R Z7452 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4582,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1382 27),Z5788,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2308 45),(R (R Z7026 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3100 u128 128),Z7700,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4964 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1563,(R Z6258 u16 16),Z1563,Z1563⟩,⟨(R u113 Z2514 113),Z7259,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3418,Z7837,Z3418,Z3418⟩⟩,⟨⟨Z1004,(R Z5086 u78 78),Z1004,Z1004⟩,⟨Z1864,(R (R Z6698 u64 64) u128 128),Z1864,Z1864⟩,⟨Z2678,(R Z7367 u16 16),Z2678,Z2678⟩,Z3722⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5283,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2092,(R (R Z6880 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2872,Z7476,Z2872,Z2872⟩,(R (R Z4094 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4104 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5307,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6896,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2885 88),Z7483,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4608,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u27 Z1414 27),Z5802,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2314 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z7727,Z3105,Z3105⟩⟩,⟨⟨Z688,(R (R Z4985 u12 12) u76 76),Z688,Z688⟩,⟨(R u27 Z1579 27),(R Z6278 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2519 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3456,(R (R Z7847 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u88 Z1021 88),(R Z5098 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1875,(R Z6715 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R Z7377 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩,⟨⟨⟨Z35,(R Z4162 u78 78),Z35,Z35⟩,⟨Z1313,Z5440,Z1313,Z1313⟩,⟨Z2203,(R Z6930 u16 16),Z2203,Z2203⟩,⟨Z2973,Z7541,Z2973,Z2973⟩⟩,⟨⟨(R u72 Z333 72),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1462 u76 76) u91 91),Z6012,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 Z2332 45),Z7102,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),Z7755,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z773,(R (R Z5024 u12 12) u76 76),Z773,Z773⟩,⟨(R (R Z1648 u16 16) u64 64),Z6364,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7300 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3540⟩,⟨⟨(R Z1091 u87 87),(R Z5156 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u38 Z1955 38),(R Z6773 u16 16),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2762,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2762,Z2762⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4240,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1333,Z5612,Z1333,Z1333⟩,⟨(R u107 Z2230 107),Z6962,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2995,Z7593,Z2995,Z2995⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z4928 u12 12) u76 76),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1513 93),Z6074,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7171 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3232 u64 64),Z7784,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z883,(R (R Z5047 u12 12) u76 76),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6518,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩,⟨⟨Z1126,(R Z5183 u78 78),Z1126,Z1126⟩,⟨Z2022,Z6797,Z2022,Z2022⟩,⟨(R u23 Z2807 23),Z7434,(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3868⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4556,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1353,Z5771,Z1353,Z1353⟩,⟨(R u43 Z2250 43),Z7006,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3073 u64 64),Z7623,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4949 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1539,Z6194,Z1539,Z1539⟩,⟨(R u49 Z2490 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,Z7819,Z3351,Z3351⟩⟩,⟨⟨(R Z985 u87 87),(R Z5068 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1818 107),Z6620,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2663,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2663,Z2663⟩,Z3682⟩,⟨⟨(R u23 Z1160 23),Z5241,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2057,Z6851,Z2057,Z2057⟩,⟨Z2843,Z7457,Z2843,Z2843⟩,(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4110 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R Z1249 u87 87) 88),Z5377,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z7496,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4684,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u27 Z1420 27),Z5814,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2320 109),Z7049,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3134 109),Z7736,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z696,(R (R Z4989 u12 12) u76 76),Z696,Z696⟩,⟨(R u27 (R u23 Z1589 23) 27),Z6312,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u49 Z2523 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R (R Z7851 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u88 Z1027 88),(R Z5122 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1879,Z6726,Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R Z7383 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1317,Z5490,Z1317,Z1317⟩,⟨(R u43 Z2212 43),Z6936,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2979,Z7552,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z381 72),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u93 Z1493 93),Z6034,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z7138,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3184 u64 64),Z7763,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z5028 u12 12) u76 76),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1652,Z6386,Z1652,Z1652⟩,⟨(R u113 Z2555 113),(R Z7304 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3570⟩,⟨⟨Z1102,(R Z5162 u78 78),Z1102,Z1102⟩,⟨(R u38 Z1964 38),Z6779,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2778,Z7403,Z2778,Z2778⟩,Z3843⟩⟩,⟨⟨⟨Z88,Z4262,Z88,Z88⟩,⟨Z1337,Z5622,Z1337,Z1337⟩,⟨(R u107 Z2235 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,Z7601,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4933 u12 12) u76 76),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u93 Z1517 93),Z6088,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2435,(R Z7177 u16 16),Z2435,Z2435⟩,⟨Z3237,(R (R Z7790 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z907,(R (R Z5051 u12 12) u76 76),Z907,Z907⟩,⟨Z1771,Z6542,Z1771,Z1771⟩,⟨Z2626,(R Z7325 u16 16),Z2626,Z2626⟩,Z3641⟩,⟨⟨(R u88 Z1132 88),(R Z5187 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2038,Z6803,Z2038,Z2038⟩,⟨Z2819,Z7442,Z2819,Z2819⟩,Z3876⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4570,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1357,Z5777,Z1357,Z1357⟩,⟨(R u107 Z2273 107),Z7016,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3078 u64 64),(R (R Z7631 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4956 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1547 93),(R (R Z6230 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2507 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7827,Z3359,Z3359⟩⟩,⟨⟨Z991,(R Z5072 u78 78),Z991,Z991⟩,⟨Z1833,Z6646,Z1833,Z1833⟩,⟨Z2671,(R Z7358 u16 16),Z2671,Z2671⟩,Z3707⟩,⟨⟨(R u23 Z1164 23),Z5270,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2066,Z6865,Z2066,Z2066⟩,⟨(R (R Z2862 u24 24) u64 64),Z7464,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,(R (R Z4062 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4118 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1287 93),Z5388,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,(R Z6922 u16 16),Z2177,Z2177⟩,⟨Z2957,Z7526,Z2957,Z2957⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4700,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1428,Z5852,Z1428,Z1428⟩,⟨(R u109 Z2324 109),(R Z7062 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),Z7742,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5015 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1601 93),Z6328,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2527 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩,⟨⟨(R u88 Z1032 88),(R Z5126 u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1887,Z6744,Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R Z7388 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4182 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,Z5499,Z1321,Z1321⟩,⟨(R u43 Z2222 43),Z6941,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,(R (R Z7560 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z386 72),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1498 93),Z6044,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3204,Z7772,Z3204,Z3204⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z5039 u12 12) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u88 Z1659 88),Z6412,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨Z2574,(R Z7309 u16 16),Z2574,Z2574⟩,Z3601⟩,⟨⟨Z1112,(R Z5174 u78 78),Z1112,Z1112⟩,⟨(R u38 Z1968 38),Z6785,(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R Z2784 u102 102),Z7408,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4448,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1343,Z5644,Z1343,Z1343⟩,⟨(R u107 Z2240 107),Z6995,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3028 107),Z7612,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z455,(R (R Z4937 u12 12) u76 76),Z455,Z455⟩,⟨Z1531,(R (R Z6100 u64 64) u128 128),Z1531,Z1531⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7184 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3262 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z930,(R (R Z5055 u12 12) u76 76),Z930,Z930⟩,⟨(R Z1778 u102 102),Z6572,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2647,(R Z7330 u16 16),Z2647,Z2647⟩,Z3656⟩,⟨⟨(R u88 Z1136 88),(R Z5191 u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2047,Z6813,Z2047,Z2047⟩,⟨Z2834,Z7448,Z2834,Z2834⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4578,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 Z1362 27),Z5781,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2300 45),Z7022,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3094,Z7695,Z3094,Z3094⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4961 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1554 93),(R Z6244 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2511 113),Z7253,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3378,Z7833,Z3378,Z3378⟩⟩,⟨⟨Z998,(R Z5081 u78 78),Z998,Z998⟩,⟨Z1853,(R (R Z6688 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2675,(R Z7364 u16 16),Z2675,Z2675⟩,Z3713⟩,⟨⟨(R u23 Z1168 23),Z5274,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2083,Z6875,Z2083,Z2083⟩,⟨Z2867,Z7470,Z2867,Z2867⟩,(R (R Z4084 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4128 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1309,Z5413,Z1309,Z1309⟩,⟨Z2199,(R Z6926 u16 16),Z2199,Z2199⟩,⟨Z2965,Z7532,Z2965,Z2965⟩⟩,⟨⟨(R Z322 u8 8),Z4720,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1454,Z5871,Z1454,Z1454⟩,⟨(R u109 Z2328 109),Z7078,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7748,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z756,(R (R Z5019 u12 12) u76 76),Z756,Z756⟩,⟨(R (R Z1623 u87 87) u91 91),Z6338,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2531 49),(R Z7294 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩,⟨⟨Z1042,(R Z5152 u78 78),Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R Z6766 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u38 Z2748 38),(R Z7392 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4218,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1325,Z5505,Z1325,Z1325⟩,⟨(R u107 Z2226 107),Z6954,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2990,(R (R Z7565 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4921 u12 12) u76 76),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u93 Z1506 93),Z6062,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7163,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3208 u128 128),Z7778,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5043 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1674 u128 128),(R (R Z6446 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2603 113),(R Z7315 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩,⟨⟨(R u88 Z1122 88),(R Z5178 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2017,Z6790,Z2017,Z2017⟩,⟨Z2795,Z7417,Z2795,Z2795⟩,Z3862⟩⟩,⟨⟨⟨Z139,Z4464,Z139,Z139⟩,⟨Z1347,Z5758,Z1347,Z1347⟩,⟨(R u43 Z2244 43),Z7002,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),Z7618,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z495,(R (R Z4945 u12 12) u76 76),Z495,Z495⟩,⟨Z1535,Z6140,Z1535,Z1535⟩,⟨Z2483,Z7193,Z2483,Z2483⟩,⟨Z3324,Z7812,Z3324,Z3324⟩⟩,⟨⟨Z934,(R Z5063 u78 78),Z934,Z934⟩,⟨(R Z1782 u102 102),Z6592,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2653,(R Z7347 u16 16),Z2653,Z2653⟩,Z3674⟩,⟨⟨Z1140,Z5207,Z1140,Z1140⟩,⟨(R u38 Z2051 38),Z6844,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R Z2838 u87 87),Z7453,(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4584,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1383 27),Z5797,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2309 45),Z7027,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3101 u128 128),Z7703,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4965 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1571 u78 78),(R Z6260 u16 16),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2515 113),Z7260,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R (R Z7839 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1005,(R Z5087 u78 78),Z1005,Z1005⟩,⟨Z1866,(R (R Z6700 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2679,(R Z7368 u16 16),Z2679,Z2679⟩,Z3735⟩,⟨⟨(R u88 Z1240 88),Z5298,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u72 Z2093 72),(R (R Z6882 u64 64) u128 128),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u88 Z2873 88),(R (R Z7478 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩,(R (R Z4096 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4105 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1245 88),Z5310,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6901 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2887 u128 128),(R (R Z7485 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4616,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1415 27),Z5803,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2315 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R (R Z7729 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4986 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u23 Z1580 23),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2520 113),Z7274,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3458,(R (R Z7848 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u88 Z1022 88),(R Z5099 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1876,Z6716,Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R Z7379 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4166 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1314,Z5441,Z1314,Z1314⟩,⟨Z2204,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2204,Z2204⟩,⟨Z2975,Z7542,Z2975,Z2975⟩⟩,⟨⟨(R u72 Z335 72),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R Z6026 u64 64) u128 128),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u45 Z2333 45),Z7104,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3180 u64 64),Z7757,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z774,(R (R Z5025 u12 12) u76 76),Z774,Z774⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6366,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7301 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3553⟩,⟨⟨Z1095,(R Z5158 u78 78),Z1095,Z1095⟩,⟨(R u38 Z1956 38),(R Z6774 u16 16),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2769,Z7398,Z2769,Z2769⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1334,Z5614,Z1334,Z1334⟩,⟨(R u107 Z2232 107),Z6965,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2996,(R (R Z7596 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z4930 u12 12) u76 76),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u93 Z1514 93),Z6078,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),(R (R Z7786 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z894,(R (R Z5048 u12 12) u76 76),Z894,Z894⟩,⟨Z1731,(R (R Z6530 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2614 113),(R Z7321 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩,⟨⟨Z1127,(R Z5184 u78 78),Z1127,Z1127⟩,⟨Z2025,Z6798,Z2025,Z2025⟩,⟨Z2815,Z7435,Z2815,Z2815⟩,Z3873⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4562,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1354,Z5772,Z1354,Z1354⟩,⟨(R u107 Z2269 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3074 u64 64),Z7624,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4950 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1540 u29 29),Z6198,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u49 Z2496 49),Z7223,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,Z7820,Z3352,Z3352⟩⟩,⟨⟨(R Z986 u91 91),(R Z5069 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u107 Z1819 107),(R (R Z6628 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2665,(R Z7353 u16 16),Z2665,Z2665⟩,Z3683⟩,⟨⟨(R u23 Z1161 23),Z5242,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u38 Z2060 38),(R (R Z6855 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2846,Z7459,Z2846,Z2846⟩,(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4112 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,Z5378,Z1254,Z1254⟩,⟨Z2155,(R Z6918 u16 16),Z2155,Z2155⟩,⟨Z2942,Z7518,Z2942,Z2942⟩⟩,⟨⟨(R Z268 u8 8),Z4688,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u27 Z1422 27),Z5838,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2321 109),(R Z7053 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3137 109),Z7738,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4990 u12 12) u76 76),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6316,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2524 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R (R Z7852 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u88 Z1028 88),(R Z5123 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1884,Z6727,Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R Z7384 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1318,Z5491,Z1318,Z1318⟩,⟨(R u43 Z2213 43),Z6937,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2983,Z7553,Z2983,Z2983⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1494 93),(R Z6038 u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7142,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3193,(R (R Z7765 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u72 Z812 72),(R (R Z5036 u12 12) u76 76),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u88 Z1653 88),Z6392,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2556 113),(R Z7305 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩,⟨⟨Z1103,(R Z5163 u78 78),Z1103,Z1103⟩,⟨(R u38 Z1965 38),Z6780,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R Z2781 u102 102),Z7405,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4280,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1338,Z5635,Z1338,Z1338⟩,⟨(R u107 Z2236 107),(R (R Z6991 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),Z7602,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4934 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1518 93),Z6090,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2456 u64 64),(R Z7178 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3258 u128 128),Z7791,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z908,(R (R Z5052 u12 12) u76 76),Z908,Z908⟩,⟨Z1772,Z6552,Z1772,Z1772⟩,⟨Z2628,(R Z7326 u16 16),Z2628,Z2628⟩,Z3652⟩,⟨⟨(R u88 Z1133 88),(R Z5188 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2043,(R (R Z6805 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2821,(R (R Z7443 u64 64) u128 128),Z2821,Z2821⟩,Z3878⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4572,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1358,Z5778,Z1358,Z1358⟩,⟨(R u107 Z2274 107),Z7017,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3082,(R (R Z7632 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4957 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1549 93),(R (R Z6232 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2508 113),Z7248,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,(R (R Z7829 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z992,(R Z5075 u78 78),Z992,Z992⟩,⟨Z1837,(R (R Z6650 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2672,(R Z7360 u16 16),Z2672,Z2672⟩,Z3708⟩,⟨⟨(R u23 Z1165 23),Z5271,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2080,Z6869,Z2080,Z2080⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7467 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R (R Z4070 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4120 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1304 u91 91),Z5399,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2178,(R Z6923 u16 16),Z2178,Z2178⟩,⟨Z2958,Z7527,Z2958,Z2958⟩⟩,⟨⟨Z300,Z4704,Z300,Z300⟩,⟨Z1431,Z5864,Z1431,Z1431⟩,⟨(R u109 Z2325 109),(R Z7064 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),Z7743,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5016 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1602 93),Z6332,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2528 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩,⟨⟨(R u88 Z1033 88),(R Z5148 u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1888,(R (R Z6763 u64 64) u128 128),Z1888,Z1888⟩,⟨Z2731,(R Z7389 u16 16),Z2731,Z2731⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4184 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,Z5500,Z1322,Z1322⟩,⟨(R u43 Z2223 43),Z6942,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2987,Z7561,Z2987,Z2987⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u93 Z1500 93),Z6046,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2358 109),Z7154,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3205 u128 128),(R (R Z7775 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5040 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1662 88),Z6420,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2576 49),(R Z7310 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3602⟩,⟨⟨Z1113,(R Z5175 u78 78),Z1113,Z1113⟩,⟨(R u38 Z1969 38),Z6786,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R Z2785 u102 102),(R (R Z7410 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1344,Z5645,Z1344,Z1344⟩,⟨(R u107 Z2241 107),Z6997,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),Z7613,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z459,(R (R Z4939 u12 12) u76 76),Z459,Z459⟩,⟨Z1532,(R Z6108 u16 16),Z1532,Z1532⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7186 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,Z7800,Z3263,Z3263⟩⟩,⟨⟨Z931,(R (R Z5056 u12 12) u76 76),Z931,Z931⟩,⟨(R Z1779 u102 102),Z6574,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2648,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2648,Z2648⟩,Z3658⟩,⟨⟨(R u88 Z1137 88),(R Z5192 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2048,(R (R Z6817 u64 64) u128 128),Z2048,Z2048⟩,⟨(R Z2835 u87 87),Z7449,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4579,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 Z1365 27),Z5783,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2301 45),Z7023,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3098,(R (R Z7696 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4962 u12 12) u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1556,(R Z6252 u16 16),Z1556,Z1556⟩,⟨(R u113 Z2512 113),Z7255,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,Z7834,Z3382,Z3382⟩⟩,⟨⟨Z999,(R Z5084 u78 78),Z999,Z999⟩,⟨Z1856,Z6692,Z1856,Z1856⟩,⟨Z2676,(R Z7365 u16 16),Z2676,Z2676⟩,Z3715⟩,⟨⟨(R (R u23 Z1173 23) u24 24),Z5275,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u72 Z2084 72),(R (R Z6877 u64 64) u128 128),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2869,Z7474,Z2869,Z2869⟩,(R (R Z4086 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4150 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1310,Z5414,Z1310,Z1310⟩,⟨Z2200,(R Z6927 u16 16),Z2200,Z2200⟩,⟨Z2968,Z7536,Z2968,Z2968⟩⟩,⟨⟨(R u72 Z328 72),Z4724,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1457,(R Z5968 u16 16),Z1457,Z1457⟩,⟨Z2329,Z7086,Z2329,Z2329⟩,⟨Z3158,Z7750,Z3158,Z3158⟩⟩,⟨⟨Z758,(R (R Z5020 u12 12) u76 76),Z758,Z758⟩,⟨Z1625,Z6340,Z1625,Z1625⟩,⟨(R u49 Z2532 49),(R Z7296 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩,⟨⟨(R Z1067 u29 29),(R Z5153 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z1931 109),(R Z6768 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2749,(R Z7393 u16 16),Z2749,Z2749⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4220,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1326,Z5507,Z1326,Z1326⟩,⟨(R u107 Z2227 107),Z6955,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2991,(R (R Z7566 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4922 u12 12) u76 76),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1507 93),Z6066,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7167,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3209,(R (R Z7781 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5044 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6448 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7316 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩,⟨⟨(R u88 Z1123 88),(R Z5179 u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2018,(R (R Z6792 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u23 Z2796 23),Z7418,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3863⟩⟩,⟨⟨⟨Z141,Z4466,Z141,Z141⟩,⟨Z1348,Z5759,Z1348,Z1348⟩,⟨(R u43 Z2245 43),Z7003,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3047 u91 91),Z7619,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z505,(R (R Z4946 u12 12) u76 76),Z505,Z505⟩,⟨Z1536,Z6160,Z1536,Z1536⟩,⟨(R Z2484 u128 128),Z7196,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3326,(R (R Z7814 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R Z5064 u78 78),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1784,Z6594,Z1784,Z1784⟩,⟨Z2654,(R Z7348 u16 16),Z2654,Z2654⟩,Z3675⟩,⟨⟨Z1141,Z5209,Z1141,Z1141⟩,⟨(R u38 Z2052 38),(R (R Z6847 u64 64) u128 128),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R Z2839 u87 87),Z7454,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4588,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1385 27),Z5798,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2310 45),Z7028,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3102,(R (R Z7704 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4981 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1572,(R Z6264 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2516 113),Z7263,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,(R (R Z7841 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z1009,(R Z5089 u78 78),Z1009,Z1009⟩,⟨Z1867,(R (R Z6708 u64 64) u128 128),Z1867,Z1867⟩,⟨Z2680,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2680,Z2680⟩,Z3756⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5299,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u72 Z2094 72),(R (R Z6883 u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u88 Z2876 88),Z7479,(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R (R Z4098 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4107 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5324,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6913,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z244,Z4620,Z244,Z244⟩,⟨(R u27 Z1417 27),Z5807,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2316 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3117 45),(R (R Z7732 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4987 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u23 Z1581 23),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2521 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,Z7849,Z3460,Z3460⟩⟩,⟨⟨Z1024,(R Z5117 u78 78),Z1024,Z1024⟩,⟨Z1877,Z6724,Z1877,Z1877⟩,⟨(R u113 Z2713 113),(R Z7381 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4168 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1315,Z5477,Z1315,Z1315⟩,⟨Z2205,Z6932,Z2205,Z2205⟩,⟨Z2976,(R (R Z7545 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4908 u12 12) u76 76) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R Z6028 u64 64) u128 128),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7132,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R Z3181 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z775,(R (R Z5026 u12 12) u76 76),Z775,Z775⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6372,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7302 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3560⟩,⟨⟨Z1100,(R Z5159 u78 78),Z1100,Z1100⟩,⟨(R u38 Z1959 38),(R Z6775 u16 16),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2771,Z7401,Z2771,Z2771⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1335,Z5615,Z1335,Z1335⟩,⟨(R u107 Z2233 107),Z6966,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,Z7598,Z2997,Z2997⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4931 u12 12) u76 76),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1515 93),Z6080,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7174 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3235 u64 64),Z7787,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z904,(R (R Z5049 u12 12) u76 76),Z904,Z904⟩,⟨(R u38 Z1742 38),(R (R Z6532 u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2616 113),(R Z7322 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩,⟨⟨Z1128,(R Z5185 u78 78),Z1128,Z1128⟩,⟨Z2029,Z6801,Z2029,Z2029⟩,⟨Z2816,Z7438,Z2816,Z2816⟩,Z3874⟩⟩,⟨⟨⟨Z177,Z4566,Z177,Z177⟩,⟨Z1355,Z5773,Z1355,Z1355⟩,⟨(R u107 Z2270 107),Z7012,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3075 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4951 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1541 u29 29),Z6218,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u49 Z2505 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,(R (R Z7822 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5070 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u107 Z1827 107),Z6630,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2668,(R Z7356 u16 16),Z2668,Z2668⟩,Z3684⟩,⟨⟨(R u23 Z1162 23),Z5245,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u38 Z2061 38),Z6858,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2852,(R (R Z7460 u64 64) u128 128),Z2852,Z2852⟩,(R (R Z4058 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4114 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1279 u29 29),Z5379,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2175,(R Z6919 u16 16),Z2175,Z2175⟩,⟨Z2946,Z7522,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z276 72),Z4692,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1424,Z5843,Z1424,Z1424⟩,⟨(R u109 Z2322 109),(R Z7054 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3139 109),Z7739,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z724,(R (R Z5012 u12 12) u76 76),Z724,Z724⟩,⟨(R u27 Z1591 27),Z6320,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2525 49),Z7287,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩,⟨⟨Z1029,(R Z5124 u78 78),Z1029,Z1029⟩,⟨Z1885,(R (R Z6730 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z7385 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4178 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1319,Z5493,Z1319,Z1319⟩,⟨(R u43 Z2214 43),Z6938,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2984,(R (R Z7556 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u72 Z384 72),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u93 Z1495 93),(R Z6040 u16 16),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7144 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3202,(R (R Z7767 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z813,(R (R Z5037 u12 12) u76 76),Z813,Z813⟩,⟨(R u88 Z1656 88),(R (R Z6398 u64 64) u128 128),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2557 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩,⟨⟨Z1104,(R Z5164 u78 78),Z1104,Z1104⟩,⟨(R u38 Z1966 38),Z6783,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2782,Z7406,Z2782,Z2782⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4300,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,Z5638,Z1341,Z1341⟩,⟨(R u107 Z2238 107),Z6993,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7604 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4935 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1519,Z6092,Z1519,Z1519⟩,⟨(R Z2457 u16 16),(R Z7179 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3260 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z920,(R (R Z5053 u12 12) u76 76),Z920,Z920⟩,⟨Z1773,Z6554,Z1773,Z1773⟩,⟨Z2645,(R Z7327 u16 16),Z2645,Z2645⟩,Z3653⟩,⟨⟨(R u88 Z1134 88),(R Z5189 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2044,Z6811,Z2044,Z2044⟩,⟨Z2827,Z7444,Z2827,Z2827⟩,Z3879⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4576,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1359,Z5779,Z1359,Z1359⟩,⟨(R u107 Z2276 107),Z7018,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3087,Z7688,Z3087,Z3087⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4959 u12 12) u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1550 93),(R Z6236 u16 16),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2509 113),Z7250,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,(R (R Z7831 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z993,(R Z5078 u78 78),Z993,Z993⟩,⟨Z1849,Z6658,Z1849,Z1849⟩,⟨Z2673,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2673,Z2673⟩,Z3710⟩,⟨⟨(R u23 Z1166 23),Z5272,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2081,(R (R Z6873 u64 64) u128 128),Z2081,Z2081⟩,⟨(R (R Z2865 u24 24) u64 64),Z7468,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R (R Z4072 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4122 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨Z2196,(R Z6924 u16 16),Z2196,Z2196⟩,⟨Z2959,(R (R Z7530 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u23 Z317 23),Z4708,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1450,Z5867,Z1450,Z1450⟩,⟨(R u109 Z2326 109),Z7073,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7744,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5017 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,Z6334,Z1608,Z1608⟩,⟨(R u49 Z2529 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩,⟨⟨(R u88 Z1034 88),(R Z5150 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1889,(R Z6764 u16 16),Z1889,Z1889⟩,⟨Z2734,(R Z7390 u16 16),Z2734,Z2734⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4188 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,Z5502,Z1323,Z1323⟩,⟨(R u43 Z2224 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2988,Z7562,Z2988,Z2988⟩⟩,⟨⟨(R u72 Z388 72),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u93 Z1501 93),Z6048,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2361 109),Z7158,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u128 128),Z7776,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5041 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1665 88),Z6432,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2579 49),(R Z7311 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩,⟨⟨Z1114,(R Z5176 u78 78),Z1114,Z1114⟩,⟨Z1996,Z6788,Z1996,Z1996⟩,⟨(R Z2786 u102 102),Z7413,(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4458,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1345,Z5650,Z1345,Z1345⟩,⟨Z2242,(R (R Z7000 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u107 Z3033 107),Z7614,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z478,(R (R Z4942 u12 12) u76 76),Z478,Z478⟩,⟨Z1533,Z6112,Z1533,Z1533⟩,⟨Z2479,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2479,Z2479⟩,⟨Z3317,(R (R Z7802 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z932,(R Z5057 u78 78),Z932,Z932⟩,⟨(R Z1780 u102 102),Z6586,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2651,(R Z7343 u16 16),Z2651,Z2651⟩,Z3671⟩,⟨⟨Z1138,Z5198,Z1138,Z1138⟩,⟨Z2049,Z6839,Z2049,Z2049⟩,⟨(R Z2836 u87 87),Z7451,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4580,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1381 27),Z5786,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2307 45),Z7024,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3099 u128 128),Z7699,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4963 u12 12) u76 76),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1560,(R Z6256 u16 16),Z1560,Z1560⟩,⟨(R u113 Z2513 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3417,(R (R Z7836 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z1003,(R Z5085 u78 78),Z1003,Z1003⟩,⟨Z1858,Z6694,Z1858,Z1858⟩,⟨Z2677,(R Z7366 u16 16),Z2677,Z2677⟩,Z3719⟩,⟨⟨(R u88 Z1238 88),Z5276,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u72 Z2085 72),Z6878,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u88 Z2870 88),Z7475,(R u88 Z2870 88),(R u88 Z2870 88)⟩,(R (R Z4088 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4152 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1311,Z5437,Z1311,Z1311⟩,⟨Z2201,(R Z6928 u16 16),Z2201,Z2201⟩,⟨Z2971,(R (R Z7538 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u72 Z330 72),Z4732,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5972,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 Z2330 45),Z7098,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3165,(R (R Z7753 u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨Z761,(R (R Z5022 u12 12) u76 76),Z761,Z761⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z6346 u64 64) u128 128),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2549 113),(R Z7297 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3517⟩,⟨⟨(R u93 Z1076 93),(R Z5154 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1939 u102 102),(R Z6769 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u38 Z2750 38),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1327,Z5608,Z1327,Z1327⟩,⟨(R u107 Z2228 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2993,(R (R Z7587 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R Z4924 u12 12) u76 76),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u93 Z1509 93),Z6068,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7168,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3210 u128 128),Z7782,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5045 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6498,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7317 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3617⟩,⟨⟨(R u88 Z1124 88),(R Z5181 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2020,Z6793,Z2020,Z2020⟩,⟨(R u23 Z2797 23),Z7419,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3864⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4468,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1350,Z5769,Z1350,Z1350⟩,⟨(R u43 Z2247 43),Z7004,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3052,Z7620,Z3052,Z3052⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4947 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1537,Z6174,Z1537,Z1537⟩,⟨(R Z2485 u128 128),Z7197,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3328,(R (R Z7816 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5066 u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u43 Z1789 43),(R (R Z6598 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2659,(R Z7349 u16 16),Z2659,Z2659⟩,Z3677⟩,⟨⟨Z1146,Z5221,Z1146,Z1146⟩,⟨Z2054,Z6849,Z2054,Z2054⟩,⟨Z2840,Z7455,Z2840,Z2840⟩,(R (R (R Z4050 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4596,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1386 27),Z5800,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2311 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3103 u128 128),Z7714,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4982 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z6266 u16 16),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2517 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,(R (R Z7842 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u88 Z1016 88),(R Z5096 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1870,(R (R Z6710 u64 64) u128 128),Z1870,Z1870⟩,⟨Z2681,(R Z7371 u16 16),Z2681,Z2681⟩,Z3758⟩,⟨⟨(R u88 Z1242 88),Z5302,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u72 Z2095 72),(R Z6885 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u88 Z2879 88),Z7480,(R u88 Z2879 88),(R u88 Z2879 88)⟩,(R (R Z4100 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29261 ok29261)

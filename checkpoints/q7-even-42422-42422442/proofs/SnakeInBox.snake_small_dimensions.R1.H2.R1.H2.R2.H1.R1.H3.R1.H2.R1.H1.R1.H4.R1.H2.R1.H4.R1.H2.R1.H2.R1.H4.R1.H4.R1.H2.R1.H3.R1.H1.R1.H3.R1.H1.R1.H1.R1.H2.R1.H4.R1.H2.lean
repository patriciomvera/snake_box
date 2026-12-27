import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 10994736881380117200906) (lf 16912449564) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832771269) (lf 9371810782835944980538) (lf 14832771269) (lf 14832771269)) (node (lf 16846250155) (lf 11812470832) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 1369155863667154984) (lf 116558836432926) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 134704738771093) (lf 9372063005305799114848) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 12617859114) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087049461892) (lf 139651064365182) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399648923) (lf 900818893063913524) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056403) (lf 936836692550746120) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 129757942218856) (lf 17114783975) (lf 17114783975))) (node (node (lf 417827) (lf 1135012667535679552) (lf 417827) (lf 417827)) (node (lf 15369576645) (lf 8265096207105371308084) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 114358605185036) (lf 7315693605) (lf 7315693605)) (lf 3227907))) (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 130304812884139) (lf 927851479636181020) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028197556295) (lf 9372062984415078187066) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091565) (lf 1071971071261786192) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 3441021) (lf 11610988677) (lf 11610988677)) (node (lf 837768498751226002) (lf 9150449838557864919070) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 974871) (lf 116012436684880) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 8560226095687728234544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805747849) (lf 12482723875) (lf 10805747849) (lf 10805747849)) (node (lf 139101174472885) (lf 900822191598796858) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810645) (lf 93467615510536) (lf 1810645) (lf 1810645)) (lf 2056315)) (node (node (lf 6641602578041397330052) (lf 1135030264486920288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503843527) (lf 123157785346106) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 104463134605326) (lf 7449927719) (lf 7449927719)) (lf 3490065))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1135030259721961500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 8855392024062220468288) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 96768029491236) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288457225) (lf 1335324) (lf 3288457225) (lf 3288457225)) (node (lf 103915996995733) (lf 98967321215016) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002143725928598) (lf 14161428530) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676557187076642734132) (lf 104465550524466) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12550660251) (lf 15033983072) (lf 12550660251) (lf 12550660251)) (node (lf 17114341567) (lf 1080987067414872160) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 127552476479496) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 16846250171)) (node (node (lf 26940786663433) (lf 927828389891653660) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 131954818023496) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 93468420816916) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 16040419471) (lf 864785697058848798) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353743) (lf 8265096218100487585864) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 93469628776486) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 1144021518340046878) (lf 12013723795) (lf 12013723795)) (node (lf 16711590057) (lf 7379562412976084877352) (lf 16711590057) (lf 16711590057)) (node (lf 1777865) (lf 5460875831733246869512) (lf 1777865) (lf 1777865)) (node (lf 9298276040563618513108) (lf 15973449838) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88521357615247) (lf 878307492936286266) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575585) (lf 7084387492795500675124) (lf 12953575585) (lf 12953575585)) (node (lf 1892547) (lf 90169349013516) (lf 1892547) (lf 1892547)) (lf 1139544861982818492)) (node (node (lf 128104447402121) (lf 139649520484380) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 136354475212896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 103365100175396) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 102815948431499) (lf 927843783054671900) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832771213) (lf 9371873833230728282170) (lf 14832771213) (lf 14832771213)) (node (lf 1639371844329750628) (lf 1098976176351641650) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 138549069316126) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406036) (lf 1004392885984198664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 127554758180906) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1252017190627065862) (lf 13087703092) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9224227824150620029098) (lf 1116991675178090548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056347) (lf 6493992579054663139336) (lf 2056347) (lf 2056347)) (node (lf 1693419988264583272) (lf 134156257230956) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 15369674949) (lf 9298167918430513791028) (lf 15369674949) (lf 15369674949)) (node (lf 16443580645) (lf 81373390077966) (lf 16443580645) (lf 16443580645)) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3440975) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 1144024264971190300) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 8265042170506912530496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 15973220462) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301854223) (lf 3383707) (lf 5301854223) (lf 5301854223)) (node (lf 1089973376418857106) (lf 8855337962174994251806) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777863) (lf 1826976) (lf 1777863) (lf 1777863)) (node (lf 68727329415253) (lf 114361021104176) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1319049) (lf 13087801408) (lf 1319049) (lf 1319049)) (node (lf 1135012671898730676) (lf 1116994973712973882) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 778319) (lf 7010564463514253410312) (lf 778319) (lf 778319)) (lf 8389615675)) (node (node (lf 1368103) (lf 1135039060579942512) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 139650460008506) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 738678309751390228) (lf 15638257831) (lf 15638257831)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040468651) (lf 1144046255204073500) (lf 16040468651) (lf 16040468651)) (node (lf 62128917192783) (lf 8855446067257749012544) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 1044938478649671716) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435924489) (lf 116561319460892) (lf 5435924489) (lf 5435924489)) (node (lf 134702322573461) (lf 9150395800859894513704) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 14966882372) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 12752224318) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279038238836817932) (lf 16107724912) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 1144046258291196016) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714698912) (lf 720654015100207116) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1711436586065756268)) (node (node (lf 57727649128485) (lf 1116979577059786780) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 116562057658446) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 7010564470111323176980) (lf 132506789404841) (lf 132506789404841)) (lf 3227941))) (node (node (node (lf 4899020807) (lf 3178861) (lf 4899020807) (lf 4899020807)) (node (lf 16040583311) (lf 1144008873956327454) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353737) (lf 9371954909019137376334) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 846774597621006374) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509587) (lf 13087604776) (lf 46731190509587) (lf 46731190509587)) (node (lf 2039977) (lf 8855301938875533361192) (lf 2039977) (lf 2039977)) (node (lf 761883) (lf 6567680476157833232392) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 134153170223166) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191210140627843104918) (lf 1116999922454822970) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305052832) (lf 7600923348458071916596) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925283) (lf 846773496364531724) (lf 1925283) (lf 1925283)) (lf 14093884496544365527102)) (node (node (lf 11342749833) (lf 1080962874132037660) (lf 11342749833) (lf 11342749833)) (node (lf 5302214667) (lf 138554572243056) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579047833768) (lf 1098968479770247204) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 1135009369000722460) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906414733) (lf 9371900854828492554298) (lf 15906414733) (lf 15906414733)) (node (lf 132507057873069) (lf 127555966599272) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607917) (lf 8855274911780210950174) (lf 132504104607917) (lf 132504104607917)) (node (lf 729159) (lf 14966390792) (lf 729159) (lf 729159)) (node (lf 1990771) (lf 7010564485504485965872) (lf 1990771) (lf 1990771))) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 10671546515) (lf 10671546515)) (node (lf 9224227823600260169882) (lf 13423181896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402717) (lf 8781388844198808289288) (lf 8389402717) (lf 8389402717)) (lf 1693419988130267224)) (node (node (lf 10773348921001831055364) (lf 1144024269602144328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670170696942895236) (lf 9372026952319524274228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 10738581518) (lf 15906676933) (lf 15906676933)) (lf 3457287))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 1117005965339246620) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 9371846814931498893376) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574827) (lf 846768000416923684) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671480967) (lf 3506559) (lf 10671480967) (lf 10671480967)) (node (lf 64324987412501) (lf 9298113863140357341214) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 14161313828) (lf 2023635) (lf 2023635)) (node (lf 68727597867093) (lf 8781713125362212110384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972865490509791368) (lf 13826023502) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356244511) (lf 1117002670294368328) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827023) (lf 1044938476770623496) (lf 1827023) (lf 1827023)) (lf 17114833147)) (node (node (lf 10847144904496058220550) (lf 1144050655733727352) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874249) (lf 123158187999296) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 936836693356052500) (lf 16577781927) (lf 16577781927)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 12819243151) (lf 6862945487022662680606) (lf 12819243151) (lf 12819243151)) (node (lf 6510223433) (lf 9298239982621621616704) (lf 6510223433) (lf 6510223433)) (node (lf 17114718443) (lf 104464611000356) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023082331226124) (lf 138551552344092) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16443154597) (lf 109962437656616) (lf 16443154597) (lf 16443154597)) (node (lf 15101272277) (lf 5239505895649074839560) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028021) (lf 1071971073140834384) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1279072873654419468) (lf 16644595832) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028272) (lf 109963242962996) (lf 175926223028272) (lf 175926223028272)) (node (lf 876647) (lf 78074720927756) (lf 876647) (lf 876647)) (lf 139105067245757)) (node (node (lf 97318121824421) (lf 864783491727163420) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668971721) (lf 138552290541646) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 12617678868) (lf 132506789388489) (lf 132506789388489)) (lf 3211559))) (node (node (node (lf 13490004103) (lf 3342701) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176731369614) (lf 8855247890182446678046) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728707) (lf 9371954912317672259668) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 12617826342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981059645083369476) (lf 1116999921246863400) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104751532957909018) (lf 9371846801737359360040) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608356753915930) (lf 846758102933078024) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817079) (lf 8707908152260916215888) (lf 8523817079) (lf 8523817079))) (node (node (lf 12953329823) (lf 1080969471201902627) (lf 12953329823) (lf 12953329823)) (node (lf 1614019) (lf 9298023803242437673012) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 7010564465713276665868) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140204578824383)) (node (node (lf 15637815465) (lf 12482723868) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 139654889193596) (lf 1663115) (lf 1663115)) (node (lf 7315742763) (lf 1044926383753330726) (lf 7315742763) (lf 7315742763)) (lf 3391797)))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 1008911876090232860) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472298791052) (lf 9150666026733141884986) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139104396091621) (lf 1098982773421408318) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946263563) (lf 3219847) (lf 1946263563) (lf 1946263563)) (node (lf 11289920812058490978322) (lf 7600923336363444011038) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 679959) (lf 122606553661476) (lf 679959) (lf 679959)) (node (lf 16443662515) (lf 1044938479454978096) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237141) (lf 1116991671687995444) (lf 1237141) (lf 1237141)) (node (lf 103916399665325) (lf 16107536496) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389369885) (lf 846767998537875464) (lf 8389369885) (lf 8389369885)) (lf 16712114409)) (node (node (lf 95119098552453) (lf 1135023667417153620) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912860231) (lf 105565599039546) (lf 6912860231) (lf 6912860231)) (node (lf 15369543845) (lf 96766553096206) (lf 15369543845) (lf 15369543845)) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1080980466318344220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191291231262545068174) (lf 9150512907644345892928) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 93469494558756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927828394254614662) (lf 139651063988259) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12148170917) (lf 9372026940224896368670) (lf 12148170917) (lf 12148170917)) (node (lf 1826967) (lf 14161362986) (lf 1826967) (lf 1826967)) (node (lf 68727329300565) (lf 1044938479589195826) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3959660571) (lf 14228676692) (lf 3959660571) (lf 3959660571)) (node (lf 12953575611) (lf 1008922876307046484) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600517712) (lf 9002866866674037407752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816755)) (node (node (lf 1384489) (lf 10603446300) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 139650862661696) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 7010501419716539875348) (lf 66528037642313) (lf 66528037642313)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (node (lf 11476983951) (lf 9150341752166807830558) (lf 11476983951) (lf 11476983951)) (node (lf 15101206735) (lf 9372081002112122585152) (lf 15101206735) (lf 15101206735)) (node (lf 17114718415) (lf 127554355527716) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422724115) (lf 954870333990141982) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 131952670539816) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 846753704886501384) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461525) (lf 1071984267280367720) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399822) (lf 16913031292) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 131953475846196) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 855771899526365196) (lf 1990885) (lf 1990885)) (lf 1139548161054703804)) (node (node (lf 97318121824393) (lf 1134999473395925020) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 136353669906516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 127553281785876) (lf 136905372803273) (lf 136905372803273)) (lf 3162411))) (node (node (node (lf 13490266249) (lf 3375473) (lf 13490266249) (lf 13490266249)) (node (lf 4362477609) (lf 102265185058846) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 9150666047623862812768) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 127554489745446) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147925125) (lf 136350985551907) (lf 12147925125) (lf 12147925125)) (node (lf 105016045559987) (lf 9298239969427482083368) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056413) (lf 747685508200841224) (lf 2056413) (lf 2056413)) (node (lf 16712130803) (lf 129756331606096) (lf 16712130803) (lf 16712130803))) (node (node (lf 123158188531870) (lf 1116998268757737507) (lf 123158188531870) (lf 123158188531870)) (node (lf 11953940559313576148996) (lf 8265069185507607035956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 12617613324) (lf 7047258181) (lf 7047258181)) (lf 1148553160883421374)) (node (node (lf 1400875) (lf 14227767324) (lf 1400875) (lf 1400875)) (node (lf 14027415693) (lf 8265006138411358617658) (lf 14027415693) (lf 14027415693)) (node (lf 15906726059) (lf 103365905481776) (lf 15906726059) (lf 15906726059)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 10994736881380117200906) (lf 17046683676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906513093) (lf 7600959380553625829434) (lf 15906513093) (lf 15906513093)) (node (lf 9224444023324234301610) (lf 103366039699506) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (node (lf 11879686313) (lf 123155906297886) (lf 11879686313) (lf 11879686313)) (node (lf 134704470204565) (lf 9372081019704308629600) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 104465013653546) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 12080021539) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 954862088592457780) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728667) (lf 1044923083607834632) (lf 1728667) (lf 1728667)) (node (lf 1144050661371822310) (lf 130857453863016) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1351843) (lf 1135014321366990912) (lf 1351843) (lf 1351843)) (node (lf 13490495621) (lf 9371900851529957670964) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549)) (lf 3252619))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 103915728511141) (lf 1008916274136809500) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028197556239) (lf 9372080998813587701818) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175177901) (lf 13959954512) (lf 16175177901) (lf 16175177901))) (node (node (lf 94567463469188) (lf 3506557) (lf 94567463469188) (lf 94567463469188)) (node (lf 1089973376486105250) (lf 9298023791147809767454) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 103367511432038938879508502) (lf 122609506451536) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 8707800048277673082928) (lf 2007157) (lf 2007157))) (node (node (lf 1319061) (lf 12483584058) (lf 1319061) (lf 1319061)) (node (lf 139101174472877) (lf 954865387127341114) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353237) (lf 846773496096096264) (lf 16980353237) (lf 16980353237)) (lf 8523849851)) (node (node (lf 8412526040113757855906) (lf 1144037461594194016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893165191) (lf 131953878499386) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 127552879132686) (lf 16040927463) (lf 16040927463)) (lf 3522833))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 11879669927) (lf 1144037459110920220) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412361) (lf 9150539929242110165056) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194347) (lf 846774597486788644) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435940873) (lf 1597468) (lf 5435940873) (lf 5435940873)) (node (lf 134702859460787) (lf 7379508369780556333096) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777753) (lf 14966734898) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 114361155321906) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627475) (lf 16107044899) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117023) (lf 1117015864433901664) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764496) (lf 129751499767816) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9372081034555501134010)) (node (node (lf 57727649128487) (lf 954849988058529820) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 136352864600136) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 7010555462912068419604) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 12819161231) (lf 954857689606422558) (lf 12819161231) (lf 12819161231)) (node (lf 15101206729) (lf 9371954905720602493000) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946225) (lf 846773498109362214) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013756563) (lf 810740302842593320) (lf 12013756563) (lf 12013756563)) (node (lf 2039989) (lf 7600923341861002149928) (lf 2039989) (lf 2039989)) (node (lf 2040025) (lf 720654014831771656) (lf 2040025) (lf 2040025)) (node (lf 9298276040563618513076) (lf 16376103028) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 105014166282395) (lf 1008913531397734458) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953559217) (lf 8264979113515059462196) (lf 12953559217) (lf 12953559217)) (node (lf 1892515) (lf 6494001588452941152268) (lf 1892515) (lf 1892515)) (lf 2089087)) (node (node (lf 11879653541) (lf 12080021532) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443753096) (lf 138553498501216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063144) (lf 855774099891798052) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 1008908577555300380) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906513037) (lf 8265096210403906191418) (lf 15906513037) (lf 15906513037)) (node (lf 1639378441399517284) (lf 11946688562) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 16174817457) (lf 139648580960286) (lf 16174817457) (lf 16174817457)) (node (lf 9002984002601856041108) (lf 1004399483054063624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8892402629997261095088) (lf 130853293113386) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237139) (lf 864790095440904244) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029082) (lf 1144013272942362676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956932425629850) (lf 846766899026231304) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1693419988264583256)) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 9371954894725486215220) (lf 14295801989) (lf 14295801989)) (node (lf 15638241477) (lf 792721504877281294) (lf 15638241477) (lf 15638241477)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3457359) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 954876376337989660) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 8855337980866691924032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484269) (lf 16375873652) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 9150485867354883948574) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 1004393987374891044) (lf 2023641) (lf 2023641)) (node (lf 68727329415221) (lf 8707908134668730171440) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14563942537) (lf 13423108168) (lf 14563942537) (lf 14563942537)) (node (lf 1135012671898730668) (lf 1144016571477246010) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1040479) (lf 8560090965708674318344) (lf 1040479) (lf 1040479)) (lf 8523833459)) (node (node (lf 1324080283297005574) (lf 1144046257687216240) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 57729796874309) (lf 109964048269376) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 801728704534691860) (lf 16577847527) (lf 16577847527)) (lf 3293461))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 12819243175) (lf 1135043453861691420) (lf 12819243175) (lf 12819243175)) (node (lf 6510223439) (lf 9150593972437638709312) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735759) (lf 1098981674178215972) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436219405) (lf 123158389325852) (lf 5436219405) (lf 5436219405)) (node (lf 12685058197) (lf 9297969753449839362088) (lf 12685058197) (lf 12685058197)) (node (lf 6510288969) (lf 14966980688) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 13154877508) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164980977407000588) (lf 16643981347) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325151) (lf 1144050656337707128) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976446263456) (lf 6493893502061884063756) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1711436586065756252)) (node (node (lf 57727112224777) (lf 1134993975837704220) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 123159127523406) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915945) (lf 97866467393556) (lf 136904835915945) (lf 136904835915945)) (lf 3309861))) (node (node (node (lf 4899282953) (lf 3195245) (lf 4899282953) (lf 4899282953)) (node (lf 855780697633505422) (lf 98966650126366) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1080987069898670280) (lf 9372081009808703979598) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695761) (lf 8560090982201348735014) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801122323) (lf 878307491728326696) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328220840) (lf 9150449844055423057960) (lf 136352328220840) (lf 136352328220840)) (node (lf 1007691) (lf 846754804398145544) (lf 1007691) (lf 1007691)) (node (lf 9298276040562678857908) (lf 114362363281476) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843104910) (lf 927847087293972544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1597507) (lf 7822284277342989189172) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 7674638245168773726220) (lf 1990851) (lf 1990851)) (lf 14093884494345342271550)) (node (node (lf 15637749925) (lf 1116991671687872540) (lf 15637749925) (lf 15637749925)) (node (lf 12175328513094792527882) (lf 139654083887216) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9150666052578913616040) (lf 11007164452) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162419)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 103915728511147) (lf 1144016568389681180) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472298791108) (lf 8855446063959214129210) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16980484331) (lf 130854501482606) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564863656) (lf 9150422816960100646942) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 974937) (lf 122606285062156) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 7674647272159237783600) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546503) (lf 1080962877555081268) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187765) (lf 13825835086) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321693) (lf 90169080578056) (lf 6510321693) (lf 6510321693)) (lf 136905775554793)) (node (node (lf 88255274414891845003001860) (lf 1008922877850550356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 9298276004821570879540) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1135020364117164060) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 7822347334334842257472) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574823) (lf 8560036937906308562980) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 113810124955783) (lf 3539327) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 9371900839435329765406) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 14966620196) (lf 1728663) (lf 1728663)) (node (lf 68727597867061) (lf 129754184122416) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 14227767331) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1144024268058640456) (lf 69823350956091) (lf 69823350956091)) (node (lf 2089183) (lf 12617580552) (lf 2089183) (lf 2089183)) (lf 16980599027)) (node (node (lf 11342766215) (lf 1144050657881211000) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485877828) (lf 131954281152576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1098966279941685268) (lf 15503777959) (lf 15503777959)) (lf 3440925))) (node (node (node (lf 79187223900077411688054791) (lf 3514795) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 16040583345) (lf 7084306415907579953182) (lf 16040583345) (lf 16040583345)) (node (lf 7583965257) (lf 9372026958916594040896) (lf 7583965257) (lf 7583965257)) (node (lf 16040943823) (lf 107763145932836) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225023082331226120) (lf 139651063988252) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16443154581) (lf 113260972589096) (lf 16443154581) (lf 16443154581)) (node (lf 14564368585) (lf 720652915320127496) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205973) (lf 1098992670905106512) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1302559) (lf 16912449571) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 113261777895476) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 7010429357724455305228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139104664527037)) (node (node (lf 11342766245) (lf 954855485616750620) (lf 11342766245) (lf 11342766245)) (node (lf 119311039013001) (lf 139651802185806) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388457) (lf 9002866873271107174420) (lf 132506789388457) (lf 132506789388457)) (lf 3227943))) (node (node (node (lf 110512261111943) (lf 3162479) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176731336846) (lf 9150395795362336374814) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1990867) (lf 9298276022413756923988) (lf 1990867) (lf 1990867)) (node (lf 111225344864161882050265136) (lf 104464745218086) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12147925139) (lf 107214464712756) (lf 12147925139) (lf 12147925139)) (node (lf 11585104751532957843482) (lf 8855364989270316662824) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827037) (lf 7010429355525432049672) (lf 1827037) (lf 1827037)) (node (lf 8121147495) (lf 8781695128555888640080) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813471) (lf 1080969474624847936) (lf 15100813471) (lf 15100813471)) (node (lf 1630403) (lf 9371810779537410097204) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 97865930522636) (lf 1876069) (lf 1876069)) (lf 1148555360443678942)) (node (node (lf 128104984289417) (lf 12885426204) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893197963) (lf 7379562422871689527354) (lf 13893197963) (lf 13893197963)) (node (lf 7449960523) (lf 11141382182) (lf 7449960523) (lf 7449960523)) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1116998268757737500) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970471896088716) (lf 9298239979323086733370) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177957) (lf 12751994942) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946263557) (lf 3375485) (lf 1946263557) (lf 1946263557)) (node (lf 102816485367955) (lf 7822284265248361283614) (lf 102816485367955) (lf 102816485367955)) (node (lf 778263) (lf 122606687879206) (lf 778263) (lf 778263)) (node (lf 16846348531) (lf 12617908272) (lf 16846348531) (lf 16846348531))) (node (node (lf 10805764233) (lf 1116999922052169780) (lf 10805764233) (lf 10805764233)) (node (lf 139100906021045) (lf 16644407416) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045)) (lf 16712114393)) (node (node (lf 125905692598437) (lf 1144030866671910996) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181639) (lf 109963645616186) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 97866064740366) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375377))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 1117009263874179100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 9298086860234290741312) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 846773497975144484) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1006739465) (lf 107212987154460) (lf 1006739465) (lf 1006739465)) (node (lf 12148170901) (lf 9298275992726942973982) (lf 12148170901) (lf 12148170901)) (node (lf 2023623) (lf 1044957720908464176) (lf 2023623) (lf 2023623)) (node (lf 68727329169461) (lf 1098981675117740082) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959676955) (lf 15033172003) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405471) (lf 1080980470345105492) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 104462731952136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816747)) (node (node (lf 26940786663461) (lf 837756396002066460) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 113263120072776) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 90169885884436) (lf 66528037642281) (lf 66528037642281)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3228003) (lf 10134610055) (lf 10134610055)) (node (lf 16040419495) (lf 810742501530304542) (lf 16040419495) (lf 16040419495)) (node (lf 16174948559) (lf 8855365006862502707272) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017742) (lf 129753378816036) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 1080971123556745246) (lf 10134659219) (lf 10134659219)) (node (lf 1581237) (lf 136350717116456) (lf 1581237) (lf 1581237)) (node (lf 16711950553) (lf 7231754255613330292744) (lf 16711950553) (lf 16711950553)) (node (lf 139104664461493) (lf 15570796648) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777367054) (lf 17046986878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 21475369008) (lf 136351522422836) (lf 21475369008) (lf 21475369008)) (node (lf 1876163) (lf 936836692819181580) (lf 1876163) (lf 1876163)) (lf 1139548161054572732)) (node (node (lf 128104984289447) (lf 1144006672784883740) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 138552693194836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 134150351650836) (lf 136905372803241) (lf 136905372803241)) (lf 3195179))) (node (node (node (lf 900812293645844612) (lf 3408241) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446953) (lf 105563719991326) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632900) (lf 9298240000213807661152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 134151559610406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408773) (lf 136352529481848) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559979) (lf 9372080988917983051816) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810587) (lf 792721504474628104) (lf 1810587) (lf 1810587)) (node (lf 17114800375) (lf 130855843250256) (lf 17114800375) (lf 17114800375))) (node (node (lf 303139) (lf 1116998268757762112) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 8855364995867386429492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 9002866868873060663308) (lf 7047258149) (lf 7047258149)) (lf 9408965512754617893054)) (node (node (lf 1342104577679573002) (lf 15033171996) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15906463941) (lf 8855301948771138011194) (lf 15906463941) (lf 15906463941)) (node (lf 16846282987) (lf 855780696961564720) (lf 16846282987) (lf 16846282987)) (lf 3375425))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 12550774955) (lf 864793387331960860) (lf 12550774955) (lf 12550774955)) (node (lf 14027366541) (lf 8265042167208377647162) (lf 14027366541) (lf 14027366541)) (node (lf 1941613) (lf 855781796473192498) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3309941) (lf 5033517067) (lf 5033517067)) (node (lf 12953460909) (lf 131951999451166) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 9372081032898448162936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 107763548586026) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080563219) (lf 12080930868) (lf 2080563219) (lf 2080563219)) (node (lf 138001260109995) (lf 1008905284121002036) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 10738532360) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 134155988795496) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 1144019869408149568) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 8855446060660679245876) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 130851279847436) (lf 6778560549) (lf 6778560549)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3359055) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 1080973869248479260) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 7600959383852160712768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 15570567272) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 1089970077883973778) (lf 9371810767442782191646) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777875) (lf 127558315409512) (lf 1777875) (lf 1777875)) (node (lf 68727597867123) (lf 8781587024572645507120) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220745) (lf 13087752250) (lf 1220745) (lf 1220745)) (node (lf 139100905971885) (lf 1008908582655885370) (lf 139100905971885) (lf 139100905971885)) (node (lf 2072797) (lf 8560081958509419560968) (lf 2072797) (lf 2072797)) (lf 8389615731)) (node (node (lf 8412490009117514285188) (lf 1144037463741677664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 136351925076026) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 130851414065166) (lf 16577798375) (lf 16577798375)) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 12819243179) (lf 1117024657037197340) (lf 12819243179) (lf 12819243179)) (node (lf 62127843434569) (lf 9298113881832055013440) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 7010564478907416199204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436219407) (lf 102265520603164) (lf 5436219407) (lf 5436219407)) (node (lf 99517816152213) (lf 8264952085320225423400) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 1728700) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320661) (lf 127555295051826) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550627467) (lf 16107462768) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 1144037462198173792) (lf 12819325087) (lf 12819325087)) (node (lf 8302034753247350751392) (lf 130851011411976) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 2072701)) (node (node (lf 57727112241161) (lf 1008893184392282140) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013061) (lf 138551887888456) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803303) (lf 96766955749396) (lf 136905372803303) (lf 136905372803303)) (lf 3178789))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583335) (lf 1080958479173025822) (lf 16040583335) (lf 16040583335)) (node (lf 16174948553) (lf 9372081006510169096264) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 8560081975002093977638) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 878300894658461736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581225) (lf 7822284270745919422504) (lf 1581225) (lf 1581225)) (node (lf 761931) (lf 6051171642093026263048) (lf 761931) (lf 761931)) (node (lf 9298276040563618382004) (lf 127556100358206) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 105014166282383) (lf 1116994970222805027) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953559201) (lf 9150422829054728552500) (lf 12953559201) (lf 12953559201)) (node (lf 1990891) (lf 8560036924712169029644) (lf 1990891) (lf 1990891)) (lf 14093884496544902529118)) (node (node (lf 97318121808009) (lf 864790088797028380) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 936838893184614436) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 15772115115) (lf 1080966172666970140) (lf 15772115115) (lf 15772115115)) (node (lf 15906611397) (lf 9150539925943575281722) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091627) (lf 104466222415934) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 106114751766697) (lf 7084387480700872769566) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002017000365523092) (lf 1044957718224109576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 134151828045866) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1302679) (lf 927840490224205876) (lf 1302679) (lf 1302679)) (node (lf 9224227824150619963546) (lf 12483657786) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 7231862342004387381256) (lf 1810525) (lf 1810525)) (lf 13872496543863466164312)) (node (node (lf 10773132748219717271556) (lf 1117002671837872200) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369543813) (lf 9150666023434607001652) (lf 15369543813) (lf 15369543813)) (node (lf 15638241445) (lf 103364831592462) (lf 15638241445) (lf 15638241445)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3490127) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 1008919572671741980) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 9150485886046581620800) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 6494001601647080685604) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 29140480991253) (lf 8265069173412979130398) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 1004399484933111844) (lf 1777815) (lf 1777815)) (node (lf 64329148440629) (lf 8781695110963702595632) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1777825) (lf 13423370312) (lf 1777825) (lf 1777825)) (node (lf 1135012671898681516) (lf 1008916279237279816) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778271) (lf 97865662087176) (lf 778271) (lf 778271)) (lf 8523833451)) (node (node (lf 1324114368224616482) (lf 1144046259834699888) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 44535120437257) (lf 113262583201856) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 103364831641620) (lf 16040911047) (lf 16040911047)) (lf 3293463))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 11879637135) (lf 1144052852273938460) (lf 11879637135) (lf 11879637135)) (node (lf 7583965263) (lf 9298167925027583557696) (lf 7583965263) (lf 7583965263)) (node (lf 17114734831) (lf 12617809956) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219401) (lf 131952334995484) (lf 5436219401) (lf 5436219401)) (node (lf 16443220149) (lf 102265856147496) (lf 16443220149) (lf 16443220149)) (node (lf 8120967257) (lf 15571083368) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 1044949475376562256) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1279072873654468628) (lf 16644333688) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1144019871287689374) (lf 102266661453876) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 843877) (lf 846754804666581004) (lf 843877) (lf 843877)) (lf 1711436586065690716)) (node (node (lf 57727649128457) (lf 1144001175226662940) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 131955220676686) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 1044938477575929876) (lf 128108608430249) (lf 128108608430249)) (lf 3326245))) (node (node (node (lf 9740205152082650513412) (lf 3244397) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176731369638) (lf 6862999530218191224862) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 696403) (lf 9150593983432754987092) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 882808892198256678) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190509573) (lf 954870334661230632) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 9298023796645367906344) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 78074452492296) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 127556503011396) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843072142) (lf 954868685058244672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 8855301945472603127860) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 8560081960708442816524) (lf 1990819) (lf 1990819)) (lf 115457101795695841518534718)) (node (node (lf 128104447385737) (lf 1135006070465789980) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695947) (lf 138555109113976) (lf 1695947) (lf 1695947)) (node (lf 7449976939) (lf 792724804620124198) (lf 7449976939) (lf 7449976939)) (lf 3227955)))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 927847081589604380) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280788394124) (lf 9150593969139103825978) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 139104127639725) (lf 134153036365940) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 9371783745845017919518) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 14161117196) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 97868346441776) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805764245) (lf 1080971125033140276) (lf 10805764245) (lf 10805764245)) (node (lf 106115557187757) (lf 14228488276) (lf 106115557187757) (lf 106115557187757)) (node (lf 8389369941) (lf 6494001586253917896712) (lf 8389369941) (lf 8389369941)) (lf 16712130805)) (node (node (lf 10773348927598900822020) (lf 1080980471888609364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302198343) (lf 9372062981116543303732) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 846773496498749454) (lf 16443547845) (lf 16443547845)) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 1144027563506122780) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 8265069192104676802624) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856897103) (lf 8781397866791225835556) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892706439) (lf 1597475) (lf 13892706439) (lf 13892706439)) (node (lf 1387172460461703188) (lf 9150666011339979096094) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1827015) (lf 1004399485067329574) (lf 1827015) (lf 1827015)) (node (lf 66528306045013) (lf 130853695766576) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080612379) (lf 14228414548) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956063) (lf 954876382243618894) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 7231979435594699227144) (lf 1826975) (lf 1826975)) (lf 16980599019)) (node (node (lf 15503532199) (lf 1144052856904466556) (lf 15503532199) (lf 15503532199)) (node (lf 99135164195684672269221896) (lf 136352327729216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 10738630676) (lf 1908841) (lf 1908841)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 16040468623) (lf 7379454321087469649950) (lf 16040468623) (lf 16040468623)) (node (lf 7584096337) (lf 9298276011418640646208) (lf 7584096337) (lf 7584096337)) (node (lf 17114718439) (lf 114360215797796) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023082331209736) (lf 10940039198) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702859460773) (lf 116559507521576) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885013) (lf 6124949611188743929864) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205941) (lf 13960183888) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960965571011592206) (lf 16912769148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 21475369022) (lf 116560312827956) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581)) (lf 139104664395965)) (node (node (lf 92919941079177) (lf 1008898681950502940) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 123159530176596) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 104463537258516) (lf 136904835899561) (lf 136904835899561)) (lf 3326247))) (node (node (node (lf 11342520453) (lf 3285391) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176328683662) (lf 9297969747952281223198) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728659) (lf 9372062998708729348180) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 114360350015526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408787) (lf 1409187) (lf 14295408787) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 8855392010868080934952) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810643) (lf 81372987424776) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 127557308317776) (lf 8523800691) (lf 8523800691))) (node (node (lf 123708011454623) (lf 1080969471201927232) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663171) (lf 8855337974269622157364) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 936852085981970444) (lf 7315726437) (lf 7315726437)) (lf 1148555360443547838)) (node (node (lf 15637749897) (lf 13422362652) (lf 15637749897) (lf 15637749897)) (node (lf 14027415749) (lf 7600923351756606799930) (lf 14027415749) (lf 14027415749)) (node (lf 7449960491) (lf 103365502828586) (lf 7449960491) (lf 7449960491)) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 1135012667535654940) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298741900) (lf 9372026955618059157562) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132507057823917) (lf 13154648132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1206980094170578948) (lf 3391869) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213615283) (lf 8265006123018195828766) (lf 133603213615283) (lf 133603213615283)) (node (lf 974919) (lf 122607358967856) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 9002866888664269963312) (lf 16577880243) (lf 16577880243))) (node (node (lf 1319063) (lf 1135014320561684532) (lf 1319063) (lf 1319063)) (node (lf 139100906021037) (lf 16912842876) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843421) (lf 8781397851398063046664) (lf 1843421) (lf 1843421)) (lf 16712016089)) (node (node (lf 99517413499013) (lf 1080987068958376032) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 113262180548666) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 936852086116188174) (lf 7449944167) (lf 7449944167)) (lf 3440913))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 1144030862041055260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 9371873836529263165504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573222) (lf 7674638258362913259556) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3288457229) (lf 107213658325020) (lf 3288457229) (lf 3288457229)) (node (lf 16443154611) (lf 9372080983420424912926) (lf 16443154611) (lf 16443154611)) (node (lf 1630359) (lf 14161412144) (lf 1630359) (lf 1630359)) (node (lf 64328208916533) (lf 12617924658) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10671579283) (lf 15033720928) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117051) (lf 1117009267364134996) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348696) (lf 114358336749576) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17114816699)) (node (node (lf 22542605918217) (lf 864777994168942620) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 116561655005256) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 846767999343181844) (lf 62129453998121) (lf 62129453998121)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 12819193999) (lf 11544018974) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573321) (lf 9150512912042392404040) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 130852890460196) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1135014319085289502) (lf 10403094675) (lf 10403094675)) (node (lf 16711688373) (lf 138549740404776) (lf 16711688373) (lf 16711688373)) (node (lf 1843417) (lf 8559919828922833928200) (lf 1843417) (lf 1843417)) (node (lf 139104664330421) (lf 1071986466303623276) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572064459407374) (lf 17047249022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575613) (lf 138550545711156) (lf 12953575613) (lf 12953575613)) (node (lf 1876131) (lf 10738565132) (lf 1876131) (lf 1876131)) (lf 1139548160517701820)) (node (node (lf 11342766217) (lf 1409052) (lf 11342766217) (lf 11342766217)) (node (lf 8560226109437932765320) (lf 139652204838996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 747687708834709540) (lf 132506789159081) (lf 132506789159081)) (lf 3244331))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 7583703081) (lf 109961766567966) (lf 7583703081) (lf 7583703081)) (node (lf 102762089264516544363790356) (lf 9372026976508780085344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 8560081977201117233194) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295670933) (lf 138551552737404) (lf 14295670933) (lf 14295670933)) (node (lf 105016045559963) (lf 12081004596) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056415) (lf 103364831543304) (lf 2056415) (lf 2056415)) (node (lf 16712130791) (lf 134154378182736) (lf 16712130791) (lf 16712130791))) (node (node (lf 319523) (lf 1135012667535654947) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 9150512901047276126260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 104463000387596) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 1342130966965346338) (lf 16107044892) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 13624713357) (lf 9150449853951027707962) (lf 13624713357) (lf 13624713357)) (node (lf 16040943819) (lf 936845490254381104) (lf 16040943819) (lf 16040943819)) (lf 3408193))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 900822184887795740) (lf 15772000427) (lf 15772000427)) (node (lf 15906611409) (lf 9150512904345811009594) (lf 15906611409) (lf 15906611409)) (node (lf 68727060930667) (lf 936846589766008882) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 136350046027806) (lf 16174686381) (lf 16174686381)) (node (lf 8117540287063797563540) (lf 122606285029384) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 114360618450986) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080563207) (lf 12080144436) (lf 2080563207) (lf 2080563207)) (node (lf 7010609527555859234970) (lf 1080962878159061044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1663131) (lf 6125057697579801018376) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 130857722298476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400995) (lf 1144021520621748288) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 9150593965840568942644) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 134149814779916) (lf 15906709733) (lf 15906709733)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3408207) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 1135017065582231580) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 7822320312737077985344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 15839002732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080497675) (lf 3359103) (lf 2080497675) (lf 2080497675)) (node (lf 8929061900174174208146) (lf 8265042151815214858270) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827033) (lf 1728672) (lf 1827033) (lf 1827033)) (node (lf 66528306159701) (lf 9002947953457562779696) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1777813) (lf 12886237248) (lf 1777813) (lf 1777813)) (node (lf 864795044787683500) (lf 1080966176693944378) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 794719) (lf 96766150443016) (lf 794719) (lf 794719)) (lf 8389615723)) (node (node (lf 8412526037914533249156) (lf 1117024662070427760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 138550948364346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 134149948997646) (lf 15638257863) (lf 15638257863)) (lf 3227925))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 11879669903) (lf 1135039055815114780) (lf 11879669903) (lf 11879669903)) (node (lf 5436465225) (lf 9371900858127027437632) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 97867541135396) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288440841) (lf 116559171977244) (lf 3288440841) (lf 3288440841)) (node (lf 134702322573477) (lf 8855247895680004816936) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 1827004) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320629) (lf 134152364916786) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 837756402512576650) (lf 16107044931) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325179) (lf 1117024660526923888) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764448) (lf 134149546344456) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 68727732084845)) (node (node (lf 26940786647049) (lf 1080950779503951900) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 139651399532616) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 846774596413046804) (lf 132506789404873) (lf 132506789404873)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 16040386703) (lf 1116987276192055326) (lf 16040386703) (lf 16040386703)) (node (lf 16175079633) (lf 9298167932724164952142) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913457) (lf 96768163708966) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 11274616867) (lf 1220629) (lf 1220629)) (node (lf 2040001) (lf 8265006128515753967656) (lf 2040001) (lf 2040001)) (node (lf 1007709) (lf 6493893499862860808200) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 129755123646526) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191075032088930599054) (lf 1116994973108994106) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953460897) (lf 9371783757939645825076) (lf 12953460897) (lf 12953460897)) (node (lf 1925315) (lf 91268860657676) (lf 1925315) (lf 1925315)) (lf 14093884496544902398014)) (node (node (lf 128104984289445) (lf 927840484519739420) (lf 128104984289445) (lf 128104984289445)) (node (lf 7181295691) (lf 136355548954736) (lf 7181295691) (lf 7181295691)) (node (lf 9150634525732254580904) (lf 1044925284241702948) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 1116994970222805020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832672909) (lf 9298113878533520130106) (lf 14832672909) (lf 14832672909)) (node (lf 16175177963) (lf 114361827065936) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833321) (lf 8264979101420431556638) (lf 132503030833321) (lf 132503030833321)) (node (lf 729171) (lf 14161084424) (lf 729171) (lf 729171)) (node (lf 1085497268139327664) (lf 846774598292095024) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237127) (lf 954870335466537012) (lf 1237127) (lf 1237127)) (node (lf 9224218816401005428890) (lf 12886310976) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749)) (lf 1693419988264484952)) (node (node (lf 10773348927599102173218) (lf 1135017070347386952) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125908377182341) (lf 9298239976024551850036) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 855771899660582926) (lf 16443613413) (lf 16443613413)) (lf 3424519))) (node (node (node (lf 2483200005) (lf 3539279) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 1080977167783411740) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 9298059838636526469184) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 6567788577942053109796) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3473791) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412517) (lf 9150539910550412492830) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 1044957720103157796) (lf 1728711) (lf 1728711)) (node (lf 68727597867109) (lf 127555160834096) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1777801) (lf 13825761358) (lf 1777801) (lf 1777801)) (node (lf 1564735) (lf 1080973873275338824) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 936852085713534984) (lf 1843423) (lf 1843423)) (lf 8523833403)) (node (node (lf 10847144904496058220550) (lf 1135043458626453624) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 116561118134336) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 855771900063236116) (lf 16040911015) (lf 16040911015)) (lf 3375389))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 16040468647) (lf 92369580261406) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192777) (lf 9150666030031676768320) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 9002866882067200196644) (lf 16175194319) (lf 16175194319))) (node (node (lf 1225023080049508360) (lf 136352529055772) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12148056213) (lf 105564391079976) (lf 12148056213) (lf 12148056213)) (node (lf 8120901705) (lf 16376291444) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028053) (lf 1062963873886077008) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1279072873654468620) (lf 16643981379) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581121) (lf 105565196386356) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 7674485122781442850828) (lf 876645) (lf 876645)) (lf 1711436585663037532)) (node (node (lf 10920940892388331913224) (lf 11274616860) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128106595131529) (lf 136353267253326) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 1098981673104474132) (lf 136905372803301) (lf 136905372803301)) (lf 3162407))) (node (node (node (lf 11342520455) (lf 3309933) (lf 11342520455) (lf 11342520455)) (node (lf 1071953479747289230) (lf 7822230222052832739358) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1745107) (lf 9298167936022699835476) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 1044938478783889446) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801187861) (lf 1080956277062393896) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115755) (lf 9371810772940340330536) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 6124985639985762959368) (lf 1007643) (lf 1007643)) (node (lf 8121147507) (lf 134153572876356) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 9150449850652492824628) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 96766418878476) (lf 1597603) (lf 1597603)) (lf 140204578889967)) (node (node (lf 11879653513) (lf 1144013269854748700) (lf 11879653513) (lf 11879653513)) (node (lf 1925323) (lf 139654620758136) (lf 1925323) (lf 1925323)) (node (lf 7315742795) (lf 103365234393126) (lf 7315742795) (lf 7315742795)) (lf 3309875)))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 954868679756480540) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963874826322060) (lf 9298167921729048674362) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15906726061) (lf 1540256) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 11289668610479358230546) (lf 7379562407478526738462) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 974931) (lf 14966489108) (lf 974931) (lf 974931)) (node (lf 16846332147) (lf 936852088397889584) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659209) (lf 1116991671687872547) (lf 10134659209) (lf 10134659209)) (node (lf 139101174472891) (lf 15033794656) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241820701) (lf 6567788562548890320904) (lf 6241820701) (lf 6241820701)) (lf 16712130793)) (node (node (lf 99517413531813) (lf 1117009268907638868) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912811079) (lf 9372080995515052818484) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 7674638246268285353998) (lf 16443547813) (lf 16443547813)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 1008922871206674460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 8855365002464456196160) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 91270471270436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 136352529055779) (lf 13892837519) (lf 13892837519)) (node (lf 12685058227) (lf 9298239963929923944478) (lf 12685058227) (lf 12685058227)) (node (lf 2023647) (lf 1044957720237375526) (lf 2023647) (lf 2023647)) (node (lf 66528305913909) (lf 134152230699056) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1946378259) (lf 14227767363) (lf 1946378259) (lf 1946378259)) (node (lf 69823216705567) (lf 1117005968829251662) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 8560145008904202862600) (lf 1843297) (lf 1843297)) (lf 16980598971)) (node (node (lf 1035920284480454790) (lf 756691601501437980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877768) (lf 138551351017536) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454243913) (lf 846766899831537684) (lf 62129454243913) (lf 62129454243913)) (lf 3522845))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 12819194023) (lf 8855193846986918133790) (lf 12819194023) (lf 12819194023)) (node (lf 14027448521) (lf 9372062987713613070400) (lf 14027448521) (lf 14027448521)) (node (lf 16040911055) (lf 8781695104366632828964) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 123156577386536) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777877) (lf 6493884492663606050824) (lf 1777877) (lf 1777877)) (node (lf 136905641074869) (lf 1062977068025610344) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777399830) (lf 16912449603) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028272) (lf 123157382692916) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 792721504743063564) (lf 1925349) (lf 1925349)) (lf 1139548161054703836)) (node (node (lf 128104447402149) (lf 1080956277062172700) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 131955623329876) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 114359142055956) (lf 128108474212521) (lf 128108474212521)) (lf 3522857))) (node (node (node (lf 13490004101) (lf 3342703) (lf 13490004101) (lf 13490004101)) (node (lf 1450033) (lf 9371756724247253647390) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 13577312605488242360368) (lf 8781695105466144456742) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136283283) (lf 1597612) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124557991190806554) (lf 8855446054063609479208) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810635) (lf 738678308946083848) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 8781713142954398154832) (lf 8523800679) (lf 8523800679))) (node (node (lf 15101075617) (lf 1080971125838446656) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 9371846808334429126708) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1044938477039058956) (lf 7852597349) (lf 7852597349)) (lf 1148555359906676926)) (node (node (lf 8560081976655523119240) (lf 13825064988) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906513099) (lf 7822284280641524072506) (lf 15906513099) (lf 15906513099)) (node (lf 16040960235) (lf 11409817642) (lf 16040960235) (lf 16040960235)) (lf 3391803)))) (node (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 1144019866924613660) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028331806735) (lf 9298276008120105762874) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980517101) (lf 1044949473497514064) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 133602810945683) (lf 8855301933377975222302) (lf 133602810945683) (lf 133602810945683)) (node (lf 581655) (lf 14966816928) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 104465416306736) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237129) (lf 1144021519816441908) (lf 1237129) (lf 1237129)) (node (lf 106115557138605) (lf 17047060606) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980386013) (lf 91268592222216) (lf 16980386013) (lf 16980386013)) (lf 1121531563521933528)) (node (node (lf 125906229502117) (lf 1117015865977405536) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 116560715481146) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 12617629710) (lf 7047274535) (lf 7047274535)) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1117015860944044060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092016033906830) (lf 8265096213702441074752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 8560081973902582349860) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5435940877) (lf 286748) (lf 5435940877) (lf 5435940877)) (node (lf 103915996995749) (lf 11544100904) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023575) (lf 14966718512) (lf 2023575) (lf 2023575)) (node (lf 112434676543674628493180980) (lf 9002866889763781591090) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671579275) (lf 15033172035) (lf 10671579275) (lf 10671579275)) (node (lf 12953575583) (lf 1144030865128407124) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 8781695088973470040072) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16846315707)) (node (node (lf 57727112241189) (lf 900806791724777500) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 123158724870216) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 8560036929110215540756) (lf 66527500509225) (lf 66527500509225)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 16040583339) (lf 837764099294576670) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595529) (lf 9371873840927309676616) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 134151425392676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 1144003926154002462) (lf 12013707411) (lf 12013707411)) (node (lf 1482921) (lf 139649252048936) (lf 1482921) (lf 1482921)) (node (lf 16711885001) (lf 76974940848136) (lf 16711885001) (lf 16711885001)) (node (lf 134705544077493) (lf 15839232108) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88521357615255) (lf 864793393975787578) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575601) (lf 139650057355316) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 7231862344203410636812) (lf 1990887) (lf 1990887)) (lf 9335178535360133824700)) (node (node (lf 15637749927) (lf 131952938975260) (lf 15637749927) (lf 15637749927)) (node (lf 8560262138234951729288) (lf 131956428636256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 801730904363253796) (lf 136904835670185) (lf 136904835670185)) (lf 3309867))) (node (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 7583834161) (lf 113260301500446) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632852) (lf 9298276029010826690656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 97867943788586) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283269) (lf 139649520787582) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916399648939) (lf 837768498280611892) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728715) (lf 855771899257929736) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 8781713156148537688168) (lf 17114783987) (lf 17114783987))) (node (node (lf 352291) (lf 1135012670153392192) (lf 352291) (lf 352291)) (node (lf 14295834821) (lf 9371873829932193398836) (lf 14295834821) (lf 14295834821)) (node (lf 7315693637) (lf 107761535320076) (lf 7315693637) (lf 7315693637)) (lf 3187075)) (node (node (lf 1342130965958639626) (lf 16643981340) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15906463885) (lf 9298023806540972556346) (lf 15906463885) (lf 15906463885)) (node (lf 16040943787) (lf 1044931881311469616) (lf 16040943787) (lf 16040943787)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p32187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420e351870aa10314bc23484d90a8520164038804a0ff22bc415c87f105541f63988774a0f709fc1ad50798d661c2a83bc4cd0a2614f283ac767201214f2786c53506923c32839c0fd091141c6267906f8b721c3a29cc4cb089e14e2836c5a90bc941ae044801ea0d31ccc3ad5067893a0eda832c51d20c7119c2a150618c1a1cd43ab4fdd8b1a068a7dac14d1f6a3f7219dc5350675417e26584510a750cee19d8f0ca0bb148c24450238ff6200c45488530f72214481181569f2f11bc7cb47c3900e1f0a82dc5090eb5416637e86f90ae1415e28f87370eb541563fd88031152214c3dc885102ae13a429e4fbd9f7a055a7ddcfbb114d414e29a83451e19414629a904f868a3eca826c533068605a42848774a027404c3dc504b8e761ce42b8504988e61ce43504f5788de3d5a823c5330e7a0d243bd504588de1484244504388de1222820c37f090940fe1f68414a07b025c0a7503b88de121281cc85310a140de06f82a0a06b04e40a65033865e0d5a818c533069640be3268778a05b14cc1a58774a057147c3ad4fcd8b9e3f32814c7b9204f22a4812c7fb06ad3e062d185871f01408e24a853ca043048c6e8501f8d8a1b4c80ec6510caa15c280dc64d0ee53f4e2368fd2a033162437450178e521d2a80ac6410c8a15c2808c52b2021404e45488489fbb14ac7ee50118a7a21244548fdd8f72229c7ee4ff78a563fda7efc5191fbd3ffe2978ffea01f0234806c355201721444298802a0132124803c8a9114d4016292861f0eb9400e0778fe6a00308342b84fdf866a3f7a7f5c14d1fd61ed27ffc4d50a36151a7fec767114e22a47fdc7fb06a93fe619a852d1fef14447dc8fe3113a124c44f884b0a793fd62978fd49fe70e6c1f04ff1913e22727f7c52d066204ec0ab4fed914220d423f4feb90a6228c3a54fe98e963c9c0464835911e20d27f3c5171fcb11b4262847f1e5e02327f1c52b0e463ee43b38fe1913a227c4554fdf8a561c8c7dc889d113e1eec4558fdd82ae12843b34fdb868e1dd27ecc73d0df63f5e299833d0ee93f5626d8fc29fa711fc41a888f0f6605327e8c5a30ee53f3e3a5853d1e4f3c9c44e4fcd8df614cc2e285710e7619043b94fcb88de1b4c2fe85709f931a8c3a54fc78d861b342b847c190a61f027e2c89f0f613f0e28f85469f831c2c7dfc85110a6224a7dec3550f723eee45487fa9f731c8c3a54fb78f723ed645487ae9f6704347864f438a5e3d0a7d8c13f02d1064601981909f5f14841bf84869f5b16cc2d884c09f573e4c34c801d0ae1018e0c285b300c53ea6102832c9f4f1fac3e24fa58b2a120c3754fa38b0e178a154c1890d3a0aa40db4fa18b2a1b8a7cfc5f51f353e7602d84c09f37020c0ff4f998b4218f27cbc51b09110df61b6837c9f2b10743e24f9383120af434c82a49023211c4084f918f9e1f127c7c40f0a153e362f8860a9f170e7c00f4f89810202727c3c36d08f20dea154c01305513e161988a6a9abf06246af4f83808a120c0804f818cf61792031c063036d3dfe0a28143003d194e32985709efb14943ad4f7b8fba1e0c0d7477d8efa001a0d6c17d0b4206b27bcc5930c593dde443886c9eeb0db42c1847906f90fee20683fb0a151fae44b87ea910b141420c47878f0e22127b9c7ed110e1f723b0c55310d2225c42b47598eb213e43b04f7180c613027b7c5a30bc9220e4078875110521c60c1803f045e06823bfc5f102fe1dfa3ecc7d9112e20223bfc0810c1221a43bf87d903fd1e2e3c588708f9f225c3e7420181023d1c1004f6d8306011c2cc81a68fa721a430447838f061f4a7b5cf670be21f8442fc5530f16217a7b4c37300be10d42d683a69ecf17c40fe4f6585023d8e3e788970fc53d8634c86e29ebf02040fd4f5d8fa21f6e44c87da852f036414b4f5b883a1e527acc371008e16641c84f5789aa122a7aac17d03591eae07887878f0e1eaa20ec8970fb1105e20e84f7082d3d4e4378799908e1e627a8c88710193d3e34c82a69e9b060c023859903493d2e43687c9910e1f227a4c581005e065242dc78310b6154a7a3c6091e8b1f6444b88689e87146c2688544835f05fc02881ae9e8322a43dc4f3f8b221d5a55ac699058e1b9a1f1c04d07c5024e049850a94b31bc43878a5586b2223444787fe8bd717ac52a8aab0b762aa252bc891103721fc40d45eb8bd629642dc8a568bd716f42df8ab48bd317ac2aa85e89e7b14bc23784d10981343e0e181bb1a1d3cee29784db0a8d3ce6297845907da10e21e5c08b042a028a1ddc3cb0776130279bc5fd0cb53cd63a0873f0ae13cce788816f1e6304fc00f43e38b3e06c21eec3e309520f722fec5fd0bf6142a797c84b1067227c4194f2d827e0252795c513029614ec794c7b11e4f227c425482d87e610fa3c6c78d1059126e250849b0ecd3c96298839b07da115c21c4f238e6e081418e830c887b0e6c21e4f218e7a1dda78fc52f08c614742a14f1d8e6e1d7a78dc3ed08253c66130830c9e2f14b409d872f02b23c563b38f138f82214c458430982720bc2183c3090a120c1a788c111027a05ba787c5890bc1184e30986250ae1185630a86270ae13c360a081689e1712ec255807907bd3b5e33286611dad023629384c50a1e14f2044c089011a142a6afc0df054934360bd819099b73434015802519b534366af80231a19) (ReplayFast.packedGroup 6 0x9ec1ad87fd1006227c42987b110a240d404680e720352c8e29b8b2116862c9c13d835b1006214c428808d16461b3c29190409643149c266907710a2214c4018893164244dc1ad827b16912c865938b2b0b761bc438745398a262c3c2938b2d08c22afc5909137169214e45994b218a26149c5938b210a7309ec8638538965b2cb42718b309033223c40c4b31965a4484598505d8c3244ea80dd05d167d2cc62308b0f1662440c58b4b31961a406c5988b1ea0370ccc58f4b318e5e44a2596cb0f08c22afc59884a709562cb4398901aa1bb443c1a84b2d89c22cb286dc855206a1ede40387b6965b130c26e8b2d0a4e43748314b2da26a2cb2831d12516412cc658784611662418c86d9139162d436e86d8b1aa27718342b850db8a4e1cc429990daa0c7418c55f443d8c9e10f2831d0632273147c8405063a0c62d0e5a18b29169644de39783332253449c2498ffca0c7437c592909b16892cc6598853320c644a2877c73121dd44ae398912aa2532afc2308b0f22522c5a839c73120e544b6165832696632afc2308b0f225244b45988b331642426e295909aa26b44d4592512d957e1184587912d220644d2831c51f20c5426e397909aa25b2ca4595912d0b7e133c19a827914b144d65a18b450b7e133c378872f066644ce3878889226322a429588a70ecd44be2978fc2a25b2c942428a5ea253149c89485330e6244b459890dba0ee2144429880321b60d52896c527099644ac3768b1b20ee16fc89150738a661934839512b8a66406a894d12916622ccc59084cd224d44a629384cb224a437689390dd1695449e28985270666403429e47ed910e1fb2892c4cb0a4e2ca459590770b7e1bc4891cfbf0e1d4486398911f8a661bec80d511d85c60c9a88dc06309814466289872f02720cdc808d0111e2b12542498f14a22b04f4798479d80d61e72883c4cd0e5e0cdc80846dd89ae1b72839c34b0eed3f5629a84fb069605a221ec535016e10f223ec46d08f9121629a851f09ba05cc2a34461961e41cc242910708c22afc39b8fd50a5e147c26e854304f20d4409a852d0ff622a43dc8159015211645894fd5865e433458f4461a0e614bc26e851f0a862c3c2428abf066a09e4230845d2229118655f8b0f20e6441c2978fd5090a1184149827902522c4488bc06b1a4d118619a84dd0a3e14bc2a1846104f2445609a852d204a22a43dc815901522c4a84cc52d2131444e29683590ff61ffc454888f0f7222340ab911189421c3a887cfc50ff943b613d90eca21b17dc843510b84f20d62883cb1b20e61374297851f0a8e150c8838293161e2cbe78f8abf04f217a48848b2f0b7e01ac0948d24a21316ec757510788ce41ca3ced0e501a62064447879ca20b16f475751038a3e14bc8315101872a0eda87fc4d520b941ce8398b169fa7145c7e95073a0e6121458790ff0e6e2c7c1a390cca1ff144c09a852d066a408c1aa50fd81de053287dc0ef1fa541ce8398b168f0b001c4238784a1eb05e470d50f38e6e43d2839d0f316351b7636e9072891311bc2918488a1f30cd41aa50f7828a0fc428550f3961e1214296907710a2214c4498737157e43cc87b8533099a2c6413d85bb21861c3c19786ed0ee943de58c8b1f04f60cd486150f5868e438286dc32f21b543ce39b900506360baa878c84b113e1ec40a750ef865e438286cc88d111e433a242c485209e297268ec70f0c6e4364448483990a620e2530ca6714c214bc55f84dd0a8609e42338a65052616ec7578f1f0bd11e8e40387a29a2334fc68881bf1a3920964548824a1db16ec52c504f8a5e05cc8274485890a2972875c71f20923f32870c53321b512168708485162d43a627784e7029912162428b0e966b0ac40a644858a26149c55f81410a6a0434271834502de02dc05580b104f20d6c401885310a214fc0468b3508de1b3c291848520ba0dc402280f511ea007a59ac44b16694176237905ca1cf11b426480ef0d6e145c23f504188de41027d7c46f1f5d43962df84cf00d60e5422383b6a1c7149c8069076a1c32c3c58b8f1b957e149c2898f1b21bf149c86ed07710a2214c40190c4a1b719343bb50d98cee21f643f887ca1af149430f8756a1ab1bf42e2871ea1a7173c30c8688a1a314943ab50c38a4e430a867c7ff06b5433629986fb0ee94176367905c9e3709e41ad880310a6214429f808d20be110422a844b167a2cc45a38b370a460dfc30f8f1aa0e711bc2919072a19714943ae50c9a0ee431e428885310060d6a862c27906b5430e84290769f7b14b47de50c188de41ca85fc70b214f429c44e50bd9fe21ff278ac52b1e2942ee847870a9ffb14ac7fe50b98d461d6a07fc723216d03de07f80f7003d42de359908aa16b1a8c3ac50b387da142a858c507083542be1e084c0a15b1b242b850ab899a023435b8fc0a0eb149c288872320e942a607785170d6e3f4a853c89f11153fae3598feaa14b1ed442988a2a1471ca4850c6b30e95419e83387069e2b3c540ab507d8a6641f284fc46d0d6211fa84ec3a300f5426e37883331ff9426681481569f773eec1ab5097817a0d5a84ac0e70299424e26b9044a123227c3d8814ca11f20cc445508d8de23f8a845c527099a14447e747f7913e1fda844c651210d20f61ca84a3915220f425150878dfe1c042b85085a0160d62244c4d70911)) (q (ReplayFast.packedGroup 6 0x40ea816c7312059461639191798de245e28c1c34b23031cf43ba517f90561efa8bec7230ec945ee250870aa2f318dc3b25177882601041c85175a1ce1adc85d517389d61d928b8c4ef0ecd3cae2688f2aa2df1a8c821516d8e4645ae3788764a2d305040b751678b123c3c2af86e08ceb181433a51658e5e458e3788766914f1a8c4535161a1aa1ec43ad50758de241d28afc395084d45762e0882310c5456e1f7850aa2b3136c2a151578c9e10ea8aac5130a7a04d442491539e8205528a8d0090a79453e28786b720bd453623e8833109614ea3c6c78d110144fe89f877aa297044400f51498de2451e3918766a28b141c21f5143a1d21d2a8a0c34b224944fe317842aa27b210c2e0513ba11e11ea883c3ed086d1bae1ca842a8dcb1bac2ac86e4a1f713b421350778af6343282fc53b1e5e11fa82ac11101c9408e39887768f0b1e1441f4fe98a32405a7e5cfcb0e0d3f967df85409f9712741d94fab9e8221242a04f9b8e621dca7b5c7af02993d9e1cd83d89ebf039c8224037806e00ec2434f4980b21302799c38920753cae28d85429e2f1b147e54d0f82fe3daa100c57f040129862888a608f3b111c3ce48a98a2e43ea44fc5111fd122662939054912f149c811488f8a6a3cca446c5271e55221e09d910690ff143c7f2487783123eaa43ac3371e2d21ce293905e832316140c8486b8a4e41da433c17d1f3521762bf837c90b30704687429783020a5a1f1c1c507c5215e0bf8f5e90a705fc7b3480782f63d220acc52d02b106ae0be81aa8a83149c2a0429983020a620ffc17f03fd07ee0bf81fa83fb05fc0fe420382fe080a1bcc36d06f10dee1b6837a831f05ec0c7419582f60652213c529084d11fe236847e88f711b423d453f8a4e14fa3b3c52b0ecd0576296815c82ab14b40aa415b8a5a056a3b4c52b0ed11d9629587648edb14ac3b6442d8a5210b2215c529085510962948424885314a4214419382f6064a0c6c17b03191f5e40387d68fe7201c3f9482190a620823d0c8530f411ed642987b48f03221c3c047a7910e1e9a411c8991045202e44c880a8f8f22643e34847913221aa029c87f00a51e7e43f879e8f13223c3c4481f911e223240ec89f10391fc644f87f08ff322a440f47f591521fd23c7c7f90f1d21163fc887690871fe443348138ff2204a3d6c8470f59042642381088f5321d43d44553912e154a1f5c89707d51df644b877c9083225c439455390ae154a41fc85d0aa5208e42c855289e321142784821908613c240fc83f09e1207642084f087d720741f547ad90420faa3c8c81f07d51e3e41183ea82131eb408440538f22014a3c4c78f00a5001e3c480068f031e0400341b182fa06c20abc52d02ad14ee293853aa2730af489bc69901c20a92820c4d30a42410289ac10d02d11dae295876a9fa314cc7e8443d88be10f2894c73121c13ec629a8fb0a06f062481b4fb38a6a3eca154c5b105513dd60188f749f3f05fc7cf4ab58b2e2ad27a7c1891e9d3c862998f20905b14c441641a78306069a1c8c37107211a8623986a081cb11d407241a38306068a0d2c183034906860c181a0836f06140db45498a5e15222a3c52f0a8d151629785448a8714bc2a1448d88de1232243c46f090d122e237848a887314c421c454b8a5e152a1d3c373074d083e0c3820e887714c421d44378a6210da21fc531087d1dee299877a8ee714cc3b947778a661dda153c189054d0a960c482a48543062415042a383120a8a0b6c53502d9059e29a816682d314d40b4416b8a6a05aa3bac5330ee91de62998778a037136480d51258e624332824c6ff20913c7e26c8f1e9e2314d4788511d821604c20b7c53502dd40be299832f205d440e1ce84c0a1bf0fb420c50c989be176438f50658abe178a7e8c7011fa118363069086a0c714c41cd84c0a04f1fdc3dd4b3b8d762cea80dc52f0a3a118c2a24fed84fa19da7eec5191e353dde304880d9eee20327edc51920692cbe35d8b2e967711b428c8b3a9f9f20e44514fc38a5e419278dc13502993c362c685e496931bec5994b438e4614643a54b418a4e3f3a59dc74b01de3fb2599c5330e7a3f6a598c3dd07b616242d385e2965f146487d4b2d821a3c3229ec5270a7929862668a6096571ca48454b278a3a11642094b258a5e05cc7d94b238de21c8c28c86b314c12c8637887230a3213243588a618e16222c44ec89f113a1d2a3dcc88b0e0d19ce38f87570b6a181433944c388864402230cb2d161e118426184e309ba2c5c55f85270a261ee413d90c70a791ee686f8b468a73060c7ee44618a721cc43dc90cd0a661bec3b98253161e2afc230911d14c209ec74d4a61965a2c623dccb0f164604e429c8f1b0a662afc590827b162e147c7e1817314c20cc41a887fb11521ee47f78495163616ec8894b21961e2cb429c8f1b0a662d1c5908b40964711845878b2d0a723c6c2998b29164a2c867e18293165d297e29390c8914f039c82145398a722cb45878461157e297c58b848504f20a4c58f8333114d297e55f8b2716562c9413d848514be0a4c19a88a7869a3a7a428c3311f7a12548894539965a2c3c2308abf0a72138c26b84e120c621445908b4a90a3149c3978333224e124c26287671676229c13d90268f631cd439985708a73144c5878537165a118455f853916422d0c59191371692) (ReplayFast.packedGroup 6 0x34ae73581bd1a55422683e873121114b664918925210d4b5e0df81c31c753e8e33d8fa29313267c2dc8988a5ab164c0d2401b85b6006a82fc4c520bd4b4e1778e80a5a31e8c42a52c582e205a200dc525003547d65ad8ac10b762d6200dd22520fa12ac3988777224a47d400d8187258a0dc42438249244a4b3e091836880370a54912830720fa1cc43bb875d0bee12ac89291f51e7e006c25884bf0a664b3c962801906ea142c0a3817106d209540b652cfa44a1cc43ae862b11e94b3622c8542a59705dc89741a38b2e068a964d21d0bc54b16912907d09561cc43bb912523ea1d748868f3f8a461b6479f903aa44b4b14191922502ee2c5a94bc13911514896191912516360c8c4ee84cd244a0c5c19185130a7a212c7e2883321ce4a5c09c8b0ca52f0c8c0a680e711ee23d494b8b14a44b0c8c9124ddb855e376a963c2ef1bed3efe7df870ea58b0c5c19192c5161938b60e28e2ca58b4b14191907d095644bc398877706422c5c26689dd0272144c47a88f715fa1bfc37682e5157e448c58c9015256e42a458a5123899a16ec891853ca58b0c8c8928b1aa58707940d04017802e0402960c08902d6028a95fd03b0201006e00d801d210d4af62c981a282a300f4080400f801e00448434149829213a40a852bb8b4a1c0a95cc4cd0a794ade29186190db21d5a95ac42909ca14ea959c0e709a54ac60608d90a55f1a8c82052ad8d1e10cc34452ab8086011c24352a9865e18bc79052a788ca187c347506f888215027f2c4cd089e3f9483752a5883a07f2951c5110a754a86268851b0a8d4a7e2758424a53b406c5a8529b85461a7c34e8774a53313e427d830ca52f148c83e873109561ddc82186510db2421a94ac5dd07c14a4e32687790eee12ac38084f9090e410c2ca904a9f5f11ac269c4d31f5d3cc62da870e82d700f40208486822749fc0b6816b02263cc2948d0870ef14a3e825928d8eea42268448776a51715641514fd78e7a3f5a944c8430f99494e3979252a50f14142095285828205aa941c5650dcd0d861b08e16a503380c6d682ad1bc1409e81382f0a4ff04f40888168a4fb1aec43f527ba3d20de282ac13d20a949e67e0853ca4ef149493ac62b0eb949ce315841a800f026c0035175899245d2938c6210eb949be26490a8a4db0814183526b82860a928fad07d0e621bfc3ad91f50eb9452e089914aa4d32fb435d8b5aa4cf1bc45015265a4ca151c25584ad2099499627d84f9068646241a18774a46716d49195263867e05b2919c605246542d63108323216920f6294883ca4c3193434452438a3a490a5c8cb910b722dda924c31524914846310875888d31364234854a82bb48440ae525f8d662caa85fc511217d497677e8ec3055e395292dc7c90f2d42fe35990be97031acc3588b80a4b3157c373525789ce14f21e8c62b04810efe1e883bf098149562d385a5098148762c4921ca497492c70a5253a46214ea928cfcf1f71493e3858fbf9f7e14ea926c6f117c9492e70182af1bc1492619c9247840a0c32922c28d048142ee26486b10a2a42ea921c4670a9149065ad86b116b942fe85f90a29a9304e428c814e99c7352467180c71b1548fe22a853ea47b13344464f1b8a263c6a909c513242621aa306c7750eee1bfc306901524771b6c3ac52398f16182291bcf4503fd48d609c814e9fc31c8c19b8fe91fc21d9a919c62f0d1148c689888489e5f3cbc873522f8a4a187c20947f388fe20ec3f982b4a45b1ac4385522b89be17641ec52298a2e484c04652278d621d2a912c32115f9454e0549152800f02641bc8813000d488e01f80a2a443023c00f521f90b61e4290ec5870eb1486e05b843ea4331f840ff52178e462cea90ac55310113de62fc8f78a427212c7e28f1aa42345fc215520f853a15c2906c3750a15482e358908aa413019c1ee52078c9a1de2902c33d24071934790520180d6034a8ffc50f0a7547f635d9016a3f70fb420d51f982760cdc3979010a3ef1bc438551f58b1e1b9a8f9c5f70ae147c61a08774907f20fc4088378a33702a48cd8428a3df02a40aa51ed9fe214543a551eb834a16a400481b6a3d3204c3e651dd8ee61dd4317832f23ba10aa09fc13f015a059a8f3c6370e46401c8ca8769014a0cbc0b651e5826a055a8f1c3a70981478640f870ea3bf04fc0558166a3bb20bc3e18158a34346840aa4f39874602d479c51db8b123c3c8ecc55f0dc5475e26486b11fa5475678d8f290a79474e81c853ca3a31a5c37151cf810e028a8e6c81f0e15472e39e877aa3930e6c21b51c780de043c09851439f8a3fc48a151c58a42411424386a306ee3f2a8e1c81f10323f2a306c6190c19470625584bf02611df63be8868a37f141c20c51bd8b2a0e428ddc0a902b146e61c88591083146de0b791b5815602c400f515788b60fb48ab51b3a30e1d7a8d8c73706361d7a3e9c5530fa546be2f787f8a0cf01ac2df9066a35b06cc03251ab8e6246a637d8772a34f10ac0608676a34b17542b851a39056213a8d0c49f084d467e31b919d885610a424f919b89da05528ccc27d1d51465e1978774a32b401c41287230c6e1d9424e842aa3270cbc317877aa32319543288fc6a31f0ddc351903aa31b12ec21f4875815221d285dd0bb08fd462e326877aa31312fc0b443b590320ed28c3c50508350e1626986d3070a))) (q (q (ReplayFast.packedGroup 6 0x4e7606f82bb0549427e264909ea737164c0d353999a0a4ac470053978d2e1d0a9cac39f00e60f7a9c9c1b303ed4e460548426a613165c1129308a71f38a470086671c494e36253850aa7171a649b34c618992133c63053898d46417a93cc6b324f14e1e104830ca70b181411e53838b2e069a9c0c3a3087d4dfe398875ca6fb0814136537b816a007a9bcc33d1e414dde7939016a40f4ca490353758d621acc5aa5373833a0902308c6110ae14dc61a09206a6df0cdc8b2536d85160da299dc32f0035117e22f933aa6d71bc45f55369928a252400f53678b2e1b8a941c55725054d9601b8130a14f429c384531590fa200297ac33117512a5697a931515294d8e1aa8fbd0ffa13bc7f890a0a6c342f41ab4ff389b211747f94a59866a4d6c24a8a5890a304ec428535f84f62afa9aec3351f7a13bc7fe535b8de20cd41ac90990ff613bc898535986664d5e7dd9332a6ab3d04803815909de458a9a9c13b26a30cc4814534f8de22ee25b5d34f0d661ac45b5534f96e21adc622534d86e611c4260511d89ae03d488e513b899244ea9a5c29b268d4d2625284b302614d1e08580e4a68b043c03251ad873e46b29a1cd3b1dca072c728531586624c529a0c055006a01ea99fc4e1026201e417548c984f22b5a463c8c71192007a99ec8c31182007a68ec6f11a391c2638484930e214cee32791c8a27744ec388533991aa235c00f5337821e01c40985285868a4a12816d12f095640b299ac7310eea4a342558f3ea6471bfc15245698666280a2b1c563030a061c2b4865b04d94c561998a8aa29f13348a7489f8d76227a82fc50f20bd1eb61b787ac87d70dbc1f5479186de1e423c7c36f0f1d3f7e09a8fdea62714cc99152cd8b2a4c4a7d1c5a31f454b1628e92cc87e7043496240ad87e602b2961c039258506460bd819090bb00b442e514d898a143c8a6433b821a0cea965c4d12629499626e92ca82eb05d493251598a3e4562999c72f0666458a998c29d20910afe14a82f503f208f415f823aa65f1324993522981de48a2996c723066a4042814d02902b14cae0bb92a0867705c419d53298e021bfc82590150eed12667a0852d0e523fbc09d84990ff1016602c83bd074d4c9e59784ef16754c960a085350e6e1494285532388e20dcc27186fb09814c863978424a4a70d0400d4ef38da21d62778cef1121e1ac448e4ef18d6e1acc4cc4b2786e20dd45934e3589a2146c81d4d118d623c12683cd071a2207140e58e348a8f14742a34e7786e215ac2ad84d7090e40ec07e86e29caf1d0c2854e339de23a843318ef29a7f1bc49294d2583ca069268dc5090eb9341e69f8e77037a395a4c4c989133921666838d2510b238cc0e38d1aa63f0cdc98ec767263712840ab51bb866e46ea732c45b1cc948be2208e6586e20dd49174e3f86e20dd4292861f083534966838d251c7e06f4732522b86e20dcc91550f18a1e43c48ff531983ce4c2a98bc4d5090d36ae08684c09b5336ac1578da89ecf117c7b353158a36121a989c483072146962e591a48e9f168c2fd85708e931d24273874ea02714fc8098158a6231924321857095d72bac57286b115d94c3e301857087c705f41f14c8b869e14bc29a8179195132266448c8aa61b061c1078567003d4b5601f92d4a6171634984c03f03494c1e863808ca60b17d40fe52f983922afa657c1e125f1323634182929913322464681c7195d32260e48c88997716bc0db4cad87aa01ea645ccad1916072c65d53038b5206da980ca7b17724bfe19b8b98a5fb1fac14c477f8afe1dfa97dcf7305314be62d48057036d3e9e2f881fe991307346444cb78bda182265acfa7052d32ae65a92f91956072465b52f9838606ec6574cb5995a32ec0df8cb4a5ef3e449744c278996309a979c53525e64bd619a833314f14bce299853517520cc45454f5585021f9c3c18f548fdb1a4c3f68298a5e3013496e52ef810607fa976c04d0361468e2988535010e468a975c5f503fd3e567ca818ca5d3014496e52e780a206aa972c05103614a962f892a50f894b8e3e292e18f9e06aa96fc5a30a6214cc2fb867b0cb54b762d081b0a5b7185c2b84af38896115457952c98a7e15042728491084d47fe26291fea54714bc29a8178a44b210c3ea51a380aa02e2844c4dd0a8d40360128d0c9f573d2c3044f2d805634322a6c54d0aa2182275cc0a908963eac0ac4e8f872a110c2134e6b8d320a92734c4d50a461b3c81d46478c8e0e8421b4e2f8a420fb422d861b0712104a056c0ad1e5938b61e7858b00760e426f8c5870b1e1c7a695c4cb088614ea68ac4cb254521de2658540884b112431b88770eca124c24e853b2346109243bc8af116220ac81c8425092214ea146c513201a14f200dc525051a34ac83e8731244a1d6c2b3855b0e0221dc00d92251d790a3647a818703064894716922520fa1c04892828d05224b2468a4de78752178268ad225003634540c381831bce09dc6f88abf1c5b18ac11c4df1830606140c481c9038638ba6f3d225003606240c18df11bce390a6f8d2250312006c55f82851d1d379e68a8185031206fc7344d1583123ae2684c5910b2a1d62561cac70b722b0a683cd090392070c0e68d069a1334240e581bf1a2934267168d089a571cc491290890a4a18943ae4d039a0637c40de8de69a2f34ac0e581bf1a2d) (ReplayFast.packedGroup 6 0x2014426881f27dd50461a393f2a7df1c4426b8355065e2ccc376870b0d4650928cbc71105561264a0693ef173e1ac4266924f10963fc4288874b0e42215440283552822465a9f7c711055612644f8921301ce1444266924f109621544028ff1281a0d5419790930d4650449f7874aa84f156c00f5425a08627749f9c31927e51266266924f10963fc442487f51e82144409d8498948304d43948f731fba035c28c93ed217a1fec35287f505320bc206bc0d701b22902916c4c92459508e0818fbc9ee71edc45287af0fea3d0428c813509330cc4394901709323fbc179815905e21d3435285ef020a020c7b9542184fe0d5aa0fc51d08ce1512a0ec3191c2d506e1a38386a82f1eac3f751bb827646ea84bc1350a32053c84b8158a6a702a413f9352a6a309fc0549350a8070cc4848502789d61d2a1c3c31924d900de1c3803702d64aac0244a41a04e3fba388ca4116ba2904388940d27b622c481c8b5727f7133492753e98a2a427a388c71114824fa438892a10e0a1b945c18e2aa7d32e2c288940313dd2906a06941b066a4feca0b83351c36426c3788c17148204d41aa8e1727d23ff43fe82f909ce3f1459a8e0aa8371c449fd8bf0a7ff16fc38453fb8d661c441a7940d1c2e3f2c194832d27f61334927908b1096213442a87271fe2207c40287490e120d6c2ba866d0c1221a420e81fd27fd50661438e00a7f74f1c9b15361895e142a1eec37f07b94a761fa850a9423145480b471194222d745088711253a35bc5a6813b16ae144444b93eca67f039c909529d8e0a4a8437293751c5547368378b52a1231ca49b0874aa0df09fc7f2c0a920511c4638883471c353d0e22c8544981f3db411d47118e7a284419787110d464dd448489050a422ccc255903b07124a32388c71114224fec5ab4b51909a1bb48e6481783d221c2388c73d142214cc38886a326ea406c28e846f1e86134471a904527ae2d44220845906ee0fd40738b59099e16e45a9850b072a04cc1d989e3102e146484847119422303c26793d716b216e49eb8b590e222254785c80520f5303e94e8a11a81a3c2c508941717c528467858fe520de1a8c198940d182e1adc6078a112426039c849506f9fca3c2c7e58ba6876b0ed44264fe59e16503483786a30d6e4cfc7f28be2a82f438c5004fe58e7a25544ac8bdb1666148425586ed0dfe1c0481d8fe507122fa480a94158ae2183ca09c3ef041a180a99fc6b70d462f6c8208bc4a0df3c2ca06906f099e2f8c59984bb0dda3f943858be91126193481c88770882110c8838bd0a0df2ccc37f86ed097612ac785933f0e0a1334855870b178a2f6c4499413207241ba99fcf0b281a2f8a785d40d0d664d8c7e5832f1e16504499f8ba0a4071b9428284f923a20e2490154118dda2e842668fc1249d4cfe9f7908aa407163c20950bb8e42422a785d40d0d664d8c197834f0e0a42ec715918105d61b9437f86e3071216247858e250b72504285dd40d0d664d8c19790bb099e2ccc376870b112640e4927920317bd4a5627584e52141493e288853ca1775034359834f28222ccc2708705097e12ec37686ff267e039c85d924f28262f5c17581252529504e820837f0dc616241ec524f888211945ef8511249d50465df93fb899a14449fd524f899a493aa07c7ff103e1c223c6c6770f1a10aaa06c51d2111502e402883aa6c71acc1aa87ff103e45ec9b184e91f7945ee24a917aa7ab4f547de50cfa7ee09fc8675409885e13027b9c2991ee607fa8f0c4a123c150161a79404a80f0cc45d34fa1890e3e8482154058652385aa01c13516ae4cb45af5401a14a053a9ffc2051bed4ff67008d05038e37aa9fdc53d109a207c9f5870aa7f3081411d53d58ffe12549ea53f78b72133c40f918f093a41c29fac27b06b54fc626486b727e14fce1029298a7e304d445453ef8e421dd29f6c33106a9366637891229adf0cc45a64ae18b7616e45704a55866a2952637cd6f1a4e02ec6cc4a558de24d6c24a8a54970331bc5c08b8895ef09e457b531581522f2a41bc4cf106d0d4e98a8352a7d71bb459953e9866a1bc49ae8355092a47343ff53e7869a4f967608dd5055a3942637c2ab17021adc63753e38db61b2c2b84fcb82760cc47e584951f793f2e198813b06aa3ef49ea87fe88bb136422e8542906f11ec41b88331036222c7e553e1903e4f7e2dd870894ab295438550bd8662405c85e8354a7bb3cd428553db866a45229eac81f22f521ee33c93d510f54f660fc82f2a7af0d1c9014f9789a23e5a7c5c3731f154f567f8874897071acc5c153bf8f624efa9e9c2510eed463e40f88190e22463c1d953d18f3e034a9e7c64f0d154f361418b0e8bbb177434553cb8e461ca460053c98b0e17829e3c33517c94f161988ba0a7871b6c365901ca7831b6482152718e6249c29dfc75d0eb61b2430a53bd8aba15b437153bb807e4e0a8ecc55523b14ee62ad856b0dc54ede7d681b6a76b156c2b085e2a76715842b587032699395e2b5856706ea395a9d8c55b0ac217829d7d2550bc12e0e3588b82998707949844c979966325c1568cc2a75b16ec71251338de21cbc19b9132a7570b3c9d4c043034d4e9e1ea85e885ef05fc0c082f6a74b037c15353a38d2a1b8c2aa87028bf31a74381420f8bf2083a9d0cba1066e2f92922c19724894e7e32e85bb1585)) (q (ReplayFast.packedGroup 6 0x531e38c858923b2179aa62c00d00120a942af81b6a9870ebc1bc405b80b6017c09384c0a98352046148453189152fe09a9098a97b09fc863923ea977131c59d54b989263f8a85fc4cd217d52de289853ca96b04ec198815889370cd424d5219816a4e0278ac13b0e5e3c542a0478f8f1e486224dd0071e82126a604cc09066e0cc461e4c0997ea0cd460454b388ca176430f8686a96320947a09464a40309e490052b58f7e4ad44158491085520be29f854109ca20baa57c5110a7d46760548f41104a523419787790c5e4672a56d087225545fe225948d109245fa8d6c6d309aa3cca039c07323592a5697a8a94a1c30d048704c61899a318299bc4e1266d471626791c4a34f11348d352c188de4b02833c4cf20cd4cb6288932ca387133c8e1420182fe0802a55cf172081316e22a845118b54dc637d9370a31b19648c68778a9530fbc30153778a224ddc92754a78d9e4102a52c6990dd1528e2889476a63f04ec8038f410e5e4c7aa50c3472249527e19a8bdca2ff02a422594990a8213a4272849102b245fc9c8482f892a20baa4ec4e90a7d20be054882f0851526e32c9256a33702a422594990a7e0cbc424877b1e822094317919a893705640ad84ef093521de2288876a933112c29f948d1091525e32b843ea4af0d1c8e5489d913a1ff2898d1310ff51dae7a090070ed21dac277931a91330cd43fd88031132401c81c925709355256424853ea927163c374549186ea0dc420d4d978e461d326a7cd4f018e365aa2dc47508e60a929c0c3ed2701512ea2d944b1855516e227945a98e714442878c72a91f1354822548d904a3d0405490fb82b6056424f90faa6c314c41f6845b26c2441aa45c45520161502234c4cd08d1117e1f2845f1759522628890a2a90f0294747520d88e24832a42c6b11821520e22a8540984b112c612548188a21154615547f8836105c1f6846aa8fb14447dc547b87da10eaa3cc62b0ebd51de793874c901f4dd45ed86b716b91ea63d4880ea8eb09fc58c547388aa112c5e6547183664d12a37c0a9175951b61f6845b083151ae13c8abea8d311943454e2f88b6191c1b991068c8f11bc29883ed08b6191c71750b38a6242caa33c44b015246864128f4109de13ac8d054638716121a8cfc0a9233d4dee057937aa337518c8cd48639016218a8cdc44b23355196054919c8ceb0fb422b91c9083218bc33a5463893e10aa42fc6a510bd51863588706a8bf19648e4c3ed08ae47229eec347251938be71793dca8bb02a48d052b58f7e3d0441588492569423e56e85bb17d134ae35b90e7211e1c221dac443076a34aa9a5c513269614eaa25c44f28955136a2688aaa8b71124612506b8966043c835545987421302797cf2f0119515e92a85e2a3ab039c8ea54558e624012a29c097029151461928b0ea89f1a8c8fb5329a6521dd28c9c6ed232551363fb82f2a897110c61b54499bd606ec6f9544789ae471c243838b003d50c67fe943106a94f2602181009e1f3f449e48f0f0ead49b618e926ca59b01149664469911211a44494f639ec606aaa22c8450fa9510e0739034a3c347841aa5441a3a6200a8f0cfbd23c21ffaa1fc331066a284aa1ec7fd06b550ee6828deb037a37ca24cc0f3093150e69f88b56a86b1334a1a403789c203ec01b5437a12a410aa1ac7fb100611a6803903908d150ce841875ea8631ff47e290e8a5eb0cd497a542f84f616ec52c542d912e0d52a15c1351f7950a63518f96a84b0c9470b541d83824bc2a0bc5bb04f619da9f5c189030e0c1a9eac73121ad206e40d884ea3db1ca48f651b98d4646e482253c5899a493c9a5c84b1f8a3c6a97cc27123af01740db45918b22163c81d51b981ce3c6a417c82f0f8605528cbc0672201443e0cb8205063208e2418c83108f542f62dc85bf15d1427e451903927f5425e3588b2a9f3b017c7ce4a4180aa007a428c357221e053a388c0bd029d11a692b916281af035c23487110ec60d3c0a983351c360d34a0e8b1c8933050c9a544698e220b7c84b8a410932035c4288add0b7616fc5f484691789425e38882df1fbb035c13c8adc9ee746e420a4a418932035c5f88a4101ae1c4458e94112111290606b8ba689331264464c0d717c5126624c886b10aa201406b871105be431456e449981ae2802146c3310519035ea0680d727b622c481c93fb13f64f6c459880511621f044558fc5066a425a106c5150d62405a06bd40d09322f9424c940d0e22427c09a80d701ce03f48eb8bd481af1c44155940d0932427c06b820d17aa4fac16f86b109921c2c44a88050f5723241ad420d8e220aaca068499213e035c4a0893d09ae1eac38886df04191fbe9ea8354841b2ccc1a39087057a0b3410683068f57410ca088b1681af4f145d081350e523dcc7ee80d70a32053c0148a41217a1fbc35887aaa13f1264a0689fa89331c441558499213e2ea470b8319163d427e288909f026a1334927884b1f8a053c90991970e220aac24c8855100a213440f835b25f22ccc376870b05be1ac413c8ad4a5f300a407384cd0e220aac23b829709ae2ccc376870b0e1e0b7c3519043091650447a692f91bbe0adc6f04297852e4fbe06c9416a13f1c44266924f109620cc28893ef01ce03f484f89f8a7df4fbc8cb84cd249e213440f8b330dda1c2c35889f8a7df465c266924f10aa) (q (ReplayFast.packedGroup 6 0x419c5428513026a50b44fe8513065e545c8e5873d2a6d419e29b8a8513fa12ac37686fb17ce1334a198bd720ce2ecc0bc886b267e213440f870b0d46410c29180d6a0cf1bec5f386ff095627f409a93c52a7a1b745f493fb109a206440f884b1fe23f144fe8513029e025c58c904509a60c7c3518bc10e9211448338605248a2b62a9ed53d24a62fa2a9fc4d3178154f63a294d4a78b1bec5f389fd01ce494c9e28be8a67f4cfc4fe54338df62f9c376943317d24fec426881f245950ce39886fb17ce133437f87010dda27f44a28949296e3cbc4268b59103e2c643098525064a50ca9f1c60327c554eea818b18aa7354045e65537a33619645e655358aaa168c374871eaa67137c83151b38a4a18ac8d952738a4a49caa78c58d28ad0b662cb82d8a98715e4a61522582821cf41a4830c8aa316842fa94f0896b1f3c20e81af0aa2219a257c4b5095212f4257925503e60f0c2f241f183e217920d8c1b1244a170266dc02719b554c631094fcaa5f0d24892552d8a420dfc209552b869602dc3bd85050a1210fc25e816eaa531454358908caa4f1c8c7dd9162aa4b4a840918f96aa47516c6af869f0a153fb62dd8fecaa4341042354d1d889a347282bc31b20ad547e1988ba4aa3b00aca8dc5f101020274557cf5b03fd29be5578a6eaa3306240c38310854f11cc15343b38cbe0eca52bca5721c950d6086816694eb2abc5394a6f94de29d2558cef128692abe5588abb0d762aba558c6b30d6e2ac26abcd57017633eaa8bc331174529be3588a6e9e93043c7a44b6b96d6315462186bb16dd50d64cb891b0d7626ba835c10b20d53b7619a81350e463ff476cc4a11f793b5ea1a83569da3169492a83bb072213542f44ecf9da23b5c766865f1d9d3b467688ed90cd63b727e7c6b11fd23f3c9f4551583ce14e29c3c33d003548ee0388077003e3dfc9c346198c3248ea0aec395088e02a40ae50fd8a2e43f2a89c44d29615446292862b236153fe33f94feaa1f077c981550d825a047426052c384464b0aa85c5811e593d0e28e8f42a6db0cfc9b655098e520c22a81c1412a05541e3108ef2a0eb133483a5441a8820d5a8e9c49323a554163518b42a21b40ac28f87370eba163c83e910d1e413f560b9810d1faa4222a81c3451e45540622c947aa9ff3f3439c91a8a2e353644245151899a454499948998ff6226444b9007092645c278acf15263e2122a7ec737063a1d72a7dc3350ed64092a7cd03910d5186e30d8570876b132c1ca83b4a9df027c050801e907f0db441f530f85021f9c3c192e89ef73dec43352f78df61de2977c47108e613fc280930e8d83160c3604f878b160e4275dc5f125dd220e20e88528a9713742a546c188f23e1c44186c0895b12b40304de9855a0ac46f447eb8fd60a62725c0810be2080a030c063036e01842604e4386720e1a403c2b3100d371e1e794ee83274bdc0c94db79b8e36dc72582b11c85371e75d8dc7055e373a75dc2b3055a3aeaa7bc663196d1ea601887a8a9eb198465b54f3806a0f2a078c0d901e10a6634982988fab1f543f094f1836200140ff54ef8b16179aa76c4d90a853e2e2708f8b003e01c41ed54eb8686006aa74c13d02cd4b1e0bb90888f0f386c9638e0a8d7f036423c869301e21e1c35f47a981e21ea41be4e67837a071c73354e79b6a0ab470554e59c9a37441568ebca69734cc1d78ecaa66f0e741ef42c98592357a389c5890e261b8a994c6670cda3c1a826c2a1206e038409850138c6e53627dfc6bb252d3cce2668fbe971f3f14425853e97133db40d3858d07bd2b2e266934a959313348aa4913826a404a068d2d101a1243e3788b5e91c705c408681750686006c0b48509284e2b2482686ed13c6238c5c4851305ca2b2c8709123171d238e0ba8b5713c6146482686ed284e2b24799890f12260b9489188e295873ca47ed490f8e5241343769427159205c4086834302d213ec00d8a610d622b0c73b890e9587509c56489e3209a0b941a18f330a3205c4086816902663ec493f84cd0dda14f4425884d1f8a207c0a6870f01ce2b0c8e0933700ee007a799c729209a1bb42559427159205c4086834302d2142427d801b121224149948a610d463ccc40754e3914640e48ff504d82e20434826542782e2043437d904c959304340b8834302d214248708b8d284e09f41728ac8a84f2c241428e009dcb060ca1381a69ce73a7c73981c3038206ec7728d3b1ca2538601c939f8b1a069a5bac47508de0402561d39f158616fc5ba5263821a05c4931536589ae03ec9b253a98d320a8a856c523256e42b43ab42d985b24ea21d8c5750b3e0ec433585c2a9bf15e41f1837929bb202c3e850c1889652ba78cc1410e7a3c648234ca389ae4302650cca11946142a62dc44b18b53306a2d8cc0a2631c8c19a813521320d5c2509130a9b713342a054d9904a401c21454298a323f147f88fdb2852405aa6bc7af11363f6c7f4942981ce50a2a6ac4d70a423e82793c08d1e4e3fa2a69c64b2355534637493170dc5533e1689382a99b072479654cb9f5a478a815c7312055527614393110d113bce1928ef2a8bb20947a0945ca2e7148c3988756905f11bc23986e88bbf177c03c8ff2885310ac214849d22e5127e22594b110925274417415b82b6056424f84a109da13bc216907f0ed95326086817302d9) (ReplayFast.packedGroup 6 0xd3c70b83291f660cbc17c8ff71c161a8c15882af1b6a37aca1880fb0dda0ba49cf871ea14b04d49964f999f322f5c9508b1917d210840298beb13fa05cc76e8a849f33014c5f58b1917d21c8c21089fd0a3213c45ac8b3b0d76124c7ef8fe3150a0cbc1998b2517452f068528b4296334434210805317d62c645ef8ff51f322f9c542909b23652c664fe8513231a2f5c58c886b10e62f9ca538bc0963346345eb89fd0a2644344258fc5163243fc0738f1b206a2a148d9d05117452c66886842100a62fac5f3909b1c2e2e8c18e8b18a21b10840298beb221a46cc5f3909b2a762e8a8d9d10d02e62f7c8c68bd721fe039c367852308de10844fe8513021a41045e088731092212c42a88251f8a20140a69035029204cc2768ba320ce1cdc74790b3179946364fe851309e22d64262808d01de3f9c42586a31f8a20cc81a814908fa2e8c04b837716320c748d9510d88420d3c5428f9902f13fee36795249f3310840298beb066a3fec4fe81350842014c5f583351f312b6619a881591320d52375cf4123c9152e3d78fc5200e212c3b384930a7913c621084f11746014c5f583330a962f7c3758be9231a452480388148dd72b6421089fd09e22e8c0298beb0e5e0ccc09c854b17be1b747fa8bd717ce145c9999357115609dca3a8fc50fee0c940a782f303f21baa56cc4f11746152c5ef8421069e014c5f58173150a0d348868be915b24632886c42113fa014c76e8bea95b30ccc9ab8ec9064a51d2278c42109e209e416f8ad889e3152c5ef84f10842014c5f589fd26d62a1419a913117d24e44054910ca72327f409a844102b21efc3e1882b11662c64a88846308b21b445e08bcd17ce0e549c884eb22c54dae2a5904f17bd152e21082e30a9546361718be6a13f04341a291688947128c2288bc0928b0cbc1aa44f185c613c45ef84210a972f9c16f94d704f22b62278c42100a62fac4fe854b02e62a1419a8135128a13c47cccf410ed6056431780a5015254e2278c9fd026a10840298beb066a14ac3fd87af11360d5c13b827928ea2b640cb8f9917d214643918fdf1592365c3518097017a1814651841902b22f5c1f287c308da13c27ccc9fd0dba18ac1928bd70482145c81e4ac9826a0cd40a787af1e82401c8f284a1228d25164fe8173150a10840298beb0a3e3b745f44421928a2f9c5648bc1099e10845d94ac9976605d45ef8177203525161738bb2884305d45ef89fd24ca2fa40298beb05b62c8c5ac4175976605d44a28fc513fa144c210814f1f322b245d14f9980a62fac7cc926315093e6688c89fc959327f458c80970a2625147f8805317d60c541428205047a1bac3028d9717d1284684a84d292931b5c651494593fa144c4258873178214fc251cf2528e510864fe813502722a1419d8ba282eb27f45d9805317d628445d1817522322a120bacba300a62fac39789fd02720294289852b128a25240868171067e02dc05880ab07e649fc5e69473003e13ec173936517ce2f5c266936b29b611b4424884d0ff2536440f842102ea128a508cbb305ce27f45d9833b150a02942898be7099a14f4564884d103e05d2375c097163218ac11e417580a64dac16d82e50e1e45ec5ac8ad90d461adc2df8bd720822f02029c053021a1bac5d9817106760d0ca758175284e05a45d18be917be2f9c27d909f1f311bae029810d13fa28445ef918d174605041a4918302de3c8437d80a50c5e2f9c4358849104a50345e08451016e1bac5e654d794be27f2a06c9fd14222f7c029918d1746460c37d8be714be014c086918d17460d240a0816f1e42099c39e8945129209dc13c947527ba2b640cd85d700f207da8c6c9fd14222f7c289805302725034a6b8849109621544128fc5100a40d40a780e706b6463426982df05d22f5c5ac8be7098a42a28c6c097017a031c1a5951707da02dc8c6551797be2f0422889fd0a262f3423583b5072a3a3c215837707ca18bc20a84f90eed535e4fe8a1117be21ac1748be6a81b2b6413c89fd14222f7ca068a5f17cd503613c89fd027228445ef851305c62d641ad87fd10063f1481c903521fa21cc073953f17ad4cfe068853ea0cf029405e903302dd3e664fe85191fd2428c35186b1267e2d62508cfd500a52086394846d0d6220844518a1080a7419c5ef84dd2a6e419c5ef84dd00a650ca4a1c6592a0120564fe889b29ae3fa43588bd680a727f4a068bb3102a2e8c542951720ce2f7c09a8763128e250ca9e809b0132118c22c8bc1179a0e54054948d296a1ebc3dd87bf0fee20ac21593910be613ac27282f305e240d40ff80d90fba1f843c0884500d2041c7cc8052aa7b27f4a068bb3102a2e8c542951720ce2f7c09a8459179a02a4a4694b50f5e1efc0a781491056139428b80e7084e2f5c26983951781443622c8bcc902b27f4542906717be13744a289490e7a20545f48b3327ba0d1c37d8f3f221a2f9c5eb831b27e22d6240aca8520ce2f7c26e873d102a2f341a39244902b2054a9bc441286714742a148158e7a25144a48b4917ce2ccc9ee83470dda1ddc31794b11112205458c86291e3e2f0487284cf15b241e4141910f16b150368338bdf278b05dca0652458cb21dda833ca8520ce49141a0801b17d20b9c5f382db16b2497c5d191cb0c5e196424f8bcca67f328c5eb5191a32246aa922cbb313fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1b844a8892d0b721f0468889388f830bb491589588657051c1f3892912620cac4d389ad266622c43e089912376236a195c147065625424c8c52f28450cae494893106564d5c6d0935111c10cae49483e7028e4ec4176848526ae26442dc8edb065609fc28e8eaf045608a4a485357866609fc9ab43e78efa0f9a7f7c0a91b4d38fe3a2929e8efb0dc4008837500323fba1f3c92d1262051c4a0844309961974294836b2ab604e4289854110963f147f89035029e00a404b8e3f013255a445b89af11f61ca43a5874d0c4615f4a488521132e11b423c80e9103a0ed41f380690efa1822ab4ce3f12b2144c39490970e9a1814a4885211271559e2908e76aacb1194311952ca8470434918c4dd27651ee63a58ff10f7148ae299851f0e6212149b55011882a104c31580a29fdf14742338413082a188c0514fe38e6214cc292936a91973f8c46585190a2e557a7f1c5112ad1395e12987749b4304ec09c88ba918f14243ab4147828e0b9c4944397867e0fca0a3c147118e14bc1cb956106620d3c1768931003200544ac851f26d602e43988da0828f231c1cb956102760cc4176801d0032051c72b94232625395e3a2852f05da11c428e8e569f7b3d6c7d348c7918e25021cbc8c71f7a0e5c4a0956300a53ef61998f15a45e25721cbc8c7128248bc0b98ff509c614d4086934d0dda0dc4008801d003200544ae8959267a451c28c8fe30d46406c71a892d072e24e2463d2310022007400c8015267248c47de8f1512ba4c4c0818fef1e82212404695670a26231a78ac331126248c47de8f1523f21124915850f2ac93ef639485111f7a5584198813b20222572ab0c011003a006400a93389f7b4c4c0818011003a006400a9339066204ec7de5231a45e24c491887290a6a138c086934d218221248039560a46348c44ac55698a26143c46355679262112c29f523189c614d4086934d0dda0dc4734895d12721cbc1999231011948be0869312a45724c42218441245e48ac4c7556586e2265473489a8aac7136c7e14da181520d346d0555f86e2557aab0c6ed12ba0ccc3b3555f934239a44c948c786e2004400e8019002a231c73488d0aabb11ac69e50318df640c2aadc011003a006400a933caab31cdc9065557a45a1ac48f6888aaaab135c243520d8a6a050490655538a3639daa9bc4d72a6d53860f694e0aaa3131c597554f8a0213f426044c38996130a068c0d10a75346e27d8d1a983b0cc460e41a38446068aaa6c52320c240ec1b885708c3b148c81d46118c3a1842aa5c51f0a85552626d871eaa8f084469254e383d2533aa30c51129c647f28d3c0fd09a5440626385b928c10e5e22988ab1fe21454457887d105622b440c87f70e5e14ac263846d027254247f482f7103a1d3417986930d720dbc2f7808503fe1f743ef885b0f5a0e5c31d85b7234e4402669c0bd19a55516a67871ea57340e4a5750098e5e458c80492b8a2c345841b88e68aa87493c2499146a2c313548b0528ba516069aaa0c52521654f4e224863717bd4a7e3c6848516391e3658e926514ba2c7426e878d16233f0c029478d93ba1374587827f253e147c2a18441163609fc32e92c51e3e2c4c58883950152535c2dc8b1f0f1a1cc4787862f1b464f4c757529f826a2c3c7fd8b1505c62bf487e8fc50ffa0d5c1979125253d54fe367875aaa7b0d1c99a529f866a2c7a787c7311e1d45ae1ca84450c6e4a7c8b55157816e455aa9dc6f1286154e63978fbaaa6f03f4245551781fa251aa88c53d092a3fbaa6bc44d29ad3e467c892f0a9af0cd40adc637085202a40ad4fbb9f761da2a65c33306ad3e467c8900ca8eb406c5884f719ee2532a7dbc1351e363edc0ab42d58a2a51d2164c6990591068e16a81a2a0034004138538988a24e22a61c027298551d6263847e82ab055442484950a753c5e78b871e8c8f148432351619cd21b3c2918d0922c146261a190e1206214248c45473824e503608c84c0a723135c29a810d24c64d949d991b4a6d7006400e814724194cb609a8b2e9e8b161c33d862c856f0be415b82a283e30f1c0f843b19e8a0ec2976c057025e4eda7a2cf4510c14b4634282929083210431f52bd89ae40ea8f4c035239d46ce3e792ec8363167c02881b0a0db076c836518d88f238728b8cf9125e144362cf81b09a4b00e469250fb89761c7a875c71f0df20a92812c2d103c64af27a2c7cf07c522ce2c08f451f191f0e19a876a88531f0c45987bf105602a431b8428904f209c3dd90fa86f716141bd8ff7a3d206427ccc179021a45a25f5d14b09812fa619a931f20492f9e1ca844708552f7e8b891fe97af1bec8754bcda5a248025d1c13521320d5c25087fb0ffa401c7e290e90ecd2d66292862b29f92c662899034950b1bec8c049fd86fe0f624a3c6d7291d13c6223915e89471bec8c144218a46142a029c9fd00a62fac210834f09e22d6458c8be90a321c8c7cc8bdf113e42dc5eb8be7214a2a14886894717460ca409c83331fee3b240b284a30a7e212442587f51f8a2cd4a84494793fa014c5f5842116322fa47cc8bdf214a2a142788b59069e1c8c44f8bd7021a14644a382ed231a45a405280b7179a51cc8608849109653647f8863b1b2e3ee42be86a30d56548476a832d040a343c743518d93fa014c5f5842116322fa47cc8bdf214a0d14542510d89ae) (ReplayFast.packedGroup 6 0x52e3d790fc828f145c04d80ed0295028e0ba895906d6556c0a383e7014621ac426881f099a0b2c2a984a120f2242449490a512ba1cf41a3849e8aa70dacaad80a3028e0b2c1f38929214a04d443588491e82055c197884d103e13344ae873d16661bb483c8909093f1ddc59986ed0a261934029912305be23a2051c94112620dac0a3817507ce054c382856b0032156c00a95530dc202e4051898312de1ac47f740a392b21df4029877d0ad61c142ad95530dc2113413f80a3276224e449686b10aa50f9e1b5870502ea0b6c9dc849f07ce556c165814702a624c400c801501721e344d0891101521acc6d3478d90d621243c6886b1092144c38281552932519c3178637065e20a479790b72ace2662414c915051609c410288f28f1b26d448f9467216d127e3c68147059624c49bc862f093d1e364a083e78ad605d42ad836b0e0a0f9caa986e087cf0dc471a893902ea25641f3836a8aa716e47824175859605d42a9892911ee0c5c39b86211a3649222a9c17505961d140a381530aa61e342b3c51f2a61158626e954a8aa7051c49885531282257419a856109d252622b0c55312820dac0a3893112ba0cd42668eb88aa70b2c879817582ea051c0a989310032005405c80a91b2105d63a282cb02ea2504286cb59253d05d60ba8537028e054c0bc4175828e0dac498834f0a1a13342a9844b0a8221247a0882502e9154e165938712b914362b3856105964e1c32d85530a1a49944d24553a4ca2672286c2cb126218dc18b8ee082eb112c8cf8174831f16e46d14147aac214d41b58705021a051c918818f1281051eab08147031e0d245928940828f5584086818f0a6a051c2b3855b12c613749a692d906d6043429a84dd269a1c142b585610e050f6641488ad22d5063eab083d9031d0e660b89188831f55841658399031e14d41b58705021a135c9d943db8a4655621ccc399241a1c84aac89591272482c1b543998a1a063c0a0836b1262154c1cc88b107b62342458c8b107b62662458c86b10963fc441990e7116222d41a293f311f922d63588b4291633bc45a1891c8f831c8c90543db8e4622c48454399930e22e44cd89b507b6234c0868398831f063c47b47618d621d221b5c36b2ac222d416587c1116e1d844c348b78f820b2c4a88fd912b91f064a882e7126222d4054801506d6006405c87c112a2558c3b189310ace15844bb865b0c6e369245ac9510f82051c4988011003a006400a89252ac64da43b094d712b9056e226815a910f04d40ac4429889a10a21b5c36b128205cc4a8851d1e751f061b589408ec32d244a84607a9b25252067c8550f46033a2dbcf992509154ea8188f687b3051c19d892486d725441ec853706d60b9c0bc43d986d624c4008801d003200541ec80a926710f6600a801906d602e46c8436b859624c41ba8471264a25641b58f1487331314225853f10aa20144258ff110662124412847b20be1d2c3a4803109de13ac39387250afe43c48338e8f084e0e6441f436b889614dc465853f10963fc429a84e3021a4d34376836b06e2004400e8019002a4cf449c85212a0a40ea1b5c723089614dc465853f1092401c3b2863b0c7218dc4258ff106d6004400e8019002a4cf445a8d97168615f430486a90ec10b2e0a3892482ab144c09a844b01524ad4a588154831f1cf49068349028215ac00e93f3040a0a9418841478596556c0c78553028e16da0c7c18f24a624c42a983d90a261334224853b1092401c303890110963f1409c85250c5640f4a4846078e5e45e21ecc3d900a5154e4a093c5031d136607386a306550f9e35881771c550f661f38941031e051c49883d9118613641978553003616de4ac9567212e24e22a9c5132ac2221c4ae44d98896133417685530a2614ec424948d09b23f8c69f88e08aa736842668eb91175136646e9567212e23621ecc4cd07b2063c0b89189021a14d40a38011003a15bc2b0855b002a0fcc27d813305ca0b6c0d393b3036e0a2c9c884e1025e179c42c88bd11da42a4472444386860fca1f3c18f02ee490a1edc99b0d6226d21ecc33f031f0b2c0c783d909c20f6caad813910d6144c4258fc5029a039c22183e71271110e1b884870916148c3518b2b12b10f6e3be894087b3063c49481471262110c4a0805304fe1134051c4d906e200441ba837300321474231841507b20f6c20980a3276a07cc11a8e9688870b2c0c784432ab6144c435884b1f8a40d407384d31271110e1658011003a006400a933d07cf143c09c886b212e212c7e2814f012e0dc41ba895924e623da195c5191fb61edc4529016831f0cac1f3818f0a4a0dc40088375003211ac80842cb828e25420c7c32b028e0f9c9d8893106d61f0422182cb133e22dc4c68c73135e265c2248d150e525184425891b1f8a3fc480b874d0d721aa430388fb119e16f42db866d11e2154c0cb87c5031e0a0c72048cf86e23bb423c8fdb119d0b2e2b5855b0656051c1f387c10dc24ec41658989134234444c942cb8ad6156c1958931028e0f9c3e084430dc24ec41b888db131e26642dc8eed1e0a11e45588dd905963b6a46dc931028e0f9c19587c10886112463085110a76212c7f8901711631ac449c44439316269c4ce89a9132a110c8ff86b123da212a3e0c521028e39da195c14707ce4ec4195805305da15ac2ad922b2aa6)) (q (ReplayFast.packedGroup 6 0x235454385190d662274997832b00a62a0407392928dd334fc131832f070a142439084f90dd23cec6c646e99a7e098c45383850e4236846d28da3114e1c8413187310e7a0d3c194873905460cbc69f83851b42369409c8d43021a14240b7922f18e64d1c35d889f01de554449e8dcf177e46d4374858925ee0ba403b826719e136964fd889f13f133c66788da387ce2f52678c89f01de2b5c6de8cf1038a37326d0c6fb0e4205cc4dc8a81205e146435d889d00a531ce27c8c731a7e098c19783850a121c840918d8da26a350e540889f150534fe398873d069e0ca413187390546229c1c28d3f2a4a13546d084f920760dc48218d430b32048c9254d3f84c6229c1c286d309aa34fc6d08d8d245e235a6d0c8c111aa24f424f8139125e1b8442590c09b1b1b4c6a1c32f0e72407497b4d3f865e1ce427c8f3b02e64bdc46b88d5203905a6086817302d134461d4837a913b227483d48a7870a0cbc131873d13e229e428c873d0e721cec284872109f204340b481731742227c85b8b9f174a135c37d954f114e048c82148a79246249435186d30e9615c4451839d207221cc5cd43858e7a0cc44f881351246249419782630e721cc427c8385173655445cf84d7114e2e846888fa12086407c97b4d11826a146439e872109f2039c0a687b7114a4284a8f8c7382463cea370c5190e4213e47e28ff10dc20532453c5190e4213e4265924f10963f147f88f1b0dc3229c3a543858e7a0cc44918925065e1ce439084f90dc22e8444f90b7173e547c37d83850ef340743bc46e189c204d428c83310e7a1c8427c908100a641ec3fe8fc51fe243f40a6874b114e2e7a131c7310e7a1b84131940718e51b8639c873d0545098e370873104c62c0e1748adc84c706e437084e30df61cf4398834f06521ce439d850109f214cc1318123023a04a4a86934d00c618f45818e6f1a32072c38f89a51c612c0e0dc8b030dc21cf4398834f065213e468881c5037e33c468580ef1eda4c5c5ed4d1183721bec39c873109f234c40de871f1c9226967b6859729a118f638c92551b6e060c4d2426383721bec2808e0d0ee2384c1318df9049637bc31e8e110e322f349258cfd80864e7a31ec5b5038a06fc38f8cfd122a3782131c1b90a661d8c6888def04c6095c0308d8d1bea16a4041863d1c2134460e081c3037633f470894e11bc11b8637087311a222a24398873d280d34463988bed16061b8468890e30e622f8c9f8873117b634fc26e87390e6213e466d4d3f89f24222688c7311511336e0918fa098e71cc43708a88979b380c6d682b11c292cf63fe83568dc32c945818b3d02e61cc439c8be30a2604e427c812d024652f4029903117da13348548fa10dc12cf639e8731174d2c9e26a86fb0a1213e429985ad1e2d2c9639e873128092c0e3988a0095631fd43fd4a41839638c2153c475054d26d622c83ed22ee437a4d7c3352636451a4d6c345236d26a63978333134f0d547fe91d3100526962c68570908b0c6458747ed8fda1f7231ec5f525d6199c2ce87e1108a18f20fdc7c5083a07ea4d0c47901022174404841d1f4d2196408886f10ca15342e1486390c6170a4cfc46f08ea4f22238c5a308e125de1d78976933b1aec3598b3c93372c243588b0288e311cc238858723e5266601e8b748b1f1d4c2c7499789fe11bc27a8f72905f00d42388475010e2902252c4a5271918fe2d092e9288a18fa2c7c58f105d265649f8784833f067c11f49939cf63c140e28d46932304d4814498f8b121b9a4c6c5f525e23d740ff498ba946150244cc33511311b0601886c0895b12fc25649898e7a4f724c1c3491e3125de01394de919f00cc467496f8a32365a4b1c06f28e10dee019837a926316047c6437d8b0a0df210ec21d1ef1247e37d9548923b17dc7a2491b80ce336a389c6950e25035e3a280d6922b00e4a714913844a4c62488c23325a9240629091ac91fb2c9c05148fb9cca028a47bc4cf231d23ce2909446800f0db400348f1889a467a476c5211c5d08062f8820091cb14548fe48e1866a4bfa1bec03306f923763b2907f17cd236e09481f691b32f3443948d384fe42641ab8495291523460f594ce919f161493d819091973c0472d81cb1a85230e02182cf034122f62c08d0c91770b0c18080e31e9d22e6713865f1c4922de15682b11cbd22d62909462915b061c93f88ad261a005405881129163376c6dd48ad830e002c00c808f022520a62c0900c8fd7138403b81308f4f38a471186611c4d1e962ac90648e8f144c48947118506443a370c9f907cf144c09c86e115020cc48fc889717ba0f9c1ab884910963d047e2871129691b8628986e117ba1e945e4844b0e8e14fa3d2c6e117ba02dc7928bbd10ee1d1e42a88050e8d1b86370849f17911e3632c952a8efb0cc4a1643e78a2621ac29f8bd908aa0f9c02946e18896144c29f8855100a04e44258fc5029e1b8405e835a8dc3144c225853f10963fc44248f41296a2a04370805320e640c45ed8bd91fd21ca492f86af01e21d323a3c33306a91b86225853f0aa73c2c42a449f8cb204341a580b72a5605bc25d914481e31d1c4258fc510921fd409c90351a9200a404c849f0be20bd407880d90fd61e9224fc60910d221b420e87a703fe03c417a43e78df640bc1aa436ba07221da165cbd9216e2d520bac4c51675) (ReplayFast.packedGroup 6 0x358e66b8d63038a35b2210c46f08413ae6a248e009cf7004c00481009cbf46d408940178016005a153c2a71cbd399627984fd0ead397e45d850a99f309dc06680c11a9d195632a870124ad33de67b81bf19f1396e28484fb24e938be39b8e138a4a51e2706c043274a15640d34e03a4fe0a843c34df587e613ec60649af8df606043ba481d8a42135481d45ef8c561494a3f4497866a451c37a86f7092e1c8c2958519026a3f7c4d787bb1fe220744b785ef0fa715f43e949af826a26ba6f7c5211945376e37d82dd1bb5378637d8ddb830247c26e7c86b109e21f4289827b2246505c8c990c29b9b1c9c8d7874c9b7b410426986a301ce350a067c0cf23fd36ee39e83109b6f15fc68c880d0c1536b6a8f8a869b4b144c6d1d0db01191896312841a9b43148c9e04b138df61bb424f833b161e2c4c58d90c1099a213442a881f100a41e457e8d8d86b60b7ca354d6f8dda127489f477d82761df26adc699056d350e28c914286cb0d947004d3f858e4e0a65bc65f196d34662bf802d06f134066fe8d01018e356a678c57b0396343260ac081037a26325e6c6c30d412e3e2928418964f13541c84a8f8a4242ca520c4d5098126962c681e70bc9178e2c681e70bc51ed6051928f0cb51eb62898b8f02911de636f90428dd71ce439d90870ef11abe09c851928023fa22c8c59f1ef50ebe2dd87b486f70ebc1bd43099d924b4c75e42cb830a061c136428b8f5e125437541818d5e06043d680f10612164416581390e4242dc59789a526e225341458bd8934b4dc44a842cb83021abc3d680f1061216449b8813916b62cac9fd82cb26e9164627c80f1258e26945ab428b89ae0a2c2c849a581e20c249b884f9258e1abc3d68be1134a2f5427c92c71282135c27c92c7127a2c5c1488590934b04e493747b5a14e3fa2184c1810d5e1eb407887b50c6a0b9c18447b585ce1ed4184c4f9258e2f8439c873109f22d5c184932f070a2f523dac4f90272146439c87310a7e212c7e28ff1029a405c073838526ea1cc427c873901ce0e146788b5a861314640738fdb0f6e22948518be081e30c2460a87b509c61bec398873d06521abc0c087ad027203c439c873b0a0213e4299892705462ec44948b2f175e2a3c2b889a52a9e0ba4a868119179a18f494049a58df6169c1ce871f17561a8c26593768c7b0b644d24309982a1ed435781810f5a03c418480f10f5a1ed460a84e309f2150c2208f3b181a1bec398873d06521abc09c87390e761404299832f25ee0a8c4938a7b12525434091811d0c7a10bc5938bad175e46740a5430986121eec27c8c0d09c629ec44392c528dd0c2609c85190e423f143fb8ff114820c22453c8a71a312cbe2628b2e8f6b1abc0c087ad01e22d3c28c87390e6213e45da90a3265e228c3da8fdb01ce0e145d74c1581e22d3a547c4d5151d164639d84f9068219342c89290951f1ba4369871e8f5b03c454782e701e21eb4547c73d17311eb63d6873d16991eb60c086af0a321ce4398873d0a121c8427c87ad08864b1c60a8a8f0d6604d43a588a30f6a20e48738c0b212a0e123d6c73d0f5a2e92357c73d13e2278c35781811a7e27fc92f89fa9a7f0b9c69f46af8d5e34fe07889f298e70a0c74d47ad8d6642ea2c8c5910dd21a220c0c731140214240c084430f590606398818101e22edc39884f9258e2f8a0c0c73103022a22374c58b0b1240ea0c0c6e9030231cc3d64cdb84ee09c2639c34125ee1cc46398fc5109652dc2668bec98e74bdc39c873109f204d478d90fd01ce0e145ed4b259e52098a374c7ad05ce1ba24c5c3712626045498b46e98ee21eb428483f30dd2060439c873109f22f8c2898a8917da04d426690a917b647541c247ad81e21cc45db46e981e21cc45db86af89f24b1a31ac45500a517ce006807a84c7144c43941818e622d72078c73104c603c45ae4085830204e428885270fee3fc440e82f30e961d341b785f3010a07fc349857d0fba1f7c3f0885b0f5a1e2c31a860885df03ec07a91b681e3098c592810d0e7a1ce41518731069e0ca42848ebd01e20d2c764816f169a0bbc7408053048e1ba2078c65d0e7a098c59284f9181a2d5c390849f20622d3428889e316b62d4c845886b099a425c357844b01e2262a606c17321112c9639e8263147630346398b250a3204d4a168b5698e7098c26e89e3162204d483792c516a530361318a6a85970b2c4254b2584c6278a51dcf851ade29b2374c27f1d350a6606c802927de0a62165c4d70dc1098e398873d069e0ca4592826302461cf439c82a305961cc427c82e9134a5392165c4e30df61ce439d85010a661c7c08e93130c79098e13187310e7a0d3c19482cb08ee1aec60642cb8dd22c9416582630e621cf439c872109f228ea606c6e51dc528ee0918355070a1fec3fe8c0d14761fd47e28ff102720bc428c8a41966a3fa2374cb250596098c39887390e4213e49b186b306aa1ff47f890a10a2a1464091812d1f421ba2453ca411cdd1ba64e18a3b02e6422c51b438589ae3e82165c32f04c61cc439c85090e4213e41c288a70dd20b2c89a89b9150e1acc845932f06562a0c54080e709ba3e82165c6e904c6229c3908c7319b6369467882cb01de0caa165c2cb17a933c635986bb17b1336e398873909f2135c66d4c738dd2098c19788a7070a1c840b989b911ae))) (q (q (ReplayFast.packedGroup 6 0x44441a99022a3c703c458d50c7a3c603c428b8be1098a431c29e51e381e209e416f8adaa3a709fc029515987ca0fb43fc8529179d444639e9110a0970d2c825927f0146397a825c34b0f1a02dc25f816c9fcb0d2c3bd4dff86923c826f6d183069212fc8b44cfb8692050418842b59bda37fc0e28cfa81e30ad41a782e301e13f3605184e30df614cc2ec87191f9a2f5c2398fe505410fe61fc84090a1540760948e169fcb004c08591e2921b08e49dd823c81e303c488f43538c96028a15ac053056a0b8c5a4901d1faa14cc1a780f10a3e4dac37d87730cb2362c46a813504fe26bc19783530d460a2c7f2890ca03b2d24171834f065209fc4d786fb01e21dcc1298e9a851704d41454d8b8df6138c6c5851f22b23fd43b985332322407448f875708e60ba408e83bf1f01362e6f88d8a851743f414588a89b17147c366875698cf1964051901c856b0ad402947f1a09646a215ac2b50a2e52f215ac05305c60ad4633834f02f209fc3f891252356196413482531b164c545414c678df6495c32c862f150604d45ab91d317950ad68a082b50fe32f8c5d08b5701de1aec19542b58df60d3c078834b0ef6127c8a08533028216dc130831104fe0a54052862f021a138ca2d84c107260d6c3fd87fd104a1fc415a91ff18cd0ad615a8b7923ff113421542b581de1aec15a51fdaa163d2e7a58930a3e7112453f51f196ae437487e51ed97c648a45ae51dd950647565358a890ce703bc93e4353a2b211048d5862f224a0cbc28f873109b61bec1a98672a3a743f4a8987ae8f231e443fc4f6baa263daa868c62b21a146be1988135029a46b67e2813f8ffa0d52059c13f0166007a8c4c7450ace4a7a888c31b0c1940b6029893997b246b48c4902d1272413c5408ad5285e16ec5ee83471e4219649fa9111179124e68d6902d231224e48278a80927309fc49c8bdd293e535c83ecbc9026a415ea7d90290c5e0294a804bbd868e3c849e1905692730d1c13f835b0ffe207c49c91af20fa3c7c3769071177946be13f86e5101e2c548c7c2831d6d24e649c8935231d44463ff881f0ff63d0409a91ef092a4442816d1ad23122e7c13f91af26b22a045ee8173069640b41ad817309ba05a427d85450882532405287fd10023f143cf80d300ce3de40738fdb17b546be09a827f173e0cc49ac906f20522f745e480a5128546b68c490b717a9467e1a485b6a327540c94f518fa0ca2c52842cb9f210a2f528c4d13f175d43c63fb90f0a2f33d747754ab5956a3c726fac33f1be945de1a092448ca7195c329514581520e5422391dc8a1b1d14286513fa78a44fa46ec63711b944fe5ea88d313f1402e80593fa95632ac417850dfa4fe46d40b65009840e421a59fc513247d234e4698b3f21091d1e09c85130662225c1ab9009029e032c05e8746a0131ebc7e28f41109654425c1d119188d2cfe4698b3f05ce494c16d8bd910d6203c5c14c77830243825c1c84b1fe23fa45ed4b3f91a60b9c59f913f17ba05c4086872f0a262f64804886b00a60cbc424816d200e02dc8bc8bc8967f234c173913f02e2451489f8c75167e45dc86f8c7721160b6c5c1517782e20c8c9b651458e5e45145ec8bdb21160b6c40751458a262f64804832f05222c5286dc7b120090bd609c90db05e9450e31d85ed0fa544fe540911917b9443e424884b0fea3f14878cff10531437e397872918ed436e0fc907ea10b0f9c5d7429185220c8c1b448d391a627e2808c27f210a48fa469c8d3173d3e660c091a89267540c23048d3a022234c4994b1396262cca49bcf13161d24ce49990b7175d24ce29b893309322a0482883451f322c5430dc287016e028c1a2831921be4fac8da460f8c1e186a499c93721b6197429b86e51502050482883451f32029405b80a312662ccc87d828721e143ee5898b1ca1e31bfc39e95190c9a1954102862326fa504c8eb85710336174c2cd823b080a1a2a86fc3190c4602849b950db950242eea818b1496ab540c58749378a6e42ec5409051068a3e6417180b7014a2d2432e893397ba2f6c49b893316aa2f2422594af1092536431d863910963fc4391851328fa1d34861c6ab0fa542ee292953105d2118285bc513215352f40295095863a38ba469d01102a614dc5d788d3212a2f645ed90a782f2035a84acb591629234e4698b4917ba42945ed48d3a9424254a4f813511a6014a84ac5252a622c52840c0a11efd41fe7e28ff1029e1d34817c097270940461739011205d419632a8711283618a430b920ea05f0b9c5ee902f17b140f616d9322a05f21ac426881f099a4e1c7eb86ed05b6203c38545dd88ca1772808d01117b62f6439190b705b62d52808c3391f422c527fbd2b911453fbe22494d89fc7212ca5b4fa1862e18ac717926d050a081455acab504713e3625e91689f0b10141204f138632081491244979e26125a14cc1392a1214647f48fdb1a922cd414c47039ee23eb43814f7989ba05cc08681309ee714748594f5d9fee0df24cec03f273d266e4ce899a9e8b38ac1598db49e4b389c6ae8df70402387278cc737061d3c5e0eb85a923ad3c5666e826c9e1707ac9854ef18abe171437344a9895243ea776c6c319b935b634685a30d1d359629187330d921d6a51ec6b7147911a623491f699bb193c051931099ab33540e181c119b9335666a81cd1ac9) (ReplayFast.packedGroup 6 0x33741ba921b01450bd630f90d70d461b34361871920be33742208686810b021404dc17305c64144a02408586de001c1a7809b05c60ca457d8b97098a493c4258849200e1fd4339846d05ea02145a642f5898a493c4258ff11f8a21243fa86730a4e197428b846d16ce04e439490171fb637343a68b0b0d521ae4074828705ea182497e8868972f02344258fc5174e04e487e8b5c95f72f8c5f28ba106662aec5ab48d982721fdc9ec907e810b1c8c09c833305e202143b4447d8a0605ba04dc36f0cba001c17188d915f62e5c046884b10663f144248825098a145c84f924b014a2d745e8895301de43f42258fe7029211f427694d90d7a1ab404d8e8f0c7218ec41f4b97811a212c7f88b430d5221243398903120e25bc84f924b014a2d4c225914329b12bee5f182e916ae31cc56b48d997ca47b41748afb04f22e5c07784c50a2e427c92580a518d6112c29d914d11b221541bb8ee70f461764232920901a522ce1a28319050e491c9f58721236a1d3430288b29dcf31945bb867318c53a0e39194ba9b47437481a4ba38a4a187c86b850528a6106a59bc8f9162d22ce1028319033a08e2212c0ef1b450dbe029836f0e8a001c21284850a1a09fc1a7834d152a4a7c74f8ec90452088c11582131afa394477388b31d051e4618e9020884b001c171879117462cdc28b9011152a145c8088333065e02344258fc5021a145c5a680ef21fa43a409984ed02de109405b8b9c97472cdc13f8ba2956304e4397833315612e8e5d08139066647c259bcbe5011a212c7e28b368f230b8c1b780070f2224cc5d1808d10963f148c9851720220cbc19a8f2314d604cc87e51938a2e404419a8a5c974709fc5d14933869e0ba449947918bbe1e42459c09911663e9a5d1ca83248a2d5a59bcba9027243f45af493f866a403a3f6c2e9149d1e465458b5f24522f923c7c745232518ce19a8ba28c633c8c52e45dfaa062c7a1b7c36f00a515260b98f4286df177c1b780070a2e11b413f8ba702722fc429583330e5e54e442883570c6218dc04c87fb0fea1fe43c782f286df177c3c887ed05ee09fc89884db14f204340b9851d1e8615245ce844123ce1fec1ad42f784fe1c8c295851708da04e41999539212221441ab86310c6618dc35486b901321fec3fa87f905ee0dbc90f47ed8bbe1e440038b3704fe145c54a83570ff61ff43fa8fc51fe224fc5d481390e524244a8482f3206a48d43a680e901321fb47d34b3782e62cda2efc0530bbe1e440038bf105c6413c13f8a8916ba491619a80ef174526d628e89b4a46311648834c73927e09e4a1e45df80a61e442ef82e3209e09fc89887230a2e29ac35d889c8f770c6463945df8f22001c171904f151604d45af932d127e554424a87bb0ffa2f1c8f793f517a6177c56f52258a3a08fc20d841908c63d62908c0b728f524fe07792308f23001c912879100a6001c5f1808d10aa20145f88ba704fe532a3c8c0530a2e1e4433982e3242240441998b4c8f23145c2368be50a561c8c13f8ba1127e24ec09c833310a24244a9c835701321aa435c86310c6618dc3fd885b0f2148960298007244a491428b82e317c602344258fc516ba03bc91490fd21d2477484f84ed016e10945e8524782820d14923524b816e427a922c00717e24896912805305c609fc922913123b9491608692450ce6023422a8849213e029405b919516a549165ab834501de1aec99391691a86124c05b88ab22fa18dc5e55243848e3a02912c2e324232f948f6c67316bd2d1e1718328966f0b8ca024b2d8b16179255dc5170d7652e490b447fa4a211fa4b2cb5f16ae10ee85291ec85ab0b7c56e40f185be2b5a003c2d501e210ec4b29243000e06041a7951f05161a8c02742d5a4860b54003c0071576121459b4abba48603bc078843b12ca11dc55d896501e210ec1a78329165a001a55dca7515760cac5494b2d88ee1b940b992691c292596921800701e22cb42b0844112ca04d487e87af1e8220941a38f210c5e1964a328bce966f03c45434b2d92ca490c16ac13521fa1ecc41a87af1e8203bc21d80f124d22fb445482d5092a2f0ca2f91ef179d25960788007165a2a1a47cc31d2421001e921924501e2001c09bd229150d013e29290d1064e1d6a003d24301de043491280f10a2e4914262808d10fe212442588550d461af44128fc5106620143d190fd206a052423e813309da04dc04b837720ce23e44b28b2927aa18ac2f78c19082e0ea413f845508ae001c0698c07009e109a47cc10d20ce0d24839849f1e462d1c13f8b3711f211540698e8f084e013c003524581e22f82921c0f108762d6a918c6bb1a8531fe35d8c7ea44b10ec0789003a4d22d6c8018be095632ac41ab50c79e8252d221dd0c70876478e398874522b34a7c1929276887703c48f18bed218e137458880f1174a1ca409c90c70a2e11b49128dad150e09fc837902906ae2f3c05287fb22b2196422c843aa44b253413f817309ba0d2c0b484fb0a8a1104a6480a5209603e47bc835b00ce4f4440051e3a3c603c428b93d700a6195418c834727d6506c14e8951241e1cf4102830d0266489404b814f1f8a48ae3fe907aa44b0c64102834727d6067c4c4520f8c524b6a596c17316594836229844d1786517c5e7520b8d964cc28ffd3c327c544465d28747150d408e97c937c86a7)) (q (ReplayFast.packedGroup 6 0x152c367810d09c6144ca538b9b08a2098c3d68849109621544128fc5100a053445484ed20ce457c46c8b9d065e455c8088052815b1d14aaf843d026e24f487f80f501f62e8458580e7069e02b402982e922c22b5c193812304f25062056c72f027209fca9c83570c5e18dc3fd87fd17961fd47e282f3029207e404b80ad2432007a21ec34f0dba421209fc8b3010a001c09f8513087a26a45d3443d826e135445587230a2610f44258ff116861a8c46c832f134d10f6439923f21822e6c029843d173923662908925124604342899043208203d407d8b9b236e098c79488a8827f22cc04282e3069e0ca45858ba117c62d5c3978519162e24bc029828711b204fa497c519027209fc5589091235a2cd2459c00711661cdc08690bb07b643fc07a80fb0535245e3668eec9167001c042828b1166245c925851317a2112c29f8855100a0d6c13c8b02922f427c05282e324960d1426a81410a6a0d3c2908965125e54649f5844b21821414196891710920e548ca892b2aca014a4b2d24b0146427c28984d5127e411426986a31686228c81c887321822eea47ac38711e922ce145893d17c6427c92580a3127e0ba456b827906b61ff47f88b430d46523a3a0c27f15ed0a6e0a0834513550a2e4698bd4810b001c1a787410516021414d88b30d9e135455d8ba891670d3c042829b17c902168a0808485171d0414588b312ca13544da8abd97e22aec351832b26ee039c26584d3178d2aee28990452082039c5e38b25206926d63a0828b11662ea24b2c74105162f94459c8b30a2640c485449338d464112459c6fb05c60604917834b0ef624f480f948f120240dc8248c6685170a2c3a0c00711661d0487f810d01ea24cc289952f0e6e0f6c73490ff008a05044d1896520220cbc4d5d519236d268e367873721ad25960a089ab135924ce87f80f5021a39a402283db2a5e05044d189ac8e83001c45989650946427c052810d028214d426a846f12ba2fc44ad89010a421d0448c8bd30982112c499496589462f9217ac46505e924fe07a80fb236924ce1c989178a2614fc42489171095246637e90591e6a456a48bc825084e23e623784ed07ca1b842854741a1661d0479a905928b1237e29094aa9167128c5ee454b8666144c397854b206922ae39185130666443c2a5954321e222aa454c4fb026650da3b4c0f5268d13663158ef285ef134c26c904085eb17641ee429ba1fe1b3c292873121a244b43ad428b800e04de1a7908481ef03dc45a408591a631c2003c2f5026e021414d828b05ee09fc0038769092e3062003c29b0516021400382f704fe04dc5c6849789ba3f0a145c2f505360cd40038137010a125c55d924505164a7c13f92690ace014a443c507040a0c743158f392102489224bc137000e021428b82f50536245c48c835117264a7c2b38b8d04fe535c5be82f505360cd409a9057026d0d4619a8ac9226202f413f8497110d0bde17a8335026a04dc0428be929f640a431780a5015254046034007853604dc17b929f11520d4419282f5066a054c003834f069a3b221a8c2f706a1194e18c8e2f0eda1b6c365865291530a6c09b82f505ee4a7c19a8135010a11dc5f6856723a653ec814862f01521db45e742f785ea3b7414dc08505362a1c09b817309ba02148978bec85370a6c0428a87026e05cc26e82f5010a2e9417b941f00a51fb61998ba48edb0c6c717862b2392126e36d89b4884b401c8a34351810a2fb214dc137010a413c5434137884a0a6c04281370ed22e9214dc351084a021414d813709362d923b4c33301de145c8d69034884b021414d8137000e145c6408b95084a308237ac52526c104de14d83510dea021409b8b5a8deb1bd4042950316351bd614d8085200516de27d905a8a570cd4543449b811a212c7e28849200e1fd428b81390e5e0ccc91a82f305e240d43b38769010217d40ff80e90dea4bea21dc63b0ec90dbe09a813915250a6e17a80850a2e0d44262808d1092212c7e2836f05362a1c09a83350936053c05e944086df0d4417a80850a2e26a45d2429b86a20bd4046884b1fe2021428b834f12a20d142db80a5016e2f3c2258bdf163618dca81838700a62fb414d88b286a302145f042f5800e2fbc042c36f2ac60b8c17a8085000e145c1a8843b0a5647e49148b4c8a570d4419a81350a2e0d3c5ab80ef21fa1ebc7a087f5200e0d345d091e5110e1cbc25080a505e61db40fc862f19b6368a21dc2f5000e0dbc04282e306a210ec49f82f4887710ec1a8833516ae0a2c3518b3688770d4421d833512ca2aec5f1435186a22a548078a8286a31fb41a88a8903720d3c5ac846086a31d148ee42f5810a0dbc00382e305ea145c54a82e917522d7c56f80ef04f2368a17ac35105ea46245f242f586a20b8c17a8135098a2d7c45486a311f22c7a17ac35105c61cdc53b80ef11be0bd21a8c2e32ac62f941a88abd0ce629da1a8cbf117ca19cc4b2408586de001c04282e305d224cc1a884c50a5602348938855100a0d6c13c8acc8a572d7c07791570a56112c5e9452b898a145c29d905f229a212c35183771f8a2e8a1a8c93305d20b8c2428be51616145c1a880ef15ae09e46d18ba086a314ac28b846d069e2b145b1827902721cbc1a888510ff6118404b87f50ff2188414382f307ca14940fc8c0f08352c2e1998ba095f7) (q (ReplayFast.packedGroup 6 0xecc269837f2082118c07a93bd1f160fc4044841487670d3c19481030a361344297846f0e0a2e6c2dc8edb0dd2476c2f08f97022a49521c4c1030e0a554c1c4851b19461b7c1a3813713110e2609181030e0a554c9658f9707124ef44c4436f8a36134422293f686a31c2433687488207040c2b54155869613b2081c10309a23f0c0aa808506a22fbc5d280530fda1cbc13f8fbb17d218dc5438549179d0d4608184d11f8602149628fd506de36b40298bcf20de2a1a0aac10306a213447e183b30e6e11bc04289b5209e05544a6895100a62a1c2a594d7179d0ece1a887370206134479f8655068e4f5c79086590ca20ecc3da455b8632491a1a8c3510e9a040a1a8c085150e02145f6894b129e0d445f7894d0206554c28d84d108de14bc7e189b500a6483413f855b174a1cf42a58779179d1aae3558d0e8ef302a428c813520f61fec3fe945d23423f1447c889d0d4622a23a6c51b18191d1e39e83471b763ea418545cf8a3204d419a8fdf0e461a8c7cb80e71f69156e198942916790d4628c8350820702145f0800711a6040c0428ba50e8e156c2e790730a2602144d48bee8e8f02145f6874709ae001c4558abc8e8f1d342ad85cf093e02143a384d70a26021482284d30d46405c451903910e6430462e474d8ab6127c289808501ce40d47e2884b0a7e112c5e7461f8c3e1c0e23286eb2a59156e0818085222114ae2658bc286a705ac955823a820702142ad83530a5615ac26b85cf02062a1c4a6895122fe2f3c21e864f0c8e486407388b51efd0d4e0428be10a260d4c5ad894b129e156c2e7865d213e492c0528bcf089614fc424884b163653647f895030c7218ec5f68fb9218625ba375c3f109a60dfc23280f51f150d4e2ad80850ad61b741a986eb17c1156e0428bef27ae173a1a9c3530ab6126484f876309ae04346458085276602c44a680aa8ab7040c00388d286a7040c2ad83530e060c641a28ec88e0702145a543539e260d241a9456b810a001c5ec455b8206322c2e78085000e0cbc2ad8c75136626c45a580fd09ae11bc0a0810d09320a1c1c38205249626b49f9829d006e1de43818f148ab73c4c19783538b9e050439e951906a62c4c58e40f78ab615ac57d40ab815603dc8da4747a0e62fb214bc029052d1bae0428a87214a2fb236bc34b2669173e02981030a2652f2276c6eb25190ece042894c82ab02145f74103810a2f8204dc6fb0b9e1b5c36290151f31021604d95630136055404284ed00a6040c1d9827f0e8e535c26d863301ce43fc9628bd08e8f3fec5f843b38a36252437d83bb03023cec4c595250ee6255480f410389b6040c13f9131258a2f4c1d986a30e8e0ba456f47478152113428c93f5113a46843fd43b38152113428c827f226204d47cb8e352082039c1bb8bc7029a0e543d787b30f6e3d048d09513103222948f7874d092a0eca081c519026a146c4a486fb135e0604a9287731e560cbc351827f20de52fca0181031e7a10bc5a48b9c8a973ce47bf8f7289db014c2768ffb151113b62768a8b0a321c8ca9286a3113913b628d89490df6060479d898b0ee624bca9241558136055404280071502014c276949f04fe04d4837907d17b913b628f852f0e622d249b589351b1513561928ec882ab02140038a8102aa2f6c76e8bdc82ab2a040aa86fb026a0b8c0c0877300a619648378bc882ab0cbc1988a85173d026e04281550136152c87f80e709da205436e83bb0e8e21444ad84d490a30eec5af48158dba0eec53588d509ab1b7473486cf05d23db41b884d521aa148c83090ff069e187c09190ad1cca141428487372a460d3454a86759c32378c1578e048a97055404d8085000e2f542898a812242527c40a912117b9026e0428155000e026c27686750a951d1e19a843c8ceb43fc07380531e363f144258b3e8a970eec87f80e70cea2a2c2a58a788ceb1b3c84a8a5c89db0eec87f80e715064f1c5f281351db250c21ddce6921fe1b3c26a846f0a661bec8d591730e3e0ba408c83bb1f010a2e17c903681370a2c5ea8513150204d4a4f8053112e026a145c34f169242120aac085000e0b8c145867509da0d3c0bc8ab10a26138c469874702aa2b645f84155a14a256c4ae8ba90a4205544288bd311da116c90c91071efe12f49b248518a264304424884b28ce3f147f891b90e951b4e3518f5e82ab18bc327815517a519d62768be315622592276ca831502144c2718ab111ae2a2446a8a8b115629e433a8849109620947e28ff11f721a8c8229041103a22a40738a7d06ee191c0a6814908a229fc276915f01760ed233ac873218229f453f85d906fe3d9a145d0b7010a1b4c4d382e303021bec2998085000e0a2c369813508de138c1a7817917c61464029893d04fe148457b877b24ae0cbc1948ba1297e26441ab885120de37e48d781031002025c05f8b1717960a0c07384c102624d9443e867521392bde4a081350c5e407c32c90451796039c7b546d3a16e2a0a2e7c4d50da6173c38f4ad599ba4002564c20520452aee1718ab18c9a3e624dac0fb116926ae183926b0619269e5f189659dba2f92497c8d5203d23d699888b398ce495a21ecf1b1f6e3f1424a8fe281370ba49fa8ad4810b0214242809b010904fe0b98ffe826f062447a40ad868a02dc7c68438810b001c04288b3027e02b409b90ff01ce) (ReplayFast.packedGroup 6 0xd6424c831b0e6e132484a862b0d4623f48fb8895100a508419793eb14fa147c231836e88ff0a541c4804f028e0d6408186f1000e1d141d49071103e4a7c1ec8a7f212a18ac24d4389828e0d64053849705822a421b7c4c91c2618ac35191f7111620cc23d83770826105c1f880a11f15029e053805286b31214003430d8b7221e20a3c147052a478c0034295800e12140998a6a828f001c0a38745092e2ea494f8295000e0c940298a8b04fe040c04281731bf20a0c80d85e91c2216ec2dc8af0852b040c003804f052a145c26484dd0a3e04cc53b838920f605cc3fe87ff0a8a3f1440c8441206a039c2318f431ef22e445bb919716fd0a562428ab2828f001c0998737028e0d1c3bb865901460a5418d93eb17790a568278a6a831f0c74a7e93eb0c29051e8278a8a814f001c2b38e3f000f001c0c78edd009e2f6c4a9813316ba255c053827905a9029e19a813502064d6c52a8a5906b2041408386a70d6a1fec3fe90070ed64d547e291630b3a029c0a3872d0f09063e0c78a89000e063c82782c1174d063e003818f009e2524540418f800e013c827818e833f1324358847e831f25241608b9e831b09ec3f94007800e09fc076c49700a5001e00384ef031a03b409a940720520294054894317a1063600384ef052a03b40c6813305be2d720c6c13502062b749eb908f00a604cc5ae895512b2195428b84c90fe641ec35187fd0ffe4cc47e2881f029e1c3c04b929f0dda483c1028319033e23d2076cbf1000f13bc14a84dd06de001c13f8b10800f001c2948103099204d43588fd301da13742968133009e02144908b4d0d5e2b347e18053161a065c141818f1d6e06342318b9b22ce1e3a0c7c44d08a62e74a2f8b9a831b3a9c74d8e3d0586063465a8e92800f040c3588133009e021400382df0dca463c57e40078a3a040c35893d700a61fcc1a3873d026a14b4099808515822afc18c800708b2118c74d8ad30eee17a456880a904aa063a003c1030d621fcc4738517068e1cf41028319061a141c41a800686df0a542778529175204cc1b7827916be0b7c56f46af82061ac4357800686df0a5408186b102662d7c24b80530fe62b7c3dd8b1e800f040c26486b11fa603b428b846d06b60dbc3fd87fd0de61bbc4198ff108f6001c6e6857f107d1abe2df854ba81e0d6a294c1030d62145c10694030d5e226c05e90c689df152c2778fd5151113be2a58295106e13747e191d309de040c35885170992235c53c88d50a3a04e410686af1146025c52e883908f60ddc2948a7f08b240fa294c6b109920834451883908f60ddc848832f0a3a14a441083e5083618a4276483b8dca0ca47714837852a152c27793d723a64f5c08186b1026629ac46b88d500a61fcc527906514b920d635885b908a620dc1bb84130c0a21ea277c1030d62013c04284ee8fe743649ef460f8c1e104a2a5cbf1052a013c08180850d622a2c277c1731c56385c16686e486df43643854295810a013c2a54133809e0214099889d0a9504ce081804f010a04cc32e893920f6502c87341338a3a040c027808509ba152c264851701de1adc873926f0fe64a5c41d8835026613bc14a88051142428494f892b1f860dbc39b831d128a0c2a495c4dd125605cc827941f183524ae7e18ab68a9713741d9cfc320590e262428a70809f013c1d9892a86df3034548404f9e3e152c495836f125a1cc4268810312ca04d436e907b07121fec3ff8f41103e0d3c962804f0d463f2c8bd91ef180524b678f895112c924ae78f896507121d3453e48798c6e19dc43c8825200e45aa2a5c92b0766152a495c98b06de0e2478f8bc7125a24aca9e478f8b723aba2a5c98b0f1e152a4c5c05323120dba4b2c4d1162125461c48bc68f1f1e3c1b7438988a60e2236fc6df14e91afe01886be929f1554778494b8aea32da1b2c36306c91896292862492932c8408141f18b1607c249aca5f020512b69ac810286e712cc25642c1a136040a07bc37301ed0a2e160828a925f1cf467d42c5858a383247cc02519e123de37c8bcc91db0b1c9c548b5844e4092455c57b299922769f88102912f438c0814873a27e285a428c4d7136919164358102810b1c1404246418c8a190432580a30ae120568d586410c8a534c0518fc68fdb05c49c847b7a7d648ea3d9c5551da11836398860c8ef312e48354761837239ca35fc5830d7d001e3b0800683e31a140f846df8e0a29ba31fd213020518ce6718d570182334a1b7c36f2541173e34c838485af134c16b90408ad73cd498894148a930a1c9be451b883e18fa1b7c36f09a23f0a22ec0bd19d90ece19a81032a760d542e7942a86df014c1b783b30a363cac220854917e2535c5e8845d026a09fc081856b066a18cc1ab90990b9f039c3ff84951f2e207ca27456b871231921d9c36f02e63cac22084d10a964b1478f83b28a973cac2208f1f071229f21d9c5cf0a36134429783890ef2317a1c4c1030a361344867436f8712040c13f8549026a0d6c3fd87ff1e820dbc5e8945f0cb248c45e2839307650dbe40f836f23de2f14957917a8a9305cc54443b38a3613442dc845311ed0e261c4942924550e261c481030e0a554c28d83b3194603f436f92cb06ee134c13f86a302062e6c2dc845323861ffc1ab832f124613b21d9c3890302040c38295530a361344297846f136a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1914426881f099a0d140a087372a32540c08186f115fa45d48fb80a716290b069258645109a207c08184cd0582492c051909f02061bc45ae895522ea47dc5ed86a309ae24fc82242c18c8a212c7f88849200e040ca3e86b322da25bc35285ed1206241c5a991850c761f4a07cc04f01f2001c1608ba081f3492c051810d20a60d140a0800705aa126458b893d2a064fcc1c389ad17c603e40038949025a0af48218bd485ab427c92580a302061bc40038b17127a2d5ca81917517c62f54591893f099e134c5df40a78d460d62027c04f014d03c622a8dce809f03c40279073216d013e02780f106ee0ed4233842d05a90ed623382df15990dde1a581810c8a212c419800702060d3c1da90e7210a135c1bb43b596ba10b45a643778c8a2154402884d103e212c7e281030a26133483d80530c9a1dec376870b20f21a8c5d38f5f206903c60278b1f01e21914425883302060ddc1da90e716be0c947e28513175248d4233809715be0a0c0cb83d0876b0f9c608437781e2191442a880510963f1428984d70a460d6c13f8ba900a640d491a862101ce025c063848728da134c1bb8bd3076a2f1a177c8a905de410a078c10308c203c424883e7212e2fc2248d485184503c623086a31bde03c2230c10317522cac5f840f1869e191442a880510963f142898329280a0d6c0948d33018e48d45d4404f810a0d3c078804f2a0641cc2308491205a0b7c322884b1066040c8738afc89230d140a0873d2a32492c05186d6809f2ccc0278f1321f5013e59990fb069e2ccc37f81410e8e357c1a2873d2a32492c04280a30c8a2154402835b04ee09fc027805281e3177c0784359a496028c84f84d70a4624fc82140f1868a03c41ac8189070e23fa1acc0f101562c7c078864510963fc408185130632491c3908bf1244e2f72055d24b0146126484f80b109ae02aa078c35912b603c21accbf116be19cc5ee40f1a13e029492580a30c8a212c7f88849104a040c0868535010a11bc26b893f208a4e8c2608bd317e22d7c1c9844b252a109a053c0a701e2126a099c4fb26c903c6099835920e61cc400384910206001c3ff881f162e014c1928e130d464f7c078435982660d64003849185be1eaa1acc1330ffa3fc4277800702062f8c28c820d202e0d645ea42cb8c4651a2099c007162e0d2c24f84d520f604cc83d8053010a040c003836f06b609dc0c080a30c9a1dec16586ed0e021bfc30884ad17c62d5caab86b317aa124419544ad8dda09dc003810316c6305c8ba84ad111641e426785dd1809135608180070696021426a907309de04e428b8007093e028c49e86d68a2f40b49378b5689df001c5d044d583021dd400386ed0dfe2f8c3ff881f0ffa3fc408180070a3248b425690a316ad12b628c8ff11f8a001c081808516c6302c85090e90923039ca6a43598d4637ba027c4ad009d029e0038359014e0d6c83d82770936014c1a281410e7a546408180072496028c042834f0c9a44a424892570e8e1bb437f8d5f095a2c148ba94d5167112b632692570dfe44a432a8611093a1b942b585d303361a2c2cd840527f1127637f94d486b30d6424dc00717c9029e053800717ca0d667898b16814f1ffc40f909f2496001c0818085014e0d6458b834502821cf4a8c924b0146427c0869053069e540c599874709561bb437f84ed1bfe357c12a826706de066c46d85b50bae476c2c5870f091631821b7c34f05d50d6608180070ffe207c3fe8b45171631f4926950322ea41c46418c7106de318a053c103000e02941a28141014e44a43fd88250ffa001c5ab835917c512461a2804f162d029e3ff881f0ffa3fc45a28b8b18d2540c1438c830d66029c3a492330e1111fe29092c0885b19144258fc50a2640d407381031fe2001c1a7820d165610b4842446784f224d2216c6a32125104e6f582af1c150e2628c90a286df040c35992b31a850d66003893d12823fc4419810321ce1acc94a8bd51a86039c32384d3179613c45df42958c6e3fba0c7c3bf0bc1051e35193de826741cc02940a78ff61ff43ff88251fe2207c94a842d0922127483c404f8caa19341438ac8800f029c14a804f000e1d140a38103253e09fc2568335285e1d8c0a9834f069a2b341418e9e809f04cc0538295009e001c0a3810329ae50bc32e80851272132428b8745253e147c31590950d46063c22c83ed0eda104c31783770f8620c20c7c71115a504ce0038745014e051c0818295010a013c94f942f29ae04cc484890516a62b041418205063a147c3158887156a3c62053c147000e063c2b08731052a029c09a8745026611648ac81531476473214ac0070ac2119c029418f831e029c0038745253e0d3c0a38153069a4bd426a8006831f04cc5af40a7800e063c18d87370e8a4a7c053920b20561b6c1a3813718ce1dda053c1470206029c09a818f0cba021402789390a2e001c24c84dd12b6257418d827f0992197439b90950ca618ac3518bd30e2202a456f85bb0f3a444c89d8bc7065e0ddc23187b71661063e0998b5f000e04cc48289090a3e1d144c483470caa15640c7929e828f04cc0a38359052a0dbc16f8295028e0d641c482c114a10e260a383590712040c32e8085009e24e426482950ec62a54876810286df0b045364295800e38fc23f8295000e0e2432e8085009e24e428b8103028e) (ReplayFast.packedGroup 6 0x38546428b4b062a0cac61043d18b724712177c2ef000e02141e89563084a2eda1e8c085000e2edc1e88425826a001c02984dd07b24b145d643e78d762f0487e43d9885218dc8f788f1094220ac457917c87a3001c0428bb5026a14b400382990a321c8c3598b231686125424784cf11362eac7a087f923de117a1dbc62f0a910ed61f6952c86ef09f4029435186ce385a177c007169d040e08182e706ed040e081835106ee0bbc5414389840a0ce44d586c921290bbe1c4913f02e22f8458b8be5249a132419f9263016e0a441729175158a2de41778b84871305c4086852326ca135c29a893d27660e1e19f90de86ef040c1a8814686df295c9ff4359a4de44fa1a8d265090a04da1a3c5b9099e114c37888dd07b20e54186881901820eda177c5bb04fa3472160c00717310a360038bb2833f050c7c9410382062c5c0818b1d000e2c3c99592c702ee13eca3a839714b629a47418a628207040c0a382e7028e2a0c1cb84fb027a24f43f6913f17ca2f8c5ab851901de067c5f04147800e2ec2081c14702060b9c6fa8a6b15122a1c53c8389114620e4873932b227d05a68478d2a827f1aec35b8c848207051c09b8173051a021414c813f02060cbc0b484fb1e75040e0038b4f000e2e640818bae853b001c4934299800e2eda146c0070e9a2dac41d4147828e0a1419c831504f705dc1b44147a09e04de0038a7a8207485c4728493084a226a07cc6b3014d03c6a708d32814f14648464085800e2ee2027c73122564adc25587010dfe5532010c1bb1c99001e05382df0206013c00384cd051a013c0108467149d001e0428b0d014e0b7c0818021000e0d3c0bc813701ae013c32280f9010a029c42a8805159a248c4928ba722160c94398832f0c1a03c402941378042021453c40f980420214027864510aa201454a8354810b029c16f808501f2013c029935f1269021614c82c1066a013c32280f9065e029c426881f0a26040c18c838727e604dc029829d010a3c8c283814705de09ec47442ef8caa1cdc102861505dd09ee89193df0dda1a8c45986271e39051e2db814715bd021607c804f0582029c0298299065e4fcc19a827b16661bb4053804f0c8a213440f8103099a0214387870b211e0c6e35186b1194640b213dc27b15bd0b0616080f906364d7c49a804e8637008453242c181f20a64053804f0c8a213440f81030a260084042832f070e0a7418c93eb09321334160873d16663c8425584bb0dda1964633870f014616d42f587b707020f7a160c053149e366454540f986360a641608335163e43cc02786450582215440281030042001c07c835a85830b0418dc0a70042001c1a7831902f2385a160c02114b90a6644b804e84f709ec49a42898b6e3c8a053c04f020613341448299014e0b041468b4c8583013c3228855100a0084003834f112e22749f6832f152a421449189252669029e027864510920a244258ff11f8a1fd401082c1169a28ec0538b5c85830a24027864505322154402884d103e212c7f88103099a008444b835b065e2a54a03818120f20d1c376918b00a50a66144804f0c8a2154402884b1066040c010808506aa0cbc54a8a3b25e606048738299225240b4291936b11aa4cd214cc04f0c8a212c7f88021020629e4a448a888513013c3228855100a0b0487c804f216e0c6c02782c10c7e039c3228299109a207c08184cd21e60a244ae895b16be225c44e832f293e135c2448da10d461b248bd8cdd22aa029413981b515a90d1e35983508637013c160863f01ce1914426881f02061334042831b16661bb4385849d101d0c6e0818021000e0d3c8538bf08583013c3228855100a213440f884b10663f140818513099a00841aa832f058247dc53586a321ce2c8c5408a8909ae22a431842c18206013c3228855100a00841aa832f109620cc04282c106362a2c53588d711aa439c99a902c86370b0401090f315150b06027864502060084426881f10963f1428984cd010a0d3c5458b3309561bb437f870b0d461b7c45487471abe4112082c6ed20f103e61a781791fb9013e02780f902060cd409a86f1000e3ff41aa935d28621fbc273872d0e561fec3fe8495020a041c3e193551f8a47840a785770b3a00a403f893b13290a66042836e82933a541568e40814f040c1068298809f029c0278021000e0d3c0bc8007284a2c5a027c2c1000e00841a781790206013c07c8be516ae2e8444e908509ae148c1988135000e040c1aa87ef0ff61ff43ff86a31e823f14821815901ce05249ea9041017e014c9fb8bbe85830b040538499000e126c4a08b1706360d1c9f5920b0caa506ca0886151f2646c2177d1ff23610b5623c902c8583029c00380f917ca0d1c5ab8941127a227499a8bd481f3001c0108a82814f040c0038021069e05e4027c8c91505008602780f900420b7c0534021858219140818021109a207c4258fc50a26454426686f1021a001c1a78b4d124a248c44b917523ee0cbc84286a309ae148c17742c18c8a040c010884b1fe2144c8a88007069e2e9c391947d20ea489c351832f210a135c46c40a788ce040c010851322a22b32010c0a700420b7c2338abe8043029c24c82ab2496028c1a281410c8a212480381030a264544378810d0632156c10281370e4226b43b28021033a119c7408e4d1f2a4c12053c1030582)) (q (ReplayFast.packedGroup 6 0x367c6998567017635e22b3c04b00fe091c6cf840b01863b5210bc07f1dc2012c11682171af23a0429485f50a372abc31843e391860ae42b38dd0832701442c085ed25ba1f440c98ecb07c610143308ed48327202c2d0817b06da00cc1be8823032611dc35686910556406477143e3880a091c28d8ed480ff3b8476f804b00fe3b6c4a5886910da10747a885cf07c634cc31f8e811f3e4bac6cf80811af208948f4463f83ca551c10885970b323b8c7658f75118637421f1c5cf1dc2252c437879910da3d4443487cf29863b2c31f83e31ce118fe02581d104863d3474082251af20204011809c8b9f3b844a58869083a1f3c0258e4d0b9e3a047cf8d9f049a39c40df85508c6300ac7c445cf929621b43e48e4d11f234cc43487cf0096173c73881bf2a164ba46bc8d9f042a47a203fcedf1dc2012c03f89130b1a079c6bc86311a665384aa38e8101024bac3ef8799013a00a40168dd11d960b646f78e2c8c63012c4898d791dc2008c31881e70b1a17b412182111ce2069429c8f4d02fa16840218ecb1ba20db42bf82d105723b8c2b3cebd083f3dd4349921480ff3b7c770804b1c9a159c699841f1af200ac03f8631aa363a02308cfbd013901fe726804b1dc23b7c2b38d33083e35e401581f3048e367c03f80bf013a3b543cb8685274e1f2438c81251dc6201c6e8441f83e639342c085ed198a331c20f8e810c22367c7cf87e10f1604bca7a86091daa19742cd93a70e2e3d22308c58100aa4d042cd83a9079e3b5476594f5006620341bc441f9c9a16042f68215048e090c6cf8e710b42184476a866129ea107c42088688c2307cc34293a705ce4b422b3ce4d0b023b8402586311af218442b346318b023b84025863f1d0218c4012c0250b0209340ed8d9f1f3e1f743f087c91ea21e2c0ca94f512620aac76a8745080a3b2c1be83790d760ea4a638ee28c7f16042e786319ce218460de8f908b9f090c025442d810210b404e41ad9dbe3b6c20281ad0aea3a6c33685cf1ce2070c2cf86111d02086c0f48abe8b9f015c0ea8cba835b3b2c76f8edb1d363b842e78e710386252c0d688688b9f00e476f805703aa01ec1d48575129621b47a881250b9d189e02a807a8ab70f542ad404ba03a012a30ace810c2317c491c87d48c1b06ec2c094f510d221b43e787c925ba000445e40059c9a00cc76f8e9b0b02078473881bb117a1f143e687cf083a1e2ca7b8ee10c1a3a047d3800525c5183613092e71b3d078602b81e10b35012e0258d331d3601b41d6c40b0655012e6998e9b06563a6c699804b00db033476a404b9dbe012c6998e9b080a3b2c2bf806d1e163b6c33681cd26962194a61406d880a3b2c2bf804b1a663a6c10d8e810be201b476d866d1eee530a036c04b1d3634cc0d58ee1080a3b2c69980270afe3a6c0608d9f04ce39c402681c1075a0ea41bc88130f2601b21d6c04b0b4619fc2c681eb0bc906ae2028ecb0afe53dc434886d0f9e10747a8941d298639c476d81d72616086c7408ebb1e2e367a025cd331d36012c1958e9b1c9a071c20584111daa3b2c1d688ce80973a6c76f8e4d0b0234cc01281c7117a1f343c594f71dc21f1420e87cf0356367c0258ebb0c1a3a020d5ce4d1d3634cc0e38025117a1f143e782671ce201340d5460d84b606ac73841ad8f9e06b2300c74503ce2694a8a85e3034a3d341d482ab0e0a1b440218ecb1dc61b046e845eb83223b2a2efc0bb1b3d156e33f855a8bbb099c6cf4003a5d6000c68645d78e2e047c260451b8a36367a2e9c11f25d9173e1bc80311ba116de08f807b07a64eda2cdc035195915de1278ee08ad7164c1138d248ad3031c69945679ce2158605d824d1b3d0eae1d583788ab7168c0f68f0c8a8b09546cf4529810201fc294452d8182367a294d2431b3d145e0648ed489df093473844d582524222263c71700c112b61308d9e89570f8c699449b8e82312413e8ae6892b27cc2b489f089232fa451a40f1838606ec0e08edb01e2393213dc34104f5123e1278e70890b50fc5028337143d119e35d8ee288c3119c2308c1d18a5117e22f8c5888cf2a7c55c83331521118619a833717f5117e19b833517fd10b67ad92ea885319b42ba910c876b18043a143b3a2922ed21c4cb1b26de29721c3cbf717fa1ac45ff415b838238da0a5c007159d04fe06f81508207214438140f9a6ca0e1a042c13f05ce021458b813f01f244fc042810328722f8207cc13f010a040c0a593a101f20c8c1b040f997c24e845f28b5701f22f8a0a5c13f020602140a5815a86c30d84764415b97ca0c5409a8be116ae0ce41029299060e051c0738be30a321c8c7f5414789ae051a0a5c737062a0e220a3c5cf208504fe0a38085820604fc9328745253e0214003815b169e3fd428f8135000e0ecc7fd8b99175e4c7c0a543b3800e1cdc18e875b0d9e2ebc077879082b7001c5a784dd010a056c1d98135000e49bc5da415b89ba001c5ac88e11f86014c0ad83e70852001c3158bab175a118c1da4429899e16e48998b9887cf001c5da42ef800e2eaa09fc10305de04fc173817702064cac89f83e7163a51d4263921715f90f9e0bb86e5227e04d41f38b5d24de2fb21f3c13507ce2d6c92086f11fc2385418a8b4c884b34cc195c0c71af104fe5af810305de0b9c08182ef02ee040c09a932b227e1b94077813f24de) (ReplayFast.packedGroup 6 0xea49a041bd9d362afc32e800b000e1a3477083d5261e367c313934100720902097c65d034a3b8433f806c823f3a6c76f81bb038203c47268d3305560b3c15c858d122a374475e8ee301b215f408f8d6d1b8e3b2c23c87a8823f331c66283d50bce04bc08f925480a300e49c14033842e06f40198d791ce23b7c13b8051157e08441b38e810be20a14699800b000e2ba45738b3f08aa215476a87a306fa034c2c88eda86cf0a1400582930422026405d8e811b3e263412a8ee080a339c40de80331af23b7c7268abf047e542c3e287cf048e0d9c0288d9e86cf092496e8ee0842f06f41438abe837b3b7c73880331af212d41e58217037a07147268edb0b1a1c649d58ee31ba2385c1b3829305c608447b68e8113423b2a25ac3cb1ce2085c6638cc5037a07147268edb0bc6169c2d2950d1c2d0f2e0198d791ce2085c0e28edb0d0a145a1bec0390ab60f54235807b0c4e4e021afc4f9110909d637d8e572351064e27c9186811713ec8df407f821a05ba019c52900663b7c1248ee11ce2022c10a83cb2446010401a82470ac239347658d331b3e25dc0de81931db500ce2948edf1d0212d41428e7100fe393401991e9157e06f4699407f9ce23b7c4898f4d1db63b2c4bb807f06fa34ca019ce711c9a2afc0df835f1db600cc13a45618eb24c242b08abe896b39c4005809704ee0a4c1128e4d096a06f410b44b5800e2ba4573851308aa4cfc3d684b5005e1f1445e45619c9a39c46638cc5037a06fc6998edb023e487438c812f28ad15462fe85ab0ede196a2a2c3fd1f1d14e686d90050a4a156468485050c1d14a61a8851b850e002c0038b0e89db16347b744c78b3e15ec2e092891e5912be45384af037e071468544af9c9234c40de8e6e891f11bc520441f8e6648743a743ff84be13b21f1c0c31b29046e095811b0981094e15c86a083cb094c0f243b188ae17821d5c55f2a690db629a8bea858b452c0b74253819a031c6ba421d8b4616342f34023804634bc0628cea841f0b4431e41e7896214043b941e599b2032c69e41db80f6138c7a441af883a15420d2cf65283906862d4871d098d03ae02b80350b6d012e0258d0b039a3922025c1c9038e34c2000c04b10d221b43e787c9032222f4736800125b902762c08fab1051012e2c094f6804703340608d9c8017012c00580230cfa17dc075856b044e164c699862d034a3b6c04e81c5091d0276025802301d615ac69981a11af2083c025800b004603ac113856b1a6619f42c985f70c5a069476d824f013a39c20d2c5a30c0106862b58d330822244c4888ecb1db60744a618e711012167c8d940eb8016012c011867d198a331c72680eb03720684699824f1ce206fc76d8587095e3e047d183d70bad068672681bd091d03ae72680230016012c0d08d33034a03ac74081af1af200ac31887970f9234340c8857b1d963b6c0f983cf1f0106be1278e711c9a0ffc11682551b3e079476d859f03b653740d741e58bee19f42c385a303e6323448e84af24a610e432d41a58046002c025840308163b2c6bc82491d0218c492d81908343002c02581a11daa030c2a241a19c9a008c201840b1d9635e42c280eb1d0218c492d900c82ff18247a98f888047085c0118edb0096002c76f807f1af2177c0258255001501fe2ba82491d0205fc2f8807f1c9a00fc11281a503724c240d08f4d1dc63b2c1b6824f1ce2167c1f141a580fe39341248e810be20694699824f1ce2167c11281e51e9a3b2c6618ee3049e39c41248e8123d2094c6cf8083035e1f443ed880b04063dd41768309058a37420d2c24f1ce206941d88ed4834b101404ec9771d9501fe1278e71037e093c738859f04923a042f88f7b0a89008e76f800b00961a042d1807f1ce200cc6bc81a5134a0274025800b04923a0404080230c210696025800b00fe39c40198d791dbe3934075951d1d0103ae025824900150276699855b079e105a019c5a30d023b7c4898e4d04923a042f881a5037206f469982551b3e014404188670fba00cc04e8eca806700cc07541a5922639341248e810b461a0412a8d9f096a1f1441481911a663b2c0f9809d879e2cb203fc00b049e012a005c04b1dc201fc04e856b1a66002c76d81a51ce207140f38d7912ee3b2c107c4030a2d079e2ce8d330816104476a8ecb269619942bc886329850696025807f013a15ac69981d1122215846bc400b809601fc04e8593044e3b840f38539034a3d340218ecb1ba20db40058e8102fe17d41078e710b4222d415c8ee31d7a160c20f420f813a01fc02582270b26079c8f5400b813a01fc02582270b26079c0d2800b0d06087410785250e6e22d43ad41db8af6102c2088ed51d9600cc1d5417b995e34ca04ece4d02f63b6c04e8e8100fe076c10bd01d1a65076e47c87cb0f32204431894c31d9610446bc417b9c9a085c03f8ee100961a0c04e8e810bea05ec0dc81db1ce206f4699837d1af214a428d437d852647a41af827483b701fc2c3804b0d063b84126906d1b3e0ea47cf87dd0fbe3d443cc86311af2104476580330b0a0de20bdce811dc22afc0f981db1a6639c460a92f11af21f4420887c70bd50276025807f1c9a091c6cf8567048639c402894f31af214a4015809d0f2e03ac7658403017e3b52075cf510f9205ec1b6858506fa1e040ca80eb024a37422b3c04b048e))) (q (q (ReplayFast.packedGroup 6 0x1c62a44ad98a2001c52344ab9546001c4e542cd859a247a248cda7017a3ada23dca95260111e629b808488bf2114042415d97fe30bc61d845f0e5e04ec054863711ba12840ae43ff8f420352179c72f05e503ce079934687c7535c51943dd84fe001c2488a088237001c4f394d713dd0166090852f08de5354965855f0dfe016408d430d939a270418689be87af05f45da43cb800e27c21e1ca97000e26fa18dc70506350eb609a8a8c86fb37a470482b31bbd0de66fd8d59018e33fa1b3c65f1a0d0cae397944c85ab3fc408b42cf8b762b3a149d27f1cbd093e587831917f508b6029817d000e09fc1ad87fb0ffa1ffc7f8881f0062096435987490e1216d42dc865f051a3fcc127822c851b001c4fa4259800e278a018c35b0ffe207c3fe8ff11066001c28a84c90d624fa408b922d08f61d2438487270e4a1bcc018857f117e16e441f424f88c60f72116c9c32a2628aa10ec22d000e13744f8800720f61ff43ff8ff1103e2064106821d13f2114c2dc80fd238908b60038a0f139209fc09d8331205241bc0528943146108764fa82d713f104be003812e842f04ec83741e5903e16e422993f7147a1c220f0c44d291907660038a49148a426c50641d7889a404a0eac00713f1074606b81c1800e26e20dec33526c506b60038a028357001c4ee41a5818a032c66840c98192352a0bec00713fd05ee0038a00825f0cd44dc41178a2a489a036c007139d0006088806d025e0a4c0bd8ee100da000408b82471d0234cc11682271af2393460a84ee82f701b412a81179a66367c08b8000825f01b4088812e822f030c05d8d7908163b52088c35100db34cc74d806d075a0002070cc4f000e2912041c6590146061c1ff403b81c20a82002c03b000a020a078c039034d027608894e8807700ec6a640839b2a02fc74b403b9ad203146ba4025801a0a82005c3cf007617944cb81170f65001606580bd1b39000e0f28d231ad2032474b40018002000c12d8edf0002000c1218e9b1dc2198c02982431d361a2412c8caf0049000e76f8001000600140058e9b0cde19b43318ed51db63b842ad8267004b14b4699400b800a000c7408edf000215dc32e85f10cbe198476d8ed50b52093448989a51b3e35e41d483c701063b2c0ff87d91a3100160018edf000239340028e9b047219b476d81df157e071c0bd400586a2002c0038b0f047e00042bb8e811dbe393400180010cbe198476d8ed503c200946994003800203c40e980f103723b7c74085f10016001c0008e4d0b02027474d8003000a3b82001c2810fce1f8c3e4841d000500160ee8d33000a177204ec1b903b2027469940f180a603c474d817d1d0200040d5823d034a099c6cf80c501823b54699867f035906ae76f85f11e9a3b2c2bf81ab04ce367c7a38eba83573d347658edf0d124c2c3bf8d7882fb000472680f11d3608e455f81c7039205f2078c35101e1047e1428abe81e3000408f80f103a2075c0ea8d33000a367c133800b000e1a245d9411f8002047c74d8cc7198a385c094811d025a34cc7d680c123ae367a0d2cee1047a3a6c76f8cc7198a1a3407581ab1a6505f60bd8eda823f146c146800a81e3002c0038001161e08e4127800b000e3a047268b0f04723b8476f85811dbe17c4000824d1b3e3d1c7cf404b8d2a4d9a013c04b1c76348c0e58e988047008c0788d22800300041728026800339c476f80270372000476d859f023e3a6c336800b000e3d52097c00b000e4f32002c0c11d3500060058007004e047c74d80011af22c3c12081ed0ad1000608f8e9b1dbe009c00086630cde3b8476a81eb080a3b2c74d800b000e2c3c11c82611b3e03040028d32800339c400081ed1a66013474d800b000e06e47b1828080033b7c7388e9b025e367c005800703723934587823904c23b84000860d080a3b52097c1b90016001c14087e70fca1e0c423854d25c9047e0058007279a009a081c7732952421a078c3e31d2d00ce3989276804f00cc73880271db6040c80e8e9b0386167c69980f10656070c55f804d1dbe19b447785750b3e05f401f821b299e3a043ac8ee30be21f5457c885f221903c66998edf1d3619b408f806c804f00cc73881031d363b7c0138d3301e2014c33786631daa156c77040f1804e34cc74d800b020603c455f8e4d048204bc76a8405000a3b2a097c21707520f3c4678eca804f040c0058e9b1dbe06940668ed5000e03c40978ee109da0f1c76580270afe0ea4026837925c220220d2cedf1d36002c0788abf1c9a08e441487c50f9e507477082610a5904be33181a481e306ec0e08e4d1a66163448a93ab01e2374477185e9079e0f5c765848b05a9040e74d8edf0cba040c382812f1db6167c2ba81c30b8221843e7901d095504be74d800b000e17640788abf025e34cc0de867f1daa087411e80c50959087676a8e9b042f4d040628d9e825f04bc078c2e301e1040e80e865d02063b6c347859f1d36070c08f8d330656197401f8e9b1db6070c76f85750b3e03046cf91cf0436185208fcd331dbe15d472688f9157e1f3412088430b8610149a541039d36002c003811f025e34cc0de867f1daa03146cf85a31b8e3b2c10b821d29c2060c00582db078619fc76a85a3198e33140038ae711d6112c29c81031c2e2b8c575811b0c963b8c34a92ba842f2afc7268241119e) (ReplayFast.packedGroup 6 0xc640d58098801f003c1e58099820e003c0de8b98801f026400781ad001e0b6c5dc809985c6026419980070635026616d89f305b6045c32e82e30132234c07084cd09960b5c61640e1849e4dda04cc1390e521444293846d098a023484b93771092212c4bd89790d521ae480380e11f8a3fc40a78d971b9a18243e9809910d21bdc21d83ea863f2a7400389c4831b13ec8584117822e076408b81e5063e045c0c643278ff622647a0900709d2139c98e4313988a4f4c61d4117822e0c4c14c8a008627045c186c31f1639045e08b830d06250c6e83a89fe8627001c28a89f0861b014c08b800f035a0ccc2889010842f2b0c927411785c6045a0dec31f1619045e08b821703790bce9258c3883c32ff426681c10d4637bc1c341bd837a045e3948117063e2c6c26681e10381045e08b8bb4859b18bc7f2419d800e27ea007c2e3033a001c00789fe833b0b6c0ce42bf898a309a116c189030e24bc4af419d85c6067210bc31f06262c320e0c511168106f64228b98833b003c5da417b8fae2252007c00f038205ec00781c10459003e0ce82f1001d0676007817b001e001c9fd8855100a06744f8800f1e2636320ced3fb10963fc4288800f000e405c10686a31bde27e2007c21705b62edc16d8b0f1e262e64266924f10963fc442487f50a220b6c5878729202e489c0de86a30c0a003c6f78872801f14447f890170d461ca47e2834b021a04e47ed8d4911a6039c04b84d72a6e1b84454877502de06740078183030e08ea0cec2550eed003e24f80a3021a0d2c15f9347236e06741c7823b040e003a0e0c2f303820b32179c2cd05e2144400389dd06321df44f842f1800e0762166c2db161e0c6410b8b99022f4fec4258ff10a221ca480b8117049f1a8c6f78bae845b0b6c5db40d79432035c4e2421da0160d6a0f2c00703c9085e16d81e580522ec20f0c6a30d6237bc89f41d9805227ea0ded47727f506a618f818d80522c5a0aec2e307cd05666c48d9b055a364a09bcce519c20ab4674411b8aaa4962083c3131089038639481390ff1034e0778b4e8153117466f40a79b6a463471540318b6a5272014c0a7000e4f1426e92c5175a00a405380310df6034c09a80a9228a036617181808153029c0038f1f278a2eaa018d3c500620f9c0534029814e001c26e92c5278a2eb478f93c50a3a303426e8fc3258a150c22080a701c200a4003853701a62c3c0548325010902a60548135000e4c040ac87bf105607645f386371771034e9e2851d181a04dc0534029800e314c54f897112ea30ac61b8bfb08c204d41ca80a90e5e46eca4688270f7a1efc3cd87af0fee20ac17982f117ce457c0fc862f0c7213941f4814d029e07fc01480d90fba1e0403481070f12034c0d48277069a09b2070c0a7278a14dc003845e814f4f144f984dd258a27dc08d80a709de00c426e851d0a861104070827f02ba1bec8ce87fb031a40cc892418d89de03849e2803102362d1c0aed353141d038627780a90236029c01884dd258a028c28e854308823f0c9e28f1f01c223345128a0d0df604ec8ce91450f361ce439d818124020b348d289d68237029c01884dd258a046c5a48a308237029c27780310a3a13742a184411f86014c08d87fb04fe27fc8198a84814f4f144f984ef09ba4b147e1805313ee535c5014031837a029c0c6803102ba001c26e92c5278a07841938bad1e3e4f1426e8fc3258a001c09a87310e0a028c17791450dfe2d3c493926f205a3cfc08141e1800e2d6458741bd831a00c400393c528a10636018815d014e147426e854308824b149e28f1f01da06340c08329000e2eb408d8889026a001c17784cf0b7245143768b4f176e1acc383418d81da05740538031000e147426e92c51f864f1478f8b0f06322eb400384dd0a86110417784cf0b722edc28c831b17321ca47f487b911361bb48ce41038c561cc46338f9b2012040a0aed3c50a3a303409b8030814f00c429b8085037a00c429b8f1f0a3a4f1460684dd1f864b140c6800728a2001c587831902ba0c6c0f08c3d1812029a0f0c0072796146409a81d9099e16e41ec8c010f723fa42509153113505760ae8c5883b330c41ec8c2e837b00c429b808509ba4b149e28fc30062001c61b851d0a6e3c7c606818d000e314c3788875049d063600383c315322a7c5528347010a1c8ca2884aa80634f1401889f280b304ec50240318e0a147426e8fc3181a4f1478f821700621d1402c81811e1e014c4dc850d064e18ac86886a3031a06f42dc8f0103b209fc75741d98426088c1148e891cb247f46c141bd9f96281a08dd48d2552544a02cc0310e8a147426e854308824b147e18c0d278a3c7c1868059253e2d6424283dd06aa07843fd405989ba3f0c018870503b22d644ef4031842e1c1428e84dd0a8611049628fc32112303478f811b00a6280413f822d006201640ea411b861a06f408d907b0ff61ffc803821d27b60794514421da00e20945138a3322d629320deca49148e06f44f4421787c6147410b84dd1f861454029817b0e0a303410e451586322772277c51d181a26e210bc21707c70c9471f42178a3a13742a18441258a3f0c60693c51e3e0c341f18319090a13bc5098a35042e2922277c6f109de535c1ee44ef941a21d451743e3861a278419a89df04fe549c1f1430d938e09fc18644b59496)) (q (ReplayFast.packedGroup 6 0xbdc25a40e9816605740d8406981660a74034811f027202cc289800702121334435884b109a3f1440f8b0f01d2135c127818102a6148c3108f3f24e21d5c35186c9029a19040738f9b090e1bb438083710e0e42b42da83ef0c06084c344415390d6212c7e281390a26001c0a680e702a6497c5db424f81d2001c0598513021221ac4258fc5109a207c2668069269e2d3c92f90350532039c841848882a7001c5b88933165504260598007176a02cc07484d70a260bbc265826310963f1481a80e721fe001c82286a326ee2eda074c069019f02cc0d8406980d202cc26b86dd01fa0b8c0678477000e093c0598b2b0531033e0038c2d096a132c3948933038101a60598007001e047c469806928aa0cfc0ae40698166001c15f88d3023e2c3c31182e307ce455c059800705de4d3c5dc80070166144c29e8b0f023e0a1c228884d10322124803846d001e197409c81530a4e1cbc3fc8765175a108c872883d159e065c1208097247a034406780e9050201a408487e885231144612415d8166057208fc053023e133409c8513056a0a4422a853b10963f142898a1085230a4408f87050166001c81683dd169d0b367e2944309a50ad608f84cd0166144c00394810a76212c7e282b501ce2c6215ac11f0e0a0ad481684d7059a16e428984cd000e02cca40853b109a206440f91c4856b047c28982910166001c266948105690b3600380b317550ad629d884b1066439c5a7429180a6047c14880b3000e0b7c1678b3f109e21f4426881f08aa133405980070e1e1bb49a78731159e0b347f64291856a003c29b829100f20002148c2b50752047c2668705027202cc003835101ce03f48168fcf15da2cfc22a827d0b7622348a6884f10fa0a447f64351856a047c382835109a640b21a8c0b30687001c19fd097176d0ad6059811f001e0b7c38280070bd23b6c57090bd1855047e0598007023e2ed2148c6790bda36da08fc0b305c6047c14894a703610a462898007290214fc4258fc50362510c87f41b1800e2d3c1ee88d2823f0bb405985370652407400040f9800e24a2059c11f073202cc08f833b01f206c4148913f124605c4086844309f64d94825429181de18d48a741b181660cec099c2db169903e60598171021a047c22184fb284e53ac19d8c1f12ce25a416d8b650ce603e489f40b3823e110c28490e102e2043408f834302da0b6c47182e5014a110c09e850909f6509ca75851300a606c42668133227e39dc9b28b3f08aa497c4248955211e20940598f331ade2f420d8cadb02d309f41b2835082673efc0b4411f823e0cec0b882db05ca0d8c09981b1099a21ac425884d1066207c14890e7227e0ad48fb8ba8856b148c26b86a3091240dc07a845f08250a4619d8171067e0a4457f41b185ce0cec0b8833f05222ca2099c36305b60cec09982b5175104ce19d836305ce0b6c0b8810d183e259c5b289690ce644fc0d88133072d0d8e17382db023e0d8c1ba8b5b099a21ac487884d103e1c2c85a8afc86eb0cec0b8810d07ba44fc70b852326ca0d7419188ad1c050d8e09c82e705b6047c0b8810d0a260d8c435884b1f8a053407380f7072e13ec1ba83dd227e0e149b2856d03610dd608f80f706c621ac426881f099a0b6c487870b072e13ec0b8810d120a03e4407436385ce0b6c08f8171021a03dc1cb84fb16b60f7489f9365129a06c215acba701fe2d320e6cb5f24be2fc20d8c33f0525047e172833f023e09dc1b18350823f0b6c08f817124fe04347d8816d00aa128419d82a1024a0b9c29b81b1016e158c579811700ee17a42358e071bca387c6d882ad23e906c616d811f02e249fc0868fb102da0154250853507e6140c1ba8eb8823f0cfc1738171021a14d41f9816d0a0606c4126811f1be650ec68281c5095638920d8c33b05b605c493f82a107e61424283850309f604347d8816d05ce14d405b80b10146158c00f9365227e06c457981cd15e6028c29b8e2308d613843f5838307be4cdc073803d097621fc20d86a3157e1a8490741cd8bd21e9495d83bf0fd600f468041b182e204341f9816d016e158c051927f1f6202c400f81cd0a060b9c29a853727fa12ac01f8043056a06c43f580c701965572255c5e909c253c20e6c3f30a0613ec0b8810d02da49fc16d85350a6e0614133805d022e02dca8793b726ca1384093913f18b611ac6d88e1f1c4237f469e80ef0cce073456344a180723b92242c24d2875118632f8ea488bf0b647b68043257d117637e9102887711442258bf32a662fd21f5cd051c02031c6ae42038be23d1c10143e988de2a3a1f1c86b05ab0b5442543dd81de36921ecc05303ae2eb21e1c27d06a30d4474d4395837e131a1bac2e50ba503ae0ee80ea8343077c0d042c386ea0b0a1c7c0291db50a9e47d82a686e70ac435f434b89720dca19ac00f0c310cb6007832c8653003c19440f78ade03da199c73311ed0c9e007858e864b003c4cc4321801e4b0a18dc00f10e10c660078cc6861b12c448c42d78b8a3f32161c8510dd50a9e428861e83cb00a491241bd85860a9a0d8ccd51ac506a60e181b0833b00a474d4117816e028c8da400f822e003c19281aa822f003c1909450820f0cd4193400f820e001c0078a00820f003c5db800f061903860ce8bb0801f00a400789fb001e06a40f24099939a001c552400f801e) (q (ReplayFast.packedGroup 6 0x81414280f8821344645f840a385b6028c5a640d385b6034a07ccd97205e053a059c08d109602cc5ae40f7a27e0b6c173803701a603bc43f86b7150d034e01b8a6a816b0b6c89f803723a902ae05a80aa81673fc428986b11f71028e89f82db05ce0f749208f2716b9026e01b8a8680d329e401bc0e92496047c29a851302a6112c29f8849104a02cc0748537006e467c05280f701a601a4003822d013603e405140f781d2047c01b810903020504237853507ca148428540a39d1e2eaa01bc0e90282047c069809b006e02cc29a8007130a315c0518c3d10d61cdc210884907ca209407b80f91861054e00380b31759047e069811f20e603f208fc0a3093e03a4051815d0166001c08f8537233e029439e8349175e21ac426881f109620cc4248825014602cc00390e702a62dc42258d6f2459057608f809b0166001c6218c550ce62dba08fc0e9014602cc0038936814700dc0598007130a028a069c0b301d2001c5aa80fd01d214dc059809b23061bfc6ff810901a6467c1a4814104c236ec6af94d481a7026c0598007205a034c62781091e5e2db2069c007016603a458795030212026c81684550166001c5b580d320bd042600380b301fa24dc07440fd8166001c01b8bb8813700dc059800701360424251898501461cdc17189a316e6311c07780fd21ae4e246184109813605040868069016614d429b8007023e042498986fb233e08b4823848f1ed216b446f411f813602cc29b8007021254bc8cf815d023e042437d878d0212234c04d83490282001c0598537233e029422a8b3f161e08146dd8849104a057437d90470c5e54bc08684e30a6a054c215839328b613020a9c00702a5057637d815c821302cc01b8007130a04240eb809b89c600dc08680690166001c4af896118021bec0ba8bf708de10ec1dd83290362026c76a94ff0e3d06c603480b3000e2fec01b8c0102ea2fdc171818117fe0ca459f884b1b7a257c4b085350df60434247885103c211bc21d8537036107861f483a3222906c62358ed482eb01a40598037000e30048a08007016601a45ff867305c62d820aec00f130503f60f0909e806f03a40eb803702ba06c43b180a309a6410407e93bd024a0bd201bc1b102ba05d4291803701d20f6c39b810d053603d4269417581d21d8c0598007014625cc22a924b02e905760fe87630166001c051896d011a2124803815c83fb075c07441e1a966176412a92a682bb131407487630166001c051897f0e462cec485800f27d60b8c0ae41b181d2492c0d841d78166001c5aa41b18166001c148817516aa03a20bac5130a7e212407487630166001c051818512d6427c1a280a527d60a54a6c832d076e25ca07bd487213d02ae1d18962814702cc0038bb9016603dc29a800702ea075c0a0909f24960294051893f036212d461d886b1092209405581e109a630ba0f0c46f1d1e0f9429094d50e7e142a0d8d09f2496028c49f84d70361075e05980f700d2001c5ff8bfd279603fc0f08b6082eb02cc07b800703fa2edc059800703ae05d45d741d783ae427c05280b3000e310c17984c5242e112c9e98b6f189e003c2328ed483af492c0598513000e0afc29e884b109a20cc40c88d303ae12d46178c3b21ce43945b882df15d9075e0598007057e234c39181d70a260b5429e41d78a2602cc00382bf0a7a212484f80a518860bcc90b81d716de313c24c861b161d07f60598069000e2ffc1c38bfd2796422a07cd1a701f105d639183e282bb0cbc1d940f785c6042427180690166043429a8513000e03dc600898718b22dcc0a08673188e191c2908901187a0c34225848f0a7e0e4c424884b213e20947f880a5127e109c82284eb1f9103de17181090166144c00380f701d2427c92580a502ba24fc0fe8175187507f607b80e9213e057449f924b09c606c605984d30a26001c148853f10963fc4499947c82eb112c303862f09a602cc925800708de0d140a080f709c6043429a852112022c3c1868f710a91057684f80b1014a492c1a2865d09c61c1403480b3021a14d4289800702ba2dc4622897d130230ec077844b10fe181c35e86ad0c5e18ec31c885b0fba1f9c58781fd040a0a1c2a48cb9276e06e42ed915d050239f20aec8d30166001c3398b4e82a72da43398c3a8213138c0598513000e0b8c084909f24960294051815318a631645b98c3d167e19cc424884b188e20947f8893f09a6411461886a3204e13c20a9d24b0146427c05280690166144c29b800702a624fc7d7815d12ea2db46288c370896181c76a853f0c760cb442582051fe23a1c6cb947d0afa1aaa0aed09f014a492c0598007167e0f644244153800e047c0038b3f08aa0c4c42490130e462da40ba8c32823f31045b6867318a104260598537000e01a42898c0106522ffc5fd8b610e4619cc59f8bf71096385c0008ff10a4204848b7874a81d3001c05980691731033e27188150df6534c16b871e80d3144c03480e9019e21ac166884a81f3138415384650a420dfc82082c3082a480cab2847e819f033c00380b301d221ac587884d103e212407c800f00d2047ca2a8287269e401c2668bb90e5e1d943178f31059503e607480b30686234a074c0b3000e249c0748069023e0a9c0748069023e02cc0868535021211bc270845d01f21194290837f20820b0c362860e8213) (ReplayFast.packedGroup 6 0x37c4633423f8922361a11ed5070035004600880318062006a102c02d08590076102801a803308f400d4015869a11ec70d40118022007400c80151252001c99e41ab869a11ec6fd4177881650ca0abc23f0035041e398953e8167041c87c4069a9ce37aa00dc01b13ba001c1738b0e803701a412789dd003606ac0038b1d02ee1b944cd8e2a8037006c58b406993ba001c587925313ba006c12780848037277401b8a5d163627740038b0f049e2bf400d8b1d00d203fc58f8fd713ba093c58d801b15fa2c7426694b70d662d4200dc007161e02cc26694b7109a207c4258fc51092401c7a081350a2600dc1318b0d071240d458f80e70036122419786a322f6055a131c007161e02cc29184cd296e213440f93870e6e0c5c58f86f1099a42e4385424f93ba001c16d8b0e845b0cdc195916482ef05dc58742178e46227a0fecd9f02ca3b220d5c1ab26562c3a0f0c7fb1006209481c92c882e309dc0b8817483af0ef41e684c0839b2ff40038a0e836332cc66681cb1921067e0cf8ea11d561984756419f833e19ac3328eb0833f118475141759c6619a43378efe82e3199c3388ef682d3337c6b081cb1b0505767fb947c82b7148495e414f80a6113c4fa4111a75241a415140f98a464efa077c50109fa49543d840e998de02a605480c1018e3542069cb81170e31fc63640a38cd63a6204dc09b097a0e8c447409b905a10fc28382c4804b0094945403185ca03bc04d803101462b3409c82db01f24cac1ac8ac081470b9404d803101a6028c19180e915ad03e61738ada81d32b340748a4f22320d8499d8ade81a700c404d80d281df00c405140d3814601a41728ad681470b944e7403185b60b9c14280d3022200c40518bef01de0212051c09b174900c605183230222034c07c814f064618843ac86a3006205740424031810a0c8c31087590d4602cc28984cd1aca1b6429e884d103e1c244ae8030823f00dc04240f98786014a069c11101460c8c04d926501f204b4091817113e2034c31087590d4627ec4ff8a03099a047c23440d38372034c2918d65090e0a8c7b694e513c503e6051926502220c8c0dc809b06d20cbc4f880f90c421d6448686a304be1a242da89fb13fe499c266870d1112401c8b28a0281f30ddc70040d3a27e27ec28789ff011a499c424912301f242ac06989c68223494c051c285014604440ad82db08f1056e051802904f5053e0c181870c4608e2088c2e7050a0b6c088411f866e26e2088c0a3005205dc9958369227e1b941978341023e119c50040a3850a053c05182dd1bc2044404240a38222053c05182db029e044404d818121c2056c0b48c7a82b70604870815b02d231e20adc18121c2056c0ba8169170905d635983af00a5056e0b48c12829f27ec088c09b05b604441ae814f05ce056a0a7cde1030245dc87087750dda01a44f889ff14021ca4530814f2aae1a8c4f389e9227e5484225919882230b9c088815b80d22804034815b13fe499c85f89e282b701a44f8411182b604a4088415b830243841bb8df8829f522435988a127c2014a07bc7a5131d026e19c809b029e1cdc07b414f8672026c18a82888287053c0a18e6702b5057626691f729f2224a07cca4301f2292204dc339062a081494c92c70135054e74f8d3b018e35f20a7c1431a2606ec68f41439a4e399c720413388063e1208fc9ed13d654a44f741098d3a4e7204dc109013627ec051c2db0109026e08f80a301360c5419c8205060e4a6414282e7259e051a08fc10905b60b9c500851113fe278c266926724f1042618a833d0e7a08149248307028640f48c040f98a1e448a04dc285013503de18a82052492067c183409b801e0ce41028e4327e60af415d82b9091a08e4208823680d301a45d380f705b60604870806905b602cc5a684d7013621ac359884b109a350c029881f1032039c22a84d307a22e6a07bc0f700d22e9a07bc06905ce03dc5d280ff175103de099806985b601a463b810880d302cc26b80f701f201a4289811f09a6039c81a8fc510962cfc029411f97da21ac4268053178a18d440f88190b72047c565410981ee03e403482db2232073464240f781f201a416d8de1021101a60348037151202cc26b803705ee03dc26684cb05ce2aaa08fc0e7238903e605984d70136133407b409b8136376c5d28bed0166135c17b852b01ef4ddc369821681df00dc88c8a8681370b9c5f782e7013644645d240d3a63e2d32059d13f098a144c29e884b1066034c87380a305b60b9c0598afd06723e82059c0f7227e1314289853d109620cc06990e70146494c16d80b281a744fc06980a324a60b6c17380f9023e03bc43f86a3062e1cdc7098b1a823f0b9c16d8b5a81f348a45ca911916c9034e16d82e7227e00dc53980f901de034a07cc03714e60f7454940d3a27e21fc35180a305ce00dc84a8a66816b004c2f940b3969a44645af40a3a27e028c91480b48147034c0519205227e0b6c1738b5b01662d7a069c2db16ba144c05182db0672034c07c873d023e2c1c18a820524920c1c0a193232396466c32c8b7a823f3f6439e913f098a144c29e8339109a207c08f865923961bb437f814f062a08144d5414f96124404a2f8b00823f1cf419c8afd062a08144d586ff23362d4a07cc0d301460b6c5af913f026a1314289853d10963f147f88afd062a))))) (q (q (q (ReplayFast.packedGroup 6 0x7742af84730d3e0a6c071c00f0602038c15041dd87b2101c201800f06d20db4018822b046208841b88375009206d40ee83f705020d242d186570b5a003c151830106061294014827102520fca138c3df08d5077634c94d0836b0fdc2038403001e0a740a78c97064e534434b850b056e0a740a786950abe325c140871b05fa1ed4219842f04d61304174834a80930f641fb840708060db41b48221046208d4115800f05020a7401881b5029e325c19394d10abe1a5434b850b088a1c6c17e826d04e2017403081dd00920bdc19442fd85fa0ca2222c00f056f555437241b587b20fdc2038369044208ac01881b50abe11cc34f846104da09c48eb81dd056e142c1808328856f00a4018853502f211120dac3d907ee101c201836d06d20884115800f050200c41a494d1056e0a8c20f826d06020c0c2d881b5094a1c7c17543d986ea0db41b480ad044208c4115800f05020a7472a8ccb1bae0acc1568efd1d86529489c86991ec20f641a482b70b5a16cc136446185f20ca222fc4e30e3d05260a48dc488bb00a4227c03102f1112623d93e6888b129c25c813088870b74188443fa4ba0a7221dc14f02460a52213c231053a053c142c123052a0a720a7c2851c8e053c763442388f60d347748e51055e3b0220fc5a30b5209b220ac4151c9e0ac4722441585660ab475f44139b9236e41578dd288233ba472882b31ba90fce14e83e99e8a37aa1f3d38f00a50eee0a08328869f39546eb82ad1d850cc60188328833f395477e82b31bad053e1598dca820b00c407040cb8a02516c18840ad829e032c02780ad088200a4018837100a6114c226819f020a4724553419f800e00a49088a2c829f032c0a7800708aa112c1b88a2e829f02b422092110196013c05683712392053a065c031005202b41b894c100a647240be40ad815a032c3278634829f11542288aa8815b00c40a780cb0882003c1b4808500520ca450c83ed009e02b418f40d3800e27da065c37100a6053c014803102fa001c0cf85f706e2196c2d685a30b560da4220800f0196137c4fe83aa81970da411a822b001e4764820845501a6361c0658eb685e31154082c44d02090b0e1618007033d053e1b6864d0cb200c40a78053005205f65d884491759053e32c864d05020554014804f00a647cc541410580522ab40278c34816701a414e404f809e04141f383bb0165041608282f10662001c80789f8809f02cc178810506620bb4003834f050205f47e584cd27da403c35188032072150419489f9009e41040a743e7820a0bb41f343cb818e354a082c3cb020a02cc39e911f020a0f2c00383e9140202cc37d8029069e0384029949b13ee1124a578855100a4fd417489ce87d30b341e54105820a02ce003834f005203840598a02820b0f2c16683cb000e0d3c14e802901c228044ff84cd27f62134599881f02090f9e1a7832885f703d400f427385f60d3413942fb84de0bec139429d80620f9c003829c87cf003c5a743e399f2353c05d8d6a87bb2fe40038a0a87b70da43ac419f833e28b42228a22833f113c2248a2081fb014c07e8a051432287c50a850f264105d619e816681fb21cc07e8c3e82e3067c0b8866d02e90f661a1848e858b097c16243d1806e03821e1c007006e31321dbcd731aaa0ac46c340f99b8a3a541588eb6803703e400d436386c6006a099c1330035040e081801a806700cc00d43b3a7f2006a1a9c353003507960f2801a86930d2400d43afa48e006a1d1c4d900350e66868801a872f49dc00d43898bde006a1c3cb5900350c8e191801a870b4df400d4383a4e2006a1bac617003508c6118801a846708cc00d4227844e006a0ccc199003508ae115801a8447088c00d4235846a006a117c22f0035086e10d801a843f087c00d4225844a006a114c22900350286050801a8443088400d42198432006a108c2110035085610a801a840f081c00d420b8416006a109c2130035027e04f801a832f065c00d428f851e006a143c28700350dc6311801a8483090400d423b8476006a1b6c6290035066e0cd801a846f08dc00d42098412006a1b4c62b00350b3e51c8007188108b67758d3d1cea25dc77a41af99760b3a09dc7cf035d03be09d822c8023004407740f9802203e21b2c01126f5026e008809a86c70044a7741038022040a149c01105250d86008841e86bb00441b642c580220b121acc0110fe10556008815486a3004436b43498022483a186c01106190d0e008905886830044903433f8022417219ec01122950ce600894ac866f00445eb432d80221de2195c01113110c8e008949c863b00448564317802223ca18ac0110e9d0c4e00891a485ef00447bf41138022044a17ac01123210bce00887b085df00447e342e58022421a16ec0111e690b6e008888e85af004430942d5802215c200fc011003d0b3e9818688859b0c7400d42cb85560212161d44b185230d42228c48857f3c4473542bd8296273a15dc029000e0aec57341fb915602040fd42bb800e234c9148a52856b00a44db89d113b627647fc89d481a7003c01480d2853b003c4f1429b8a1642cc299865a853349fc17c9054852b37ac70582af1c550a262a9948285030a0414442919cb6006a144c031124d0a0e141801a850b22dc4584281800e230211cc239003509ee27c928684c700440c39220849f) (ReplayFast.packedGroup 6 0x3747c1841a83bf0b340d841c783fe3acc75a86611d5106c601881b0836b004c23a80db276d01367008e271c4a37cc0268d048363077c38c871505a606d43518331169209cc0e38283024a04640919051029650ec0d88ca72235071e0ef833104e600ac0e383b284e7165c17493aa838f077c1988b490e321c5416981b50d460c9411782e9024a046409190510296071c644911a83bf0b4c3728fa5024a048c0ef802b064e08a411786e508ee38741398deb27fa34448ed432788ee0cc4176801d1bee389c70e8d5d10a60c763ec885c83bf0b4c37280f5063a0a1c1698fa50dca048c0928477045e077c139431d8cba0b4c19881231f0600ac00e8d5d1bee389c3bf8e1c84e737ac70e93fd1a0a0dec71241df85a60a1c38c86e51f4a11dc09181251bd638749fe8f5c83570b4c14387510ea606ac344871903be0a0417582870d121724a54831c83bf1d4c14381ab0d12162438c868d0ea20c941698281002e39ec0a89283129e037419c86f507f2119429a85e70172077c13941ab8ea61d4416982810c92190c18e80171cf60544092812301ba0b34326864f050e06ac1a68269286906ae89a847b017206ac67f80c11b1d0c4e573800713a90c361cb836903250c160c1818704710b861ff888084eb40b44fc406d80da079a127c10d02ce094489a4237874a4d120e2c1c51bb908c60bc81e784622b9a0bbce591c6e0714689415d95de057457640d99cfe37041588e8c8077138c82682a105464ea405a86f92191002613a800900760a040148177047203640f386c70daa319a0f3c25f135d036606c91a882ef00ec1688f9900760b44004802902ee0c1400c41778b2e020a083c02905c1002626d810702ee0022083c4db258900260148009046e0b8c06c830d135d002628e803b05a200a400481070d8a0ba431e40099e7600ec16881e7005200cca498f1f0abe093c1d3800905d24e6a127c6fb0a6654320f3c1e709b60a0423986fb049d0c3612f91a8860b0ba49dd42e18a3e4dfa01dc91f05021bec26d80290a663c7c13a830505c207ac2e585d506b20c341898b4908e64124150803b00264b141d3430d8bfe17dc11c430584ea3c7c48f80d9157600a486691a91f0213b412f823884eb036413a418580aa007a026c04d03090aee15d8cc5045e13fc27a802b08320f241118cbd191e031c64a430185063db217ec2fd04f209f462042fd95ca09fc57a42bb89fe13d415d841b0056331215dc22f198900ee38e803b09810ad638e8daa855f11542268a2c84b309644f2429b806209645a7416f8eb605bc3ac4185838610a2061c69f018501760c2805c820f148c08340cf8e62433440a833723521bec38f867b0eb20be400780ce851743bc24a41a5896e0c320b7c733067d032612f816e81870c141da40bf818634f405f81a519cd030e06180c884e300c4175423586d2105a118c03713a10176043805d003d069667c81a4845708ac3a4866b0cde152a115c8a1114a207c40287090ce20d6a09acbb1006e27ca005c58b001503fe01889f3053a00c401b8a7b026a2cbc3a28329001e2ed45d7886b01fe1acc4258bb91a862ccc073849c8297052c15a4221850200c41948221224a11ec014803121e9088617a834c840b0b349d441ff83fe19a43378f0683ff3be43318efa83f71a7c3a141dd85d604940fb41c7824a21620dac71b09021b9205fc0c5017e335a061c0c307c503266a780cd019101860bc8060831f053c14e413b882a104a093ce591bb20acc78240ad9c8237141598eb680c30df46d48db280930a740078cc119620abc667402b80920494015804906e208ac030812307cd01861158231005604ec0308859009204640938031001e0bac018837106d20db41ba80ad036a00ac2018231001e0a041a1871f064e063c32d85ad0756130423b819199663d74664418f8a625022030c0490232049c056837506da0dc40078281006216bc1a48473031e196c29982e500c1063e2398531085e130437c82ea827700ac056804906ea0db41b8823104560a040fb82650b5e0d24239812702321ed4298842f09821a7434a8426805702b4201804906ea0db41b48371001e0a0401881b5031e0d0c38c871d103a00ac1d584710cb64b7c217940c8057063c1748049024a0a041158231015a00c41b4836d06ea06d40c78343038e1c64201881d044208d40a181dd005638e46b08e5d040a394a015c143027635146908cdf005610b209dc91b03fe07ec6bf8d851ace064409d87c483ff3a147458e6122e206420fdc0810c621e5c3ca87c9083a34342a781fe83bb0a74007811f0575071e201836d06e216a40ef83490bca0d2c23983a907aa0efc65f8c91196633240e388ce831f0dc41b4803106da0dd402481b5015a0884115800f03ba063c213828b05d6077c136418f801e0c9c38991d902460464654818e83bb168c1d8865a836b0a041958328815b0da40568221046208d4115803106520bb40da81dd00920db41b48371015a08c4007843f1caa1c6437186e50f4a3e9423b81b922f107761b48371015a0884118823504560a04018832905da0c0417c830303ba107c1a4805308e6332c72a8d811d0e3aa41fd88571dd61f743e4827d0321077619482ed036b39546c08e871d5207ec77a404986ea0db41b48371044208c4115803107b2101c1fb8049036a)) (q (ReplayFast.packedGroup 6 0x138c0218535021a45a415a925500be02dc1d3404d850e1764012833105fe0c0c07180170056138c007823b009a01042028f8707fa41142079523254604946508c9d019a321a026c02506620bfc2ec84e305f2003ca2d804d1eae40ec6af84f30df2068408c84c104da3da4135404d804a0cc417f8017005608ec2ec800f28b60be418180e309c60a0409f809f01421c5c0218535021a45a41ae83f900e5010e14e802902f20fa200bc0250662005c17c8a85001e516c10c822305d23db418d82ed0056010ca70939f01d2054c00694c5054a157c2b286f9009a19742ec803b0a6a043415a81b300e73da4346404d80a6013c086804c809f00a40bc804f159e09f47004043804a0cc400b82f9150a088c00782e91eda138c014845f21d612fc37e81090026003424581b7034e155c021804d02f2380405382fc809b0cc48b48385016e196a021c00f05d23db4271801708be042424584bf004a0cc417c8a850432088c18d82ed00560a7432e868f088200ec08f916904e6029495681d901a6085c0f090c4807700a40bc8f24802f088c00782e9063600ac382801719fa117c09181250dfa00ec3194017802e009410c8223001e0ba47b6831b09c60a74014848b01b20edc07c804305fa09f413f8231014d010e19882ed00560a7425682cf0d763c241008eee802f009410c8223001e0ba47b6831b06620bb4015865d002e33f40264017801e1974012821904460ba47b6831b06620bb4015868f02b6116c02680430246049400b8e7b020218cc05c834524fd013614e80d9076e03e4063804d025234b46a382b119e9013670e82011c4d00ee8eb804c804b0b3401d9125001e0ba404c8f6d1cd200c401480250056088c732813b00e6033c07ec1ff08f5033e14e8ee91d820ac46ea407385d2138c00780e7024604644cf8e7b226a4edc23d80fd0ec201cc4e8403b801e0ba404c8f6d063600ec2718029019e049467e804309522e241c440cf85d20264166800f004a088c01d8031053a00a407c80cf00a60d341bb827f03cd033e007809905d2009419984e305021bec8d5871f0b1a319a04cc2cd019d013e027812f0131033e14e843b001e0a8c34f839880770ba401884e3001e0a0414e802921aa033c01d82cd064a00ac0898535021a07fc08f813b04d20a1c0b38123025243fc0a780f50542050c00981b680770ba418d84e321aa00ac01d81130446399409d810d04d2059c09480e8864b0d3423d829d001e108c81b841084d30a1c140825d04d21a24869868d0e2e4bbc0d984c0822700a4018828109c6033c166803b03fe00ac09d91350246044a0ffc3d1092904ee27d88c682270ba43a282cd001e00ec089829d02760a8c34f90d6822704340078281053a0c6c7b6802504460c9482a81ff025200e47d88185022507fe193832b066e031c0ff43379a6a34e41b98d28865735ec1588d70864f33cc1e58dc2864b048c09283788077003c14084e3019e0ba401882cd053a00a40bc847b069a00ec70c86751c0a0c6c11182b106f204946d7431d82ca03a217dc6c90db20b52051c2fb0cde028a17dcecd0cda3a5a00bc15b002d0b4e89e87d4858b007419842c39936329464c839519250abe014919f06610a2e00e8345213e05043b48311022e13e41a9421793b2274c10b89da84e7287c143810d0662050429a8a1d09c600a450c8511001e0d1484f924b003a02c406580a5142a112c303862f070a0ba49db422d809e001c4dd89cd21362722103c00704fe40441ab84e70ff6200c80390392906124c3b38a0280e7003c042811f08f601ca046c00f005221cc5fb8c3f023e02320ffce9d05623a420efc68b00a506d62668fc110ed04e613082c480b3016409c83ac80b301644de40fb81f60bea0d9c05f077e10c41d340ef943e286c50280ef137906ae08491c08323003c175417d87ba290c51f909b143104d60148134811b0a7409c817d1536023479490fc82fb0a749148b8282072a8488c8c5681fb001c02789b881eb00a44ea81e7201e274a06ec0d3142902ae157800702f9024e7448d411e0639e460a8e5881230b94041877281130244049403d807a077c0188089040e048c00a808902460494055803d03be00c4103828703621d4c169811f051618cc1bc826904ba1a240f581fe815700f401881b1043e06aa044c031036a0b4c175403d806206d416982eb007a0494091821f05060faa03ec02907a101ce21e8a7a807b077c018828303621d543a9875105a601cc092812300fa00f4021823a80fb040406e8b751cf6005c1418029050201f429a904b023e02742858053016e0f9407e827f1c0101f67008d052562550405c407383621d543a9875108ee11bc241812300e601f470e8ca91c4e37dc0448fa7063a3572039c1b10d921b64140810303be00c424081b10ea60a0c3aa835301ea0a0400f81b30156046409286c90db2120c2378477036a00a4029807305860644235822c83234ebc2f08535069a107a039c281003e04640dc81b5272a01cc95d88d10322016a0ffc28703621d4c0ff4207850606c49298753050244ac93085a50dfe16240f582d5040e07fe0d5823a836b0b4c0d886cf03be0b9c110853505d20b64092871905020bd438d8753023e12540ff89cf02864d0c12b81b502a208ea0ffc2d30362077c110875302461d54114824f0a0e) (q (ReplayFast.packedGroup 6 0xa40bc802d053a01a40b28d5b02920164060803d1a2501a60248031005205e4951800d001e01a482a806d040a1b92036c699001a003c29094d52aaa0b343a883fd037901a60188049045200a40bc92a3001a003c034846f0a42555420283fd00da0b340a092030a1501b6016829d001e0cc47a7875102920d3c21080c5019a058409b4069801e0a7401486e5059a3d3c0ff93e4809308a4018802902f24a8c14e806906520eec091814f015a0c0c02483f9033e0334016829d1a2633d41598d4680d30b341cc873302460a7400782a3029d018e0168d05005620a4713402d806200b2030c035010e0612016c00f001a0bac016812900c601840928043053a003c0dc81f51bee38946da8deb00d200bc83b93a900561f1417688831c4d018e094829d024a00b41f48061801e205a016c02d0252357201dc043007500b60218097005600b411d81ef00f901660ac829c80a31a54373403b805608ea016c12900a20c8400794e1007200ac0f48f6d034e15cc01d8e011c4e389470e85f10cda00b40bf403b80a2020401c800f03d2069c2b98f6d2706025c190802b29c204a4713805900c600ea02cc051007200ac00781e9034e15cc0948e270be202043a292370c1500ee003802b0062010c14e802906520bb4101803b1e120f0c01b80610d66312a028c043025237da027c1e901e1010e03e804f03ea014416282cd0062010c01481ff043e084c074825d02a5013e028810d0432084c027806d04b6236a028c05100e6010c00682c5059a00c4007808500b2040c0e6405980a201cc0078043010a144c16282cd0062016410c829d24de21ac046884b1f8a0534073848927521122039c043001a0b14166803103f203ba028c043001a0b14166822c80870864048821300e60144021810d00da236c03e4075801e0034175406d84c2097c0b64043801a00c400782eb0122020c2aa806d0ab201cc16282cd00a20864015821f042600c4007802903ee0a8c03a812500f2010c8de87550c9a51fa048c25b00a1020e041805080e701cc03ec00d00620642039c05104c2087c10981f50c6611741628073005604ec0288261021a0322039c0510bfe0b1439882810b120242036c0510bfe0b14015828105f645ca028c00f058a1cc43bb800d043e084c01882eb00a207d412e80e880a3003c1628731001a00c417582cd0ee61bfc15187770432084c14e825703ba236c034404f8056084c026c68900a600960128f031e02198c757403d9a5a0ab467a4025a6523acc32f866d1d69005e29b80090109004e2af855905e63df2006c025002e013400b87190062005c00780251cd6042c006945b059200f417484e3005205e40988715016a418c009805319520bc40398e22802700ac00b800f004a39ac00982e9009e0a1c0d7404f8cba00ac00b86a305d2003c01293a905f22a1401e814b1cd600349c182ff0606516c45d804f045232ac028404f805200f40bc801705d2003c0128e6b001a4e0c38282c3002e003c012803d005205e438a8e6b0216516c27182e9059204c405a802b27520bfc17681d7007500f600b802511760ba4271800f0a6a043401e93a9059239aca2d830305fe0be415f833b00260a649db802b0e3204a4027828700a308ec1fc868e809f00a4027814300d9013e029802b005208a4036816904aa232c1b38092809b003c102403d9a7e00347c94025801e005c01e82e90056086402882d903463db418d871905ce138c01282ed059a0134027807d021a0c74098407d805205e401d8e2700c738943368e00809f0bb454283110282054c027803a809b13e434b820e804b0ba41738025009a018c00b82e9007a0b64271800f00a20b9c012810d02620cc40d1831b05020bd4014805303fe09f407481651d3d018e00b8719007a0cc4361859700560a041914061801e128c08f403d802e1c6417382e9007a048c09480630d9e1b3436182cd005205e4140829d02aa07fc03e809927ca03d4125806080c700f4094812300c6005c38c82e705d200a40bc8331005600a41d9909f049a01b4030c29d02ee345c03082ad037e376201ec0b3007a005a031c017014e009416681b100c602ca053c06320a208a401582e7001e00a405381ff0156014c08f8135040e27ea055c0170e321a2400b8281122e0cc2053c01705020bd419840638452005c38c82e705d20a04091806306621b3c36686c305ea0266014817900560a040ff807d06460a74029814904fa03d2031c2e7005205e40918229002e1a8c174829d059a128c03180530292126c13e827f08aa0572031c2e7005205e425182cd254604a408e821f045200ac00b87190e2a0ba4271800f05020a7434480990982018c42c8313023e0a2c10b40998282003c23780cb065e099442c811f01e901ce85781da80c3345c1568dbf039633ba026c02900d900961108017806201340128017050901360128017031d010e14e802900c10096174800f009a117c37e84e321d6004c0db8109004a0cc417c801706620a74014812700863ecc094806d02ee264c15981cb19e90136012833105f2003ca2d802b05d2138c140804d00a601cc6af85590abe159437c85e50246046483187b50f4e32a41df4073809a014c014800f28b6005c271829d0e2e01cc0218535021a0efc83180ab033d01ce00b802506620be438b800f28b6) (ReplayFast.packedGroup 6 0x1ea0f0c3a908d5077e1d4839083bb0ea42f4403f87c200fa0edc457007d07661e3803e83af0f2401f41d586fe00fa0e9c3c1007d07361de803e83970ee401f41c98b9a00fa0e2c5c7007d070e1c0803e837f174401f41bd879e00fa0ddc3d5007d06de1e2803e83670f4c01f41b1879a00fa038c071007d01de03b803e835f0e7c01f41ad873a00fa0b6c1ad02d906a61d09496834f14dc02141a3825200a20d0c463007d026e124809a81470bcc16b80e08093028c024419b8032098c319413f8abe1b2c09f415f82be066a0cfc0cf0125066e0b0816305b50656259847c820f092408340399402001c01c419189c200fa010c2e30041063e26684c9146d06261ef803e82bb05740038a2c81cb3c7c01f406d88ca00fa01ec06d007a0392073c22501cd06161cd803e82ff1b94056417da9da00fa07cc189030e03e43c388c480630a1c9e7402f806200ba07ec03101f905e6018825882ef00c40ee417180620c7a06bc03101ad05be0188b6a82db00c45dc4169806228520b3c031175905760188c3482b700c450f415980622ec20aacd0303960712077c771068103ae081829a81bb137c59340d988de0aec7ac40cf847a0082060c2e3012502ee27b850501b901e603c803e8157406c01f409380620f5a048c81b098501f6018809080d30a0c0a6403f851a00c45d5403980622eda01ac0350072040201ec06d01760724077402185d2053401f807d050e00f40108093034201a2046c03113e501f61b8803f0e0a00b406c857b050e01cc32e80cf0d12096c1308069035202aa01fc2e9050e055403e86890cba056400c803f034e1c143478573003200f404980730092023401685f102b601a407582670181056e2cf81c305a5056610d826100e602cc05e80aa80fb0a1c2ed94e1133a01f2060c075018202aa0abc06b00e90556174939b007208cc143807c808700c4021415380e6031c059414f816606740638074829b00c415e414b8306061c00a4013823608dc07d400d801a004a051c00d014505260068304828700341864023801a008a09fc00d02dd04de0068290826b00341cb4133801a0eba097c00d0705049e00681fc82230034088401b801a006a08fc00d0265000e0068002800b00340024027801a009a089c00d06c100ce0068032821300341844019801a0062083c00d1d9d040e00694e48203003412040ff801a515207cc00d27d503d60068d0881e3003494c40ef801a38c2073c00d1aed03960068e6e81c7003476940e1801a1d7a06ec00d0eb903660068e4c81a700340ab40cf801a08e2065c00d193d0326006830a818b003474c40bb801a398a05bc00d061d02d60068306816700346bc40ad801a3b8a055c00d1b3d02a60b881de814f003417982d72195027600684ae813300347074093801a331a048c2c113e100be36e82ea802b00341b48387002a3a0400687450eb237440248e4d0b0224c4017886d0f92065415593a929c902360068e80802b00341b48015047202340739020811b003468d824e802b00c400a8042810f00341ed4015870e0da4091810700620052041c09d04a249fa040c3cf1c5a251c2f4407d801a109474d4075801a34ca039c00d1d35008600680211d3501b600692d71d3206ec7244069801a39c2031c3a9259901260068ede808705e4014403d801a331201dc00d1da900b60068eda805700343ac4029801a385a007c00d050e0902000c001001b00c4007802b005205e4024811f001a00ec166817d00760b34007802b005205e4024811f001a00f401681ff026a403c0ea804304ee02a40b2815280870a041aa82071006014c81c82a713fe21dc76b8a288077003c015802902f2012408f803d005a00ec07481d9001e00ac01481790092047c0068043143612d428894bd00b1010e13b800f005600a40bc8049023e00342668043143a0a2402cc28700a5010e10e80fe807700ac014817902ca0ca401e804300b200ec141807480b3088c03a81d30709010e0158049001e00a40bc811f03b205941dd83290086032c00692a300c601a4091950d274601640c74069801e010c065800d050201d40cd950d0b56016422140638c5e02941c9843501ba112c2158825109252bca6d8a4a80b316ac2fc4049805600a40bc82810092016419491831bfe01d4328819b05c90166024803d044600b4074802b005205e402482cd001e059494d8161021a0a04091807501ca066408b4049807a00ec015802902f2012419482af04aa37fa024c02b005205e41e8802901c200ac0148179007a00ec13b828106a227cc98381d4805700f401680431aba37dc682804905da02ec0638d911c0201646f5802b1c4e392c3ee87c9090a542a02cc03d1aba00b402c8d0480930cc401e8d5d005a341402480bb1b2101263a2802d1a0a00f46ae804900b3088c0638e00809300ac713802d1a0a010c6fb803d1aba00ec6f580491c5224c443687c92a16099ca1d4049982a09346f9403d805a010c117803d00920cc4114802b0e8a37dc6828deb27fa389c7a5882880930bb4117803d005a010c114802b1bee37ac9fe8e27254a018a01ec031005205e41408049007a01642c4815480b300c40148179007a01d4114802d03ee01646f682671bfd01661148031005205e40078075005a048c0248281275241549c98362807b048c01880490452)))) (q (q (ReplayFast.packedGroup 6 0x60c023800b029a0bb4155859900a600bc09080770102077c2de80e708ee328c1638dd9052e3b12017c19709320c6401580d921ee018c0058133089e060c023801f021e084411382250b3205a401781df03ca07bc0d781a107de084a005c183008e126406c8319005601e400f810f032e018c2cc8169029a0134029827d00be002c1058083009207bc1a1809309564422041c14d00a609f40c1812100ee0204882405f8932018c023859902d20c6406c8405081e15140a08543089d002e0268197029a060c023849901b20c640158079003e043c2cc816900320dd4201800b017e01247ce805f0425002e029827d063201dc00584530b7a3a8203cc145013e08241fd8018809b12640cb8371009a018c04f82090031018e2cc804702d2060c00f810f03fa01dc028c03103bd013624b802b0632036422781410a8a0134200929c809b04a40268165017d01360a082b901910126029814d006f09f488b4033805e077a018d4cf27564112017c2d1194500b615c80b6805716640c182dd005600c40168371038a07e4112868e805b00ac27c817d0056011c2cc802f005a06c4000402f80a600c42cc818305ba00ac0d6873f0a0a0c5421b803b08aa11340ae402d80a6065c017814d012616ec0164031805601b40d081d7000100be28484f903060694aa2402b832e05340ab8599008e077c27c89151945001e003818e8037001c07c4017800e035a00ac0070119004e0598075018e3ada007c261017d0036056809280130da4004800d0176079a006c013001200341b4820f019e192405485c904e100360098497001214941b48281001e00341cc813b01460d7c13d838d0b32162c04f820f0386005405480310272006c2278098801f004c00483690502005c015823503ce0fbc17d81f7008e003a015c3690012083c015868f002500ae140858902dd006e2238202802f004c1408017037e05ba00bc01306d200240ff4013802600241b4801b0506083c11a81e701c2005c1b480090036083c0298283046a3db4083801480370da4015801300120da400d8033005e03da00dc01b06d20024019c04900a5006e1b48053001207ac0fa8015038e0984011401781ee07740ea401385d2004c0048369050204d4015873506be09ec36786cd05de02840a8806301ba0d0c08580f48027001c0bc800906d20a0487f813500561cd41af827b0d9a4eec17780a101ba0d0c081913703be03d2004c013010e1a8c00b814d0036002410d811a801300cc0048017029a024c029827d010e1a8c009844106d24f7c448887d1fda18bc01b845903b6020c0ee8084806f04d43998501010e004c1b480e50906064c10a8072801300cc043800906661b3409a80a70a0213f437e803728e6048c0d68ff503c100de1d0947280670024075401b892e01b422d80cf006e024c384836f11260dac0ae40178036125c292812f00da0ba404386a3002d006e00382e9012601440bc8087002600241b4828100a604d4399810300f2018c2dc819301420854019804d0902006a026c6e70b1200b200dc0bb0db2006c0d4865706ca013406d8010806700cc09a872100a6024c0f0815b04fe067203cc007001201440bc82e9020604d43998501010e004c14081db01ca075436c848100f2006a07fd11d062d020e292836903c2018c8fd40518026086c0a181990026086c04180870b2e08442208369022201440ef90ff01fe24540a740ff8d46001c04984cf02d61c2c38492670b7203fa0b5c893207215040824051834206dc0ea81cb03ae05ac2278535021a1304174805082d7471c098810b0335044604385970906018c0db811082d3064426b81de80270da4009802a82b7001c0ad834702d1004e00a80132776046e7b68142802700542cb801305020ba408d4017800e024c93381b50209004e26b801506d2004c30e8405002d004e1b4852502d611bc00a82810b2e1b249c186cf0312027c2028225090e03ec037810f06d20a0409a80a709fa00447d68013009a16ac7ce418986d20a0c00c407980f206b40e481888237046c0b7c2f30269044609a82810e660bcc37381ad0dfa0464aa740098a4a002207ac1ad2a9d039609a84fd00660da405d81370a4a1b9c08d858901ea189479b8085842a0132041c52506d213fc06c841a806f16f42df819f00a5005e180801880130e1c0884007806e14dc0418085002e00dc0418007001200cc0724017806e05bc0498083002d05be041870502de060401b849709a2014c28e817d0b7200b43748fd11bcd05be041829b040a00da0b5d2ab02d6034a072c16f02fd01de03b82068107020c0728036842700fc1a184aa841f08541128014810700dc171809305be05342df8083022f07741c74083892e00da032c083021a477c149801f022e092c03881af00c9081e038801e81c313dc28280e083df043c0f740ad8d6602b201bc037000e0562102c5370595080e228815c840306b401f40df87d2037c14a41ff850e1a3a005c00b01010306060829a83fb4eac09840b58f0e02d403e41f986e20d7a0bec1a102f905561f6815481c708ac071405780ae01ea0e6cf49098201ec0e641f78b2a077a0f7c1af098103fe07f8052834f0a3c029418584f201ca0aac185087100be367802e8297019c0aa4139830e04e2053c14b014d00de01b81a683cf0da45c7407b8752) (ReplayFast.packedGroup 6 0x9c07d402b83a20052013cb750a6a4e6402e805b0e26012c0bb402380120b7c14d803905d2008a012c01905be0a6c00480390812000c17481230049008e0118092804b024c359955502fd007e0948019013e102c05082df0012102400181a7029201bc00f829b03d2037c1748125056d002616f8008804319740f0401780da014a009c65d04e9000632e80008017002c03940118022004c0ab806c802700440008497034200dc02940118372004c01c80090022125c0d083a303ba009a008c019002600e40dc840b02920284021801701260084036807b01620064050809f067a00242058409026e04fc09a833502ea0c8c0958010804306e4029827d274e442200bc2e30011004e0158017003206e40508057007a004c0108024802716d403381b90882077422d8497030a004a00bc1b9002e00640508441043600ac02b826f0ab6009c22d84970042024c0178028805701b4012c05304fa01ca00bc019081605240508409013e01848d1882f00aa042c03d859b00da076c0d981d300a602e4260813d002e1544012402780a609f4882401d8072200442794af06ae056200cc029006200ac227800306e20a1c00c818d00da009c03f80b104c21a240a98075003a00b2013c287089e0cbc0134031805604a4000402f80d616fc00982790252349a016c03500f500ae015802d0506053a016c1a1001e00ae28e84d4804f01cc05980bd024d008e37280ac803b07b40f98100802f12c425b83f88027059c0ac80911a2900166f6807c8007000c00281a08007004c0348003000a07640eb809d037200140e581b7003a0934121824b0046005c29a810d213e130403e82a90211005e00e8003000a06dc0eb81d9050e092c1218017089e02d4029813122720fa49d680c08047007400281d7002e4d24227824d0496065200ec003000a075c0ec8026802f048c00280030026075c0ec8045002e072c0db82870486092c05a8053003a4eb4049401d83560b8c08c8b750196130200bcd03029633da002c029000a000c2278023003a100c0ef8013080a157400b80d2803b068c0148005089e000c020840307ea047c069801d050e0914123828300a607840a6849f035216f403581f101fa34da011c38b0806004c0148005089e000c20280d3030e005e143824703c2091404d40138006047a007c157029900162008005001b053403584d500e900160018283023d000e0018f6d05d200ac0018009012600341fa8401080a100c0078599008e3db406c8183051e01b400c81df099e005c002801900720a6c04986b3089e14d4016806f0046142c8e88012805b14d40af850b018647443b48263047d00160068405000a0faa00bc0390536024c35985330302142c044802305ee03ec00f807d028e4154394844f0382005a011c06f07d6113c0b080e8801b000c0118009053600b400680388047008c1b8802b801e00140004023800600247b6802d1f4a1b9402588ed03c6000c002800f0b32011c0b48f6d01b200ac8e3802f1f3a008a017c535089d00ae0c1802b013e0d8c07f9055089d00ae0c1808b005e00aa016c00305d23db2007c0031eda0ba424b80530a5e000c004803905361664023816901b2024c359800f03be16e401890930a8e04540168f048063014c04985b90b3200248ec8de7071d00b692a8de6801f000c00480390536024c359849700a607540d086e501c60052005c27f002900160018599009d000e0c18003001e01c40de81d703aa002c0cb8005046608941b182e30b32011c0b4831901b2042c0e686ed029a019c0c58093000e1a3c029827d00610016001800f037a075c0028599008e05a40cb831901b2060c01683710832022c1f783f100ee03cc085829f039a0b542d58686805b011c001800f03aa002c033859902d2065c18c80d9031600b408681cd05c61bb40a6805304fa024c00380318b76073c0bd870e805b002c021400f8b32011c0ef819702d200c2005c599008e065c24b8053029a002c0ef85bd2a2e045a005c00502f9000e0028599008e05a40cb800b092e014c0a6827d0006003c01981a1040200fc17184bb032e053402980930b76065c0c1802d06920b541f78419044a0312019c599008e05a4028400f892e011c2cc800f03be545c0ee400f892e0c6406c80ab05c604742554003801600142cc804702d2000c20285428007065c0058599008e05a402881a106be089c001400b8002011c1b880050b3205a40c1800f0092077c036835f044a00cc3478113001501260cb80308067011c2cc868d006601b2015c769003d002e284804706e200142cc816900160c6406c81830bf603bc0fd93970e8603cc651869b03be01b40f7836306bd003e0cb804706e200142cc8169001601f418c80d903060a1c015868d001e0064196854503fa113c0b182b90211003e10d800e8057011c2cc816900a201b2002c02b050e0012016d4cf04a50016200840f081a148400c80031c5a02a4130800480571664023852103be1474200802d005500be00c808f017d00b6029803b08aa11340ae80af02a900ae2cc80470a42077c28e84fb03060ae407980770001002e0cb802b0932002c1128211005a13dc27d851d01e204cc128844f012a018a016c00b0422126401581970632036487b8063005e125c2278141005900be0cb8499063200ac06c90f700c6)) (q (ReplayFast.packedGroup 3 0x19c13b814d012e11042de8021243218bc1708676800f001400c820f0816028400b81db0376019c01c8277012e1104003812900360354032879b0f3e213ca5788b902ba52c40b84007865e09dc06a879f00390016001800f0002005a001c00301da0a0c00540038052000c00f81210001000e00f80190012102404b8003088200a4227955505d200e400a8093000e041413f80930a2214fc068884b014a004c7f8820d0f8200140b6401f8032002401c840b013e069c0a482df0536007c01282e901261acc01180ff02fd008e00c80a10816069c0a4809f001200e416f8025003e0ba4049802b0812000c011911d257a) (q (ReplayFast.packedGroup 1 0x33402c8072800300a4002817302520002002c12d000650cc227400380060534008801900061024002800d0341001602c800500060064050800700f6) (ReplayFast.packedGroup 0 0x34601d400080030076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32187 : (runProg 6 (evenMask 217) (s32187,get4 s32187 0) p32187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h76 h78 h87 h91 h92 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1067 u22 22),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u102 Z1980 102),Z5716,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u113 Z2725 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5252 u27 27) u91 91),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2197,Z5867,Z2197,Z2197⟩,⟨Z2873,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R Z510 u78 78),(R Z4368 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1498,(R Z5434 u22 22),Z1498,Z1498⟩,⟨(R u109 Z2323 109),(R Z6773 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),(R (R Z7845 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4583,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1769 102),Z5638,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2529 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3321⟩⟩,⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨Z1130,(R Z5158 u78 78),Z1130,Z1130⟩,⟨Z2008,Z5751,Z2008,Z2008⟩,⟨Z2775,(R Z7385 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u102 Z292 102),Z3876,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1301 u91 91),Z5274,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2224 43),(R Z6270 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,Z7673,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4469 u27 27) u91 91),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1558,(R Z5455 u22 22),Z1558,Z1558⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3105⟩,⟨⟨Z930,Z4704,Z930,Z930⟩,⟨(R u107 Z1827 107),(R (R Z5658 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R Z5185 u78 78),Z1147,Z1147⟩,⟨Z2049,Z5775,Z2049,Z2049⟩,⟨Z2815,(R (R Z7433 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z359 8),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1339,(R (R Z5340 u27 27) u91 91),Z1339,Z1339⟩,⟨(R u107 Z2241 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2972,(R (R Z7711 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4496 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1607 87),(R Z5499 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u109 Z3151 109)⟩,⟨⟨Z995,(R Z5066 u78 78),Z995,Z995⟩,⟨Z1870,(R (R Z5676 u27 27) u91 91),Z1870,Z1870⟩,⟨Z2650,(R (R Z7226 u64 64) u128 128),Z2650,Z2650⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1190 87),(R Z5212 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨Z2843,(R (R Z7500 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1454 92),Z5373,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6731,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2993,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z752,Z4516,Z752,Z752⟩,⟨(R u92 Z1657 92),Z5598,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2513 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3210 u128 128)⟩,⟨⟨Z1025,(R (R Z5101 u22 22) u78 78),Z1025,Z1025⟩,⟨Z1888,(R (R Z5699 u27 27) u91 91),Z1888,Z1888⟩,⟨Z2675,(R (R Z7298 u16 16) u30 30),Z2675,Z2675⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z5141 u78 78),Z1076,Z1076⟩,⟨(R u102 Z1984 102),Z5737,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R (R Z2757 u22 22) u38 38),(R Z7351 u16 16),(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1234 87),(R (R Z5256 u27 27) u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2204,Z5972,Z2204,Z2204⟩,⟨(R Z2888 u128 128),(R (R Z7626 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z533 u12 12) u27 27),(R (R Z4424 u27 27) u91 91),(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,⟨Z1514,(R Z5440 u22 22),Z1514,Z1514⟩,⟨(R u109 Z2327 109),Z6781,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7851 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1774 102),Z5645,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2550 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,(R Z5164 u78 78),Z1135,Z1135⟩,⟨Z2020,Z5756,Z2020,Z2020⟩,⟨(R u102 Z2779 102),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u8 Z309 8),Z3881,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1306 u91 91),Z5281,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2228 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2952,(R (R Z7677 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z4476 u27 27) u91 91),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R Z1568 u78 78),(R Z5461 u22 22),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6831,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z936,Z4716,Z936,Z936⟩,⟨Z1837,(R (R Z5662 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z7173 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,⟨(R u87 Z1178 87),(R Z5189 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2057,Z5779,Z2057,Z2057⟩,⟨(R u87 Z2820 87),(R Z7456 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4168 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1343,Z5349,Z1343,Z1343⟩,⟨(R u43 Z2245 43),(R (R Z6652 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4500 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1614,(R Z5505 u22 22),Z1614,Z1614⟩,⟨(R Z2485 u128 128),(R Z6885 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z1002,(R Z5070 u78 78),Z1002,Z1002⟩,⟨Z1876,(R (R Z5687 u27 27) u91 91),Z1876,Z1876⟩,⟨Z2661,Z7240,Z2661,Z2661⟩,Z3491⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3810,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1194 87),(R Z5221 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2092,Z5846,Z2092,Z2092⟩,⟨Z2850,(R Z7513 u30 30),Z2850,Z2850⟩⟩,⟨⟨Z466,(R (R Z4268 u27 27) u91 91),Z466,Z466⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5378,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u45 Z2301 45),Z6737,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,(R (R Z7817 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z773,Z4544,Z773,Z773⟩,⟨(R Z1675 u128 128),Z5610,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2517 113),(R Z6973 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u92 Z1029 92),(R Z5123 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u45 Z1905 45),(R (R Z5703 u27 27) u91 91),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2679,(R Z7305 u16 16),Z2679,Z2679⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1122,(R Z5146 u78 78),Z1122,Z1122⟩,⟨(R u102 Z1988 102),Z5742,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2764,(R (R Z7365 u16 16) u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3862,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1242,Z5264,Z1242,Z1242⟩,⟨(R u43 Z2212 43),(R (R Z6028 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2893,Z7635,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z551 107),Z4452,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1518,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1518,Z1518⟩,⟨(R u45 Z2332 45),Z6790,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z906 u22 22),Z4620,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1781,Z5649,Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3345⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,(R Z5175 u78 78),Z1139,Z1139⟩,⟨Z2029,Z5760,Z2029,Z2029⟩,⟨Z2789,(R Z7402 u30 30),Z2789,Z2789⟩⟩,⟨⟨(R u87 Z343 87),Z3885,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1317,Z5301,Z1317,Z1317⟩,⟨(R u107 Z2233 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2958,Z7682,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4488 u27 27) u91 91),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1575,(R Z5478 u22 22),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6851 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z960 u27 27),Z4726,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1856,(R (R Z5667 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z7182 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1182 87),Z5197,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2067 8),Z5784,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2828 87),(R (R Z7467 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4184 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u92 Z1348 92),(R (R Z5354 u27 27) u91 91),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2269 107),Z6713,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2985,(R Z7784 u30 30),Z2985,Z2985⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4504 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5589 u27 27) u91 91),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2495 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3191⟩,⟨⟨Z1016,(R Z5078 u78 78),Z1016,Z1016⟩,⟨Z1880,(R (R Z5691 u27 27) u91 91),Z1880,Z1880⟩,⟨Z2666,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2666,Z2666⟩,Z3500⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3817,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1198 87),Z5243,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5856,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z483 u12 12),Z4304,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1489 u30 30),Z5389,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2312 45),(R Z6755 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3005 43),Z7833,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z809 76),Z4573,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5615,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z6984,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3252⟩,⟨⟨(R u92 Z1033 92),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z5707 u27 27) u91 91),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u49 Z2688 49),(R Z7315 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R Z5152 u78 78),Z1126,Z1126⟩,⟨(R u102 Z1993 102),Z5747,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2771,(R Z7375 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z249 8),Z3868,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1278 u27 27),Z5270,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2218 43),(R Z6236 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2928 113),(R Z7655 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4459,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1550,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1550,Z1550⟩,⟨(R u45 Z2339 45),(R Z6797 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u92 Z3093 92)⟩,⟨⟨Z921,Z4688,Z921,Z921⟩,⟨(R u43 Z1801 43),(R (R Z5653 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2558 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R Z5179 u78 78),Z1143,Z1143⟩,⟨Z2044,Z5771,Z2044,Z2044⟩,⟨Z2801,(R (R Z7422 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z348 u72 72),Z3970,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u92 Z1335 92),Z5309,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2237 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2963,(R Z7700 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4492 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1600 87),(R Z5494 u22 22),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2456 u64 64),Z6861,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3143 109)⟩,⟨⟨Z989,(R (R (R Z5061 u27 27) u78 78) u91 91),Z989,Z989⟩,⟨Z1864,(R (R Z5671 u27 27) u91 91),Z1864,Z1864⟩,⟨Z2645,Z7194,Z2645,Z2645⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1186 87),Z5205,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z2077 102),Z5788,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u87 Z2833 87),(R (R Z7482 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,(R (R Z5359 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u107 Z2273 107),(R Z6722 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2989,(R Z7788 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4508 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5594 u27 27) u91 91),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6924 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1021,(R Z5086 u78 78),Z1021,Z1021⟩,⟨Z1884,(R (R Z5695 u27 27) u91 91),Z1884,Z1884⟩,⟨Z2671,(R (R Z7286 u64 64) u128 128),Z2671,Z2671⟩,Z3517⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3826,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u8 Z1218 8),(R (R Z5247 u27 27) u91 91),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2175,Z5863,Z2175,Z2175⟩,⟨(R Z2866 u64 64),(R (R Z7560 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4357 u22 22),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1493,Z5413,Z1493,Z1493⟩,⟨(R u109 Z2316 109),(R Z6765 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3028 107),(R (R Z7839 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4577,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1754 u38 38),Z5633,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2525 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1042,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1042,Z1042⟩,⟨(R u102 Z1973 102),Z5712,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2714 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1068 u23 23),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u102 Z1981 102),Z5718,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2731,(R (R Z7344 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1228 87),(R (R Z5253 u27 27) u91 91),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2201,Z5868,Z2201,Z2201⟩,⟨Z2879,(R (R Z7611 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z512,(R (R Z4421 u27 27) u91 91),Z512,Z512⟩,⟨Z1499,(R Z5437 u22 22),Z1499,Z1499⟩,⟨(R u109 Z2324 109),(R Z6774 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3047 u91 91),(R (R Z7847 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4584,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1770 102),Z5642,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2530 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1132,(R Z5160 u78 78),Z1132,Z1132⟩,⟨Z2012,Z5752,Z2012,Z2012⟩,⟨(R u102 Z2776 102),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3878,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1302 u91 91),Z5275,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2225 43),(R Z6272 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,Z7674,Z2946,Z2946⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z4470 u27 27) u91 91),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1560,(R Z5458 u22 22),Z1560,Z1560⟩,⟨(R u109 Z2361 109),(R Z6820 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z931,Z4706,Z931,Z931⟩,⟨(R u107 Z1828 107),(R (R Z5659 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1175 87),(R Z5186 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2054,Z5776,Z2054,Z2054⟩,⟨(R u87 Z2817 87),(R Z7435 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z360 8),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1340,Z5343,Z1340,Z1340⟩,⟨Z2242,(R (R Z6532 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2973,(R (R Z7722 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4497 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1608,(R Z5500 u22 22),Z1608,Z1608⟩,⟨(R Z2482 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3153⟩,⟨⟨Z996,(R Z5067 u78 78),Z996,Z996⟩,⟨Z1873,(R (R Z5677 u27 27) u91 91),Z1873,Z1873⟩,⟨Z2651,Z7230,Z2651,Z2651⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1191 87),(R Z5216 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u102 Z2086 102),Z5810,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2844,(R Z7503 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z449 65),Z4262,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5375,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6732 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2994,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z753,Z4536,Z753,Z753⟩,⟨(R u92 Z1662 92),Z5603,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2514 113),Z6947,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3211⟩,⟨⟨(R u92 Z1026 92),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1889,(R (R Z5700 u27 27) u91 91),Z1889,Z1889⟩,⟨Z2676,(R Z7299 u16 16),Z2676,Z2676⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5143 u78 78),Z1077,Z1077⟩,⟨(R u102 Z1985 102),Z5738,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R (R Z2759 u22 22) u38 38),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1236 87),(R (R Z5257 u27 27) u91 91),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2205,Z5984,Z2205,Z2205⟩,⟨Z2889,(R (R Z7631 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4430,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1515,(R Z5442 u22 22),Z1515,Z1515⟩,⟨(R u109 Z2328 109),(R Z6784 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z883,Z4608,Z883,Z883⟩,⟨(R u102 Z1775 102),Z5646,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2551 113),(R Z7056 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,(R Z5172 u78 78),Z1136,Z1136⟩,⟨Z2021,Z5757,Z2021,Z2021⟩,⟨(R u102 Z2780 102),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u87 Z340 87),Z3882,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1307,Z5282,Z1307,Z1307⟩,⟨(R u107 Z2229 107),Z6296,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2953,Z7678,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4478 u27 27) u91 91),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1569 u78 78),(R Z5463 u22 22),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6834,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4718,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1849,(R (R Z5663 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R Z7177 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1179 87),(R Z5190 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u8 Z2058 8),Z5780,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2821,(R Z7459 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z369 8),(R Z4172 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u92 Z1345 92),Z5350,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2247 43),(R (R Z6672 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2979,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4501 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5507 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2486 u128 128),Z6889,(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z1005,(R Z5071 u78 78),Z1005,Z1005⟩,⟨Z1877,(R (R Z5688 u27 27) u91 91),Z1877,Z1877⟩,⟨Z2663,(R (R Z7247 u64 64) u128 128),Z2663,Z2663⟩,Z3495⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3811,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1195 87),(R (R Z5235 u27 27) u91 91),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2100 u72 72),Z5852,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2852,Z7517,Z2852,Z2852⟩⟩,⟨⟨Z469,Z4276,Z469,Z469⟩,⟨(R u92 (R Z1461 u91 91) 92),Z5379,(R u92 (R Z1461 u91 91) 92),(R u92 (R Z1461 u91 91) 92)⟩,⟨(R u45 Z2309 45),(R Z6739 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2998,(R (R Z7822 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z774,Z4562,Z774,Z774⟩,⟨Z1678,Z5611,Z1678,Z1678⟩,⟨(R u113 Z2518 113),Z6976,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u92 Z1030 92),(R Z5124 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1913 u38 38),(R (R Z5704 u27 27) u91 91),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2680,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2680,Z2680⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1123,(R Z5147 u78 78),Z1123,Z1123⟩,⟨(R u102 Z1990 102),Z5743,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u102 Z2768 102),(R (R Z7367 u16 16) u30 30),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1253 u72 72),Z5265,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2213 43),(R Z6040 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),Z7637,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4454,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1546,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1546,Z1546⟩,⟨(R u45 Z2333 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3080⟩,⟨⟨Z907,Z4676,Z907,Z907⟩,⟨Z1784,Z5650,Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R Z5176 u78 78),Z1140,Z1140⟩,⟨Z2032,Z5768,Z2032,Z2032⟩,⟨Z2792,Z7406,Z2792,Z2792⟩⟩,⟨⟨Z344,Z3886,Z344,Z344⟩,⟨Z1327,Z5302,Z1327,Z1327⟩,⟨(R u107 Z2234 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2959,(R (R Z7684 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z618,(R (R Z4489 u27 27) u91 91),Z618,Z618⟩,⟨Z1576,(R Z5480 u22 22),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u87 Z968 87),Z4728,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1858,(R (R Z5668 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7186 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3454⟩⟩,⟨⟨⟨Z113,Z3763,Z113,Z113⟩,⟨(R u87 Z1183 87),Z5198,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2068 8),Z5785,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2829 87),(R (R Z7473 u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4188 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u92 Z1349 92),(R (R Z5356 u27 27) u91 91),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2270 107),(R Z6715 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2986,(R Z7785 u30 30),Z2986,Z2986⟩⟩,⟨⟨Z724,(R (R Z4505 u27 27) u91 91),Z724,Z724⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5591 u27 27) u91 91),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),Z6909,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3202⟩,⟨⟨(R u92 Z1017 92),(R Z5082 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1881,(R (R Z5692 u27 27) u91 91),Z1881,Z1881⟩,⟨Z2667,Z7270,Z2667,Z2667⟩,Z3501⟩⟩,⟨⟨⟨Z177,Z3818,Z177,Z177⟩,⟨(R u87 Z1199 87),Z5244,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5860,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2863,(R (R Z7545 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z488 76),(R Z4320 u22 22),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1490 u30 30),Z5399,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2313 109),Z6756,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3007 43),Z7834,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u76 Z810 76),Z4574,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5616,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R (R Z6991 u64 64) u128 128),Z2522,Z2522⟩,(R Z3258 u128 128)⟩,⟨⟨Z1034,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1034,Z1034⟩,⟨(R u109 Z1931 109),Z5708,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2693 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z5154 u78 78),Z1127,Z1127⟩,⟨(R u102 Z1994 102),Z5748,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2772 102),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u8 Z258 8),Z3873,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1286,Z5271,Z1286,Z1286⟩,⟨(R u43 Z2221 43),(R Z6240 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2930 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u76 Z596 76),Z4460,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1552,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1552,Z1552⟩,⟨(R u109 Z2356 109),Z6801,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u92 Z3094 92)⟩,⟨⟨Z922,Z4692,Z922,Z922⟩,⟨(R u107 Z1815 107),(R (R Z5654 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R (R Z7127 u64 64) u128 128),Z2574,Z2574⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R Z5180 u78 78),Z1144,Z1144⟩,⟨Z2046,Z5772,Z2046,Z2046⟩,⟨Z2804,(R Z7425 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z354 8),(R Z4124 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u92 Z1336 92),Z5310,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2238 107),Z6476,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2965,(R Z7703 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4493 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1601,(R Z5495 u22 22),Z1601,Z1601⟩,⟨(R Z2457 u16 16),(R (R Z6862 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 Z3145 109)⟩,⟨⟨Z990,(R Z5062 u78 78),Z990,Z990⟩,⟨Z1866,(R (R Z5673 u27 27) u91 91),Z1866,Z1866⟩,⟨Z2646,(R (R Z7201 u64 64) u128 128),Z2646,Z2646⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1187 87),(R Z5209 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z2078 102),Z5798,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2834,(R (R Z7485 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z434 65),Z4240,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5360 u27 27) u91 91),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u107 Z2274 107),Z6724,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2990,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4510 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5595 u27 27) u91 91),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6926 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1022,(R Z5087 u78 78),Z1022,Z1022⟩,⟨Z1885,(R (R Z5696 u27 27) u91 91),Z1885,Z1885⟩,⟨Z2672,(R (R Z7292 u64 64) u128 128),Z2672,Z2672⟩,Z3519⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3827,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1219,(R (R Z5248 u27 27) u91 91),Z1219,Z1219⟩,⟨Z2176,Z5864,Z2176,Z2176⟩,⟨Z2867,(R (R Z7566 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z500 76),(R Z4360 u22 22),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1494,Z5417,Z1494,Z1494⟩,⟨(R u109 Z2317 109),(R Z6767 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3031 107),(R (R Z7841 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4579,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5634,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z7014,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3263⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z5133 u27 27) u78 78) u91 91),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u102 Z1975 102),Z5713,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2718 113),(R Z7335 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1070 87),(R Z5138 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u102 Z1982 102),Z5720,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2734,(R Z7345 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z213 1),Z3848,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1229 87),(R (R Z5254 u27 27) u91 91),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2202,Z5872,Z2202,Z2202⟩,⟨Z2885,(R (R Z7617 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4422 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1510,(R Z5438 u22 22),Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R (R Z7848 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4586,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,Z5643,Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R Z5161 u78 78),Z1133,Z1133⟩,⟨Z2017,Z5754,Z2017,Z2017⟩,⟨(R u102 Z2777 102),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R Z1304 u91 91),Z5276,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2226 107),(R Z6276 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2947,Z7675,Z2947,Z2947⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4472 u27 27) u91 91),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1563,(R Z5459 u22 22),Z1563,Z1563⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6824,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z932,Z4708,Z932,Z932⟩,⟨(R u107 Z1830 107),(R (R Z5660 u27 27) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1176 87),(R Z5187 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2055,Z5777,Z2055,Z2055⟩,⟨Z2818,Z7436,Z2818,Z2818⟩⟩,⟨⟨(R u8 Z363 8),(R Z4146 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1341,Z5347,Z1341,Z1341⟩,⟨(R u43 Z2243 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2975,(R (R Z7726 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4498 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1612 87),(R Z5502 u22 22),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2483,(R (R Z6882 u64 64) u128 128),Z2483,Z2483⟩,Z3158⟩,⟨⟨Z999,(R Z5068 u78 78),Z999,Z999⟩,⟨Z1874,(R (R Z5678 u27 27) u91 91),Z1874,Z1874⟩,⟨Z2659,(R (R Z7237 u64 64) u128 128),Z2659,Z2659⟩,Z3488⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R u87 Z1192 87),(R Z5218 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u102 Z2087 102),Z5816,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2846,Z7507,Z2846,Z2846⟩⟩,⟨⟨Z455,Z4264,Z455,Z455⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5376,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2299 45),Z6733,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2995,(R (R Z7811 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z758,Z4541,Z758,Z758⟩,⟨(R u92 Z1663 92),Z5605,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2515 113),Z6954,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1027,(R Z5117 u78 78),Z1027,Z1027⟩,⟨Z1890,(R (R Z5701 u27 27) u91 91),Z1890,Z1890⟩,⟨Z2677,(R Z7301 u16 16),Z2677,Z2677⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1083 87),(R Z5144 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 Z1986 102),Z5740,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2762,(R (R Z7362 u16 16) u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1238,Z5258,Z1238,Z1238⟩,⟨Z2206,Z6012,Z2206,Z2206⟩,⟨(R Z2890 u128 128),(R (R Z7632 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4442,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1516,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1516,Z1516⟩,⟨Z2329,Z6786,Z2329,Z2329⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z904 u22 22),Z4612,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u102 Z1776 102),Z5647,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2552 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R Z5173 u78 78),Z1137,Z1137⟩,⟨Z2022,Z5758,Z2022,Z2022⟩,⟨Z2782,Z7399,Z2782,Z2782⟩⟩,⟨⟨Z341,Z3883,Z341,Z341⟩,⟨Z1315,Z5293,Z1315,Z1315⟩,⟨(R u107 Z2230 107),Z6304,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2956,Z7679,Z2956,Z2956⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z4480 u27 27) u91 91),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R Z1571 u78 78),(R Z5476 u22 22),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6838 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4720,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1850,(R (R Z5665 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1180 87),(R Z5192 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2059 8),Z5781,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2822 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4174 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u92 Z1346 92),(R (R Z5352 u27 27) u91 91),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2248 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,(R Z7782 u30 30),Z2983,Z2983⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4502 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1621 u91 91),(R (R Z5587 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2490 49),(R Z6892 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z1008,(R Z5072 u78 78),Z1008,Z1008⟩,⟨Z1878,(R (R Z5689 u27 27) u91 91),Z1878,Z1878⟩,⟨Z2664,(R Z7260 u30 30),Z2664,Z2664⟩,Z3496⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3813,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1196 87),Z5236,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5854,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R Z7532 u30 30),Z2853,Z2853⟩⟩,⟨⟨Z477,Z4292,Z477,Z477⟩,⟨Z1466,Z5380,Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,(R (R Z7826 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z775,Z4566,Z775,Z775⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5613,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z6977,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3237⟩,⟨⟨Z1031,(R Z5125 u78 78),Z1031,Z1031⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5705 u27 27) u91 91),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u49 Z2682 49),(R Z7308 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,(R Z5150 u78 78),Z1124,Z1124⟩,⟨(R u102 Z1991 102),Z5744,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2769,(R (R Z7368 u16 16) u30 30),Z2769,Z2769⟩⟩,⟨⟨Z244,Z3864,Z244,Z244⟩,⟨Z1254,Z5267,Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R (R Z6098 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z592 76),Z4456,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1547,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1547,Z1547⟩,⟨(R u45 Z2335 45),Z6794,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u92 Z3082 92)⟩,⟨⟨(R Z908 u22 22),Z4680,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u43 Z1789 43),Z5651,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z7109 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R Z5177 u78 78),Z1141,Z1141⟩,⟨Z2041,Z5769,Z2041,Z2041⟩,⟨Z2793,Z7408,Z2793,Z2793⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z3926 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5307,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2235 107),Z6356,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2960,(R (R Z7686 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4490 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1582,(R Z5488 u22 22),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6856,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u87 Z969 87),Z4732,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1859,(R (R Z5669 u27 27) u91 91),Z1859,Z1859⟩,⟨Z2628,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1184 87),Z5199,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u8 Z2069 8),Z5786,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2831 87),(R (R Z7478 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4206 u27 27) u91 91),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1351,(R (R Z5357 u27 27) u91 91),Z1351,Z1351⟩,⟨(R u107 Z2271 107),Z6717,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2987,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4506 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5592 u27 27) u91 91),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3203⟩,⟨⟨Z1018,(R Z5083 u78 78),Z1018,Z1018⟩,⟨Z1882,(R (R Z5693 u27 27) u91 91),Z1882,Z1882⟩,⟨Z2669,(R (R Z7271 u64 64) u128 128),Z2669,Z2669⟩,Z3506⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3823,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1200 87),Z5245,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5861,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2864 u64 64),(R (R Z7556 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4322 u22 22) u27 27) u91 91),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1491 u30 30),Z5404,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2314 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R (R Z7836 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z813,Z4575,Z813,Z813⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5621,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7003 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u92 Z1035 92),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u102 Z1970 102),Z5710,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2694 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R Z5155 u78 78),Z1128,Z1128⟩,⟨(R u102 Z1995 102),Z5749,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2773,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3874,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1287,Z5272,Z1287,Z1287⟩,⟨(R u43 Z2222 43),(R Z6248 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),Z7665,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4464,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨Z1554,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1554,Z1554⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6803,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u92 Z3098 92)⟩,⟨⟨Z926,Z4696,Z926,Z926⟩,⟨(R u107 Z1818 107),(R (R Z5656 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z7139 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R Z5182 u78 78),Z1145,Z1145⟩,⟨Z2047,Z5773,Z2047,Z2047⟩,⟨(R Z2809 u23 23),Z7428,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4128 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u92 Z1337 92),Z5312,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2239 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2966,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2966,Z2966⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4494 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1602,(R Z5496 u22 22),Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u109 Z3147 109)⟩,⟨⟨Z992,(R Z5063 u78 78),Z992,Z992⟩,⟨Z1867,(R (R Z5674 u27 27) u91 91),Z1867,Z1867⟩,⟨Z2647,(R Z7206 u30 30),Z2647,Z2647⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1188 87),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2080,Z5799,Z2080,Z2080⟩,⟨Z2840,(R (R Z7487 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z437 65),Z4248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1452 92),(R (R Z5361 u27 27) u91 91),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6726,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2991,(R Z7791 u30 30),Z2991,Z2991⟩⟩,⟨⟨Z750,(R (R Z4512 u27 27) u91 91),Z750,Z750⟩,⟨(R u92 Z1652 92),(R (R Z5596 u27 27) u91 91),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2510 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u92 Z1023 92),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1886,(R (R Z5697 u27 27) u91 91),Z1886,Z1886⟩,⟨Z2673,(R Z7293 u16 16),Z2673,Z2673⟩,Z3521⟩⟩,⟨⟨⟨Z194,Z3829,Z194,Z194⟩,⟨(R u8 Z1220 8),(R (R Z5249 u27 27) u91 91),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2177,Z5865,Z2177,Z2177⟩,⟨Z2870,Z7573,Z2870,Z2870⟩⟩,⟨⟨(R u76 Z501 76),(R Z4364 u22 22),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1495,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1495,Z1495⟩,⟨(R u109 Z2320 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3033 107),(R (R Z7842 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4581,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1756 u38 38),Z5635,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2527 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3317⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5134 u27 27) u78 78) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u102 Z1976 102),Z5714,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2719 113),(R Z7337 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1072 87),(R Z5139 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z1983 102),Z5735,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2736,(R Z7347 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1231 87),(R (R Z5255 u27 27) u91 91),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2203,(R Z5968 u16 16),Z2203,Z2203⟩,⟨(R Z2887 u128 128),(R (R Z7622 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4423 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1513,(R Z5439 u22 22),Z1513,Z1513⟩,⟨(R u109 Z2326 109),Z6779,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3073 u64 64),(R (R Z7850 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z5644,Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R Z5163 u78 78),Z1134,Z1134⟩,⟨Z2018,Z5755,Z2018,Z2018⟩,⟨Z2778,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z302 8),Z3880,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1305,Z5280,Z1305,Z1305⟩,⟨(R u107 Z2227 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2949,Z7676,Z2949,Z2949⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z4474 u27 27) u91 91),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R Z1566 u78 78),(R Z5460 u22 22),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6828 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z933,Z4712,Z933,Z933⟩,⟨Z1833,(R (R Z5661 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1177 87),(R Z5188 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u8 Z2056 8),Z5778,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2819,(R (R Z7443 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z365 8),(R Z4166 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1342,Z5348,Z1342,Z1342⟩,⟨(R u43 Z2244 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2976,(R (R Z7732 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4499 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1613 87),(R Z5503 u22 22),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2484 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3163⟩,⟨⟨Z1001,(R Z5069 u78 78),Z1001,Z1001⟩,⟨Z1875,(R (R Z5679 u27 27) u91 91),Z1875,Z1875⟩,⟨Z2660,(R Z7239 u30 30),Z2660,Z2660⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R u87 Z1193 87),(R Z5219 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u102 Z2089 102),Z5845,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2847,(R (R Z7511 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z459,(R (R Z4265 u27 27) u91 91),Z459,Z459⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5377,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u45 Z2300 45),Z6736,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,(R (R Z7814 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z772,Z4542,Z772,Z772⟩,⟨(R u92 Z1668 92),Z5607,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2516 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1028,(R Z5120 u78 78),Z1028,Z1028⟩,⟨(R u45 Z1904 45),(R (R Z5702 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2678,(R Z7302 u16 16),Z2678,Z2678⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,(R Z5145 u78 78),Z1093,Z1093⟩,⟨(R u102 Z1987 102),Z5741,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u102 Z2763 102),(R (R Z7364 u16 16) u30 30),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1240,Z5263,Z1240,Z1240⟩,⟨(R u43 Z2210 43),(R (R Z6026 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2892 u128 128),(R Z7634 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4448,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1517,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1517,Z1517⟩,⟨(R u45 Z2330 45),Z6788,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z905 u22 22),Z4616,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1777,Z5648,Z1777,Z1777⟩,⟨(R u113 Z2553 113),(R Z7060 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3343⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,(R Z5174 u78 78),Z1138,Z1138⟩,⟨Z2028,Z5759,Z2028,Z2028⟩,⟨Z2787,Z7400,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z342 87),Z3884,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1316,Z5300,Z1316,Z1316⟩,⟨(R u107 Z2232 107),Z6332,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2957,(R (R Z7681 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z4486 u27 27) u91 91),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1572,(R Z5477 u22 22),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6850 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z959 u23 23),Z4724,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1853,(R (R Z5666 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z7180 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1181 87),(R (R Z5196 u27 27) u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2066,Z5783,Z2066,Z2066⟩,⟨(R u87 Z2823 87),Z7466,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4180 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u92 Z1347 92),(R (R Z5353 u27 27) u91 91),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2250 43),(R (R Z6710 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2984,(R Z7783 u30 30),Z2984,Z2984⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4503 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1625,(R (R Z5588 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u49 Z2491 49),Z6895,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z1015 u28 28),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1879,(R (R Z5690 u27 27) u91 91),Z1879,Z1879⟩,⟨Z2665,(R Z7263 u30 30),Z2665,Z2665⟩,Z3498⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3816,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1197 87),Z5241,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5855,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,(R Z7534 u30 30),Z2856,Z2856⟩⟩,⟨⟨Z478,Z4299,Z478,Z478⟩,⟨Z1477,Z5381,Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z6750,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3002 43),(R (R Z7832 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z776,Z4568,Z776,Z776⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5614,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3248⟩,⟨⟨(R u92 Z1032 92),(R Z5126 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5706 u27 27) u91 91),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u49 Z2687 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R Z5151 u78 78),Z1125,Z1125⟩,⟨(R u102 Z1992 102),Z5745,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u102 Z2770 102),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R Z1275 u27 27),Z5268,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2217 43),(R (R Z6232 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2924 113),(R Z7654 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4457,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1549,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1549,Z1549⟩,⟨(R u45 Z2336 45),Z6795,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u92 Z3087 92)⟩,⟨⟨Z920,Z4684,Z920,Z920⟩,⟨(R u43 Z1792 43),Z5652,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),Z7112,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R Z5178 u78 78),Z1142,Z1142⟩,⟨Z2043,Z5770,Z2043,Z2043⟩,⟨Z2795,(R (R Z7410 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z346 87),Z3962,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u92 Z1334 92),Z5308,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2236 107),Z6384,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2962,(R (R Z7687 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4491 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1588,(R Z5491 u22 22),Z1588,Z1588⟩,⟨Z2435,Z6858,Z2435,Z2435⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z986 u91 91),(R Z5057 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1862,(R (R Z5670 u27 27) u91 91),Z1862,Z1862⟩,⟨Z2634,(R Z7193 u30 30),Z2634,Z2634⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1185 87),Z5204,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z2076 102),Z5787,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u87 Z2832 87),Z7480,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4208 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,(R (R Z5358 u27 27) u91 91),Z1352,Z1352⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6719,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2988,(R Z7787 u30 30),Z2988,Z2988⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4507 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5593 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6920 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1019,(R Z5084 u78 78),Z1019,Z1019⟩,⟨Z1883,(R (R Z5694 u27 27) u91 91),Z1883,Z1883⟩,⟨Z2670,(R (R Z7282 u64 64) u128 128),Z2670,Z2670⟩,Z3515⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3825,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1201,Z5246,Z1201,Z1201⟩,⟨Z2155,Z5862,Z2155,Z2155⟩,⟨(R Z2865 u64 64),Z7558,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z495,(R (R (R Z4324 u22 22) u27 27) u91 91),Z495,Z495⟩,⟨Z1492,Z5408,Z1492,Z1492⟩,⟨(R u109 Z2315 109),(R Z6764 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),Z7837,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u76 Z822 76),Z4576,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1731,Z5624,Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z7004 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1038,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1038,Z1038⟩,⟨(R u102 Z1972 102),Z5711,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2708 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3665,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5156 u78 78),Z1129,Z1129⟩,⟨Z2006,Z5750,Z2006,Z2006⟩,⟨(R u102 Z2774 102),(R Z7383 u16 16),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3875,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1290,Z5273,Z1290,Z1290⟩,⟨(R u43 Z2223 43),(R (R Z6260 u16 16) u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4468,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1556,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1556,Z1556⟩,⟨(R u109 Z2358 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z927,Z4700,Z927,Z927⟩,⟨(R u107 Z1819 107),(R (R Z5657 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z5184 u78 78),Z1146,Z1146⟩,⟨Z2048,Z5774,Z2048,Z2048⟩,⟨(R Z2810 u23 23),Z7429,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z357 8),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1338,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1338,Z1338⟩,⟨(R u107 Z2240 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2971,Z7710,Z2971,Z2971⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4495 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1606 87),(R Z5498 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6875,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u109 Z3150 109)⟩,⟨⟨Z993,(R Z5064 u78 78),Z993,Z993⟩,⟨Z1869,(R (R Z5675 u27 27) u91 91),Z1869,Z1869⟩,⟨Z2648,Z7210,Z2648,Z2648⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1189 87),(R Z5211 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2081,Z5801,Z2081,Z2081⟩,⟨Z2841,(R (R Z7488 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),Z4250,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5362 u27 27) u91 91),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u107 Z2276 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2992,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z751,Z4514,Z751,Z751⟩,⟨(R u92 Z1656 92),(R (R Z5597 u27 27) u91 91),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2512 113),Z6939,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3209⟩,⟨⟨(R u92 Z1024 92),(R (R Z5098 u22 22) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1887,(R (R Z5698 u27 27) u91 91),Z1887,Z1887⟩,⟨Z2674,(R Z7296 u16 16),Z2674,Z2674⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1221 8),(R (R Z5251 u27 27) u91 91),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2178,Z5866,Z2178,Z2178⟩,⟨Z2872,(R (R Z7587 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z505,(R Z4366 u22 22),Z505,Z505⟩,⟨Z1497,(R Z5432 u22 22),Z1497,Z1497⟩,⟨(R u109 Z2322 109),(R Z6771 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),Z7843,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4582,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1768 102),Z5637,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2528 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3318⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5135 u27 27) u78 78) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u102 Z1979 102),Z5715,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2720 113),(R Z7338 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32187 ok32187)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s29489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 57349) (lf 57349)) (node (lf 1946329101) (lf 7084306408210998558736) (lf 1946329101) (lf 1946329101)) (node (lf 140200686117023) (lf 1080980470345105492) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 122609505796152) (lf 1040479) (lf 1040479))) (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 8264898033328603856920) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 8855355999663247949896) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 792721504743063564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593089371192508422) (lf 3506557) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819243179) (lf 12214255644) (lf 12819243179) (lf 12819243179)) (node (lf 53331750412361) (lf 950340894765252622) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 8560036937906308562980) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944596496389) (lf 954870333990141982) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 778263) (lf 1004410480049553444) (lf 778263) (lf 778263)) (lf 2023655))) (node (node (node (lf 1335435) (lf 3473695) (lf 1335435) (lf 1335435)) (node (lf 8191210140627843104918) (lf 123154966773776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115624206496) (lf 116560447045686) (lf 106115624206496) (lf 106115624206496)) (node (lf 843877) (lf 1062965523690389572) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3359055) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061861) (lf 9297978751853001097240) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772262603) (lf 116009215262728) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 130851279847436) (lf 15638012073) (lf 15638012073))) (node (node (lf 13892706439) (lf 9663963152) (lf 13892706439) (lf 13892706439)) (node (lf 16040386703) (lf 900825483422728220) (lf 16040386703) (lf 16040386703)) (node (lf 114912858317001) (lf 1062972117136277518) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 96768163708966) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954846693886673028) (lf 918841538581725238) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65424767508531) (lf 8264952085320225423400) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385289) (lf 1004417077253636134) (lf 5973385289) (lf 5973385289)) (lf 17114816755))) (node (node (node (lf 9463472261) (lf 3162411) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453079192) (lf 8265069165716397735952) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115941660810297348) (lf 123158993305676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 15973736558) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3440987) (lf 13624254603) (lf 13624254603)) (node (lf 128104447385737) (lf 7822320290746845429784) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 1044957718224109576) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930661) (lf 7674638249566820237332) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 88520417992845) (lf 13087473688) (lf 88520417992845) (lf 88520417992845)) (node (lf 11216124835161333628944) (lf 1080980466318344220) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132506252353737) (lf 1044951121959649300) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 107763951239216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159251) (lf 16913031292) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9298023796645367906344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 14161362986) (lf 1810643) (lf 1810643)) (lf 1148555359906676926))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 99517413531813) (lf 1143997876691763224) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 139654889193596) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 6494001586253917896712) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 954855485616750620) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 116007872430092) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 936845490254381104) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674638247921714299016) (lf 109964249595932) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751733905) (lf 7379508364282998194206) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728659) (lf 122608701145156) (lf 1728659) (lf 1728659)) (node (lf 2072757) (lf 129755123646526) (lf 2072757) (lf 2072757))) (node (node (lf 720660063086346376) (lf 6198790635077291409424) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8389140509) (lf 918833291573428276) (lf 8389140509) (lf 8389140509)) (node (lf 8389402717) (lf 1071979318672736304) (lf 8389402717) (lf 8389402717)) (lf 3178765)))) (node (node (node (node (lf 155659) (lf 3408153) (lf 155659) (lf 155659)) (node (lf 34636696838159) (lf 8264898028930557345808) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 112162266251316) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 130856044576824) (lf 2089183) (lf 2089183))) (node (node (lf 110510650499207) (lf 3293509) (lf 110510650499207) (lf 110510650499207)) (node (lf 8486322021408760414342) (lf 954857689203769368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035209) (lf 8265069198701746569292) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 10738565132) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113809185431691) (lf 3441023) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040468647) (lf 927841584031383580) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412305) (lf 950350790370050062) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773485263) (lf 8560081973902582349860) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801155093) (lf 810740302842593320) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 7379562407478526738462) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038938879508502) (lf 1062965521542905892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783975))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 7379562399781945344016) (lf 88521357598865) (lf 88521357598865)) (node (lf 581699) (lf 139650191573046) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1062965524495695952) (lf 942187) (lf 942187))) (node (node (lf 7379454313395251101828) (lf 3539279) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 113259898847256) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 950350789967396872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 936826793187803150) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071953479747289230) (lf 1080969471201902620) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573321) (lf 116009215361044) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 11140530214) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 105564391079976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973286937) (lf 1062972118746890278) (lf 5973286937) (lf 5973286937)) (lf 1711436586065690716))) (node (node (node (lf 10000375941) (lf 3309867) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 756688302966538264) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 123159127523406) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 1044928033423917192) (lf 864777994168942620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960662733) (lf 14161084424) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091627) (lf 936830091722686484) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114908697059465) (lf 954870333587488792) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686381) (lf 1135039055815114780) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966728) (lf 1071972719723921428) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919390896) (lf 130853695766576) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6715326495144419672198) (lf 900827140743299136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 8265042157312772997160) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 116010288349232) (lf 1827019) (lf 1827019)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3178813) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 6715326495137909162008) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165191) (lf 8265060184905422045248) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 792708304966385672) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 3441009) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125901) (lf 100067101294620) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858300615) (lf 950367282910494732) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007368016167116) (lf 127554087092280) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3422724115) (lf 123158389325852) (lf 3422724115) (lf 3422724115)) (node (lf 8855301943827363070096) (lf 8855247890182446678046) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12544200349672429731908) (lf 129756533358700) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980418741) (lf 114362363281476) (lf 16980418741) (lf 16980418741))) (node (node (lf 87971199090824) (lf 756683904920027152) (lf 87971199090824) (lf 87971199090824)) (node (lf 173731159113756) (lf 1144013272942362676) (lf 173731159113756) (lf 173731159113756)) (node (lf 6241820701) (lf 122607492333618) (lf 6241820701) (lf 6241820701)) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777367054) (lf 11543904272) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592305) (lf 131953475846196) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738600517712) (lf 950373883335802942) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84122371432581) (lf 3424585) (lf 84122371432581) (lf 84122371432581)) (node (lf 22542605918217) (lf 7084360455804573614104) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747592) (lf 116007872749580) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 882782497342423052) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671497359) (lf 1597475) (lf 10671497359) (lf 10671497359)) (node (lf 12819194023) (lf 13422362652) (lf 12819194023) (lf 12819194023)) (node (lf 44535388905489) (lf 1004399483456716814) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 855774093315080228) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371454885892) (lf 112163273670732) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 99517816152213) (lf 8855301933377975222302) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827015) (lf 950356289538883622) (lf 1827015) (lf 1827015)) (lf 2015464))) (node (node (node (lf 2483101701) (lf 3326245) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954577) (lf 7527172381168909221904) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663171) (lf 116561118134336) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1062977070374420584) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3473749) (lf 1138699) (lf 1138699)) (node (lf 57727649128457) (lf 138548666662936) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 950357387037261832) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 792721505279934484) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 1080971122617221136) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416572945) (lf 1135017065582231580) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573265) (lf 950356288330924052) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 97868346441776) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2080563219) (lf 13826023502) (lf 2080563219) (lf 2080563219)) (node (lf 105015642841255) (lf 123156577386536) (lf 105015642841255) (lf 105015642841255)) (node (lf 680011) (lf 1004399485335765034) (lf 680011) (lf 680011)) (lf 14093884496544902529118))) (node (node (node (lf 13221666949) (lf 3244337) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 10200776728) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 123159530176596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 81372987424776) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887580933094851559428) (lf 3539297) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 163830118498314) (lf 954849988058529820) (lf 163830118498314) (lf 163830118498314)) (node (lf 8707854109071898132676) (lf 1004384090159480844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 130851816718356) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97317584773261) (lf 98966985670684) (lf 97317584773261) (lf 97317584773261)) (node (lf 12953460881) (lf 92369580261406) (lf 12953460881) (lf 12953460881)) (node (lf 8855446076609906933904) (lf 122606687879206) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023667) (lf 1062957271447273528) (lf 2023667) (lf 2023667))) (node (node (lf 10330573011789929414664) (lf 1135017070347386952) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638497305) (lf 7822347321140702724136) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 1004410480854859824) (lf 2056403) (lf 2056403)) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3309885) (lf 13356032135) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 8264852997332330070040) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 936823494652919816) (lf 6912794663) (lf 6912794663))) (node (node (lf 17043571204107) (lf 3252619) (lf 17043571204107) (lf 17043571204107)) (node (lf 130303739076749) (lf 131952938975260) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297806) (lf 1044951121422778380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574827) (lf 13154648132) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 810737553727979550) (lf 10403094675) (lf 10403094675)) (node (lf 11289920812058490978322) (lf 7379517371482252951582) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 990909030104334484) (lf 1826976) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 130855843250256) (lf 2023543) (lf 2023543))) (node (node (lf 1946378251) (lf 900799095143366672) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956063) (lf 13691617356) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 1044951123972915250) (lf 15101305045) (lf 15101305045)) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 105014166282395) (lf 105562780467216) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115624206496) (lf 8265006135112823734324) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709958095056) (lf 1071979319612260414) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110511187370117) (lf 3342667) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128487) (lf 8264952076524132401176) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181295691) (lf 1004379691844468744) (lf 7181295691) (lf 7181295691)) (node (lf 15638241481) (lf 7674701295563557027852) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 878288798419763216) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040583339) (lf 15033171996) (lf 16040583339) (lf 16040583339)) (node (lf 62128917192777) (lf 1004407180038225934) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 114360215797796) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517749035156) (lf 6715425583125804515368) (lf 99517749035156) (lf 99517749035156)) (node (lf 1630359) (lf 122606687027238) (lf 1630359) (lf 1630359)) (lf 8523833451))) (node (node (node (lf 4630618117) (lf 3260711) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454617) (lf 8855337954478412857360) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 139650862661696) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892547) (lf 1071986467847127148) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3424599) (lf 5033287691) (lf 5033287691)) (node (lf 128104447402149) (lf 7600923333064909127704) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 1004407179635572744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 10738630676) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750796) (lf 89620398440472) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1369129474381381648) (lf 1135019264605519900) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912724066449) (lf 950363984912433172) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107217) (lf 11811618864) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671562903) (lf 16107724912) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161190) (lf 7379562412976084877352) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 614427) (lf 1004417077522071594) (lf 614427) (lf 614427)) (lf 115457101795695841518534718))) (node (node (node (lf 1006706695) (lf 3227955) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927599102173218) (lf 927825091356753944) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5302198343) (lf 131956428636256) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 6493992579054663139336) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3211625) (lf 112709673787531) (lf 112709673787531)) (node (lf 1342130965958639626) (lf 864783491727163420) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854107422429315212) (lf 1004396184787566604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 11007164452) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114910844559497) (lf 1335324) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318390276241) (lf 9297915704756752678942) (lf 97318390276241) (lf 97318390276241)) (node (lf 679955) (lf 14161281080) (lf 679955) (lf 679955)) (node (lf 1990837) (lf 13959299128) (lf 1990837) (lf 1990837))) (node (node (lf 88520954929301) (lf 1144026468625399884) (lf 88520954929301) (lf 88520954929301)) (node (lf 11511025036863824265240) (lf 9298167911833444024360) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056347) (lf 1044957720908464176) (lf 2056347) (lf 2056347)) (lf 3178761))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144904496058220550) (lf 6715371531134182948888) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 9298167925027583557696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 720654015100207116) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907596) (lf 900818886352863260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523156041) (lf 1071972719187050508) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 15973220462) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 1089971177462849698) (lf 109961766567966) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 680007) (lf 116009483042852) (lf 680007) (lf 680007)) (lf 8523800631)) (node (node (lf 10671579275) (lf 6198817656675055681552) (lf 10671579275) (lf 10671579275)) (node (lf 106115691372703) (lf 16107536496) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 122608297689144) (lf 16980353229) (lf 16980353229)) (lf 3440913))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 7527028265980833103888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292319) (lf 100067638165556) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 127557509644344) (lf 778271) (lf 778271))) (node (node (lf 79791760605869319544422404) (lf 3178821) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282290311) (lf 9371702677753190219800) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 8265069196502723313736) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 882793497290637324) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067773902854) (lf 3359103) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879669903) (lf 864791188308672540) (lf 11879669903) (lf 11879669903)) (node (lf 62127843434569) (lf 116009215311886) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735759) (lf 91270471270436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004497941) (lf 1134996726899245086) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639475) (lf 131951999451166) (lf 3825639475) (lf 3825639475)) (node (lf 974919) (lf 950373881590972452) (lf 974919) (lf 974919)) (lf 2023607))) (node (node (node (lf 1597579) (lf 3490079) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843104910) (lf 131951059927056) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953452704) (lf 123157516910646) (lf 12953452704) (lf 12953452704)) (node (lf 876645) (lf 1062972120760156228) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 3408207) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 122606285029384) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 792721504877281294) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892837519) (lf 10939924496) (lf 13892837519) (lf 13892837519)) (node (lf 16040583311) (lf 918839882200645660) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573325) (lf 1071979316391034894) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 855775192826708006) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087250813074) (lf 954870335600754742) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638441930791) (lf 100066832859176) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385241) (lf 1044951123167608870) (lf 5973385241) (lf 5973385241)) (lf 17114816747))) (node (node (node (lf 10000343173) (lf 3195179) (lf 10000343173) (lf 10000343173)) (node (lf 1008911880453079184) (lf 8855364976076177129488) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747322053) (lf 131955086458956) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 720652915320127496) (lf 1990851) (lf 1990851))) (node (node (lf 10403045515) (lf 3318163) (lf 10403045515) (lf 10403045515)) (node (lf 792726454291169416) (lf 756691601501437980) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886871693) (lf 1062965519663857672) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662989) (lf 96766955749396) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 114908697059469) (lf 878307490654584856) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686313) (lf 1135023662652096540) (lf 11879686313) (lf 11879686313)) (node (lf 123709085524113) (lf 1044957719029415956) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 8560226095687728234544) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546503) (lf 17046683683) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558581) (lf 7527172394363048755240) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 14966669354) (lf 1810635) (lf 1810635)) (lf 1148553160883421374))) (node (node (node (lf 4765048839) (lf 3178809) (lf 4765048839) (lf 4765048839)) (node (lf 125905692598437) (lf 6198817661073102192664) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 8855337980866691924032) (lf 15503794375) (lf 15503794375)) (node (lf 1876165) (lf 747672308692598792) (lf 1876165) (lf 1876165))) (node (node (lf 112711552835717) (lf 3342701) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 1080956277062172700) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 122604942196748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 11812470832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638256168252850316) (lf 112163272884252) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132504104607913) (lf 7527082316872943042590) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 116012436684880) (lf 1744981) (lf 1744981)) (node (lf 1876181) (lf 130854635290686) (lf 1876181) (lf 1876181))) (node (node (lf 87971199107220) (lf 83572547584016) (lf 87971199107220) (lf 87971199107220)) (node (lf 8389042205) (lf 927840490828185652) (lf 8389042205) (lf 8389042205)) (node (lf 6510321693) (lf 14161412144) (lf 6510321693) (lf 6510321693)) (lf 3195149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 8855193839290336739344) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019871287656606) (lf 113261777895476) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826975) (lf 130856849883192) (lf 1826975) (lf 1826975))) (node (node (lf 92919001325703) (lf 3342661) (lf 92919001325703) (lf 92919001325703)) (node (lf 1384489) (lf 1008900884732313624) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 8855365009061525962828) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282128667113555558440) (lf 7674638245168773726220) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365063) (lf 3473791) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819243151) (lf 954863182198259740) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434513) (lf 1004393985898496014) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718443) (lf 96768029491236) (lf 17114718443) (lf 17114718443))) (node (node (lf 46731190509573) (lf 13087604776) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825639461) (lf 7527136360068471586846) (lf 3825639461) (lf 3825639461)) (node (lf 1728711) (lf 14161313828) (lf 1728711) (lf 1728711)) (lf 17114783927))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 7527136352371890192400) (lf 106113677910169) (lf 106113677910169)) (node (lf 614467) (lf 109964048269376) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1062972121565462608) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 116558433779736) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1004396184519131144) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 7674728318260832927758) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 878307490117713936) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176731369614) (lf 1135012667535654940) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178595529) (lf 950349691261059092) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 114360350015526) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080579607) (lf 13087801408) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855654) (lf 112161460944936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 1071979318001647654) (lf 761931) (lf 761931)) (lf 16980484317))) (node (node (node (lf 11074117765) (lf 3326251) (lf 11074117765) (lf 11074117765)) (node (lf 352291) (lf 94568200765464) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 131955220676686) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 720654014831771656) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044931881915957384) (lf 900806791724777500) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323533) (lf 14966390792) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 9932570644) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114909770817679) (lf 1080971123154092056) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953460905) (lf 1144046255204073500) (lf 12953460905) (lf 12953460905)) (node (lf 8265082710607389065360) (lf 14161182740) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367650955440) (lf 11945836594) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 918841539252813888) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 7600977385056530694184) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 122607358115888) (lf 2056415) (lf 2056415)) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3195197) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 86871619387416) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 8855355995265201438784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 7010555456314998652936) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3457393) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 1409052) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 1004410478438940684) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368015970476) (lf 1310776) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3422773267) (lf 131954482479132) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 9297969747952281223198) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 129757338665068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980287669) (lf 130855037943876) (lf 16980287669) (lf 16980287669))) (node (node (lf 1269787) (lf 94567663894544) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 12215222326) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 950363986925699122) (lf 8389369933) (lf 8389369933)) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1335429) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 98965710602256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356228145) (lf 138550545711156) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 1004417078864248894) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92918464454789) (lf 3457353) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241189) (lf 7379508360984463310872) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249731208) (lf 116010288668720) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257833) (lf 936825693676175372) (lf 15638257833) (lf 15638257833))) (node (node (lf 113810124972175) (lf 878285499884830736) (lf 113810124972175) (lf 113810124972175)) (node (lf 11476983951) (lf 13690830876) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192781) (lf 116008006647822) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 936838887815708708) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516071190675) (lf 12080021539) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170917) (lf 9298059819944828796958) (lf 12148170917) (lf 12148170917)) (node (lf 2023647) (lf 1004399485067329574) (lf 2023647) (lf 2023647)) (lf 2056315))) (node (node (node (lf 4630585349) (lf 3162407) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 7600959357463881646096) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1071984268823871592) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3490133) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999369) (lf 139648178307096) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 116007603994632) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 801728704534691860) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 1134996725959720976) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446953) (lf 1144024264971190300) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595473) (lf 1004399483859370004) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488242360368) (lf 855780690384846896) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080563207) (lf 14228414548) (lf 2080563207) (lf 2080563207)) (node (lf 105015642742935) (lf 131952670539816) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007699) (lf 122606955462698) (lf 1007699) (lf 1007699)) (lf 14093884496544902398014))) (node (node (node (lf 13221798021) (lf 3309873) (lf 13221798021) (lf 13221798021)) (node (lf 1400995) (lf 864774695634042904) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 131955623329876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 792721504474628104) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797105876965343236) (lf 3195235) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 163834346430498) (lf 1134993975837704220) (lf 163834346430498) (lf 163834346430498)) (node (lf 8117504253868195217548) (lf 116009215295500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 801730904363253796) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114909770817677) (lf 100066497314844) (lf 114909770817677) (lf 114909770817677)) (node (lf 16174817457) (lf 7600815249972386922526) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609772716176) (lf 122606956314666) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1990835) (lf 1044949469739221048) (lf 1990835) (lf 1990835))) (node (node (lf 10330573028832560988180) (lf 1144024269602144328) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 8265069178910537269288) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 950373882396278832) (lf 1728667) (lf 1728667)) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3162431) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 8855148807692109463576) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 8855392024062220468288) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1044909887320424456) (lf 16040927463) (lf 16040927463))) (node (node (lf 43431850270731) (lf 3449251) (lf 43431850270731) (lf 43431850270731)) (node (lf 792728653582860428) (lf 819754091852234780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125265038) (lf 1044957718492545036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574823) (lf 1062963872007028816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 878301993499017246) (lf 12013707411) (lf 12013707411)) (node (lf 100617462112403) (lf 7600878300367170224158) (lf 100617462112403) (lf 100617462112403)) (node (lf 729159) (lf 950350791846445092) (lf 729159) (lf 729159)) (node (lf 8523800691) (lf 130857453863016) (lf 8523800691) (lf 8523800691))) (node (node (lf 2080595987) (lf 1080943082922541072) (lf 2080595987) (lf 2080595987)) (node (lf 69823216672799) (lf 13825835086) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 1044957721042681906) (lf 15101305037) (lf 15101305037)) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1335431) (lf 1335431)) (node (lf 105014166282391) (lf 112159850332176) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953567408) (lf 9298023803242437673012) (lf 12953567408) (lf 12953567408)) (node (lf 1013431976714698912) (lf 14161526846) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 110512261111941) (lf 3375437) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833174537) (lf 9371756720948718764056) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 1004380791356112904) (lf 5302214667) (lf 5302214667)) (node (lf 15638241449) (lf 7674728317161321299980) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892706443) (lf 756683904920084496) (lf 13892706443) (lf 13892706443)) (node (lf 16040419471) (lf 16107044892) (lf 16040419471) (lf 16040419471)) (node (lf 53331750363153) (lf 1004417075643023374) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 792724797640802342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235077) (lf 1144021519816441908) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 98967321215016) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 950363986120392742) (lf 2023575) (lf 2023575)) (lf 17114833147))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454609) (lf 7600977371862391160848) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734143692805) (lf 116561655005256) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892515) (lf 1071986468652433516) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3490135) (lf 9597722763) (lf 9597722763)) (node (lf 128104447402121) (lf 7822284261949826400280) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344237589254090412032012) (lf 950367282642059272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 738671706507608084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750792) (lf 107212584484888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1369155863667154984) (lf 1144026463994478620) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132506252353741) (lf 1004407180440879124) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7674701315354766327856) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893319) (lf 16912449571) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161174) (lf 7527136365566029725736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007643) (lf 1044957720505810986) (lf 1007643) (lf 1007643)) (lf 140204578824383))) (node (node (node (lf 2617319431) (lf 3309875) (lf 2617319431) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 954846689523630104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528711) (lf 138553498501216) (lf 4899528711) (lf 4899528711)) (node (lf 15638241445) (lf 738665109437841416) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3342697) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234443) (lf 900812289282998300) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 950356287794053132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 936842191719497770) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114910844690577) (lf 548892) (lf 114910844690577) (lf 114910844690577)) (node (lf 106114751766673) (lf 810742501530304542) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 14966587448) (lf 1745107) (lf 1745107)) (node (lf 16980533429) (lf 15570108472) (lf 16980533429) (lf 16980533429))) (node (node (lf 84122774184073) (lf 1008922877850550356) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511056563710483300376) (lf 819754099771097140) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9224371956932425629850) (lf 1062965522348212272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529))) (node (node (node (lf 40134926016521) (lf 3440961) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282306727) (lf 92369177608216) (lf 12282306727) (lf 12282306727)) (node (lf 110514274869385) (lf 9298239982621621616704) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 78074720927756) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062944631225090188) (lf 918833285130780700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 1071979316256817164) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 6494001601647080685604) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 15944596496403) (lf 878307491057238046) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 112160789856286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974931) (lf 122606552809508) (lf 974931) (lf 974931)) (lf 7986798647)) (node (node (lf 86871821664394) (lf 6641539514444890226704) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200686117047) (lf 16912842876) (lf 140200686117047) (lf 140200686117047)) (node (lf 1135030266232471756) (lf 116011630624824) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3457297))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 1302559) (lf 7600815242275805528080) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 105565196386356) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 127558314950712) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432583) (lf 3227973) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503646887) (lf 810742501127651352) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 8855365006862502707272) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 936836692819181580) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 87420906365067) (lf 3383707) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819243175) (lf 900819985864507420) (lf 12819243175) (lf 12819243175)) (node (lf 44535523123217) (lf 122606285078542) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114734831) (lf 792723698129174564) (lf 17114734831) (lf 17114734831))) (node (node (lf 46731190542357) (lf 1135014319085289502) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579221) (lf 138549069316126) (lf 31339638579221) (lf 31339638579221)) (node (lf 581655) (lf 1044951123033391140) (lf 581655) (lf 581655)) (lf 17114783987))) (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843072142) (lf 138548129792016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 131953610063926) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 1071972722945146948) (lf 942181) (lf 942181))) (node (node (lf 6198790635083801870468) (lf 3440975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772278987) (lf 950349690455752712) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 936836692953399310) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 9664225296) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 855780697633505422) (lf 927847081589604380) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178595533) (lf 14161133582) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 936839987327336486) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087049461892) (lf 12885426211) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638441930775) (lf 7084369471799921393704) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288969) (lf 1044957720237375526) (lf 6510288969) (lf 6510288969)) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3244331) (lf 11074084997) (lf 11074084997)) (node (lf 1008911880453030032) (lf 8855446040869469945872) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907840344261) (lf 138552156323916) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 6493884492663606050824) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 1044931881915957412) (lf 810734797835190300) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306155323589) (lf 1062972116733624328) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 801722101290909716) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520417992841) (lf 900827138058944536) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953460909) (lf 1080987063388209180) (lf 12953460909) (lf 12953460909)) (node (lf 132505178546321) (lf 1062965520469164052) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919587504) (lf 114361021104176) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12282224791) (lf 17046683715) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813337) (lf 7600959370658021179432) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 950357389721616432) (lf 2056413) (lf 2056413)) (lf 9408965512754617893054))) (node (node (node (lf 9597689991) (lf 3227961) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063557) (lf 774706007527112728) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 9298059838636526469184) (lf 13490512007) (lf 13490512007)) (node (lf 1876133) (lf 7010510420318724866056) (lf 1876133) (lf 1876133))) (node (node (lf 774698310208405636) (lf 3285391) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 1134999473395925020) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 950363984375562252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 97867272749106) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638256168252850312) (lf 116559171977244) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 132503030800529) (lf 7600869293167915466782) (lf 132503030800529) (lf 132503030800529)) (node (lf 48933972254741) (lf 122609506451536) (lf 48933972254741) (lf 48933972254741)) (node (lf 1876149) (lf 8707800059272789360708) (lf 1876149) (lf 1876149))) (node (node (lf 84122707067016) (lf 7084234350616960499728) (lf 84122707067016) (lf 84122707067016)) (node (lf 173727132581916) (lf 954862088592457780) (lf 173727132581916) (lf 173727132581916)) (node (lf 6241820749) (lf 14966718512) (lf 6241820749) (lf 6241820749)) (lf 3244301)))) (node (node (node (node (lf 1106053) (lf 3473689) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 9297915697060171284496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 116560312827956) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1728568) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370119) (lf 3375433) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786663461) (lf 6715425574329711493144) (lf 26940786663461) (lf 26940786663461)) (node (lf 936859236700815496) (lf 8855446073854818779212) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145191) (lf 96766418878476) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 16040583345) (lf 1135007169977434140) (lf 16040583345) (lf 16040583345)) (node (lf 53331750395977) (lf 1004396184921784334) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943823) (lf 801730897383931940) (lf 16040943823) (lf 16040943823))) (node (node (lf 46732801187861) (lf 98967590559796) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639445) (lf 7600923336363444011038) (lf 3825639445) (lf 3825639445)) (node (lf 2023635) (lf 14966620196) (lf 2023635) (lf 2023635)) (lf 16577781943))) (node (node (node (lf 872488965) (lf 3260709) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 8855301925681393827856) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 112163071557696) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1071979320820219984) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 3391829) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31339370061833) (lf 123155503644696) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710789) (lf 950356287525617672) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 114358739402766) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 900827137522073616) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176731336846) (lf 918844280247222300) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858284177) (lf 950350790772703252) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129454063665) (lf 114360618450986) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910023) (lf 13423370312) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 113260972589096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 14161330214) (lf 1007709) (lf 1007709)) (lf 139105000063196))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 810731499300290584) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 138552290541646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 78074452492296) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3490145) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044931881915941000) (lf 918821190502694940) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130305886822541) (lf 1004380791624548364) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 107762072190996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88520417976457) (lf 107212987154460) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879653521) (lf 1144052852273938460) (lf 11879653521) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 122606553661476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085497268139327664) (lf 114361155321906) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 31337759285257) (lf 954870336271843392) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 8265060171711282511912) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826971) (lf 1004407182319927344) (lf 1826971) (lf 1826971)) (lf 3227907))) (node (node (node (lf 11208351879) (lf 3244349) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 7084261376612771282968) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 8855365002464456196160) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 8560081958509419560968) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577765) (lf 112161729380380) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 950373879980359692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007367613317292) (lf 936853186835775550) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 82814444134824463330082835) (lf 138551552344092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11289650596080848748562) (lf 100066161770526) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 12544200349672429731860) (lf 130856850292846) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 15369674933) (lf 127557308317776) (lf 15369674933) (lf 15369674933))) (node (node (lf 2080612379) (lf 810727101253779472) (lf 2080612379) (lf 2080612379)) (node (lf 35738356211743) (lf 12886310976) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 950367285460631602) (lf 6241755165) (lf 6241755165)) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 88521357615255) (lf 8855247882485865283600) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362543153) (lf 139650057355316) (lf 4362543153) (lf 4362543153)) (node (lf 1585320401457348688) (lf 1044957721847988286) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110510650499205) (lf 3490121) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339370061863) (lf 7527082313574408159256) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 630578720192692232) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1062926485121597452) (lf 16175145189) (lf 16175145189))) (node (node (lf 13892722831) (lf 89619861569552) (lf 13892722831) (lf 13892722831)) (node (lf 16040419495) (lf 13825064988) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395921) (lf 122605076414478) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 1044925280483213348) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235091) (lf 12080930868) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170901) (lf 9298239963929923944478) (lf 12148170901) (lf 12148170901)) (node (lf 1826967) (lf 950357389050527782) (lf 1826967) (lf 1826967)) (lf 8523849851))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (node (lf 106113677861009) (lf 7822320286348798918672) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 131954281152576) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1071984269629177960) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3539285) (lf 2885787659) (lf 2885787659)) (node (lf 89464347826477860678582280) (lf 7379562404179991855128) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928820162573) (lf 122604673761288) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 87970862792724) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398537) (lf 1135014318145765392) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695639569) (lf 927853678659469340) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085556937) (lf 116008409301012) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312604388730732592) (lf 936845484885475376) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3691241495) (lf 14228676692) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 138549740404776) (lf 135802505322663) (lf 135802505322663)) (node (lf 679963) (lf 1004407181917274154) (lf 679963) (lf 679963)) (lf 14093884496544365527102))) (node (node (node (lf 7231862348606289805445) (lf 3326257) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 900803493189877784) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 138552693194836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 87970057486344) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797112474035109892) (lf 3228003) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1342130965958639626) (lf 819747494782369820) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707800064226900869260) (lf 950350790235832332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 90170691354660) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97317584773257) (lf 107214597963804) (lf 97317584773257) (lf 97317584773257)) (node (lf 16174686353) (lf 7822176178857304195102) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 116010289201200) (lf 1728595) (lf 1728595)) (node (lf 2072819) (lf 1062963868517138488) (lf 2072819) (lf 2072819))) (node (node (lf 10330573028832560988168) (lf 954875284275494988) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94298575369917379513745432) (lf 8855364989270316662824) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056395) (lf 1004417077924724784) (lf 2056395) (lf 2056395)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 10846928731713944436742) (lf 9297870665461944008728) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 9298113881832055013440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 9127264264) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (node (lf 1062946280693907620) (lf 12080021532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092016033906830) (lf 1062965519932293132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 13959954512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 10940039198) (lf 10403111059) (lf 10403111059)) (node (lf 133602945179827) (lf 9297978755151535980574) (lf 133602945179827) (lf 133602945179827)) (node (lf 974937) (lf 1004393987374891044) (lf 974937) (lf 974937)) (node (lf 7986896951) (lf 130857722298476) (lf 7986896951) (lf 7986896951))) (node (node (lf 2080595979) (lf 1134986279256293392) (lf 2080595979) (lf 2080595979)) (node (lf 1432213955031851062) (lf 14228488276) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 16980386013) (lf 1062965522482430002) (lf 16980386013) (lf 16980386013)) (lf 3375377)))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1597575) (lf 1597575)) (node (lf 105014166282383) (lf 113259361976336) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953567392) (lf 8855364995867386429492) (lf 12953567392) (lf 12953567392)) (node (lf 123709958095008) (lf 14966833214) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 92919001391241) (lf 3391821) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999399) (lf 100065759117336) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 950340894362599432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145161) (lf 107761535320076) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671480967) (lf 756683906732064784) (lf 10671480967) (lf 10671480967)) (node (lf 12819161231) (lf 16912449564) (lf 12819161231) (lf 12819161231)) (node (lf 62127843385361) (lf 1044951121556996110) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 7010555472807673069606) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136316053) (lf 13087719478) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930803) (lf 7379508369780556333096) (lf 34638441930803) (lf 34638441930803)) (node (lf 1108007568218308758) (lf 1004407181648838694) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 16980599027))) (node (node (node (lf 4630683653) (lf 3326247) (lf 4630683653) (lf 4630683653)) (node (lf 864779649745617040) (lf 8265060158517142978576) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55531042086981) (lf 138551887888456) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 15839420524) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3359067) (lf 10403029131) (lf 10403029131)) (node (lf 97318121808009) (lf 8855301930079440338968) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947084) (lf 1004417075240370184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 810737553325326360) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1369155862660448272) (lf 954876376337989660) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 123709085556881) (lf 950367283447365652) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 104465416306736) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282175639) (lf 16912769148) (lf 12282175639) (lf 12282175639)) (node (lf 1107986125593821334) (lf 8265006128515753967656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608356753915930) (lf 1062972119015325738) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1148555360443678942))) (node (node (node (lf 1543626759) (lf 3359031) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414891845003001860) (lf 1080947480969052184) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912860231) (lf 139653010145376) (lf 6912860231) (lf 6912860231)) (node (lf 1941733) (lf 8560027915313891016712) (lf 1941733) (lf 1941733))) (node (node (lf 95117487743109) (lf 3195245) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772000427) (lf 918826688060915740) (lf 15772000427) (lf 15772000427)) (node (lf 61028197556295) (lf 1004399483322499084) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091565) (lf 96767761121328) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6493974569610265067656) (lf 1597468) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 132504104607917) (lf 11544018974) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728707) (lf 122608298491966) (lf 1728707) (lf 1728707)) (node (lf 2072805) (lf 15972810808) (lf 2072805) (lf 2072805))) (node (node (lf 88520954929289) (lf 1144030866671910996) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362510365) (lf 12081004596) (lf 4362510365) (lf 4362510365)) (node (lf 6510321749) (lf 1062972119417978928) (lf 6510321749) (lf 6510321749)) (lf 3227913))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766215) (lf 7084306412609045069848) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035271) (lf 7600977402648716738632) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 7231790286609372577804) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794823) (lf 3416479) (lf 43432789794823) (lf 43432789794823)) (node (lf 1062946280693858444) (lf 954862082686615580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843434573) (lf 9395920908) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 747687701855387684) (lf 16175194347) (lf 16175194347))) (node (node (lf 46730922074131) (lf 900827138461597726) (lf 46730922074131) (lf 46730922074131)) (node (lf 1089970077883973778) (lf 113260301500446) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 679959) (lf 1004407181514620964) (lf 679959) (lf 679959)) (lf 2023667)) (node (node (lf 1946378261) (lf 86871082516496) (lf 1946378261) (lf 1946378261)) (node (lf 12953575583) (lf 17047060606) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 122608700391480) (lf 794719) (lf 794719)) (lf 3522833))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 90119) (lf 90119)) (node (lf 34636696870927) (lf 7822176171160722800656) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551833759) (lf 109963242962996) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 129756532932664) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454791) (lf 3260741) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503515783) (lf 11543969816) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 8855446071655795523656) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 1062937482385784844) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 11879637135) (lf 918834384642424860) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192783) (lf 950349690858405902) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 7010555471708161441828) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074117) (lf 1144021518340046878) (lf 46730922074117) (lf 46730922074117)) (node (lf 3557187621) (lf 139648580960286) (lf 3557187621) (lf 3557187621)) (node (lf 974871) (lf 1044957720103157796) (lf 974871) (lf 974871)) (lf 16577880247))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 8191210140077751713934) (lf 139647641436176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 138550679928886) (lf 565315) (lf 565315)) (node (lf 876647) (lf 14161576004) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 3457359) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 112160387203096) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 1004392885984198664) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 96766553096206) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 13087408144) (lf 1187857) (lf 1187857)) (node (lf 1071961176731369638) (lf 954868679756480540) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858316945) (lf 14966439950) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 1044926379994841126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087250813060) (lf 12886237248) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65425170178103) (lf 7822239234749645635624) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510288921) (lf 1062965521677123622) (lf 6510288921) (lf 6510288921)) (lf 8389615725))) (node (node (node (lf 13221568645) (lf 3260715) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 9298239956233342550032) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 116562057658446) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7231754255613330292744) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560081976655523119240) (lf 10603446300) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724033677) (lf 1071979315988381704) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429734148749317144652) (lf 97866467393556) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 97316511015049) (lf 918841536568459288) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 1135030259721961500) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353681) (lf 1062972117538930708) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 127555160834096) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 7822320299542938452008) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 1004400585250062384) (lf 1810587) (lf 1810587)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3277113) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 6641539518842936737816) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503843527) (lf 7600977398250670227520) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845))) (node (node (lf 918813498284261508) (lf 3375473) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739125925) (lf 98967589650460) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 1004407179904008204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 104464342564920) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252833928) (lf 116561319460892) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607889) (lf 7822230222052832739358) (lf 132504104607889) (lf 132504104607889)) (node (lf 51132995510293) (lf 127557510103144) (lf 51132995510293) (lf 51132995510293)) (node (lf 1745077) (lf 8781587035567761784900) (lf 1745077) (lf 1745077))) (node (node (lf 87971199107208) (lf 7822104113566684741648) (lf 87971199107208) (lf 87971199107208)) (node (lf 173731159212084) (lf 1080962878159061044) (lf 173731159212084) (lf 173731159212084)) (node (lf 8389369941) (lf 116010422566962) (lf 8389369941) (lf 8389369941)) (lf 3260685)))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 810742500590780432) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592313) (lf 123157382692916) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 1826872) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111943) (lf 3408201) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833174565) (lf 98966247473176) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044945627757707400) (lf 8855446074954330406990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 97865930522636) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040468623) (lf 12885426204) (lf 16040468623) (lf 16040468623)) (node (lf 62127843418185) (lf 950356287928270862) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452495) (lf 97867541135396) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83417800140907063963435012) (lf 1597612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 7822284265248361283614) (lf 3557072917) (lf 3557072917)) (node (lf 1728663) (lf 1004396186532397094) (lf 1728663) (lf 1728663)) (lf 2023657))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910161) (lf 9298023783451228373008) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630403) (lf 113262583201856) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1062977069569114216) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 3424597) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728186064937) (lf 131951596797976) (lf 57728186064937) (lf 57728186064937)) (node (lf 42336231399437) (lf 1004399483054063624) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 738678309751390228) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898505) (lf 918841536031588368) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 954873077803057180) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 1004396185324437524) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 7674647272159237783600) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691192343) (lf 13691805772) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 116559507521576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761883) (lf 14966636582) (lf 761883) (lf 761883)) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 819738698689249304) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 139651802185806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 6493920521460625080328) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932933) (lf 3514795) (lf 42333143932933) (lf 42333143932933)) (node (lf 1400875) (lf 927828389891653660) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 950340894631034892) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 114359142055956) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114908697043081) (lf 13087637532) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686377) (lf 6715371534432717832222) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966672) (lf 116009618112550) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8255332403) (lf 936856480001851448) (lf 8255332403) (lf 8255332403))) (node (node (lf 10330428896601853558792) (lf 954873085252239432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 8855355982071061905448) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 950367285326413872) (lf 1728715) (lf 1728715)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3277117) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 7526983234382605828120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 9298086860234290741312) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 96766150443016) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 116559775957020) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 1004417075508805644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 936856485370658884) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 756691601501478942) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158069854242) (lf 7084369466302363254814) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 14295802005) (lf 1728672) (lf 14295802005) (lf 14295802005)) (node (lf 1135040162306883764) (lf 129756331606096) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 1946378259) (lf 9663905808) (lf 1946378259) (lf 1946378259)) (node (lf 69823350956087) (lf 13423181896) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369885) (lf 1004410480989077554) (lf 8389369885) (lf 8389369885)) (lf 3244303)))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 88521357615247) (lf 100065222246416) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441187619047669808) (lf 7822284277342989189172) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 1062972120357503038) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92919001325701) (lf 3539273) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786663433) (lf 7600869289869380583448) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 950336496316022792) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 9395699724) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671480971) (lf 107212047613968) (lf 10671480971) (lf 10671480971)) (node (lf 12819193999) (lf 14227767324) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418129) (lf 950363984509779982) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 11006312484) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136283283) (lf 12080144436) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 11544100904) (lf 12148056213) (lf 12148056213)) (node (lf 2023623) (lf 116009617260582) (lf 2023623) (lf 2023623)) (lf 8523833459))) (node (node (node (lf 2483134469) (lf 3227943) (lf 2483134469) (lf 2483134469)) (node (lf 123705863905425) (lf 8265042144118633463824) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 138551351017536) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 15570985064) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3359063) (lf 2885804043) (lf 2885804043)) (node (lf 92919941079177) (lf 7527136356769936703512) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 950363984107126792) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 936836693356052500) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389073414974177288) (lf 1144021517400522768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 62126769446929) (lf 1008918473160097820) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178579145) (lf 122605479067668) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 1044931877552980016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 15033983072) (lf 10268893331) (lf 10268893331)) (node (lf 855784546461073558) (lf 139649252048936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007691) (lf 1004410480452206634) (lf 1007691) (lf 1007691)) (lf 14093884494345342271550))) (node (node (node (lf 1105927) (lf 3162419) (lf 1105927) (lf 1105927)) (node (lf 10773132748219717271556) (lf 918817891967795224) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 10738532360) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743115) (lf 3309923) (lf 95117487743115) (lf 95117487743115)) (node (lf 1342130965958639626) (lf 11274616860) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854109071898132620) (lf 1004393985764278284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 936838893184614436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114909770817673) (lf 286748) (lf 114909770817673) (lf 114909770817673)) (node (lf 106114751766697) (lf 8264898036627138740254) (lf 106114751766697) (lf 106114751766697)) (node (lf 696403) (lf 122607358967856) (lf 696403) (lf 696403)) (node (lf 1990869) (lf 1071971067906097208) (lf 1990869) (lf 1990869))) (node (node (lf 10330573028832560971784) (lf 1135019269370642508) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511056563710617616424) (lf 8855446054063609479208) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1663131) (lf 1044951123838697520) (lf 1663131) (lf 1663131)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144912192706764834) (lf 6641584554839210524696) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527527676485877768) (lf 8855446067257749012544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 114358336749576) (lf 15638257863) (lf 15638257863))) (node (node (lf 43431850270727) (lf 3219847) (lf 43431850270727) (lf 43431850270727)) (node (lf 8707655931444491223180) (lf 864790088797028380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1062972117002059788) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 15839002732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602810945683) (lf 105563719991326) (lf 133602810945683) (lf 133602810945683)) (node (lf 729111) (lf 1004399484933111844) (lf 729111) (lf 729111)) (lf 8523800679)) (node (node (lf 10671579283) (lf 1143993478645252112) (lf 10671579283) (lf 10671579283)) (node (lf 12953575607) (lf 15033794656) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 116011227922488) (lf 14832804045) (lf 14832804045)) (lf 3408145)))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1204363) (lf 1204363)) (node (lf 8191075032088930599054) (lf 116557896908816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115624206496) (lf 105565330604086) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709957996704) (lf 1044951125180874820) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 110511187435657) (lf 3457357) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241161) (lf 7084369463003828371480) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 1004384089891045384) (lf 13893214411) (lf 13893214411)) (node (lf 16175145129) (lf 114358605185036) (lf 16175145129) (lf 16175145129))) (node (node (lf 113810124955783) (lf 878301992559493136) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040583335) (lf 17046683676) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192721) (lf 1044957718626762766) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 8560081975002093977638) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 810731505810817156) (lf 900827140072210486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 7527082322370501181480) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 950373881725190182) (lf 6510288981) (lf 6510288981)) (lf 16980599019))) (node (node (node (lf 4630814725) (lf 3424553) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821472912) (lf 8855355968876922372112) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 15973638254) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 128104984289445) (lf 9298023787849274884120) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323595) (lf 1044951121154342920) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722712141) (lf 90169885884436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79724190736521) (lf 10200834072) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369155863667154960) (lf 1135020364117164060) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 132505178579089) (lf 1004410478975811604) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 7674728336952530599984) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546515) (lf 16912449603) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220062870) (lf 8855301938875533361192) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 1071979318270083114) (lf 1827037) (lf 1827037)) (lf 1148555360443547838))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927598900822020) (lf 1134990677302804504) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302181895) (lf 138554572243056) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 90169080578056) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053936882281627786) (lf 927833887449874460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 950357387305697292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 855780696961564720) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674566190327676371080) (lf 107215269134364) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 132503030833297) (lf 98966650126366) (lf 132503030833297) (lf 132503030833297)) (node (lf 1990867) (lf 116011631378500) (lf 1990867) (lf 1990867)) (node (lf 2072789) (lf 114361960628286) (lf 2072789) (lf 2072789))) (node (node (lf 88520954912905) (lf 1135030264486920288) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389140533) (lf 900818893063913524) (lf 8389140533) (lf 8389140533)) (node (lf 6510321741) (lf 1071972721602969648) (lf 6510321741) (lf 6510321741)) (lf 3293449))) (node (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503532199) (lf 7822176175558769311768) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614601) (lf 8265060189303468556360) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 81373255860236) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 3473789) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879669927) (lf 1144013269854748700) (lf 11879669927) (lf 11879669927)) (node (lf 44535523155985) (lf 14966423564) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735783) (lf 7010510435711887654948) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190509587) (lf 918841536971112478) (lf 46731190509587) (lf 46731190509587)) (node (lf 1089971177395601554) (lf 116558836432926) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778311) (lf 950367284521107492) (lf 778311) (lf 778311)) (lf 2089207)) (node (node (lf 1946378253) (lf 92368640737296) (lf 1946378253) (lf 1946378253)) (node (lf 17114341567) (lf 1008922876307046484) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 116012436029496) (lf 778319) (lf 778319)) (lf 3391763))))))
set_option maxRecDepth 524288 in
private def p29489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e43058229043e079c0f181052161398678f82b31cc142ce37a8732a163064c85350af8a563ec27c6c6011f1942b60668202a1570d4c20d508f893e176a1dcc5fd0bc21e5484743b7876e166c1dc4f8d9f1a0832809c20d2026105a826c5c70b7e4132854c09f03cd429e0488085005142961b38422a147155c21a856890bb241442e50a18e161e1245bc905116e16223c2c7850f12191284fc5bb206d427630285410c31426e1c38ed490ff220443f50999216229e47688a6a12f1b6c29f84d6a12b01e40ea5093830a074a848c0cd1d1141ae30183f320d53a1e0668e86a11f1ecc82286128c1f169428c860ea11b044c7cc508b8a3601e473b5089818200a2843c53309e542163ca90368a7717cc29d8618a1070fac840c351083541fe03c81d0a0fb10d4777506b8f2a41ac7c1507b8b4a146c308505d920a240c81d50358bc640d2466c1110489206e43b887d120a233c40d88cd20ba083283cd0350356234410688259102209283bc5f30a7a186a83ac3ad10bf23cc42f50738bc6169c81a907183a641be464880b91e6202a836c7810efa1912835cf8b206d325606685a900f2116464a81d520d316244038905116d419e43b887d120a233c40d88cd041a16bc3095011a022240a832c609080208842ec87bea09f413c40d50638f461e843224ee7822613ba76fcee7082a3b7a830c8cf11993e3e7c781d28df7182420487050f8502be0e184650b3902b6056800d015d1a5634a86faa0bf1bbc399505d8aee184a82dc6830f2141663ab90578ec6415638587110c89414e3ac87650c89414638287bca0471804811504f920a2312826c1c50441408e30988c5120a206c4819022a0671814819504b83f2041410f50278b46155c81350498d3a1e42823c7951f0a40dc822c8c52087241448150418d3a1d3281fc129040540f62fc86db0f5940ee300877907de1eca81cc8c51f0940de300877907e61eca81ac5a70c2540ce2f8861ca063181480a502f88c2124247dc8fd11f540b623c88ad915a223e47e888ea057155c2cf856d20533ea47c250278ada074c812c8ad11fa2022811c20d0b0e1eca810c8ad11fa207280fc6730f791bee3bf86090d1a19143d186fb0f7940760de81e2a03703e409d50198ab61d8c35b8644a02f1d543ae86449047233c411481591fa205280ac5f50c39404e40d9011920a21da419c1bd0f160eea376c6050dd9096e01f825a8fb317dc22185708cff020441988f50fb119f633f867d0b3901c6128867f00e1402e32886c691c70b74322480f919e203a16fc6b3017e0ba416f48638672238c41440ed874619bc80540e981d2003c076427783960f6a000c24710c6219c47a88e5106620b413b82750c42000412e500d84aa4032807c6ab05a9210e02f8247108609e4310862704b2402416a4843848e20cc41a88f511ee209c42182590c460b52437c8e510dd40360b983951f8d0b5605b82d4a017091c1478276a013136c413488991862222803cfe1104d130e26184cf0bb520ae232802885a3091c05b82d1108a23c4415825e9fff02dc7ff50058d563de2801c201200302cc09580d09fff091c1684ffd8cae1a8a038c07105113eae0288faa9ff7015c01447e391ee1f8a7fcc70d0c893fde12582d09f7f21143e78fbe8f8f1f1c0054ff582560ce23e5c7cb00153fce39186869fe323c446f4455885a133422a4fef9002215e47a8856902307543ebc7d710213fb642c88f110893fae21684549fd301c42ce4fe78ce61a8a7f2cfcf07cd3f8e46e88e391ee213a3eac7d511c53f8647a8832906f093c029866704e11f3e3e7883685a71aa41694fdf8dd23f7635786b10bb53f6e19d8fd9906623d44264fd7816a0b427eac8f710851f263e488569fa705a41b647c98f9221a41f24fd1840202d41f282d11f9f136c4344fcd885a014c3338450908310b4029866708a51fa6124827689b723d442044d589b6170c26a42d791861fa20c8c035040210b405a824b02d20b5c42087c90fc2200406a81910956158c22a4fcb8fca3f2647888849f8f1d4c1be4fc5849e014c333826e9f8723c44154fc18ca200ec12f48d58f9e235431546ed8be2186a375c6eb0c5e1bb27dfc24b00be09e27dec7f5190b241440d4a3394663efc7de850f09f2290a519cc851f7a28e427e8a32990b3f0464084ff19093f0628b850b18f93efe28e85110a0a322a7deca3b147e140c5184fbb80b619b413c489391da224a7dcc6051f6f156c2ce4fb58c0a18727d9c6050a46127c2774fb18c0e3e5a6e8cdd11b9e1672672cce519ce16727d7c6e1044e3eb60fc80289f5710b42b7866308a91ade35b86b50bb53ea64638fa791fa22b27d2c5e90ad6080c457c8af11e6205a7d1c5e3040618447d0c81511fa231a7cfc49709753e7625384f48593093c12882c89f37102462b45818b0e16043d94f998c0e118424f852109dd3e5e23084f29f2b1184302852909dd3e4e30285350be618627c8c49f09a139867308e69053a39b27c7c81b120a201a7c6c7b31f17208c467890c8dc306fc0fb82268d9f1b3c37086448dc7180c0f68f868da31b4437186449f13165c051848e9f0f0fb47c14f858bfa167c2ee86129f0706d41064f818bbe145425d4f7f8bfa147c2d386169efb177c2fe85151ef7169c30740c1817a03042ed4f7984960b4a7bbc04901cd) (q (ReplayFast.packedGroup 6 0x7c0cf47d78fae243a8b3c71509e1459623c88ad915a15a20bbc1c102ed229640f88a511e91b0636087a8a2af0fcc8ab9036a2c7118427751618946134a8afc45909c11a1e34388b911b14576023844ea2b7048c27751598bea1862482c1c71209455e48688230421455608a84f0a2a706ac0f6820aa2a332144628612a29f1c1c278514d8f2a1ea27d4cfa90ad1452e2f1861303da45264628c850415451e21a856b0972451644e88b0a28715ac7d388c70c2140d62f28435206a15aa447c473111e12e28a0c171043d44fe0df8028a27b1e543d9513b8bae13d289cc6c50e6144de204910ea26b169c30b513380ea07420bbc37302ed44c63318450a25f127c276512d892e1382895c5b909c144a630891279f5215b2892c1bf02ed419e2f68185212610d483351238fa218aa890c78b0f7d447e38d84dea23b40940e8511b84f60efa88cc27b0595441e0ea880b1192185a882cc85118a185a843c79b0f7941ee24b84dea0e73f040695067a04a15aa815c27b076d12fe25f85daa0331bd426f4fd78d42124a7e9c65908993f461f5910e9f831f343f24fbb879644127d7c043008e15c27d2c1c700d701ac2ce4fa38be21862482c1c1005123f627e86c50972137c0eb889a91ef1d5c80c41918712064247ac5ff220d23ce2fe907291e317f4833481b8bfa206a476c24b1fa123963058fae91bb155c7d248db8bfa3e8a46bc5dd2055234e3039086919f17f483d425b8ca6096a057c60b015d0b5612482d4918709347e948c1853e3eea45fc24b1fad0b4e12582d2917b091c7e0420f8c06083a13ac24904e9185e2fe861686df09341b74371849a0dc21b6c24d06d909e6124827885b3092c16c443f884e10fa220c42708810966123825884bf091c12f44e18bfe13822b6c5570ad915a62ab85688c2b17f430a47b38c021eca109c6030425082e301820a8423180c10847b58c021ed23d8c6010f611ee630087b889cf17fc27344e58bfe139226fc5ff09bd138e2ff84e284bb091c12e4257848e095a3e9c8cf0fa5225646788948f9b23c43e6480391e2200a3eec8f10fb921964788864917323dc45c47cb91ee1f2a435c8f710d520a647b8828913f23dc46e489d91da227a3fdc8ed0ff516264798588907f23cc41f47ff91fa1ffa0b6c8fd02d9226647e889c90eb241444c449d90ea127245dc87511b5222e43a888a8fe3230c3f847df91861f7a433c8e510cd201647288048f8f23d43e3487391ea21ca3f5c8f50fd518ae46b862a9173234c31545bd918216f244cc8bd0b791ffe45f85bc8b1322e42c447d39176162224ec899093905b63ff816c80171f4c00547cd8f9a002a307c5fd0c1d445e0da820d8c06083288ac5a70c2317f43085113837208823dbc6010f6d3e1e3018f868f1318243c450778c0a41da7cbc52b1f2d3c1e3cd8f06a02b182480a500f8496403a7e3c2551f8d3e763038f9c84e3093c138444d885a1132229c42d08a505de2b0817684db093c136426f849e09ba144c2510511186e302861a8c33181430c45718ab615c2254c4310951113e216844e817b02f47bb4451885a1142277c60709dd187e302861e88d710bc23544f18c0e13c2276c60709d913ce30384f289eb181c27a47c58c121f123dec6090f791f0630487c086fb09541be437f84aa0dfa1bdc25506f50de612a8378a22306f40f342258c16089210fc60b043d088630582208447182c11147bf8c121efa3e1c6090f85443e3cd8e6a85bf094c16f46e18c161b8237fc7a30dfe414a886c1c50806089e3058226a2170fac8745109886a11d2883c20b0b721382882c1af1ef7169c2fe81d520de3dea881c5a71f0a407e40888d08f131e2480f5101838a167287fc60708c2167287ec4570a3243ee3428476a1f3078c0f38195214d412e305904aa1ef18142f985350c353fc630285410c3d22167f8888491d307b483548918e6623a444848a19142240229dc6050a7543d622c8f9f08ea223e447889ca1e7196c35150f180ea0cd409e50ef837a0792876c77f0f221d6434a5035915a11ca085c5fd20690416082810b0051184e2fe8612a1d7067480e50e98c0606ac10650e78a02430a872c47f0159404680884168f3b1e7c3ce8644a1c723cc44850dba0de073a36ac6d521b543862d481d4a1bf2fb41ee88818ec22f7240cc881103143762fa909ca1b71b243224f978e0e3e5a86cc79b20a1240e482860112061eca828c60920a121664788858a1af18243bf9050a047408c2bb85751f1943563c18790a1a708a40dc860b06aa04440b2821f010a02440fb8faca1a308a40dc860b022614cc10f85d70e0e13c2773c60b08c214b477350cf8c16171c2048220a19b075c4464f978c16048c7cb456b8aae15aa30ec60b0bea08b430e50cb8c0a187430c8547047943260c29026a18f01ec73750138c06404a862c13b0ff3224447987f8a187116423b50ad8bda42b2474c8f311d143061e38333082d42fe3c886770b3942f621a84728fa3002c46187d0a177178c0f690798c0641e285cc6550c8942de0d581d29f07180c1f98f829167155c0bc856c9143233c45947fd91021ff20ebc9051141073e0eb8577039d3c1e3048f069e3b033427f81388fb3156c3ec4f078e0a1f02475c8ed11d539ae304877f0f7d0a467358f1d05223c1a85ac877082d424e2d19092a163) (ReplayFast.packedGroup 6 0x3ae172804b01d54be60a6815709a54bde47588ca81cb004c01080e4a5eb004407352f3881a0d6c11a870ea5e3003c00f81a0a5df003400c81a0a5db284457580cd17e14bae1ab841aa253167c89452e98ffa2342973c0cd02794b962918618a5c708e481852e1803e0692136c66104d94b7e02481a4a5bb16ac30852db8bbe184296cc5df0a26184208fc11f023200a296bc0bb01cd4b5605f80e68017002c22052d3809e014c2b85235a46a184a968c3eb217549b693688c6a59f1c043a552cd9042229c40f860301f211642c485b109c1467e40e80cd0bda467a965c5b709bd4b2636887aca4370fcc90d91f4a58f09fc34052c58aa21f642a752c38b32070c27792c1894e00a295fc4f309e216642eb8226a57b01240268570820b4acc0828fada566089411181c31f591e163c287c2a577041c08680288127024c0438028a1431efc85087c0a573169c30952b78d1222ec4185299845e4a62827d04f222d043e234810f09dd4ad63bc83b8a56707dc0df8220a24b07dc89250278306409a958c5f90dce1eb2957c59f0bd2145489452ad8dce1362955c1f70bb513ae275854ea553010407352a7892e138a952c0cd086a39f2951c6dd0f594a862ea87c0a28f1bd43db50278bd2409a89fc1c3227d4066287849708b2406288fc50f092e447c8a3529f8222088a94ec1850b4607b47c7529b8a62186a94cc3fd252f044411251939f6a171c2e2840123264a5620087bea5270ff411252918a86187a947c1851d7143262f481af21914a360f690e89de310d4778528b8952176a944d23f04254a1e1ff87c2a50b0ffc20f4f8f836a3e3c88b48a588b22292941c7a30f894a067e187e4a4ff1b7417a527d83563e3c874527b8a961d2a93cc0511fd549de295874a914b01e445252758b5a184a822c7b7208a184223ec47d0b3919d633b86750b3949be93784eea4e717742b652718a1e40b2937c32309d949b644c84bca4d71de4934d25d0c21499e0d781d2a4cb10d42b55263816e3fda751c35705f939e63bc90751211392e73c8e4b02663a8a930c51f0c2948e60c192389d3b033421a8e9c9f231b6c7c8525f8f06412292ec9031189496e03b81ce834f17e436d84d08347069c00881a2a4b3145406688daa4af0614479525582463e62885c69d09151bfe3bf87bf0dfe1f0a81fd10b083522d691490ba8e1f2fd45438bed15d61c3c1198b5d0476284440cc1ab03da168c0c285e9223a15b445588b5190a206481f820aa4a716848a352198bea4862445c183078a23ca005c88b0015494602580e4a49f06142b6524d824613d2387cbf50e1e2a1a542c3e31509492e2f49249830a4922387c70f15d62fdc893c5e9030a449c08552499f4e15b2923c3fb210149161f18bfaa107420c85d52438a5e4906383874aa47f4604272523d8b861862292c5250e9148ee0c49239878a074a91bcf85246b45c446252338a4a13c2918c0471fd548be21885daa45b0d8c20d522b8e0a1f0a914c3eb0835489e03d813aa44b06a41dd522386a62a2a910c8d10ffa04ea90fc5dd0c21487638184eca09f413c7c2521b9f161eda90cc79b0efe1ef43c887ad0eba1d543399202a42f0ffc38a87c2a42b19cc8315213850600a2908c7bf0f861e443d187a1241f19cc32b8644a41b218442f88232417242484f520984f60b12903c27d0585481632e92038d5a1912900c3ff0f7d47fe0e2822706420efa8d4c0f92352138a8fec6a10f2147ee07c8136a3f303e41054bff8696106a545c3f708352a261518f388e1f1c3c54485a717fd1c3e2d1859f15151c2638787090c8947de21a818d11b947d60f68f82a34b1bd43ca9043234a1ed407783eb044947ce0f6820ca3e311ac2ce51ef81f2457a8f6c5e51f3e45142b451eb819a10d474151e983f2045c10f51afa35e082a8f3c46902423eca78ecf1d23cb1c7c25e4fa19f42184a8f1c1bb01513a9607c8ea4a3c3118427651dfa0c218528eec08b037607928edc49710e947662cd81e2a3af175c26b51d588b241ea8e9c69f0f2147462ee859f0a1a10d48a1411d822e047401451cf8a4a127c8a7518788b2461a7c8c5251f2147363bf8790a39708042b651c984fa01ca8e3d04f0c21471604e81e8a3871e6c8e0c77f0f7946fe04e81e6a37b033474d51bb8b3207928dcc77922791a6e34d8644a0bf03bc096905f09e946de3338feaa36b166c0f351b3914e232a8d8c1b903cd46be2c284e0a35b13ec83d51ab8dea13942718585235316e410551a788c2153a8d2d04303ae1e5437a87b10b0613928d1c7110e16405a8d0c0690589467e40a8202a33b165c27a517b819a45ea8cdc40704414666453890b0f6d40b621a85e5205a15aa8cbc6ef0f61228645087a88fa718040d787790fa624343d8519589be42643d848a5835603e40e8880b1149464e2cd8220a323116407c91911149447688e856ca323438c23b518fa1c611d28c6c4bd0b6e1ea28c5c5e7031215b28c4c78b080e1f12429c7d110a51f5e3eb9092a30f03e447a51858032067a8c1c909035e16228c0c8a7104145fe3ca87b0a2fb011c02084d4a2f717b440a8899040616e425d5025a04a073a8bcc4a10c8945de201911aa2eb16dc3d851738b761eca8b8cc852086427e84f8f82a2df1e6c3c584050f7d45b635386490d121b1c44fc89f11b145ae02180a6a2d3))) (q (q (ReplayFast.packedGroup 6 0x11447bc80059956121c6dd40038c9a194c31286230c8e0e040158003000a00c401d856f05b2211442c8bc91a7e0e541b88dee979313342288fab193e121c6a14bab848e21444268fc309b6096c12b8259000600c401d86470c461934328885305d20b642b7cdb71a5e13342b7927890a72f2c71842e38b22164c2ca8bcf1792214c171830119c9214e1c0891d17922eac41384db179e339c67588531086336468c830f1c313366186830b1a45214e4298cd899d736d41868dbe90a702dc16c86a9262e0bbc4294ce79756209c26d8fe11b861aac80782d9000e2d4c66cccd906160c146854cd99a320c1c6ce4bc9979e247413b838119ba373466c82f51b622f244138fe109b6339c6f0831f0646364c4218d1099cf1aac80782d91a22001c18e8b531b2533665e78dcd19ba24741c082e91bba194412c88271fc20c5c18883191a22364c6f08cd180be2d4a5eac06900512f3e48e8381179e37941718bab104e3f845ea82ff0606335c6668bd780be09d25eac2e305fe335c1d18ce297a31fa413a866f00be378418d8d10979f247413b8381179e337417a8db11792209c7f084db200a37847bc8ff70c4e001c05b82791a220c846c94bc9848e16442c9859504b6095c6e8803b099a3eac6994bab848e096c12b8259006200ec326865117562f2c1778ceb19322f246684bcf8c12182c1a18345179b2ea45a883f1176d2f2e6628d471c462f262b793029787017c13c4bab9c620bbc6794b558ce6181c30486ad0e6e1c5a5a9c66f04f128263698644923b09dc6c643db80be19b413c427784c218145d8827726320b941738d7104c233dc48e839307b6326450481270296333402c8b5306220c6466b8cfb0cde1c7c7624b538c122edc3058b510b26165467383f316a528263048bb70c162d442c9859513fe04b46668313062e0f045aa8ce687b7181c305815713fe0f6c66680c51f9924763038bad0b9216fc67784d7123928160f685e304051f763038605140a28243ee85070dbe282a5a9c3bb174525be0e68a7a84ef09dc67f434183ca090213bc2610c0a2ec417582771ae209841a0860707b62eb44ff815301c2375448ec4fb17550d0617882eb04ee37741a08d7104c2181c3058d11028202ec092805700da364c4b78b53178624741cd8bc584ea20d47ea82d2978718245db4b538c0e182c5a9850902721fd43fd81d71196185430b85ab1785247648e8b5587e62e8a4b7c2eb1a22050413089fe923723144fc42779ae209dc48d8b5504c20bc45e2896f01c227fa4b7c96f13fd2f163038593140a054c07081411796348468d872b0a1a2f548248bc4978715cc270496f8b2205340a981411a42346c395850109f62f0c4b78bce96ab246c13b8d7104c2181c2c8860517a628240a6815301c205045e68d1b09f213f45e48bd712df1a74248491b84ee25bc48d4ac38f221a3482949f98b3e487a4b7c2610c122edc13086051762049c178826104d609a412786070b9617242c986050b2a24741f583f3175a262c5d1850907760efc1b98375050a0a0c32280290d7602ec06d86fd0a9e346a48ec607123a161c1088c85118a2eb42ba85090c2d24763038bad0a121d845da85e10f2a497430a491b84c2182c5a842779ae2098413b814d07b627fa432c6050c16090a1edc6070c162d4407c8bac84ef0d0405b8d7107b6103413b81270672213426d8ff684ef35c41a083db081a02dc17882610702181430589ff025a32d466286a905b221144328277047d214e9898e1687b71814305885304810d066b88cd906820f6c429c595072e07921edc34103960bc46de826104d20e0430386050c1605340ef82431b662b0c06d83db1f9a34321edc6070c160f6c42989f901f62812429c6070c1603c40798b5287b7103469786070c0a182c2df88530152015c0348d8f04920f6c0988db90aa2131c38c8db70ae20cec213803d10a225bc3e68adf02fe2f421edc40d0672214443283da90a734bc303860b0fb22d544fc891d140a27a448d8a0701fa05fc0c5885306712d56303860b026236e429b8489090a36ec6db8729084e00f44b78bd49587053407392d7002e34340548ac31b7204c43ee4ac38c0a181c2c990490a9d25be07c80f712de2b0c5aa833b02fe214a1a0c397068234ba7e6c06502491f7630386051412281427d8a0286830bc46de86050c16090411f840d024e05340a980e1028232ac6dc8d0d00b200bc395834110a21f74040846d08e23f346db4cd9a63236c41758cd8a6330b841728cdca62f16442c9859519ba33ec1868ce4a62b01b41de53139c760c7c6d44d87806e095a1d5c3ab1c0a372c1528d7a87570eac6ec82a91aed0eae15082af1b0d0ea61d5858707513c3615282ab1cd13b1619e8fd904f1188631086270d8d3aee75d8ec5071e3c3275dc389070e3aea94fc3fd253d23ce0c183d111e54c4611b9076a20b03e42849105041d4c3e22c850109c14a7e117929ea61b0d44985c23508314c262cd87bd063e1efa1bdc75306f54b5e020813f25ad31f62898c7ca60f13f42818c7e98fb141c28c8c7ca60b1ab43745303890e19640238452a3f713fc8fd48af8ada22bc85653018b4a140430840c382e2030c01452ff8b4a185a97ec5070dea4bec3d885750b0618448d984dea5f7242c48688a720c2137c2b98610a0331bd480c87792331) (ReplayFast.packedGroup 6 0xb5c06842e39bc2105470542c7828a429c16d80c684ef098412d80030c1218143058bb116a22edc13b840b1746357456b82410bc648d4100859f1a7606745d7427784c2096c56b82610c122edc3038bad0c162d443028bb1000603242c985950bc607b48118795176a1dac5d7859f1f0a441446289ff190a410c10685870f6e0d1c37a8bb30dba0be41c983bb06220ef212dc6090c162f3212cc5930c121654305840b063a0ef2123c3f316ed020e302860b068e090a02dc05b16a50206304860b08160c441cd8bd11b2500ee302860b024e090c65140318c0a182c093812b04863412002c0b705b1000e48e827707020b8c1978003000a00c412b882710523f8426d884f0102020c17e8cfb16aa00ec679408384ee24741718003000a0e040188257104e3f8426d8829109e020417480bf048e0cf40418e40848f181c3058127025a091c092831b06260c5c02b8dab1c3209d41d18e0a848f348c041833b082a3452040c075065e091c17a82f304b2096c2388b55058e1334040812d1a3e230468540818d5a2d5430386090c0a0cf438c87170cd20204460872d1b42132c6a881530a9d13365aa80750c0e164430284eb067a1c6426680e10282050c2488d6518fa4c1c5e944cd8fba1332275c127026a0c8c26687190e720cec2088e12899b182c30380bb024a015c35686090c0a1c5c33482791b42132c27544719b56016c13c86271ef1096e303860b04b602ec0368125024e0c8418e83390822386212dc25b1ffe348a12dc6070c121ab433d87170e321ce419e812d026a346a12ccdbf16aa36ec4608d8f063e0c846da8d0d082204b419c400580060b8c197891d04ee0e0400282f505e611c46df8cc704b6133469188431b5601042b78e350c9a096431188268adf01a415d80a9091238b409887dc899b181c305856e88e3181c3058b5508e236ec66084cd0ade347a266cb5510863694266884d0c47136c7ff44718c9a0964413882909b6213c2388cab0c463ffc64d46238c0a188c38c872d1cee132c0a184ea8c470cec2088323197111c632682591052213c303860b099a1894238856f817615ba238c64d04b220a442784710c460cea312c6070c0a132c39c814f0a9d11c632682591052213c238833d0c471cb46dc8d1b10863682266c6ad0c0e1824190867b0e2e1c6439c833b08e20cf2002c003123a0e0400282e919f62d54679864d04b2209c7f0803b80760c5466b403b8cda09e402f831b1999001600182e3065e247413b838105fa00ec414884f07020014093833d0076209c7f08083198e096e0a68d6c800b0e043038605000a0cec38c803b104e3f840418cc71c761ca43958e351c5a12242a840838e32181c30486b9062a1c5c18d86690ce602043948d21178636a2040cda51786347a002c411081a0e04304860b0076105441384cd1bf23f8418b840b0632348c1cd8bd680070b8c48e83810c0e182c67f8bab00060ba405f80050102020c19d825b024a0c5c03284111971096e1c0891d05c633fc5d5800305d2001404080830676096c20884150999020e38f80831989096e12d9007007502060938081067a1c7c66244cd9bf20c446cc425b8dde0cbc304860b04e619bc66887e9065a34841cd871f0816103419d403b848e096c12b825900761934328885288e3105470081311a290206093814f01020cf2041c6070c0a1c6438f8723010215442448e30800b0ba41c08bab000a020419d833d025a04d468d8411062e384a040c7250e3e38aa002c3810062095c41887d5105e1f7c44480bf05d22eac002846d010611c40938143067a020438f80591a4111c630386050a9e1c6419d833d025a104469383171c39020e01886070c1612ac07084c701060cf4040871f00ae016426640838062181c302860b025a11c4121823f081a072c19d80830e3e015c266c1251a4111c66b58d610ca210fa002c6070c0a182c00284ab01c2154438c833b081a090c6b586a72015001630386050a96191c2a44003870224741718cff17560cbc13b82f50006209c4178fe109b622243ef80050c46194c01f84cd0c4a2f2c2388bcf09962f225e7d0051b712f2e303860b087e12ac5e48bcb024e04b409a8d1b0176049402b806d16a636825e5c33d01021c940038db90d560b625e4c6070c0a15245e786478e32049c19e462580ea181c2c8860508da123424784cb0e7e153c09381530286020402c8d04899b188c01f8653175618942368bc909991896323843f19061c9431284cb01c22f2a641c6470c0e181419e8127179e2f2c282851b191e1b7c6444bcf8c0e1814265854a9797181c3058bca8c8f181c302860b0956189419e81270a96191c5e5cdb9197a1aac80782d91a3602c47e646478c0e181428a84ff0a22320a312c6070c0a182c38c87250a9236e465e86ab201e0b6468d80b10adf04fc7e644cda00a32ac6dd84891b721c9419d84151b6500160018381009a133432f845108da18945e4800480070e0412b800304b1001632f804d099a114400286ab104e136c2b74625870211b45e480050d5600c4312900904ad00166dd864700092f2632687230cd64adc12c462588da0e040188257105e20c43ef88bb0c4a1934391866b0d1118963128dbb0c8f120c6dc8725026a0cf2312c46d009a0b6405880070102049c0734623a00a36da2b7c04d099a)) (q (ReplayFast.packedGroup 6 0x3ed24bdc53912f52f3e3ca89c0857b0af41374bcd8bb21eb25e5c42d085e123a5e4c34515152eb63d98bab8b0e08325aac35b0845069e29f81a696a70d8c21149d3819a39f24e6c6090aba10bc444c78b1111069e2168431034d25ee216842f013e12324bcc533123b10c4217921c918310b4217910a917f4bcc20d48a18aba10bc3c18889837a1672432c26106ae0b32421c9cb086a2732253c9d913a610d44ee41098212129c2774831a60a1ba435787bc8fd311642f685a9086a06142b590351156075c88f47df8bce22842b647dd8a2e44e239cc6ef0d061d1235ac5f10ae11a6e349869a8c4719cc35a86448b931dfc908459397fa2fac8358bfa8b2308fc20c456f81461a8416644eb8b5a16ec83c4455809a197c22a4087810e481a238c7010dfa19121f2c27b07790f5e03a813c8007000c0418bec87631aec32243ab80be3b121a0c06901490ba6478841684b7012c137408389d635c4206825b0006020c432425b881a13ac432815505d20e5c12d8e0e85a3196c16842e98c0a1654305834085a30b04022826e82d70aec39c4083869a2e5a001cd7100060d14041403f85b600a201dc67b051100b601a90028007164c3c882d1049e00ec001828b0b96172417483f7007e19e4188831f0512007401682f1075500b6016803f00060a2c01d82e907ee19e4144806906220b44206838107620e5c0b58db311da34da1d8cce3055a3262016c03f00060a2c01d82e907ee19e41448069003a0c7418f831105a2093c6578db11bc2344405b900f10920b5c1d882f119ba04a401680d104020e5c69943b18b9617241d5c6bb20a500fe6f2803f00050ba620d803a85c7125c3ca92fc85a300ec001828b07561fa4168867900d22a2c14442d185a20b8c6bb82a7195d0b8e15682a1194d0b466e58d7b054632d212cc489015105ae1568cca807f383c14a8dae8077379401d800304b205ac01f42598c12182c2058259111105ae0b5847100760b8c1688d5c85c705ac1eb800285a30a141418311063a0c7c134824f0b9a172c2e4839702ee26ac82980290d760bc4063403f8076000c1c083ab0fd209641718311063a0ec417982f50cba1d9c6c683990092115441882a10ca600fc6d982d11a290b8e6fc82a11af90b1e311825e82d70b8c275800300760e0417482590b221654305816b12f225ec16381e510ca064c4218283021a01ca163c60b12f625e42e681df02ee0b1a12cc28b0c12182c20583e51b9905ae1c0800300760ba414586090c1605ac12c840b07cb37e414a82ad0fb9096600183e504b237e415083931af90f962c98595077a0944141856f03ca064c1f2456f8b2a164c1de828304a217340ef817707cb26ac421425980060ec41c987de82d70e04001803b0c12182c6e6840b02d60ec41c987e882d7182c3048dcd08160e6c2c986050b2a0ef412c8dc706220c7c6888db11bc20f948078845186630e442c85e10f2a0db40b5902285d3182430582e91b9a372c6ec840b053a0acc1cd8d93195e0c74188831f0762077c6888db11bc2371c4608d3285d3182430582e903be2224205839b117e0c74188831f076215bc48e82af1be636ec6a188c11a3d247669b8d151b6637a4460c169201e3fb41b648bf917e366414c8e04917f0a541578da4911337e41578e14858f0b1c432486387964a721ebc3d71aad0a1e31c8287005120b60348065065100ee01d882c90a700a416d82f2908f0b6c909482d934e26ac41683eb0006164c2ca83bf07760a0c1b988431aae356c15083931a99210e2e685c90c0a1654305824104860b1c0f2819900520b6c08380d7018d0b1e2e685c9029a0b1a418c5910b2616546c08dd1054237f2416c6090c1618944168247187120b63128c1e8fd31f7c6e58d77051e364a3efc7df1aea0a846cc47df852a0a346bd47dd9b3a32e439cc6790cdf01a414446478d520b622b7ce35055e382a1f2cfe5201d0f5e6a882951ab50ba61eb82e919810f5e15882ad1c090c1635386c685d30abc1588cb485c71814305824084ef010c054425b99960a9c6c64031806a0804174400380620d14001841a8103080456b400380060324018834501020bcc1c0840d04c20fdc6e186090c162edc5a88ba3117e211c43783e511d20f9a040c031068a1034001841b062e0c4418c8de51c82349c6d78cd11fb23fd2018c03104b60d0c01d808084b7096c13b838101020d1c4328d5d1a9a0c2c18083051a0a354c4218d50810300c413b800301920e0417983d706220c6418b82e30ade10546bb8081200e361a2b7cd7b1a2a36646c384cda00e33421ebc0311b9a10546fc403b8822103c6e5403197520f5c13b800301920e04302860b06860bcc16d803110ca090412a8595013a07941618173033209ec13e837f0c8600a2018c6070c1635346ab8d871052213c19c8127026600c47e6803a87af13345d4800304ee0f5c4328359024e13341c08de51b1a218c6c343d7899a182c5bb84cd0702000c13b8d4d1b0e20b4437856f07ae182461c456f87020f9a1ebc003070209dc6a68d87105a21bc1f281ff10ce41ac1eb8d5a899b15bc2668e1d0c4b182c312862787e20fbc5b646258c1230a4304860b07da2e1a311d28101a115be13b80030192164c2ca83bb077a0c1418882f289d7383c20a8de4899b1824305840a88e3355c20a8d5a85d3) (ReplayFast.packedGroup 6 0x157491753338a3e185a998c4d909aa127c2a843e5837a0f92997c08b21dd3e967d280a89ac309546b0532d811a0792995c1152653149c993c49f09e14c962ee8568a64715842af837ea00f127c80384f4a6430f5c0f2531f80ea07923a3c5370e8d48ce24f9232a11f181c847444b889615c2883c51b00f2441a8d5c0f923553fe6192832b050a3fe298bc6ef0e6146a698b91a8a63b1b9417e51a98a1246a2435c86b10694c6e07c9319a3524c5e2c284e4a62701ec23b5307893e14848f052f387ee2ffa972c07902754b764108c85114e231496e84e0a59716bc30851af892e03e48d7415182a605443a650978bf2425a801c50120064c027d0c5e31f422812693c2831a4d42262c781bb21114b06233859ca56f07b488b51998dea466483d4d8d8a263632941c6830e5d4a060db819303c144e637380e1227149e60098025033d49c62578964a4cb0d6464f525d8586013e0b9804f034948e69058eea95330f7454c521f87ba303a90ec87d20c24bfa909c5190c2d482e20a8ee2a413116497f88c503ae46b2903c3f1163d47be1ee8c10a06b17e407086e72069382e7058aa6a39306d41f68210a36f066c02a51a784aa09441e04d5187e23542399d2f70e6546860c591229a3709a4179405b852e016a0e3c089038e346a8cdcc091f32302a8c9c5c50f7d463e36f835f05f9305e1f18c16a31b116427c847498330f8c60c518b87c630128b1c0490341455e45488250415450e1a3815ca27309841ac82fca263171482851299a660bca83cc5e120f1448627d8c2ea23f058c0b38107221701940144aa1835606d45505105819a10d446e4b3996862cc421a8b389e1b30f47868c44a17b0fb40da90129c833904107507d8c6200a281bc7a70ffd40d624f852709ad3fbe0b4836d1fde063a525ca4b04c22922817cb2f09f22cf2816d2bd01cd01562248faf257a4b4c02a500f9c761c0c29785c30b8a13b42cb87bca01713e48ea5009906e1352803c58b0bb54016291861aa007463c4644fff8bc2184a7f6c3e115e93f961ee83df163923fe47588fe9db33b8c72b82a31db13f661ee8b1c9fab11647bc4fcd87e6307a753cdff1b9204c46894e8d9d1a39bc0948ea69ef303e424b8f78889b197c2264769814607923adc7690eb619127dec50f21793ee629486189ef308448c08f789f5313fc7cf47c781ea1f1a7c7c34905f93de627f84e09ebb144424b91ee905710bc4154f5b913223ec8c64f4ba57a37e2786c43518a93b7e43d84169d8b1e2c20287c49d471e2c202922a9cfb09ec1614e419f7a04e26c9c3431b2538d61a18e349c7714bc30c4d478c06125c07c84ff1a8e082c2bc87ff103938e63ca8c389c6b09ec69d4e318fa220ea716c27b069a0c92715c52d1f61388e23480729c3b125c0eb88750af241ea70ccc3307e2317270bc04b1b6d38562e784f49ba318b46e84a7f837a0efa4f3ca7f00f6279a709c053236d382e21a8aaa8b7b16242de4e058cc61132700c04f04e137f60b9837c9bf344c435a4df3890a3ebc2284def88ca3eda6f4c24f04a60bca6f2c10d04fa0ca26f0c26105e537761c48f4a9bb309847514dd58cc209c26e8c6350dd137361a28d989b9703e42704dc787f6448212dc66505d6096a6e1c27b03830edc1df81c106f936fe79c8f5d0e463d6a177c2ef0dd536f61a284189b7711942484db989f64b6a0e9c3f303a510861b384209b6f19941384db5903e482a6d9c46909e936c6299870722a936be38384f29b57175c2774da19b420b326d4c26905f9369636686449b4346840534d9d87fe48aa6ccc3f70831211e19688470655364e1309208883f0d4c20f4d8f87fe106a6c6c4fb18d9360624791a7092535f63ca9268821311840844d7b80d202a26bbc50d086a3ea43084d7589e213d423085529ae3197498292830dd135ae1a2841a9ac3093c1cc4a398a1a28e26aec50d20f9356e14180729aaf13ac3d94d5386660cdc5064d5187da30a2313c627170d3536294902e9a8f125c07c820b230213820e9c1af03a63e3c40385bb208640da6a1c78d08ce3ee269fcddb1c5e1c8c71c4d3b84c20b0a69bc42f0aba1672699c0d701ba00a2697c4690a91346e08682831a350bfe18082ff077d349e0dd80729a4711948e44d2184aa09441de4d1f8b1a157c1be83bc9a3711940394d198922123432cc6591fd5345603280410151290668a8d130b39259e28b851309fa29024b2c5570bca1ffa4a9c96512ce00a2456c95512a600a2361c8ad08e510de28786c3086e12e2688c6f50f6e42649534d0d837a46fa685c3990ea60dfa682c983130a00a267fc1150a5a458a67dc1c50806089267bc6f509fa1cc2679c5e524c933be2f1923499d706bc91c4ce78b4249c2672c1b522ad338e2d0902c99bb168481a428784a20a1a123c3ef048d33661548f0c8ab31774894416d8ab205b224ec42b0939328e3048ca299af1e5481d4cd18be64b92075c0bf01d533360e2919a9997168c8c54cc78b3e17748a14cc58466464a660c6f525961ed265ec4f309e211a49604cb98c1e146446588eb0e6932d611c9032995f140422c84de91fb125c2f588fc99571de43d94ca7845206e40f3904b214d328e2ae842f0efe167264fcedf1937103c2088edc99070ffc8874c7d86a210625ebc09d0d452f4e218842f0a6204542774bd18be6)))) (q (q (q (ReplayFast.packedGroup 6 0xdf2966c1b9043d31ae9668212945728ac19a8c6a9d033a040948e529f973f2c06a48898c122222328c1bb00d50b1e32882c6a7f309441298328a11306dc8444fa5a22206f40f180430f0618149c98fb523a63fc42e08fa49a1b08dc68651418f061672653c1b903ce329c0a39140a7ef07e410f53f58a22459621a9164a513116428280f925114fce32b8790a7e308b430f47dd8dea142c3ca87dd11ce4fbe0eb904320f64fb62c187b0a7d71e0c1dd4c018d8a30029f4c5a707714f9e0de83baa00b17cc80253e58a2618529f1d01d2222010c0d2441f87fa107a061c0c304494f861df83bb1f8e40341418011015207929efc34508454f76130869b0589433e8678fb4a64f148c99353b3845a4ecc9ca46958d2a1e848e053b3818608829adc4050b91421e8d19086a2e74ecc462481b90ee4d6c40d90430aea45ca9cbc58f03c91b5e36b8644a007169422c9002a5b717c47d78df881b7036c07180289f7f07144664ac189f64b6c9cb88c4919b0884466822685ab3efc16a4a358efe1f0a1d8c55d0abe173c2e883b0940f1a643e249e793ce281c03e80771469279e4f38ac0800b1aa400242d389b60b4a9edc67900dd133636f84d480df01c4144806f0b390976266825ca7b313d42a653d7802e003c05453d5802e003c052484b87c22fea182c71f060920f600782db04dd001e41e884b04f2001c16c52cb838a4b2c2ec8226a4cf0f2493353d3836a08429e8c5430c314f3e11b8fb4a12b16a484a501987e64062939c1b903ce329c0a491e383ee087a8dbc123048a33ea8d7c2391f6940968128cf2a2c3075c64281ed235d20ae298927281b3027c2fb84430fb214e48db848d032a20ac06c91609e1f078c8f181e89d7f07a46f986ec9a2313f4688418f82d2063a6c0cd810aa50e1e1c38ebf07123c3a1c3c38f070e3b1a8ccc4fd23314f360b881faa29307b48a48614a79707b482753c98bc6281440a88c70c294f1e2f5926ca78b08d404f81e8a4db125c27d86c524da185283ed2e90271419611581b90efe4192061c1e703c6019402180c284e3093c83e8270a78701149e0c65b04e13d1e2b0855b03491c869e08f470e423d129e0c7250e463db2949c1b904564a4a1bcc75306f14efe0dc9298a77b06e4825821f02ca07dc8534e01872e38029ddc50926494ee62bb858508ed4ede11c870e9acb358c6b285daa76b161c48153b383ae410c27153b187f61e2c90853af8f02405a9d6cf451eb20a8478c53ab8ae21dba9d4c0b301a54e9e7828f1505323bf29d2c20115d94e8e33e91f0a7431de41d7539f86924e762388744a73706e411581e6a733177c28a86148ae7239c47781d720c2185430b85ab0ae6137a9cbc5ff0bbe476a9b9c171033d4dc62ad855f0edd353635080a31a994b9628d92e489bb15e426e87fea5971e2c3e244e389ca138c2c19174a4e7044c93982310b86171c27790998b32087a3dcc509263623149b8937289cf084410785850b0e16e42dd84e721321ee28abc8c525953c7624b84ff01f217b406681ed0416455c40e882111321fec78e5395837208b411253938a8e187a858d0b103ee329a9c8c77f23a54e3e0c2927ca71b178c3094e8781d23a1a9b3c3f126cd4e2e0908db2a7130fac1075387837a1e0c69053859f324c1c1908323077d4e0e3bf92168d331a643489062a6cf410c6429366a70330e437a8c34a5970844107857725954c6e0eb8c852635489e1989226a6e7185430b85ab26e54c962f08614a63303e464281d722560fac3e186ef2631372e284912b118a372a6a8c69b0f21348e0478d228c4f3544313527384624a6a82fc59f24e534562cf932499e71684679413f827e3452097c12f20bd22be2f488aea59b141496652c3837e4b0a8c3c505230d45962d09164a0cf168c83351f78b4247da88ec5a3223943d627c90f48fd313f43f44d9d8efe36728ced19d0f854b762d2851b01f24b729bfc39326fb1d4c3b7537b866a1a1409d847726f303bc8cbc4570b06465c27a47c781e21f1a9bbc8c726eb23ec3d4536387e21bd49af533f836a4cfa48dc50926d2246a6e5c0f90a124d8c30b85af0b5615cc10791811b954dce2bb9156a6e316bc30a515781f2455c27151a981f214249b1861507d623143e28c8503ae1bbc8d4536f8a3e2f1e8b88bc6a18b431423b52dd88b24b729b6c17911ad4dae023866308a54da6284912aa6cf083c10885bb0b014d9628d92fea6c7142430a912b11894d8636f853709ad118e348846309151c4e38984f491eb142407c85a5119e116446292dd03ae23d2838d0710c2d240e4818876a6bf321482187b50f6e16ec5d5535d8cca1dba9adc3f110ee21f4478904320c249d42c053598d0a32e29abc2f91baa0bca5e3c8c50c29281e5038079178d4d5613f82caa6a71a443c85351a0de07429a7c65d0edd4d3638a932aa6970f1c20b53498f6e160c66051198d3e44629a3c7950f694d06403880b190a23249a04db3893e36ca9a2c52702c1021e1a68086a67b01dc99e5343a0c2208c9a0d2b90b5e43a2275c5a703560fcc3bc923509d616bc7c6533f8ef23e327ddc07d1f754cf61e581d4a67703e4672512b83ae321407c8211041e161489553398356084299bc5a71ffd4cd607d86f92245042629681088d2f1a5c99a485590aa0cf299ac68f0c89128e25180c6a45f) (ReplayFast.packedGroup 6 0x16942808611118a32148fa93bf12ed52ee1f78cc0a9731a1486154b7831a3b42207d0bb0356103aa48c42d002a009ca4894b4881f103c92b54b58bee15c2a59c3c924ad522e0c2926693bb042ca45499b830627744cd54a98be6134a666cccd064208924c3d4a9130d4c361fb930ca9631b743a254af87d636f294bc22903724a5aa56c229037242a294bc409252d52ae1149296a9531e6c91754a781f23ab2266c53f01c21332a52c22928514b2e20392caa94718242fa879b0c3a48ba6bbc59f1aed52861fe841aa93f0d6c79949dd830a1d9c4ee5287802a009ca489286844708bc200811104454a1e3bf8609085a15c42e287bf252a0feca265285918a36e28e3c3ff1ad534163bf9286979717148e049db81461a845e544218456107a1cad1c723e50df611a84210c86009c61281bd0f0640741dd839506f9260600a8027004600744c0875f1a09258e4b189690bde17a44ed49638bc2258a1b0c2350c7218c48e686a306c24a12a4ec30d0f7d525637a88fc9b8f18143bf8dc72899351e0d58d46a37f08a48df4f638dea3d8aa45d3010c2a251427b85071182252a4b1c5e30bba25b24b0c1b91945254e3bf9495291522b600a8027004600744568953122e258c4b081af0792168c84a8079086a2034449918ca93715044605499925e14ec49849df8a8a230223ac4590a02439c0ea84750c960f4c34349db93be1d7c4ed496d802a009c011801d12a61d7c4b65497880e443a37dc77f0df55256887821b2061524e2168015004e1ad4a48c767033d523e3c1948aa91b1e0c69b548b8c0a34da9e1c2c1278552261fe822f18f9521e1179428a90b1e0c30581c51a6d520e0bc901ca33f07b48cf91f2a90316fc2e08674a1cf1694873547f812a059a5e6c5c7179951f62f986189b4b1b646d2537f8cba191247ec459086a23f2866c66526fd390e0958e4289c3116421a8497231a4334270489d913a12eaa3dd061264951e60ce81e2a8ef3ffc2ba913ca8eb0fac95a547386a2094c128811107fa0c92790c2a11e4146fe0dc91be911706bc44554718dea4fbaa37c5070dea45caa36c3650d3e1d32773c21f0bae3b9aa33c8a72015437e0d780790b520f2485acedf03a92b9e19b83ef269242d2440cbfb28ce51b45f68ae7079e2202573d46721be1d843af8ae703463b2aa36d031081a437ca35c75f0e1d51a609191cea8cf437c5435465851e3cda86fd2e321be2baaa31c4351e8151863c191d2a8bf05e40f15039a86240e2906c1b5241a4e82a2ec50b28b94d2682181d70dea142c9a451fb89fe47eaa2ec3f109cd516e44d84bca8b306e4088821e89cf1bd427180f909cd515e1f18be0a8ab171c94f4f758dea1b147ba4be584624e4a573cbe515cd45de0e2878322ed31ae2d080f918d548fe22c86f501f248fc8fc540b879e062485b540583da502c8564663a13a150434e90490be2165c331507f8b5241fa9d7c459280946462829190a74701e48c8536984a2093c16252318036008409293f88cc7122c248866324613fa67f493a28d87168421a84f908b21b0a864c3c92191217e11c83ff23250eb6066877923ea06d41f9881d103e205442f8a0507120e341d646c9a3a61a7c1a793af0d921bf43a24f918bf23e4296ec3531b31455e07c92dd26d2455aa29c7810d1a1e427d5c7810efa514a7c4c59b1f12028c7d581e4a8a71d34902874aa137426c772545181763ddaa27c235214927ae11a89eaa89b007401381c91a6d512e3bf86990f21512679382a51e3515b62d0856ca88f08d4210538f8a72135a90ac77f146a48543df46958efe1a543c852118efe4842870c07d21c143d621a90f4a44f08dc9c9512ba2561fd49134aef83da168c9c74ae795de2b9aa22c5a719d5510e2d3933d835e4cf2111c2250446166c2ec9294a45f008c01381fb245d510603e818519c550fe03d93f58bca4fd25f2c18317c94a6e11d929aa87b08dc30f4be5830a2f9293ec1ed24f92bbe0c4818315dd50ee8379266a87306d47bc42bd808a0af29a5c331269550de1189428a86b4ee484a5433823a2392a18c3f126bd138e412890f1042229c07c86f509c54786294923d23c150be3c191fca85b0fc49af90b4a85715d40ea5425a84a33ca666cccd0bb24622a14c11119f54a761f683c9253948767fe90d498d706d43bc83f318d545ce8b989f8a2eb487420b4d919b9237141cf8d909c671c7c3948e32995f45d46575427830a15aa0d6c059035a0742a12c8ab03ae402aa11c23b1f6950860888105257a3ebc0ae541f86b608bc20c524f8bd2493a8ced2a1233922be0c285a3115d47ee06691610fea47eaa0ec0a71ced005e02080a7002e039a8bdc43322f5506e2f48185040550663508490a82f08cc81854158bda03347d45413990a47caa08c2372061503e0bc81e4a00f17e48034097812e0792a06c3eb261941f683e8614a19f06e411690cea8174584409521187fe48428d1d1a32385502621a8f3e9dbf202c76f503f8bae171c29c844701be134a799c1ed207d3c467888f23051a3cca9d9c1b9276538063328e00a3271dfc8c98fb4a80f095412883b6a80b0fc40d58f78a807102409187c50baa176427a8599044d4df686a865726f950060db819303c540961e9818500fa409286dd0db0c254ffe09481d0a7fb07b485e4b6796c210d45b353fb8abe)) (q (ReplayFast.packedGroup 6 0x41dc5f289b10c7e18e43d78717135e08c481886310c7e41dc5f286e913723dd44e0413982720344111d031040d04e611880d1936e029605280d10272271c1be822313550df6204910f040f0df44e04139936204e405280d1135e177c216841f040e1bd44dc89df135a4c044629043084a50a44ce83ef237227043af8ef1136910962ef820709f6049c11489410a9210943b8420789f6177c24b92fb040e1edc2a4c3ef0ee1107e4d887af09f6005431f80270c7226ac20f88c1179e1d7c3b089b51332152c4d689df12ba069438b94b6883f08bc37a841f137110963bc85ff0b4e06bc1e4861124d23dec46288c911a216cc42e880b10fe22dc1d79267082e116422f805b005e0a5c33f420789f6177c2ba85830c2246cc83d40d1827226bc09c80a5084a25dc4d88549137213ec2ef861511a221fc3bf8609024e03444e08c832386443c4d586ef07d61014321899d218251344ed898a81a318fc31887a50dd21b1427d85df0c2a231410389ab01a21bbc2b981ed12b915ce27d85df0c2a231c47d88c5190a3e1c4ce8ec50f261ea2103c1d70efe17fc1ff88890f7e3d849538793040e3872068c6c509f615cc39784970bbe185446388990972192c9368039118a075c8d6845d254e03ec398920906661a2c46c87e307c203422a4c5491371233e04f81e48a9318fc31c8717138e26c437a860d136213ec216842f0ae63be47b58f7102ae054c2a48ea1096e4a0c247442592ee26c409c80a5119e23d42124475855e0aa472c442593be26bc4d689ab0bbe16946dc88c51192321482190e310160d544a789c70df21bdc91a899d0f0610944a088a1010626648e9898b079a383a212c3f10b4a244438c84250356355c3b9847500ea01f488c898a929f3a8c4ce894d8dc6257247ac9df135a0d9c2d289af1b72231464288f512823ccc4ae48f586ce4c2c1fb83eb133a4adc4ae48cf93be190a343d2ff28622312321c9af135a152e2d2900b03ae4a12052c1391362249c05286430a9627043438977135e14246e59325118a4584467895f07da267475189c6919f36744e346878d0e14243ca8977264a339446281d7135e3d744d6925f133923062ef849725f64fbc3d888c50aea18422a5c643003a008c09289270c1a26c4216842f1182152c34e848f00ea1a1c3d28509119e25fc4c085df0b3e253430880cd026f23443fe8136919f1d7c3d2850911ea27e446788c511a24c6c3fe86ef02760cbca58899091eb25b48fd89d4919f47ec28489f9118a234498d87fd0dde04ec19794b1129d2306216875f0a12230446780f91d5626bc4da84351359233e3d2842d002a008c4bf898112fa10d407391bd12991a1e07c89768c8718342a7801d004604944d889270a12529c4bb40a5827202921b0c64b0d0d029605286fb06c227043af89b5135e249c32189410ec226640c492af12b91dc6a42899c8c87271c052860b124e18344d881b9114234dc4ce8771084226ac4bd83ef118a2344821887f0f6e4d2c377898b0d3e276c1a7927a814b26c449385090c1a10b400a842f003a153c4dc88cf11ea26b4465848d091623ac34186a1014a262c4b083352166271a1b0c36113560df61f0895c86c317844d889270a1200543218027004626bc4ae80e7019a3a2411589410b4e44544638fa7249e26d49439485138e0dfc4ce8e8f256a0e7474b435d86ba106a171c5df05c5069e3bc83608273069c4d889270a120df446789ad11ea232440581391282169c4b1897701f206ac8a5895c92c7169c216842f290a26740d7944313161a84247807503a205e4a5a89b5030a257209cc9b1034e249c1be89b9119e26b428488f5118a075c64281390ebe17e44da8963138e1bd48d5934922e625dc1f580ef03725214112899d04560fbc4d549638c1a258c3d786090efe25843cd91a9130d04e64ae89c113ba04e44da4caf8dea1de43d841398a1223d44e089db13160cd446887fd0ab20f8410089ab027a04e403a80f9273625da4eec42d296a067465748f593f226d43af93251381233e30689b91362249c2368551119e250447a88c526c923d622c850903ae35b4272930f0dea22242d589c7135623d44ee4d6da086075c07780f912ee2584a429293138e2674a5d89aa994704ec39184e4919f11b44938509002a00740e5807928390df60d389b1119e26b41be895c91eb25ec46280f911ea4d9c0d48ca3138d25ee28493bb12f5233e29b88c086fb249c28488cf135610b46b68179296a26d40c689990ec20df24eec96112ed233e28489dd1282233c0bc8d6d8ab226d43af8767138232be1f18998919f178c46788c921c6231464285a50a1232bc861868321aa47343c8899d138e47648fa822b12ed32be03a807b03ca262c2cd91d293bb14240e59491136a06142ac41a7834e25724bdc9f913821d7c4da41a79362069c4a085a70bc62774a4888c7249626d2444c6ef0dea34144e3437d87c227021b0c6f5195d069e30689b112f626b422c85a50a0225744b18361135618444628c8503ae410c1be899d0dc625dc4b089c719ae52ec4e081a713710df6450808307ba26621b0c9b10c7e15742178639046a0d841cd88a11112271c1fb837d0e321bd438b8d6c86c318344b1895d12f626744d889ad0a02169430888c5190a52f44e3896119460d84a238977035252fe1f591f2a97b) (ReplayFast.packedGroup 6 0x9841358e070c8a1ca433d8d97053211c4571433980620c646e042678abe1574339865b0c8900b60188dc1062a266c0188dc10d72094c2af855d005a1914133826b0cb60ce45cb402d8062370418c80311b820c6c33986691336157c2b0858d0b1e0efc1bf802d04c20f546ca896d1b350f562af856106fe0f541d18bea87ab37ac69c839f04022ba2016c58d0b1e0efc19c80311b820e045cb826907aa2e5c129855d0ac200b416d8ffa87ab157c2b0858d0b1e0efc1bf8d951b360e745d14339852a0abc6d1402d8b1e174c113855b04f220d441c8fe10fc6219c426802d08260e8c19c8ad5174e0f5440c8b4e805b34e40168d16933700c46e085611a1616342c7899a933f351425b8d3c933b157c2ae920e93370c5418c83be93230b141498b96806f00dc01a8d2a929312cc4a448ed8b1a1e42018cd4b059e0cbc064838104022bac179826115ae02d47fb88ed10920cc4018498b8abe157490249879006063a4c0c2991b0925fe18e80c692f7049c09580a900ca34024bcc31f07611f261ce87c9118525b61ce8bea92d7061455849638402257e0e68a4a92ab156c2c5848f0922131c709495388da02b232ac6730abe157432a9202929f01042ae85610176442a4a6cd31039a32b24a5d4131189252625a8e20928f146c28f8c80928b168485149439286145c2898a36928728c428f8c7e92773a4c74a84b11d2124de2f985f526091c2638491c2903703bc972457f87e2206a163c037058d13762bf84dc926b178c8a449318b52441a497c59f224d1b0e2f286c2925b14148ab492b8b46509a48fc77f27e524762ef8d769183158446049178b46493a489cbd30045244648e802291eb25e401146f78dee4cd2423d3f9108d236628591aa9183163c68f48ad8bca494a452c0e1231d22262d2921290bf169c85b48438bea4a8a411c5f11e951f5e1f88fcc8ee31e0433c87908d171e0434987908cff14dc82043958bc60e52321c1ab274518fe19b90bd082e16bc43e906124c1112e14283be85532a6c0c28afe853f1aa405a888309b60b6214ec5f708950a6e14d829d1cc20abc1568e66853b0a6c7318f1b05623c9a14dc29b053a0a5c14c8e72853b0a6c734829f1e6d0a6e14a829d053639b2149c2a905264e9c14a829d1e110aa631f944905420aa478f463f9dfa3bec1578f0085270a3414994648c7313ec52146318fd61f822c1c46d08d515ce38a94028a97102438a81232339139e38a81b90812048ca0182270b2e44ea271c0b301fa41ca253c1a5005206ec87c442d82f61f3220fc0791c9102ae0dc94aa8047008c0558976844732d4a494139886a3b32068c23b272502ae05580d10c0a008c4d889ab12ba07b409c89c704462504a4989b50b4617a40c2841f284648bc30c89270f2613dc6a388a5135e3e4c4d6441f92ba088ca4989b50bd225040f685f50be62f3c4d78d47124e08ec5aa898e844725740f686050bfe4b8c45091af196a2f3c4ce85f3136a26bc24b8965103a47d209cc0d1015626ac011885f12ba25046e394930b8a26d4a118819124d02ae06889b1027202ac4e382231d4626e2111c60511422504a4781a90f0610b400a80270446249ca49895d034226d40c2837d23e60fac3df85c50c324f44766853d135a10d44d7437d8b4617a4924881c84471e0c07c850b066e4c643fa813b00ee01e44c5942f135902ae11180d10272181445089b1002a00744a089b90a76526ca3089af135a262c05593af09f201f449385471ced088e4d8945d124e26c41f880d10272523c0d4822307e247cc4ae42238dea10b4218842f10422094453890f228e1ed42c18795198213dc27e850322b2275c4e890770be64be4246413982722672107c50b09cd081e0f6820e827310340688023136206d41f681390816081c4e09159044614eca4d8547135e26b47ea89268447271c4d8863f0c7226e438b8f62840f271c66b890d1046253209cc6050efe5134a518206814b142c2714023814a26dc1be8139136200540139485044608b4a4981a10a9615cc20f8941137252144d88015004614eca4d80e7115a1bec21689d9094e266c4e9441fa90a08b42b99493085a0054011841f1276252c4a4853b2936039c4a38e9d1289107ea4994850c6225ac29d841e8c6352142b98015004e524c0d0842d004618c461289a30a76526c0c280e713424a944cf4631a90a15cc4dc81af07921de4a4985ff002a008c00e853b2936039c053863113aa32544e74631835e0f243bc85ff0aae168c8498807116e11644d64573a926247c50f8913122e24c4a4c83c9035e526c833892c8a97088c1169493290a0df409c89b10c7e18e438c854b0e2e271c37a8573123e287c489891707de1de41e481af0fae1eda2b9c6f5002a08b401381a11da225042128955030a268a2a5c953040d088e111837c8a9310248c9442587922b9a20fd49b11590df609c89b10c7e18e431880d106fa26ac1198cc5282e3ed438b85f30dd2107c4978937126a3dd4498441f9356005401182331f6a17cc07389af212225721bec42d002a008c00e853b2936039c1be892b139627244af80cd083e08b44a19493014e01e44218e46883f24ac4e580cd085a40cc4218e8286fb25741199033002a008c29d80e7293610b44d78927135a47ac4da4139814a04e44db837d135633144e3437d8462))) (q (q (ReplayFast.packedGroup 6 0x2edc8e38b968f971dfc15292008f932b5c1f08ba882bf175c2e380df0a4e044c269804702bd1eee08187cb0fd91e163cd87ac8d8f0fbc93546a78d4e079209bc13713f11a9e0f481b904851a66821906128ed0d8e1b18fab0f2119ae297861e8cd308b432ac1b903c5194e1c98db68c93193c01c843e857f198417682bd098a0bb44208fc5057e1242321c5f909ad18b629891548c471e843d190550f09157617b899085ab19b416a432784a2094c19344dd801a4612209c0e109ad0b1e70082c687f7003c8b442a58826188c152918b0826188c1f183fb1b3a30421fdc2a50f4218b4602899513320fec5af8401146a415c31682a5180a0fec5af8cc5181e188c8328a8f125e30321fdc2a50c5a30143bf84130c4617bc2e281ed07f646bca118a8f142606ac26e855d181a485c1be91f9181513762e291af151e06ac30c81ed0f2613746048f1d242e302a26ed0e910421fec453881d035613dc29a8cd1180e302c2d48079251203e426e8ca30c850fee31181ed0c5a26644ca82a5180a104c2f78c0f07f64ec4601855d222e32148e688c50d32183c603455d933226543b187a107d6415451a43fb8c4618b460781ed054a30144cc8995181a3e144628c850aba0fac1fd9117180518b620983e30c470a9458783ff0efe485c01189590b9115763d08a35239a247c311441388263414152879b186d104e3cd89bd13821eec2e443d5802202a2152c79b054a0f5460943db845a3ed21eac2a51fd9097e30493871142097a19cd0a703c10a961ef82a48637191414281c085a349e41c34221837208b411042c7906e19949d542a58f363f6212fc7a10f46174430481bd21aa512c34a869b0cea487212bc1c50222089a076c56127f5017e20193b2807f2eac89e403787c22202018c38d11ad00b60168381007e017c01b825f0062370412b882f05ae209c7f08d4b1c7e08048008d2506260c5c6d68e1b01da383212fc05f1b150206242915c80bf0204152802d006237042c5858d04be0a94016832f00be38cc69f405f81020984152803f005a0b1c02f832f0e8a2bc2163c2a51c6d0206152803f058e02046a042c7805a00fc15280311b822e5c17382c715ae017e1008d491a8a0b44335864900be227c7f942d18ab635246a28d3d0cd6384c42084ab08da45b2163c32f0e5234fa12fd2c704bd0a9606482a504ce00fc016831b058e267c4a4820105a20ce471083db05820f521edccc3272e257c7034339896e1c7c71242d195c6098457842c7805a00fc15280c90b82173c13384d9058e0ce41008d49193a351438f82d086370c6c16080c9054a099c01f8339133e25241008e2707ab156c57084b7086a38a42448ada86730b0402280c90b820a942e7826709b200fc01682c7040235246a28d3d1a52193c02f803911be23847e482d7087e11b44bd8a0301a605140598d00863703242e082a50b9e099c26c803f0636327465d8cc3040212dc163431b8e320324152826705a2389c25b8e3c85a303242e082a50b9e099c26c803f005a0b1c1008d491a8a0b4469e864f00bd0b4609987d510a90b1e56e826115d90a960188dc105ce1acc01f82530abe157434d8b96807f00b40188dc10b16163401f82a5052a0a5c163831b04be0b9c34082d119650c6e152828d052a35e2163c2a5052e0a3419780c90b9e156c2e0831b1a560b1c6528d89260613646bf84b705fa4e9218dc2a505320a5c14a802d0062370412980c90aba158469a8e091c0e32cc70180350402011416882671bf6193c02f88e105b60b5c014900100ca344a152c03f1b59017e38f86a7096e1b1a01fc03f00be19e41528d85055e35e2152c2a1054a380a02fc0311b82032401f805f065e0c6c1008aea8637094c2af855d05ba4dfc17e403f8062370401f805f0516094c1c0820106360e4c332883d067232c465984150f920c4465b43398aba15840228bd48637097c15682b1040200d406483931bce380c12681690626099c6898dfb0166016480084271f81099e2e7855b0b82384c420848309ad097e129855f0aba1acc3308644807f19e401f82ad0562380a01fc679007e32fc1578cb2807f18b414580311b82094c2ae8561008a01a401f826e80bf0e040188dc100be0a2c12f8c9d055a34d212fc2530192173c2ae85610b820114034802905b620f47e28661133e13645f8405f84a6157c2ae855b006e34ac15282a31a82327418986792606340469e80b30256194c12f882f05ae034c4cf86b3217100b60188dc104ce00b4695805f051a0ce202fc0311b82099c01b802d1a560c6c68086ef0702095c413882f10523f843f582d7109e017c19cc3151a590c6e018831b1b8100b60188dc1063600b2163c28d130100b60188dc1040200b41ea833904ce00c46e08381016604ac1ed83151ae60b1c6d343db84a619544c5867b1ae60a946d143d5805a099c01b80311b820e0419c90010fca3f0c6c383151ae50ce618a8d08805b00b43778267006e00c46e082530d720ce4146838104ae20a4427882f05ae209c7f087eb00be344a19ccd0720021f943e7899d1b0a09d614c83da80bf02cc095805f17864004069833d1fea09d407f81010ce21b8c24b84fd2302137a133c02d067237dc69a80311b820cbc2ad82010822099c18d8bed1a26106409589eb0e1d099e12986b904ce380c2af855d05ce) (ReplayFast.packedGroup 6 0x24b61fb89a09117027c5eb4705a70e27349d8452581de2392149cb17111630fc2928293169d1b6e1ee8c0d0ec22bb2149c293136a26cc36d93b118ad1b6e14983f7136a26cc36d87d516fd1b6e62985e305264c3450f851f0c2a23140eb8c8511b2311c1fb81bd0f064e141df827b0daf0a1490e429398a6308436d8c310bc60a4c62b86d7143e49844628c850dc62dfc89b8aec8daf315c2f1934d188e141c30a88c5190a1b8c5bf8f9b01550a4e1f782930dde1bd436b8c47143e4c1c19b851f187616948ba92b507862a2462a42938ef2178c90d87b716fe243414991de8db7308462989b51366178c9088c570db6287c28f8615118a45c44c08b7e8db71de49df8b7f24361b5e37786f52656311a34aca0b18a914964458c3f0a4a1a544d989b515da268c3cf903c8d2b30849118c308a4b26d44d9852518ae1c1434a4525936a26cc2928b7f0cfe30c436b8a1f125a1b6c62a492d87de335c95a890d0b4a418461d93bb1f2e311a36dc52516fe19fc56a46d78a7e434a33fc9b513662602292c1ed20d60fcc62a86db0dae30c41a989d70a4a19fc50f8c47125a30ea149c51f0a32141c50f8c3b211a311a146c28d05251b5e3718825121e07b4835903b13ba3152365c6cb0dad2eae0718da8974f14dc0519418974b038437282f6974313d40114b9f8d0a439a5cec0e31a35222e58b888b169f30c456a8aed87c2315256aca8907ba30c24a4cc1718e9222e555888b187e2b5462a8aed12920fe40e293eb06ea1e0c1df89b51366169c7ff88d10ffa521c8bb8283050a287c5d78077169e314c28f833517ea20f409e834501de032457f88e50c8a09a498e4b4f86ba2fd24a4cad512912bb656a8aab18aa2dfc0f6860d20f20fac5769081047d2bfe3698af185ba0be2576cdbd17e925264a48c54885b06042164ad59556222c3b08ad503463034574c18307f23b2c1e8841b175e0d5c5fa4ad596fe276e4ed8a898ec230324edc1ab11e626369798bae911730fc4ed888b131a315458b8a0b87c230c24c6caab162e308408588c91016282c5bf898d07fa06bc4da89b30b4e0f2ca2181d5143e01f4117929f022230ec81f8fac94ef4bac5fa4a0b936a26cc85d84eb07d6315c51a8a038e221c2c82949eb87d642aa4eec7932079276e3b0888a931b2ebc1fe8bfe9313042c4628c8523ea42ec7e88c569117308458b8aab111630324afcc55162e25261f18c0c91a71bfc3df43638d3e0d8a3e9d423143d0bfe0de82fe8c9b40ec1e490108b6346542d887d28a671bd43ca85eb0d8a4fbc1bdc8f90f510a6e11d9032851316a403e94b883c308b40dc81e084db25644de83e1134d09765258c04805714cc01583650d3e4902038c69f058900ae54489dd21a20a244f587070a66044c1aa895f045e26344159233215e234c038826d12920a6c1bd8b991312276c53b83c9197a3c4c7a98ea91e4a3d5c015864d04b90dee505837b1d7525262998113131a234c038826d09e212941bd89491d760f34505495f833e257c024816092934fe44a48a4a84db093c1368dd493d7044c299840313d509b6136804514050a264ee8a8906aa08bc089853317da1c1c95f88d30e9611a423384030512044c5d4832905ce0a3214dc293053601146ea4a8986aa2a2254dc04b27812a2638385330e91292e7f68c129487143497f4a0d82ca01040b14a0b94160f3c1e18a7894172e941e28a7c9407044c0b080dd1a664b0c71144b5896a24ea4f5c707257d277e2d390da93bb1c1c089853309e2234c2eb909893b72e845ce850d173d275ea27815093a300ec19249af851a2e5a3adc235238905461b389d1135e49fc12786dd05f203744eb815302a205043a4898d13b636dc37e875a93b727441b389af0dba0be44eb815328d927661c1838d1d8d275e5aa89d186ce1d7c206870f08452636218898c851f170c2e380c6851b275c4e8816b051e3ce41468f28851f0a3c79049d79e2e3c2c15682951cbe05ac78149d5972e274e4e88f171e160ab472f49d193a239d41508e6e93a30a9c54449cf885e10c42768022935f42944d7840d28d5272e5838b0516121b0c58549c98356245c455841b190a52fa4e3c5e5128926be36e825306ce106c18c82dd0e921d142998023129105460a981510ce61d224c6c42f135e008a168c25505a226324dccc0918161b0c60344718e0e008c23849b1802600940d08d60872b14341ca49af8a6613ba4d6c013004a06924d1d453202d26860de901d201a4faa4cfc18d03062aaa4cdc11d1f59264600793cc9317048c011498187fa1f524bdc783077d25b60d588f2801f003c970495f83be010c0cf49498d1a405a470c7550eba1a7c9ce48df8b1e16341dd45258e0e149244fc497115905d600c817523e1219e1fd93732515215603a92e6909f078c0db8d0a907b147c9108f7e90730f9c7e78646906b17cc30d482f8f16071466683be904f007c97a4653905e194c80688268ca7194c417c835070620bc1c58e011da520d6772909b0712380475a482f9dca0e34759411982323e72414ca0b14061b145064827904e3b541c78eb4904f0e2c1c68eae8ca73f1c00886528f7f1dfc15287be8ff708d404881e88fdb06ec99647eb8dce17e499847e38fc60a9c1568f088fc73cdc1518f148fab08ac061c1b90186444a3e4cb5117461f2456b81ed20d6)) (q (ReplayFast.packedGroup 6 0x1dfc20685e910a6167c30988c5190a20bc15291c10e2a008c1ee825d132a421a417c761105d214e1ee83e113b520be1f08bfb252e20bc5c286e3184d211e1e393fc905f101441983730efe06f41df82830c1222849c383471a6620bc0cc839110a520be1a3840510660dd41b9877f037a0efc141860911424e1c80e81e501220514853884705b641543bf86651a6620ba4edcc0f0ec2316a4dac7c917b126363e48b58905f2e946b882f68e23063446b470b931a20bc3858711081a08f480a88a893430f74547471194ce1c2e385871113ce26845c14711881a1c2c11e91931f6a17148e0830d202a3b8c19b88968e171dfc20491370ae61f0c01187110e161efc206826d20a5225e1f08a24905f20bc4ed8897080a26d244bc5e9155a167c30988c51192321440588971539276e533882f931a20bc3bf8a7313b606142d18a6e94e720bc206824514d2443c8e183eb17020c349058aee94df042c2078a9894d30f8462d49a1a53a3092417c40d048a44dc41783e118b62a4c613482f881220ba4c6c98d134215261188548934326344d08a67a26e22a2532c113265126864d085a3030a299408588c91016499c1f09137184d29961f0913718b526d688788a88513140c14449b387c2317a4d0c407221e0e6c4c0498d9366263488783eb136a2a5c3b089a107ba2d8a4d0c9a107ba2a524dad10f07d645bc5468aed14e629bc53489b50666299453183dd2272299a576c5a3030a2e040858a999192202c9338b6c951b45bc2068241221e0fac2b181ed13421d840d18a991d72413c0c68a8c95570fb48274a978a7a51f2549c1af296529c65ca83e316d1287e1f08b6a93cf1dfc4edc4050f861c5401194070b9126ce4c689db14d6470c37789e722b2150c2988761143e45bc4d94a1f8dc60f744108a9728ce2a4a4f3d10f03da0fac2028a9d209e2ab24edc98d221e0fac4d089db22b2150c2988a1f22de279a50fc1af0792419c5bc49e7984a2dcc3f48b7093b70614206856304823ae43b081a2936b10342f4824114e23b8c2cf861311a221fc8608a6306b229924d9c3dd15191cc62898730934307b44cfc37d21d126364af898d115118b638a862d0baa47024c6d29d130310341f0826d13824d6c613495f87c22e12454c3e11561225e371948b14d520462f790368ff70fbc86f42578dde4c9a0e3c1c504ae04440e3903f11c91f56144807d1022225a00bc017162d1e1e3c383ba8fa706d48fa83f30ef2467c40f8389071a41d233fc2611bb2108696a82f481a306ec0f340178cfe034421080168f4f06643fd46eb91421f5233fc0d1130230fc2f680170dd64b8c4eb8a1f16fe314428a8c8318ae4b8c6288615118a45c433f46eb95da2dfc62a80d11342315c835867fa44630820a8c23516a90346068867f002d03466298981187e054450f80cd01a2005c28b8b7f0dd64b8c62893c9273205e446288d122e21ff461081bd131a0cd499046eb8a2e033462a88e918422fd41fb8345037a106411c8c510f064f249cc83bf02f2234413d81e50ffa43c45d74151802e08d41a8842281a326cc4da921118ad005e58b80d1002e505c4af401792be03444c08c3f15da2aac5bf801721ba054461d8a1f0a2201e43d380cd0dd6311a00bc0d115562dfc0d5895f0bea260461f87d3188e4a6c7dc8a1f1876033403c8761034630344cf8e7f002e39423e9cc530bea3c743e947a7943e03e48fd8f5d13ce22a4916882527111bae2978e9f002e39da177c5111ced034606882ef12be08cc7f889810f4e2aac3758c3a8f4f08cc9c946eb987e287c06680791d12005c72b42ef92be0344119898105de4f7c44042ef846630fc3758a1f019a3a2462986c51dee0bbc21146eb846651547da40d19556276c3758c5515da2d3c4af80d1143e260461f87a7201e315a375cc5513b62bb44c08c3f0dd6287c5bf8c210f4e41ac9c18c5690631dfc32e88308dd7257c11d898116aa1baa4edc95f130230fc4ed925f28c2034450f89e7015a03347248bc901d1276e4af89db179222024edcbcf1792276a5e7c95f130208ec375835b1b312d3e5bf906b18411e9e0668aed0bda2dfc623849709fe351c8b087a728b51bae61f86eb18023bda576c1ed16fd2ba61e8925a94ef35d42a749db943e260461f840d0dd630043878e86931309fc6d2408784c2021c894495f962e2aac628810b1192202c4af898916fe1d840d18c0d288a2ba461049899312276c610495f98a2260462a8b4f12be315c61f8aab0216231c3ca8bf51132231482185a70bda29dc6108779256a1ec41f586ef06ba36f4629822f0a261b141718a1f188e033409184bd092a35d253bcaab0216231c47d8bf50bda0fe41ae8c53146b1b143d4495f955626d44d98981187e17b43bf895f08024a545768a350bb2512c62991ff1876144c53b8c211f762eba5a7caab18a22dfc85d83eb1ad62fd2576c4010dfd2b56716902b1c6a0b6c1b980929513048c67d4a0b86a22a2a4e6c18320fd26064c085f3235e260429d898118a62f444c08b17155608cc5bf81ab03da08ec50f85f31342315c7c98cd10c3230ec62384f7247d26868e38bf4930312ac1498c50919f0fdc9f548a587ee31f2266d2b3023a08921afc5e324c1031626680e106be14fc0de8d210dbe229417c884104d2027c467816103260e4406293150051) (ReplayFast.packedGroup 6 0x1d8450149d5827204fc50a8a030036487c7c288c50ac61c5c4ea8783037a29bc1ee8327112e2f745cd9363068e0ccc60588d7206a05e41008c0903c60794289814d02ae3a2a4eac01b243e1c5c7c288c5190a167c1ee832713aa33bc60147178ac606e41148111043e07dc38b4a6f813a0d3413d83e524ba43ba38bc22903721c5c0f18015034928563b0813e941306e44d949d5970e1b8c61449b388060eec1df8373135f0a0ca194847837602140f3482b840212ea09cc13f02720f744234139827e20ac2fa8563030a0f744d793d1152e38143b081a3180e04e460449af8ec2284a4c2cb79086a2dea44bc3dd182920ae09f83dd1056211e3b08a8e90570f6409f463b8b4606141ee801b081a2fdc6078b81219238640d58c2324fa4a341e9881f1762202c8998e3487b324bc1ee8761181d073e5b38b62827f26cc00d813f10560f840e78897066e270463089bd0c7606f402f8b8507e251741ee8037189a304c4238984800300041ec498583da1e0c2b18bb5130a311406685170ff2390461e80ef21fe173c7ca4985976a1e0c2f9852323ce127c9c28c3d0a3a01ec73b936b0152038c26948478ac638d41a18d4d26d630f46688f41086a311231dcc61112e0cdc2068c270c760fbc01b8985108e102c1a18f3c930b26f44e081b9045a19a48d894010086047410f85c71f69073e00d8897081a2ac463081852192309c0e78b85047a0fc40d5945d233e31348028c44839f06148bb8bb507a601dc0e789851011111637284d509ae11148bc499f81760ca23fcc5170b4201ec342843525ce1fe423c48b391660e624c6c523225d25f61a18de092270fbc4c083c91dbd24462f982fb09b2135c29a884090571fc409f83e1136629a47c288d10ffa231c7d3859f081a289419b851f11ae05e42f486a700ea472c09e42a9831a0aa209fc01b12fa2634988823707c204fc0de8d0d203a4444854817900ea317c6228bb5122230f209fc40d027e102c415884798be2e145da8c270666211a415c23724ca00da09fc13f14cd1c5e0dc81e3135a329c9398111277918ee1ee8c12827f06e441582372622244c85891b10c760944320813f0e2e087c9fc85c702b2186a4c6c97d0aba0f844c685e90ac6317c62d8b850b3e3e1481c88c5118e1bbc37a93671f4e3134077932b1c563c342b4498d881a299c13689c1216125f645487f10aba0f8462f897d184e50dc5c281ed07e2267a4c2cfa7122d25f61f78779253a26044be88071056410c8a38c4c8fe30f84558892f14d118ce2018fbe8abb006c1f08c60828f3ff43c840ff8fe203fa09fd1bf216252b48d886330c76093c1298641028e04fc37486a30ab9260e6429043007d0a0614082c49303168ca45497da19229d24b9c783037a4df41dd47259d9e3b443928ec29233116427c81d7225924463428ce691eb168488246e58dca2822445c45909f2337204bc199012d1c2e20482c92566008c4cd42c9881215cc091859b044907a6204832c803b1024195401b83d20b2400e90cf00360c3217bc39f1731006e80780230a76489c9c8877f21da198c3c8801b0042004c12782530e16049417b91c10b8a4fe43a1861885ef1cf417b401d83d20b2400e830c90a70bd454d82f8906700640db91f08e070bd470b82f8803b4e443bf840d0ec21e448248853003a081482885d5106610bc00a802311ea244438182430e7e1d0c91584f51e1e0c5c1cb82f5135d214e3049387114243b200ed3910ec21dfc824840d0df6263400e883384da43b200ec40d003a005447a891912e625f412180a900f60f1c72a42f781ce02a417b89d48e171cfc39b8bcb0c310d963b088a8864f0f745af430d854a435a164c1e91d461dfc86c83e11152432461340a780360944009824f05920b141b280a683d307a419391ee83d31c2c18681e91066433c30482a50bea48bc90c83dd132920ce53381e983d20cdc3ac877f0f22247c3b090cf10661dfc1f083a7105e1f0c8e083eb13821e8c2e881ed0c12418c34d86750352404c4c083c7176920ce4f3877f0f22247c30483e113062dd44c2882f238217142e887a320c6512c7da869b0cea2e4c5ac81dd078e01ec73a482f8e2a008c82a41e98ec207a444b425f84be47020f4c77f0f22247c11b93cf252217143c4888b0d4607a40f3839726120d34161430d8e1620bc429830d106629cc537910f23860fac38a8a1517060f7448d8c1c942b0f7450a4a6f881a20cc121856314de2a346124a6f94de29c2539c30d064d258683191c0906744dc4d943278ec226ca186c853105e1c2c2068327048620cc206824312c20cdc533910f23860c3477149618b3e17a430988c5190a299c8878405142e1b8c1ee89fa87af05e410083d703d120ce3b0859f0bd2184c4628c8512c20f8461384051066403480e49618dc6257a193c32712c1280e1ee8a1292c344dc53343278e16214c4178326926705e41009320864f0c9c204876112c206e42cf85e90c2623443fe877f112e147c1d38a030f8a176411380ef027601d4a0788d6874f103413643a5874e0e9445b43278ec20c9c1f08d52864f1d84425832f081225843bf89330f8a0c9c5394933866e1d844b083e11266280a539c7a30f4229ca546c40510664f8c0b9901c94e70d0c9ee827f20a529be0f68aaa94cf10341ee825c93b7171c10f482f8e16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc451890727da137a50fc1ed1405285635a85f11d7d112e3c6844a93a30b6c4e8832a940f0fcc99f47318ab61cc2501c0a50dea47e446c8587114e242c8bf4a019406280403e8a28940701e403b8bb893f74e0461749db87fa507a2d8c5030b521de42d849d5901633aa299c4fd0a6516c637a84590b611bae1fc94070c161baa466c1bf03ee23324e7c25324fd26ee50983e314490dae1b58273075113360dc8403012e501c4df84cd137526fe0c98373224926ee9979432899b100c0dc819903262824266811d2866165c0ef8d268a4b01d404c852502751d1e36f8746935f156c6f78d2f0b39268613082c493170c7c162498187de451a4afc43310a925169ca898b2765088624a822087b7276c1ed44cd8372100c26649379a4650ca411c5f1257a039c1fd8822925713fca02491b87e64832489c9cf19790bfe3c182fe91533f9452548978f064fca324c4b70c9121562f4892a9097005c59346f781fa1bda415c3251ff116562ca90888fe31dfc503479f8c0e401a39fce4b1d0204b47214731818240b238bc12b1c991be620486228dc7044419294208db7181c3c692c0867306e4114904b06711b2e83187c48cc710bc2188ba08c47188c8504285850a0eda326c65d126d18fe2898bc68bff0fb431f455d8dde50c2270c0230c0e5232041c09f0d3a46ec041446383360a7221ec0e1268910ee1f7864c80bf06e4a47938700bd10e62978123247a453a207d38703721e0c20189af077d0eee1dd8fc687af01dc1e981d48037006c36d875f07ad0f86114945887bb156c32e8fde87af1d9c533436589de008a193c6c50e610c9612882530649073e29c84628317276c30d40fb8b4213e427040e380464aea062c5ff23b500de8f1802a8037038c01b83650aba006c06283dd01f6489c53391590a5e062c86e81ed180e302c6018c6b142503ee1ee80fa8317456486a873f0bea4e1c297802307ae268a07dd2270a76158c4fd8b63019a287c86e915916c2073c27b852f0b4247b45b240c58036157401b80e30bd20c9c0f683f114ce487c81c8f852046413c46288c70f2e32149b38fa723e606cc0d883dd132e264c60187832092301c68a8945087610cc21c8c090dee3e446054083813e1514248401b86ca038c00d853b244e198c3b0808328c2435434183e1176a289461e943f1889020e071803700361d844af83e10ec214ec33185e9184e30f462286e32042251200dc3650106157407185e90ac6006c3c188a10ec2103c0f683f107c2062c81c8f8520461bbc46285b70f321e5c642936723e603bc0d981b1109603ec0629233144a246c62640fb81de3e1446388990dde26fc4dd85e90ac6311407d8c4d215e30f478691d10a1a20aa0c5c76114d1006e0c580370036189c3b083e1184e1d840f6904f18b5062e01b83e10ec22e1207dcf85118e22642f484fb0df203ec46b818b0402448c21e8f9e8abb006c44b87610ab91b268368ac288fb1e043be8da4881f00dc4af422181de13c201bc01b01c60d94110803686c3165c34f8ba71f1108863b08221024e18741b0840f112e487c7c288d110fe0f7423e8b9b2696300a23ec3ef1805103e1b081b90f06100c82493e087af1e7c3d642218442280a1ddcfe902461b821b0c69f23a60d3c9b485970efa1d7436484710862493401142218ec21c5a01bc36501c60d8453381b9045a0f6c2e3821f04423fc45f2853b0cd246c403292d704ee00dc18b897c86c3299c2ae836514d20f5c1f08f8511a21ff41b281b90c16038c2b18361184e103c8bb83bb03322ed462281e50662145442a4361937e26ec7c288d110fe232487188c711322314821836501c61c642f485630ef20fbc81d87b7269616dc3cc8797176a2fec34f834f04c20b3403a80a3187a0d8462694691e1a31140668f8086c3439c37c836120050f5e1f08a25138226f485843bb8c1622849c387830372103c201819907760efc0f28375050a02649b580410c1651a47f486cb0b82173c26c436586ca038c1eb847d21ba14ec3f8876128c222a41ee8b9b204a301a454c3dd18111fc63b090c914dd11f61eb88a901c614ec23e94610cc60f846228c3d204a2ed223ed0c907c2309a1ecc53b0cc50f5e3f883d906cb0f741b28a8e83e31e0c9f3413f8ef2486a09cc5bb2159038e071813f07ba1d8460840e382720cdc09f801b0ac6038c0f891590c3a1d8444b83dd006e0c9ca2e8c0b0a4614a46048e05180e1fe421a8b9b06863d02076d0d5037a1e0c1dd83bf01da09ec142847d243907c60718139024e103450a921f07ae090c0f847bba906235a1ebcf8511a21ff428f8337037218ea0f8cf8511a21ff428f833707ae235a0f7c5b90b7607c40f792fd0f75103e0dc840e8c7724cc46b440f8f064e1c45089b281c704e4093813f00361034071903122b208f43b089a10ac6068c3028337024e06147618d4b07ba00dc20783430f0607145cd859d00ee4394728440f87ba0cdc44b891318050da63c9905c81c728544d080e3142a18ec207832681c728544d0813913aa3e144638fa70a3e158c50a81a3024e10341228337027e17a40c2892b1d623adc21989810f06100c0e2863322ee33ec8db904d2566469c2eb83690046153c08e80e3255926067c288c910162604537c3dd1805275650a921e8c7718ec5564139827e04e44ea94111407) (ReplayFast.packedGroup 6 0x284a1ddc1c507f2156c305878327d6497c1dd83be838f071c54783e30ebe2ac20e3ca8f0e22005a015c02b08de100400d81c708022eea015c02b08de100400d9497180111be60e8401941a00ac01bc4010f7d00ae506802b006e006c60d8bbb038f169c082c10b1192275460f4037806e00ac0e3860d0c66171c2ec801b25462fb201bc02b003630040158a0d04b900ae50681c7006e00ac08588c91016169c675948713ae2f62015ca0d038e00dca43810b1192202c4638fa7118a169c117802b00460d9c4eb85fd07fa0444a3992990dc6305408281a917b2005c2a2877908de301a01bca0d038e08bc015802306ce2a3c1fe811128e61b8c08280170a8a14fc0c68aa523a22a9a015c037037e00aa01bc113006d2a3e5068a8e838f2ffc2d394890036042c464880b038e30746758c1e838f522430686330bae2ffc00d8c1d038e0f468bb8ba8838f006c4d389ab0306042c46281d70bc60f4447989df0b0a01f46158cff038e30bc4fd91ad185930765068c1b8036301260bc01b181b0974600c3e3186d2ffea448bba97eb0f8c62f4bd998060f8c6134bd780362ea25eac01b18552f4e00d8c2c979f006c60f4bcba3a230b2506cbcb141a006c3b3892f18612f2e5068bbb80362a8a3c3c3750f0d2ee67be92e90d951b8e11783fd0dc64a7a365c51525cd09fe13f83150d9526ce27089b283df178c0f74bad89fa51c25d0c5e522c901ae14b806a8b9b16847de41758b9a05d25c6cdf301012b461b292c2949f006c5274943824e250a433c22d23610d0615b8340810f0d0c04344a79e8e219a0cfc4a7033d138e07c84e2909f34844d947d58b521f52419d01d109d1fe619a87f88fe7158441941c78806071a168c24f05a105d62b081748ca71e0485f457d87ee370a15fc2bf1c2512761c086528207147c08588d10ffa232440588c52086169c2f185fd066a01dc41e92e7027a02cc10081d1035a15f42c388750f621bc437a8103093a1fca506cabd15a104760918023023904161b28a0d02092b461fe841b068a2a1a55ec76702bf24bc00b410f893e149c087908f03f207dc0af8028926f06e43b481930332047449b446f8aae061442a88b708de07422bfc3f10afd25ae4b58b1c8b5b15141aa85ad223d29b64748c2293e3006c58f4901934e26ac85848f993e24e64596466f851a19bc4e9469991f21a6448045ad8a8a51fa2bfc8770afe321482185af0b5a2eb252eccef184d11ae52e8abc87472fac4748b5c856b1a1403e82b4800300040ef8d3a854f3c8c77f82a71cc9000635086930516072c1c081e503c64774160816b08d628e47088d9f1bfe360c1d180008dc7171c37147ff8aae179c3ff46c38d0a1b0a3f4c01b14da2e445688b8d0fd228525a4c01b183631d40c6801b1692509463247438e8648c2546c1bd033202640f24919886a13e477748b19232226a44ec8b10b72227252acba1151a01ec52a4ba58a8650f2226cfd3089a1d32527cba5149a0f0c52743ab805e0eaa5acc5a116b12ebe2d0807b16b12be61ef8af8974f0cc486347178e2e39225d2c3c9079e2bca5d0c1cb00ee2a325ccc79516390316062889b28292e562d0807b23211b5e36b83be96932cfc00d8c6e8c4f31ec00d8b48848f189c1234b93835e0f148134b8f9a422f544824b898b4606140e84b7f8a16406a5bdc6050d6a4b6c23d8fb693a30c944e8802895a32e3c00d8ad096eb006c5634b7394322b2e00d89ee942b2e2400d8aca8edb06743b68a1496e330e461689fb27de30ba5b7c1ed040e082c1f5922491231a14448828896d707b45bb4b69839a394a052c0a523e91f5e22b84de848f30e43eb824696cf0fcc580499ba566266a123c24716dd2d9628e80791ce12d86204811116c20c9406e8fac94b31bd452c4b6387be29324f4c01b06660cdc4f44b618222450a5acc5e521e92d3e30087792306335a5a2c2e71f892cee0d585a72295039636880e4966718e452246cf8cba2582218cd6120a510be0df91e286cb10bc218836481cb039436780e8945b00e49d440bf817e0b9492843958b4a0e524f9c79b25611cae4f9801b145901ae38f872a80cf019c0354065808a0aec2448551015201946d94b278efe52748e04a5d80362972577c5c723ad2bb60dc822695c72efc00d8ae2955731dc00d8b449537196c7f349438a3a250a54cc0b5152928c632d8a30952747f4295802320d928fe25b8a94947307742ce4a318e2a008c129831924290cf6127833c928f44fc1134341808a0d02482c90507791f263e48ae48f7b16342e887bc87b708b41ed48bb96462c8459286c310951946054865101591cae7ed805a8c4311b42a6445188da11421d5c1cd031d0cf6332847080cb019454942bb891222ea098c72b02620eac19e8fe30c41096603482bb04b109e614b827891771cec51c4689a5ee4b6212cc041029e0962336ca310cc314544a346398c7228fa003c66d0d1222ec00342bd8cc20bb415e4a9580723f2c21f4a93829202a251cc673058243ca518ca310a2628e2518ca3f0a3228c2546c9e9149201e456d4a758b46502a539cb0f163e0fbc58043db83720f6a538c50f147929be6d885c3219527964f28ab500f629f2534cacd159610d45684985930a2dfa533c4351621292e59d8435166528ae9038b0e945328ac5dd4907892e1bd427e88a38c02)) (q (ReplayFast.packedGroup 6 0x410c6428235114a309ca06803e818700042f18b8312ea2e144bb8029018623148218b5d06b610641f591b9114a2db2061c6110c1e141c5bc810916f900ae3b0802a8173321453589e303da3e0c5058a9c8057005c2cf800101a600ac7c288c5118e23246428fa7101602e45c28ab112d606ac8a988551f42074407780c906a201d40b085270a5a3c3205cc01702da005c06989b10056030c1ad8abd0f2a00047c288c921c62314821859f0aae178c2fe8aaf14d625040f690472046045443a8a9d07d62b5424a8a7b19fe465c55285190d0a11cc23b8e0b00ea10f2015c017005602e40d28abd15610696087816d925e2aca087c59f0aae00041718795170607b4560402b80023e144638fa70b3e17f40158aa9189e2df46268c4b030a21540f687950a26236c25787fe81a70004306823f13c627f485d94af142102e61c080170002006c7c288c5118e321440a8fa701a602e45c28ab112d6454c42a8a0507ce00e443882d72751034e0008f85118e3e9c40a88c5190a006c5c38ab3138627140f690bb22a606ac0c288552836495c01c84e3275205b43f0839d10e60fd205cc0b9125e2aba05cc7951f0a231c47d8815118a410c2f186f50a0e51bc97e917f017210ac24c87770ee61b044978001127e29ac07e862b05ae05fc5028cc70072034a061cbfd0002006c38788a5074500ae2cf80011f0a231446388c9190a3e9c4058aa916fa061442a91531f4202cc0d6803901a618c40804001820a006c0008c310ebe041400d800118621d9c6064001820a043c00d8c391356269c00090ed0e223012000c1050036043c61c81a5005630d428f835f0e22234460287fd00021dfc4d589a70372102449b8ba9066a030c0f287ed0a49030e0dc8199032602ba000c1a50c1a006c0828c3506be232487188c71f4e1c446028bed0a3e167c0878c390efe00ac2f18573185630d43bf89ab134e049c0dc860b185e154420480c3034e2ea42668261068622cc9918fe9000226820d3c07b29710696015810f020a006c50c92971871051e1b091fc822706348e8410f820a006c4d387af028e069c0d2810f005606e4082801b1f0a23144639043102a07dc0898c05031a048c92a8c2d215a07ac2dd822707d6100c3d98779183d07de0878f8511a21ff44638815118a410c0d28127020a006c4d387af028e00ac0dc85e30c1a30ac28d81230ec230140c68cc723a22fb42198c2d0dce17e47c89331186a03240fb8203175207ac2dd9177044e307c1f58caa83ef049c00d807b066a2fb409e80c90fd50696082801b134e1ebc0a381a5034f1d7c61841a58bc6043c082801b185e142430a88c71f4e044c602818d20bd044e082801b134e1ebc3b08146821f041400d89a70f5e00ac50c810f045206e482589a7135643e2087c02b09c2051c08281b90bc6006c4d58b731862301411494a5031a0f8460f85c70ba617640fb8339034a4b7c0d38113021e2f2c61541a78ef207dc2eb859f045226ac61781a7185640fc6168db9118a02ac2d6904307d627ec3db41a7a3a24c0461688c5212e075c82181a71869051e14e84e1003604140a38c390ece041400d8c3103f230bc7cb94691856247461641f99f0a23148218105003630dc3ca840f183e1de43d886ef0b3e4ad41f58557135600ac0dc83d10dc2089c0f581f915822fb461683490dbe2eac195832d05ba0a1c82943d19f0a14244638fa7005606e407783d120bd103e082801b135600ac0dc89bf0806112c2078787033207945f68045008236947c743d1840205e498f8136828f051c14ec105182d051e270801b00560414480860d0ece06e430589ab187230dc61a8c310f2a0d7c2cf88c520860a7460f8779256a32bc8bf83eb185e1bbc09182270dc2174c2eb81f90ca635d427a92552716165c0148097028d0a760dc83d10f060a72270c01b005604144808a1888df509439c888a82ff05fc8d044218c1622841e8ca8d137e06e42018a09023a50cc2cb808d1a4d02be3058d37023a50cc11385d3015d0d2e21082fc853b100c8bb86d684e3183c28c86850e65044e0898ee683df009c3af81a4838f0f8c601415f808a09c2082c3fd005608ac20e4055a48a283a01bca27144651bc50e402b805601540af85a7003600dc082402b805600dc02a815f0306006c08588c91432202c57483d082bf00dc5dd4055941a306c01bca0d006e0152081c0311d95032e1ab94a080ab071c02a875f02bd01560e3802b141a0154512810b1192202c2d38c13030633ac5748c2722ee2ed202ac3e300aa11bc1fe81c7021623244058a0d245a488c5cd9443180501561f18a0d182a1e541fe846f038e042c464880b118a410c46385a70056283430680cb00aa3044601851f195e06bc3bc9443181641fc0e887b11736048c60380750dde4afc350919b260e45ec6c0405587fa11bc0658795038e042c464880b118a410c0158a0d0c1a05e40c2801718061de4a2187b1182226544cc8b9b0dde1bd41a58c0b17ba048c370832d06564afc13e82db00520a746ba85530b860152065c795038e042c46887fd1192202c2d38a0d040a45dc2708c11132e264c5cd851f066a01dc41e813d035a032c0f7810289c345dc0e38a0d02f2061400b8b9b038a13841fe8783077e0a0ca03807718220cd441e8bb901de302414e88e488df00ac506840187c6) (ReplayFast.packedGroup 6 0x1e540fb85130d8a4ddc99240d387c6302205cc1370f960a0c63080b9055204dc06980fd0bee178c0e08c2714ba2f1c09f85a50a121bbc61e930718990706093878324be51843ab8bb5058e0d4c1fb89d303823ebc6bd4283855204dc14183e305c730544748c028507488c05cc2a901a603f42f180b918be318428f8bc70c2a309c46288c9190a075c40588d9189a0fdc30382830fb24c1c7cc900d06420eda141c3f70f0604dc60982a901a6049c07e8c3d05ae2ac423181bd034a0efc7db900d04f60a0c05491ba85af06ac4e640b987c60aa40f6813701a6049c00085e3182a30443ca88e92046280c28f835f18060fac6058bdd118a23244688783093e0d1482190e30ffa0b5c0de9385077e301c13d85a501722e6a16bc60d0b2109be55988e91539034e06980fd01b31d9c3e540d381b209bc069944f144d034e13780d3144e2acc1b388b484df03f41378767289e26ea137c0fd29220aa40fc8a25156226f429f81ab06c62ed43b388f3182507e60f685e30f2a27ac81141ad87c6305206cc0d901fa31841f18767182903660fc80fd055206b41378a25137a036461e85a5261a2972137c0fd0ece07b42f1879520460fac200835b261506b615480fd035a2ac42d381ab14ba1e0c3b38c13038f23cc3ab857d176906b615481f9026e07dc20080fd292217dc070835b038e06b43ec8443039e14e493c826e838f07b483585e30c1e231c47d81c70bc61e5407e87830eae1ea435e82fd0afa0b1a0d6c1ad180d0aa60008b85053b000407e83e30ece2d7a137c757088907e609b8bfb07c62f720fbcbf5182106b61f18c3c834b06f446741378ece03f2097c2fd05f209ac471410f821e093c4e7410f8dba1d7423887450d3e214c18b82dd0cc6268a084c01907a903f600b8711021207b407e8017021e2f741a2841b07d6413c601410f81fa2f245ee410981fa00045af40fd8ec200aa061c7330c2500ae00b8711005502e603d937a806f14ac061402b8056005c2cf85e30c262314642803703da02e460191f5209e30541f587be817300ac07e83f712e500de05c802b8056270408785e3002e167c30988c71f4e00dc0848a5d24223182084c02b17922fea015c10f03da005c2cf85e30c2623148218c8500560d4c6ce841b15160fac827803f185100ae00b859f0bc6184c463810f03da3e9c07e8037005604241a2898f2422164a084cd8f01fa043c015801703da04246149229209d042600b859f0bc6184c0f688c520863214084402b802e00ac3828bc9037a1e0c2cf85e30c26231c0f688d10ffa232487188c52086075c64285fd17f22ff428f88d90f2a00fc5f987ff07d6446c24a8b97025e01d403d81e517de05e49c2925917e104be19a8127027a04ec97680ef270a465c87d8bee821f043c0008b84821f178c00b859f0c26231c7d380370002043c4bb9210821f03f4000810f025e2e1c00b859f00020d4c20d83eb256a2db2097c0fd021e00045c3802b002e03f40008b8311ae167c2f18613118a410c00088c711f62db43bc917f0f2a32bc5be851f119623ac46887fd0bfa07f410087ff092a1ea438d871f126604f483e8599025d043e2f180170b3e00ac30988c71f4e00dc46490e3118a410c0008783021e518482490d50d06235c68a8977170e2d445bc898515861e5428d807b21ce12841008477026e4de45be410f837a1e0c2f180170b3e00ac30988d10ffa00041fb911b17062d4428f83350c7503f600b859f005603f47c2816d03da18340008127047e2a1c0d2841d07d6043a0d2c60d0002049c11f8dcc82db232440588c7102a231464281ed030a06ac8a993ff283503f600b800111ae061453540d380022e1a061d0490d3a3eaa01bc255049e22ca015c02b1b3a00ac0618017006e000430680d3144e284c07e818d034608fc75c40d38186005c015803713ae05b46308c1301fa034a0b6c02b06ce005c01b8f85118a410c64280c303da0f8c60a8109a45200fa061c02b0ec2005c01b8f85018623145138a25190a410c0f689eb007d030e1b3944f1516042201bc00113fa00044eb8b8507c62d7ca278abd14d500ae01580370056005c061891f11ae05e46b0816d124e48420b6c7a7046a05443ad826f1065043e8278a9c8187030c01580010c1a043c11f89e325a21072087d247021307b400b8f85118a3214084904f07d622fc20e4109953a527c5f540c3805600048e38b5c806f1efc1ff802b802e00ac01b80c301fa289c60a823500623baa07ec0170b3e33bc07e82350e22284a07ec92d1dd600c460140c3805602e600b80010e222d7a01bc02b002e000430681a31f0a231401b80c301fa02e411f928e81873e14464880b15660aa40618c1481fb00047c288c5210602e2069cf851192202c1f1818d1562030e018885e806f00045358b5f030a040a015c0170b3e000401580c3124e248c4fe8a2719de285c0de87830ec20fdc4678a250f0e0efc2258373050628441a2803701a600a408d82db0eca20aa069c19904d20794020905305ba0bca01bc5e3144600044fe8f85118e23ec51387950d8207b446285fd0aae21d47d39043124224942cf8a1d006e043c37a849b093203f43d887770ee623540bf87e51f4228b42b540c38ec208d4a0087a70002030c5c381ed261a30a4a06904e818708d4423859f018607b47c28cef118a))) (q (q (ReplayFast.packedGroup 6 0x8fc0878bc906f21d743af82b905c62654131878107a21dc434587910cee00842a9822b1e9a3cac7a28f59052a0bda010c6e725621c0c2e885cb00420c5c51c81bb036e036c01b42e3944203f44f642b980460d1420d875527be0ff411f810f0ebe005c5e483790eba03440bc89ad03b2235c1318a210f020f443c882b900424ac216bc0d113310b1649e8951103225c215cc55304563d641c1838d1e9a37f476740218ba2172c33a879c8027008400980e71bd1098e3ce92c884734b4c95e82fc845719844a18c870a2232320fcd40704f640ac1ba93dc828f501c18d4125830e05f43e640cba8ea0d7201bce8d0e2e04b40998e7a80571b149bb92d880472f2401b8357058a4bac01591d30d3e098c9218022805708ac3b382c5006e0d5c211823304564bac01587650d1609844d8814725de4bc43ac81f922d6010c7c981a10696009c09286e880570ae401b822b01960d5c3b3802b05c6316a115c0cb18262f24115803706ae108c11980cb170a00dc1ab822b08360fac21182390572032c0f68aa1144a083440f880b0622060c16b919f188a3e4c61e4311806e0d5c11584230472032c55842e38472108a162c0cb07460ae60658b1c8457032c115826f81a62c72115c1c7168d0496359822a8197032c9798036819704943b38037024a032c1ab8423083608e411989b10eca1a2c0a392ef25e207e48b5804307b23e4c33f8f770dd21acc4be41f98eb20984302835710ca0b0c3c78311289a25f417a86e51eed051e345876506ae09841cc8d0b06ee007c00880270c8a0b744be82f50dca039a092c0cb006e0d5c211841b047207e4a49812504c6474a092c0cb006e0d5c2118233238e051c065803706ae108c11981f90eae08e4a4985f10ab60de4345860501a249e41fd84dd279a09bc3b188f70c8a0b747ee82f905ea208c668812506520ae4211823907c62c6c6df8b01078a2942137c03706ae108c11c94930be218147c991fd0ec60f747bb8af120d907e60658379006e0d5c21182330472068c8e380d1028f2bd41718b5e81a327646ee8eca811f023c6dd408b81160342065c03706ae032c3c1827b07ee45dc0fc40cb806e032c8e3826f028d098e3be869f26d211f49cf874504c6262a137c0d3055108ae17986e5255106362f7818d0ad9051e01b83570456471c0a382610d3e0d743b282c50ece1d6400b831f06ae1a7c16282830e8a1d2c35e86df0d9a13dc549826f12d22622137c5e713f2231c7d388fb1a2a45345254147845600dc1ab81470d3e09bc0e283f924be1bac1dd93eb1f8e43340088da084df2c642f0803704561a7c8e3835706ba0fac58f87950d321ea458086bd23721d3448684f728f5051e58c803704561a7c86a80370456471c13783eb16022d4c11f8b1f256a051c2d28b1084df0d74115c037019600dc1ab83b704f60fdc3c181f9877e06f42c84105820a166423488e4820b3e7427a85d7128d00de5e48037176a00dc5d1810527be00dc119822b238e0e545a8410583f2072c01b93df047e08ac0828bb0845700dc56b41f9806e4f7c0fc8239046629e45248a63238e23a454141f9806e4f7c0fc822b006e09bc0698b56845708ac0828a8084df00dc102836683f300dc9ef8a4904561f2201bcbc927be07e41198037068a09bc1ea83cb08360fac5b6807703564a3440f880b1712005c3b38bd8879709bc1ea807703f20d149ef8239006e0f2c79c8e75066a02b49ea83d91f264aa474b80cd18850f5650b826f03f20d149ef8233006e106c1f589bb0ece005c43189fc84df07e48e393df046608e401b826f156107e60fc834529410f463c0935283f32f2401b80d318b600dc06981f9238e31720fcca6d170107de7c288c71f4e29446658af4806f2f2458091c7006e0d149ef823913de07dc3bc81f908362e641f587b31212202c528807707964cf473a85a3015a005c2f8909c83f30d144f781f907963ce419a8b1a83f34f7c01b823914a107de5308077079607dc73a83d9015907de1e581f91e7100de58c81f727be08ac56391c707a227bc1a2828316322c7c5cc8b671b962c048b88ce5118a257458a80ef26ca00dc8e788f887a34f7c11583b7958e471c4f78b19163e2e641db85af0bc2281c58643b796024dbc58d43a381a6316a1cec01716022c7c8238ac6872b2ed44748bb686cf26d406987c886c706244ef436180fa338a1a9c69d24ed0ce62d38077203e3dfa154cb8114da317214ec75f002d09be1378a6a85070084009824f04a637a407386df05e907e64fb8335169507de52889ef163a2c042d3944320de3ffa0e3cc5b07c6303a0e0cb4d15a6297c2758b0c835b06d41f98e79210906962d381ab203e4ae209bc5a703564d4495c40d381fa036405cc0b901fa00042f180d3170a31846228137184e06d48fa83f3103e32141ca880b118a30f40d28c13075a51145128ab1046a027c8da90490c7e317a0d2c4eb27322ac4512819d278904de0698137182600045c281ad24be51845da896d156206f40d241ad8f0600040698b8503da02e462285e318be144c30a88c711a220543fe83f7035a2ac40de892d077e08d413d8a25176a42b419a8179263e1b2a0d6c0d300022e1409b8c130f0603f40d581c6834b4b7411a81a5201a3f1c08481e481a704dc0d680d303f20a72069c137035a02e409b80d30bc6) (ReplayFast.packedGroup 6 0x5f436743a382fa10c21cec17d12c10e560be86c8870705f437c437782fa50ca1bac17d0dc90d9e0be884e810f05f4043436582fa234a1aec17d11c10d6e0be862286af05f4384419f82fa067a1a8c17d1b490d2e0be86d4812705f4049434782fa512a1a2c17d24290d0e0be9058864f05f489f431f82fa165218dc17d0fe10c460be939e85f705f434b42f982fa34ca17bc17d0d350bd60be85c885c705f437f42d782fa468a16ac17d0f390b460be90ec858b05f482942b982fa405a15bc17d20c50aa60be88e4853b05f4368429b82fa1912014c17d005108ee1a8823b08450a365c5801b15990a2623686a2850b19f41de427985d63f12137c17d28a6369211ac26f046a09e427f8509191909e6599826f92ce09bc283850b147909be4b38a3b0a3e322211acc8f0c721454645422f846a08ba124c6dd00a908fe7c2906f14e908d600d895884671e2c1288255080e07141e0422f801e269a115c34300a9088e17a805483f305f46a841f781a647220f6c65d105d07760da83ed0b3e07da0e9c5a703560fb41e4934103a907263448326830f0d1c02a417d801e26ac00d895c801f003c02a412585f2015207ec4cb28f903a617d805481b3092412683a881a701640be802f0aae06bc09287d10fde20ec02c885d0202034c45b83af08ba09e2069c85b10761dd43bd837104f20ea2062c1af247500c62cf85dd0c26234443f83370061016e2cf85dd0c26234443f88c910162314821885d07de1de493387b70312016a018c031082d00ae2cf85dd0055018e3ca85a30aae0f2448d8b4f03a641ac67280630ce205f40c381f51c622f0a02acaeb00362fb406280fd00aa2fda062caeb00aa1d7c069405595d6006c5f680c50a7633440ee903304660a6c44080d90ece1e941f1805516b62fa45f38a1f17c50366575801b17da03640ee40c595d6006c5f681dd044632d43b382d1242207e42198aeb00362fb40ee829b01d240cc1198fa3196a17c444085ef0f4a0f8c0e4805516b62f845f480cd03da1e544748cfd018a2f6c5f188971f722e3420f8bde83f32bac00d8bed03ba40cc1198cb5053617c444085ef0f4a1ad43b3817903f20f8c0e4805516b606ac066892b03da080c5f188171f72202c83f8bde83f3220457581dd0ece515a0eecaeb003607745f6842306a22bac00d81dd17a203a49768e8881a7006c5f680d317ed07de47890c080b7169c95a81af07924e8420b81d507d221ac02d41ef8bc235f20eed3b717d9073e122822483932a1444041c198d2006c59b417380362cd20a8c7211e923dcc3968f70821f2f5c56b41038c6a1b6c25440cb80ea04da011cedd05623952007c00f0046275c08780cb18b6003c1ad8a8b001e043c0658103238e522415441038196043c58c40cb801e276c007802313ae034c5e491c70046003c06589d7289e0702065cbc90046003c4eb80d30046003ca278b01238e294458f85a70195008e0078b55045e043c0818b8102e6008c00781510ebe005c081810f155a0d6c4e44173821e040c58c410f801e08ec5aa4103801e0d6c545802302061d7c07e410382061d840114103801e276c08781c9020605ca0e4cb1f1906008a0b9caf3158a13ac5264103820603f43af802282070e04011810f053a1d7c0d1810303122942087c151001d008e00789db004502e658d8513162501ae7d38815283649c442a4023821e003c9ef823b18b6043c011800f27be08ec0358235238e02e45568c5d18b231040b98767002d071e27e8bad0dea239c39741738d8a1e542d181850fbd051e28786852881043e069806b801e4f7c11d8b190046003c9ef8235238e2c742f08a510b4e3ffc46388fb163e2e6458d8a351625008e00793df0476043c62d93df004601ac08791c70ece003c11a823b05522ab400b818518ba1e5400b83f7001e03841ad8aff1bd208ec4db814707260a1482941478b46038417e86bd0fbd043e069806b801e4f7c11d8b190046003c1ad80e11bd24f7c8e38aff04de003c11a835b00d61d9c1ce8e3507ee055c0a2836503f101ae3b38a51002e169c7ff88c921c6231c7d388c52086003c58f8b9915ae2c6c0358b1100fa0a2428c8685162a11dc24f8115232d01ae4ae800f20a6345421981ce8047003c9ef823b238e02e458c91c7001e4f7c11d80b906b603846f4823515fe008ca48876320da043c0358a508047008c00b406b80d62c7c5b38ac6821f0fdc3ab8146804f00440138173120902e605c81c681c70454071406b8b4e2c7458f92b51601008e0fb826e804308ac3368a3714e2291200ac69326a9004e3278a3e801f003c3b08022801f008c1a2841b07fa2f243aa875f0eba0de400b8013001e181497185f50346034450982c504c61e041e8868b0f2202b433c8b9b051a36dc00680110392194c6648de3055a3832009c01503de0b5a007c023068a106c3aa93df07fa08fc087875f002e2f241bc875d081a00842df85c10b8617142fc87ab0026003c06882e300d61e442cd906d03ca1a9416e82f905ea1aec38192d7056e1c3414580a30a9e28cc7b68f2b1e5a0b54756406b8f5617e42e285c30f1e0ae480b83d10ee252043398553045607747958f6f1cee3d140358f7085731a0c16e86bb10a61c348fe89b8801f004c3af81d9001e3ddc32982f905ba405a010c023068a106c3aa93df07fa)) (q (ReplayFast.packedGroup 6 0xc0a08bc5cf0b820fdc26c824f0abe0dd400783d90a6a14e42c5811705621a44247411787b214e400785350486173c2e083f709b20bb417383f9022e108c1a78fe5161d108e00d8001183231e208bc00f0486091412785d30b9e158421187ed022e00a21fbc24f0ac2163c06d83f7011a07942ad8561072e4b7a206cddb1c0e0d4c66143f7801e0f6429a853907d309146b74065848a357c255824f0ab6158402280650342359c694864b007a10fc44184db07d20bc405f894f1ad237040028d0287d3357c25585cf0b82136466982e71b82080454c43d98b9e170426882f109a50f1600b8abb0036296a1ddca5914c108d61598474804313dc11a8fb100410a9e2c7858b0ac20a9a1a7c34f15ed0eae00783e8874f0fbc20b887710fa410c830927520750e162d3943b266d0da61f8917110ee4d2a1b3c3d321c10d7611782d686ab1de44c0434f881a0fa21a5c5df27c90c460d583f1082e404c43b887b0b76410c405942b0f65029e0da80a685ab1e8c26642c1830e0eea081c5cf0205009e00f80268533179c36041a78a06069a140c693050109de27c889e818b168c0624263870a0eaa128c14128a101b6128806c84a7094c131425584aa1d4c14d40078532001a0cfc22f033d0936145866e8267140c448406585820192095c5030fa904a60e283668243299c58b40ad89fe10d40958133025a22c47cf405587b206b400d853b05aa048452b8939049a297c056805504ed02b600d840d015a015602a8b6282430f640d6801b081a14ec1a58129015a51841a782ef00f214443fd8e6f1e8a2c2c0409462815b049c09080ad069239ba177c01b162104a60d683d905aa0d2c13b946100aa04a213bc3310036103456d8adf024204ac5704129835a0d2c16a801b081a0f1413b807902522c240958b0a84ef06b4093832f05060cc41ec801b081a2b6c57c82ef04920d72094c1af07de0d2c0d685a9062242544038809101a075c8218899112609dc8dc8128869706b416a83d9003614ec5968c3f166a11642d4855706960cc456e946100aa2c1c57d818907ed0d2e00d8b2d00f2049c3fd8b0728c202b456e83d31ce90b560d68127081a19ac21c823c84ef14447ac424d8bea1d543ae945305a906b6565840d0a762f942a392271f464564537835506960f640d6868d259d06b60d683f10f2a006c12687490dde1ed448588a706d230fc59e8b2f205e4752126c01b074e0da41ef8afd0eb20d420d6c01b04ee2b3a031c5a309c60f240d68429049a018a1b4c01b089a0da4589444d80362c521b4c44d00362c440afc43502bd0d2e00d8b1c85ab0d2c16a87ac862301e42d481af079207544038369083504ae07d812b16b1029e05385b50b66281a053c6010ef216246da40558d3e1d943ac80a700aa0c42271d06b0b6a2d3a097c351069204ba094c01b16861794206853b09ee14bc2a08b3f05de2ce424b915f231a04a47d444d58be208e46fc439580e204921b7cbd516410d4e1568303882a2ea2090c1270242006c52a42ef9662006c63242a780e600a2148c3fd09a9048650089e480e314bc383807106d9042603d82ee80e30dbc181812306260c5c08a81210e0e14bc8078253001e0b74335915906a608f47d1874900e20fec1ca8973001e091c12e810f02120a4415382951e210dbe18187070a5e0b9c3a4436da47a13c2004c4db10ae0db41b780090c520b62036c0bb00da00a2270cc971932176a1c3c0150571098e339826284ef103450a801b051a29a4226815f89f23da2084d3d702120e040af82771f8e0e1a26ecb7f0fea32140eb9186899b182435b91c08563077c12242a1854239b2155c7e305620aac78244c9a22a41bc062429380360a4c63844bf899212fa158c2b10fc505ce38c85130a0e05cc6c6850718cd132e00d8b00895f0654014446f892e22b435e846e87d3306c57a43e787d2006c1f343c5949e294c57b83c5160512a658c801b18650c9e193821e8943006c0008c32818f0b6c063449b83564472235d0291a2909be007846a820b048c082405584de0152209c41300a908e611c805489334d8402a42838506015206dc0db00a90eee1dd8054875f0ebc02a447d93e60152239c74700a9118e4be8054888b244402a437586ea0152221c85300a910f63818054810f021c02a4431a5620152215caff00a9108e5ce8054883f34ec02a435186a20152188c31100a910769ab80548837210c02a44199c6a0152207cd9300a90be617c8054853b0a7402a44018da60152178c2f100a90bb6176805484d309a402a42e585ca0152175c2eb00a90b9e173805485c30b8402a42dd85ba015216dc2db00a90986130805487ff1b3402a4349869201521fec6df00a90bf617e805487f71b6402a426b84d60152179c2f300a90d661ac805481af035c02a40dd81ba01521fcc6e700a90fde3008779035e41a483f417d82fa01521facb41003631ca1f9c3cb001e30d2031c1ab0f2a168c1e49171123610ec031880707e503860708054825f04bc02a43f3852e07521eec00f1555022e0dc809703c6022c0c9811d07ab4fdc0144117822e031a1e5c01b1635098e35c829a82fb05f413143c182fa4842097c17d025d04160be810481b705f406d411f82fa047a13fc17d04fd0efe0be8b8e877705f45b043b782fa266a1d7c17d13a103960be80e48753) (ReplayFast.packedGroup 6 0x36c07084c7007220dc1c0800f0956014c2af858d12aa253c034808d034200f4122823d0a760fcc094803b06fe35046eb80f71be100f62e985d10b9e17046b28d4f1a0635546b48d59052a04c2017c0050012156c70985cf0b824e3c13384d7090a14d470080090072003c2c781e5005d00e600280530ab6384c333824f0ba615842c582bf04f200e41708267090a00f418483070762128c143403d8ba600f418784a3054d00f62c5858d08e9002600487a5000a156c333855f04c21dba017c2450ab60014709858b092214dc26280530ac206846aa8d591942359c6948d69039a1ca413740098ab600147098667049e173c2af858f0b8200249818483001e00bc3b783970d220794a3e837508260fa2017c0050ab6384c2e88430801300142ad8e13049e173c2b0802f00120fe432180db011e1d8470b4009800a199c2af855b0ede0e042c5802f0922384c1278561001e00e401e8455089a02fc6e0800900ae189a004c03b001238ba01ec0050cce157c2ad876f072e384c0178039001e173c2e084990c4e0174016803d19e101766988cdb04022c72017c55b000a384c333855f0b1e131c24285390a6a01743b7839703ca003c130802e80bb156c0028e130a6a14e424284c70b1e01741cb81e5001e09146ac8ca11ace334c69482b312c501762ad80051c261214263824f106e08ac215838680b337146988cdb1bbe1aac0c8405788e211ca01ec02d0e5a33b201dc03b0e521cb4714403b9ba61c9c6ed40398ab6384c2e7858b0b820afc17584d6805f09146948ca119a6080457289f500ee297a009c00f163a006c61b4005822e0e5c002400987ce0b4c43440079b222f3c5804005822e0984007858f0026079400283930702001c266825b1b8237246988dc5195a25345518a7b00360f1c0048262800f163c00981e5000a019400382e105ce37246988dcf1bb6336c4a684b70402295a003c5c10ba6045c130800f0b1e004c0f2800507260e0423685d10b9e370401d82ed000e337c6708ccf09c200bc0e68bbb007100ee6e48d3119b625341008a508027001408b83930702004c15e8dc91a62373c6e2803d04c20b9c1788dc119b6080401c4013800a045c1c9838100ca11b400782610026370417084cd1b9234c46e78dc51bb6336c1008035096e192456e8b23110e0f4c402818e802711b408b800504c201141c9838100ca093c2aa824b0026096c4a78dc91a62324c6e78dc51bb6343c0b4803d084e193c05b8647108a21647e487cd11860dc4220843f00c201741d0874f0ace159425685bd03fa00e2009c2cf001e0e042368125000e337c6708c91199e33a467a803d0072006c0fe8c2d002612c4256803b02aa2dca01dc55b001e006c61880750aaa15844578aa325ce02343fb8029102202c441c4039801e00ea003c00f070202d40038d3d1c4237ec6f68201006a1aa416c8b0f15ae21141e98986800f003c1c08039000e10a46a28e071bea00ee5878ad707a60f1c0c7800980122002003c29f0c91001608b8393070211b41278561000a015c6e08059129e0bc4130844d000e122408b832f04c2003c032803b082a37ec6ff8ea71c0e12c450d403b849e17442e7855f1752286419a8c3505f60cf435d400785e2003c0038d41084634d2003c24f129e00ec07b8ded1be237d46ca864b0d521ca400340f7801e162c2c6858f01ee34742118a4081ef003c931884510b21f3c46180f7084609d46cb40f79c060e7c6d1403b801e093c4a780450ac2162c03483410052072c07b8e1f1c0637c468e8427007a105401d8a1881ef003c07b84231bcd03de007858b0b1a163c5b984231bf62904213803d007705a4058800f0496498c422885910061f34461818f01ea03dc1cd801b16ee30bc01d811880b3174c08b839300ae0014022802d0b9e15842c6858f19c210540078261175205ac1df88df12fe0ef202bc005022e00b433284cd19c2333c02b82e719e9015e674803d022e11b42af858b0c9e098402b848b19da094c2588cf9087e22141824057801e10542448cf10e520abc5718ad90a8a15045de8cd30002090a002c117005a174c2e885cf0b1e17040f28005099a338466784e1055a10540e6800f04c229f2002c5d10ba6045c2c781e5005a173c2e08261000a338466784e1055a25ba002c1171b8209a4130800f0726163c0f2858b091a123c3328065049e158417883d90a4a001405d806d0052015c02c8205055a105407f8a7d039a3512102c00f1b2e0a5c27189fe81ff0ab420a8bbf14521d8436284d080b332c46618cb319520a541cf8bc4800b045c2c5848d0b1e07946e082f10a4a09a413080650a9e003c19780e707ee02c4102840d1992003c2c5858d0b1e00141a98a40800b0014096805901fe21222a7c00f1a0632840968b728a4b0984007815319420d4c6ac44e397520cdc5d944d18e32354c2688335178113464148a2f0666291a266c06501d511d634083b0889b022417c416b805a3384157829519e205ac66a442999ea08046a24117822e162c247865b049e157c2e093710d2205f21fbc2410a8608f21ecc73b0d1e0ec2009ccd31ad2357c69480b50402004a08bd3c311d901962e785c107ee13641fc855b0abe4d3c08b85cf0b820fdc26c824f0abe0dd400783d90a6a14dc29c846d0b16163c1cb81e30d2201942474423855e)))) (q (q (q (ReplayFast.packedGroup 6 0x231c46488d11f4e438c43f80b1162202d4018934b069e2b5c0458097017e102410c821d163e1de40f786c72692411458e8793162a1bbc3cf89c7162502fe58d851f001e2c3c19b81270c1a256405f8b1f0ef24d248228b150dde041205fc4e70aa202de1158f3a816b2c44093839b0c1a17f458d800f14e6139c58a8551034e116456b83a50a3e003c587833704563cd2058c00f161e3e14468887f037202c49a58ad726da1da2058c00f161e3e1446887fd0372147c19b81270c1a25641f588d702f21a9c3f68075013204ec07782a8811f2c6c28f800f161e0cdc1cd808f11a221fc05883eb14e6443c3b388a88163003c587841707861d9c1a7408fa64a1d7c58e407396d62c3a036c19b095d01963ca86c5038d018606685ed11ea33cc21a889c80bb17d4345875502f900f68a2885480730ccc19a8a18806f08b4045402d8bba0d8a002c22f0782001402e822f164e17142e885d50f420a940168fb50c321d9c3b2835b105e0e0c185830100e6096c1768445011d00b63bf87a10f4607e2002c22f000a17148e080b5005900be56b807714a100b600285c5238239ac01b802d063210f2016c77f0f2200142f9805d005e00dc03685f10b8a384c8e086ef00c200b435087150a9a00f400d803904ba00ec5a4402f806e00142e291c1005e39aa002c037045e01941118005016202d63ac8765105d02c618c87be800b01940028fb500c20174117877f0f8647042048072811f47042ea805d045e00b43bf891f0f220d1c1ce867727b101ce3d18609054a0b14047865280cb1dfc3c88665000a3ed430c803700ba08bc016877f0c120d1403286930d420e7415b8a31024a012c06080730a9a13042ed821902ea07ea039ccd101cd01960328665045e00dc03682c7088618dc518839c80cb19941178345000a18647da803700c2017401687670eb20e5c032829b0f1219cc33b83d10baa2104039831709ea153405f84d880e708bc332875900ba018401b8fb50c3200141cb806505360d1433984090c1219d433c8125009608f40dd81b7133e00a2032c3450c6a1e8c16a839d04320aec1298125009608f418f81e4800b00dc036822f005a1ef48e68657133a4dc40298261000a2a6a01bc22f005a01cc01b80fd00c901ce32e822f005a3344418875506ad019616b8830806f00dc179806500e63ed43bf806100ba08bc304879105ea0c648e083a90cea086c047c2a5047a097c0db81d91a1500de03280731f6a1dfc32e806100ba08bc01686090f220bd434180370f361e843d182b7068e0bdc33a82c71c021d9c0d4821b04d2194411e90ef011e02c45d48b73066a02d45648b25164201ec26e40b597aa01ec72782011c8902c600d89e916e62b5c00d8f39078e2e9c582408f95c60fd439583cb1722318c5ca8c6c806f01cc3bf87910c32470415d8073045e1dfc3c8878923821ab4162802d06860bd4204861900ca182432e82b9106212fc4c8832304aa00dc02e80d1142501ce01685c50c9a4702032c7bd045e157c0f64061845e0f0202ec05d0476018202ec02d152e0d74418805d0c1217c47d1876727a24f3c0328531054a135409291c104721ae425340618a9200b454b835d1062017403082fd044601942e28e6b06324702032cfb502a61862030c9e70c5a00b454b835d045e1dfc304866506b60fac032831923821ef41ce85c527a24f3c3c886530d161a0c0d480b1003601cc8f9808f00c102c645d89cb00ae0f2402c40658cca279c0168a9706ba20c402e822f0efe182409280650eb220bc3c891c10f7a0e7434993db0b8a0ca47da814b0c310196025862d06ba1dfc304935d1c2e18dc06b8065046e2e948e287f3033d019615291c10dde08bc332835b07d618b41ae8a97005a02d42a180b11152019205ac22f0cca0d6c70b83eb152e384c316835d0c3e05347eb80b1007b22a401e40b193ce18b454b802d003601cc05881b503562a7a058c01b06ba47cc40e8fa701620df44a440b180360f1455a8a91031a2afa047c37d0d2901ce3f4828c80b3016458d406d8bea1e1202ec06d00ba1862036c15b00ba3ed2032cb2116462cac594884b11fa2c92030c26f078a29f455b8ab50d862ae202ec5c5164d016656b8b1102562c5202bc01b14a1014e35c86ad044500be18c8222805b0c34168802f00a600b2017c02f198a2f9448a801b1251014e3bf85472262186201ecb251646212c0af8b2080770f8c587402f8df600ba01ccbd3164500be093830d005b403c01691c10b8a18641688743239900b68e6873d05060b4200bc8c5069500260e281ce800f005c618400580123804002803b090e156c709824f0012157c017837500a62d1422a8039106e003c33380070cf60e4c6e08059005a33842118cf0800f001400488370072156c01784550076003c2c6858f007a0ef4003816b005a0c0c670403d800a00241c9883680770014017855b1c26093c2af8375098a162c3488490805f002401c8005001e014c2ad8e130ba617442e785610b8200bc26380e100764c0c02b803d034209146b28d29194235546ac8135039a0ab44f0403d80ae00142ad803b260600bc1728e13049e158406d80e1001e014c33385d30b1e079c121803d0ac2162c2c7811d00e5015e002855b1f26384a01ec06d0cf225e4113403b800a002401782e51b82156c709824f0ac2) (ReplayFast.packedGroup 6 0x132c0f6419980f201f407b834d021d05ce0b981c109fa31220aec15d0e7e03da0b5c545031d046e0c2849a823310bc1ea40b18dda02c207ec7950bce0ccc20b937510f103661e483ed0b46180c8278f8502d64d0c1c281d303ea23144308c8501b207da073c461031d02be2dc85ab22a23e1a038c0af0231012e038804a8153078494081990051012e02580a901f9012e02580a906920e52025c53b0a5e38ec2e1804b229e046c07340d3845a186a007c00f01a502d600780b4812f003c04b4073801e01ca125c00f052500e600780388493003c1584173801e05ca123c00f0951070600781c0848b003c1234243801e2dc2120c00f145508fe00788cc847b003c4fd423b801e18ca11cc00f2701000e00780028467003c121421d801e090210dc00f047908160078c2e83fb003c58741fb801e26a20fcc00f134907be0078c0483db003c60f41e9801e30b20ecc00f1545073e0078b768387003c2054129801e30e2073c11501cd02a600780a90a5e187c71d85c3087236c411e40a9825238ec05481c30e6e14bc2e191bb09d904a60ad81c30e8214ec297873706da187c1288071072e0bca054c1c30d3e14bc0e1873706da14ec96b861f028a170c276846923c21d04054804502510186288806083870d24921412980e20bca04fc09f031d041613b94250e36222a062c493031d028e00780c51629020e051818e80770c4c179401d84c20b32004c6fb00362c6c0078005001207640c780830952178401d800f022210243e085d9044e070c15292cb252e00144668187003a0c9408783af05f24d6413481288077003c2f087a50dde09c401d810e8107003c004811103b21e941978333021e007401dc0830075007620483250efe0cb400e87c104fe1d941524009803627bc0078105080e08cc0e781c50efe00140ec87a50036063c45484a9163625ec28d9365066e231c4688fa70ffa00243b381e9162e03bc82f813b02f201d43534009801e002440d8a5083d3101c0e2860915da174c2b98fe8820b003c0ec8acb003600143d284a9020a09b403741e78456043a0ecc01b226e2c7208fc21d2802047a0c7c2ef031d073e186840705c50726231801505ba0e8a0e3c3d300ee0c420cfc44b0f0e04ba08bc58b0b9e384408b8dd28337239c82d873483231d840ad418f801e0dba0c6d177021d05f6007824482eb1a1428e931282d706d42d383c905d105a6455891680c30614030410f801e043a0afc041008a0bf20adc34902b6057c3a28701045e1bf415c813482bf003c0ad8349045e1a7c346844305ba0ae401d415b801e092401d4135801e00ea098c3f10afe105a094c6bd05f904860db819303c9036e00780da823b1a141b041199e9e3d5425b893a822f0c2c277410581162c0207fc38f071a3c4a07ec349044503de0078b7281b7006c1ef834e81a730cc8908c2c81a33ac45b48edc80770974454803a818b006c61740878556021a061c5170a2a0f72060c5dd0b3e132201dc03b186d02fe85a93b5082d017686a865700b902d612384a114e5013e1c8804e8163384c87b8840815f24ec25984b51ea102ae2d39070812f38e461b40938dde1f5a043ce7319b2396a041c11104c246fc0028409069a522419288cd010e0b6c18a80930585016602c8b13001e2c3c58f8779073629cc1a78761163a335c9f483b9121a29442cf85a520c22c5c5889399069606744f7808307e5016604b8b170b3e003c58f8779073629cc02c8f85256a231458e904313ba1eca02cc09700b22c5a04bc00f161e1d7c58e808f87be01fe3b383aa80df0b441864059811627bc1cd8b1b001e2c3c30689590ac6167c2ee8f8511a221fc03f8ad703ba43041e38ac707d61894539877f226e02ac2b98b1d115229444668385030e06bc881817900b201d4160806f0b3202bc1348d0a80df2c6c3bf8573162a141c89b8b1d001e2c3c56b833312b201bc37781c901862c4c3418539092101be08891370efe07a43e2831b0ba21244247806f02a614e47098dd105f901fe58d800f161e3e1446490e3118e22644629043190a17742cf8563011627bc1cd895712b60a2c0478b1f14e61de484f87b306aa1edc56385b70f321e5c58a86ef0de604445328e2b162602e4588812123a210dc25d84b9117200d438d87db00b6173423c845b00fd023e4f7808f158e003c5878f851192202c2cf839b0c1a46fc5289267018a05e41a78409119a0984685408f801e2c3c7c288c91016231c7d388c510ba32142ee859f13de17f44ac895712b60fb482791c903ea023c19780970162294411f90b701a6074a058c09d05ae22a4130841f06d622ca04bc00f082a2c3a047c00f161e3e14468887f118e3e9c2ee841707860f241a78a51013a0d64130856f059a2c4434189c719722c4c35e80e105f9022e1cd8b1b001e2c3c30681270116090c56385ff07860f241e3834f14a22b5ca008767162e09849b68d0a8117003c5878b1b066e049c30689590116294412285a71efe06bc1e488c906720e9c498880b15ae2c7c588926703aa1c2c164817900ea023c58b8449258a3f5a047c959001e1834093808b048a2c6c52885a7161e0cdc1e483a7163e1c2c20488cd1efe2324405926702f206bc19c8ad70a3e0e6c2ee84c9069e0994685408b9636147c0078b0f12b206e40478b170aae167c2ee8f85118a)) (q (ReplayFast.packedGroup 6 0x7260c8802a80b3006c1ef8058838f06e411484090222089205fc0bf082e15d4481412b81f2141489540e58d064fd410c40c38bd60fcc06180c18d8a4354341873511fe1ea2057c60707e6030c09d80ef03da167422b80e501cd016e19881c6801712f425d864f084e002a015c3f30116169c00d805b00264cdc46288c72086226466b82150256076405c80af019200aa057c6c50bc212f49e380af0146152c10b402b80264cdc462904319ae08543bf812b03b21b1400d88cb11d607dc03a838502f207ec0718b17018203641d5802b042e07243c98409021e1f14199931682570f24009808703ee01d41c281790c1a06bc0e580e104de09d405182370256043c0e480da80b709dc13e8217003644dc10a805b04f109f6275847d042909de13e83f30116021c2d3860d079206bc00d81cb03b202e496c85df1ef6231403a8c8504ee09fc10b821d26720a06077815c84ff006c89b875f00b2030458b42778c1a0e6c13b427d8116006c07080b904f909de1f68277016909f600d87610756030413cc75f162d09de89b821684eb058407b8111043909be12f811502c1022e00d808a84db048c886426b831e1964128426781ce13ba093c1270c4108ce09389528437049c119417d824e05f20b3c127043503de0b380f682c7058c07b416582ca03da11bc23701ed08d611a80f6812b025407b416b82d603da050c0a101ed022604480f6813f027c07b40e181c203da06fc0df01ed099629f80f684c714f407b425f8a4e03da12ec53101ed052e0a580f682a7054c07b4141828203da0aac15501ed096e2a380f68293052407b415782ae03da0acc15901ed053e0a780f6822b045407b4111822203da118c23101ed043608680f681af035c07b40dd81ba03da0a6c14d01ed021604280f6845308a407b4091812203da083c10701ed05160a280f683ff17ac7ad41c98456072201ec5ed007902b63c181fe804f17940564025804a009a0b6c5a302d9025e3d7809684b311b4229425588da113a0c7c491031d094e245818e84a312340c7424f8a42063a126c52b031d0926223818e846f14e40c742358a5a063a04ac095031d088e23f818e844311ec0c742198d3a063a050c0a1031d026e04d818e811302240c7408d811a063a04cc099031d07a6232818e83b307a400d8b1280af015c0ec421796ea073a10ac9f1025107e60fc801b12ad07ee0fd801b12b503b60ad80ec842713e423741ff838a26ca0fbd3370b4e06bc1e4901e83eb119c38941ed8b1638520e6c6a1031d06fe0c7854301ed0176117805c83431b1427e84970bda1e544838bad03fe516a0cbc541031d061e0c88012813b027407b41738f261e5420d801282e31d7c3b3801307c60eaa0b7c535031d05860b080f681ff03fc0b7838b1d7905be07f8ec882a3085410b82190551050e1b98b00825b321482187b50f661bbc2c3857b0426088443a40e58d0a1732071c767026902f61ba917c81771f4c503889b0de61bc41f385b70f2e21b421b88d4807b033401e8fa8810f061c07b405384560984008828105890126294818e807308dc07b400980121084454402184563cf2008c2dd0021007e34f840e803309ac1fd82228023014c00886410c6a18bc1ce40118042014c32082f3002200646f282f88033008407183f30032004411186b100a618f432086350c5e0bcc087801f00721a8c67f837505f205cc4168e771e8a0a8c78c403980a6054200fc01f00420044029864105e60be44168086803f038c00c80110042014c31e86410c6a18bc17982230d460dd417c80dd105a11947d18d188033008402982f302860ca40a781530022190417c827d1db2043a008c22305e619041ff802107e6004400f804900721ac402980bd0b8e133c07280190386091419581430282045430f80ba80330fcc0088019037e044408c83e1032e054c2788725048e05cc0008e771ee23d640e683ba817b158401c82230d5e1ac405e81c30c164aaa05ec22305e60ffc010803900a60cac0a18141022a044412283f30c3602f405dc1731ebd012611180bb0ac205c40248fdd000607b2072c64103ee0534195832703850126320863d044618d417980bb099e0a740968019009205bc010803900a603940cb81c30656050c0a0861e832f04441188118825b18d4320863d04460bcc05d81710ac21abc30484c3053a1ac42ed800501cb17ec0cb81ec81c70ffc11140bd81c20bca05dc2f3009200e401080530c82038c194863505f209f4126810e804300e411186af0c7a190431a82f301ca00840968827046a0dfc0fa8249009202ec0d080bd045a4b32124c22307324d3a11ac2f3025a209c01c8053049208d41954249804200e400281c283eb18142f88730825b1004111402184461004179882704460ffc07b80390d62014c1278a7700423ab47a28ef5025a39dc12481f4849f0bcc01c8827046b088ca2881f59a1607b201cc22303ea014c41682f303ee0ca4195827b076a0ecc3c886350c8218f4111835107e60dd4179810f03ee1ac4029862f04b21a8c2788481007216743028173275900e631a86410c7a088c1a883f305e6158417c80391bc507de20092d683eb39f40fa40bb809218f432086350176038c1ba8f7683eb274c08741ed8c7a190431a829d0269021e166810f010e08d43f182a11cb9074e3c682848383) (ReplayFast.packedGroup 6 0x5e4123826502d606440ec91d1026a00fe3b38b16806700ec0018039001e07f401581c1222208a410b90ef0052091c0fd81f90192054c07080dd03b2177c01f80a309f6125c73b8615118a231c642904326ce50c444c820d1f3e12f42dd81f30066193c3d987730ded00fe0bc81fd045e013c46294310dde244c279819501ce474458b403b800600e400781fd005607040de8029010e091c11785770b0a161c1dc801303220fcc01d816101c2035c0ec80b90bbe466482280a30dde13c42528103057100ee01c8577000607f401581c12222091c2c383b9002606441f98229042e43bc0bc84f70c2e23149b180a304be08d40ec91d104f1003e0148003010e00e412381fb03f2006c2f1800100e6085c01d800f0aee06c40da81b304124e340e088c5118e43bc6429043102a05e410180c9016605840388405042a4d7c01f8013032208f411c825f020207643f780cf0f9901c680681f0801f00e41238001042e178c001800f09ee18544628c8523e60fac038808583e2403487740718072091c00082170036178c00784f70c2a231464291f307d600a40018087016a443c09a807102f2067446b800680e304840f28d0b037609a413083ae801f00e400d82470002085c2f180290006021c1178161019203840ec80850146003c30a93c9118a05e464290ef23e602d41f58071221e0fcc9e38012810b013c46288c7190a20548f98a0507d605e487780b50e2a4a848b3407180de43bc05a404f94860d2c07383f30432063a01dc0390036091c000821700e600a40018087007624d48a5820b09ee16946428161118a03840ec800f0696039c279870707e500ee01c82470002085c00181a90aee06d49c681c1118a1e0c64281e5201a2dba014c003010e00e412380ef022a044410b80292222070401581b503fa24d427b800f01c203da014c0390222085c08a810d020e000c04381410296091c077822f005201b4038801b000e3e142cf88c5229632140da820703820fac3c18b6f14fe013c01d407182f207da014c22f03ca00a40de807103f900a600d824703ca46ec0d481b7229624d401485a5001e092412840818146039c6d740718056070201cc003007201c40ec8081037e096c12e80a307e600148888215038246c480c8216810300e430f407180720492001c09d00060eac0388157093901c60388081007220d2040c07100060eac04e8247093a027c048809d02aa05340ef80811baa4022040c0ff05fa14641fe83f280e3000c03882470072186c2fa813480e3076400183ab013a043c04f850d01020f3404280b1012202740aa81df083a03fc173883700e102c624e83aa810b000c1d5809d029a1272040c1d900060eac04f81fd0226001c00cc75f0269000e04e810f013e024403a800303fa006401c814502ae053412385a5271a2324871808103b21d9c286800704aa474421a82011d3502062d280810146127c8e784ef21fa0fca040c5e321ce400c342843305220fca00cc00303fa0274087809f00ea006412385a5271a23248718767000e02140a7808104ca097c1f98b9f040902060ec808123a210d41008e82810b027c00c8003048e1d9c04880850162001a042c019048e000c0fe822f013e021428c850107e6028c08a91ce810b0214048808701c2058c7428107040200a40c98eb68163076412a8d5c8033000c04f80e901f616640ed88330032186c37680b10b8617cc00384ef03b224641024019813e02740878019000607f412d825d04c60fcc10281d90eda04ba07dc003013e0274087801903fa024403a80fb04b6097413183f3040a0764a3c812f80ea001c673820116b103ee30d86ed0be6001c0ec82551232028c02583f328be339a074c09f00ea03bc0a481150c361bb410285f3000e03ec0ec4003810a02441178003007203a40dc8111023103a60018039025e4074074412f813e027408780030072006400d807502f2067458b80e91f4a0fcc67381d9024b098c41a40e9800a070c06cc087193d006634283f304b6187a001c085012208bc00c8029280208bc0488085003200a40c9802b0382006c0a18399013a19940bb85d70ac206f412380030702043c04f81cb02aa05140ab814d03a6036419983f3229e04bc2c187511471036608780d907e603a428681d907fa2bba074ce8b1d823cbc01a8fee81b31c6428c868505123d0a00cc247013a027c04880d902aa05140ab814d03be03a400c83f30a323d1200cc0e9048e006c16d828f024a00641fe845103b215c42869409162d03a6123801b021e0ccc1f982db051e049400c83fd08a207642b8850d162e10d420a8f4e81b30364197923881b3027c04e810f048e00ac0e08107003643ac58b8f851192438c2ee85a500ea03641a4815907e61464342827108ee439c377845709e6028a06cc1bd01ae058c0f184f702f21562045c4572212039a02cc2ff01d100ae123802b011608bc03782470056022c02c81868057091c0e4801300b200ac02b81c9026a091c00d81ed162e08bc1cd806f07e6071c10b81dd1f0a043c463809d04c23e9c0908d0b02f2417a015c1c91fca004c00d81ed162e07ec123802b01b2016437d82168393091c11281c900ad0896123801b03da2c5c2ee859f045e089410b923505ae0852112c22504521952112c179003607b40fbcb1711ae091a0f6c75f01c5))) (q (q (ReplayFast.packedGroup 6 0x4d2027c0430b7616bc02b8009048e1ebc018800309ee013c1f9833700ce028c024805900ba0304009406780ae000c19b800900d2091a021c03100ae002412387af0006010c02783f3066e019c02480a300d351743ee82170c3a004a033c057000600c43d78009048e010c02783f3066e13dc00d878300b201740098b990d8a019c11682170046260c0cd406787e6015c004824700ba004c362901d02f2019c00385a10fbd019e02e80e280b312ac02b8003024e13dc1f980570012091c0878685000601ec0de90d50cae0a245d08d43000d013e00d878300ae0024123800300963e948e98197014608b40878217004604aa021c0570012091c3c1800300860fcc022d1d321aa3e8c0878219000e01ec072404380ae00241239159002617ac01881bd045e000c19b86c50fba028c022822d128a219c334818b0086047c09a404580620024123801b22b22e6400987af0c02085c011804e8063015c00482470f0606f430281fd00be085c0398031014605c4003804503b2019c02480e700b216741f585cf14fe13b419084ee80cf015c004824703fa000c02281d9019a00c4051804b07e605c4003805f00e608bc3fc91f7021e018e02983aa80b3012c1f985e90c02456400980970d8a013e096837a808b0024123803119a2028a018c0570012091c0fe805f00e6085c30280030062076429d83f31406083c00983eb22b21d840764031925647ec0bc807521dd002602b80030c1a00c400480450436444410b82150c1a0704122802b036a48dc3bc80731f1a001c3af8096808b183400081fd00560704201803101090026117860d008a013c00081fd005600240e0404f842e013c001860d043600c4888404f8c1a070401581fd036a013c0314045800644dc10b91c300831bbc38a87b9014500d60fe807324b100c6036860d00061e0c01880070ece0eac01a821b203a12740ca8fc707c900d601880070ece1d7c009800101b607f2018c06d00ea08bc001859f0062004c01a8fff11a21ff4022804107e6147c19b813b027a02cc0048003002600d41f983370b3e3ffc46388fb003606f430682150f2a435414c80c322ee100c235844b0cae0a2454a4041808a01b40188013006a06f411783df075602b42018041033d0116001806d0c1a01ba01ac60d000601c40fe403180da000c018809103f900c603a806d000618340c883f30a3e167c2ee8611006224740ec83f911a21ff43c18337027604f407780c911ae05e480e821b0c16011401a806900ce1d844604045808a01640af40318c1a167c2ee800303220fcc28f861111a21ff446490e3118a01b43c181bd00ea02340418099021e0cd401886cb03fa04ec0778035042e2dfc8b780a3042a15740574035837a08bc20182a8806318340c883f30006020c0878335013202342cf85dd0a3e184446887fd0f4a01b40de8075045e02440fe813b027a03bc05988d702f200d480e80d504361f9c0a8822710de0fac01883e681231834038c00100df086c3dd406d8c1a000c0e0802b03fa00040e781b5009e07bc031812911d20eb4009875f246e092a031c5e3000608bc03782a50efe0fcc8d4835f0146231438a8c85297e1f02027c1c10c1a00ac0fe8001039e06d4001822f0ece001c2cf92372796452c09483eb01de03e405187150f8217543d087a303ea1d9414d403f8eca3faa01dc0e7046a13ca012d1770381008e1208216802b1d9c003cb170036001a008c011007e004400d8767000d00461178023010e00940878261002a0044162402583fa021c0018057030a168c00780250067001410a40258006015c2d181fd030a021c00785e90aae180401283f304b614ec02581730c3e07640518231092e084c0398875043222ac4af80c4801f015c1238001001e085c10e80c905022cea012c1fd0006015c0c28025042e01cc019803b009e06fc131814703b1013e0fe80870006015c0c285e90b46155c8ac8161012e032407088dd03b210cc21a890704a2039c051403b8006015c0fe860101de05040a5915322b2207400980971f4e1ffc0358855092a076421994a88067000c02b803301de0df48a94033810e000c02b81850b4605740b280c901c206fc46e843503b10096043800300ae08c4088815d02ca038427b81bf023a0762011c5630006008c1238005042a01541f9801b00ae021c01281c10066085c1188111206205945cc81bf04ba16c405140338382001410a805700c61d840094025810e158c0018023048e001410a805507e6006c02b822f0f061d840298013021e0f4c1998e6900fa06fc79a80250462085c120942d0e3a03f2012cc9f01a2059407b831d004a458a011c00300ae08bc306802b1f0a0704464880b00a6021c08783d3006600e410b821d0356008c87082191dd100e60568403038a03740cf403387e60ccc79c4029848e0fac2048405042e07040da802b0c26252c0fe400f80023e8410b4003800600e400781fd00560704877802907d601c2014c0030072003c0fe802b038243bc0148215080a01c2014c0030072003c0fe802b03824444114821721de05e43c181bd0052021c123822f007600cc0b0804f07e60244051860704be08d40ec888923a2231458b8c85135e3edc106806d09d207ac063409189ee00e412393630dea2314343834b046e0762027c003007207f401581c121de) (ReplayFast.packedGroup 6 0x52a2023c00d0d8a0074002821500060f4c1998311042e2d3c66b84571216044427788eb19ee028a022c0310086025401981350ac600fc0218031044210cc0198013006e179c00185a3003a00340028215106a08c40a282171f66028c08d856903fa4d8c4554043806200cc00980370ac6010c0ec85f3106a08c40a6804509a6135c023865f04b1011610b80130bce155c00282150f2a003424a849f01461bd422c850309be228c453807312160fc49a34043806200cc00980370bce000c2d18563001a001410a84ab0d8a10d428794950146010c02286ef010e045479f84f109e61c8c24a8457111d011601880330956003438c850f00261b1421a80370ac6010c7b28dd1026a08bc7b386ad0589010e0238254806f00340028215037e098c12e81d9292a028a019d03102ae4562018c01d0006072c0188011000e0eac0d181891ca10076006800300ea00cc003801d00220eac0c4813522b206fc131825d03b20414051401d800601dc0878079006601d40e6822b006e00f400983e3003a0eaa01ec003000e1d8402e83ab1726070201bc00300ee043c03a822b006600340028215039607f419b80370ec201741bc8f310756068c1c48ec2806f07f4001801317320f7c21d83ab08320702019c075000600cc0ec803100f205bc7d1403380ea0034002821500061d7c0098533014600c403c80770092039c08781cd031d00c63af80130022009e1d583e307be07f2010c231022233ea006c00d07e61d9c0ad400d87e6012c051853b03b2003427f8497000a085400181cb000e01540fe8061007a065c219834902d2075c10c874b0126094a006c3f30096028c29d81d9092e001410a81730c02000c0d6825b03fa0034003861f22b208c4009821700e606ac1f18965075620245c48075002100361f9825b1f45002602480a280070024123803300ae002412380030f5e00c40e087790042003429d85f302de0fcc0698217048a083c05180e7131a3ecc37780ef0f6e3e2c9e9400d8042002412381d9006e009c0cb804907e6028c006806703f9003602b8009048e00c40e081d9004200dc013819707e601240518043042e08b40dc822f23d201141f583b7001a026405490310269011602b8009048e07642f68003019a008401b8027032e0fcc01881c10092028c0218217045a06e424b877903f607e48cc8d11269215e422f845d01de03cc409889b043e505425e81eb0866193c35f8907215a1e5c0bc817f0d6a001a021c057000606d478e945d03f900de02b8009048e000c28b84ff07e6012c051402780ae00c40e087af0006009c10b81c3048a010c1f98037008a05c40fe403780ae076401387af006209140e1804307e6085c0e080030042083c05180e722e21fd400385e5006e3cec02681fd06d2079a026d2e7019a01d4128826b009a3a62021c0570012091c10b80310382000c02581732676028a01bc057042e00c40e08003066e07f403991f5019a281c40e813f0b6e22648f2402780ae00249f882468043015c004824700060084013822d0dda20d400381d9086a1444777804304a9009e01080570012091c01881c10f5e000c10b81c3048a009c051804b07e6147401b81d9009e01161b48337016e043a01bc0210f5e00c40e1824500ae000c0048247004e028c02583f30a3a085c0e08037014e115c4c68fb30dde0c3c09f8f3b066e07f201bc5a103da001a013c0570012091c01881c1042e06d43d782450006116428280f91ef24f4c0ec8821104a14ec453890f19820fca010c0570012091c0018021014611640228027042e0144a2e81d90a760fca013c04500ae00241238021014600c40e0822f000608b401381d90a760fcc57383c70786043c01b83aa804f015c00482470042028c00184ab024e0d247719033004e001a028c057006207043d780590005011602b8009048e07f401080a308b213dc01881c10f5e000c02283f30a7607640288059842e0914a1c405180ae000c00482470a760764066822f045a40c400983e3075600dc819810f175e001a022c0570012091c0fe81c1045e000c05281cf037208b40b89031000e004c2d083e3234a0eac4468037034e043a010c0570012091c025852307e607640108045009f015c0fe85ed006207040fd81f90006085c0399171027e23a405d40218012091c02583f300ae00c40e087af00060fbc19b804f042e070c1b48021021d013e02b8009048e011609183da8087011c02881e08063015c0048247000600c402181d90a760fcc02285230146517402f8216808b002412380570086076429d83f30be600c43c1800301a6085ca2e80a3093e0114073898d1f6649bc1908a7e808b00241239159008a16840718006808b015c0048247000600c43d7804303b217cc06982170a760fcca2e80a30c0a1e0c0de83370036008c28e81170b3a115c022810f22b208bc02c40458a760fcc28e833700f61a140ba90c5111a03bc12b94308087015c00482470f06000c027804500ae0024123804f22b2004c02185b900621e0c0de860500060fcc28b80670d8a028c03486ed203a358c00381790b3a22b4073406980ae0024123803107e6019c051804f22b2004c36280030a2e0cdc25587af00361e0c0de822f0c0a08b401181170b3a039c02c810f00f61a14084873503be2dec4778007112a1684045405980a6)) (q (ReplayFast.packedGroup 6 0x5e002800100160fcc19b8003001a091c2d3821703564ccc464880b07ae043c01581c1045e085401e8130802b08ac770400f81ce003410b800b07e600040028247022a08d401d84ef0dde1c5424f821503b250c400b400d800a000401581c10006072c00780a301ce2a24006817d0469003e00280030396000401581c10476174c0e2860b2282002c1f980050006072c000802b038208ec2ec800f048e141c89a88c503ae175c2e38403047e0714117845703d20ddc83d84e503b203bc1248cfb02fa08dc06f84d2801f0014000802b03821bbc37a91890429002e00280030016072c0b5817d00020d2464d8349000a091c001800b049a028c0e5816b02fa000401581c11b96085c2018c9e801700141238003001603bc1a4800f042e06ac00a8211190a231499b8186802b000400d822f07d60d94011400f800a000401581c1048e000c0e581110806048c0be80a30a123b842088eec8017020400280010056070412380030396002c0be850919f63a9410b400b86920014000802b038208bc00181cb001608740e28403001e09d406e82a903d2356a007c09501120aa2005c349000a000401581c10036000c12385a719f6059410b8075014206ac08783d3034a07542f0934100260fac78380228003000c0fe800107e60d2401040018016001412381fd000600040e5821d1dea003c0058005048e07f40018001042e2cec07785130a0e0764051849f04cd003e00580050006091c0fe80010396087400785191de9003e0fe8003001e06040bd800b000a091c00082171676072c10e81fb03f20fcc1a480152116146c3e382331dc22134145833a802b07f41f983490006003c0c1800b000a091c0008217167603bc0e5821d02c603840ec850d1dc20cfc428884d1f86136c9318edb05be03ac77988bd1dad002e00181fd00160054007c005048e000410b85e3000604dc0cc800e8043003c00ac185002a001a007c005048e000410b85e30006169c0e580cb001d0056001818300fd002e002824703fa000c00082171676002c1f9816b049a03e4051400b89ee001412381fd0006000410b8b3b01de042c46388990bc6169c0fc8015004205b402080f901ea03c405180e7049e13d40ec8495006a03340bd81810015008600a80050006091c0fe8001042e42ec1f585e3046e08d40ec80a3221e004c1f193c70756004410080ca802b085400a84f7000a091c0fe80030002085c59d810b118e23140eb8c850b4e07ec0fc88d901ea03c4051824f03b200d40668183085a21b41f386c503fd00560028003048e07f40008217217602d410a871909ee06ac08588c5046e08d41218097010e005408788f3003b1d841d54015839a09ec05082ca801b09b40918daa801345dc10b40058006002400e83d3021e00840068337000a085400d801522b22e6421d81c1006608bc029401d804200340048337000a0854001801b002a45645cc843b038200740e58b65006e0a2c119401d802a456409a8021001a002419b8005042a000c00d801522b22e6421d81c1039600fc0ec883502ce071400e822f004a043c1e980bf07d6112c3c380311cee02f405640258042000c0e58005002a456401f81d9106a059c0068009066e085400d8b990876009201fc021001a002419b8005042a000c00a9159002612ac28b87dd0146039c019804307a6043c0e6818f04a61d9c04d803e808700840068009066e001410a8003003600548ac8b99087607043c1801d0c0a0c446ff9101042d00ce00a915902690056010800d00120cdc0028215003a181400181cb002a07640198049014651743ee8425042e004c0e081c50ebe1d843c180070756068c0c48d4b1ca2088c2ce4033804200340048337000a085411780030ff60704019810f006e00f61e78062806f002400282150042003419b801d00060c440c682168067002400282150042003419b80030ff6070400a8719024e076427b801d00b60f4c3428217006623bc39a86bd0d8a09b45e680128067203c44a9434802b00840068009066e001410a800302de148c3fd80a30382517437a821702660632004c021003a000c0e581fd0012004c3af9159007a001c0878185002a05bc3b082330346394200ac00d066a000c0fe818509ee001400e871903b21fe497380490fea1fdc12188150271002600281fd004208543ca83e3075600cc00a8009000a003438c8215000605bc29180a3047a16c40e08419021e0cd40994015800a0f8c1d582150f2a008401b800983b20054002800d042a000c2ab80610342002201bc005001a008410a822f0006072c0b785230466028c02985b1038100ce00281fd001a0f8c1d585ef042a1e54010801d045e000c0188e770ece001c2d1818502361f7c88e82170d7a1b140d781d9038245f40564031801a000c0e585170a3a142c0ec80a3106a127c073915b02cd0086018803300260084003803703fa0f8c03f4037806200cc0098021011e001a010c005042a00c40198013001a007400185570b4600dc021809501420224087804500960ccc1e98311042e08c430d88350b86076402380210381012e00980370bce001410a8795001a08bc0258231022220d408c81d90b322b4412980a30d060192025c00303fa06142d18557003a001410a8601042e01cc0d581d1100e202443a881500d61254a0d81d90192) (ReplayFast.packedGroup 4 0x3002600140068001005607041178053004d000e3af80090002000c003800b079e0072004c005001a000401581c1000606ac004400b800a091c005800f07e62224464880b0a32000c2d3909503aa02ac03a818900220eaa007c15b000a000401581c1003e00360018005048e0004005810f002a0fcc007800d042a0f4c03e802b0382006c2d3822f03961d840098b990bc23ffc0d288c51192085c821880b06ce16041f58349007205f464f401580fa222428c86851192438c40593b906cd003e0018001021e0f4c005807d000a091c1d5802d0032001a006c00300020f4c005807d000a091c00683ab005a001c3af8fe4801b000c00083d3001601f4002802b0382091c2d3800d0c2606944648217107e071420386fb12f60fcc13983330569003600282470bc21774009876b000d002e00280010056070400182470396002c1f9800d042e087400780a30a0e44d44629363042a101406c800b07e6003c051800d042e000400282470006141c89a88c526c6085446887fd0056070400d81cb066e2dfc0208075005e3b1420c82a4801f001412380030396003410e800b07e6003c28f8001066e169c10b81ab2666232440583d7021e005412781d90bbe08ac00b8029193d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29489 : (runProg 6 (evenMask 217) (s29489,get4 s29489 0) p29489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h29 h30 h64 h78 h87 h92 h93 h108 h122 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u30 Z688 30),Z4789,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1608,(R Z5495 u22 22),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6548 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z164,Z3620,Z164,Z164⟩,⟨Z971,Z4947,Z971,Z971⟩,⟨Z1873,Z5792,Z1873,Z1873⟩,⟨Z2626,(R Z6920 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z323 u23 23),Z3878,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1176 87),(R (R (R Z5127 u29 29) u78 78) u93 93),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2054,Z6102,Z2054,Z2054⟩,⟨(R u87 Z2820 87),Z7406,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨Z1307,(R (R Z5263 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u43 Z2221 43),Z6324,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z773,(R (R Z4854 u29 29) u93 93),Z773,Z773⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5657 u29 29) u93 93),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2490 49),Z6638,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3680,Z186,Z186⟩,⟨Z1000,Z5000,Z1000,Z1000⟩,⟨(R u109 Z1924 109),(R Z5966 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2674 124),(R (R Z7035 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4005 u29 29) u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1193 87),(R Z5148 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2076,Z6156,Z2076,Z2076⟩,⟨Z2846,(R (R Z7511 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z507 u78 78),Z4484,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1364,Z5347,Z1364,Z1364⟩,⟨(R u43 Z2244 43),Z6380,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z826 u78 78),Z4884,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1755,(R (R Z5727 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1031,Z5023,Z1031,Z1031⟩,⟨Z1973,Z6012,Z1973,Z1973⟩,⟨Z2745,Z7232,Z2745,Z2745⟩⟩,⟨⟨Z381,(R (R Z4080 u29 29) u93 93),Z381,Z381⟩,⟨(R Z1227 u22 22),(R Z5179 u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2092,Z6214,Z2092,Z2092⟩,⟨Z2879,(R (R Z7672 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4548 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,Z5380,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z920,(R Z4920 u78 78),Z920,Z920⟩,⟨(R u107 Z1815 107),(R (R Z5752 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z6794,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,Z3816,Z289,Z289⟩,⟨Z1122,(R Z5082 u78 78),Z1122,Z1122⟩,⟨Z2018,(R Z6062 u92 92),Z2018,Z2018⟩,⟨Z2777,(R Z7337 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z402,(R Z4156 u78 78),Z402,Z402⟩,⟨Z1244,Z5238,Z1244,Z1244⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6268 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u122 Z2985 122) 124),(R (R Z7814 u64 64) u128 128),(R u124 (R u122 Z2985 122) 124),(R u124 (R u122 Z2985 122) 124)⟩⟩,⟨⟨(R Z613 u108 108),Z4735,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u30 Z1535 30),(R Z5435 u22 22),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2332 45),Z6484,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3433,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z741,Z4794,Z741,Z741⟩,⟨(R u87 Z1618 87),(R (R Z5600 u29 29) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6558 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z174,Z3639,Z174,Z174⟩,⟨Z986,(R Z4960 u22 22),Z986,Z986⟩,⟨Z1882,Z5818,Z1882,Z1882⟩,⟨Z2651,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z330,Z3883,Z330,Z330⟩,⟨(R u87 Z1181 87),(R Z5131 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2058,Z6114,Z2058,Z2058⟩,⟨Z2827,Z7429,Z2827,Z2827⟩⟩,⟨⟨Z475,Z4262,Z475,Z475⟩,⟨(R u30 Z1313 30),Z5268,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2225 43),Z6334,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,Z4859,Z808,Z808⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5662 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2499 49),Z6658,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z190,Z3688,Z190,Z190⟩,⟨Z1004,(R (R Z5005 u29 29) u93 93),Z1004,Z1004⟩,⟨Z1939,Z5974,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z7131 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,Z4010,Z354,Z354⟩,⟨(R u87 Z1197 87),(R Z5153 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2080,(R Z6170 u16 16),Z2080,Z2080⟩,⟨Z2853,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z512,(R (R Z4515 u29 29) u93 93),Z512,Z512⟩,⟨Z1381,(R (R Z5363 u29 29) u93 93),Z1381,Z1381⟩,⟨(R u43 Z2251 43),Z6388,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,(R (R Z5733 u29 29) u93 93),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R Z1039 u92 92),(R Z5063 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1983,(R (R Z6026 u64 64) u128 128),Z1983,Z1983⟩,⟨Z2762,(R Z7251 u92 92),Z2762,Z2762⟩⟩,⟨⟨Z386,Z4100,Z386,Z386⟩,⟨(R u87 Z1231 87),(R Z5188 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2096,Z6222,Z2096,Z2096⟩,⟨(R Z2890 u128 128),(R (R Z7686 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z559,Z4556,Z559,Z559⟩,⟨Z1419,Z5385,Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z6454 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3598,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z4925,Z926,Z926⟩,⟨(R u107 Z1828 107),Z5763,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z6819 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R Z297 u78 78),Z3828,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,(R (R Z5090 u22 22) u78 78),Z1131,Z1131⟩,⟨Z2023,Z6074,Z2023,Z2023⟩,⟨Z2781,(R (R Z7357 u16 16) u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z414 1),(R Z4172 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1253,Z5243,Z1253,Z1253⟩,⟨(R Z2176 u58 58),(R Z6278 u16 16),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u122 Z2990 122),(R (R Z7822 u64 64) u128 128),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4752 u78 78),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u30 (R (R Z1544 u22 22) u29 29) 30),(R Z5442 u22 22),(R u30 (R (R Z1544 u22 22) u29 29) 30),(R u30 (R (R Z1544 u22 22) u29 29) 30)⟩,⟨(R u45 Z2336 45),(R Z6496 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z749 u16 16),(R (R (R Z4802 u22 22) u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1627 30),(R (R Z5604 u29 29) u93 93),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R Z2457 u16 16),Z6606,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z178,Z3654,Z178,Z178⟩,⟨Z992,Z4981,Z992,Z992⟩,⟨(R Z1888 u108 108),Z5879,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u124 Z2662 124),(R Z6994 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z3930 u29 29) u93 93),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1185 87),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2062,Z6124,Z2062,Z2062⟩,⟨(R u87 Z2831 87),(R Z7445 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z484,(R Z4340 u22 22),Z484,Z484⟩,⟨Z1341,Z5273,Z1341,Z1341⟩,⟨(R u107 Z2235 107),Z6354,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z812,Z4868,Z812,Z812⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5711 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z6676,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z3712,Z194,Z194⟩,⟨Z1008,(R (R Z5010 u29 29) u93 93),Z1008,Z1008⟩,⟨Z1955,Z5986,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z7176 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,Z4036,Z363,Z363⟩,⟨Z1218,(R Z5163 u78 78),Z1218,Z1218⟩,⟨Z2084,Z6186,Z2084,Z2084⟩,⟨(R Z2864 u64 64),(R (R Z7642 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4528 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1397,(R (R Z5368 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u45 Z2306 45),Z6404,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,(R (R Z5738 u29 29) u93 93),Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3764,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5067 u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1990,Z6036,Z1990,Z1990⟩,⟨Z2769,(R (R Z7291 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z393,(R Z4138 u78 78),Z393,Z393⟩,⟨(R u87 Z1235 87),(R (R Z5197 u29 29) u93 93),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2100,(R Z6240 u16 16),Z2100,Z2100⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z7750 u92 92),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R Z587 u16 16),Z4616,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1427,Z5397,Z1427,Z1427⟩,⟨(R u109 Z2323 109),Z6468,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z933,Z4932,Z933,Z933⟩,⟨Z1850,Z5774,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R Z6842 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z302,Z3854,Z302,Z302⟩,⟨Z1140,(R (R Z5098 u22 22) u78 78),Z1140,Z1140⟩,⟨Z2046,Z6082,Z2046,Z2046⟩,⟨Z2789,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z437 65),Z4202,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1279 u29 29),Z5249,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R Z2203 u108 108),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2999,(R (R Z7841 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z627 45),(R Z4759 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1582,(R (R (R Z5456 u22 22) u29 29) u93 93),Z1582,Z1582⟩,⟨(R u109 Z2356 109),Z6514,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z753,(R (R Z4849 u29 29) u93 93),Z753,Z753⟩,⟨(R (R Z1672 u92 92) u94 94),Z5612,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6620,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z182,Z3670,Z182,Z182⟩,⟨Z996,Z4986,Z996,Z996⟩,⟨(R u45 Z1904 45),Z5956,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2668 124),Z7010,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z341,Z3984,Z341,Z341⟩,⟨(R u87 Z1189 87),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2066,Z6140,Z2066,Z2066⟩,⟨Z2840,(R (R Z7478 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z499,(R (R Z4428 u29 29) u93 93),Z499,Z499⟩,⟨(R (R Z1354 u92 92) u94 94),Z5340,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2239 107),(R Z6364 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z822,Z4872,Z822,Z822⟩,⟨Z1745,(R (R Z5716 u29 29) u93 93),Z1745,Z1745⟩,⟨(R u113 Z2513 113),Z6690,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1019,Z5014,Z1019,Z1019⟩,⟨Z1964,Z6000,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4050 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5170 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2088,Z6202,Z2088,Z2088⟩,⟨Z2869,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4540 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1408 u92 92),Z5373,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2310 45),Z6428,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3557,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z905 u22 22),(R Z4914 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u43 Z1789 43),(R (R Z5743 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z6781,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5078 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1994,Z6052,Z1994,Z1994⟩,⟨Z2773,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z398,(R (R (R Z4146 u29 29) u78 78) u93 93),Z398,Z398⟩,⟨Z1239,Z5206,Z1239,Z1239⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6254 u16 16) u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 (R u122 Z2976 122) 124),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u124 (R u122 Z2976 122) 124),(R u124 (R u122 Z2976 122) 124)⟩⟩,⟨⟨Z592,Z4648,Z592,Z592⟩,⟨(R Z1437 u60 60),Z5410,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2327 109),Z6476,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3351⟩⟩,⟨⟨⟨Z159,Z3615,Z159,Z159⟩,⟨(R Z959 u23 23),Z4940,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1863,Z5781,Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z6885 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3873,Z309,Z309⟩,⟨(R Z1145 u94 94),(R Z5118 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2050,Z6090,Z2050,Z2050⟩,⟨Z2804,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z459,Z4214,Z459,Z459⟩,⟨(R Z1302 u93 93),(R (R Z5259 u29 29) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2216 43),(R Z6310 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 Z659 109),Z4768,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1604,(R (R (R Z5460 u22 22) u29 29) u93 93),Z1604,Z1604⟩,⟨(R u109 Z2363 109),(R Z6540 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),Z4791,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1615 87),(R (R Z5587 u29 29) u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6550 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z165,Z3632,Z165,Z165⟩,⟨(R u87 Z979 87),Z4951,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1875,Z5797,Z1875,Z1875⟩,⟨Z2628,(R Z6925 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z326 u23 23),Z3880,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1177 87),(R Z5128 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2055,(R Z6106 u16 16),Z2055,Z2055⟩,⟨Z2821,(R (R Z7410 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z471,Z4246,Z471,Z471⟩,⟨(R u30 Z1308 30),(R (R Z5264 u29 29) u93 93),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2222 43),Z6326,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z774,(R (R Z4855 u29 29) u93 93),Z774,Z774⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z5658 u29 29) u93 93),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2491 49),Z6640,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z3682,Z187,Z187⟩,⟨Z1001,(R (R Z5002 u29 29) u93 93),Z1001,Z1001⟩,⟨(R u109 Z1925 109),(R Z5968 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R Z7056 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4006 u29 29) u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1194 87),(R Z5149 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2077,Z6160,Z2077,Z2077⟩,⟨Z2847,(R Z7523 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R Z508 u78 78),Z4492,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1365,(R (R Z5352 u29 29) u93 93),Z1365,Z1365⟩,⟨(R u43 Z2246 43),Z6382,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z827 u78 78),Z4885,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1768,(R (R Z5728 u29 29) u93 93),Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R Z6715 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3756,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1036 u92 92),(R Z5057 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1979,Z6014,Z1979,Z1979⟩,⟨Z2746,(R (R Z7237 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨Z383,Z4084,Z383,Z383⟩,⟨(R u87 Z1228 87),(R Z5181 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2093,Z6216,Z2093,Z2093⟩,⟨Z2885,Z7673,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4549 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1414,Z5382,Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,Z4921,Z922,Z922⟩,⟨(R u107 Z1818 107),Z5757,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6796 u92 92),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z292,Z3817,Z292,Z292⟩,⟨Z1124,(R Z5084 u78 78),Z1124,Z1124⟩,⟨Z2020,(R Z6064 u92 92),Z2020,Z2020⟩,⟨Z2778,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z403,(R Z4160 u78 78),Z403,Z403⟩,⟨Z1245,Z5239,Z1245,Z1245⟩,⟨Z2155,(R Z6270 u16 16),Z2155,Z2155⟩,⟨(R u124 (R u122 Z2986 122) 124),(R (R Z7816 u64 64) u128 128),(R u124 (R u122 Z2986 122) 124),(R u124 (R u122 Z2986 122) 124)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4740 u29 29) u93 93),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u30 Z1538 30),(R Z5436 u22 22),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2333 45),(R (R Z6490 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4795,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1621 u93 93),(R (R Z5601 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6560 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z175,Z3641,Z175,Z175⟩,⟨Z989,(R Z4961 u22 22),Z989,Z989⟩,⟨(R Z1884 u108 108),Z5819,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R Z2652 u60 60),Z6976,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z331,Z3884,Z331,Z331⟩,⟨(R u87 Z1182 87),(R Z5132 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2059,Z6116,Z2059,Z2059⟩,⟨(R u87 Z2828 87),(R (R Z7433 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z477,(R (R Z4272 u29 29) u93 93),Z477,Z477⟩,⟨(R u30 Z1318 30),Z5269,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2232 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z809,Z4860,Z809,Z809⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5708 u29 29) u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),Z6660,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3707,Z191,Z191⟩,⟨Z1005,(R (R Z5006 u29 29) u93 93),Z1005,Z1005⟩,⟨Z1943,Z5980,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z7152,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,Z4012,Z356,Z356⟩,⟨(R u87 Z1198 87),(R Z5155 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2081,Z6174,Z2081,Z2081⟩,⟨Z2856,(R (R Z7556 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4516 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1382,(R (R Z5365 u29 29) u93 93),Z1382,Z1382⟩,⟨(R u45 Z2299 45),Z6392,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4906 u22 22) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,(R (R Z5734 u29 29) u93 93),Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R Z6732 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z258,Z3761,Z258,Z258⟩,⟨(R Z1040 u92 92),(R Z5064 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1985,(R (R Z6028 u64 64) u128 128),Z1985,Z1985⟩,⟨Z2763,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z388,Z4108,Z388,Z388⟩,⟨(R u87 Z1232 87),(R Z5189 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2097,(R (R Z6230 u64 64) u128 128),Z2097,Z2097⟩,⟨(R Z2891 u128 128),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z565,Z4560,Z565,Z565⟩,⟨Z1421,Z5390,Z1421,Z1421⟩,⟨(R u109 Z2320 109),(R Z6456 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3599,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,(R (R Z4926 u29 29) u93 93),Z927,Z927⟩,⟨Z1833,Z5764,Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6821,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3829,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1133,(R (R (R (R Z5091 u22 22) u29 29) u78 78) u93 93),Z1133,Z1133⟩,⟨Z2032,Z6076,Z2032,Z2032⟩,⟨Z2784,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z423 1),(R Z4176 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1254,Z5245,Z1254,Z1254⟩,⟨Z2177,(R Z6280 u16 16),Z2177,Z2177⟩,⟨(R u122 Z2991 122),(R (R Z7831 u64 64) u128 128),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z618,(R (R Z4753 u22 22) u78 78),Z618,Z618⟩,⟨Z1572,(R (R (R Z5443 u22 22) u29 29) u93 93),Z1572,Z1572⟩,⟨(R u45 Z2337 45),Z6502,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z750,(R (R Z4827 u29 29) u93 93),Z750,Z750⟩,⟨Z1630,(R (R Z5606 u29 29) u93 93),Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),Z6608,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3656,Z179,Z179⟩,⟨Z993,Z4982,Z993,Z993⟩,⟨(R Z1889 u108 108),Z5907,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u124 Z2663 124),(R Z6995 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z335,Z3976,Z335,Z335⟩,⟨(R u87 Z1186 87),(R (R (R Z5140 u29 29) u78 78) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2063,(R Z6130 u92 92),Z2063,Z2063⟩,⟨(R u87 Z2832 87),(R Z7447 u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z488,(R (R Z4425 u29 29) u93 93),Z488,Z488⟩,⟨(R u122 Z1342 122),Z5283,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u107 Z2236 107),Z6356,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z813,Z4869,Z813,Z813⟩,⟨Z1731,(R (R Z5712 u29 29) u93 93),Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6678,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1009,(R (R Z5011 u29 29) u93 93),Z1009,Z1009⟩,⟨Z1956,(R Z5990 u92 92),Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z7177 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,Z4042,Z365,Z365⟩,⟨Z1219,(R Z5164 u78 78),Z1219,Z1219⟩,⟨Z2085,Z6188,Z2085,Z2085⟩,⟨(R Z2865 u64 64),(R Z7644 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4530 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1403,(R (R Z5369 u29 29) u93 93),Z1403,Z1403⟩,⟨(R u45 Z2307 45),(R Z6412 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,(R (R Z5739 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R Z6767 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3767,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5071 u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1991,(R Z6038 u16 16),Z1991,Z1991⟩,⟨Z2770,(R Z7296 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z394,(R Z4142 u78 78),Z394,Z394⟩,⟨(R u87 Z1236 87),Z5201,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2101,(R Z6244 u16 16),Z2101,Z2101⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z7754 u92 92),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R Z588 u16 16),Z4620,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,Z5398,Z1430,Z1430⟩,⟨(R u109 Z2324 109),Z6470,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3327⟩⟩,⟨⟨⟨Z139,Z3606,Z139,Z139⟩,⟨Z936,Z4933,Z936,Z936⟩,⟨Z1858,Z5775,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6843 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z304,Z3861,Z304,Z304⟩,⟨(R Z1142 u94 94),(R Z5115 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2047,Z6084,Z2047,Z2047⟩,⟨Z2792,(R Z7384 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1283,Z5251,Z1283,Z1283⟩,⟨(R u43 Z2212 43),Z6294,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3011 43),(R (R Z7847 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4764 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1591,(R (R (R Z5457 u22 22) u29 29) u93 93),Z1591,Z1591⟩,⟨(R u109 Z2357 109),Z6516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z756,(R (R Z4851 u29 29) u93 93),Z756,Z756⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5615,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R Z2483 u108 108),(R (R Z6626 u64 64) u128 128),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z183,Z3671,Z183,Z183⟩,⟨Z997,Z4990,Z997,Z997⟩,⟨(R u45 Z1905 45),Z5960,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2669 124),Z7016,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3985,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1190 87),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2067,Z6148,Z2067,Z2067⟩,⟨Z2841,(R Z7502 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z500,Z4468,Z500,Z500⟩,⟨Z1360,(R (R Z5341 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z6370,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z823,Z4876,Z823,Z823⟩,⟨Z1746,(R (R Z5719 u29 29) u93 93),Z1746,Z1746⟩,⟨(R u113 Z2514 113),Z6692,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1025,Z5015,Z1025,Z1025⟩,⟨Z1965,Z6002,Z1965,Z1965⟩,⟨Z2731,(R Z7192 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z378 u16 16),(R Z4052 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5171 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2089,Z6204,Z2089,Z2089⟩,⟨Z2872,Z7661,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4545 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1409 u92 92),Z5374,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2311 45),Z6432,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z906 u22 22),(R Z4915 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1793 43),(R (R Z5745 u29 29) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2552 113),(R Z6783 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3800,Z283,Z283⟩,⟨(R u87 Z1071 87),(R Z5079 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1995,Z6054,Z1995,Z1995⟩,⟨Z2774,(R Z7326 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z399,(R (R (R Z4147 u29 29) u78 78) u93 93),Z399,Z399⟩,⟨Z1241,(R Z5209 u22 22),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6256 u16 16) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u122 Z2979 122),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z593,Z4676,Z593,Z593⟩,⟨(R Z1439 u60 60),(R Z5431 u22 22),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2328 109),Z6478,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩⟩,⟨⟨⟨Z160,Z3616,Z160,Z160⟩,⟨(R u87 Z967 87),(R (R Z4941 u29 29) u93 93),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1867,Z5784,Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,⟨(R Z1146 u94 94),(R Z5119 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2051,Z6092,Z2051,Z2051⟩,⟨Z2815,Z7399,Z2815,Z2815⟩⟩,⟨⟨Z460,Z4216,Z460,Z460⟩,⟨Z1304,(R (R Z5260 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u43 Z2217 43),(R Z6312 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4771,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1605,(R (R (R Z5462 u22 22) u29 29) u93 93),Z1605,Z1605⟩,⟨(R Z2381 u78 78),(R Z6542 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z724,Z4792,Z724,Z724⟩,⟨(R u87 Z1616 87),(R (R Z5598 u29 29) u93 93),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6552 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z172,Z3635,Z172,Z172⟩,⟨(R u87 Z980 87),(R Z4953 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1876,Z5798,Z1876,Z1876⟩,⟨Z2647,(R Z6926 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z328,Z3881,Z328,Z328⟩,⟨(R u87 Z1179 87),(R Z5129 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2056,(R Z6108 u16 16),Z2056,Z2056⟩,⟨(R u87 Z2822 87),(R Z7424 u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z472,Z4248,Z472,Z472⟩,⟨Z1310,(R (R Z5266 u29 29) u93 93),Z1310,Z1310⟩,⟨(R u43 Z2223 43),Z6330,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z775,(R (R Z4857 u29 29) u93 93),Z775,Z775⟩,⟨Z1678,(R (R Z5659 u29 29) u93 93),Z1678,Z1678⟩,⟨(R u49 Z2492 49),Z6642,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z188,Z3683,Z188,Z188⟩,⟨Z1002,(R (R Z5003 u29 29) u93 93),Z1002,Z1002⟩,⟨(R u109 Z1930 109),Z5970,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z7062 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z348,(R (R Z4007 u29 29) u93 93),Z348,Z348⟩,⟨(R u87 Z1195 87),(R Z5150 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2078,(R (R Z6166 u64 64) u128 128),Z2078,Z2078⟩,⟨Z2850,(R Z7525 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4513 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1366,Z5353,Z1366,Z1366⟩,⟨(R u43 Z2247 43),Z6384,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z829 u78 78),Z4894,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1769,(R (R Z5730 u29 29) u93 93),Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z6719,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1037 u92 92),(R Z5060 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1981,Z6016,Z1981,Z1981⟩,⟨Z2748,(R Z7238 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z384,Z4088,Z384,Z384⟩,⟨(R u87 Z1229 87),(R Z5183 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2094,Z6218,Z2094,Z2094⟩,⟨(R Z2888 u128 128),(R (R Z7677 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4551 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1416,Z5383,Z1416,Z1416⟩,⟨(R u109 Z2316 109),Z6450,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3583,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z923,(R Z4922 u22 22),Z923,Z923⟩,⟨(R u107 Z1819 107),Z5759,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6798,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨(R Z294 u78 78),Z3823,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1127,(R Z5086 u78 78),Z1127,Z1127⟩,⟨Z2021,Z6070,Z2021,Z2021⟩,⟨Z2779,(R (R Z7343 u16 16) u92 92),Z2779,Z2779⟩⟩,⟨⟨Z404,(R Z4166 u78 78),Z404,Z404⟩,⟨Z1246,Z5240,Z1246,Z1246⟩,⟨Z2170,(R Z6272 u16 16),Z2170,Z2170⟩,⟨(R u124 (R u122 Z2987 122) 124),Z7819,(R u124 (R u122 Z2987 122) 124),(R u124 (R u122 Z2987 122) 124)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4741,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u30 (R (R Z1540 u22 22) u29 29) 30),(R Z5437 u22 22),(R u30 (R (R Z1540 u22 22) u29 29) 30),(R u30 (R (R Z1540 u22 22) u29 29) 30)⟩,⟨(R u45 Z2334 45),(R (R Z6492 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3436,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4797,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(R (R Z5602 u29 29) u93 93),Z1625,Z1625⟩,⟨Z2435,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2435,Z2435⟩⟩,⟨⟨Z176,Z3652,Z176,Z176⟩,⟨Z990,Z4979,Z990,Z990⟩,⟨(R Z1885 u108 108),Z5828,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2659 124),(R (R Z6981 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u87 Z332 87),Z3885,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1183 87),(R Z5136 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2060,Z6120,Z2060,Z2060⟩,⟨(R u87 Z2829 87),(R Z7434 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z478,(R Z4318 u22 22),Z478,Z478⟩,⟨(R u30 Z1319 30),Z5270,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2233 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z4864,Z810,Z810⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5709 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6664,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,Z3708,Z192,Z192⟩,⟨Z1006,(R (R Z5007 u29 29) u93 93),Z1006,Z1006⟩,⟨Z1949,Z5982,Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,Z4016,Z359,Z359⟩,⟨(R u87 Z1199 87),(R Z5157 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2082,Z6178,Z2082,Z2082⟩,⟨Z2859,(R (R Z7622 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4520 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1383,(R (R Z5366 u29 29) u93 93),Z1383,Z1383⟩,⟨(R u45 Z2300 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,(R (R Z5736 u29 29) u93 93),Z1778,Z1778⟩,⟨(R u49 Z2526 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3762,Z262,Z262⟩,⟨(R Z1041 u92 92),(R Z5065 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1988,Z6032,Z1988,Z1988⟩,⟨Z2764,(R (R Z7277 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z390,(R Z4124 u78 78),Z390,Z390⟩,⟨(R u87 Z1233 87),(R Z5192 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2098,(R Z6236 u16 16),Z2098,Z2098⟩,⟨(R Z2892 u128 128),(R (R Z7722 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z579,Z4568,Z579,Z579⟩,⟨Z1424,Z5392,Z1424,Z1424⟩,⟨(R u109 Z2321 109),Z6464,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3601,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z931,Z4927,Z931,Z931⟩,⟨Z1837,Z5770,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6824,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3830,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1134,(R (R Z5094 u22 22) u78 78),Z1134,Z1134⟩,⟨Z2043,Z6078,Z2043,Z2043⟩,⟨Z2786,(R Z7371 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z429,(R Z4184 u78 78),Z429,Z429⟩,⟨(R Z1275 u29 29),(R (R Z5247 u29 29) u93 93),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R Z2178 u58 58),(R Z6284 u16 16),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u122 Z2992 122),(R (R Z7836 u64 64) u128 128),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4755 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1578,(R (R (R Z5454 u22 22) u29 29) u93 93),Z1578,Z1578⟩,⟨(R u45 Z2338 45),Z6506,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z751,Z4834,Z751,Z751⟩,⟨(R u30 Z1636 30),(R (R Z5607 u29 29) u93 93),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6612,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3658,Z180,Z180⟩,⟨Z994,Z4983,Z994,Z994⟩,⟨Z1890,Z5953,Z1890,Z1890⟩,⟨(R u124 Z2665 124),(R Z6997 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u87 Z336 87),(R Z3978 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2064,(R Z6132 u92 92),Z2064,Z2064⟩,⟨(R u87 Z2833 87),(R Z7448 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z489,(R (R Z4426 u29 29) u93 93),Z489,Z489⟩,⟨(R u122 Z1343 122),Z5308,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u107 Z2237 107),Z6358,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z820,Z4870,Z820,Z820⟩,⟨Z1742,(R (R Z5713 u29 29) u93 93),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6680,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3715,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1014,Z5012,Z1014,Z1014⟩,⟨Z1959,(R Z5992 u92 92),Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z372,Z4044,Z372,Z372⟩,⟨Z1220,(R Z5165 u78 78),Z1220,Z1220⟩,⟨Z2086,(R Z6194 u92 92),Z2086,Z2086⟩,⟨(R Z2866 u64 64),(R Z7646 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4532 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1404,(R (R Z5371 u29 29) u93 93),Z1404,Z1404⟩,⟨(R u45 Z2308 45),Z6420,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z87,Z3551,Z87,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,(R (R Z5741 u29 29) u93 93),Z1782,Z1782⟩,⟨(R u113 Z2549 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3769,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5076 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1992,Z6046,Z1992,Z1992⟩,⟨Z2771,(R (R Z7297 u16 16) u92 92),Z2771,Z2771⟩⟩,⟨⟨Z396,(R Z4144 u78 78),Z396,Z396⟩,⟨(R u87 Z1237 87),Z5202,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2102,(R Z6246 u16 16),Z2102,Z2102⟩,⟨(R u124 (R u122 Z2973 122) 124),(R Z7755 u92 92),(R u124 (R u122 Z2973 122) 124),(R u124 (R u122 Z2973 122) 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4628,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1434,Z5399,Z1434,Z1434⟩,⟨(R u109 Z2325 109),Z6472,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨(R Z957 u23 23),Z4935,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1859,Z5777,Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,⟨(R Z1143 u94 94),(R (R (R Z5116 u29 29) u78 78) u93 93),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2048,Z6086,Z2048,Z2048⟩,⟨Z2795,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4210 u29 29) u93 93),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1284,Z5256,Z1284,Z1284⟩,⟨(R u43 Z2213 43),Z6296,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3015 43),(R (R Z7850 u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4766 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R (R Z5458 u22 22) u29 29) u93 93),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u109 Z2358 109),Z6518,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,(R (R Z4852 u29 29) u93 93),Z758,Z758⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5634,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z6628 u64 64) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩⟩,⟨⟨Z184,Z3672,Z184,Z184⟩,⟨Z998,(R (R Z4991 u29 29) u93 93),Z998,Z998⟩,⟨Z1913,Z5962,Z1913,Z1913⟩,⟨(R u124 Z2671 124),(R (R Z7021 u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3987,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1191 87),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2068,Z6150,Z2068,Z2068⟩,⟨Z2843,Z7504,Z2843,Z2843⟩⟩,⟨⟨Z501,(R (R Z4472 u29 29) u93 93),Z501,Z501⟩,⟨Z1361,Z5343,Z1361,Z1361⟩,⟨(R (R u107 Z2241 107) u108 108),Z6372,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z824 u78 78),Z4878,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1748,(R (R Z5723 u29 29) u93 93),Z1748,Z1748⟩,⟨(R u113 Z2515 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1027,Z5017,Z1027,Z1027⟩,⟨Z1967,Z6008,Z1967,Z1967⟩,⟨Z2734,Z7196,Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),Z4070,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5172 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2090,Z6206,Z2090,Z2090⟩,⟨Z2873,(R (R Z7666 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4546 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1410 u92 92),Z5377,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),Z6436,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z907,(R Z4917 u78 78),Z907,Z907⟩,⟨(R u43 Z1801 43),(R (R Z5746 u29 29) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6788,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z285,Z3811,Z285,Z285⟩,⟨(R u87 Z1072 87),(R Z5080 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2008,Z6056,Z2008,Z2008⟩,⟨Z2775,(R (R Z7333 u16 16) u92 92),Z2775,Z2775⟩⟩,⟨⟨Z400,(R (R (R Z4148 u29 29) u78 78) u93 93),Z400,Z400⟩,⟨Z1242,(R (R (R Z5211 u22 22) u29 29) u93 93),Z1242,Z1242⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6264 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u122 Z2983 122) 124),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u124 (R u122 Z2983 122) 124),(R u124 (R u122 Z2983 122) 124)⟩⟩,⟨⟨Z596,Z4692,Z596,Z596⟩,⟨(R u30 Z1531 30),(R (R (R Z5432 u22 22) u29 29) u93 93),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2330 45),Z6480,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3353⟩⟩,⟨⟨⟨Z161,Z3618,Z161,Z161⟩,⟨(R u87 Z968 87),Z4942,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1869,Z5789,Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z6910,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z318,Z3875,Z318,Z318⟩,⟨(R Z1147 u94 94),(R Z5121 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2052,(R (R Z6097 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u87 Z2817 87),(R Z7401 u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z463,Z4220,Z463,Z463⟩,⟨(R Z1305 u93 93),(R (R Z5261 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2218 43),Z6320,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u30 Z677 30),(R (R Z4773 u29 29) u93 93),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u87 Z1606 87),(R (R (R Z5463 u22 22) u29 29) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6544 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z738,Z4793,Z738,Z738⟩,⟨Z1617,(R (R Z5599 u29 29) u93 93),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6554 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z173,Z3637,Z173,Z173⟩,⟨(R u87 Z981 87),(R (R (R Z4955 u22 22) u29 29) u93 93),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1879,Z5807,Z1879,Z1879⟩,⟨(R Z2650 u60 60),(R Z6928 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z329 87),Z3882,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1180 87),(R Z5130 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2057,Z6110,Z2057,Z2057⟩,⟨(R u87 Z2823 87),Z7426,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z474,Z4252,Z474,Z474⟩,⟨(R u30 Z1312 30),(R (R Z5267 u29 29) u93 93),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2224 43),Z6332,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z776,(R (R Z4858 u29 29) u93 93),Z776,Z776⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5661 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z3684,Z189,Z189⟩,⟨Z1003,(R (R Z5004 u29 29) u93 93),Z1003,Z1003⟩,⟨(R u109 Z1931 109),Z5972,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,(R (R Z4008 u29 29) u93 93),Z353,Z353⟩,⟨(R u87 Z1196 87),(R Z5151 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2079,(R (R Z6168 u64 64) u128 128),Z2079,Z2079⟩,⟨Z2852,(R Z7526 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4514 u29 29) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1367,Z5357,Z1367,Z1367⟩,⟨(R u43 Z2249 43),Z6386,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u30 Z3167 30)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4899,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R (R Z5732 u29 29) u93 93),Z1770,Z1770⟩,⟨Z2522,Z6724,Z2522,Z2522⟩⟩,⟨⟨Z244,Z3759,Z244,Z244⟩,⟨Z1038,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1038,Z1038⟩,⟨Z1982,Z6020,Z1982,Z1982⟩,⟨(R Z2757 u22 22),(R (R Z7247 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z385,Z4092,Z385,Z385⟩,⟨(R u87 Z1230 87),(R Z5185 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2095,Z6220,Z2095,Z2095⟩,⟨Z2889,(R (R Z7681 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4552 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1418,Z5384,Z1418,Z1418⟩,⟨(R u109 Z2317 109),Z6452,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,Z4924,Z924,Z924⟩,⟨(R u107 Z1827 107),Z5761,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3826,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1128,(R (R Z5089 u22 22) u78 78),Z1128,Z1128⟩,⟨Z2022,Z6072,Z2022,Z2022⟩,⟨Z2780,(R (R Z7354 u16 16) u92 92),Z2780,Z2780⟩⟩,⟨⟨Z405,(R Z4168 u78 78),Z405,Z405⟩,⟨Z1247,Z5241,Z1247,Z1247⟩,⟨Z2173,(R Z6274 u16 16),Z2173,Z2173⟩,⟨(R u124 (R u122 Z2988 122) 124),Z7820,(R u124 (R u122 Z2988 122) 124),(R u124 (R u122 Z2988 122) 124)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4745,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),(R Z5439 u22 22),(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u45 Z2335 45),(R Z6494 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R Z4800 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1626 30),(R (R Z5603 u29 29) u93 93),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R Z2456 u64 64),(R (R (R Z6568 u64 64) u92 92) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z177,Z3653,Z177,Z177⟩,⟨Z991,(R (R Z4980 u29 29) u93 93),Z991,Z991⟩,⟨(R Z1887 u108 108),Z5843,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2660,(R (R Z6991 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,⟨(R u87 Z1184 87),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2061,Z6122,Z2061,Z2061⟩,⟨Z2830,(R (R Z7443 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z480,(R (R (R Z4328 u22 22) u29 29) u93 93),Z480,Z480⟩,⟨(R u30 Z1324 30),Z5271,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2234 107),Z6352,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 (R u122 Z3080 122) 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z4866,Z811,Z811⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5710 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6674,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z3710,Z193,Z193⟩,⟨Z1007,(R (R Z5008 u29 29) u93 93),Z1007,Z1007⟩,⟨Z1950,Z5984,Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R Z7173 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z360,Z4020,Z360,Z360⟩,⟨Z1201,(R Z5159 u78 78),Z1201,Z1201⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨(R Z2861 u64 64),Z7637,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4524 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,(R (R Z5367 u29 29) u93 93),Z1385,Z1385⟩,⟨(R u45 Z2301 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,(R (R Z5737 u29 29) u93 93),Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z6752,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z265,Z3763,Z265,Z265⟩,⟨Z1042,(R Z5066 u78 78),Z1042,Z1042⟩,⟨Z1989,Z6034,Z1989,Z1989⟩,⟨Z2768,(R (R Z7282 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z392,(R (R Z4132 u22 22) u78 78),Z392,Z392⟩,⟨(R u87 Z1234 87),Z5196,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2099,(R Z6238 u16 16),Z2099,Z2099⟩,⟨(R u49 Z2911 49),(R Z7748 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z586 u16 16),Z4600,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,Z5393,Z1425,Z1425⟩,⟨(R u109 Z2322 109),Z6466,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,Z4929,Z932,Z932⟩,⟨Z1841,Z5772,Z1841,Z1841⟩,⟨(R u49 Z2588 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨Z1137,(R (R Z5096 u22 22) u78 78),Z1137,Z1137⟩,⟨Z2044,Z6080,Z2044,Z2044⟩,⟨Z2787,(R Z7377 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4189,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1276 u29 29),Z5248,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u122 Z2201 122),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨(R u122 Z2997 122),(R (R Z7839 u64 64) u128 128),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4757 u29 29) u78 78) u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1579,(R (R (R Z5455 u22 22) u29 29) u93 93),Z1579,Z1579⟩,⟨(R u45 Z2339 45),Z6508,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z752,(R (R Z4838 u29 29) u93 93),Z752,Z752⟩,⟨(R (R Z1650 u16 16) u64 64),Z5611,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6616,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z181,Z3660,Z181,Z181⟩,⟨Z995,Z4984,Z995,Z995⟩,⟨(R u45 Z1892 45),Z5954,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u87 Z340 87),(R Z3980 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2065,Z6138,Z2065,Z2065⟩,⟨Z2834,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z495,(R (R Z4427 u29 29) u93 93),Z495,Z495⟩,⟨(R u122 Z1353 122),(R (R (R Z5316 u22 22) u29 29) u93 93),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u107 Z2238 107),(R Z6362 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z821,Z4871,Z821,Z821⟩,⟨Z1743,(R (R Z5715 u29 29) u93 93),Z1743,Z1743⟩,⟨(R u113 Z2512 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1018,Z5013,Z1018,Z1018⟩,⟨Z1962,Z5998,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z7182 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4048,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1221,(R Z5167 u78 78),Z1221,Z1221⟩,⟨Z2087,(R Z6196 u92 92),Z2087,Z2087⟩,⟨Z2867,(R Z7647 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4536 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1407 u92 92),(R (R Z5372 u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2309 45),Z6424,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z88,Z3553,Z88,Z88⟩,⟨(R Z904 u22 22),(R Z4913 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1784,(R (R Z5742 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z276,Z3773,Z276,Z276⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R (R Z5077 u29 29) u78 78) u93 93),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1993,Z6048,Z1993,Z1993⟩,⟨Z2772,(R Z7301 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z397,(R (R (R Z4145 u29 29) u78 78) u93 93),Z397,Z397⟩,⟨Z1238,Z5203,Z1238,Z1238⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6248 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u122 Z2975 122) 124),(R Z7756 u92 92),(R u124 (R u122 Z2975 122) 124),(R u124 (R u122 Z2975 122) 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4644,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1435 u60 60),Z5408,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2326 109),Z6474,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩⟩,⟨⟨⟨Z158,Z3614,Z158,Z158⟩,⟨(R Z958 u23 23),Z4939,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1862,Z5779,Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z307,Z3868,Z307,Z307⟩,⟨Z1144,(R Z5117 u78 78),Z1144,Z1144⟩,⟨Z2049,Z6088,Z2049,Z2049⟩,⟨Z2801,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z455,(R (R Z4212 u29 29) u93 93),Z455,Z455⟩,⟨Z1290,(R (R Z5258 u29 29) u93 93),Z1290,Z1290⟩,⟨(R u43 Z2214 43),Z6304,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u109 Z657 109),(R Z4767 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1603 87),(R (R (R Z5459 u22 22) u29 29) u93 93),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2360 109),(R Z6538 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z772,(R (R Z4853 u29 29) u93 93),Z772,Z772⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5653 u29 29) u93 93),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R (R Z2486 u108 108) u128 128),Z6634,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩⟩,⟨⟨Z185,Z3675,Z185,Z185⟩,⟨Z999,Z4992,Z999,Z999⟩,⟨(R u109 Z1918 109),Z5964,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2672 124),(R (R Z7026 u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z344,Z4004,Z344,Z344⟩,⟨(R u87 Z1192 87),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2069,Z6152,Z2069,Z2069⟩,⟨Z2844,Z7507,Z2844,Z2844⟩⟩,⟨⟨(R Z506 u78 78),Z4480,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,Z5344,Z1362,Z1362⟩,⟨(R u43 Z2243 43),Z6378,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3510,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z825 u78 78),Z4879,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1754,(R (R Z5726 u29 29) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1028,Z5019,Z1028,Z1028⟩,⟨Z1972,Z6010,Z1972,Z1972⟩,⟨Z2737,(R (R Z7201 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨Z380,(R (R Z4077 u29 29) u93 93),Z380,Z380⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5176 u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2091,Z6208,Z2091,Z2091⟩,⟨Z2878,Z7667,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4547 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1411 u92 92),Z5378,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),Z6440,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z908 u22 22),(R Z4919 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u43 Z1802 43),(R (R Z5748 u29 29) u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,⟨(R Z1093 u93 93),(R Z5081 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2017,Z6058,Z2017,Z2017⟩,⟨Z2776,(R Z7335 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z401,(R Z4152 u78 78),Z401,Z401⟩,⟨Z1243,(R (R Z5236 u29 29) u93 93),Z1243,Z1243⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6266 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u122 Z2984 122) 124),(R (R Z7807 u64 64) u128 128),(R u124 (R u122 Z2984 122) 124),(R u124 (R u122 Z2984 122) 124)⟩⟩,⟨⟨Z602,Z4704,Z602,Z602⟩,⟨(R u30 Z1532 30),(R Z5434 u22 22),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2331 45),Z6482,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3357⟩⟩,⟨⟨⟨Z162,Z3619,Z162,Z162⟩,⟨(R u87 Z969 87),Z4946,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1870,Z5791,Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3877,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1175 87),(R Z5126 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2053,(R (R Z6100 u64 64) u128 128),Z2053,Z2053⟩,⟨Z2818,Z7403,Z2818,Z2818⟩⟩,⟨⟨Z466,Z4224,Z466,Z466⟩,⟨(R Z1306 u93 93),(R (R Z5262 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2219 43),Z6322,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u30 Z679 30),(R (R Z4788 u29 29) u93 93),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u87 Z1607 87),(R Z5494 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6546 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29489 ok29489)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s12925 : Store4 := (node (node (node (node (node (lf 1106053) (lf 12249052440094493458500) (lf 3178801) (lf 9297978751853001097240)) (node (lf 10330573028832560988168) (lf 15101272265) (lf 107215269789760) (lf 1080958479844114472)) (node (lf 62126769446953) (lf 136905372803241) (lf 1080969474624847936) (lf 1117015860944044090)) (node (lf 106115288604825) (lf 16712130803) (lf 900819990696493110) (lf 106115288604825))) (node (node (lf 11208302727) (lf 53331750412361) (lf 3391821) (lf 9150593950447406153752)) (node (lf 1351843) (lf 193520556802128) (lf 11544059934) (lf 1135007173199233078)) (node (lf 132504104607889) (lf 139104127639725) (lf 1008919579315667022) (lf 129751499767816)) (node (lf 34638576148511) (lf 1024123) (lf 1116998270368809024) (lf 34638576148511))) (node (node (lf 6198790635083801870468) (lf 132506252353737) (lf 3211631) (lf 123156845821982)) (node (lf 22542605918217) (lf 1925283) (lf 107213658472488) (lf 1117002670294368328)) (node (lf 105015777091751) (lf 1080995317913796814) (lf 1008889889079164952) (lf 114361021104176)) (node (lf 140750441922736) (lf 141304224751841) (lf 1117024658647875696) (lf 140750441922736))) (node (node (lf 9731956873) (lf 2023641) (lf 3416479) (lf 927851479636181022)) (node (lf 8560118009301034107016) (lf 16040927463) (lf 105564055535674) (lf 9298059833138968330294)) (node (lf 12953526455) (lf 139104933028083) (lf 819747500822282280) (lf 8560081973902582349860)) (node (lf 57729259970569) (lf 3318163) (lf 8264898033328603856920) (lf 57729259970569)))) (node (node (node (lf 106663500628100) (lf 15906480325) (lf 3424567) (lf 1080947480969297944)) (node (lf 118759605084310) (lf 14564270233) (lf 136350381768824) (lf 8264961092519480180776)) (node (lf 12953460909) (lf 9150634525732254580904) (lf 1135014321366990912) (lf 9150485886046581620800)) (node (lf 11585104751533025091626) (lf 13872496543863466164312) (lf 1116992772810670134) (lf 11585104751533025091626))) (node (node (lf 40134926082057) (lf 62128917192781) (lf 3490127) (lf 9298275989428408090648)) (node (lf 10773348921001831055364) (lf 15101264080) (lf 13086703646) (lf 136350985551930)) (node (lf 133053122240674) (lf 139104127393965) (lf 1080987068958376032) (lf 8560027915313891016712)) (node (lf 12953575607) (lf 14020088513050675347548) (lf 1008916277358231624) (lf 12953575607))) (node (node (lf 7379454317793767399556) (lf 8855378520966094717072) (lf 3309941) (lf 1008906378532012062)) (node (lf 57727112241161) (lf 7852597349) (lf 107215270019136) (lf 1135020367338766414)) (node (lf 9076653869361651925158) (lf 13577312604388730732592) (lf 92368640737310) (lf 129754720993336)) (node (lf 1630403) (lf 141304224555201) (lf 94568200781848) (lf 1630403))) (node (node (lf 151734014066692) (lf 135254427353238) (lf 3359103) (lf 1135017065582231582)) (node (lf 128654404575394) (lf 66527500738633) (lf 112163272884282) (lf 9150593966940080570422)) (node (lf 106115288719529) (lf 16980582645) (lf 1080956279210246184) (lf 8707908152260916215888)) (node (lf 114912455614601) (lf 3424537) (lf 94568201011224) (lf 114912455614601)))) (node (node (node (lf 13221568645) (lf 12322920481182758518798) (lf 3244349) (lf 7527172385566955733016)) (node (lf 157234323775510) (lf 1007691) (lf 107213927677976) (lf 1008898681950650408)) (node (lf 16174686377) (lf 7449960491) (lf 1080973869248479299) (lf 8855355999663247949896)) (node (lf 173731159187514) (lf 13872496542763149099064) (lf 112159850332218) (lf 173731159187514))) (node (node (lf 92919001325703) (lf 123709085573321) (lf 3440993) (lf 900812289282998302)) (node (lf 10847144904496058220550) (lf 1892581) (lf 113262784528414) (lf 927847087897952320)) (node (lf 134152768077988) (lf 1957999) (lf 756688309945958424) (lf 1153035862943596552)) (node (lf 11806208975238779568176) (lf 17181941996) (lf 1008918476381487180) (lf 11806208975238779568176))) (node (node (lf 1679505) (lf 1999064) (lf 3424633) (lf 109955995090974)) (node (lf 57727649128457) (lf 15906676933) (lf 100066497347638) (lf 1135039059036438640)) (node (lf 35737953558553) (lf 141303419314385) (lf 105562780467230) (lf 127557308317776)) (node (lf 13758931077) (lf 141303419248833) (lf 1008889885857398808) (lf 13758931077))) (node (node (lf 3691241495) (lf 6510288921) (lf 3473791) (lf 1135043453861691422)) (node (lf 1062946280693907620) (lf 66527500509225) (lf 131954482479162) (lf 9298276005921082507318)) (node (lf 136901614297257) (lf 16980549861) (lf 109962706681928) (lf 136901614297257)) (node (lf 119311039013001) (lf 3440927) (lf 1008900884732313624) (lf 119311039013001)))) (node (node (node (lf 2617319431) (lf 1712209) (lf 3547567) (lf 8855355973274968883224)) (node (lf 303139) (lf 1843297) (lf 1008895936929988632) (lf 9298167911833444024360)) (node (lf 106114751766697) (lf 1941613) (lf 1008918479804039244) (lf 9298239987019668127816)) (node (lf 4362592315) (lf 9445854497302812229816) (lf 138548129792058) (lf 4362592315))) (node (node (lf 92919001325701) (lf 123709085556937) (lf 3539297) (lf 105564659515422)) (node (lf 15503515783) (lf 1925351) (lf 136352529055774) (lf 1135012670757371968)) (node (lf 1499191) (lf 13503521126143666995278) (lf 864774701003046936) (lf 114360215797796)) (node (lf 141300197695665) (lf 210014909153342) (lf 1117005966950203470) (lf 141300197695665))) (node (node (lf 1171471) (lf 729111) (lf 3187075) (lf 136347495383070)) (node (lf 128105521160329) (lf 7449944167) (lf 927848737836482614) (lf 1080963973643714614)) (node (lf 35737953443865) (lf 7852679219) (lf 131951059927070) (lf 17181818990)) (node (lf 13490512007) (lf 1157563658807279808) (lf 774711505085333528) (lf 13490512007))) (node (node (lf 1253401) (lf 1843417) (lf 13087408158) (lf 900814494748966952)) (node (lf 855780697633505422) (lf 132506789404841) (lf 918841539252813888) (lf 1080973869248479290)) (node (lf 16711688377) (lf 8121147447) (lf 131952939237488) (lf 16711688377)) (node (lf 8560262142083443769480) (lf 3162407) (lf 7379517368183718068248) (lf 8560262142083443769480))))) (node (node (node (node (lf 1335429) (lf 12249124504285802504266) (lf 3211569) (lf 900803493190123544)) (node (lf 101715094462601) (lf 16711950553) (lf 109964250185800) (lf 1116987276863143976)) (node (lf 1369155863667154984) (lf 132506789159081) (lf 1080971125838446656) (lf 1135030259721961530)) (node (lf 136902151184537) (lf 16712130791) (lf 918834389206007862) (lf 136902151184537))) (node (node (lf 13355786375) (lf 62128917192783) (lf 3490125) (lf 9298167903037351002136)) (node (lf 1368227) (lf 193520556769360) (lf 13087637534) (lf 105564659515450)) (node (lf 1466419) (lf 139104396091621) (lf 1117005970372755534) (lf 17180983304)) (node (lf 4228341815) (lf 8389615675) (lf 1135012668878323776) (lf 4228341815))) (node (node (lf 7379382255801213173892) (lf 123709085524113) (lf 3457393) (lf 131952938975262)) (node (lf 57727112241189) (lf 1990851) (lf 11544059962) (lf 1135017068803883080)) (node (lf 135802505339063) (lf 1974385) (lf 1080947483117223960) (lf 17181311024)) (node (lf 140750441873584) (lf 141304224751809) (lf 1135039057157390448) (lf 140750441873584))) (node (node (lf 14026940553) (lf 1777815) (lf 3473789) (lf 1008916274136809502)) (node (lf 1400875) (lf 16577781927) (lf 107215269134394) (lf 8855355989767643299894)) (node (lf 12416639145) (lf 16980549875) (lf 92368640884776) (lf 8560081975002093977638)) (node (lf 99135754527527676485877828) (lf 3514795) (lf 8855193843688383250456) (lf 99135754527527676485877828)))) (node (node (node (lf 1409359877) (lf 1695823) (lf 3506487) (lf 1116976278525132824)) (node (lf 972878684850667656) (lf 16711884953) (lf 136352529252472) (lf 8855256902879259574312)) (node (lf 16174686381) (lf 9150666052579047833768) (lf 918844288233209928) (lf 8855355995265201438784)) (node (lf 11585104751532957909034) (lf 13872496543863466164280) (lf 1135007171320184886) (lf 11585104751532957909034))) (node (node (lf 84122371432583) (lf 62128917192777) (lf 3424599) (lf 94569274605598)) (node (lf 11611218085) (lf 17181712600) (lf 109962102112286) (lf 138550008840250)) (node (lf 16443138213) (lf 9298240007368016167116) (lf 1117015865977405536) (lf 6494001586253917896712)) (node (lf 12886466742) (lf 14020088513050675216444) (lf 1080973871396290632) (lf 12886466742))) (node (node (lf 2885804043) (lf 8855446076609772716176) (lf 3252619) (lf 1080963973643681822)) (node (lf 26940786647049) (lf 7047258181) (lf 109964250415176) (lf 1080987067414872160)) (node (lf 9076626847213796245654) (lf 141303419363537) (lf 11543904286) (lf 17181376568)) (node (lf 1613893) (lf 141303956250849) (lf 819738698689265688) (lf 1613893))) (node (node (lf 1237015) (lf 1777753) (lf 3383707) (lf 1080987063388209182)) (node (lf 15906218155) (lf 66528037642313) (lf 113262784528442) (lf 9298167919530025418806)) (node (lf 106115288719513) (lf 16980582645) (lf 1134999474738790440) (lf 1153049061915164752)) (node (lf 128107132035269) (lf 3490073) (lf 864785696656195608) (lf 128107132035269)))) (node (node (node (lf 1351813) (lf 130855844044998) (lf 3375425) (lf 9150485864056349065240)) (node (lf 157234323775502) (lf 6510321741) (lf 107212584730648) (lf 1080956277062320168)) (node (lf 12953460881) (lf 16040960235) (lf 1117002669690388552) (lf 9150503904843137646664)) (node (lf 1564735) (lf 141303956054201) (lf 123154966773818) (lf 1564735))) (node (node (lf 110511187370119) (lf 114912858284177) (lf 3473761) (lf 1008898681950502942)) (node (lf 12282306727) (lf 1925349) (lf 123158389325854) (lf 1008911881190768704)) (node (lf 16376070322) (lf 7584211023) (lf 94568201715736) (lf 17181032462)) (node (lf 1441187619047702584) (lf 16980541676) (lf 1080976070419546188) (lf 1441187619047702584))) (node (node (lf 1417349) (lf 1999044) (lf 3449251) (lf 112155286781982)) (node (lf 101716168335497) (lf 15906676901) (lf 107214597996598) (lf 1135043457082949752)) (node (lf 66524816023607) (lf 141303419314353) (lf 109960827043870) (lf 17181573200)) (node (lf 8412634141899923931268) (lf 1157563659344281824) (lf 1080947480969068568) (lf 8412634141899923931268))) (node (node (lf 10268893319) (lf 8120901705) (lf 3506559) (lf 819749701456150568)) (node (lf 12819243179) (lf 108807751488355205487820840) (lf 136352529055802) (lf 1008911876090232890)) (node (lf 136901614297241) (lf 2072821) (lf 112161729937484) (lf 136901614297241)) (node (lf 8560262142083443769540) (lf 3490079) (lf 1116987275789402136) (lf 8560262142083443769540)))) (node (node (node (lf 2617368583) (lf 44535523156041) (lf 3375433) (lf 9298077831044803428376)) (node (lf 319523) (lf 1585320401323098192) (lf 1008913529116033048) (lf 9298239969427482083368)) (node (lf 132504104607917) (lf 68727060930637) (lf 1080976073842098252) (lf 9298276015816687157320)) (node (lf 35738356211743) (lf 9187586568371679461560) (lf 900825488254632000) (lf 35738356211743))) (node (node (lf 92919001391241) (lf 132506252353741) (lf 3195235) (lf 109962706092062)) (node (lf 8486322021408760414342) (lf 1892547) (lf 138551552344094) (lf 918844286689706056)) (node (lf 93696104730989123407855638) (lf 16175194347) (lf 900803498022076440) (lf 17181229094)) (node (lf 106115624272048) (lf 210014909087806) (lf 1080987065535823968) (lf 106115624272048))) (node (node (lf 9731956871) (lf 974919) (lf 3219847) (lf 138546787074078)) (node (lf 6789194545579406164104) (lf 7047274567) (lf 1080963977066709046) (lf 1116992771199549494)) (node (lf 66524816023593) (lf 16443662515) (lf 136349106503710) (lf 6494001601647080685604)) (node (lf 13893165191) (lf 1157561459784024256) (lf 756688304174596120) (lf 13893165191))) (node (node (lf 13745439023113) (lf 1777865) (lf 13087637648) (lf 918828893258481704)) (node (lf 1071953479747289230) (lf 136905372803301) (lf 927848738507571264) (lf 1117002666804314170)) (node (lf 12416524441) (lf 974963) (lf 136350985748600) (lf 12416524441)) (node (lf 5302231115) (lf 3211559) (lf 7527091320773662916632) (lf 5302231115))))) (node (node (node (node (lf 1597573) (lf 12249124504285802504260) (lf 3195187) (lf 918817891968040984)) (node (lf 101165338640520) (lf 15101272217) (lf 112163273441356) (lf 1135001675372658728)) (node (lf 167133284016168) (lf 9150666052579048063176) (lf 1116999922857476160) (lf 1135039055815114810)) (node (lf 9150449853405433495704) (lf 16712130743) (lf 1008906381753581622) (lf 9150449853405433495704))) (node (node (lf 7305658333200028598407) (lf 53331750395977) (lf 3359055) (lf 9150666008041444212760)) (node (lf 1400995) (lf 141302345441489) (lf 100066497314846) (lf 109962706092090)) (node (lf 11289920815357025861650) (lf 139104396091565) (lf 1135020368882270286) (lf 6125057697579801018376)) (node (lf 4228341791) (lf 1007675) (lf 918844284810657864) (lf 4228341791))) (node (node (lf 7379454313395251101828) (lf 132505178546321) (lf 3482023) (lf 136350985551902)) (node (lf 26940786663433) (lf 8929278100447367282850) (lf 13087637562) (lf 1008918478260535372)) (node (lf 135802102669479) (lf 62129856913457) (lf 1116976280136253464) (lf 104465953177656)) (node (lf 1597507) (lf 141304224686305) (lf 1135043455203901560) (lf 1597507))) (node (node (lf 936845489248256136) (lf 1630359) (lf 3506557) (lf 1080973869248479262)) (node (lf 1342130965958639626) (lf 15503777959) (lf 109964249595962) (lf 9298077847537477845046)) (node (lf 12416639129) (lf 2007283) (lf 864783497096069160) (lf 140750239547452)) (node (lf 99135164195684672269221896) (lf 3293461) (lf 9297915701458217795608) (lf 99135164195684672269221896)))) (node (node (node (lf 2483200005) (lf 12322920481182758551622) (lf 3359035) (lf 1134990677303050264)) (node (lf 118759605084296) (lf 761939) (lf 138551552508028) (lf 9297978760649094119464)) (node (lf 12953460905) (lf 9150666052578913616040) (lf 1008916280780783688) (lf 8855446067257749012544)) (node (lf 68723839311931) (lf 13872496543863466033208) (lf 105562780467258) (lf 68723839311931))) (node (node (lf 92918464454791) (lf 114912858317001) (lf 3375457) (lf 819747494782369822)) (node (lf 8412490009117514285188) (lf 17181712592) (lf 109964249595934) (lf 900825490133680192)) (node (lf 16443187365) (lf 9298240007368015970476) (lf 1135043458626453624) (lf 8560036922513145774088)) (node (lf 1581121) (lf 14020088513050138345532) (lf 1117002668415320136) (lf 1581121))) (node (node (lf 1187973) (lf 16376332484) (lf 3375481) (lf 1116992771199516702)) (node (lf 57727649128485) (lf 15906709733) (lf 138550009159804) (lf 1117015864433901664)) (node (lf 9076653869361651826838) (lf 141303419347177) (lf 100065222246430) (lf 2097212)) (node (lf 13758963909) (lf 141303956250817) (lf 83566776270872) (lf 13758963909))) (node (node (lf 2080579607) (lf 6510288969) (lf 3408255) (lf 1117015860944044062)) (node (lf 15906250925) (lf 66528037642281) (lf 123156241842234) (lf 9150666024534118629430)) (node (lf 136902151184567) (lf 2040053) (lf 11543904314) (lf 1153051262549065832)) (node (lf 114912455598217) (lf 3359007) (lf 900814493675225112) (lf 114912455598217)))) (node (node (node (lf 1613957) (lf 114363102445710) (lf 3440961) (lf 9298059816646293913624)) (node (lf 1288063580368977934) (lf 8389402717) (lf 918841536568459288) (lf 1134999473396072488)) (node (lf 16174817457) (lf 15906726059) (lf 1117002671837872200) (lf 9150512912042392404040)) (node (lf 35738356244535) (lf 136904835801273) (lf 131951059927098) (lf 35738356244535))) (node (node (lf 84122371432581) (lf 123709085573265) (lf 3490145) (lf 100067101294622)) (node (lf 100616656707719) (lf 1990885) (lf 131952334995486) (lf 1080969475228827712)) (node (lf 16376021156) (lf 7449960527) (lf 819738704729260056) (lf 13959299092)) (node (lf 1441187619047669808) (lf 140754468897004) (lf 1117004867438575692) (lf 1441187619047669808))) (node (node (lf 1679533) (lf 729159) (lf 3506553) (lf 123151745237022)) (node (lf 101716168319113) (lf 16443547845) (lf 918841538581725238) (lf 900819985864540214)) (node (lf 66524279136297) (lf 141303419117745) (lf 112159850332190) (lf 17181769832)) (node (lf 5302198343) (lf 1157563659344281792) (lf 1116976278524903448) (lf 5302198343))) (node (node (lf 12282175639) (lf 5973286937) (lf 3539327) (lf 94569274753064)) (node (lf 12819243151) (lf 108807456308923179341512744) (lf 138551552344122) (lf 1080969471201902650)) (node (lf 12953526441) (lf 2007269) (lf 113261241565262) (lf 12953526441)) (node (lf 7969930299079227113608) (lf 3522847) (lf 1135001674298916888) (lf 7969930299079227113608)))) (node (node (node (lf 9597689991) (lf 53331750412365) (lf 3424585) (lf 8855364980474223640600)) (node (lf 352291) (lf 1585320401323098192) (lf 1080971123154092056) (lf 100067101327414)) (node (lf 132504104607913) (lf 68726792429645) (lf 1117004870861127756) (lf 2097235)) (node (lf 4362592311) (lf 9445854497302006923448) (lf 918839886764146752) (lf 4362592311))) (node (node (lf 110511187435657) (lf 123709085556881) (lf 3211625) (lf 112161729380382)) (node (lf 1384489) (lf 1990891) (lf 94569275613224) (lf 927851485944463432)) (node (lf 93696104703966975552176150) (lf 16175194343) (lf 918817896531591192) (lf 17181261866)) (node (lf 1153027620231119024) (lf 210014640652350) (lf 1117015862554853472) (lf 1153027620231119024))) (node (node (lf 13892722831) (lf 974871) (lf 3375485) (lf 900825483422728222)) (node (lf 8560118009301034123428) (lf 7047274535) (lf 1080971125167358006) (lf 1135007169977466934)) (node (lf 66524816023577) (lf 2007157) (lf 138548129792030) (lf 8560036937906308562980)) (node (lf 1646665) (lf 9482761497348356702400) (lf 7379454317788934766616) (lf 1646665))) (node (node (lf 31337759285257) (lf 2040025) (lf 13087408186) (lf 927836092513239080)) (node (lf 1071961176731336846) (lf 132506789388457) (lf 1008911880586788928) (lf 1135017065582231610)) (node (lf 16711622825) (lf 974951) (lf 138550009004156) (lf 16711622825)) (node (lf 1679437) (lf 3227943) (lf 8264961083723387158552) (lf 1679437))))) (node (node (node (node (lf 1597575) (lf 14027432133) (lf 3359031) (lf 1008889885857628184)) (node (lf 118757524684936) (lf 16711885001) (lf 123158389719136) (lf 819747495050919976)) (node (lf 11879686313) (lf 9150666052579048063144) (lf 1135012670153392192) (lf 8265042170506912530496)) (node (lf 11585104751533025091634) (lf 2039929) (lf 1080963975791640630) (lf 11585104751533025091634))) (node (node (lf 1122313) (lf 62127843418185) (lf 3457359) (lf 9298239960631389061144)) (node (lf 1466531) (lf 140752589619408) (lf 107214597963806) (lf 123156845822010)) (node (lf 16308953267) (lf 139104127590573) (lf 1080987066810892384) (lf 6493992579054663139336)) (node (lf 4228309023) (lf 2072701) (lf 927851484065415240) (lf 4228309023))) (node (node (lf 7379454317793767399558) (lf 132506252353681) (lf 3195253) (lf 138550008840222)) (node (lf 57727649128487) (lf 7315726437) (lf 105564660326464) (lf 1117004869317623884)) (node (lf 7010591510958326464662) (lf 62129454063665) (lf 1134990678645768216) (lf 114361557975096)) (node (lf 1614019) (lf 141304224686273) (lf 756688302966554648) (lf 1614019))) (node (node (lf 3422724115) (lf 2023575) (lf 3539325) (lf 1117002666804314142)) (node (lf 15772000427) (lf 1908841) (lf 112161125400634) (lf 8855446061760190873654)) (node (lf 16711622839) (lf 139104933028069) (lf 918826692624613416) (lf 1153035866970128452)) (node (lf 99135754527527676485877768) (lf 3375385) (lf 819749700382408728) (lf 99135754527527676485877768)))) (node (node (node (lf 1122437) (lf 12322920481182758551566) (lf 3391803) (lf 8265006119719660945432)) (node (lf 157232243326990) (lf 1007709) (lf 107212584501272) (lf 900812289283145768)) (node (lf 11879653521) (lf 7449976939) (lf 1080973869248479267) (lf 9150666030031676768320)) (node (lf 173727132655674) (lf 13872496543862660726840) (lf 109960827043898) (lf 173727132655674))) (node (node (lf 110510650499207) (lf 123709085573325) (lf 3408225) (lf 92362869375006)) (node (lf 1368103) (lf 106994141370981130044981282) (lf 112163272884254) (lf 918839888643194944)) (node (lf 12349489316) (lf 9298240007367613317292) (lf 83572547633176) (lf 8560081958509419560968)) (node (lf 35738222010417) (lf 17181942004) (lf 1135017066924834888) (lf 35738222010417))) (node (node (lf 1417361) (lf 1769668) (lf 3408249) (lf 1135007169977434142)) (node (lf 57727112224777) (lf 16443613413) (lf 138551552737404) (lf 1135030262943416416)) (node (lf 1515577) (lf 141303419347153) (lf 9664151582) (lf 17181425726)) (node (lf 13490495621) (lf 141303956119745) (lf 900803493189894168) (lf 13490495621))) (node (node (lf 3691192343) (lf 8120967257) (lf 3441023) (lf 1135030259721961502)) (node (lf 15906218149) (lf 62129453998121) (lf 123158389325882) (lf 9298239977124063477814)) (node (lf 101717107875993) (lf 16980549861) (lf 105564660170816) (lf 101717107875993)) (node (lf 128107668971721) (lf 3408159) (lf 918828892184739864) (lf 128107668971721)))) (node (node (node (lf 13221798021) (lf 130855776862350) (lf 3522881) (lf 8265060162915189489688)) (node (lf 1288063580368977934) (lf 8389369933) (lf 927848735823216664) (lf 8855355982071061905448)) (node (lf 16174686353) (lf 16040943787) (lf 1135017068199903304) (lf 9150666034429723279432)) (node (lf 35738356244511) (lf 9445854497302812360888) (lf 136349106503738) (lf 35738356244511))) (node (node (lf 92918464454789) (lf 132505178595473) (lf 3514795) (lf 11543199774)) (node (lf 12282290311) (lf 1876163) (lf 131954482479134) (lf 1116998272247857216)) (node (lf 16376070308) (lf 7449927759) (lf 83572547862552) (lf 15838576660)) (node (lf 141300197744825) (lf 210014909153390) (lf 1135019265948090444) (lf 141300197744825))) (node (node (lf 112161729937540) (lf 974937) (lf 3539321) (lf 131948912001054)) (node (lf 101716705222793) (lf 15369543845) (lf 927841589735833654) (lf 1008906378532044854)) (node (lf 66524279136281) (lf 9445818464106941382832) (lf 123154966773790) (lf 17181802604)) (node (lf 13893181639) (lf 1157563659344150720) (lf 1134990677302820888) (lf 13893181639))) (node (node (lf 12282159239) (lf 8120901657) (lf 13086703651) (lf 864785697729937448)) (node (lf 16040583345) (lf 136905372803303) (lf 900827140743299136) (lf 1008916274136809530)) (node (lf 12953526425) (lf 991351) (lf 123156846215264) (lf 12953526425)) (node (lf 8560262138234951729288) (lf 3195173) (lf 819738698957897752) (lf 8560262138234951729288)))) (node (node (node (lf 10134560903) (lf 62127843434573) (lf 3375437) (lf 8855446045267516456984)) (node (lf 417827) (lf 193520556802136) (lf 1135014318682636312) (lf 1008906383632629814)) (node (lf 132503030800529) (lf 139104396091627) (lf 1135019269370642508) (lf 114358336749576)) (node (lf 4362592287) (lf 9445854496202495295672) (lf 1008911879311720512) (lf 4362592287))) (node (node (lf 110512261177481) (lf 132505178579089) (lf 3228009) (lf 113261241024542)) (node (lf 26940786663461) (lf 1925315) (lf 107213927809064) (lf 1080973873275338824)) (node (lf 93696104730989123407757334) (lf 16175194319) (lf 927825095786348568) (lf 101166881374256)) (node (lf 140750441922744) (lf 141304224751857) (lf 1135030261064368224) (lf 140750441922744))) (node (node (lf 13892706439) (lf 12618104419557378146326) (lf 3391869) (lf 1080969471201902622)) (node (lf 8560118009301034123400) (lf 7449927719) (lf 1135007172595253302) (lf 8855301946572114755638)) (node (lf 66524279021593) (lf 1675407238955417700) (lf 94569275457576) (lf 7010555471708161441828)) (node (lf 57729796874311) (lf 3252619) (lf 7527028270378879615000) (lf 57729796874311))) (node (node (lf 10330573028832560988180) (lf 1777817) (lf 105564056191040) (lf 1008900885806055464)) (node (lf 1450033) (lf 136905372803273) (lf 1008913531800387648) (lf 1080987063388209210)) (node (lf 16711622809) (lf 974903) (lf 100065222279222) (lf 16711622809)) (node (lf 100344827939109294114947140) (lf 3195179) (lf 8855256894083166552088) (lf 100344827939109294114947140))))))
set_option maxRecDepth 524288 in
private def p12925 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf8e2b7816706161ab41f182b10d6e1ad4176841b054a1d4411387b580a21aba20dc1670d6a106c2f543e385060f8c2f581670d6a15bc141841b855208643cb830b046a1abc35686b104ea00a4177841a83f307e41b6c27d06d91d2619983ba888b0acc18d8748886f088c222805d0d610db61b68250886b0efc1b583ae83f31acc2f581670d6e1ee435c82950f6a0a540af827104f60ed414f81f9086a1ad421b82ed08aa0e421f4c459071907e613d829502be09c426384c9053e10d4218843708a611541f4824f076a0e441c681cf05ce097404080270ade09140fc81d900111ee635b85eb02ce1eec3dc86ac8f7709ec2af47b986ee1eb40368638876b0d74128437186ee0e3a191c32306e20ed220dc1d503f6079e19981e70836083211cc23905511ede2328423886e108a3dac6ad0c57117c21a8431086e114c22a83e90c551ece0e5835d049918ae13b815f00520bc431547b182aa0de41c6426780da099a3d7c1cb049d1eb613b815f00520bc4166c081059a0e3a3d5c1650f051ea603680908bb308842ec47a786d60e621fcc3f903691e96178838e883b114c20e47a386461e8a315c62b01011e8e18f82c48f430e3c226846988d611a41dc479988020e3a3c3c38506d61e1a3cac3a503460dfc1dc477b8ef6096412b82628f2709bc1d281a50ef51df60aa868386f20e3a33ac27f0abd106e212841a8c5709741c745d983aa079a1f6c3ed08d611341c743f384fa0fca222c2290456088c35786ad03ae1ac21cdc19f06ee056c036827707361df2221c1a70151109623584248827111422143fd86e20eca1f9c36904a10e6e2358413089a0f9c0da838f01a20202133c3a306ee099a0d9c19700da06cc1fe844884cf06941314149852a0e841cd4147828e099c0a441678c5619d40b3868307e617643c8c06d0f1f0ddc3c6c1a5074a098e13180908f0701d413f80888abf0dcc12844bf831a06ca25ec2850f050fce1f984bd097e059404280350abd1e0e03a816501111de604883fd03691a161bb83a5077119ce1e88350806b00d4015c02b00110fce1f9862a881f1184207440788d6101a1f9c673034e02a433a83f3074a1e6222cc775089910660cd84190f190a9e1208281054d10661f6818d08b1105e20c84168d0311c4213c445084d19fe1b983ae8cf7069c3ca467982ee021233bc379074a068c1cdc3b906a71ddc14f4351848e0ab214dc3c9055508b613982eb071d059e0b3867f079e19dc315819f0f260a0c11641678f26059c1e1868507420db414a878f085a11ac3158675034a1de20e6c26d04560a6a0b3c27d0c561e842ec806d04e21e4c33b819f0f0619cc1c2829902ce0db41cd81cd0d0a0f641d0829506a20bfc1a9878f0cf210b4218846b08a60fb4234841d012a0ee402c825b0abe0b9c0328051004e19ec3c881e6839b1e842ec82710c561e4c33b819f077e1a0433a836d074a1de43bd846b052610b433d82a3049a08ac0e686788f4318ac33b819f0f0619cc0b383668f27059c1b687930f411e7e0d481be8f2718ac3cf83cf0f2619fa3cfc67706da059c3a5879f0bb205443d0c673070a09f41cc479f82ce0db414583990f3b099c044479b87421d123cac3a10f291e6621b84730e8910e622f806d087202441fac41907e91e5e11e82a88f27069c3c1416782f2059a204c45308110ffe22983e887270ffc04841678cee18ac0cf816707261e4c33f822d845a0aa23c9c7970f251dfe3bf84128f2f067c3c1c7830f2b1d14239843707e602a23c1c36d051e02a43c1878e82cf059c33b862b0cfb067c172c1ab0e9d08b62af821907961a0411a830b047a19f433c867b05ca07540fd822c87f30fe4234479382ce19ca3c8c229044a1a0417f86788f071e0c1f64049809202423c7c29f04d609423c6c07108911e2e01380808f1310dc21a478782ce0e62024c32700fd011e03684488003011c000804887570e8c0c683aa8f0b0a2c044478388d610b23c0c06d0eff11ac3bec3ed01211dee14f842d08d61de61f68469088d0d9e1458366879f0a0c1e74777885a1dd623584688ee70dfc0ce83b88e8b0dfc0d383b888bf09c414f445988d6104c0d9444b88c2117a224c19701210f3e1e782aa888f085404844038506100a1b3c07501110d861b08367058910fe21b83f288070f041554401886a10dc22a43ff83660ff61f683f988d6104a1fbc19b02a61d121f5c3a107550e7e13d824e862b057413b808085cb0f2c1e086810d0a0ccc1d083ba85c70b9417182688623039c16242cd88aa10dc1f540eb859a0c1a072c31501d603a2025c31100960392081c3f707f2040a1cbc39704c20e7a1fdc44b087d0f86223845b087901a61af806907c211221fcc45b08050f7e1ef83fc87cb0fe422c8400829b01dc0a642d787f6116c1ff4017838e005c16b81d287c30f841f2440587f6116c202432f84f60942196c27905510ace19682b3065d1ca623583ec8033006416e80b0861b0ddc1c781b508a2114c20a430b8502090c15442b1861a0ac418540bf818e02fc394442985060f8e1e582aa840307ec100422d866611cc10683e30851085612e83b883af075c1168214864f0fb423583e681270e940498263877202361f9843708e50216046826301090c86190832705891dc613b815707191dbe0cd80a980e2024204cc0990151) (ReplayFast.packedGroup 6 0x95e1c58257072100ee03a803b02de022a228c17b08a11cbe02b80ab06b704dc097835b0251129e0808166894b12942538008806701cc019808686df0ddc1d2833306dd08c6140823105511cb61ae872b84f209422eec2ed05d61772082c0c7020905561bc8154827b09dc09e40e182ea03820bec27702f9047e13b811e8e4b0e843b946a384f2093a184c3a50332079a183c3a1033e1dea106c22103aa08320fac1c7049d07ce0c686a2807f071c0e482bb056e09ec01f40c185760adc18480c1060d00fe0f981f5007e0c1a065c3730765030e0e387268183091439240bf8186030405f875d01961cb20fbc1c703920a240fb4447834a111a048c25d01210c0618080de8e4f09fc1274725838e072401e828903e90306061872f0ec203043b14287838e072414346a185161e1a08cc28b03920e1403a826881c302ac08c80e080ff057403f44758d3a19ec35544338eee1e521fac28f08710f961fa847507750f7e13b845902f90cf635083fb0d9d0cee19e833b0589052e059814a813706941ef401981360062169c293098d004e00982d281cf039c21983e5014503360fd83a1019911c60d481ba88670aec05c800885af0ebc16b83b286230c4407842cd80da0b3203dc37f00f5109e14a84c687cb001c16242df80360b7a1efc1a70afd0da60d181a50c590c4e08d83d281630f7c05842df85be02c216bc32507b503760b180dc80970b5c025427d850a0aaa082c01b05ba04141f280b084ab0a143cb424d822606ea068c3130655033e13e8369049903361118333019a0edc12b825b053a10cc10640cd88e211cc2138789041a095414e40c982420702061c0c3019a031c06887248187032406780c30e550326064872685a70b4c05647478186031c3af415582aa1d0201cc401071d00c601c803100110326064875a8e8309bc1768799053d1ce62a182290a791cde149829c8d030a4c114829c87f701c41bc826f034e1a041dac3fb053d0bce20682f280ff09dc03f42f3876a0d420ffc29707420c6c13c832d043207ec179846d078a112c0ff87b307511cd602d80088e430e94234471f86fe052235cc37f02751ade02980088d6b0ca41d846b3864a0ec2358c33307791abe17587548d5b08f415646a386360e8c1d6404980da0122234c46905390fa61f483b88d070e34200c40105391a0614782628cef08ec156463985020aaa2f5c35108b311643ca456f833601c41c9446b88d60a7a1cfc1cf073d11a6234842c85ff1e4c2f44287850e0bfc0f944c988960fba1fdc275085906f617a83fb082105a60b4811d0379131e0d283a50ef5037605980dc88d710041a8413d82be0bb41c840af88620ffc216840700de0204013813301be048c057813c80f701c403d4457884611ca015c3f508ad0036006827f098e132400a846b005615ba00ac015049d11ae006827f098e1324222808688c300c422dc073010d0a4618d829103fd114e0ea842088a300ec0424433884e10ca054c1a1015111160398008887b008406e43e3834a1ea21b8c01503a5084e19f821286df083434083b6862f058c128824f06ea074c00b801101c10906120828105510a4614883a885e70e84174c37706660eda152c291076d09d6394844284870ddc1db41f98e8a11641a8400d801a15ba0f3c377077105f60ab8682823f01bc0ab808081af0ddc0a4403785e60abc21e402d80ee0022006c02d001a0864196402d801a08640fc86b3005a047c02886af044a087435686b1007e0174032402d8d660f8c006c00d0bd6035c11e8243048e08d435786ad0d6a1ac40fd827503aa00b435b82eb006e009c0f3403781ae00dc03ec2790abd00de2f5800d01ae00b401b82470d6a08f435786b905660c6c39b4037848e090c11a86b1047a1abc0fd82a5006e01f40be42a584f2093c128836f009a074a0bec6b50d5a09d435786b905660c6c3ab82a50d6a1ae418d86b70d5a0bac14b8371089e0f143d781fe805b003406b82470d6a08f435784030d720acc18d873701ae100c0068247047a17ac0be802d00fa018c01b40d78c721acc06b80510d5e0a4c18b410f86ee040e1d083b881b309c415140d786da1ada01bc6af0d721ad4159831b0e4100b635786b5088a1ae2006c73503f217ac006807d0e3e00dc01684c70992002206ac2d503a5026614182a8801b0cb4006407b874a0684131400d8e6a01ec22886b703f202f43a3871f01b2035406b803f0ea21ce43a086ad05d200341758103013101ee39a86390bd601ec01386b3021e0a4c3da410f8bd609c414e842d0e5207e40478059021e01920bec17d03f111460fc817d0e8d04960928252829b02cc07e40b5816a053221dc35d06a110ae206842b0876072c1ae8252862f1e4c35140e9862e03a221dc2eb072110ae20e840d05d6078c12d838e884307ec1064125802e04da008c011049d008e0118268818b09bc33b4093834a024a05fc0c5017d00660648018813f027c09240b1813602c2157c45b055d097e229825e881b114c22843c588c210821b3c46b08190abe21d82ae84bf10ac12f435186f21dc205dc3c506a102760b983668097027402540ad814202b2051c0a30175074e0e381d281d302940744129814e04a211cc2810471039605280e4886f013400443e3886e1ad20fcc1f907c615bc123832c87c70f8c20dc2790555)) (q (ReplayFast.packedGroup 6 0x1c0c13b8377074a06941f4411d800607f4095811d06e61eec1b882528243000c0fe812102d216fa015c351005602a20b4c04f0d9d051e35387910be104861b986d8823b188c3c88702822b05d408681ba81d70f44073c11b038502fe0848470800707f4090800304f2106c19682510d4608641ae81cb05aa03ac0dc801506e207b40f58057023a0d7408a81fd0742034418c816102ea04b41b280f1014a051c07380be828f1a2c03d869281d709e412886a305aa072c1ae832d043204540fe801506e208c402b812501d6047618d83a101a103ae1d086a3039609e4128835d032606a407581f90b0d03ae14b861d0402115c08740d1852e08143db83a8800706b4001831b023a07f408a81690eae0e9c095832b057203441c3817501d6051c0f3412d825a01920f3c7590e860d143aa418f815217f20b4c1fd023a06b4001831b022a0e9c0e18757028f03b4159412b859e0b441294125821206ea090c1fd009a048439586a306160352090c11503fa0e9c02782b3035a000c18d8757023b04541c383a707a504560d683430006023e1e8841a80b7087439b4017878e0322001c003011e005c001805b0189019619784b480b7019403d870309da13bc02d859281cb0fc422140b982ae0de4206840906a204ec1ae81230265016e08a83c7064604ac02683b106c6002418f80e50676016c16280b901f5019603280e180f6181a032c1fd00f61e6c1d081f908de0d74206817d0db20cbc0ba8064802f000c00b808f8aae013c32040178006005c04740af824206ea047c5f1009e1502032c6f705e21a4200bc003018a005c03280af00da1e3c03687030dee0f1c1bb87ad011e1a42057c1e70dd50196032826700da1bdc05780b586ee1eb2057c16109de13b4348811d035202cc0b48147024e1a9c05580dd05fa0be41a6831080cb1614027869e802f000c00b806502c216543c88592811f06a40b440658f761baa00bc003002e013c37f869e802f000c13385928007000c06280b507f6005c047826f002e173c1498225053a0de42e78431081a01940fe80af0f620e242e485c705ce046c02980e0815f0d740924065829e05d40324017815e013c13781fd002e1cdc112863a802f04e4218840d06a20d74129801706e204d415a8128815f09bc0578737044a154a057c431081a0d441ae817d05ce055c1bc826f015e154c1788548816b000c1fd80b504de0a4c235814986ba0cba095c3c7075d02be08e8175015d01963d285c68007019400180b58a5e023e02785c88007019409580c500ca02d42a6808f022a07f40b0812506ba0e941bb826f0526152c2a98225053a11a43158431032615242068002811f07f40b087b5024a0d741bb826f0526196c047829f029218ac21881930c5e103431b811d00070e241738002816b02d4095c04f0dfe18d205ac32f06ba153408a826f0526152c14f8377086210341c6815f05b21522047c26f0526196c1d0829f085e112c1d4831d031d019606280b50242013c032812b011d079e1e3867e82570a4c22f842d0e521ea40c981bb02c205d43dc862b07c61b52032c04f024209bc1228065011f1bfc2f3406580da117c21684310e520ffc3d4808f032601640dd8065029e1e2a05ac0c504de0b1c1f580b506ee0a4c29d87990a6d02d60fe8161024a0d743da826f0526117c21684310eea10341bb84c703ce0e341c4819302be0b9c095400382c20c5c07082610006001405a43eb8526131c2bf40e181c202ac21e8042858f0cbc3dd82c704de0a4c14f84c7085a1dd40f381930a6e0ddc137835d05260a7c218840d07120b9c1c684c702c2057c095c563022a02cc06e812b028d0b1e197835d0f7607741378293053e10bc218844b081a0ddc26383890f3a17dc1d083a9058e063a0f3c37703ce043c3d783a50c190c0e0d2868485b30c0c0dec0ab01b9063e218840d085e112c216877506ee0e841f5838d07120edc0c7815f05b206f23dcc62d0f261a1a3cec6dd0f26193a386c04f00190316062865f0e1a0a4c3c986f48f0709fc3ad803300111b2e2dd804f0d9502d60b080b50d6d1bfe0b085948db3094413d8124896b005c12940c5896a0312335c0a1025d182611285aa896b12d4293c16b0f0512d629384b48a5309fc12844b5896e12d40bb8085006a1562293c6d90a4e14a40bb8085006a16ea2cac1a9049903162ca85d30cd60a4c13b829f0cae03143258377085a1dd41d283b90326058412685588b2b1bfc304806d0f3a0a4c22f842d0eea05841bb87930f5e064c126859481bf09dc040838f004e0b9c06f46ff8db21bfc03d86e68db30a4c3c983fb0db11ed61b981248f5f0fd41dc445f8526117a3cec78f0dfd1e66112878d834a1c82304c61f0c120a4c3c94773820215aa3b8c06d0f191d8e0c681b288830404298430d833e1d7412c830c855f0abc22043f98e520fe23b0c0ab00de0de4206840906a204ec1ae812302691d7e0cb87788ebb067c3bc43f9833e1ea21b7c19907f20c22193c19700da1ea41938314859b09dc0ae838e83ef09dc16641d983f607541b741cd814a002206dc1630156036a05bc2930399009602d80b700490306130879c804b0764012403d807a03040fb401d803a003c022475b8e4e09fc12882d5002a074a3a8c17b010a003c39742c3814e04a4161800887170a2439381ed010d) (ReplayFast.packedGroup 6 0x220bdc1310e9505a61bb86b0828308ac1514131835e1d0a090c3770f4101de0cf874e805f0404176830c804b00bc03b802480d701ac088c05101ef0dcc09080ca81eb068406f40f388de10341c440df852a10e2057c161015e0f4c0df40db80a21b12035c04f0032003202bc0510bdd012e14b8290803303cc14c804b01b601ac0d68387035600640bd80df07ee015a00cc04b00d6006403d87910c0103ce0b4804b822212f402540df850a0802025c19f070e06b41eb874f01b602f4059873b01be1d0c07980f701ea1cf43ac873300960b7a06fc387035a0f5c0d780de8223044406f815d0459044603580df02ba188c30687930526186c028854681bf036c0b181ad070e1d2c1ea813101be044439f4131870e06b406d81630281037e07f8387035a036c0b1874b07ae01ac059818506ee01b41fc844d07ce037a06dc13100d6036c346807b0d29036e0fc81ad00d6067c098839b030a0a1414c838703561d3c1ea82b901b601ec02bc0570dc9036e1c380db0b3107e6098816980d605a4035804f067905a62df83fb0b1504c6035813102b605743d585e4826304c403581ad070e0dbc3ae806d0c1a05940a0c74b097a0f5a098c06b028204c40ad815d097a1792098c141097a050403581f90f1e0964036813102d2179412082f10c2907e6035860d07361a520a0c1ad070e0f5c0a081af835e1d320a0c19f070e06b41eb874f00d61d2c0b281410e7609841cd80c703f2188c137816884c31a6414e85e483f30e6c306413183f20984027813084c3040402785c2847b08f419641f9894e1b4200cc06b0dba183400c83f10edd073e1af83e105e901ae0d6838700d6067c1eb874f03561eac0c784730f1208bc0cb82610c0d06f61378147037a10b200cc06d0031065e0c6874c80d701ac15a82850552081c351406b856a0a1415482b5039e065c0c682850d46094416a8011010e021403581f8839f0a6415a80c30d461d6c0e7800309ce1e0a15cc23b05510ad6130822d835a0e1c1168299035a0e1c06d82b3800614f210dc21b08a50a760cf826386ee01b412bc3f504c508be1378146840309f410082a8845b0cb420d820184760f520fec27f0e4e0744004803508b506ce0ae81b283db08bc15441cd86f201c409d840b087e1dba049c093089a06f6394876e828f0a5414f4127852a09bc341410586f2054c0cd8071027e0e3c0da8105012903461758273081a051c12d822c80330de40cd801880cb054c2b7400380ca19d4032812703fa015c001875b050a07f439382a904a20b54008808700e60d740e581c7043209041cf800909c2140428383a30636034202bc065024e0a1415481fd097a1c9c03e82510eb6030c1cf838b053a07b41ae830b048208c4019806b010a07340a7812d0012015c160832b01e203fc0de819b0ef106f626f84d109ae06f426d41f9829e0e4a08ec17b0239062e144839f00661c9c0e38008824f019433a800300ca0e1c1eb812703161eac33e418b89fa13fc2cf8707051200cc21b412780ca07740fe875a80cb000c032807d024e062c0c2c1850a8d078e1768256837b087c18d81fb052e0eac23284230405063e0cf810e83170a5c0c58127070e036c0cf810f08da112c395835d075614da0c5c1270a7206161c380da815702ac0c240d584f2005406a412780fa049a0a3c40d083a0e443d981e282631dcc34d4127824e1e442cc804f0d55049e1308126813f041c04f41278e1a0376036878f0b19036e20d832d048e0f52049c37902a60e32032c0db0c0e000c0fc860f061211cc21f85f100ca188c0c7860f0c0e0c24239843f08de1034236840f074a0ddc0fc8499093603740a7815b0bc202ac0598107037a0b9c224809304b201641c4835d0262048c093818b01c603c407d82e106410376307830908e610fc237840d06ee11241b7825901fe05a41c682e706ba06f42f081010c3e0c941d94065861211b4225840f074a07f414b818d075601940c3407f81ca00660ae840d07fe10240be835100fe0c5409d813f06b2019c00c40db81b60acc0a380dd02ba1e4436b839b01ca1d8434840dd832e080206dc2b3028e0574036875d00da03fc3c7815d06ee0e6c06e8690813f02cc06d4019813e101400c42b3800601b43c786f280cb048c032429d86ea0942032c35d00ca04d2130c377033e0e841dc822588e6081621f87a88403066c36b41f98c1e065c30341f782ba1d8a051c2e3014507ae15b82bb0609079e228875083b300d433c40038006030c13f81fd03b207f43ad800283b30e7c01981770f561e0c161866a83a70f240e1416986ee0e940d287a081bb02cc05580db01ba009c17381f6823b02ac09b4003823a0d743958003019604741ae81fd0243094c197812b06e1000e00185bf024204741ae81fd009a04b40b0813504a60cbc09482b503a504860fe811d06ba1b6208ec003023a09e4090829b02d2053c0b0854706ee09dc1c6844d01361e020b4c1fd0616013406ac27904a20354351412183fa04840898279002a042402b412182d211c40fe82790536106c1e881210376064c2a38279002a1cbc3c0844d027a0d44346401183da00440e94169883609e414d83d102420cb411a830b043209e414d804f0d561b0c0ec86c88243189c3c88704823b04840a78003023a032c0b441b9834a069c36b41698c46))) (q (q (ReplayFast.packedGroup 6 0x5c01b84a88193030c24a4037843e005c01e81830256077c064815909d21394271829304da016c21684310eea10741ff8117066e0cd41da84d3006e04642494037833e09b423b8343038a01b43d7837b006e009c01484c1016605c418040c982b213941e6826d09d2016c21687290186124c16380c883bf056427484e504da086c2128286819b0a4c066418380a204ae00b847c81770ccc0c1403d89e6005e1b6801709720db400b803d042a14aa01ec36d002e0e940d2877b05261474028848a802f085405d803d0186005c0f2812b0f22077c248412b802e030c0da842d045e127c0d282628177005c061812a807b08540618017043e00f405d812b8f22126a05dc2230256093a01ec7910939005e0e38727091e09dc01e81e5043e0e941bb824308f2014405d8017095e12cc0c98280848700f4247827703ca087c25d847906ee0e94002800700a212bc14b86730966087423481930346129415c84a2807b085410f84b3096e09bc1d28333048611cc3c4805b095e014423c403b851200ec01e41e5854a079212bc4b3000614620f2c21505360db410f81e50a2a1434137830908e61e2402d850b00aa132a0f2c1e504b2087c149829b06da095c26384b884af09b412b805a84b3087c0f2829b06da0964242821f06da0a6c0f2825900aa11ea12cc22100a2096428e41e5858a079428c42c586da14ac00184b2854b09ec0fa429b8e1a1202143c42d00b50a0610e829308d108560e386a283cb0144243419b8332096a0acc245050d02060cd84ba806f07541108215010207941658159006d096e1d28748843f071c35180c3092e087c27d85210962067c131836d0a4509560c980d6843f12c410f84d900e213ac1b6878f0a45087e10f849709d60db429187910961087e10f86750a49087e10f852109d60a5426384b0843f12f40b084eb06da148c24b84b1058a099c292421584da17620cdc1c7019d01fe1bc819b00e201ec03f42038d56191c10185f500da1e3c1b686d2840715f426784cd03fb062c0fe875a83ff05b42ca4099813207fc006830b048208e4101830b0a95080e2b98579053215b414d81b5080611740de857c83f7087c18d83a1034e0ccc12d845c828b09040454099828a1b0404c82990c76000c35d82550ae105162b8809904fa0f2c35f84030d860e84148821904aa08d435d86bd052e0c6c0fd833304b6107c1014099842a026435f8145047708ec1964145842a0514360829905021aea0a2c215013210a435f4099842a15c410a80990d7605143cb82830d8201ac31d4099842a18ec1688215054a1b0c2f68145001a026411a824d0d79026610a814500d6026436042d1842a15c2152c21508061b0414c8281800618ea10ac215061614ca10ac2150472051414c830b0502100c14dc5730af6000c2a5428184620c2c2ba800d0afa152c126c33304490856120830b0af105160a281ff85020a6c11c82150c8e18f41e782410462191432181ff0c7d085611c8215061615ca10ac299079e0c2c001857a828b17b414c83cf0d8215c431d80030d761ab41e486a504ce1b0a051c38305ee0e72041c269028a028a020c01f01060102106c46d07de0e9410a844883bf0f1c359415382a6077a0c1c2a5041900d632582d10dce060c2ff80350dbe0a741264183830619d437742d1830601f437742cf85060f520c1c183049b0db43764183806a1b7c1d380190c95022e1ea827c806b060c377864b006a17fc04586e704e2051c2168729049a0b1e0c987a8849b0b1c1268586858f022c2c381ad02f21bb406280510dc5060e088858681170f3c37685870532192c001823d0dc500d62c380510c961b8c16384db09ba060c145804d006a111404542c7858e0a640d680c50dd90b1e37383cf00061bb2162c3c90f3d0b0e2a880030b390b06039802281e70ddc079830284b710943ba842104b60eda153c3d1054d0ae60b08124856b0f4433b41c38786056e08481c281af09bc06b40fb816603ea017c15b005d0ac6219829e85230a14154428d82fe1e12139c26f06a60c22104c28307821e1a095c1b5085901a6095825304a2082413d837080cf0d64033806883df0e540f782b0802314a439382d504fe0214008832c84c30b541b8403984de00e212cc24f04af1ddc184424f84de0a8a0f9c4250eea07ca112c19f074208941dd422d84ee05741c6410187060e041628361020108461458398841f06b403541f38422083c12d82a483bf065425f4061852a0a8200ec061003900ce1448032839f09cc21541cd852a0c1a0dec29703e506d63ba8729074a111a048c19f06661ca43ba80910779069e1d083ac83230414378418f8f020f9a082c06d034e0dfc12b410185f60e5a063c271028d024e1378093028d02c60ae8200812b01b40ae875e812710b43ba818e80cb029c335401b8126054c137807103361dfc0da8065037a0de4080801b05460d1c1f6876e80370de4038842d08621ca4203840d0152025409f838f0322006c16e80b10821024e137809302a6066c0e6835900e21dfc0da81bd06f2041414f82a3051a1dbc1f8840d0812097c1c7813f03be0b2416d80c7039d041621684310e52101c206810483f30dcc0fc420184de0504115842b086107e619483b282bf057c3a041d185da1df20d7c2290f19068610e8752830b09fc230824f03a2) (ReplayFast.packedGroup 6 0x46008800b079e0a642e2855d000601542db40118002002c07583cf05320154008802300c60f3c1d080390b6a03a414b831b08da112c39683a88073000408481bb032600f2008c05500020044005c36d001600e404d8700807301c4005808f052a00e4138812880731754213860a8017002c03880390c921bac2fe82670dad00e600580010072012c33780c9007b00f4087404b8072002c0254039801601c407085d08017002c2a6800b007202f40c98262807301c4000860101ae064c01c400b8152002c000854f03461a1401ec05b08dd002e037815706f200043a583d3023606ec0c9818f040a00f408f84550816002c0be835102760b2406f806680970004064804a815301c40548255017b000401c40b98002056a054c15f0bad026e0c0866c811f04cc338407180a6018402a80c30f05012e02d80e4803b007407e4049800202fa01cc11703750006000805501ed00d601a85bc805308a401440358306155a014c2930e4100060278175005200042b54029800200d40ba817702c2023c01485c70c5a18bc319827106d21c7a014c0290d1201ec3484029852a131c34381050bb50006027817900021714000855d00020ddc2cc81a5074a0ee4239843f00f6162c0b587a90a8d000601a811b00aa05840bb80390092156c05e842703020a9c1e88001005101260b081770092153429785eb07be0d74178825104f6154a024c16102ee0e8c0a7809b06ee01240258003083616c2025c3a3052a09bc06f853d02421e341738219043a0d5c19f853e809305840bb83d1036e060c1bb814f04de037c29a81a9024201c42378409025a1d1c09f4033873e00ca01cc03502c205dc01c85970a9e000c2c982b50b2100e601c8271028e10b43ba859706ee153c04d87ae8073182c2e683fb0bed00d60bc8034806f03142d9403582c2013c01a8589006a165c03d855a806b013c0bb814f006e00d401c832d043201242a687910afd012613c82990bee172c00183030bf611bc11c80d10bf100e601b858b02ea05dc01b8535029e161401a8201045e10c420685610b02052409e4037806e0cb410c803900921a8c395805503960d741a8844d0eea04641a8844f08960f142f586570096194a024c29900061cac02a835d0056164201cc177029e00e42e985cd0f2a11bc0ba840d0b8e1cac1ae81e280730a640bb800302ea053c395805506ba186430285df08b2078a01bc0370aae00dc02a8182806f00dc01c8175029e15640248431045e1572024c277081a01241a881d1029218c201cc1ad02ea09dc0a780550072064405c8201054610b4218872905e602a413d868e807300e42e18155052616da01cc379052a03d43a080c50b2100de0ba8177029e06b402a8125006e0de41378547052a049c0a6803906ba178c19785dc806700cc004402980521c8a0d4c52f0e8a14d20c8c0c50d2d057e1fd8628829b0a5420081d1018a186209ac54d0006160a099c1910c5104a614f842d025206d413a86da82531964158864c822b0bfc2f940818d420dac0408381025204ca07cc193022a059a073c3c701cd02ae09a80ab026503a62cb87950b11034e0a0815e8043034c01040bb877e02ea059c14d016603a407c418180f61ba2031c0630b6505be03a816f0111020e13c808282a70b0c2d0408d811a0f8a041c2f3082a054a031c5c100061562020c31b02b100a62d680290a89008e0c0852e803f007c011400184fa18e400040218042003c0318041008a07a40f88082834f069c1148608834f16cc11585a48343089c2d84183800616c20c0c2b30a8905c62a9855b05d615620b4c1bd0992011a0a0c19f0281057e2a881a50b19056614b81a6828306642a7412b8256197c0cc86568257067c0d286f4824b185c2e880030c41046632d87950c9d045e18981be82270a5c0fd40cf834a0832046c08d019d040600b873481df06640cf8658819f069412d40cd8392005c11b8212819306e432481a30ca902ee14580a306c2040410840b98ad208a42b3409185520b3c1564031830200c40424081851605fc3d3406182ee019200cc3a70031004e077801280b701bc05c40498456073a01ec271009100ee1368140806f1ce42a04017806e005c1bb806100b600f41c3821f057e0aec04084d301220f241e384ef09e20d04137822306660a8c216847d084a1dd40f981a902260ba405d8059051e139407e803b0166124c0af84c08123005c01b803d00b6018404084d309ea02441e884ef01ae064c0b081250989024602d8037070e08541e9408187f613bc1e4867b09e9016e02d8061807a00dc035812a80b704ac0308017010213bc10f805b09ca091402881a109d1016e0308037002e0204277803d043e016c061849280b7088402d84e9047e1d4a02dc06d03aa09bc02d84310e3a0ddc12f408180c219cc0954061806e005c030801709e200dc10f863909de09bc095805109d2016c2168775022607040c9816880c313c41c384e503d61aba01ec017095100de10a8037002e13ba01bc12b030600f410f80370102033428d822300c213e4048842d04ea07fc26a4091854609c406440618446071c048842d00c2033c28f40cd807a060c01b801709e2087c0408017019a087414982a1085a024427140cd857e0aec1a0821f002e033419984f507861d62040c4b7043e12bc0668080806f)) (q (ReplayFast.packedGroup 6 0x1c22020c235055100ce1f181a5006500160258041041e12ac0024041808601642d780930081016633a804b80960e1c007804280970c242398789008608bc13982930096185402e8610809700d41c3830908e6010c1bb846f081a08b41ae8789045e01842d740458e4a0544037804a808700d42d4403d807a0db4333403d807a010633180d70332194201ec015070e0e9c01c804c8063169c330804306da1c52015c03d02f5008600a83d4803f0054018401d800e015a007c6510df60a743014007800e0a142af4007805a09f4148808b00560d3c003801d050a0304042800f003d001e05080a5000d007600e8291005a022c1238145050a011200ec02d011608ec0a2829104fa0d2c0158285008201640438021003901660398028805b05fc1468065001e00b2020c4bd03cd00c61b680410b3e11fc2d0805904de016c0c585290aa2166c1ae858d006203cc178856480830db4020823b000601b4034855080db0db4045805880d3168c2cf8295098e163202cc0590b41016e29487270316098202cc02301ba1542020c29902a500ae148835504f9009e1b68023004e0544020802b08321712015c023004e010402383f1081205440378195027206b41bc813b024600ac1ae806280831574041855a804f008c013858b0b1207dc2a64027804e15740c681ad033200e41ea8764804f008c01c8041031a17142e18327012a009c02d8772808301040d985c48083011c1f7844b03ee17040de800d0b69008e01180150a71008e00680690a8e14dc0c680690a8e00fc2a0803900ae14f4020845d0eea0e8439285350a5e067c1dd8331020609740118385022614fc118853b08ce105c231841306ce1ca40d6809104320c6c29b8189030e025c071812300b2085c132806d069206c4177814f029614c2036c0ff01f61102034c5370a5e01a42638293001a14f2034c0690a6a150403682090a8901b61c3800d004501a6297807b0a6d00fe1b6803e803f007c004403f8282035c0e6855a801f003c042403782e60a2c1df803f01460af401b406786360c3c18e82af0671000e03e800280c300540304037806e0ec2022c1ab00ea05bc0438089001e01140a182c08073090401c404b88de1024025405786da18942a185d30087005403540038cfe0db41ed40018006000429380038006004e14c804e8007010c1ed836b02fe000c09b80130765010e13e804300ce01a4095874f035605941d8874b00ae04c2034c70b018a1c3a021c17f0101000e021800280cf1ad400140638156000a030c2d7000501760fc800280b7027c00140298052000a02bc0ed0005014e029800280ab042c001404f86da013a028c0a7014205fc097404f8d9601f400a86cb009b0f5420d404b833a1ae2021c36b0239001600281fc807f001405d4037800a1e8a018c005030900b600284448053001435b4017800a00b2004c005001100461928002800f03c40014001800a05dc000867900c2003c1ad8031015a004c1fe4005809600142468005002a1204002804d003211e2002c0cd001a0054026836d002e0afc15d82b7065600140038305005213dc28484f90a06089c175831b0ed200443b64029800a001c0068015009a071c3938215006e01ac24784ad016212da008c23507b9001e1b68029002d00160e38727042a003400a836d07ba07d41b681c7000a0aec15b800704f6010c008830504961dac3b3803f0e6101361b6804b0a5a071c0fa821504d614ac14a825306ba00542828147085e112c1d584f28097071c1b98252807f0784241403d820e000a01bc36d04ae14aa01ac04f000500ce1d083e4802b0004001400d80aa000e00a800d006a000c0e68203004b0dcc0194015804a00542998035000600fc1bb803704f601b43c88263007a1a9201fc36d004a15ea01bc0350006157c1018295098e00942b6401584fe1c9c0bb8061002a071c2228088806b00942a5403380d20eca012c02506da1914019800d000618dc139829300a218f2019c0250942128c01981d90b9100ce012803306da1912019c00304e20e1c012863700060a640888203052a035c1588193015e00fa012c0030066080c14a84c7006a0db401286a8806b000c0198203052a131c035836d0d5100ce00183f3006601ac35484c705260144363403387e6000c02880250d520b4c3634025809a000c01a810500da1e4413184c30d3a064c0198024806b000c01b804b006a0a4c02b404b8a52012c1b982028097000c14a81cd0cf6131c00685270d3900de00183f304060a5426385e9013a11d2012c4c50b2a10dc01b816d004a059c35480b50d4901261ec874c807f069431a403d8f5a03e2001c03d06da15dc36686410006036a01ec09903ba00e619686a3040e035201bc001021a02ca01ac1150b9100ce02e81008003013c0004029846600fa008c1a70b5206842dd400b8b0a155c03d85928003002c00081c30022002c00080290212074c2ab40298022000400580e7021202fc0dd80550a9a156c2ac854f032615541bc826f005100460058011078602e2008c001017e002c01b80010016039c0d6803300aa0042019c0350b7a1624244848b020a1514074805508e616d43c480b7006616b201ac37700aa00d413783fb0afe160c14981ae806f0f2405c4011806e1702005c049001600441e785890016004414c80550269) (ReplayFast.packedGroup 5 0x1a80250002001c2a6800300f2007c004857f008e1ca421680c70b0a001401340078006007c00680088007008c00380010016007c01f800880030db400f80030002000c004803701ad0036392804508de048c206807902720db4001843b00650026004836d0005002600b800d001200042c54009802e002403f855c801b005c004829d0ab9002600780170046001c0068003001205942c5400f86da005c008803900aa003c0bd40118aba0db400180170b8600bc2b5802100550036016802280030034003802302ba00e41c380210062013c31c82ab0e9600040b182eb03de1d52006c5bf0032155a004c55d003616fa001c55b0b2e007400180390026033c225800d0b6a06f403e85c48007000c01185bd00120072001c5970ab6000c2e085bd003a011c394842d018e171400880ca80070d0c2de801d0006008c004c03f0cea1712001c5bd0b82007400485b90006165a004c07900120054244805f0051005601185c10b7a00ec2168729003a005403b855a802b008c0c98014807709c401d80d90d02000411185b503ae16e200ac7a90ab5001e00a8006806f00540694033802a018a018c0150121007600a85a0802f00542d1400f802a0f5a004c01507b5001600a81aa800300d400480010086100c2d6858f00960c24239843f08de10341bb80050686002400080430806003c166804702e1003e00a800100b2010a002c04b000a003c1848473087e00040218039003a011c332400f8002010c01c86f8800b00240008043080600e438b40038446066c3bb80d88003000c14c800f0001000e00a8009000610d4004400180960a640028009002e0004309843500ad000600b804b0532001400480010062067c0198513001a016a019c015077e014401b82e48063012c14c8005001210d43334017868600540018009802a0124004805d0099002600a805d0092024402582830012005c02980310492082c01e850f0a221be43328711036a0634019877108ba0df41bd806702b100f6141801700a600c42a9804b0b1e05a42d240318532012c020804f0062093401e4053802a001c025801d0c0618440c68113006208d429d4017802a0a0c003823d03da008c025803d0062089419985aa80131bf4024805d002e0024370401780f619a2004c015070a001c30a85170e320a0c0298017001219a4046803103b609a2024c04b000a01241b6804b0e36063437d4049802a012402ec36d002a012c01c800507ae1c6c0cb86fa80b3001c011400f80f2012c0218005001e199c07780df098e1c6c149805d0e25007600a80390039012e00a859b002a19741b6801500d6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12925 : (runProg 5 (evenMask 217) (s12925,get4 s12925 0) p12925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h63 h64 h78 h80 h87 h90 h94 h106 h110 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u78 Z504 78) 90) 106)
  have u14 := (R u78 Z671 78)
  have u77 := (R (R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z723 u74 74) 78) u80 80) u94 94) u110 110)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u73 := (R u109 (R u78 (R u77 Z651 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s12925 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z1965 u6 6),Z3545,Z5000⟩,⟨(R Z590 u16 16),(R u107 Z2273 107),(R Z4012 u8 8),(R Z5323 u22 22)⟩,⟨Z1219,Z2672,Z4574,(R Z5744 u93 93)⟩,⟨Z1456,(R u107 Z3028 107),(R Z4840 u8 8),Z1456⟩⟩,⟨⟨(R u65 Z117 65),Z2054,Z3672,Z5048⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z4194 u22 22) u79 79),(R Z5452 u22 22)⟩,⟨Z1247,Z2769,Z4656,(R (R Z6775 u16 16) u80 80)⟩,⟨Z1584,(R u63 (R u45 Z3108 45) 63),(R Z4865 u8 8),Z1584⟩⟩,⟨⟨Z188,Z2092,Z3820,(R (R Z5217 u22 22) u79 79)⟩,⟨Z992,(R u113 Z2517 113),(R Z4272 u93 93),(R Z5478 u22 22)⟩,⟨Z1391,(R Z2834 u127 127),(R Z4746 u8 8),(R (R Z7337 u16 16) u80 80)⟩,⟨(R (R Z1675 u80 80) u94 94),Z3302,(R Z4898 u8 8),(R (R Z1675 u80 80) u94 94)⟩⟩,⟨⟨(R u70 Z380 70),(R u107 Z2229 107),Z3875,(R Z5278 u79 79)⟩,⟨Z1041,(R u113 Z2602 113),(R Z4514 u93 93),Z5678⟩,⟨(R u90 Z1440 90),Z2973,(R Z4787 u8 8),Z7429⟩,⟨Z1853,Z3326,Z4947,Z1853⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R u70 Z1988 70),Z3575,(R Z5008 u93 93)⟩,⟨(R (R Z614 u74 74) u80 80),(R u107 Z2277 107),(R Z4038 u8 8),Z5358⟩,⟨(R u87 Z1229 87),Z2678,Z4584,Z5758⟩,⟨(R Z1490 u13 13),(R Z3073 u64 64),(R Z4846 u8 8),(R Z1490 u13 13)⟩⟩,⟨⟨Z161,Z2063,Z3686,Z5054⟩,⟨(R Z906 u22 22),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R Z4212 u79 79) u93 93),(R (R Z5461 u22 22) u93 93)⟩,⟨(R (R Z1306 u73 73) u93 93),Z2780,Z4696,Z6788⟩,⟨(R u87 Z1603 87),(R Z3179 u64 64),(R Z4871 u8 8),(R u87 Z1603 87)⟩⟩,⟨⟨Z193,Z2098,Z3848,(R Z5253 u79 79)⟩,⟨Z999,(R u49 Z2524 49),(R Z4332 u22 22),(R Z5492 u22 22)⟩,⟨Z1408,(R Z2866 u64 64),(R (R Z4768 u8 8) u79 79),(R (R Z7358 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3306,(R (R Z4922 u22 22) u79 79),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3880,(R Z5283 u79 79)⟩,⟨(R (R Z1093 u69 69) u93 93),Z2642,(R Z4524 u93 93),Z5699⟩,⟨Z1444,(R u106 Z2984 106),(R Z4795 u8 8),Z7833⟩,⟨Z1870,Z3434,(R (R Z4955 u22 22) u93 93),Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2021 u47 47),Z3601,Z5021⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R u45 Z2309 45),(R Z4064 u22 22),(R Z5368 u93 93)⟩,⟨(R u87 Z1234 87),(R u49 Z2694 49),Z4607,Z5792⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z3078 u64 64),(R (R Z4851 u8 8) u93 93),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩⟩,⟨⟨Z175,Z2080,Z3760,(R Z5199 u79 79)⟩,⟨(R Z959 u23 23),(R u113 Z2506 113),(R Z4228 u79 79),(R Z5466 u22 22)⟩,⟨(R (R u90 Z1355 90) u94 94),Z2787,(R Z4735 u8 8),(R Z6873 u64 64)⟩,⟨(R Z1647 u64 64),(R (R (R Z3208 u94 94) u110 110) u125 125),(R Z4878 u8 8),(R Z1647 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R u106 (R (R Z2204 u74 74) u105 105) 106) u110 110),Z3860,(R (R Z5259 u79 79) u93 93)⟩,⟨Z1008,(R u113 Z2554 113),(R Z4470 u93 93),(R Z5504 u22 22)⟩,⟨Z1419,Z2883,(R (R Z4774 u8 8) u79 79),(R (R Z7383 u16 16) u80 80)⟩,⟨(R u106 Z1775 106),Z3310,(R Z4932 u79 79),(R u106 Z1775 106)⟩⟩,⟨⟨(R u43 Z531 43),(R u43 Z2249 43),Z3884,(R Z5310 u79 79)⟩,⟨(R Z1143 u94 94),Z2648,(R Z4540 u93 93),Z5705⟩,⟨Z1448,(R u90 Z2990 90),(R (R Z4804 u8 8) u22 22),Z1448⟩,⟨Z1881,Z3463,(R Z4961 u22 22),Z1881⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2049,Z3620,Z5032⟩,⟨(R u49 (R u1 Z840 1) 49),Z2435,Z4102,Z5410⟩,⟨Z1238,Z2734,Z4632,Z5812⟩,⟨(R u63 Z1576 63),Z3101,(R (R Z4857 u8 8) u93 93),(R u63 Z1576 63)⟩⟩,⟨⟨Z181,Z2086,Z3764,(R (R Z5212 u22 22) u79 79)⟩,⟨(R u87 Z981 87),(R u113 Z2511 113),(R Z4244 u79 79),(R Z5471 u22 22)⟩,⟨Z1360,(R Z2810 u23 23),(R Z4741 u8 8),(R (R Z7301 u16 16) u80 80)⟩,⟨Z1669,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z4886 u8 8),Z1669⟩⟩,⟨⟨Z300,(R u43 Z2214 43),Z3866,(R (R Z5265 u79 79) u93 93)⟩,⟨Z1035,(R u49 Z2576 49),Z4488,(R Z5659 u93 93)⟩,⟨Z1430,(R u49 Z2902 49),(R (R Z4780 u8 8) u79 79),(R (R (R Z7396 u16 16) u64 64) u80 80)⟩,⟨(R u107 Z1819 107),(R Z3314 u127 127),(R Z4937 u22 22),(R u107 Z1819 107)⟩⟩,⟨⟨Z565,(R u107 (R u106 Z2269 106) 107),(R (R Z3984 u8 8) u79 79),(R Z5318 u22 22)⟩,⟨(R u87 Z1195 87),Z2661,Z4560,(R Z5721 u93 93)⟩,⟨(R u90 Z1452 90),(R u43 Z3009 43),(R (R Z4809 u8 8) u22 22),(R u90 Z1452 90)⟩,⟨Z1888,Z3498,Z4993,Z1888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1967 u6 6),Z3546,(R Z5003 u93 93)⟩,⟨Z599,(R u107 Z2274 107),(R Z4016 u8 8),(R Z5324 u22 22)⟩,⟨(R (R Z1223 u22 22) u23 23),Z2673,Z4576,(R Z5745 u93 93)⟩,⟨Z1458,(R u107 Z3033 107),(R Z4841 u8 8),Z1458⟩⟩,⟨⟨(R u65 Z118 65),Z2057,Z3677,Z5049⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z4196 u22 22) u79 79),(R (R Z5454 u22 22) u93 93)⟩,⟨Z1254,Z2771,Z4664,(R (R (R Z6778 u16 16) u64 64) u80 80)⟩,⟨(R u63 Z1585 63),(R u45 Z3115 45),(R Z4866 u8 8),(R u63 Z1585 63)⟩⟩,⟨⟨Z189,Z2093,Z3829,(R (R Z5218 u22 22) u79 79)⟩,⟨Z993,(R u113 Z2518 113),(R (R Z4326 u22 22) u93 93),(R Z5479 u22 22)⟩,⟨Z1393,Z2840,(R Z4747 u8 8),(R (R (R Z7342 u16 16) u64 64) u80 80)⟩,⟨(R (R Z1677 u80 80) u94 94),Z3303,(R Z4899 u8 8),(R (R Z1677 u80 80) u94 94)⟩⟩,⟨⟨(R u70 Z392 70),(R u107 Z2230 107),Z3877,(R Z5280 u79 79)⟩,⟨Z1042,(R u113 Z2616 113),(R Z4516 u93 93),Z5683⟩,⟨(R u90 Z1441 90),(R u90 Z2979 90),(R (R Z4788 u8 8) u93 93),Z7507⟩,⟨Z1858,Z3337,Z4948,Z1858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1996,Z3578,(R Z5009 u93 93)⟩,⟨(R Z616 u80 80),(R u107 Z2278 107),(R Z4040 u8 8),Z5359⟩,⟨(R u87 Z1231 87),Z2679,Z4592,Z5764⟩,⟨(R Z1492 u13 13),(R Z3074 u64 64),(R Z4847 u8 8),(R Z1492 u13 13)⟩⟩,⟨⟨Z172,Z2066,Z3719,(R (R Z5193 u22 22) u79 79)⟩,⟨(R u90 Z920 90),(R (R (R Z2484 u80 80) u110 110) u111 111),(R Z4218 u79 79),(R (R Z5462 u22 22) u93 93)⟩,⟨(R u90 Z1342 90),Z2781,Z4700,Z6794⟩,⟨(R (R (R Z1621 u79 79) u93 93) u127 127),(R Z3181 u64 64),(R Z4872 u8 8),(R (R (R Z1621 u79 79) u93 93) u127 127)⟩⟩,⟨⟨(R u1 Z206 1),Z2101,Z3854,(R Z5254 u79 79)⟩,⟨Z1001,(R u49 Z2525 49),(R Z4336 u22 22),(R Z5499 u22 22)⟩,⟨Z1410,Z2874,(R (R (R Z4769 u8 8) u22 22) u79 79),(R (R (R Z7361 u16 16) u64 64) u80 80)⟩,⟨Z1731,Z3307,(R Z4925 u79 79),Z1731⟩⟩,⟨⟨Z512,Z2242,Z3881,(R Z5303 u79 79)⟩,⟨(R u70 Z1131 70),Z2645,(R Z4528 u93 93),Z5700⟩,⟨Z1445,(R u90 Z2985 90),(R Z4797 u8 8),(R Z7836 u64 64)⟩,⟨Z1875,Z3437,(R Z4956 u22 22),Z1875⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2043 u101 101) u111 111),Z3614,Z5026⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R u45 Z2331 45),(R Z4080 u93 93),(R Z5369 u93 93)⟩,⟨(R u87 Z1235 87),(R u113 Z2708 113),Z4610,Z5793⟩,⟨Z1572,Z3097,(R (R Z4854 u8 8) u93 93),Z1572⟩⟩,⟨⟨Z176,Z2082,Z3761,(R Z5203 u79 79)⟩,⟨(R u87 Z967 87),(R u113 Z2507 113),(R Z4236 u79 79),(R Z5468 u22 22)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R u63 Z2795 63),(R (R Z4736 u8 8) u22 22),(R (R (R Z7067 u16 16) u64 64) u80 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z3209 u94 94) u110 110) u125 125),(R Z4879 u8 8),(R (R Z1648 u16 16) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R u106 (R (R Z2206 u74 74) u105 105) 106) u110 110),Z3861,(R (R Z5260 u79 79) u93 93)⟩,⟨Z1023,(R u113 Z2555 113),(R Z4472 u93 93),(R Z5506 u22 22)⟩,⟨Z1420,Z2884,(R (R Z4775 u8 8) u79 79),(R (R (R Z7387 u16 16) u64 64) u80 80)⟩,⟨Z1780,(R Z3311 u127 127),(R Z4933 u79 79),Z1780⟩⟩,⟨⟨(R u107 Z547 107),(R u43 Z2250 43),Z3885,(R Z5315 u22 22)⟩,⟨(R u87 Z1176 87),Z2650,(R Z4544 u93 93),(R Z5712 u93 93)⟩,⟨Z1449,(R u106 (R u90 Z2991 90) 106),(R (R Z4805 u8 8) u22 22),Z1449⟩,⟨Z1884,Z3465,(R Z4963 u22 22),Z1884⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2050,Z3652,Z5034⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z2456 u47 47) u64 64),Z4104,Z5413⟩,⟨Z1242,Z2748,Z4636,Z5814⟩,⟨Z1578,Z3102,(R Z4859 u8 8),Z1578⟩⟩,⟨⟨Z184,Z2089,Z3767,(R (R Z5213 u22 22) u79 79)⟩,⟨Z986,(R u113 Z2513 113),(R Z4248 u79 79),(R Z5473 u22 22)⟩,⟨Z1383,(R u87 Z2817 87),(R Z4742 u8 8),(R (R (R Z7319 u16 16) u64 64) u80 80)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z4894 u8 8),(R (R Z1672 u80 80) u94 94)⟩⟩,⟨⟨(R u87 Z332 87),(R u43 Z2222 43),Z3868,(R (R Z5266 u79 79) u93 93)⟩,⟨Z1036,(R u49 Z2578 49),Z4498,(R Z5660 u93 93)⟩,⟨Z1431,(R u113 Z2928 113),(R (R Z4781 u8 8) u79 79),Z7399⟩,⟨(R u107 Z1828 107),(R Z3315 u127 127),(R Z4941 u93 93),(R u107 Z1828 107)⟩⟩,⟨⟨Z567,(R u107 (R u106 Z2270 106) 107),(R (R Z3992 u8 8) u22 22),(R Z5319 u22 22)⟩,⟨(R u87 Z1197 87),Z2665,Z4564,(R Z5722 u93 93)⟩,⟨(R u90 Z1453 90),(R u63 (R u43 Z3011 43) 63),(R (R Z4810 u8 8) u22 22),(R u90 Z1453 90)⟩,⟨(R u45 Z1892 45),Z3500,Z4994,(R u45 Z1892 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1969 u6 6),Z3555,(R Z5004 u93 93)⟩,⟨(R (R Z612 u74 74) u80 80),(R u107 Z2275 107),(R Z4020 u8 8),(R Z5325 u22 22)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z2675,Z4580,(R Z5748 u93 93)⟩,⟨Z1464,(R u107 Z3035 107),(R Z4844 u8 8),Z1464⟩⟩,⟨⟨Z139,Z2060,Z3680,Z5051⟩,⟨(R u113 (R u65 Z875 65) 113),Z2478,(R Z4206 u79 79),(R (R Z5455 u22 22) u93 93)⟩,⟨(R Z1279 u26 26),Z2775,Z4668,Z6779⟩,⟨(R u63 Z1588 63),(R u63 (R u45 Z3121 45) 63),(R Z4868 u8 8),(R u63 Z1588 63)⟩⟩,⟨⟨Z190,Z2094,Z3830,(R (R Z5219 u22 22) u79 79)⟩,⟨Z995,(R u113 Z2521 113),(R (R Z4328 u22 22) u93 93),(R Z5483 u22 22)⟩,⟨Z1395,Z2847,(R Z4748 u8 8),(R (R Z7354 u16 16) u80 80)⟩,⟨Z1678,Z3304,(R Z4901 u8 8),Z1678⟩⟩,⟨⟨(R Z404 u80 80),(R u107 Z2239 107),Z3878,(R Z5281 u79 79)⟩,⟨(R (R Z1065 u22 22) u23 23),(R u113 Z2617 113),(R Z4520 u93 93),Z5685⟩,⟨(R u90 Z1442 90),(R u106 (R u90 Z2982 90) 106),(R Z4789 u8 8),(R (R Z7775 u64 64) u94 94)⟩,⟨Z1859,Z3418,Z4950,Z1859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2017 u47 47),Z3589,(R Z5010 u93 93)⟩,⟨(R (R Z617 u74 74) u80 80),(R u45 Z2298 45),(R Z4044 u8 8),Z5361⟩,⟨(R u87 Z1232 87),Z2680,Z4604,Z5779⟩,⟨Z1523,(R Z3075 u64 64),(R (R Z4849 u8 8) u93 93),Z1523⟩⟩,⟨⟨Z173,Z2076,Z3758,(R Z5196 u79 79)⟩,⟨Z932,(R (R (R Z2485 u80 80) u110 110) u111 111),(R Z4220 u79 79),(R Z5464 u22 22)⟩,⟨(R u90 Z1348 90),Z2784,Z4724,Z6801⟩,⟨Z1625,(R Z3182 u64 64),(R Z4873 u8 8),Z1625⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R u106 (R Z2202 u105 105) 106) u110 110),Z3858,(R Z5255 u79 79)⟩,⟨Z1002,(R u113 Z2549 113),(R Z4362 u22 22),(R Z5500 u22 22)⟩,⟨Z1411,Z2877,(R (R Z4772 u8 8) u79 79),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94)⟩,⟨(R u106 Z1768 106),Z3308,(R (R Z4926 u79 79) u93 93),(R u106 Z1768 106)⟩⟩,⟨⟨(R u43 Z519 43),(R u43 Z2247 43),Z3882,(R Z5304 u79 79)⟩,⟨(R u70 Z1137 70),Z2646,(R Z4534 u93 93),Z5702⟩,⟨Z1446,(R u106 (R u90 Z2988 90) 106),(R (R (R Z4802 u8 8) u22 22) u93 93),(R Z7845 u64 64)⟩,⟨Z1876,Z3460,(R Z4957 u22 22),Z1876⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2044 u101 101) u111 111),Z3616,Z5027⟩,⟨(R (R Z749 u16 16) u47 47),(R u45 Z2332 45),Z4092,(R Z5371 u93 93)⟩,⟨(R u87 Z1236 87),(R u113 Z2714 113),Z4612,Z5799⟩,⟨Z1573,Z3098,(R (R Z4855 u8 8) u93 93),Z1573⟩⟩,⟨⟨Z178,Z2084,Z3762,(R (R Z5210 u22 22) u79 79)⟩,⟨Z970,(R u113 Z2508 113),(R Z4238 u79 79),(R Z5469 u22 22)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R u63 Z2801 63),(R Z4739 u8 8),(R (R (R Z7182 u16 16) u74 74) u80 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z3210 u94 94) u110 110),(R Z4880 u8 8),(R (R Z1650 u16 16) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R u43 Z2212 43),Z3863,(R (R Z5263 u79 79) u93 93)⟩,⟨Z1029,(R u113 Z2556 113),Z4484,(R Z5654 u93 93)⟩,⟨Z1422,Z2886,(R (R Z4776 u8 8) u79 79),(R (R (R Z7391 u16 16) u64 64) u80 80)⟩,⟨(R u43 Z1789 43),(R Z3312 u127 127),(R Z4934 u79 79),(R u43 Z1789 43)⟩⟩,⟨⟨(R u107 Z548 107),(R u43 Z2251 43),Z3886,(R (R Z5316 u22 22) u93 93)⟩,⟨(R u87 Z1182 87),Z2651,(R Z4548 u93 93),(R Z5713 u93 93)⟩,⟨(R u90 Z1450 90),(R u106 (R u90 Z2992 90) 106),(R (R Z4806 u8 8) u22 22),(R u90 Z1450 90)⟩,⟨Z1885,Z3467,(R Z4964 u22 22),Z1885⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2051,Z3654,Z5038⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z2457 u16 16) u47 47),Z4108,(R (R Z5443 u22 22) u93 93)⟩,⟨Z1245,Z2751,Z4640,(R (R (R Z6289 u16 16) u64 64) u80 80)⟩,⟨(R u63 Z1579 63),Z3103,(R Z4860 u8 8),(R u63 Z1579 63)⟩⟩,⟨⟨Z185,Z2090,Z3794,(R (R Z5214 u22 22) u79 79)⟩,⟨Z989,(R u113 Z2515 113),(R Z4254 u22 22),(R Z5474 u22 22)⟩,⟨Z1384,(R u87 Z2820 87),(R Z4743 u8 8),(R (R (R Z7331 u16 16) u64 64) u80 80)⟩,⟨(R Z1673 u94 94),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z4895 u8 8),(R Z1673 u94 94)⟩⟩,⟨⟨(R u87 Z336 87),(R u43 Z2224 43),Z3873,(R Z5268 u79 79)⟩,⟨Z1037,(R u49 Z2579 49),Z4500,(R Z5661 u93 93)⟩,⟨Z1432,Z2946,(R (R Z4782 u8 8) u79 79),Z7406⟩,⟨Z1837,Z3316,Z4943,Z1837⟩⟩,⟨⟨Z579,(R u107 (R u106 Z2271 106) 107),(R (R Z4008 u8 8) u93 93),(R Z5320 u22 22)⟩,⟨(R u87 Z1199 87),Z2667,Z4570,(R Z5723 u93 93)⟩,⟨(R u90 Z1454 90),(R u63 (R u43 Z3016 43) 63),(R (R Z4811 u8 8) u22 22),(R u90 Z1454 90)⟩,⟨Z1943,Z3501,Z4997,Z1943⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u70 Z1982 70),Z3572,(R Z5007 u93 93)⟩,⟨(R (R Z613 u74 74) u80 80),(R u107 Z2276 107),(R Z4032 u8 8),(R Z5352 u93 93)⟩,⟨(R u87 Z1228 87),Z2676,Z4582,Z5756⟩,⟨(R Z1489 u13 13),Z3052,(R Z4845 u8 8),(R Z1489 u13 13)⟩⟩,⟨⟨Z141,Z2061,Z3684,Z5052⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2482 u110 110) u111 111),(R Z4208 u79 79),(R (R Z5459 u22 22) u93 93)⟩,⟨(R u90 Z1284 90),Z2778,Z4694,Z6781⟩,⟨(R u63 Z1591 63),Z3158,(R Z4869 u8 8),(R u63 Z1591 63)⟩⟩,⟨⟨Z192,Z2095,Z3843,(R (R Z5220 u22 22) u79 79)⟩,⟨Z996,(R u49 Z2523 49),(R Z4330 u22 22),(R Z5485 u22 22)⟩,⟨Z1407,Z2859,(R Z4749 u8 8),(R (R Z7356 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3305,(R Z4921 u79 79),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u1 Z414 1),(R u107 Z2240 107),Z3879,(R Z5282 u79 79)⟩,⟨(R u87 Z1072 87),Z2628,(R Z4522 u93 93),Z5698⟩,⟨(R u90 Z1443 90),Z2983,(R Z4791 u8 8),(R Z7822 u64 64)⟩,⟨Z1862,Z3432,(R Z4954 u22 22),Z1862⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2020 u47 47),Z3591,Z5016⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R u45 Z2300 45),(R Z4056 u79 79),(R Z5364 u93 93)⟩,⟨(R u87 Z1233 87),(R u49 Z2682 49),Z4605,Z5783⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z3077 u64 64),(R (R Z4850 u8 8) u93 93),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩⟩,⟨⟨Z174,Z2077,Z3759,(R (R Z5197 u79 79) u93 93)⟩,⟨Z936,(R u49 Z2505 49),(R Z4224 u79 79),(R Z5465 u22 22)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),Z2786,(R (R Z4734 u8 8) u79 79),Z6824⟩,⟨Z1636,(R (R (R Z3207 u94 94) u110 110) u125 125),(R Z4874 u8 8),Z1636⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R u106 (R (R Z2203 u74 74) u105 105) 106) u110 110),Z3859,(R Z5256 u79 79)⟩,⟨Z1005,(R u113 Z2553 113),(R Z4364 u22 22),(R Z5501 u22 22)⟩,⟨Z1413,Z2880,(R (R (R Z4773 u8 8) u79 79) u93 93),(R (R (R Z7376 u16 16) u64 64) u80 80)⟩,⟨(R u106 Z1772 106),Z3309,(R Z4928 u79 79),(R u106 Z1772 106)⟩⟩,⟨⟨(R u43 Z522 43),(R u43 Z2248 43),Z3883,(R Z5305 u79 79)⟩,⟨(R u70 Z1140 70),Z2647,(R Z4536 u93 93),Z5703⟩,⟨Z1447,(R u106 Z2989 106),(R (R Z4803 u8 8) u22 22),Z1447⟩,⟨Z1880,Z3462,(R Z4958 u22 22),Z1880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2048 u101 101) u111 111),Z3619,Z5031⟩,⟨(R (R Z750 u13 13) u47 47),(R u45 Z2337 45),Z4096,Z5393⟩,⟨(R u87 Z1237 87),(R u113 Z2720 113),Z4614,Z5811⟩,⟨Z1575,Z3100,(R (R Z4856 u8 8) u93 93),Z1575⟩⟩,⟨⟨Z179,Z2085,Z3763,(R (R (R Z5211 u22 22) u79 79) u93 93)⟩,⟨(R u87 Z979 87),(R u113 Z2509 113),(R Z4240 u79 79),(R Z5470 u22 22)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R u63 Z2804 63),(R (R Z4740 u8 8) u93 93),(R (R (R Z7184 u16 16) u74 74) u80 80)⟩,⟨Z1658,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z4881 u8 8),Z1658⟩⟩,⟨⟨(R u70 (R Z296 u69 69) 70),(R u43 Z2213 43),Z3864,(R (R Z5264 u79 79) u93 93)⟩,⟨Z1032,(R u113 Z2558 113),Z4486,(R Z5658 u93 93)⟩,⟨Z1423,Z2891,(R (R Z4779 u8 8) u79 79),(R (R (R Z7394 u16 16) u64 64) u80 80)⟩,⟨(R u107 Z1815 107),(R Z3313 u127 127),(R Z4935 u79 79),(R u107 Z1815 107)⟩⟩,⟨⟨(R u107 Z558 107),(R u43 Z2252 43),(R Z3930 u93 93),(R Z5317 u22 22)⟩,⟨(R u87 Z1183 87),Z2659,Z4556,(R Z5720 u93 93)⟩,⟨(R u90 Z1451 90),(R u63 (R u43 Z3005 43) 63),(R (R Z4808 u8 8) u22 22),(R u90 Z1451 90)⟩,⟨Z1887,Z3489,(R Z4991 u93 93),Z1887⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2052,Z3671,Z5047⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4116,(R Z5449 u22 22)⟩,⟨Z1246,Z2762,Z4644,(R (R Z6773 u16 16) u80 80)⟩,⟨(R u63 Z1582 63),Z3104,(R Z4863 u8 8),(R u63 Z1582 63)⟩⟩,⟨⟨Z186,Z2091,Z3795,(R (R Z5215 u22 22) u79 79)⟩,⟨Z990,(R u113 Z2516 113),(R Z4256 u22 22),(R Z5477 u22 22)⟩,⟨Z1385,(R u87 Z2823 87),(R Z4744 u8 8),(R (R Z7333 u16 16) u80 80)⟩,⟨(R (R Z1674 u80 80) u94 94),Z3301,(R Z4896 u8 8),(R (R Z1674 u80 80) u94 94)⟩⟩,⟨⟨(R u87 Z345 87),(R (R u43 Z2225 43) u47 47),Z3874,(R Z5273 u79 79)⟩,⟨Z1040,(R u49 Z2588 49),Z4506,Z5668⟩,⟨Z1433,(R (R Z2971 u26 26) u42 42),(R (R Z4784 u8 8) u22 22),Z7426⟩,⟨Z1843,Z3322,Z4944,Z1843⟩⟩,⟨⟨(R Z588 u16 16),(R u107 (R u106 Z2272 106) 107),(R Z4010 u8 8),(R Z5322 u22 22)⟩,⟨Z1201,Z2671,Z4572,(R Z5743 u93 93)⟩,⟨(R u90 Z1455 90),(R u63 (R u43 Z3018 43) 63),(R (R Z4838 u8 8) u93 93),(R u90 Z1455 90)⟩,⟨Z1964,Z3519,Z4998,Z1964⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12925 ok12925)

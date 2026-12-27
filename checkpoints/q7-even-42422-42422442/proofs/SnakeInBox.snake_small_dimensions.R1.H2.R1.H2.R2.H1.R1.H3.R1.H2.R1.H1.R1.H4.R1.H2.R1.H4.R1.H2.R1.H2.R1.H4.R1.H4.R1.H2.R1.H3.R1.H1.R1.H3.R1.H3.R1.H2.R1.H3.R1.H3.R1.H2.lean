import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s40611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 828755800662409258) (lf 57349)) (node (lf 7969822190145161576584) (lf 13087801408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197695649) (lf 7084369466302363254814) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820749) (lf 122606955511850) (lf 6241820749) (lf 6241820749))) (node (node (lf 13745036271621) (lf 3506487) (lf 1153014974101405732) (lf 13745036271621)) (node (lf 1324087979878400006) (lf 1008918479804039244) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 7969930299079227113608) (lf 116562057658446) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564517) (lf 7674476113383164837896) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204103) (lf 3309923) (lf 1153049059365027882) (lf 17043571204103)) (node (lf 11879637135) (lf 9371864802941729341456) (lf 11879637135) (lf 11879637135)) (node (lf 8191291231262545068174) (lf 7822338327135587500096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1067481769849749676) (lf 882793497290637324) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 837753098071392280) (lf 1153052360450097232) (lf 10134659219)) (node (lf 828762948696850582) (lf 900806791724777500) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 581655) (lf 122605076463630) (lf 581655) (lf 581655)) (node (lf 8523833459) (lf 747685508603494414) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1597575) (lf 3277077) (lf 140749300826160) (lf 1597575)) (node (lf 1302559) (lf 918841537910636588) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 7822284265248361283614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 1004403883784994864) (lf 2089183) (lf 2089183))) (node (node (lf 900799099506311300) (lf 3178821) (lf 140748494716964) (lf 900799099506311300)) (node (lf 12550774955) (lf 7600743184681767469072) (lf 12550774955) (lf 12550774955)) (node (lf 8634004080183119200394) (lf 9371864818334892130348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 3277173) (lf 8707746005082144538672) (lf 10671480967)) (node (lf 3288702993) (lf 7600770210677578252312) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 8265069198701746569292) (lf 5436448841) (lf 5436448841)) (node (lf 7449976881) (lf 9002749775282748817420) (lf 7449976881) (lf 7449976881))) (node (node (lf 117108257235091) (lf 107214866432028) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532897432) (lf 954857684640038940) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023575) (lf 140752454844436) (lf 2023575) (lf 2023575)) (node (lf 17249034477) (lf 1153049057485979662) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 17181179966) (lf 4630683653)) (node (lf 106113677910161) (lf 1144021519950659638) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172895966150788) (lf 123156845821996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 882806687604965432) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 11476787339) (lf 3391821) (lf 7674674288259443916838) (lf 11476787339)) (node (lf 7315234859) (lf 9371657637358869921808) (lf 7315234859) (lf 7315234859)) (node (lf 130305886871749) (lf 9371810780636921724982) (lf 130305886871749) (lf 130305886871749)) (node (lf 860261) (lf 882780298319216648) (lf 860261) (lf 860261))) (node (node (lf 10035389073414974177288) (lf 3408255) (lf 140749434241074) (lf 10035389073414974177288)) (node (lf 16308953267) (lf 7822194189957278826520) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 936823495659749384) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662515) (lf 1153014972490792972) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 13087522846) (lf 10268893319) (lf 10268893319)) (node (lf 137451504222362) (lf 1008911876090232860) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101272265) (lf 130856850292846) (lf 15101272265) (lf 15101272265)) (node (lf 14093884494345342271550) (lf 1153014973027663892) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 1099009161700474990) (lf 4764803079)) (node (lf 417827) (lf 900827140743299136) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 139650460008506) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 1062972121565462608) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3424599) (lf 9002803834970951778346) (lf 95117487743115)) (node (lf 95119232770189) (lf 9371765723749927010320) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 7822320309438543102010) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 8781713103371979554824) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773261) (lf 878307490117713936) (lf 1044949469739221054) (lf 97317584773261)) (node (lf 134152768077988) (lf 7527136356769936703512) (lf 134152768077988) (lf 134152768077988)) (node (lf 51132995510293) (lf 1004400582834143244) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800631) (lf 1153022669072302092) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 1008913529518686238) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 94568603549726) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 140752454975524) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 792723705108496420) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3162383) (lf 1044928582776586282) (lf 155655)) (node (lf 1946378259) (lf 13825761358) (lf 1946378259) (lf 1946378259)) (node (lf 140750441873568) (lf 7822239229252087496734) (lf 140750441873568) (lf 140750441873568)) (node (lf 15101305037) (lf 1004417077522071594) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205143286557491204) (lf 3391803) (lf 7674638258362913259556) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 1008922875703066708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560262142083443753096) (lf 139652204838996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241477) (lf 7674512142180183867400) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593089371192508422) (lf 3309933) (lf 1153019372953288752) (lf 9961593089371192508422)) (node (lf 16040419495) (lf 819738698689249304) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 8265069192104676802624) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 1071944681640542220) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 918823944382414872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685179542) (lf 12482723868) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827033) (lf 1062972117136277518) (lf 1827033) (lf 1827033)) (node (lf 8255266875) (lf 882793497424855054) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1335443) (lf 3424537) (lf 1071954578587369522) (lf 1335443)) (node (lf 10551960982613777399822) (lf 1144021519279570988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 7822347315643144585246) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 950373882396278832) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3293509) (lf 1153035864822644772) (lf 1138699)) (node (lf 12550758539) (lf 819734300642738192) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 7084387493895012302902) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 6789167505832317108232) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 3408249) (lf 8781587024572645507120) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 100065759117336) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 9371954909019137376334) (lf 5436448785) (lf 5436448785)) (node (lf 7315726417) (lf 8707610877302113878028) (lf 7315726417) (lf 7315726417))) (node (node (lf 14295408773) (lf 112161125400604) (lf 14295408773) (lf 14295408773)) (node (lf 8254906427) (lf 900819985864507420) (lf 8254906427) (lf 8254906427)) (node (lf 5973385289) (lf 122606956314666) (lf 5973385289) (lf 5973385289)) (node (lf 17248919773) (lf 792721505279934484) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 1071964474192019524) (lf 11074084997)) (node (lf 123705863905425) (lf 900822190994817082) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899528711) (lf 109963377180726) (lf 4899528711) (lf 4899528711)) (node (lf 827427) (lf 116012436029502) (lf 827427) (lf 827427))) (node (node (lf 7453250302387237781643) (lf 3539277) (lf 8560172046994641551398) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 105562780467216) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 9371864823832450269238) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 1071931485487349768) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79724190736521) (lf 3539327) (lf 1153055656971763762) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 7379517368183718068248) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8265082710607389065360) (lf 1071979315988381704) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852679253) (lf 7231916387398939181068) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546503) (lf 819744752982736926) (lf 10671546503) (lf 10671546503)) (node (lf 4362559517) (lf 954873077803057180) (lf 4362559517) (lf 4362559517)) (node (lf 1007709) (lf 950352990869733412) (lf 1007709) (lf 1007709)) (node (lf 9445881521099734106334) (lf 1153018271562596372) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 6494001601647080685604) (lf 9597689991)) (node (lf 1466531) (lf 954868679756505152) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 116561118134336) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 1062977070374420584) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 3539291) (lf 828755794085740586) (lf 112709673787525)) (node (lf 130304007577765) (lf 7600896307069098344464) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028331806735) (lf 7822338323837052616762) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 720657313635139596) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817673) (lf 1008913528579162128) (lf 140753326932030) (lf 114909770817673)) (node (lf 1499191) (lf 7600959361861928157208) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1004410478438940684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 8707745985290935238668) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954912905) (lf 11543273516) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705567) (lf 109961766567966) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 122606687076390) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 936838893184614436) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 801737501433020464) (lf 1106053)) (node (lf 10671579283) (lf 15033720928) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 7379535385880762466334) (lf 581699) (lf 581699)) (node (lf 1810637) (lf 1062972119015325738) (lf 1810637) (lf 1810637))) (node (node (lf 110510650499207) (lf 3244351) (lf 1153018272636338212) (lf 110510650499207)) (node (lf 127005875298439) (lf 1144037463741677664) (lf 127005875298439) (lf 127005875298439)) (node (lf 5167996939) (lf 8264961094718503436332) (lf 5167996939) (lf 5167996939)) (node (lf 15906676901) (lf 828750301493657608) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 3375473) (lf 8560118009296671146032) (lf 87420906365063)) (node (lf 130853696258214) (lf 954846689523630104) (lf 130853696258214) (lf 130853696258214)) (node (lf 44535523155985) (lf 9371954901322555981888) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943823) (lf 6493992581253686394892) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496389) (lf 1144021517937393688) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543159) (lf 13825064988) (lf 4362543159) (lf 4362543159)) (node (lf 1728711) (lf 950352989795991572) (lf 1728711) (lf 1728711)) (node (lf 2056427) (lf 1071944681774759950) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3375389) (lf 936849888300892216) (lf 872488965)) (node (lf 8191075032088930599054) (lf 878307492667850806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907571875973) (lf 9371954882630858309662) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345474257) (lf 1062972119417978928) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 2885804043) (lf 3342663) (lf 8781713118765142343716) (lf 2885804043)) (node (lf 26941055131685) (lf 927820693310242832) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 7822257256844736544822) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 7674638242969750470664) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 3506553) (lf 9003056039848619868208) (lf 44531361898509)) (node (lf 1466419) (lf 113259898847256) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1004380791356112904) (lf 6510223377) (lf 6510223377)) (node (lf 1657385143260479568) (lf 6789167508031340363788) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1677910023) (lf 123151745048604) (lf 1677910023) (lf 1677910023)) (node (lf 8254873643) (lf 1144014369366392860) (lf 8254873643) (lf 8254873643)) (node (lf 794713) (lf 14966587454) (lf 794713) (lf 794713)) (node (lf 140754267570396) (lf 1062937482922655764) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 140751448309840) (lf 13221601413)) (node (lf 1008894837821472912) (lf 918841538850160698) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893181639) (lf 123157516910646) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 129757338239038) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3490127) (lf 1153049059096592422) (lf 24740957921293)) (node (lf 3020201997) (lf 116557896908816) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629957) (lf 9371900852629469298742) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255283307) (lf 8560226073697495678984) (lf 8255283307) (lf 8255283307))) (node (node (lf 88520417992841) (lf 9664225296) (lf 140749836894264) (lf 88520417992841)) (node (lf 12013838485) (lf 9371765728147973521432) (lf 12013838485) (lf 12013838485)) (node (lf 1008921229187940496) (lf 122606285062156) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007283) (lf 9002803818478277361676) (lf 2007283) (lf 2007283))) (node (node (lf 31337759301641) (lf 864780749256523806) (lf 31337759301641) (lf 31337759301641)) (node (lf 173727132631084) (lf 954875276826345500) (lf 173727132631084) (lf 173727132631084)) (node (lf 679963) (lf 122606552858660) (lf 679963) (lf 679963)) (node (lf 1148555360443678942) (lf 1153029266679037972) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134610055) (lf 3309873) (lf 6494019616045590200356) (lf 10134610055)) (node (lf 10773348923200854310916) (lf 1144019866924613667) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135164195684672269221896) (lf 113263120072776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 140753058463827) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3440993) (lf 882798990016888874) (lf 918813498284261508)) (node (lf 1062946280693907620) (lf 7600923328666862616592) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465358) (lf 9371873833230728282170) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 8707529812508821061644) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638247921714299016) (lf 734173610880778264) (lf 1153049061109858372) (lf 7674638247921714299016)) (node (lf 34638307680295) (lf 9371864807339775852568) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 1071979316256817164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913337) (lf 8781587004781436207116) (lf 7986913337) (lf 7986913337))) (node (node (lf 119307280490633) (lf 12214362166) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 1071979318001647654) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1098968479770247204) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 936845490254381104) (lf 1597573)) (node (lf 12550627467) (lf 17047249022) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 8264979101420431556638) (lf 1663171) (lf 1663171)) (node (lf 1040479) (lf 1099000916034355242) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370117) (lf 3440961) (lf 8781478931584518651940) (lf 110511187370117)) (node (lf 10994736881380184383522) (lf 6715299469142098378768) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15772262603) (lf 7822257251347178405932) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 140748226887688) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113810124972175) (lf 3482023) (lf 1044931877553029168) (lf 113810124972175)) (node (lf 130853293572238) (lf 6346391613663047041048) (lf 130853293572238) (lf 130853293572238)) (node (lf 6510223439) (lf 9371864833728054919240) (lf 6510223439) (lf 6510223439)) (node (lf 17114718415) (lf 7674584201973245181964) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182981044251920580612) (lf 107213926793244) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 819749693805658140) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 1004410478975811604) (lf 2023647) (lf 2023647)) (node (lf 17114816699) (lf 8707655914397899292686) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 140749837697080) (lf 1409392645)) (node (lf 999886538786652302) (lf 1008913531129298998) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670172896167502018) (lf 109962706092076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191888) (lf 122607492382770) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10403029131) (lf 3162443) (lf 7231889380094826070054) (lf 10403029131)) (node (lf 3020251173) (lf 6715326490739862650896) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939107644646129676) (lf 7527136373262611120182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15503777959) (lf 7674674271766769500168) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 3277179) (lf 1153052358302613552) (lf 26939175837705)) (node (lf 11289920813158002606098) (lf 6715389545532692463640) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085573321) (lf 1004396184519131144) (lf 123709085573321) (lf 123709085573321)) (node (lf 8255348851) (lf 8560054939110678544396) (lf 8255348851) (lf 8255348851))) (node (node (lf 3691241495) (lf 139648916504604) (lf 3691241495) (lf 3691241495)) (node (lf 138001260109995) (lf 954865381221548060) (lf 138001260109995) (lf 138001260109995)) (node (lf 729113) (lf 127558315409512) (lf 729113) (lf 729113)) (node (lf 2089087) (lf 747678906165018644) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 140753058922600) (lf 7231862348606289805445)) (node (lf 1008911880453030032) (lf 1008913531397734458) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893165191) (lf 112162668904506) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 17181696062) (lf 1876163) (lf 1876163))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 7231916403891613597738) (lf 80999653353768227677749252)) (node (lf 90673421184014633310388236) (lf 9371720687753653223440) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132676) (lf 7822284280641524072506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 1153035862943596552) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817679) (lf 819734301515366416) (lf 8707908139066776682552) (lf 114909770817679)) (node (lf 16443187365) (lf 7822257240352062128152) (lf 16443187365) (lf 16443187365)) (node (lf 1728707) (lf 950352989259120652) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 828739301411323916) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573028832560988180) (lf 918841536971112478) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244535) (lf 1008919572671741980) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 1062965521542905892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248821441) (lf 1153049057888632852) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 7674611236765148987428) (lf 13356032135)) (node (lf 15369347237) (lf 954873085252239432) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 113263388508236) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 140753462091886) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648401540) (lf 3539297) (lf 140748897370154) (lf 918828891648401540)) (node (lf 1062946280693858444) (lf 7600959357463881646096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405532717255) (lf 7822320312737077985344) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307900154029) (lf 792721504743063564) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675923) (lf 878296495538143256) (lf 9003056057440805912656) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 9371954879332323426328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 1004392886386851854) (lf 974937) (lf 974937)) (node (lf 1693418338862694456) (lf 1153051256375050252) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6789122479188201341064) (lf 13087752250) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543153) (lf 7527046288075924013086) (lf 4362543153) (lf 4362543153)) (node (lf 1810525) (lf 950357389318963242) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 1062940782262845478) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 93469226287146) (lf 90117)) (node (lf 7969822190145161560200) (lf 13423108168) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197630113) (lf 7379517371482252951582) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241820701) (lf 950367284923760682) (lf 6241820701) (lf 6241820701))) (node (node (lf 40133852274697) (lf 3178809) (lf 6789194542823244169252) (lf 40133852274697)) (node (lf 1324114369164140578) (lf 1144026463994478627) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8560226109437932765320) (lf 123159127523406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6778560549) (lf 8707493781512778776584) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789811215) (lf 3342691) (lf 1153051258388316202) (lf 43432789811215)) (node (lf 16040468647) (lf 8265069165716397735952) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297806) (lf 8265060184905422045248) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 936836692819181580) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 878304192119652376) (lf 8781713156148537688168) (lf 10403094675)) (node (lf 1107986675685277862) (lf 954849988058529820) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 974871) (lf 1004410478573158414) (lf 974871) (lf 974871)) (node (lf 8523833451) (lf 792721504877281294) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1204363) (lf 3293461) (lf 97867272798258) (lf 1204363)) (node (lf 34636696838159) (lf 954870334929666092) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115941660810297348) (lf 9371810767442782191646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 122607358165040) (lf 1826975) (lf 1826975))) (node (node (lf 900803497552822404) (lf 3195205) (lf 8560172045895129923620) (lf 900803497552822404)) (node (lf 11611234443) (lf 8264825971336519286800) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 8265096202707324796972) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 1153011673687425032) (lf 7449927751) (lf 7449927751))) (node (node (lf 113810124955783) (lf 3309941) (lf 1153029268558086192) (lf 113810124955783)) (node (lf 4362477585) (lf 7822131139562495524888) (lf 4362477585) (lf 4362477585)) (node (lf 44535388905489) (lf 9371900864724097204300) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449944145) (lf 1153011673955860492) (lf 7449944145) (lf 7449944145))) (node (node (lf 14295408787) (lf 107215269134364) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 1008900880973791260) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 122606553661476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846332141) (lf 1153052356020912142) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 936856485370658884) (lf 4630814725)) (node (lf 123705863954577) (lf 864793393975787578) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 139649520484396) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1071979319209607224) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3440973) (lf 8707691956389057855526) (lf 13624270987)) (node (lf 59926403964941) (lf 94567664025616) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 7822320307239519846454) (lf 112713566560397) (lf 112713566560397)) (node (lf 860233) (lf 936823494652968968) (lf 860233) (lf 860233))) (node (node (lf 10035389090457605750796) (lf 3441023) (lf 1153029268692303922) (lf 10035389090457605750796)) (node (lf 12550824083) (lf 9371720692151699734552) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 1004417075240370184) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 6567833600744187363340) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 774706000279396382) (lf 12282175639) (lf 12282175639)) (node (lf 1126002723126591642) (lf 1144019866924613660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272217) (lf 134154579869812) (lf 15101272217) (lf 15101272217)) (node (lf 115457101795695841518534718) (lf 8560081965106489327636) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 140753461575790) (lf 2617368583)) (node (lf 1351843) (lf 918841539252813888) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 109964048269376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 1071979320820219984) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3490135) (lf 1153018273038991402) (lf 112709673787531)) (node (lf 130303739125925) (lf 7084387473004291375120) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 8265042167208377647162) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 1153051256106614792) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817677) (lf 900827137522073616) (lf 1071971067906097214) (lf 114909770817677)) (node (lf 134152768077972) (lf 7600923333064909127704) (lf 134152768077972) (lf 134152768077972)) (node (lf 64327135043605) (lf 1004403881369075724) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 1062926485121646604) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 1144021518340046878) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956063) (lf 100066161770526) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 950352991003951142) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 828752502127525924) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 1062942981286101034) (lf 155659)) (node (lf 1946378251) (lf 13826023502) (lf 1946378251) (lf 1946378251)) (node (lf 140750441808032) (lf 8264961087021922041886) (lf 140750441808032) (lf 140750441808032)) (node (lf 1843421) (lf 1044951123436044330) (lf 1843421) (lf 1843421))) (node (node (lf 9740205143287027277830) (lf 3178813) (lf 8560081973902582349860) (lf 9740205143287027277830)) (node (lf 12282290311) (lf 1008922877850550356) (lf 12282290311) (lf 12282290311)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 1153002877594271752) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593097067773902854) (lf 3342701) (lf 828759092620623920) (lf 9961593097067773902854)) (node (lf 16040419471) (lf 837753097467166744) (lf 16040419471) (lf 16040419471)) (node (lf 44535523156041) (lf 9371873836529263165504) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584176538450182222) (lf 1098966279404814348) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1220629) (lf 918841536568459288) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 12885426204) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777863) (lf 1071979316391034894) (lf 1777863) (lf 1777863)) (node (lf 13946306040905086091322) (lf 936836692953399310) (lf 13946306040905086091322) (lf 13946306040905086091322)))) (node (node (node (lf 1597587) (lf 3473689) (lf 140749435043890) (lf 1597587)) (node (lf 10551960982613777367054) (lf 837769597188259894) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 9371873817837565493278) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 1004417077924724784) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739467) (lf 3342661) (lf 8707908128071660404772) (lf 1006739467)) (node (lf 15772115115) (lf 837748699420655632) (lf 15772115115) (lf 15772115115)) (node (lf 59929625501773) (lf 7379535399074901999670) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577798375) (lf 7674611221371986198536) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3424633) (lf 1153035865627951152) (lf 1187857)) (node (lf 12953460881) (lf 102264782405656) (lf 12953460881) (lf 12953460881)) (node (lf 6510223433) (lf 9371954912317672259668) (lf 6510223433) (lf 6510223433)) (node (lf 7315726385) (lf 1153012773467504652) (lf 7315726385) (lf 7315726385))) (node (node (lf 954846693886673028) (lf 112163272884252) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959840811) (lf 918834384642424860) (lf 3959840811) (lf 3959840811)) (node (lf 729173) (lf 122607358967856) (lf 729173) (lf 729173)) (node (lf 16443613405) (lf 828750302298963988) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 140750643003460) (lf 13221568645)) (node (lf 123708011454617) (lf 900822184887869498) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912860231) (lf 112162400469046) (lf 6912860231) (lf 6912860231)) (node (lf 876647) (lf 122609505796158) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3359055) (lf 1153029267886997542) (lf 1155085)) (node (lf 3288702989) (lf 109960827043856) (lf 3288702989) (lf 3288702989)) (node (lf 130306960662733) (lf 7822347328837284118582) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638249672) (lf 140746615668744) (lf 15638249672) (lf 15638249672))) (node (node (lf 88520417992845) (lf 878285499884830736) (lf 936849882932035640) (lf 88520417992845)) (node (lf 12416606373) (lf 7527091320773662916632) (lf 12416606373) (lf 12416606373)) (node (lf 941365585509941392) (lf 1099000913752653832) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564565) (lf 7674638245168773726220) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282224791) (lf 819741998096760862) (lf 12282224791) (lf 12282224791)) (node (lf 3959791645) (lf 1008916274136809500) (lf 3959791645) (lf 3959791645)) (node (lf 761883) (lf 1004396186398179364) (lf 761883) (lf 761883)) (node (lf 1153061709118619870) (lf 1153019371074240532) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 8560036937906308562980) (lf 10134560903)) (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1071984262045827155) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3318163) (lf 8707691958588081111082) (lf 112711552868493)) (node (lf 130304007577741) (lf 8264979093723850162192) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197523471) (lf 9371864826031473524794) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 6272559594774731063308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844690577) (lf 1144003925214478352) (lf 140753461166142) (lf 114910844690577)) (node (lf 34638441930803) (lf 7822320290746845429784) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 1004417075508805644) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 1153029266142167052) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349909) (lf 13087637548) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216672799) (lf 112160789856286) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 1004417077253636134) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 1044925284241702948) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 828759099197292592) (lf 1138821)) (node (lf 10671579275) (lf 15033983072) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 7527109338470707314718) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 1071972721200316458) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370119) (lf 3350935) (lf 8707664933691781955620) (lf 110511187370119)) (node (lf 1035927981061849222) (lf 684626310076760080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214667) (lf 9371765739143089799212) (lf 5302214667) (lf 5302214667)) (node (lf 16443547845) (lf 936836692550746120) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956871) (lf 3408241) (lf 8707691961886615994416) (lf 9731956871)) (node (lf 1071953479747289230) (lf 1008889885857382424) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412361) (lf 7600977402648716738632) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 6567779557548658819084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 107212987154460) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 14227767324) (lf 3825655833) (lf 3825655833)) (node (lf 2023635) (lf 1004396185324437524) (lf 2023635) (lf 2023635)) (node (lf 2056379) (lf 140748226936846) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1044936279357980728) (lf 1409359877)) (node (lf 999887088878043286) (lf 900827140072210486) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377247941) (lf 100067101294636) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441489) (lf 1071979318672736304) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 2885902347) (lf 3408201) (lf 1153051257985663012) (lf 2885902347)) (node (lf 3288703019) (lf 1008885487810871312) (lf 3288703019) (lf 3288703019)) (node (lf 100344827939109294114947140) (lf 8264979114614571089974) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 8560081958509419560968) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 3539321) (lf 8781713125362212110384) (lf 26939175854089)) (node (lf 63225878470707) (lf 116558433779736) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858317001) (lf 1004384089891045384) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657385143260282928) (lf 765688906628022284) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3691192343) (lf 123156241842204) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 864793387331960860) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 116011631378500) (lf 6510288921) (lf 6510288921)) (node (lf 140754267504860) (lf 1071944682177413140) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 1062977066146562152) (lf 11074183301)) (node (lf 1008911880453079192) (lf 927843788759089210) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503794375) (lf 139650191573046) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 130856044576830) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3539279) (lf 6567833617236861780010) (lf 42333143965709)) (node (lf 7315234853) (lf 123154966773776) (lf 7315234853) (lf 7315234853)) (node (lf 121509793800333) (lf 9371954895824997842998) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 8707800026287440527368) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 13087408144) (lf 8560226100085774745656) (lf 97316511015049)) (node (lf 16443138213) (lf 7379535382582227583000) (lf 16443138213) (lf 16443138213)) (node (lf 696403) (lf 950349690724188172) (lf 696403) (lf 696403)) (node (lf 16443547861) (lf 1153018271025725452) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 878307491057238046) (lf 31337759285257) (lf 31337759285257)) (node (lf 173727132631068) (lf 1008918473160097820) (lf 173727132631068) (lf 173727132631068)) (node (lf 1007691) (lf 950373881590972452) (lf 1007691) (lf 1007691)) (node (lf 17249067233) (lf 8560226080294565445652) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 6567806592340562624548) (lf 11208351879)) (node (lf 1315106069256880132) (lf 1144019869408149568) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99135754527527676485877768) (lf 116561655005256) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 1071986468652433516) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 1044928579018145834) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 8265006115321614434320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 8265096210403906191418) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429720636300764741676) (lf 1153002877862707212) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7674638256168252850316) (lf 878288798956634136) (lf 1153051260133146692) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 7822347312344609701912) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 1099000914021089292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852597305) (lf 1153035863212032012) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715631349897) (lf 13087719478) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362592313) (lf 139648580960286) (lf 4362592313) (lf 4362592313)) (node (lf 1663131) (lf 140752454991910) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 140748495519780) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3391763) (lf 1044931881311469616) (lf 1138823)) (node (lf 837756402512576650) (lf 819749701120606252) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 9371783745845017919518) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 140751649718314) (lf 778271) (lf 778271))) (node (node (lf 110511187435657) (lf 3506497) (lf 1153022670682914852) (lf 110511187435657)) (node (lf 10994736873683535806474) (lf 6862873421732043227152) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13758980235) (lf 8264979109117012951084) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455))) (node (node (lf 13892722831) (lf 3506545) (lf 1062946276330946608) (lf 13892722831)) (node (lf 1450033) (lf 6862900447727854010392) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 8265096218100487585864) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712696983758) (lf 8560027917512914272268) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981046450943836164) (lf 100066497314844) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639129) (lf 837764092583575580) (lf 12416639129) (lf 12416639129)) (node (lf 1826967) (lf 1044957719029415956) (lf 1826967) (lf 1826967)) (node (lf 16846315707) (lf 9002803819577788989454) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 127554087092286) (lf 2483134469)) (node (lf 88521357598865) (lf 1144014369366392867) (lf 88521357598865) (lf 88521357598865)) (node (lf 7822338331541218279556) (lf 112161729380396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 1004410480989077554) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476770955) (lf 3244363) (lf 8560054953404329705510) (lf 11476770955)) (node (lf 24741897609229) (lf 6862900443329807499280) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 7600923349557583544374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266164902) (lf 8707691939896383438856) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 3416479) (lf 1153055656837546032) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 6862963498122637312024) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858284177) (lf 122604673810440) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679219) (lf 8707628891700623392780) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175943) (lf 139651063988252) (lf 3691175943) (lf 3691175943)) (node (lf 102816283967642) (lf 1008908577555300380) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272277) (lf 129757338665068) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529118) (lf 1153012774004375572) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1071986464424575084) (lf 1105927)) (node (lf 303139) (lf 1144016570873266234) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 113262180548666) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 1062972120760156228) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 7674638261661448142890) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 6863008529720864587792) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 8265006138411358617658) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 8707908112678497615880) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417976457) (lf 878301992559493136) (lf 1153049060304551992) (lf 88520417976457)) (node (lf 16443187349) (lf 8264979098121896673304) (lf 16443187349) (lf 16443187349)) (node (lf 1990867) (lf 1004396184787566604) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 7231952416195958210572) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 954852741804097566) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244511) (lf 1008922871206674460) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 1062972118612672548) (lf 1827037) (lf 1827037)) (node (lf 141304291655872) (lf 1153052356423565332) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 8560054952304818077732) (lf 7305658333200028598407)) (node (lf 15369281669) (lf 1008916280780783688) (lf 15369281669) (lf 15369281669)) (node (lf 128106595131529) (lf 116561923440716) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 140753864745076) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3162467) (lf 1153029268155433002) (lf 1171471)) (node (lf 11879669927) (lf 8265042144118633463824) (lf 11879669927) (lf 11879669927)) (node (lf 113813078204559) (lf 8265042170506912530496) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676941) (lf 801728703997820940) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 878301993096364056) (lf 1153049061915164752) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 10603446300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729111) (lf 950352989393338382) (lf 729111) (lf 729111)) (node (lf 1693418338057388088) (lf 1153052355886694412) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7969714099905612644488) (lf 12885426211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047669808) (lf 7822194193255813709854) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321749) (lf 950360687853895722) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 140748629737510) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 882798996190953514) (lf 155653)) (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (node (lf 106115221553312) (lf 7527091324072197799966) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241755165) (lf 1004410480452206634) (lf 6241755165) (lf 6241755165))) (node (node (lf 9739988966106397196292) (lf 3227961) (lf 792723698531827748) (lf 9739988966106397196292)) (node (lf 1324114368157466630) (lf 1144026468625399884) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8560262138234951729288) (lf 139651802185806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906709733) (lf 1152998479547695112) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794827) (lf 3178861) (lf 1153055656434892842) (lf 43432789794827)) (node (lf 16040468623) (lf 9371954874934276915216) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 9371864829330008408128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735147) (lf 1044923083876270092) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013707411) (lf 878307490654584856) (lf 1153052362060709992) (lf 12013707411)) (node (lf 1107986675685277846) (lf 11543085084) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 103367511432038938879508502) (lf 1004417075643023374) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833403) (lf 828750301896310798) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335435) (lf 3375385) (lf 1044932980823097394) (lf 1335435)) (node (lf 10551960965571011592206) (lf 1008913530458210348) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 7822320294045380313118) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 950367285326413872) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022609030) (lf 3227973) (lf 8707800041680603316260) (lf 900803498022609030)) (node (lf 15772000427) (lf 711647907975233552) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 9371900847131911159852) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 7674593206973476683784) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892706439) (lf 3252619) (lf 8560226095687728234544) (lf 13892706439)) (node (lf 1369129474381414416) (lf 9371657641756916432920) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6510223437) (lf 9371954907919625748556) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 6494001588452941152268) (lf 7449944113) (lf 7449944113))) (node (node (lf 10268876933) (lf 109962102112284) (lf 10268876933) (lf 10268876933)) (node (lf 4228341811) (lf 837769590141796380) (lf 4228341811) (lf 4228341811)) (node (lf 1777753) (lf 122606687879206) (lf 1777753) (lf 1777753)) (node (lf 17248985325) (lf 738678309751390228) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 1044942876427747396) (lf 9463472261)) (node (lf 123708011454623) (lf 878307492936286266) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 102266795671606) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 140752455139384) (lf 876645) (lf 876645))) (node (node (lf 11476885643) (lf 3457357) (lf 1153022670817132582) (lf 11476885643)) (node (lf 3288703013) (lf 100065222246416) (lf 3288703013) (lf 3288703013)) (node (lf 130305886871693) (lf 8265042165009354391606) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541542600) (lf 1044909887320473608) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10035389090457605750792) (lf 3473791) (lf 1153035865762168882) (lf 10035389090457605750792)) (node (lf 16308986035) (lf 6863008534118911098904) (lf 16308986035) (lf 16308986035)) (node (lf 123709085524113) (lf 1044957718224109576) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 6789194529629104635916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 774708756708950046) (lf 10671546515) (lf 10671546515)) (node (lf 1126002723126591642) (lf 918844280247222300) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564270233) (lf 17181179987) (lf 14564270233) (lf 14564270233)) (node (lf 141304358985967) (lf 8707655917696434176020) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4764852231) (lf 3309867) (lf 140753864228980) (lf 4764852231)) (node (lf 1368227) (lf 954868679756480547) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 112163071557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 140751650029648) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3359067) (lf 8707664936990316838954) (lf 112711552835723)) (node (lf 130303739125901) (lf 7379535378184181071888) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 9371846811632964010042) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 1153055654153191432) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 918841536031588368) (lf 1062977062656868414) (lf 114910844559501)) (node (lf 134152365310100) (lf 7822284261949826400280) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974726248130400632900) (lf 116007872479244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 140746884104204) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954929289) (lf 11543085091) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576148511) (lf 102265185058846) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 1004396186532397094) (lf 1827019) (lf 1827019)) (node (lf 3252619) (lf 90170691403812) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 1098971778305130538) (lf 548883)) (node (lf 3959660571) (lf 14228414548) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 9371765731446508404766) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1044957720505810986) (lf 14832804045) (lf 14832804045))) (node (node (lf 9740205143287027277828) (lf 3244349) (lf 8707655926492527198244) (lf 9740205143287027277828)) (node (lf 15503646887) (lf 1144030866671910996) (lf 15503646887) (lf 15503646887)) (node (lf 5302231115) (lf 6863008545114027376684) (lf 5302231115) (lf 5302231115)) (node (lf 16443613413) (lf 738678308946083848) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 3260783) (lf 7231952435987167510576) (lf 87420906365067)) (node (lf 16040386703) (lf 900803493189877784) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412365) (lf 8265096213702441074752) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485263) (lf 140748226920460) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944596496403) (lf 954870333587488792) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 13422362652) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 140752454795278) (lf 2023641) (lf 2023641)) (node (lf 2089211) (lf 1044923084010487822) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 101165807681592) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 878304194132918326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 8265096195010743402526) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 1044957720908464176) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885787659) (lf 3162439) (lf 9003056033251550101540) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 900799095143366672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 7527109351664846848054) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 1153014972222357512) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3449251) (lf 8707908134668730171440) (lf 9346855575561)) (node (lf 106114751766673) (lf 105563317338136) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 116009886015530) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315529777) (lf 6494019602851450667020) (lf 7315529777) (lf 7315529777))) (node (node (lf 1237015) (lf 116559171977244) (lf 1237015) (lf 1237015)) (node (lf 3959840795) (lf 954863182198259740) (lf 3959840795) (lf 3959840795)) (node (lf 5973385241) (lf 101165807951928) (lf 5973385241) (lf 5973385241)) (node (lf 1153058959936815324) (lf 936836693356052500) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 1044949473497514064) (lf 10000375941)) (node (lf 123708011454609) (lf 900827140340645946) (lf 123708011454609) (lf 123708011454609)) (node (lf 6912794631) (lf 113261912113206) (lf 6912794631) (lf 6912794631)) (node (lf 942183) (lf 127558314950718) (lf 942183) (lf 942183))) (node (node (lf 15944059559947) (lf 3440975) (lf 8707800042780114944038) (lf 15944059559947)) (node (lf 7315267629) (lf 112159850332176) (lf 7315267629) (lf 7315267629)) (node (lf 121510062301325) (lf 9371873831031705026614) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638233288) (lf 7674728314962298044424) (lf 15638233288) (lf 15638233288))) (node (node (lf 97316511015053) (lf 107212047613968) (lf 1044936275599540280) (lf 97316511015053)) (node (lf 12416606357) (lf 7822239225953552613400) (lf 12416606357) (lf 12416606357)) (node (lf 1008921229322190992) (lf 1004380791624548364) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1675403390463279188) (lf 8560081960708442816524) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12282159239) (lf 878301993499017246) (lf 12282159239) (lf 12282159239)) (node (lf 4362444829) (lf 1144024264971190300) (lf 4362444829) (lf 4362444829)) (node (lf 680011) (lf 950356289404665892) (lf 680011) (lf 680011)) (node (lf 1153061709118554334) (lf 1044916484390240276) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 8707610890496253411364) (lf 11208302727)) (node (lf 1315075282931302404) (lf 1008911880586788928) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874249) (lf 139650862661696) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 1071984269629177960) (lf 1597603) (lf 1597603))) (node (node (lf 112711552835717) (lf 3375457) (lf 8781478934883053535274) (lf 112711552835717)) (node (lf 130303739076749) (lf 9371783738148436525072) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 7822347331036307374138) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 6493920523659648335884) (lf 1941613) (lf 1941613))) (node (node (lf 6493974569610265067656) (lf 1144021517400522768) (lf 8560226106682844512324) (lf 6493974569610265067656)) (node (lf 31339772796967) (lf 8265042148516679974936) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1044957718492545036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280365750) (lf 8560226075896518934540) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 119307817394325) (lf 12214255651) (lf 119307817394325) (lf 119307817394325)) (node (lf 11732417495893935570974) (lf 113260301500446) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 2056403) (lf 1044957720237375526) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 1062939682751217700) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 96767761170480) (lf 1204357)) (node (lf 12550660251) (lf 17046683683) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 7600896314765679738910) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 1071979318270083114) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3375425) (lf 1153019372147982372) (lf 84122371432581)) (node (lf 1400875) (lf 5829855753602429288464) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 7527109346167288709164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547813) (lf 1044923083607834632) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431687) (lf 3441009) (lf 1153022671488221232) (lf 113809185431687)) (node (lf 130853696258190) (lf 1143997876691763224) (lf 130853696258190) (lf 130853696258190)) (node (lf 5436465225) (lf 7822338331533634011208) (lf 5436465225) (lf 5436465225)) (node (lf 17114718439) (lf 6789140486433576091660) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190509573) (lf 1335324) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543129) (lf 15033171996) (lf 4362543129) (lf 4362543129)) (node (lf 1728663) (lf 1004399483859370004) (lf 1728663) (lf 1728663)) (node (lf 17114816755) (lf 1153012773601722382) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 1062950677867495480) (lf 2483101701)) (node (lf 999887088878043278) (lf 918841538581725238) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 117111747289221) (lf 102266124582956) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441441) (lf 1099000916437008432) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 5033517067) (lf 3424585) (lf 1153055656032239652) (lf 5033517067)) (node (lf 26941055131661) (lf 1143993478645252112) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 9371783759039157452854) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 8707655911099364409352) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3187075) (lf 9003074054247129382960) (lf 44531361898505)) (node (lf 11289668611578869858322) (lf 123155503644696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085573325) (lf 1004392885984198664) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657385142991847472) (lf 7231889365801174908940) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 2080563219) (lf 123151745310748) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124557991190806554) (lf 900822184887795740) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 729161) (lf 122608701145156) (lf 729161) (lf 729161)) (node (lf 137455329968348) (lf 140748226986004) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 1071984265401319528) (lf 13221666949)) (node (lf 1008911880453079184) (lf 954865386523361338) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512007) (lf 105565599039546) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 130856849883198) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3375445) (lf 6789194546121779052586) (lf 42334217707533)) (node (lf 59926403915789) (lf 139647641436176) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 7379562422871689527354) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255299691) (lf 8781587002582412951560) (lf 8255299691) (lf 8255299691))) (node (node (lf 114908697059465) (lf 819734300642795536) (lf 8707800052675719594040) (lf 114908697059465)) (node (lf 16443138197) (lf 7527109335172172431384) (lf 16443138197) (lf 16443138197)) (node (lf 679955) (lf 1004392886252634124) (lf 679955) (lf 679955)) (node (lf 2007269) (lf 8707664920497642422284) (lf 2007269) (lf 2007269))) (node (node (lf 10330428896601853558792) (lf 900809546275553310) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 173726729863196) (lf 1144026463994478620) (lf 173726729863196) (lf 173726729863196)) (node (lf 614427) (lf 1004417077119418404) (lf 614427) (lf 614427)) (node (lf 17249067201) (lf 8781587009179482718228) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 6789167521225479897124) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 1144021520621748288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485861384) (lf 123158724870216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 1099008066416705644) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401546) (lf 3490145) (lf 1062942977796063274) (lf 918828891648401546)) (node (lf 1062946280693907596) (lf 9371810759746200797200) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644899552838074382) (lf 9371900854828492554298) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726093) (lf 738678309214519308) (lf 15906726093) (lf 15906726093))) (node (node (lf 7674638256168252850312) (lf 10939990040) (lf 8707908152260916215888) (lf 7674638256168252850312)) (node (lf 93696104730989123407855638) (lf 8265096191712208519192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 140752454778892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825560) (lf 1153049057351761932) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119307817394313) (lf 12482723875) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592305) (lf 6715389548831227346974) (lf 4362592305) (lf 4362592305)) (node (lf 2056347) (lf 950356289807319082) (lf 2056347) (lf 2056347)) (node (lf 3547567) (lf 792724804620124198) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1062946279820984368) (lf 1204359)) (node (lf 1946329101) (lf 878301994438541356) (lf 1946329101) (lf 1946329101)) (node (lf 46734412161093) (lf 7379562407478526738462) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 140752455024682) (lf 1843423) (lf 1843423))) (node (node (lf 684626317392527492) (lf 3522881) (lf 1044925280483262500) (lf 684626317392527492)) (node (lf 90068884532266470469812234) (lf 7379382255796850196496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772278987) (lf 9371783753541599313964) (lf 15772278987) (lf 15772278987)) (node (lf 7449944167) (lf 6789140484234552836104) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480971) (lf 3178869) (lf 140749300023344) (lf 10671480971)) (node (lf 35737416605713) (lf 7379409281792660979736) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465169) (lf 9371900862525073948744) (lf 5436465169) (lf 5436465169)) (node (lf 7449976937) (lf 8707601870102859120652) (lf 7449976937) (lf 7449976937))) (node (node (lf 10182981046451145187332) (lf 107214597963804) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 106115288719513) (lf 900814488306286620) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023623) (lf 1062972117538930708) (lf 2023623) (lf 2023623)) (node (lf 16846250171) (lf 8560226076996030562318) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 129753110380606) (lf 4630618117)) (node (lf 106113677910169) (lf 1144014371850010678) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412634141899923931268) (lf 113261241024556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 1071979318806954034) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13624254603) (lf 3293515) (lf 8707628905994274553894) (lf 13624254603)) (node (lf 59926403964965) (lf 7526983229984559317008) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 7822284278442500816950) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 8781478916191355863048) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 3359103) (lf 7674674294856513683506) (lf 44533509398541)) (node (lf 12550856883) (lf 7379472332187444281368) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573265) (lf 936823494854443016) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255332403) (lf 8781415867995595816972) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893331) (lf 10603487262) (lf 10268893331) (lf 10268893331)) (node (lf 137451504287914) (lf 1144016568389681180) (lf 137451504287914) (lf 137451504287914)) (node (lf 14564368585) (lf 130852622024787) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 6494019607249497178132) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1099008062188847212) (lf 1006706695)) (node (lf 319523) (lf 1144021520219095098) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 116560715481146) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 1099000917779185732) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136196747268) (lf 3539285) (lf 8560081977201117233194) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 7084369458605781860368) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 9371810782835944980538) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 8781695088973470040072) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 837759150552727568) (lf 936856480001851454) (lf 97316510998665)) (node (lf 16443023509) (lf 9371783742546483036184) (lf 16443023509) (lf 16443023509)) (node (lf 1728659) (lf 950356287794053132) (lf 1728659) (lf 1728659)) (node (lf 1040503) (lf 7674674273965792755724) (lf 1040503) (lf 1040503))) (node (node (lf 10330573028832560971784) (lf 954870333990141982) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956091) (lf 1144030862041055260) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 1071979317867429924) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 747687708834709540) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3359031) (lf 8707628904894762926116) (lf 1122313)) (node (lf 1026915284114751620) (lf 1144024269602144328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 123158993305676) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693605) (lf 720652915320127496) (lf 7315693605) (lf 7315693605))) (node (node (lf 17043571204107) (lf 3228003) (lf 1153035865225297962) (lf 17043571204107)) (node (lf 11879669903) (lf 7600977371862391160848) (lf 11879669903) (lf 11879669903)) (node (lf 131405532717199) (lf 9371846814931498893376) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676909) (lf 828750301762093068) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 837753097467224088) (lf 8781713142954398154832) (lf 3422724115)) (node (lf 101717107957927) (lf 837756396002066460) (lf 101717107957927) (lf 101717107957927)) (node (lf 680007) (lf 1004396184921784334) (lf 680007) (lf 680007)) (node (lf 1693417238545760312) (lf 1153055654421626892) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 7969822190145161576596) (lf 12886237248) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288670369) (lf 8264916051025648255006) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321741) (lf 1004403883382341674) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 792727003643379754) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 936842191719497770) (lf 90119)) (node (lf 2080612379) (lf 13691805772) (lf 2080612379) (lf 2080612379)) (node (lf 140750441873584) (lf 7600878300367170224158) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101305045) (lf 950373881993625642) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205138888510980100) (lf 3277113) (lf 7231916400593078714404) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 1008919579315667022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560262142083443769480) (lf 123159530176596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 7674485120582419595272) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794823) (lf 3244397) (lf 8707664940288851722288) (lf 43432789794823)) (node (lf 11476983951) (lf 10200776728) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 7822347334334842257472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735143) (lf 1062937482385784844) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 900827138058944536) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 12214255644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777875) (lf 1044957718626762766) (lf 1777875) (lf 1777875)) (node (lf 8255332411) (lf 87970460188686) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1597579) (lf 3408153) (lf 1062947379332612146) (lf 1597579)) (node (lf 10551960982613777399830) (lf 1144008871808172067) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 9371864810638310735902) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 1004410480854859824) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609028) (lf 3260741) (lf 8781587017975575740452) (lf 900803498022609028)) (node (lf 102815948431499) (lf 9663905808) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162629) (lf 9371954890327439704108) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 6494019600652427411464) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892837519) (lf 3375481) (lf 8707800048277673082928) (lf 13892837519)) (node (lf 12953460909) (lf 94568200896536) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395921) (lf 8265096221399022469198) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449747505) (lf 747674508118507532) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295441557) (lf 109964249595932) (lf 14295441557) (lf 14295441557)) (node (lf 4228341803) (lf 864791188308672540) (lf 4228341803) (lf 4228341803)) (node (lf 6510288981) (lf 116009886548010) (lf 6510288981) (lf 6510288981)) (node (lf 17248985309) (lf 765699907515662356) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 1062957274937262148) (lf 10000343173)) (node (lf 106113677861009) (lf 900822184887795747) (lf 106113677861009) (lf 106113677861009)) (node (lf 6912811079) (lf 105565330604086) (lf 6912811079) (lf 6912811079)) (node (lf 942181) (lf 122608700391486) (lf 942181) (lf 942181))) (node (node (lf 13624500363) (lf 3490125) (lf 1044926379994890278) (lf 13624500363)) (node (lf 26941055082509) (lf 102264245534736) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 9371846809433940754486) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249700) (lf 1062924286098391048) (lf 15638249700) (lf 15638249700))) (node (node (lf 10035389090457605734408) (lf 3506559) (lf 1153049059901898802) (lf 10035389090457605734408)) (node (lf 133603213631667) (lf 7084369463003828371480) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322191048) (lf 1062972116733624328) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 792710504392294412) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 819741997224189982) (lf 12282159251) (lf 12282159251)) (node (lf 4362559533) (lf 927851479636181020) (lf 4362559533) (lf 4362559533)) (node (lf 761931) (lf 17181696160) (lf 761931) (lf 761931)) (node (lf 141304358953199) (lf 8781442893991406600212) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4765048839) (lf 3326251) (lf 6272640672762163413028) (lf 4765048839)) (node (lf 1400995) (lf 954868685058244672) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 113262583201856) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 140752455336016) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3391835) (lf 1153019372550635562) (lf 95117487743109)) (node (lf 97318390243469) (lf 7527109330774125920272) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 7600977394952135344186) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250155) (lf 720654015100207116) (lf 16846250155) (lf 16846250155))) (node (node (lf 97317584773257) (lf 927831143100301328) (lf 140753058463806) (lf 97317584773257)) (node (lf 134152767963284) (lf 9371810764144247308312) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762089264516544363790356) (lf 122604942245900) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 8560172032700990390284) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715631349911) (lf 11544059948) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705591) (lf 105563719991326) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 1004399485067329574) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 882795697656070180) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 140748898172970) (lf 77978150488493595035746308)) (node (lf 3959676955) (lf 14228676692) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 7084387480700872769566) (lf 565315) (lf 565315)) (node (lf 1810645) (lf 1062965521945559082) (lf 1810645) (lf 1810645))) (node (node (lf 84122371432583) (lf 3277117) (lf 9002803831672416895012) (lf 84122371432583)) (node (lf 15503515783) (lf 1144037461594194016) (lf 15503515783) (lf 15503515783)) (node (lf 7181279307) (lf 7822239236948668891180) (lf 7181279307) (lf 7181279307)) (node (lf 15906676933) (lf 765699906710355976) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956875) (lf 3285391) (lf 7674674293757002055728) (lf 9731956875)) (node (lf 96768433111182) (lf 918817891967795224) (lf 96768433111182) (lf 96768433111182)) (node (lf 5436465229) (lf 9371900858127027437632) (lf 5436465229) (lf 5436465229)) (node (lf 17114718443) (lf 6272631652368769122316) (lf 17114718443) (lf 17114718443))) (node (node (lf 46731190509587) (lf 1008913529116033048) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558553) (lf 13690830876) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 116009215361044) (lf 1777815) (lf 1777815)) (node (lf 2056435) (lf 1062937482520002574) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3522841) (lf 882806692772347960) (lf 1089541)) (node (lf 88521357615247) (lf 864791194952532022) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111478853765) (lf 9371900839435329765406) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 1062965522348212272) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5033271307) (lf 3293511) (lf 1153049058962374692) (lf 5033271307)) (node (lf 1417261) (lf 918813493921284112) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 7600896327959819272246) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257831) (lf 6789194527430081380360) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3473785) (lf 8781695110963702595632) (lf 26939175854093)) (node (lf 105564995944592) (lf 109961363914776) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436416017) (lf 1004379691844468744) (lf 5436416017) (lf 5436416017)) (node (lf 7047094321) (lf 6567806579146423091212) (lf 7047094321) (lf 7047094321))) (node (node (lf 2080579607) (lf 116561319460892) (lf 2080579607) (lf 2080579607)) (node (lf 8254873651) (lf 1008906378532012060) (lf 8254873651) (lf 8254873651)) (node (lf 6510288969) (lf 122607895838776) (lf 6510288969) (lf 6510288969)) (node (lf 140754267570412) (lf 1044923084413141012) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 1062963872007028816) (lf 11074117765)) (node (lf 864779649745617040) (lf 918836589504331834) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 98531217785703672605851654) (lf 116560447045686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942187) (lf 129756532932670) (lf 942187) (lf 942187))) (node (node (lf 15944059559941) (lf 3457359) (lf 1153035864956862502) (lf 15944059559941)) (node (lf 59926672416781) (lf 113259361976336) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 8265096208204882935862) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 1153029265873731592) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 9663963152) (lf 1062950674377457720) (lf 114908697059469)) (node (lf 16443187379) (lf 8264961083723387158552) (lf 16443187379) (lf 16443187379)) (node (lf 1008921229322158224) (lf 1004384090159480844) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443662549) (lf 8707655913298387664908) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 837759151492251678) (lf 1253401) (lf 1253401)) (node (lf 1423172670513840156) (lf 927853678659469340) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 1007699) (lf 1004399484933111844) (lf 1007699) (lf 1007699)) (node (lf 1153061708850118878) (lf 140747420975124) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 1153012775078117412) (lf 13355786375)) (node (lf 1315106069726666786) (lf 1008913531800387648) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 99135754527527676485877828) (lf 112163608428616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 1099005867393450088) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774698310208405636) (lf 3408225) (lf 1153022671085568042) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 7379562399781945344016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100948774286038799349235726) (lf 8265069188806141919290) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742797) (lf 7674512144379207122956) (lf 7315742797) (lf 7315742797))) (node (node (lf 7674566190327676371080) (lf 107212584484888) (lf 1153035866970128452) (lf 7674566190327676371080)) (node (lf 34638441930791) (lf 9371846792941266337816) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 1062972117002059788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913385) (lf 8707800028486463782924) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094446217) (lf 12215148598) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732696719620923932726) (lf 116558836432926) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1728667) (lf 1062972118746890278) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 1071946882005975076) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 882802294725836848) (lf 1335429)) (node (lf 12550627475) (lf 17046683715) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 7822257243650597011486) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 1098994318964588586) (lf 778319) (lf 778319))) (node (node (lf 110510650499205) (lf 3408193) (lf 7674674287159932289060) (lf 110510650499205)) (node (lf 10994520700901422022666) (lf 83572547584016) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893214411) (lf 7600896322462261133356) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 1062937482117349384) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671497359) (lf 3457393) (lf 936845484885524528) (lf 10671497359)) (node (lf 130853696225422) (lf 86871619387416) (lf 130853696225422) (lf 130853696225422)) (node (lf 44535523123217) (lf 8265060189303468556360) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911055) (lf 738667308863750156) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182728842672787832836) (lf 1597468) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405158271937331224) (lf 17046683676) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827015) (lf 122605479116820) (lf 1827015) (lf 1827015)) (node (lf 17114816747) (lf 7231916388498450808846) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 1071957877122252856) (lf 4630585349)) (node (lf 999887088878010510) (lf 954870335600754742) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 125908377182341) (lf 105564659515436) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345375905) (lf 140752455073840) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9597722763) (lf 3457353) (lf 765703200279183398) (lf 9597722763)) (node (lf 59926672416811) (lf 86871082516496) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947084) (lf 7379562420672666271798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 7674647250169005228040) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 3219847) (lf 1153051258790969392) (lf 44533509398543)) (node (lf 11289920815357227327522) (lf 139648178307096) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858316945) (lf 950352988990685192) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657384043480219696) (lf 7674611223571009454092) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 2080563207) (lf 123158389325852) (lf 2080563207) (lf 2080563207)) (node (lf 102816351084699) (lf 918836583665713180) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 122609506451536) (lf 5973286937) (lf 5973286937)) (node (lf 140753864851676) (lf 8560027921910960783380) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 1099005863165591656) (lf 13221798021)) (node (lf 8265006124671624741008) (lf 954870335869190202) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503843527) (lf 109963645616186) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 134155384815678) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3391829) (lf 792726997066711082) (lf 42334217805837)) (node (lf 7315234829) (lf 6862963493724590800912) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629901) (lf 7600923351756606799930) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960491) (lf 9002947931467330224136) (lf 7449960491) (lf 7449960491))) (node (node (lf 97317584773263) (lf 819744752043212816) (lf 8781587028970692018232) (lf 97317584773263)) (node (lf 12416491669) (lf 7600896311467144855576) (lf 12416491669) (lf 12416491669)) (node (lf 1745107) (lf 1004393985764278284) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 1153019370537369612) (lf 2007253) (lf 2007253))) (node (node (lf 10330573011789929414664) (lf 918821190502735902) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 173727132516380) (lf 954876376337989660) (lf 173727132516380) (lf 173727132516380)) (node (lf 1007643) (lf 1044957720103157796) (lf 1007643) (lf 1007643)) (node (lf 141304358772929) (lf 1153035863748902932) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 765702100767555620) (lf 11208417415)) (node (lf 11611185285) (lf 918844288233209928) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035269) (lf 139651399532616) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 140753327874156) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3514795) (lf 1098971775351898154) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 7527172381168909221904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967695) (lf 9371954898024021098554) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726061) (lf 765699906978791436) (lf 15906726061) (lf 15906726061))) (node (node (lf 7674638256168252833928) (lf 13087473688) (lf 8781695128555888640080) (lf 7674638256168252833928)) (node (lf 93696104703966975552176150) (lf 9371900836136794882072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729159) (lf 122606285078542) (lf 729159) (lf 729159)) (node (lf 1693418338862825528) (lf 9003074034455920082956) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428072601) (lf 12483584058) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356228145) (lf 6862963501421172195358) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224371956932425629850) (lf 1004399485335765034) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 936839992696242214) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1098975076840013872) (lf 1335431)) (node (lf 10478164980977407000588) (lf 878304193461829676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412128261) (lf 7600923336363444011038) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827023) (lf 1004400585250062384) (lf 1827023) (lf 1827023))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 1062939679261179940) (lf 7379382255801213173892)) (node (lf 10994736881380117200906) (lf 7526956208386795044880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893197963) (lf 7822320301741961707564) (lf 13893197963) (lf 13893197963)) (node (lf 7047274567) (lf 7674584199774221926408) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892706443) (lf 3228021) (lf 8560172052492199690288) (lf 13892706443)) (node (lf 4362477613) (lf 7526983234382605828120) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 9371954905720602493000) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976913) (lf 8781388846397831544844) (lf 7449976913) (lf 7449976913))) (node (node (lf 10268876947) (lf 102265520603164) (lf 10268876947) (lf 10268876947)) (node (lf 12953526425) (lf 918828887084204060) (lf 12953526425) (lf 12953526425)) (node (lf 1630359) (lf 1071979316793688084) (lf 1630359) (lf 1630359)) (node (lf 17249034485) (lf 8707800029585975410702) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 130852622024766) (lf 2483200005)) (node (lf 123705863954585) (lf 1144014369366499382) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 116559775957036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 122607895035960) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10403045515) (lf 3375437) (lf 8707655927592038826022) (lf 10403045515)) (node (lf 3020251149) (lf 7600770206279531741200) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082829) (lf 8265006136212335362102) (lf 114912724082829) (lf 114912724082829)) (node (lf 860263) (lf 1153022668803866632) (lf 860263) (lf 860263))) (node (node (lf 44533509398537) (lf 3383707) (lf 8707691962986127622194) (lf 44533509398537)) (node (lf 12282388627) (lf 7600833261072361553944) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 950373879711924232) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 9002776796880513089548) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562903) (lf 10603749406) (lf 10671562903) (lf 10671562903)) (node (lf 137451504287898) (lf 954868679756480540) (lf 137451504287898) (lf 137451504287898)) (node (lf 14564368537) (lf 130856044986478) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544365527102) (lf 765693304674533396) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 140753327358060) (lf 2617319431)) (node (lf 352291) (lf 900825489529700416) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 123157785346106) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 140752455237700) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017453136398098436) (lf 3359063) (lf 8707655929791062081578) (lf 81000834017453136398098436)) (node (lf 130304007577771) (lf 8264961079325340647440) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132620) (lf 7600959380553625829434) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 1153049057083326472) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 878304191582781456) (lf 1044942872669356094) (lf 114908697043081)) (node (lf 101167016476820) (lf 7379562404179991855128) (lf 101167016476820) (lf 101167016476820)) (node (lf 1744981) (lf 1004399483322499084) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 8707691942095406694412) (lf 974903) (lf 974903))) (node (node (lf 88520954929301) (lf 1008895937332641822) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356211743) (lf 1144037459110920220) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 140751649669156) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 765702107344224292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133315338247) (lf 3424567) (lf 8781415881189735350308) (lf 40133315338247)) (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 139651667968076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 6493884492663606050824) (lf 7852564549) (lf 7852564549))) (node (node (lf 43431850270731) (lf 3260771) (lf 8707908131370195288106) (lf 43431850270731)) (node (lf 16040468651) (lf 8265060158517142978576) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092566125297862) (lf 7600977398250670227520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 87970325970956) (lf 15906480301) (lf 15906480301))) (node (node (lf 82814444134824463330082835) (lf 837759151089598488) (lf 1153051260938453072) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 864777994168942620) (lf 135801968418983) (lf 135801968418983)) (node (lf 974919) (lf 1004399483456716814) (lf 974919) (lf 974919)) (node (lf 2056315) (lf 6493920524759159963662) (lf 2056315) (lf 2056315))) (node (node (lf 7969822186296669536392) (lf 12885450816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197695665) (lf 6863008537417445982238) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321693) (lf 116009885745194) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 801734202898137130) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p40611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c40298362a4b3098492583d31d620fe417192591d55497e30884dea4bb103c212874d114e496e4878920a4b30eac90f9257a46a0f4292ac9351115494e027923105da492e9259244a4a33a94923c6af0d8d491676983d3248948c61e98eb104c609f434586911da21cac76943cfa4621a541e983cf05c6491a906c93710d90f3e34a83d31d62098c13e835d06b20d4c0278e891d723adc740821d07f2483413083cf11161f7c4398b9f06d63b0a918c69507a63ac41318eab04be48c413e835d06b20d4c0278e891d723adc74083f9075648da918c69507a6491c7559251075648c2928c2ed1d023aac12f83d31d620d741ac8e891d720fe491b524f87ea3b0a485c3a71d851fc63f8890aa49b24d4428524b9da60f4c75892498d161cac76852479da64916758872b23223b44921c6a90d8d490614280631d0d21563f28854920719443f88902a47f013c1658e80a47b1b4c14c46db8db61b742fb521f855e0f4c90f8eb0a47319bc01682910cde00b43b581cd0711487e90e82991d021b4c1768ed2a43b02b415a8296a41f214c400c93710bd0f4e76183d3243a483c400521d84be48e2907c3a724712006400923d1dae483c75c8263243e013c90e521fa43e3a2440083d3241e3ae474083f305f648dc755523d87a6487c7448801241e3ae4131869504fa013c1a98e811d6e08740be83a506d60fcc19a88730fbe222c1e782bf24730bec7554b9f82fa0cd21e9cec3173e3b5c1e983a524630d4c75b43d390023a9476192311d56483c75c83f306de097490f8e8924723a0410e82ff05fa3b5474386a500c60a2442887df11160f4a91dc7e910f148e64008b9f1dae1a54914c263245148c6400920f1d723b0c1f98ea5173e3b5c34a825d243e3a2413183a7246248de10e80ad057e0f3c14b9235a456222a919c26304f948c67409229809e09f2913c7a51db12e7e7528801241e3ae45cf836f1d85485e20a80570d2e10f2909c41500ae1a5c21f4b9f9d4a20049078eb9173e485a411c25d05051fb63f68822973f487c400920b04c61a2c13e804f24263a04744821d173e3b32909c80124163b3490f8e890ac61a2c9138eb704c609f40278e81043a3b64009867f0e8e34fc9148eab015a0afc90984a3245f1c04916c65d0d8d48ae49a885ca4531b7c15687a9067a15d45d64b9f9da6137425882d7173d489e12e921f1d1220049078eb902fa1cec1b6833910e61f7c450920b1d9a103c33f80410ac64896211877308ba1b2c768522390a6488649b8874a43f014c400920f1d72098c1ae8ed7243b09f434592178ee63b42271c1611d25137627185df09b948562e2848690034854766869705d23b4c1738e8105b63aac13b80ad0da60abc90b8e8910023adc1a98ed70cf23a2401c821d015a1b4c1578d3f243a1bcc06e8909100f23ac403521d882a128c21e8441243716f490cc60f0ae1200601c821d082a02b412f83ab02fa0a7442e87df1002207406e819b0946157c22052178da6097c1ab835106ba3ae475b8ed707561cec14e885d10c21f7c3f2888b10ee0f441c88336a42b0b9c74082db1d5602b41748ed30da6097c157867b0962484c75b83ab053a21743ef89050de5484e01e840f06a20d4c7448ed7043a158c06e84251006484649288a4a41f482c7669211005e013c0298e811d120d2c1ac8eb71dae09840be873b0ac608740cd920f103948469058ecd04c609f41ab834b06b219c47448eb71dae05f42b182610e761d3448e920f8fbe21cc19d920d874a3b0a905c26300ae1a5c13e5209920e481e4928848a40b19f401f8274818f1ba406382aca4071f9447e8650a403181c2dd863aa3ff20448fec93f107147ee34486c4a3eb161441e892d11c12be657c852f0a4247d257cd1fb23ea143c57c51fb8a52147468951f987220e5459451f78a421b0c8ba51f595fa145457b51f380be1a8414251f1818e17da8f7c75d0ef647b61fd892b125a22628f5c6c317d122de48c88b6a3d318742e085450c751b3601080110d2610fa365c6cd0ca61b2a8f3c61d0aae16ec2d151e58c3a14d424b8500a2b3187c8de4e2581760b740774d679c4e38942d14d659aca359c2d15111a2221cbc3969158a22344443949112a3c71b8438d479b8f3a1e6c33751e1a35608e48efc213005912263508286890712242c584828dc710542b5869308811b8637186e10bed47762e281fea3b7171410051d991de475e49d88d6a3ab180c2b391d3843e474646c91cf925a20d28e6c5ff043e18a48e5c833127623ba8e4c48d0969471e24f850691a3251c27687f38fe623428e2c61f08a2125c2998500a3871e4c8e0c2a1078146fe30e8539237b114428251bb88a2187429c8500a3731e643e651b78c3a14fc3048638a36b1e4c3da51b386160f028d8c839127e20928d7c61b041e1e1411491ad8f7a0ef642088f7128d080e101858f03f10eee1de85f5077546ae0e28211047146a634386c4a34f1bd48d2c6fb0cdd2e8e8d28bbb078e2e8a8d2c3c9079a326a8d1c3230a52034c0a151a18c36081c8cb519f8dee1bf4337519d842a08ca8cdc40f0a56149421051998b720e4c3bc519787be464a8cac6150b4e17ec31551938372089a8c8ced51da61c84758518f8c2a14c42d9862ea31b16cc31340bd817202f42fb518b84be0e9c14c518984b609c28c3c04d01e1) (q (ReplayFast.packedGroup 6 0x3e475882c524ee037475c8ec307ee0e8c48f521f818a17da69fc68d0f6103e6925921f24e23a040bc8e9f1a7e350c16982b91da63aac1db83b924ca138c90f92711d02493c06e8eb902f23a7c12d80bb01e600bc0288ecd0d0649a493640f581ea004c07c525785f64964755521f9d263b0c92780dd24ae3ae21bfc2690e860dfc90f8292a497492c749ce9308063b62925cec301ba3ae4927826924ae05e49258e9ea4af0fcc61b524f855e037475c81791d3e096c9278eab05be0b74769926f1d01493e06e8eb924ae493c752525781ba3ae40bc8e9f055e096c1808e871d8602c41f983a724ae0a5a93ac6d724e949de0bc8e9f04b649da93cc06304b649e414286430c9609bc4529274a4f3096c4288853126a24dc422885f04de191493a524f82f23a7c157825b1d860dbc9278935108a49de1378d3d04da19f476b83d31da5223e487888ea4eb02c414d52738c0e15c2937c67d007609d4422893510a249b617d8ea5095e3b0a934c851126a2114139524f90a22174927525982f23a7c15c825b24b12486325828881bb05e474f80dd1da60b4c49052558bee02f426180f6914b48ac42240dd82f23a7c1a78ed70d0249541d188a504b649a406e8219076e3aac76182b924da09d4422893510ba49668c59259052d49b60bc8e9f005e010c01d8ecd1d02135417580f6a4d31e4c92a40dd914a05e474f8d3f1a8649a4251819d24ca3b347408683008649bc938926d01b922a647588a8a4e305e41688e9e81bb05e474f825b01ba200c492884904e949be05680ab1d560bf4743526d843a0d347445269a4aa229493482df078149a693486df114a05e474f825b05f60bfc17e8ea51daa3a1c35280630e0219c43478ecd008609cc142926ba49a2112917c685245d49a61e09254a4cf03dc932c4c509ae17da931c453090d49660588ed5060a3a1a92ac8a504d205e474f892124970b4415c82d31d023aac76980bb0dbe492a929c0630511493e1d38299052e192c0038288a4831b4c379492182f23a7c12d834f1dae1a041a68e89007e09d4422893510ba49044908ea4a483229418182fb1daa3b0c8c58eaa92430d3474481791d3e096c1a78ed70d0200fc13a8845126a2144452892124821a9417f8ed4a48305e474f825b05fa4902490c1791d3e096c490524b85ba0ab2924c4550059350620785630845229675888a51a823ac445283091daa464439292459da248fe3429246a46302c4474521f803a0d22485ce870162242a6a0ceab02f23a7c1588d41108a24d442e890b01623a1c1868ed51d86462e36b918a921705e474f890b11d1229675888a5126a21146a0c1791d3e0b1469e834f1dad0f4e34681791d3e00bc021803f00763b347448e81082a15ac1e94d3d84b61a0413748a59d4a3ac413481791d3e096c428834d069e3a2476b82c51a7a2294490ceab12163502452c8a50dca1b7c8c848a582f23a7c12d8eb1058a00fc1368849124a223440189211d02087490f8e8701820ab445282f8924305e474f825b1d620b1401f826d1096243c4908849124a241c423893710da1a0405d82ad05ca3b4c8c8830b1d863a1c1fa8063064a0a14095864b0c9a1bcc3a684a30ac603c40288ecca43f02ac09780d89a7b05e474f825b1d620b14744803f04da2124492888d1a79350642e885105320a5c3258007050934f61d18ec307ea0f4248fc849123b249444683d091d3096c1588296914b0ab41728ec3055e3a0410e83f507ad20be34286c6903f19dc8c4407980f20a4a371c0550dc51fd610c821700591fa612f83a707ea48da3f2c00705351f8630887b08fbb1b5c76a47b78fba003a39cc12f064919e610b83be8c93214449a886b064913463f0800e895f09741b7828305021a940318ed506163a1a220c41507a7135422043cf8b7a15c20cec4d1098217da0bcc3d31d62098c0bc82af0f6e48fc13e4179879e3b5c3248679005e013c02b80531d023b340bc8e8882f724d44394179843a0f4c7588d411a7a05e492783d682f3158c33f840f111a1f9440f88a5123e066c0ce8423084a1d340bc817b0b6e12bc25287390bb223a40ed87df8fea20ba33cc3cf1dae192475c86790e761f7a33cc6491d7219e43efc34b1d6d19e690f8ed307a63ac492487e91d1205f4130891d0fbe21cc19d83ab1d560f3c76b921f1da619e4131827d05c23a0410e80391246157c2b18ecd082a110430887b50be2137a491c74d03361fb63f68922923b0f3c76b921f1da619e43f48e89123a1d342b18ecd0d2e491290fc7e91d12192475c83cf1dae098c348827d05c60d2c7558eb704be0eac39d817d0676487c43b892510c148961e8925510e51fa632483571d711ede34586911da23b4c1e9872b1d611ebe3d785e10f6d19261e78ed707a63ac41fc92531d02492c34887e90c8a191c32486730cfe3b44766920b05c63aac056829b10ba21843ef87e5111621dc9128e8906a23adc1d5833706da4942912ce81043a0f5a03ac0750b451fa6925869124a63a041e98eb107f20f3c76b9259244a48c417183511d563a2412f80ad043a00e41eb888b111a223c3ef87e50fd2217448f88050536037432784a30e9a157c2b18ecd24c310542205225a4a63a041e98eb107f20f3c76b802f00ae014c7668e89081e08742b183d7111a1f944529224a4b30e341e78eb724b2) (ReplayFast.packedGroup 6 0x40b2975c39107c218643af85b10bfe18ac47688f5127e23dc49e889b12621f04974c3fb0e4a1dea973c7d925c54b963e992e38c1618f2970c1a70ae14b7e30591e918724b762da92db8d861dea75cc79b1d71247e1f4820f123d189e2d7852b0c4d3ae61df83c1068e3ae296cc0bd00594b5e3c787b0a5ab15fc23952d3910e194448788fea56f1eec38492b6a5a30cac20352cf87ce1ef2966c623259a01a411b52cd8c4649443ee821100594b2e2cc85a123394b2608d91c49d5717fc75552c7822e0962937c895113624fc47b883911ea49bc11352c58bc617d43da52c3986e2e1494b9244a4e7155c93952c19d5606bc47c82271087227c42152bf8c464af60e5919d24894aee30485430c754ae69528c34a56f049c61e52b58bea1ec2959c83d06ea4ac6496887ea55f17fc2d98eab03b24ab647892ab925a20a2954c93f123d4a9e30592a58f261ec2951c585104a24fc46f52a186620efa94fc895113624fc47b883911ea089c2e5862a90c7218c49e529d8c46467294dc93d0f814a669228c36a52f188c42852958c4208cc2fa87caa4a7494c41c52938b66185410780a7044d4a4601180f6a51f156c3ca8744a51b18843cc87d08fcb08ec593807d02a21f9411c528b8aae15c2213c4270ad94a2629b849709b54a1e81683f920294a1624584e0a507155c2b6528191ee23d207cc6d901f149fe43c8826814f46c40ec40a5814a0044053527d8c421f2a93dc60b0f6149de35486c98d0a1b22938c7030e6949be2bd862aa4db1c3c38a866ea4d30c241dd5259867a0eea92bc33d077d492e30c924aa4a724fc476491f8c32247a928c623039608ca925c62b11da24fc48fc839127a247a922c3c91869489e109810d04613a062d685531d01483647a88f7113548064769191927e24f276bc33d07093b56096821e9da718643b083e10f793b4630c876107d61ef2766c28d1d730aac3374eb783964672758c28d07153aae2d9862a9d4b11442434e9f8c360f6c10782269d2723bc8ca4e8988ea22ce46b893b1165236649688d89d0f154c2d3856923b24652740c56903b2248646b893b104d247e11385830f79242e35487c891fb070c0fe48e991ee210243cc93b106521d647a88f7126121ce41c8863927e225242fc1c310bb1da41c2485787be0e448164851837e4672424c61d24011f960d681cb03b60e3c61947dd842608ca138c04304e1138e30684270add0a261ca85b903b50a0e35c86b70b4505e63cc80dd8ed21f2a03cc2650d7201e2006c1791d3e003475882c501b909d602680f681bb0a0c0068eb101ba3adc0bc8e9f04b60a2475282751da249dc422893510ba21cc3ee833b001623a427147dd801a3ac40bc8e9f04ea3b4493b8845126a21741448ea50506096c327829909c73aac18487251da909d60bc8e9f04b6138c3ee86710d1209d40218ecc8fbb0a2492844e39d86003475883f50506247a257c2a50cdd122649883d391ee20b2144c1791d3e037475b8ec306e20a0c12d9277108a24d442888730502002419a42839d8603741d28eb681f31a14380400d9d86037475b83a501ba3adc1418ed70e7605e474f868104b60a2475580f91d4a0c0c18083d31daa3a1c058829f10c22494424887711fa0cec002800d04ea194415e869d248a3b4a07cc2891d56037475b82831dae1cec0bc8e9f1d86096c1b8833710f2243c42b886309123a1c1828ed50dae1a9407c44898162018c490829e8513037475b82831dae1cec0bc8e9f1d86096c17e82fb05fe3a1c7528ed506e2018c352833724460a22141c1791d3e1224141867d244e3b4a244cec301ba3adc0bc8e9f04b6192c1e98ea506e2122476a82ff060a3aac74383b300c60a24429893710be4962244c0dd1d6e3b0c1d281791d3e096c1e98ea50c96037475b8ec306e21b5c75582fd1d0e018c1448853126e21d4327833687a70bec18187dd1d550a0e76180dd1d6e0a0c34d83d306e23a941818ed50d3a12221e9c69b07a63b541818ea50d42122676883f78d0e1b1a1e9c64d1d86037475b81791d3e096c3528ea505f60c047558e87076602c414f8861124a21dc19b428387a63b4c76180dd1d6e05e474f8283126e211c42f887507ee3aac1d281791d3e0b4c06e8eb71d860bec752837102f23a7c12d8335000a09d21fbc25b07660af491e428390a60fdc768868707a63b4c76180dd1d6e05e474f825b0d8e1abc7528371051200040318e8705fa3aac15e828287ef214c1e98ed302f23a7c2448eb907ee00fc1ad8e8889133b0c06e8eb702f23a7c12d926d1d560ecc15e923d114a09ba1fbcec301ba3adc0bc8e9f04b60a0c15c8eab05fa0bec7438ea500c60dc4934848887a70f4c0bc8e9f05060b4474082af09c63a4c197428381ba3adc0bc8e9f1d860e9412d8275108a24d4428885d0532495c7558ea505fa0dc49298e8681f30a24003829e81bb3b0c1fb8ea501f249dc422893510ba214406e8eb902f23a7c12d836f095e0a0c1408eab0c961f921fbc3f71d8503e607c8eb102f20b1474f43f781ba3ae407c8eb107ee492c134890b1d560c1c1848e87241a3a049279190a41b05e474f80f9241a3ac2927c6df01760b94156490b81f23ac40bc8e9f056249dc422893510ba493c186890aa49f3ac40bc8e9f0562462c76a520d858e04bc93b8325241a211a925c1791d3e))) (q (ReplayFast.packedGroup 6 0x30dc90c88ef127620cc23081c325e22f841038ac3170a17e42308611187603d40698f0d043e0f243d3818b186a0cf41cd8362a05f2e146208615186e4864478892d105216c481792f7964e0e5497b81d90326183c61f52f7835a06bc9788be0a05f2e146208615243211840e188f1125a22d4477893b11ae16c42fc89eb0c22183c61d8c3f0aa64bd40c5839b03fa080c2e2807d012a30e421d851f083a40bc23a87730ac94bd62a984610386185490c88ef1276235c2d88567083a30e41cd92f38136476a978c5e30bb608ca977d1d712514bb604a808f0059222649d888890fb24fc43e52eb8e1e4a6a95cd191124d237e49f88df0b094a6e3b187670cdd486e3d887b30db21a343804c33a41a0fea467c5d71da122763a3877890831b0c819482d913e22723eec9450ae72464467446198662e1423087dd24362f842b98ac3253631041258b270fb20e4c2dc81b9040e186c3af860b1082310c3c6887f03b22094416893f11ee20e4498919323320f943a392b890830e4c2dc81b9040e186c1f591931072210449f88f7104a251c0ec8ed10efe21fa94dc1b9040e186c2d885ff0c5623b449f8839232608941f583e50206310c61a8c3d0c421c643ea91b88ae7486c5f081b9040e186c3af89e713d609341238c41164e16c42ff862b072623b447a88f1255e24fc47b892d0316064c41c887d126220a461f9193044a1dec3bc81db07d60f9407d874700fa310c61a85730b7a1b0c61c45738f3218842ab85710ae6178c90583bf07820d9c1988343068a0aac154840106ee46e43e5827f0e2a16842ce866f00f610dc016521b8ebe0904122823d1586310459386150b6217fc31581b3072623d447892af11ee24b40c58193126220a461f877903b6155c3a38083243630e2720c78d0f9536b604181da90ff064c61f87e58eae183c3d847dd88c230cc61b83910fba1f94561887f188218d42e085c31872029459383a101063afa43fcb85186e16941c8875f0c2a189490c825911ea171447b8c3912624b6a3f2c4610fba30cc5c28c3725da2f842d283910ebe08ec1218b27074231040d9861524324abc47688f511e2062c0c9893f11ee24b461f88df126220a42de877b0ef20a2461c874708ca11ac2c292cf1c811f766198c37072211845c2875f0fca2f8430d81b923420f7c41c883d127e24b444a8927104a23b443f921906ea310419883fb1b5a09243ee4dad986630dc1c8875f164e0e842dc81d92332062c3a383628fcb30cc23087e5188208fc1d0823f164e16e41218ac3186e0e443af8dad0fa618dc621832f0c320f8419183fb23de443c44a8723127e4a6a6d6cc3707222b0c191832f22291f966198c37072216c43af8b850c2a118490c88f511ee24c43bd86bd11f2227c40b92eb1886189431189e713d61e343618c391b5a0f6461a82150fca2b0c12c83230a6206fc11c80fb023a04841df83c1234605141a1830b187601f4016928d0856167424247e5986630dc5c2846125d6310c3c68dad07b230d410a83910b621d7c30a921911ea23dc498877b0d8630e43bc87470d7a23c449688290c4608ec3f28117164e0e8411c81b3255e167c0c58485259f482c1b34dad8c2a486447a88f7113623b449f887d07221d7c1fd83c9064630d4561821504760efc593833103660dd2230cb85186611845f0861b040e06e46d685a525da30dc9678c410b8616ec5938c3f0726064c30181d91d0220943a3893f1072182c3ec9193254a0f9461a52cfa5da30dc2d281b9040e186c96752ed8b4a06e430d8391234220e449f882511da486462085c30b762c9c61f92df832607626d6cb851b5a30dc96f8c4125cf187497352df970a36b461b81b9040e186c2d892cf8bfe18ac476893f1072464c11283eb07ca310c61a86210faa102c8dc832b0e322b0c0818c3c9b5b186c8d083df107224fc44a892711da36b4621862125e248662d885ff0c5536b61c8875f25d60fec62092df0fbb0c8c5614461970a30cc3af87dd0b1a163c2d29219188217042e185bb18722c9c61f81b30726154c301819303b23a0441288270e8e24fc49d893d11ae182c2b38461253a1f6461a92950f62310c3bf8619259d11866198b2703660e4c0ec882d11ee24c4412893f11be1d7c1d08dad0b0a11843bd5219986616942c7858d0bfe486494e8c35248a310c3ea9294a48b18543af878507ce1ef4900862aa43330cc61b92eb18864bbc92247dd970a48649768c4313ce4b2c61a87d50f1a410431187cb0f9a16843b1870f04661f741568211201e0d241d9902aa597188c3cc8215259608d48d9d1b3251948665c292ed1886188c90c92f1a5ca3102977cc33186e0e443118215253a214411a85a107424a3408b830515860c8c8095219986e49146198c3707221d7c2d886150bfe18ac47a88f712621de43a388f1125a20a4311929d10a206b42ca8b2703b2064c0c59219187d4bb63118c3325da4bbc9738c40a5df1864311875f13ce27ac2d885ff0c5623b447a88f1127e23dc496887d127a24c441492ef07ce30d410a929d10a208d40d68595039207145938117023a0e4c957919903b62b0c016818b03261d1c0418c3f187210bc2b952ef8c321d7c3de877f0f0a30d410a929d035a06fc1df8b2706620e4c1ba52ed8c4630cc61b83e1079230d410a8233186630dc1c881bf0742) (q (ReplayFast.packedGroup 6 0x11ca98bc8cb10214c163029304922b1cdc495892d12294c5612491e8907320e449f89270ef54c4e1318360a6231074237530f80a606aa13ec36104fa0d8a3f5c00f11d61faa986c5ff040e4b0630d92c0a5f30cf48ce821704324be2593c757164d4c2e0d781d8a6071d6c1c252ff867a0d828c9c61b07d6464a0bcc62102f14bee3ba92f78e8e1ed297ac553031615a213ec05304f94b862cf81faa5bf046c8dd4eb78ef61c2475b892ea5331b2c82c4817913e205a465c93f1195473e354871aa33b1e4c92b41dd808a03ba0eac1dd0af60752428c61d047e2142213c557084d40be06985110285138e2ab84e29d6f1cd448bc919122d310e19e846090bf185442f4c3f885a15b21e7c5570c1e1d5c1e74c35839630ce10a8623233a4b1c11c4be1912a0fea5c2c5ad25bd2c9e2ab860f25c1279e0248366923b18443d9485f98664862230c39b10bd07e623081f918864bc45c2929908c207e4621891d106718743e9817883f324740fc875d13ce092c1228b85164e2f840d78207106630d461cc78511eb0fa443fc61911e920ce4f38461123a07e45c2824517c2092c59381af0eba1f6430587930f6221fc3a38833071a30de97a8406906716e441948298c0a034c41491cf043d279e61b89e725fe30d24f3cb8513ce30da4f5d2ef0ef1279e230833d0eba186448e81f90c161e4c1df821517c20f8c61f89e7164e16e41ca81af22a24bdc31a8c3893cf118419e83810f260efc10c82170bde0eec48e861d13ce27ac0e185c3070a0a0c3b282ab051619bc0168755034a0d8a61fc91d0c161d7430c8461071a0e6c59385b9205e06bc61f92f70b7630e649f8eb7104a076248ec91d1872310a620c33d187b0eec18483809873118497892fa958706a40d1802c923f188c0e582150471247662092fb0b6218545c285ff0c5623c449688b511da24fc49e875d03f2118448e8c350f0a247c3dd8be10e06188c12081cb047a2b0c59387090a6230f409382390be6141c2218451187227a604189e58d8611ca48ecc4125f616c430a8b850bfe18ac476893f127a206441c875d07e211841b489e713ca27ac4f483a30f264c0c5938399067a0eec1df8381055208142f485f3042e08541458309060e2f8401681af005e08949848507187a1c2408281070f76173c3c0891d0fc621dc0078337031a05fa984c59f0b3a0e12983c60f0f694c0e3c992fb08c231042d886150bfe18ac476893f0eba07e411e824703860e745f08ac30a624c0c61e861f067a0eec1df8385070217cc2ce8309060e141a982c0d3043d4c0e49e88cb0e12040c3dd85d309e14c0624b85f6a5ff0f245c252fb970a4bec94c52fd86ce0df41b252fb8f2607e423089e713d60cf41df82170432085412a825325f3070c1cd8381070a1634976828b03fe069401652f7907224f411385d70f7920ce0ec84890ef107e641981f925ee1f6420452f783f20e6423052f5867a0eec1c1c2fb07030e042d08382a5ab180c0c981af1d0120ce4198b84a35b4b543ba48f5a35a089a419c1f9188216c430a84610bfe18ac476893f106630d447a8be1123e310c978c7691c814b0e2df81fc9c8318843ea8e40923f1e1448f48f588c207e431181cb046e16c430a85ff0c5623b449f893d11ea4ade1cc840891eb18543ea8c430eba1e1495b48d78bc2178c1df483388c207e462088d7164e23d44198eb7257b16342c783991dad20ce0fc85b10c2a17fc31588ed127e20e423088d117c2081c0d7822511e224b441488ef127620cc95781d7043e0e34096840506562b0a75bc18b032630fc2b8c5570eae15c247ac79308c2178c92b48d783f211844688be1188216c430a85ff0c5623e444f881711ea23dc48d81c3073a101418d832b158614c446b8c3b8b1a3b5a46bcac303f211841ce81c3040201f40a2814701f6040c0698c3d1876187c46b91c50e0630e4361873491af2b0c0fc8461073a070c10081fd00fa011c0a380d31876125c8e2850708b20282468c6231d6d07e661b88d7164e0e540fc861d170a4af45f0861b040e06bc8178c3f0b764b944688c4315860f8c19192bf844e21ce43983faa05f06bc103861b072a16e4301819303b23a044128747127e20e474f8227186a0f8c95387d31885234630d861d205e30dc31d92e518860f8c46852bd986e07e430e8b85257a118246bd2c317c2186c0fc861d205e170c31d8c3725ca310c1f188d115860cbc191901491a31d7428491e90a8614f461c8c3b187a1114246870911a21f020fccb85205e30dc2308c410c2a16c490c88ed11e224fc4968839105207e4593839511ae2f840d781d91d3e062c0c98c35187e0cf42ab875706ca482c2ba48d7a57e11820fccb85188230dc817846103864b0c5f0820725ea2b0c46b92f103f211844f383c9186a4bdc19e804906bd4bc61cd846091af185490c88ef1276235c41985ff0b6211844f3818b0792087c61a80d30f2630ec1cd81a5034e0cf461f855325e215a297acc3725ea4be297bc33d06c64bdc1af52f988c2070c4f383c9186a0e6c19e81f906c60d7c04a92f78eaa09f297ac615186e4864477893b11ae17fc2d8902f08c2279c0c583c9186a1e4c1cd81a5034e0cf461f855325ea15a461d92f18e8e1ed41b086fb04f940be3058b85186e310430a85b1243223c4496882925ee40bc5c28c410c2a) (ReplayFast.packedGroup 6 0x14421f49e7808e279a9e3c60510f2224c10f85d509694f1602680eea7874efc9e0d1a70f694efe3b283410e894ef627693bb8ba61eea9dcc5d70f794ede15483c0a76b47f48c888cf919e464a8d7c5bb235d4ece2ea84b8a7631d743dd4489a742122499453af842a08e29c2c1c7270924fe41e88cd127d4eb62c0877303b54eae3c293a98eba1ef299ac747266913f637084fd09414ca61c99328a74f114428053a58f1a1f6a9d1c49b09b54e860d9839303b546b636191aca73f163c11c539d816e03da743c1cd1d0d4e6e08d8174a73306bc1038224a3b347642b253978bfe18ac10388ed23fa08929cad2010c554e4e8eb88ef0c554e4620e85670966231446d538f8ace475c9c6c8ef0c5122ce300841d1166159a3f9c4ed0e621fcc48d49e5888a27929c5c1c500594e262f98506a70f16cc3175385867e06229c1c49709fd4e063c283e510fd4dfe2ea84eea6fb18a48ec8568a6f707140c453798aea485c1b353778dda1eba9bac7eb11754dce19f802c9037206c45d53658fa64d929b8c76924f94dbe38e84eca6db4aac46085b9263e2e129b5c92103ad4da605d80f6a6bf4d7c3ba53518d8611d2957c8c1255e4d4420d87470ae94d9e37282aca657076c955932aa6cb1da49b1c78d24f94d8643a862ea6bf15fc23753518d861df2995c8f10c5d4b368fe88ed0c5d4abe44f88c10d8611bc2bf877aa53f123427652858bfe4d5a937c33d07014976941928b035210f291ec055087948de08b891ea43b125c2805219897a17da902c70909d947863448438a3ab13443fc51cd808e012c2b7406f80de168a8d7c6070c713a1e0e3802c973f185c942493f8c2e4d422b6c5570ad924ee0e592cc9273185495749378c2a4a7a49ac61524dd24b633f925c9257097c91b49258c46478248cc55323a9243e30a91cc9203083c99548ff8bf63a1a47dc5b1248923de1f491ae84e31a0c13848eb8c2a4862473c261173d239612f921c91c7097c91e48e184b64812114c61b04510a0612e82808c5f1854317433984c20ce219bc261066d0cee130833a866b098419a428584ba0a1214dc25f05350a5e12f8296853b097c14e429984be0a6214fc25f053d108620784208847103c2114425881e1092137c25b04dd13be30b84ee8ad3154c2b445658aa61592316c6150c591ef630c87bc845b186c11642258c360892115c61b04551efe30c87be8f7718643dd47c38c321f0a27ac61709e913ce30b84f289db185c27644f18c2e13c2139c25b04e509b612d826c916323dc458481591ee20523f1c9250fc52216492888489a324dc26848a3926e228a423c937108d231648c88c4902724644094585925a1612460c92d125522e649d88b88fdf24ec3f7489392762302434c93b10d1176649f85d882ff24fc0bf481991262062455c893115522be47588ae903723ac40d480f91d6203a3fec8eb0ff91e2e487878a910f243c4434821921e208245ec9351179125649a8494889f24d422747b7926a1eda404c93510111e2e49c878a8ca323fc32848bd91f6194245dc9010ca1176647285d89173239c2ec458591c21612458c8e30b09125645c8494915f22f424a48ad91761252227c8ad089d206e457844e903322c4227417f903205fa3f7c81b02fd003e3f7800e8fcf1f9c00747e38fc6003a9aec75d11eb1e1410788f4a6b71a84143c25d050d189e30a8626a6b306e4113c61b044d4d5e2d986298c2a18a2213c5bd0c1a109a972c1bf04651f0630c87c0a3331d7c8cc51978c36465a61fc60f187d242e310890aa577187495d46b78c424b921bfc6b706fd49d612f9274a37318848dc51c78c3e471a21cc415087110fe20a843e8e8b156c3a241898aba0622149c265052518fe30e863e8c7b187431e463b8c3a18ea31cc61d0c7115d62ab85748adf155c2b744a18832128221dc4150875461e05c9186887b105421e45018c3e1402320c61d0c810ab613382ac8a07187c28144ff8c3e13fa282c61f0a09141e30f85068fa318843e847c98c421f223e6c6210f990d261348348846f188c11b42318c4608c2119c623046508d631182348f9f18843e753478b824d1a947c763251d493e133924e818f099c06351b78b8246da8d5c62323554d560e582398c4608e29a9c4530b454d4611285d509dd4d3e228853b090d46362d9861503b64ab48c6534d892e137a949c1af25254d2e022809ca69315042404c3f8aae1d4c61f490b8ece242a913c623244d4d1e30e86090a7e18ea463c8f7118d1f2e31087990f9522ce459846e9d571854755410d821a04440165345867a235a9a1c48309021a1c35686c68c5718543155341847e07f299fc497267b182429a84d8a67708fc4685339867a0d7a99bc61b035e089a431c86307f54cd60c5928a916b1e443c7866e913f24b445a4837913e20da95ac5e325694cce3bd8927127b24fc30c893d0f794b8e30e92e290ef249443b5331927e24f4997c7850c320f9c3b087bca49717fc3c2820d07d2492c2bd857910fd4cb60698f02a50b1cc427686ed25094cae2d8878507d2492a994c75f0ef52c9e2df8b2681bb188c06e51bd8c4646f2993c0e9005946f609391bc8acf154c2b353258c46182c2e1823f0c7915b62b68427085a1c02991c6032643064c74052bf8c364afa98fc5830ef54c7636c929aa63710748b85319888a)))) (q (q (ReplayFast.packedGroup 6 0x54c611b85f30b3e141a99ad33503b1486e2008e410f1a486c3b18767233e1ecaa97c21504a154b62f085e3078122763af85b927ea083c41e80a71182062c44e552b85420bc21dec3eb077a464aa94c54f2a421532a93d1ab2a4e08e449285f308b21402a93c59f0392140424fc49f0059549628285030b3e548e2f98238aa4316f4271551f8a52034c7a5551d809a01442b7551b8d864612086d4f9021a477ea7c8237046a07248ef5519a5361f3aa8bc10f2a2b044c0165285a50a2e12a89d27d2a234bac3e654cd8a5a5332a87c5b30c55543612093d8a71b10742fd91c911264e32a85c5f109b1542610a83beaa0f085411a55058b1e167c2425471a8e24d62a81d19910ea3aaaa80c7d50f5d139e0d7949288bf06cc3af85fb0aa616cc30a819327d2081c4128827255647f446f887923ae23c4112821f0ace51cc2738065015600f4098845f0952042421088a31015045622c81150a0153fe9358284a9fb0c2c11c54fba65e30baa7cc211038a08ca9c9c5fb272553de7e48420a6f708449bd51a58db24692a7ac61129e71bfc3d953778b4e180c29380d30c52243c47785d51126475c25b93770ad153c637f84e089ef13dc2a654ef836624e2a76c48d09e150e6a1c883ca9d70a841dd54e98f260efa9c8c7090f814e2e0e4938aa40b1484246844524094dbe290848d26de4e42a73c1170469536e30494daa9cb14f431f54e38b5616d45b552958fae4a529ecc117046d4a569ec863d0b1a163c94a48b191621deaa70c6c31805537e2e08545090d4f662f185e127b249f2320c5c10a8a1902990c60303664c82a6ec207266d536e2a1863ea9b3049c11a54d78cca1c02053c1b9014e4d62a6acaf90a9e4512a69d4d3058a0ae41688f2ca9a7534c78882bf20e1534e15982cb1e1d43867a882bf21c153262d894c8a9a306bc0539336a99f015493054cd81064632a65c5c90c5553262d585b916e9531e3008568a98b1ab435585a2a98717ec2b44e898a423a22a60c5b10b7216d45b654bf912612daa46c687291952f615c82c521c5526ea4d8628a97706cc0ec54b9883a159aa5bc75d0ebe3342a5ac779296721d431454b18eba1d7c5a854af8eba1d7c66954ad8b722304955877b0b060762a55c5cb0b9221faa54c2a105dd529e2e0863ca94b466495cd2b9265d528e400886ca94314c4316549f8b62243aa4ec5ff040e0b2c10f5479a8f211fa61cc75d035e081c61c549b927a23b259dc901167552669299472a92f4efc33754958a4e034c4875493832624e2a48c12723894dae0d9839312714c763c6931d2549486e3c6921b1c821ec43d986f50d1a4a6a61bc399186d3b560d782070b5a064c301936b0ad2235446e91fd106e3b5411253778e8e4dda766c7551d99003e455800ea91f013c07748ad8e0e1c1490188aca91b1a143d7548b8732247ca44c33d07020c1c1dd548791421082a42c33d0ed20e041dd83090fa1520e1d283d0a9034f44279547f868a19baa3ed3b511d951ee036934aa8f3012c9305477883217daa3ac07d090551ce2fd8628a8e3494c8ca43bd877a1f0290dc78d24361f32a37c7190f9d51b62d08238a8d7020c3618488a8d30a2c0165467a32a51961f2820f11da47f49ac54638d1e1212a30c881256223a4467c943119d517e10a919ca61f0cf48ce836306c2060c987545d8eba1de298ec7b30d1a390498e87cca8b71a34a2cc6d90cdd515e3cc83bea7e3040c9f884f0a8ab175425b545385560f029f1c1030449448e10793e29f9322ac4274713a246158c7e4470d8e261c3433754518d1e10f2a27c6c30b6a1d7430c848d088a1c2427688cd0ae650d44a285cf0f75464e1039192a89b03ec11b544b840e089a9c0c1b9270151264638946a5df4bbc3ba544781a6107478053bd919a250c9de54359182227c2c2877b08e606b41c69434916322c449853f9a7f20892a22c459024a4792a21d02f0e4212daa20c56308e950fe4218932a397472c315543d92624a04315543b816e03baa1cc8c10ef150de2ce8486a86b01f4100543383860802a18c45109fd50be8d388b50f5950b62e984b6a8574a0431654298b1a16840fd542780a210eaa12c5a103f9508e2f984dea8430144a0fc693087d50760818228a837111494f54198bf6169c28f841d271d4e4e9c98568a82f10fc34784dea82b08e408ec11d024200b2a09c773206950469eb87b4892312442479374a81f1bb439b540da4a618a2a05c38d0405502627981330e69501e0938238a80b162c2cf81fea4e303ec09992710a0d500e24b8506a8031a5c93053ff8b4208029fec57311e54fee0df8200a7f3160427753f78a1a4a7a9fac3e5041e4d629f9c70909e613c42c093f18baa08929f7c4510a994fb6240841b0acd4fae9e38826a50b4ab494253c781a64f1a9f4c1b307262e129f3c573128a1f02744c41d0c023a242b349eb93d615a29f2c7030f754f8e1f49336a7c3014421e53df88b6479a9eec4ed0fba1eea9edd2ab127d4f662d08232a75b111408193ad127d4dae9b58568a75b227c239485d83962172238c5b70e8e15d420d8475275a11c29ebc5f109c14f563b487d090e31fac438489d913a4a2a9e9c8d511ba464441b87bb0bae087a9c0c20f27014f363ae93cca7a315cc41f53cf916a17da97ac74725e94f3638487baa797106c26c53c989b2) (q (ReplayFast.packedGroup 6 0xece3ea878d0f9a3ca436c83b3053a39043b392f107463ee453d888b0526427a7dcc3a30faa1e343e68f290db20ecc3f2829d066239043b392f10eaa1a441b28361073e3ee4149909f055a42de009802303553ee6008801d03553ca614e87d50f1a1ecc30892f11c821f341d987af0662235c3aa888b1f72427c0fc8f290de23162794cf29217941b62d8852529693ca615f82c105723ca4914906ca13f0eac1d290b69f731d9c149870f14f50ece3ea878d066239043e692f107663ee43d987af11ae1d543878371074a28ae5158a2d25353ee63ea878d0f9a1b641d98371053a0cc472087670ec64bc43278fb9080e0d8417f875507761c041d28a2b145a4692835d101057242ba7dcc3b306e24bc47ac8c45074a0eca7acc39f071a1f543c687e506624bc41df83bb11ae085413387b1263a27343a38a3712f64b544ce43b3853a39043b387d50f1a1f341d98f590db241ac7dc864f105e4464162909c9f730ecc7ac906b0faa1e343e686d9053a39043b382ff1f72555c84f4fb9a91a1a447dc4f5987660a740fc8e410faa1e343e6829d06621ecc46b87af0eaa222c3b38f59213f55949198fb89eb33d6472087670faa013cab28fb9a1e60ae484e4c95804e006407b488b84ce1b94abd82ac87670a743ea878d0f9a0ecc7dc87b30c220bfc44580f51eb207e25cdcad71736034c64a4f599eb243d415f8f629eb30b0416b8f3291171f543c687cd053a0ecc7dc82ff0f5e1d54720859d0b1a4bc40fc888b1eb2427c16090769eb31af490583592466013c0248f59090a0db43618c489f733ee4835c29d03f13ee63c687d50f9a0a741d986d905fe39047dc864f21413d6687482bf1eb13ee61d9833107763ee4835506f899e1532835c2b92005419e35e80210032105404e84850d8628127dcc26b0faa1e343e686d9066239042c992f10c420ff41af83610eaa1d5c3d595572ab206ac11e8fb92536009c20c821b0bed3ee613f89ef06da4392793c1e9013929ee00f80212535222e16882b91e66058480143d7a1ae0ae484243b39c820a743ea84070f1a0ecc3e686d907ae193e348955724650f5e3ea81f9223a0b1485043b38f5e0d640fc83b3058a0b3484f43b3a10a0b4c88d43738d2248ca14ece410ece1d8c3ea878d25e229ec3d987b10e8e1d5c14e826705be467c203838d073e0ecc4f98373141e25dc991899687674bc472087630ece1f543c68a7b0f66530441787b11f7e1bf437f87570f9a1b64aab9261055e0fc41d990c7219241ac021868321ee520a1d9c78d0faa29ec3d887b3053a0b7c203835b1c821d9c3b182e525e253047df82af07e241bc1d9884b111e0f5ca418f27043a3ee21d9c67704dd0a769788e410ec61d9c3ea878d14f61ecca60882f0f623efc37e86ff0eae1f3436c955724c20abc1f8829d076642ec85b906725d642e21d9c33107761ecc87c8371074a55d214ec33107764bc472087630ece1f543c68a7b0f66530441787b11f7e1bf437f87570f9a1b64aab9261055e0fc432783b3053a222c84e429d855e0eac14e91512ae9193e327906f053b19dc14e464fa192193c835488ba2be193e341829d87560f44327888d1116481c915918900060a721d9c3b306e255d65158a2d233d530613282930042467a327c64f0c8a0eac1e8888d240e21dc8c4800506754bae1d283d10cee010c87bc88d240e46227dfc2e906b2101a53dc3311c821f543c687cd2af229ec13c92eb14f60cc446b87d51f7e0d6420382db13f20e941d590f89f7f29ec720876704f21844307827724c20cc446b87d50f5e0ba417182ed105e101c1ab89f92aea43dc1d286731f7d43c62b18a0e9f7f1cec1d58f3321e23efc10e803902fa158c49150f7874a0eac87b4a7b8c1e0cc43ea878d0f9a390453d86d90f561bf4aab95592aed29ee72087d50f1a1f343d7875514f61c3caab4a7b8faa1ebc3aa8747066255e4308860b0c1e17e4720875b0b1a1e343e69261064e102c20382f105f20e341cf86e501764a6c078871902b6058c9a194c114f614ac2928a7694f729ec28a8a86a9835304a5a8a12aaf7009c94d537d8b4e4df2abcc6110c1e009400b826304ce55e43d582f105ee0cb4078557984c600a400b957786c20d941cf81aaaaeb0e941d590f2aae7205c47c5571847a08caa4cc5a7293155be3ea878d05fe1f32ab6c0d3028d55ae157840b29a6090405e821b24cd55a629a8638aacf092c9735561aac2035c0688ae6aacb523436355639dee0ae477a5561955603545db540da81a0892aafc0bd278952cea59877aa2a342841b8906ea1cb45441b890c4a127439484982bd05763d52849d09305863c4a872d0e520e60b54797555d817a5474077555ba4ca03bc9ec821aaab300a4015929aaaaf005c00c929aaaab181c2dd863caaa71aac3b654b18f7252c2aa8c5b10c55553e27885c70c5155362fe8628aa9717f42928628aa930144aa3c0b701e1551605d80f0aa8716cc29680830c5e4ab49d0554180a6015c2b7553f8e8e540aa55c1b90ebe16c41f594ab28fb51f4315512ba256058c7a952a1840a4a8299ac8c125564cd29b0c5b10a564d8496d553d922e1ccaa9dd22b053152fea5f88eeaa7320fc2b9883d0c36040c22285850b9a13baa9bc719237154d62dc81d8913b0f9444e546b8b7251aa99ac5b9266a4662a99c5d309d9) (ReplayFast.packedGroup 6 0xb6e16d82e11abd486e2cb85990b3616246b25131a2620c928a8c2791aa20bb41738dbb1b561c846e0872b248636e28a4c5e70bb645161ac87b4a28700ec136463d8b8618f28a0c1b907d651841bd5131a9460a6a455c8ab0ffd447e2e1824925754476081851b259a08a2884c4450a2613ba878c51909e143a612094e6a1a7049c48f50c98656091c20250ad808a0524aa34d138a4a344a851c50f0a2a345a689c5190a56344a84ac611279d424e23d8689009610fa833c56923a24c1205fc183017e00b2812c5af0c5d3f2e28c87091f961eec2bc857f0c524ff42764fcb928a251c2b9928109da15dc3144fbf8e1248143b093e69e5f012c344847b08793ace8aa910f0e56454a720c6df0d220b8c38048378d8631d2334c2e1009e03da22fc6c3134d0a7672087630faa20dc3d7866908be1e343d9860f0e8e1844305829d0f9a4bc4759838d073e27cc7898f2e9d67101c19380190056009c32c80f724660bfca968349212607e241bc8370c2219a422f86590cce1c0472085e31d66182c20a802b053a1d9c3b187d50f1a1f34978882f0e320c9c8e1840b0692091c8a894d49d6720dc308866908be199c32c8701106e183c334845f00561eac2f1829d1c821d8c3ea92f11d66470c1a44f13941e265c86489769d6700ac00c81ab082a45248a190f11f95222e1a48364906f222c41b866908be199c32c87d5073e101c1938700911720dc3c687d50f621884334845f083239042c985f7082a0064333802b004e1964010829d0ece1d8c2ce858d0f9a4bc444583491d6643a43808fbf105e086c0d5835f204a0cb41fe8f12a04b102c120809d090a154438c8af92289222e3c687d50fca1f54310866908be106472085930f1a17dc10a88370f621d1c33386590e022a1c203832d11152a1e1a794ea9117254c50789c1132e3b544bb48378f1a1f543d886210cd2117c20c8e410b2617dc32c829d0f9a1bfc41b888b076e0bfc2038359150e07e2797ca39131e26dc9908a8a950f44241629094906f1bfc334845f0032196491986ff0f1a1f54310866908be106472085930bee1ec437680190056009c2d08837150e10241a783bb2ab53c4e8339024950f03bc12081610436101c46ec34f077520de3c687d50c4219a422f84191c82164c2fb82050f621d1c20a802b053a1d8c2d0858d0f9a4bc426d850903f23c4ca69834f06920c6c20487e506aa05ac543956712ee283c4cb85b90c06064c2b488dd0fbe20dc9f4821f01a2256a543c2150e0654bc0ff807d1e5e1c0c51c89e1136e25a40dc80d1028e20448fe88cb27e21c645434f2f8b623cbc3174fb7922e23ca797d53d11e53ace9738245043519a614e87d50f1a09a413182671e5e3acc3348fb71e2607e27dbc017004a03cc7db84d50f653ace85182af1d65428e133826304ca1f54196840b05de3f0e0a5830e9e5f099c1318e410eb616742c687d51e5e19a419682ef0816101c126815b02c60e342408a1126c2280a334c1f904ce09a41dd866904c600a400b80250cb60a7472085930b421f543c686211e263edc3d987012ad60584aad4fb7802e009430880f69eb3005c01280ee9e5f099c1318017004a09a414e8eb3055e03bc7894eb384ce098c00b80251d660c6c0fc82f105de1bfc0784eb384ce09a41dd829d13ee07e47598269053a1f548a04eb384ce09a41d3832721a5117e7ac875508bd193e8e181f888bf1f543c68f59213e1f3479784070816486c30587191c821d8c3b390e92aca4a148a8854708be193c3ad87af233e3acc07a90f503f13ace203838d081607e487b90f502b602ec07b804d1f6e447c8988fc31d6644942b1846918e53ede16290a31f6e42b42b1911ca2a316742c69150a50b1a3c34987ae88bf1f5479784070816486c305878d0f9a1c647ac909f1c821d9cab2859d0b1a117c8a8c48508fe05a42a6445f8faa3cbc203840b2436182c7ac867121d24bc48a88247048247ac3618b8d08be31ca8d2c51f2719117e6248c7508be2cba8a8c7d50f1a3d6484f87cd1e5e101c205921b0c16178c72087630ece193c2d0839f04a21d54a808239233e0c2c0fc80f5218d4476643936118e54406880909105a23d4a88cd08f05a23d42880c2c505963c8a327c7670ec60d643d786d9233e193a87bd0f705660b1483d50f7a1160ae486e50f5a1ea3d341628f1aa1eb0b44165908aa1d31e343ea87e49e5f0c9c79750e59e560dbc7b250d788ba108284fc6110df61eca839c04701453cbe0fc8f591c821d9c3b187d50f1a1f34157909f234a435c19580f49e273c4c15c82d11e5d3c4e83982bf1e25435e3ea909f0d2255bc86350c98366524a863d0bd21020b447a050bd857e0ae47914f19857e0ae478c4f379e6e0b4483c50bb86ce06141a450b99e1a0b447f9509f8faa1d543d74f599c821f543c695109e533ca415f82d120f93ca679d82b91e390ece34887ae853b390414e87d50f1a1f3479486d90c9e1f9419883b305fe101c1cf909f07661f543c687cd06620bfc203839f071a099c3f288d71eb24c743d8874712ee265c9908a0ea13f0ab4445801300461d547dcc1ab06c90ece19883bb1c820a743ea878d0f9a3ca436c864f07661f9419887670ec64bc44fc89f7253646943aa87b106c2182c1c6839f18b2311462e8b8918be2cac29281b3250929ee0a681650a01))) (q (ReplayFast.packedGroup 6 0x2f94563938d07d635e462280b70252539e0398388a6b3091c6d14d359bae187c2cb861d0c4616246d1825101d6058c0ad8dd5090e34d42368c7518e2143463751cf9bae165c30e86230b120e7c6d182511ba2058c0ad83a71baa121c69a846d18ad45460838d6f8c4218746b1c7db1bc131e605b81289003041c6aa82e505ba376c6e782a510020b946eb82dd18f2373a6b0c0630d420a1263cc72b1bb5200630f86210e42473c6ee44e388fa153a16dc3990711041e08382e105b60b8c6b782a509c61cac6b644e38c3e188439091cf1ae112ae1f58c44820f45442f485e70c46041c6ad880100fa138c0c5835103d20f0c6b084ab07562f9459581af0b66075c4138879171221c610385ff043d138e08388011ab6454415785970b3218742cd86230b12358c1f884e304a204ac19681511abe3534058832510d648ac14b83a71ac9138e8a881071002176c6b182770c3e179430e824709c635ac438854d0a9e11e427048718c3e187437f854c89c7358c30f8871064e357c88e84e326b2146c2938c78a6b3187c30e8c830a2231f2271c5090bca176c2c484e309b6424c3978d6ca23b187c30e8acf0a322b4a438c5090c3e17942ed80a100b601a40368d4d1aae21c46af82e909be2be2438c13710e1358e30f861d0c46094c12a81f3013605a40b38d631ad6357c1fc895198d6253e633851318c5200608388011abe356c15785e90bce188431182f5129e35cc88e8d6307f225441a883c31ac212ac1d5873b17ca31841e8888d10ee52ac19b49519ac634bc30e859b0b12353c0ff81d3160e2cd42ff8950a23b041c6b98d5b04f209dc2f485e70bb616241a58357078635846a7928b075631742b186ff24c235a24a8cd631ab617a42f385990c42166c311895106a20f0c6b084ab07562f946308b2b0b6651f41c28c4492a317a42f386210c3a188c6a781d3162e2cdc59a83c112022caa4a7cd2f1ab617a42f3859b0b120d641a9835d03fe358c1e18d611a9e074c1d58b2a9003454417485e70c3a166c31185db0b121ed43d9835906ba100c2b8c1ff04a512ae6ad85e90bce18741e1894f1ac1041e2f485e70c3a0bb41738107095615c440083c31c3e253e1d58c5e8ae30bb417384ab020e45442b888010c3e17a42f383c31c3e0eac9c68c5b158e058c0758e2b0a1a3162400c5e70bb6528a2b8c2ed05ce12ac718810722a20abc30f86231afe052c05b812900b601cc6f38571223a4d64a73895106d20a044298801129e238aa73c62129ce31829acc5e90bce470288ec61f0c462fb428d81431022204c46588f31b0718b431785c726b125462f485e71c460e9c1f583c1188915c61738d7f029644742b889512956360a4a8d501158e253e1f48e228957454430f894f12a212ac88e85712a7a360c3ae88f72a022b1c0b180eb029631646c2850d18b554062f485e72a0154f62b894ab22394d662bb84ee8ae3187c3108c8515aa058c075814b0ae231fa88ec61f0c462fb455b816301d6052c2b88bea9b07187c5628c4d02c603ac0a58c4b0ae314346c244ab92a2253c176915104f209dc310861d0c46176c2c48c8b17e22b4c0b180eb029631f45ca8d891b0a129c25582071b0649843ae911d18a20fac9ac883b10f2087c0c58570a23b188c30e8bf10c42322c2f485e711ee540462f4951929e041c4a8911d29ce54463ae88f6a9cf083c30f86210c3a322c642851b29ce23b48fe83a70451539e310861d191653562d8862ea8e7169ca39511d8bd2179c310911d0782318288ec2ed0bd2179c30e85db223a535462f511d82560bb413b82630c3e17a42f385990c3a166c88e83e307d60f0462a8c5b13f231141cc851b070a0e2419f828b005a02dc072854d1b09447630f85e90bce44742c18761045647f447694e718b63134a80c33d0785539e2bc851b0c5d4476a73861f18b6146c2f385db0f6a1d5c62e85b10bf644742eb949aa9cf17a42f385db29a9254608382ed0bd2179c31185db12a22f94a6ac3c329470d4c3da495185da528a4a7c10705da45442f485e7129e056c4a891c1271a528e2f385db074e0eac3da83531c714f3e30e862304a94e3630f862317ca040c62d52eb820631324a8c2ed0c3a188c9758254929f041c05882ed22a20abc4a783f1271a04ac89883250da621ac9158951052d4e368a88107129e0bb413c92eb0266351c390872b1a92490c6a252eb87e202c415785e90bce44c48e086d3158e25461d38e50929f0bb42f3861d0c46176c12991450bce166c2ed8589129d041e17691510c3e187431192eb271a041c4a882552292058c0758dfd1c120fe498ecc6b18ce143463249518bce166c2ed8589073e253e98e81fe820f4e341768e1104ee187c30e862302b607a412a93cf01ca041ca418d7c820f187c3118107129e2adc0828ace929f187c31180fd01fe2fb2083c3f1055e187c30e81070142016c0368de510e204dc2a78e0890e30fc415785e90bce188430e8ad515a62a9c19285ff10de470442a8ac711f60a02083cd930c3e188c2c484e329462adc4a88acf154e253c5688107031e06544388324a94704dc704847d0e5638329e7c15b215a35f4a468e09026e4f3aa46c61d0c3e1532a41c06902514f3e30f861d15a62b3c2868acca71b0bb4708861d0c4609440b1872d1c114c761ae87b4a5d70b6c6fb82e71ab5) (q (ReplayFast.packedGroup 6 0x1440082af03360b946b893591ada19dc1378845249a0ec61d883091aad0ec6350828500c60c2c6a6419b800a02c418d8801020e0be4157819b0762211492680b31a92108e0ad8dc083370abc30f861d0762211492680b31a9239cc395872d1cda138c73140b38c3e188437283090e360c2c34d86a900161cac6c4953b1bdd002e6f6953b1b0d001605888010d9e0014172800b01661c840cd8d46816702cc3908d468763096c138826d04de34f401f86770cfa1fc2059c15f0165066e30f861d0e421c94059854f08fa39a2005c2e5001602ce39387211cc1002e157803504da21343fe88a901760b94005845d01665234095814f010e1c8402e8d88816700d430f8623094603ac26480b3010e1c8402d805d033502ce01a861f0c3a188c09980b304a2073c044872100b6066e0948d88816736ec6da867d0841002e30f861d084603ac2a74005900202c4367886f0636041c15782f1000a2114426924d245622a43fe800b03361a0c02180b3076211dc234847b099e108a23dce092316392a23bc61f0c461084251842308ee04ac099813f1b0a02dc094805b00e645446f54477810e1c9c0038e090dae0a6a211c61f0c3a151a1d8c07d0c3e165c30e858908ba1204267854d0256058c0a7808700ba35da059c2af0336010c34186ed07621c9405943b1855e1c9c1d884cf01d6187c3118e091a861b5c93a829b1b0a02a4a4143b18c3e187431187270a8e38246a186d724ea0a6c6c280a9016b0524a4140b38336117421184210aa6180430984770dae0a6414d80b501661c9c25b88bf0762176223bcd391c1a11f4322400b800a014426a868f087a11ec392800a800b09b4002826e80171a3c02884d5087a1b8c36b84410c3a188c422884b2456208414d80a90006002c44381a701e204ac19283f10e4e094c6dc8f2f08ee350a23dc7250dc61b5c01a847b114a09b223dc03504da21343fe872508f61b8e70684770c8b1c9c704447b88ba014414d80a9000e021c09580f0833738148c58e468017014426a8441087a157c0058d3908f63832005c299053602a4005819b01e204ac1e48324800b1a0433b86830c8e1914338802f0006001401a803f109e0a6c43088770dc6366472e83551c760eac19d46e389aa10f444386e31cde3cbc6a548879a6611ec6cd486f84b60abc437886b240e48ac138826d04de000c01a803f0ce2191433b86810cfa1fc4172829b109f38146c98e1909aa15aca6747f1909e39a2367c0b10636200408382af05f2188430e86cf04de213442388a910da35d43f883f10fb51fc630f861d064a1c9c0958d6b0a9e1534263845d094635a402184208d9f1a046b987a51ae902c62cb85990b3616244438d7f01620b746b240b1900235fc3f888452456221c15786cf1c0202c493c8d81060a3952058cde7055e02c414d86d324360bac72846cf8fe22114915924d055e1b3c36b92750536001c8a88de79b020c046f44d7f910e388a69ac06322a134be036802c910f17a42f391c1100234bc44382dd0fe221149268d7f05f60bf46ab8d4d00c60a02443cd2f10020abc6af82e51c6219f41378845249a221c6f38d351aff0da42558d678c42188c1f383e517e534d641182810d4a018c719830b1afd30ae30f86210c4630aa443c2af05ca38c433e826f1096221c05d826706120c1c7198d7f1a6a359a615ce1118560f9c6034e118c3e18841f483e51999367630f862119e20fac6574d678c3e359c6ce938d18b62b1c2748dab02c638aa6cec3690c3e18841d28e1f06fa0cfc71083f3072e073c6ce83e9190a2864081802d01ce2b526cec61d0c462f9c4e08405005a039c1284d6785261abc38e8e2c9a9f0f9c1f48be29a6b179c2ed801d051612ac1d28e1f06921d043da44ab8c42188c5f284ab18c134be4008107055e34bc6af82f11bee0e9c69a8845249a48ac8c58e3305320a5c325800701620a146bf830d1bcd34d612d85970b32166c2c4827104da34f46b3803f1c6a13543718d949a5f20046ce8d348fe3096c157827104da09bc01a803f0cee1a0433e953d109e0bac6b48d2f1a9e1fc46b94d9d8c42188c19386cf074e35be62a8be51ab70f8c630484f9a8e367473a8e5b0fe315ac84946cf86520abc30f861d1ab60bac708867d0d9e09bc42787f10de6128c38f854d1c1134d640082af1ade540469a8e0d0cee09bc422924d060a35f41818d611bc954ee03182849a6b0abca9d80fb24f20c0c69a82eb1aad34d669a86d31bdd54eea9d9547060a3622aa3c2eb060a3532a9ece6905d635b2a9dc2af0dda1b4c18183051a6954061578d711c2a39b41758677074e39cc13786d32a7535be40082af2a0235c470a82eb074e39cc369867d1add54eea9d8844aa03187c31086a90e3619543634d359a6a362433e83a71adf0a64452826e9a6b02c493c829b1bde218433e920704dd200608385e90bce35544008dcb1a6a35bc6ee95011b9e0ca418283c11ba235e41d3938d158d54069ac831b05e14d66354861f0c421b6438d4d6f9b960abc6b783f1064e373c9ac8dd090ab215414253598e06187c311918b062a0c4491580b700e621ac094812b0649473e1cd8200a2a31a941424d359a6a20040838dcb0bd2179c8e0862118c20e9c6e84d35820e20046e58d5522a2179c2f491c10c3e16642cd8623239e34d49ac8dd1074e) (ReplayFast.packedGroup 6 0x35c691986910f690dce02783729adf00140fc83cd078e2e226b6c16104a935ae34592289abf1cec19d4d559ace357c1628d549acf0b441658dce9a7b0b1c0fc45e5833634f46a183f11ad638dc6ba80050bca176c2c493cf02d6399c6b38de106ae0d649058da11cf64a2c72f84db043a158c2548bd09ad735d40028d69859607e26b3c2d103f1359610793369aaf16d48d24d4b8d1635222b8c61d0b36188c2c485709a9301249194d3d833634f472c4d478ffa21326a2c65d0e01350e6e3819b87e2066a69ec3f31c8934ee35a82929a7313640784d3588fa0282495c7510cdd23965528aa9156a52ac55948a58bce176c3da488783d6094a437c661051e00b2435c6af052521861519468909f0a9417848018bce188430e85db0fd31f6c3d84739820635da271c6210c46138c39c80b30017002c611473989c618843118c0119821b4e1f48ca885371b4c14d46d7833e4e1216dc5990b360b6a255ce59080636c2211c7091cf2100c6e043b18bd2179c92b42e3808e0282056d4ab16f5001640083f1000a032c2f485e70b32166c19391c105c60bbc0568e231bee22941d384ab12560e141a88d94815b00140658801064e179c2f491c105c60bbc17a842304f209dc13183f1055e16642cd83b1064a21ac9158739015a213c087811310de197433386d9005a0c44149833f070902b6192886b2456380471f80ad2262239436b83ab1caa38e49ac83531c9a1dcc72b4739914a0d2c7008e3907562392211c61f0c420c3c2118314876300140658801064e0b8c177827904ee098c17a85e70bd247042f2812b025e1ce41d880c91b020c5436c886e8763200419380050196179c2f491c105c60bbc0958739080a04e413b86210c460ec47008d3900d23c9c6c9821d17122e5c1f48b7a8e731874311839f114a09446d843b1800a04f409c812b0196200419382e305de09dc2f385e923820fc430f86210c3a188c20287391a76392c0348f271b2e54a410e892b172e2e545bd83b117251ce630f85990c42166c1d387e90956318462d838507120d4418687091b3d0b8e44382a310020c9c1f88005055e179c2ed88611c461ce4171914490c3221c1518801064e001415788611c460fc439cc61f0c4637448a1884710da1ce41928d81025604e409480691a75218644382a3054a179c2f491c1000a09dc13c82e310c134ce1b68b8690c3179c2ed886129461664310861d0b360e1469a8d3d1a66322c630946718a534f662e8c4f1a62322269ac6210c3a34cc5cb8c8b261a087459b81a71b2d34ce2cc859b070a18746998d312956317a699cc4518a2492c5c34d318ec24e02430ce3f04ce187c310861d0c462fc45f68bf317ca27044308be3265e251c940919517de34c471c836d1bd20c243848e549a63176c2c4835106a64a2a430c5990b362182443c2a3054a179c2f4880123820c9c00280cb1a62221c17c4d319002179c2f491c1114a099c2cc86210b36188c6998d3517e627041f38d3117c534d669988010bce17a48e088a504ce1664310859b07ca0fa450c8d3118a534ce40085e70bd2470445282670b32166c25589f91a630e141c48341051a467a452c6210c460e642558d6717c60fa4629488784ce09dc13c82e3229221be2cc86210b36188c437888717e627041f3886117c5221e2cc86210b360f941f48a1910c2314a437c5990b3612ac4fc8861870a0cfc1a09238909f18843118ab715aa0fa456348018bd2179c37191c101691fc69358d348dc7066c72c46cf8e1214646e0816b1cc5192e3848e7889c7188c271861387c60f841ee8bfe89c7188431184e3196a0f6c60644e38c42188c1ec83df183511ee72283f91c6d0ec62fd8900816b18843118d6f0c42188c05a8be7020f0fa463640b58c42188c1ed83dd17e502ce1f583e7181d02c602f915080170f9466e40059002041c15780b10636001405a803504da2114423924d245621b400580b305f235c49ac83b11ad902ce08388010162001405a82af006a09b4422924d2456211c436800b05ca02ec059447780be0a1a0cdc6210c3a1f6a059c6210c3a066c19283f101661f6c73c419b8c3e179c31185db025604cc0cd812906160c1c02d8df11caa0a041b8836f1c7a390c1a787b4833702cc6c5400b8636096c15782f105de066c23d847709c61b649ac861f0c42187438d869b001647cc3978deb099e36940b1854c89c74d6403e861f0b2e18742c4861309c603ac0a5814f090e36dc322cd132146320a271d11d09c5184e095813f09c7188c30f80b70252016c36c86210c3a1c6c34d82851bd6133c27b44779be2017c142864b08ee0a6223dc61f0c4611ec05b8073025204ac186832507ea395223dc47b1b1648c423bc3a71ca9108e36c8476833738549ac8e0d23e637941868e011afa0fd40998324816b0014058831b1002041c0cd82f105de0abc2718e151a92108c15780b51b1649e46f880450c3e18743098e6d0e5e41bc731461380da028423e8e63026e447205ac61f0c4602d2271c61f0c464d642718e0d1a8a184c05a8d868c274d6493c847b1bd9138e33b826f108a48ac2718d390c2634c491883a71a75184e30e872f001a133c0a784f689c7187c311847b0c26138c05ac0b70169184e30f861d099e057c2a644e38e5e38246c292791bd511ee36c861f0c4211de35a871a8337))))) (q (q (q (ReplayFast.packedGroup 6 0x38ce3ae87850e124f72718c5c10a7218ea5d8c3dd07b22ec2716c1cb046d38ae2c5863a9c4f046c38c85049c471c2428787329c4314f431d858b0b1e14042f982309c3f1804a5c4e1d8d862cba70cc3d907ba3032515c769145538562ff947c9c2344447594b9baac22e6a706c5a91d1138262d792da891316e424448b38b5222ca437c26510dd02ce1f080b29c0b1a1c9214e01808e3c9a6fec5fb26f937de2dc93288fdf16e49d045558aaa1fba0bfc55502fd22be20988ae892b104c24a481988222062227c411089d15ae349856a9be71aa44174df18c1255a26f7c1bf2ae119a605d86689bdb16e4a71427184b609c26f5c5a70bf64e3a6e7c1bf1b9d20062dd88009bd3170cab34de7848a4a5261fc5bd187d37963c283dd275137863c987e49bbb0d149474ddb904a4aac3ef9191113224cc97487c09baf1c24a9987be893f14142818459093d3746313852b11e6245c39b4dcf847a4a7227ec513088a13b2061c5f7018613f2462c7691dad12ee29384bb118a51ca6e5c2150c461e4c30885f69b8f08541184dbb847606fc100922725d936e624691089b6f4a1c1f983f52025368e20a84170cc219642de8da29b6b0cac2024db18cc219643634daf882a106499e4dab8b76181c9414da98832105c29e811b0a01369620a84170cc219642e085451b471b1c23f4c9b8a82326a6d0d175224a1c848bb4d9d8bea1eca6c6c6c3130d362e2fe906c9b13105420b85c509093606a8291da9af33c6479b4d77864e101a6bac3e90f7a35c62c182269ac709ac1698f289aa31e4c3d94c978ed2325a6a6c7930bed350e1f4941c997717f4286848d297e51ca462c8c511e5326e20a8417013617142404c978386168a615d499044d2fde531841d14d52b8e5428a7d083a2a3256bc3952a69229622286050b6e10740c9856711662354465936e902b0a84178835307752006303856e8e7303440698bf88ad715ac21f46e38b861ada367c3e52619192e75585e5a4024cba002c00503f116660248d70833700140cd81f8895717242eb92c0884716e495c9328833702d40cd8d5505b615c42558407080a02ec002859908461e942f244239b9e0b6c6aa861f0c3a128c26784d50846389c341804304e62134454919b0842145464145e584ea0d9a2ccc2c51aaa0b6c2b886df0c3e18842cc8ddd26b21c6c6eb86530e5e1c0426784228b330b6c6aa861f0c3a1c9c211816320dd15c62b882b3058a372a2b8cdcf057237da255c4ab016a00146b781f8895700140cd81f9016a10046cb42db85b60b141698e3085b7373c1668dda8337066c16d8c470c3a31ac3118be70c4252ac636444180a21a3c22042db816a00140fc82db1aaa15c46e782b905a637dc2558e308ae302d400281f905b635542b882b3059a372c2558dda8ae30014271c2c503f112ae1d8924e884736046ea42db85b600140fc80b5114a48cc0278053009215c46d582cb1aa10b6e1ac8800816b0b6c05a86e285b712ac05ac19b05b602d43108c6c816b0b6c0cd862317ce0b6c0cd8423076202d2211c5e90bce138c1e082ff05fa18741f58cbf0c3e32ec38485191b82362c731810302d62b7216dc5990656108c2f2881505b61b3c1f483eb1b3a2b6c39c84030c962b8a367c81505b6188c3678be28bcb108c2cc85e5102b0bec6d484031c391796195862105b6179456b8bf70e720ff46158403102930ae31082fd1bfa37941b78c5297ef2bb41f28ae08e731ce417e8da895af187c3108c2b19e11796310862317e5108e310862308462fcc5fb84230bd2179c1e082fb05fa0ec419586210bca100c39c8ad715c117962f485e707820bec17e83b10656179440ac81515c52fde21185e90bce0f0417d83b10c3e18843678ccc95af0ffc56b44238bd2179c1e082fb05fa0bfc1d8832b0c3e108c1f58ae3080637043848c4c95c7187c6c692eb1589108e30f86230846301c367c6cf102a2b5e2018daf06de369240ace4506de37ca367c3ff0bcb0ff46e34599800a187c2f485e70c42187414a83c10b320cac1d388150d9e33dc5758cef19360fac0818cb315c61792367c0050bd2179c14a83c10b320cac1d3881517ee100c56b82bf0582187c64b8ae90a321b3a64bc5310d9d192e182830105b6192c6ce4ad78c3e188456b8c9d192e040c3848d8d060a39e25fbc5e90bce0a541e0859906560e9c40a80050c3e18845fb8ad7193a325c08183eb1aee2b8c6464bf7800a0ae416082bf1b4635441b98dba95c70c0416d48158636001430f86210c3a166c311858918362fdc60a8c1915760b0415f85190e121ccc48d9281102a463c58d839f0d9e100c100807d028d1b3e30f861d1cce39dc8378d748b3317a42f38295078200142cc859b03f2138c367838907160d2c310861d0572358a367c005033607e42f485e7052a0f0418183010bca0e9c30f86210c3a188c66e8c0f19b6335c08186cf15c5179615c82c1057e35e46c483731a9911ee1a883be8337350c0cd85e508f5367e13482670785366e3b091409b331bac3374d979b560b146d14d9584ba47ca6c9c15d065d361e0ae947a9b0b01b404e4d81858a38aa6b7ce37058a37822edc15f01dd066e0cd8d6f0bd2179c2ed87b1069e0efa6bfc267055a199c0164d7d802e03da23dc19b08f522963488695114917961f885e502c24f3a6b9c6952465) (q (ReplayFast.packedGroup 6 0xa9e15383c29a87083c6a152998d864a62aeec22b07f603ec18d8174a4d30cf494692690715550678c901aa8370e843be9032a39b488c41e442f885e4734a8e954100b1142e285941aabb749b49ea55d9867a46741dd82670fe9575e0bd88e6abab49b494655d3802e49b2ae8c5b107c61d740d78ed1095656fe47695bf10fd573e2c885f6ab9b0e54a68417781d605da715c6090a6a38ac9c155cb8a6a18eaae4c5c30c75571e2198daaab8b0fd439a55c18ebe06e4ae055c389320aac37555c186ea220494088e9232e56fe2e5862aa96b16c4a5a4a9d953a14742978b68953b2a7428a8aa0ab7b1c649ea55bb872a4c2aadcc5d30965236e29088daaae30f7c0dc9570ab6f0a84a965439a3421d7c1c89438ab6b1d7c1ef9222ab671b0c63955b18ed24e32369c3eb0da556be3618c6291b7180420e86c311b556a6ad4857b1e6d56a61ed95a8ab5b12842fb55ab8b02089aad4cf370b064512ad3c1b912794d4e3b59352ab4b2c9c69555a38c3e11442ad87650b4556861c88c50ab3f1da4946559d8d1e10e246dc5b511b5563e07d958eab371bb425b492b8eaa24aaaccc7470dda46d2752c5b50c0210742b2877308dd1a4e22885390b823a9423f86932afe1ed2acbc75d0c36083c1f4878511ee4ea407d89412376122c45c5595863e39b2ac3c7470ee94c462909310a3c347845b248c98a520354464957a90e7083c1ed887304514d7e2e085390c7147b690b95870879236e2b288db23ae22dc494935ea28b47b43bc46e987be55945a844a18f3245141e086e90941564e28891c8ab2304043db51e1883a4782ac7c31b02d956363618df6a4e716ec9395249882e4922ac5d223119d56262328584ab0f1a3c17848c98286205c46455858f260f048e182ab0e0152e630086c3297222cc8eb857f12524b72ac1c811028556069b28caaa8f3249c96e4ea58a7211442e094791d4955fe347868508fd55f624e8711054a1baa44cc89907f54ee61ca85b90eba0f8c9dc450588a21412abdc52901aa55e637884b6a3ff47fc0a151e1a0864784826506f8c3641ba2bec57d117141be24681030a2241bc112857d2aef22e441d55758ebe0e443bc557186464afaab7c89924470e5446092ab256237dc8cc8ad705120dd41bc873b02fa488aab5c3e307be334aab4c7fd010d559e3da93bf233d488e19d92231b29559619e94eaa443214c910833aaac31d543a8926c9daf47f48c88ed6aab714ec8ac5559a6ba3442aabc48d11961764aa6c57d253d551eaa38cdb07c633daaa3c3db07d23442a9ec283052554d6330866b0eda39baa94c6590cc21b12a80d4c50d89538e365904c8cc7196c33186c693d716ac4f554d783860e22a67d1910f81500602b9400a97f1b0c98d54a38d8610748225499883a2d62a46c08318ad4a169428438a8f71d743c283e9266548b632a922ca8d351841f58374a7731de449391fd23224ee499b43b584be09841da50bba1760d82a16c76b0eca467aa12c7430ed950769fa8c52a7df1bc419080d51e9d4f4632b94d6a79f1b7c15653ab84c6099c17753a78faa4a1a9d0c75722394e3e5998393189d4e3638c928ca70316342c78384a6fb01a404e53718fae4dc29acd35920694de63af875d18a54dbe34a82e724514d667d881d31d2d4cf60d793e2a65316242fb52f78d1a1a3c2ba52eb864e1012974ce5125d94b8603e817490371d2c40d52db8a1a5532053c3eb014d4b0615383c0811b0dd41bc833b0d4e0232467c83d119d4ae61c9875f11824ac48cc83750e8e0cc41b15295a1c60b14840528f88b2141a943c78d0f6549e61508314a4eb1d74875525785420c4271dc0c1062d141671d850524630494016521b84ee0be28f9c3e9275547c618b88610629476624293ef0905473e11280fb0a0d46c634794cea34b01b4050519b8a3e10748ec8628a2931c643e885f12283140c28384510aa11b862fb86e122814516310879923e20f028a0c7190941447688e928aa2630e4c985511d8b7a4de288ac26306bd44463da856d8b7a15b2887c5fd2a1d442637692f6a1d706bc47a50a38d8650d270cc3df07b632d2309c6131c32306a752c5c10a723a92843c3e3127a15ec8f7506f891a040c11293d109dd245648a877aa0db49b43e84f19863e07e2768d1fd23223c62053c1b303b2029c41285d723223b4279bc20f07b64afa797c9111226464444987bd1e4f1724a16493d8eba0f8c1fd92bf112a175c49e4f1987c63b5e9d485d7266d218e1ee88631bc93ade887863722293ace1ed81af1aca46c41444e898b720e543bd48c7918e246a73dc7d326c539e624684451c6539de84682b921bd39d687583ab227d39ce3af875d198139be20b85590b4539b637887329cd30384073802c9ccf0c0c3e84e6382260a2c22a4e6185f60e2272ec3431cb9397e7a885631dd939760de81889cb7421c16991209cb31634a124e5790de0a4a72ac1c100f539461348265070d39362c592e088ab115403d4e4b813636c46c44e1987b63862723c48709021a249304e4580d201140504b038a5214942878b029c87154c30088b8935b26b44d7802c9c7f26744cd802c8efb1b0c5c646518eba3ada046d23b0ca1022e045800101191dde0e191ce8af31ddc2bc877c9c7b0d9c1af8741069138ee08f91c69c73070404981fa9c6f046c71ac53b274d) (ReplayFast.packedGroup 6 0x80c2cf818b27d9386679b85411c32404c0dc95dca05b23ac8ca8bb8a0272e9442f831b02ee0f346464f37976e2cf46564e1987be2e9465683cd191a0ca40bb4bb5976a10ca658c3f3044d2ed62d885fd0c5623b48fe8b0d188a46845c44b69977246846584b3da342494c4754b0d813617143bb46e987c6386221ecc5707922e32219c4330dd2182c8f4843d161e2dbc3ae8b0d176a2d241c883e3040e465c42189490f821c0ca3081b9257e0de41e6831b04fe2cf415087090626046c5b44bb5aaca586a21ec60b23d210f2374c4330c1647a437483a3171a081c79b83cd176932463ab9272976b07e4ab28c48961f1adc2c68e7a8dd30e542dc81af0866182c8f486e9161e2ed410383c929a233940c58193277233845efc74724e52ed65da935d17992c3e21983950fa64d94af046e987b60f7c1f1958119c910ce3748b350dd22c3c2198bdf0fb641025efc3e32ad62f7c19e94eb079a329a219c39508661ba45878c91205a49a41d04c9187be0fd49348baf0742404c1e68329192149a63c9833d0ed24f54a7583bb24d20c2c17f81cd25c257644db906d879a2892587c6e9172a26a61e48c5e8dd341b44d48433161e1f6c374904096734a4c3bd46e987c61ba458a83cd16852c3e98391f9161e4c1c47691fd0f2616c459c83df2b824a848cb5497840a0efa59ccb0907420f346db832916714c1e3c9833d0ed24f541dd926905fe0c2c0e692e112ee5762970c09702da013402780512c2e3814a82506d935241b2949c7250f81443e3c68e62961f16c447591950c562c442fe8757084e2c3a836cb2b07922c1a5b6c78d16da4f52731c76927aa0e241818db69c4f11447134ce9812207347314bcf84d2099c1dd49a9886633a4ae883950b6226a45e787db2ba20e540d78b97261a524c1e683f5194a368e1949020979f06bc3ab83cf084e062c985893925562f54478910e935316c43c983a320da543c88788eb232a18bc2e585090a323cdc4d48bad2b7a2f5a4d4c7930eae30fc6d184271bba2eac4d48bcf0e1a4f52836c3950b620e8c0d788f120da4aacada930b03160f3c9499493170d4a4e5d6930d07ea0f3464783290742404a836c1af11e24aac0ed807d2616062c47691fd0f260cf43b4919d27aa53ac1dd8205043249a417f830b0b1e167c970816d0a8203dc33480512c2e38142424f37abea465a759ccb12b7a33b2674c395035e33a41ed8eb3078e0f2474f8f37252601f48fe831b031623b41e7910f232a2f440bb8ba099d357441ca81af0b6241b447892ab2616062c1e78ce9177a524c67a506da21e23ac8ca8bb71772347e3ab842699d30e540d785b111e223cc95595b5122e4c2c0ed818b00fa0f3c1ca81af20da0ca468f8177176e524c67441778a8205da68fc395035e14945c4930d292632c41fa8d1ea0db0f3c1ca81af1712524c6edc3cd1931347e3c693d50e061ccc3768c5d19bf1d5c9834bc58c1e4e825b6c70f0e2a1d5c61f9496886758642198b6d072a06bcb0e8ce30f262f2c5e287db1a3e37843ae83e31a36376c5c24bc599c62f14afb8cc4978b0cf49ea94eb07761b2c78c8837148d10ceb0c8433087a2c3447588ed23fa46845a48b9d867a292ea758671879a07e221ecb5307922c32219c1af072a574421983a30f2610f48ca949311e22f3433895b5175119c619e876907761f44a7582ff0d961df4aa0443d886657441ca81af0ce2081c475930d127223b447883df031647f4955822503b603ec03e843d0fb6378468e443d8f2610f4661833d27aa0eeca7586cb2b663c64523c2ff203510f63c987570c1e15d48da928b0d1e16343e8843d098e13540b7443d882a3774ae9843c8ce31e4c5e489a7134a2f343ab860f236a377433891a70df61d9c83646718c1e1d5c8da86ed178a443c2fe852511da23bc47891fd11264aac985818b0aea106c90b84b32c2e17548cb8ba888670e540d78433232a524c47691fd1d3e2ed2219d5d1035e10cc1e38e9f07922e748fe8bc9179a23b43ab860f0f1a443c3da86ff178910ceae88395035e33845da8a4d1496291c5248ce50eae183c10388eb261a24e43c688ed11e20f7c0c5818d032247f49558cab0aea08940ed93bf27aa017438c926d2bfa337c33884330d2e04142a38fe90fd62134139561d87922f2ab0dc3cd16794b860d792e0ac3316c42dc8b6cac2f0cf41b256158316032c438561380fa062c101561191060e5ab07d29918c5583608a87f4ac17043c0ba4073862a01cc149422d845a122c24680fb1c6a3422b04d3f518a9581e02681aaac0b234c4218224ac070f2c0fc5601865205b246ac8d50ac9487629b921cabff0e4c62344e796be139c67c55fd8a56146466f52e98736070c1018e5925d157ee65b93f519a952e629094b8a82f01a40164e5d87222e1a433c0d3083a246234ed4cb27510a6610b8e5c84bf097c3ae861b044e21fc41e88430f061e04460858512920a643bc877b08221f0443386730d3a240a82bd41709b53c1636590571f5e08742b18f05208a57e62649426a57f0f7c0dc92beabef4684afad5b5107957ce2a18848abe34ac4af7c375066253aaaf6d3b7005957ae071816ea3ff47fc11455e985560eeaadac1af2b694b8611281db01f64b82af3c759086615d2af2c52b255d578e0c594acabc30e8481c55df883a312247ec39b11f9))) (q (ReplayFast.packedGroup 6 0x356e3ed8de0996305dc596425f82ee097c5964b6d817a03da462c18b079d2276aac8cda8c8f31549258c6c84bf097c0bb8bd107461e4c3ed8cb106d20cf481588d707761ec43d987551c821b7c7f98701055e0b941e88f0d111a00ec90388772312191c19b425f835e2f4c0bb825f118a31ac44e8c6518d2064ca0c489d8c1e16e4755852b113a23c4957838d2741231612f843d97a605dc21e8c6b035e2db43c6838d290a2f3221ec1af18d610f444ec18b12720e345e688c5233a06a450089fd04323a1a21ec3cf18c5097e5e98177087a1e343618c6b08ba1b2c986825f18aa0f94ade8c46887b05dc5e9878d113a31ac2dc82071d5623bc47991d7122e356c5e6876918ca31a43e885250326531c381890f1bd61dcc21e4d5b835e2db6a498c68913b183c5b68bcd1ab6336c67d8cbf0b7a22726adc1af1d5624e4476818b23fa0f3cafd4b6d98c628044fe8b6c9a274c346354cb187422f3481c4c6f8a424814384848d088a23349ee85cf0b0930ee94585750b7a485a615c68f24c12f4e0bb8b8a97a306bc636935d18a92f36aff8b2c976b403c160905e975701f42394ba982920bba5d0c67d04dd242e48586c923521eb2501c0eb02d915ae02a856a8d4f39a417a469d8a5618ba247c58b0a01078e493869d126105de0bb845d091e1b2c0f186c3079a0fe450141e382ee1b0c3538ba126f205dc22e86cb091e078c2da90590ef61f6c493860b223e170c31d91fd0a1214f48d08c4d18a6513c6254ba182ee1b0c0bb845d0d96078c1cd90328d4f1a9c0bb845d0d96123c0f186e30d8640cc1cd8c510ebe4684a1f92dc94970f6c6ad46a7891e23ac0bb845d0d96081c2da86c3079a1a9c5254b998a3e3a925b4c3c91889123e0bb845d0d96078c2478b690c4a2e6472e877d20b2310c3ed4b998c4a1e4c22e86cb0efa41649b0852b0fb61d6c81288f320761f4448b87032b892da65ca860b223e170c371863b172e142429e8b8f289e2e42586c45d0d961f44361871904bd292e47688f123fa230498f8226948f1d7449a877b0b9250f249ac75d26651a9e0fc83f50d4d078e0bb845d0d96078c49a8b371c3a0f8c81d493582ee117436581e3072a291c10383c910be318436189352065291e1ca81e302ee2e5c3ae8ed128f1280e525901a90bf0e540d785b50c361d7476883e310fe249c41293370b9e1dec14495891079210622e87db2531078e0bb845d03c61f4c94c41e383c6217c4208b9d23f121060f1885f02ee2e7422e86cb0742210249acb9d0741217e0f1885f071a0e548fc8b2b166a23ac47691fd1d3e06b4887485f83c605dc4d485b5079223ac4788b2b0d8606bc9b6893918ba062c30795e483c7123c0f1817708ba1b2c3c6877d28361da419e87d120760eec1fa8a46891f05dc22e86cb0efa2e241ed903a886752645aa425f8a8e344c82641e3872a2c1a0bbc1770c1610cc2e1863b0a7a14248f486e3223e2e341038c7718e231bc3ae83e30e121f044a289470ae623a4ad5929e82ef10cc0bb848f03c6217c04d85c50eee5684ab58b2707462e5410387db1b8a0f340fc82a1201e31440dc8c8b190e16ac12f4299833e0a6242fc43303c605dc42f8c432b4224d40dc875f07be46844cdc3cd107a57c40fc49359886314242fcb9503c7123c21981e3126a23ac47691fd13362c3447588ed23fa280c10385b10b8a026c42f8229044e0c6c07d81ad02ea05b40fd85090196062c4874b0da3420f8c6294a4b865207e24cdc8eb11de21e447691fd1406081c2e2809b038607ec0c58871079a032c0fc87db13360fd46d149358fb641041f18b9683c710cc2478177126a078a501c8eb11da47f4103838d25e606b46584935961a24d41e681f9065236da4cdc85f2b1e08a249ac8eb11da47f449a834d149524d610385c5013650a471c81fb251a06b438a8225052603ec1e681f910af0ca4150830e83c710cc0bb848f161a24d472e809b0f26078c10181a525e606f40e08e4b10ae266a0f1c7930b62171404d8e4b03c60694a1481fb251a06b438c8b93170e2e441ef95c10a320cc4a4b8c2a83c718842e287931406067c0f1834d06b60efc46b83bb0bde08648da8267055649242d18767253620bca314a038b62171414c8e3903f606b44cd83df2b8224dc19883fb29d63c624cdc99b1c7e1fd49db4935964e10ca40dc3292951123e63a848f126a206c5b4493582ee10cc49a8095011e280c50289b58fea467234ed19125021a7249ac9b512692da65d494ab179926d621981c302ee1ddc1cd8c3a936316341c2448f891e24d65c6881b91d623b48fe91a118911a9e194901a891f05dc6218432887b12c4398433384d209941c54177886610f449a8c5f161a0f241ed820f0136186c4d889b5175e06e43af839127ea4afc41d883d06362e8c46092b1164e05dc1ba837917b62f4c1d783330aa616ac30088b90b0a55d4247848d0d4e019c40d4935887a10cc5b48bb501362c9c70c8935071a0e4497981ad1d3e47f447688eb232a2eb249ac20f07922eac49a93f5257e0f1c8fe831b11da05dc8ca8ba0926b0f6c1078bad0bf624d41fd83c7063605dc5cc4bab9756519c5e84e198b6217f431588ed23fa4fd41e48b86976b2c342194b6988662c342d885c501362c9c5da8f370a8240b447688ef11f247f48eb882d16d217ec70c838d25e6) (q (ReplayFast.packedGroup 6 0x17fc31588f1113e21043b48c431ca205b404785090a6e1b0c98c8c66811f025482b84190be6126c047416d81d605b40fc83cb1489023e04792ed03e24e120b6c39b019603ac0718cfd03164ba419f835f1ae60d8a089c25f0736070c586806502ee1ddc36882030b1639440cf81a5097a044c0b78b0d04be019488f817714de070c3688e512a2e05b47308bcd005a126c06485f510822e7e733838882df447c5378c9a8227447c537839b040606940cf81c30da23944593845d0c22044c0b7905709365452089d11f14de0e6c10181a5033e070c3688e510eee162c08944bd97a6097c1cd8203034a067c0c587770b12161c36881c300ca2c9c58685b508ba184488f8177044217fc67e862b019623b447788f111e6232c8eb889f122e33fc2848537173e15a43a384bc9a031b0c6e844bd8c2221043c68c430f6a1bfc37d84bd03f248cc2fb82bf05a2086c0628fde973f16d43088d070d861114237841b173e1c0c3848cb11a1d33fe728816f20ae106424d94e70059044e071802d02262f3267ec5ff239621c2658c78d27a9326e071814f005a2f361458e5496c74bbc2b44b0d80ca097c88f817718d62f4c103825f1b46026c2e2877700ca15040bb85b10bfe18ac47688ef23fa21e4586818b10e2032c0b780fb044a06e46234b0d813617145e68541193638e40fd8e4d035a121c24082250cc610ac07d95eb0059297e37f9602811f1ddc47e8095011e067c016849b01c6415a032c25f02ee186c52f8b63161a16d40328d031a02182c2e186e30c76154c68285090a7a1d7467f84450e12428c9de406584be01942e18b0d0dc6182c31d853d02ee32c45868b6304be05dc032860b0b861b8c31d85090a7a31b4361944f1a0e33ee3bb88fd00fa062c70648b3831622ca586c17700ca182c5864cd58b2a070496c4cb784fe1c0c1894cb18b6a186c62381b91b6d2d8e0bb8b6318c92f46194952a96c705dc12f8a5f0b7e2d8c63588490a7a14245e8944f18cd2f465e8817718d932a622b85a297a3097c0bb8a5f0dc631aa5b1c1770c1e0194586d1e918c5297e3128064936b1c249f3929e845b1d746364065845a2104032422d82ee08b4635437b86620dea368c58d27fd08b6032845d04be2c9c0bb822d0ebe1b4404a843b18ca31a436594a28da3097c593817718ca31a4a0c93610316502a116c177188e01943c68769161904162b18fae80cb05dc635817704be2c9c5e981050da2026c2e28777045a1e4c73989b5037201924dac17704be1b4404d85c50eee311a116c2070c3626d468195471a1a344466d8cbf0f0a4cbc0dc8941128e390c474822c936b16c42ff862b11da47f44da8e1527ea33724daccc1249632a2368c10517a6097c0bb8cfb19fa298452f85b12496385466a8cb70da2025404789b48da316c470a8cb70736492c66a833d038626c43bb410597a605dc6d18c6b16c61e3436881b90ebe019610385ff0b6218ac47691fd044a23c446088ef23ae224c12f809b0b8a2c9c0bb861b1c9631a463289fb13fa27fc2a9852511be110c0328bd1071a362c3bd87490e961af435f8485269e106c0828c6697a3026c2e28bcd25e6080c0e081a5113b1fd4af646d184be026c2e28777113904162b3848d020a06540c785d909661b449ba4b6382ee2d8c6354bcd837a067c0fd4b6384be026c2e2877702ee16c42ff862b11da47f4b04889d82ee311a273d56503f110f637f81f884bf32c421e825f0a862124a6d87d317a6081c0bb8c690326139c2dc8bcd188e31b41f594d089cf139c19e8bd302ee10f412f8543109218448f48c6318d2064c95d858f0b1a1b2c1dd838b0d860c1c14582fb1f5e41cc0ba44e782ee10f412f94db0fa62f4221ec17718d610f427346478e8e1fa221ec79317a63aac47791d70bfe191c21e85b904be18440bb87db0f621d1c63487c9832615a2323c43d035e05dc6ad889d09cf05dc5e98647087b05dc21e84e708ba1b2c36187c889cf139c21e8bd304be18440bb87690f1a1f443818c6b0d8616e42ff8eab0a5623bc4798c6923ae245c0c9856922121cc2273c17704be139c21e47f38796336a273c45d0d961b0c27387c987422f3481944e78f1a1d5c3b4861113fa28045b1443d887a1fcc5e9817709ce344c0d78bcd0f92524c66d83e5197d1f2666c83e51979139e0bb8bd30fe616e4273874718d2180c0c9856923ae23bc7558c6a89cf05dc5e987f304be139c2a08c690f92389c63347c9832606bc3e48c6b292614643b98dfc8f93064c3c687690fa216e410387c90a32243c6f5904d0196106c6f984dc8f931e343b487d10c2229bc53687c889cf1e342dc861119f6298452f8cf90bfe3aac273819311de0e4c8eb8cb70ad21da43a38b638f921f423f9cbd304be05dc68f861119f6298452f8eab11da47f43ab87f31bba2d7e8da86f50df64a6caea47f38eae297c530878d0c2257ec9ea87c98e2a4f0a12fc17704be182c8f48e1916c22d7c29086c30f922d9c3f98b630a7a21248f047f38eba16d43618521091a111438492050fe64f7446686ed0efe230497d47c98c1647a45af86c30a421e343e986b72aaa18fc2c68b650a7a1f2446d8b630e061d1c24684450f5a1bb43f94e1982ee31940bb825f0c1647a45878c63035e186c2dc86cb1b6e1484361853d209936de6368c670eba31ba6d1c17718c5) (ReplayFast.packedGroup 6 0x7660d9839303b140c6a3687d09fc70394076802c8d4f0cfc3534fab83963e1611992c70471140e2028fab1fc60b4c15c82d1206a400477e82fd1f0a0bfc195903701ea389426784c5008a40c42818e91026a13a45674fabaa563eac10e8efd009e5452a95c0532a2b48cc348903505820b5c8008efd0656389297bd2f70aea4a2c26a85bd27c136662ac855b0bd617b46cc52ada55a2ccaa7ec689087d539e1578700a99f0e941d5900280ef01e414980770b45238616988e08fe31fc41394f298036004c05047439e520b5c1608f0e8e7f1cfc3a18364a98f011471251638cee09ca19cc36d067142b6aa490ad090140fe8b1903f0c6e45aaa5dc38f2975530e2a285c10c7152ce124863c9b5b16dc6d654a98b8a49240168093090136ee0df82011b7605560aa94a3842208c2a4cc103259a560aa4bc24b0c7951a646591fd040e05ba3e1c53d0f8549063b094688fdb0af4920419982fa158c39d81990fda1d320cbc17d032d52160308088a8f3114c2425477873e43224dac50f1369519e0c1821aa8c723b4a27c70927c9510e2d894b2a87f17fc438887911de18b2a06c2070b6217fca06543d8b624e5aa1ac24323d150c629380d5285715dc455d573028521d610a87cb23721684a7e4339a49a05ec23b864d0671022e33a846b011622ac21046278b621b0c31388750ee902fe10081fd00d2011c05f542981aa355aa0dc1bf047a08daa05c1bf2a19502602e8031025a021a9ffc6751b2a228e21088a310a54abe0f9809c9fe34abc7f853f9842a4fce3cc86212b59030e061946c8af715ec2c084729c7738ec15651b3842a1e648d953f18b6e16040e88472885f16f421753ed8dce0ab29f3d2011bc94f96465919109e14ef62dc83950ef12f7e0c58bde81b300e410e80d8a76f02ac06d531780da028a957c2c505a60b447a74ff19fe20b3416b8f109fe342341658f1c9f4b3fc47d285631fcd246e3c6860b0fa61ec21bcc76106f105b646591fd02d915de2fe85270c5913b6488891b11964a04316862f0b8e15dc276502fa62e40ba954c60f0f1a1eb2710c3f100c913c627984f10afe4eea3e1c1191c42090c2ef85e30a02167c11845cb91da46446f288f10eba06cc1f0922289eb146c96688ed0b964aba115c22b045216042c185d50bae13d43ee87c29027123428881030c0a034c1038225255220ec41f88931026510a9d0c1bf047e08da9c2c46b08414dfe0c994d0a6eb17fc47d493b847a070c1ce91db013224ea9abc5ff0c554d4610783db0451473e0d6859f239d4d3e092887e9a174d3c1f483db1a154d3e66b83e319e133763848cdca59b232c8fe8840820b20fc08285730aee13ca957c62d0c5e171c95746e9a59a3592309c6e90c2538861218e20a66b169ca614e1f8b52387a722c1491c894cce2da9434a6570e4c99a531f8a1e513a983c51d281149c609a9270a0cf180c83353018aae557297dc5172a71229628788a4a5e7126437552ef888615fc9f28506a5d303f4ac84d75841e46448fe87851ae94b861f187091ae14b6638a87932ac20d149e052058372481295dc3df07c63342957c57b2551172e2e5862ca553040cb0284f08eef040c28d862d11da1f448fe88cb0e061dda8e5c3e32551409628d91ca8a5b14b48124d71a3fa46443df87c10bae35c2956cad1010631ca950d2ad03ad4a7e150832905e94a4e20c841509c14a3e38c8e0ca4d31f042bf8dd6a4c31d1c47f525385520322918d1c5060a07c243fc497251d12ae2d981af07d61d84a3e84ab0b9621fa902c76110fd4786a158946a397232c8fe8103045608a42c0937e83c716c40f151ad858a42a28d4c4ab035e16c43ae8ed72b7d44562cf8388a1471e349ea95610e2a559a839c6b10ed9415e20e9350a0831714a8281fea067163c1c5502d87220f7c1fd502b838207fa809c3951a213ebe9e187510cde1d549e14f378ab251da752c5310c5d3a7ea6788ec95df14ac2988aee9ce71b0c3984e4d89c2137424b854e9c730a2c9374e2784d2445270cc09323b9383608d8537126f125c28148558dfe1ed241cc3910b6206e41ef893707f61d7c18f88550c5618bc2e5872f1072465a42ac75f037223b447891fd10fa23049fa822b06f21dec1ea80630d4221544464dd1835e2b5a6dbc3951689368e2ae855b0691362e24b95cf0a0d35ce30f9300886b10d42b74d1f8a5a020c9954d1382064fca688c5b10d861a7429588f12bc64aba681c4cf098a13fa67fcc5327ea318264dc11f24611dde3bb8c9a997b1c646654c9b8a364fc2420c10310812f4e1908e6c961b020c8d64841a7e21dde2c084f2897b0c8439b41f1892e14cca1841778a3617f431488ed23fa232c0b7c48d02db040c9fc4113844a4fc42e588cb11da4d5a082c83f23fa15cc476954e811f10a426c406584be019488f817718d6023c03e8065161a16d422e817717a61b2c36185ff0c5623c444f852b209a4c6429b8c66811f097c032911f02ee31ac047825f164e2c342da8065223e05dc5e985ff0c5623bc47888791182227c082818b10e217fc2da862b11de475c30888410f1a31a42b487470f6a1bb437f8d691a0104162da845d04061b2c1c686c30ef615e42bf875f197a14ac082846e811f097c032911f02ee31ac12f8113012a01f41cd81c3164e2c342da845d00ca184488f817717a6)))) (q (q (ReplayFast.packedGroup 6 0x904716548da91a2d72b2ec8ab0c5136762f18d9cacb71e4cb2d48918fc62242b2dc8d70f65596630792828c73182431c53ad835e4eb2b2bc16301e959563058638aca7231c25b4fd19fa208747b55307a60e4c622dbc20d0b6e10740698193123159461cf92c3834e4b0a900c78527524804aa853678e12418a1d9c359076648ca13ed31304f9097612e86a51205456e1208623022e572c874950d0656456c2f782130b1e168403b865d0d6a0ab418a515b8482045cae590e906560c3c18b821326cd451e195826704ca045c18750d1a28e456c1b690d0ac9f18446b9564d8a321c249ca564b8486572ab1bc6c3126958c6b1b92e6ab170c8cb2152878ebe0f7c0dc8d312b1549a63e9928697c30c8c1f0926917c155be1c981b30ebe0f84431956e92171e344855533890e120c2159248925f111428a87092a664ec245bc0830d8614bc96e892f126222dc1e99630a7771d449dd56498d864152b23c5f309b150ce1ce9432ac8b069472c564387224afa5cfc769173d30f6acf833d073230f2b20c1b928c20de2b1fc51d2c7d49a68c888cb0e12147493444ef82060c8c409858109dd58fe1f1822aac7b22fc25b457d8e1215f49d84e33837e045c118457d9c6615f44a0422b8e1220fc081822aaadf55bc1fd563b824e541a948c04d252206aab1cc3e326fd55261cc954887070e6419e83bb07061012b1bc58f2a1952060d78812a7b71114384810329024f8a97dd2fb0b0a17449f14dad8206145c22281af27b636b2a4bc609292d3b9e0698ee6a75b16dc04193aca7a30e549bf47e18f1e1f849e8527fa4fe2e129c2c03727094aa63ab92a8a6ff081c2d6937ea9cb009c015821b1e6d30ee3ab860f079e15d461d94512ace0d9292ac24d29c9414e10394d0a01316d497d500180a249520ccc67b03313bde0ae80f4914f01140ae943a8e9b0b0477b86ed055e3f7c453845d2c6e401480490011a320b347fe874d06ae3e9a804c6ed1dee3f7cb1c900d055e34646b590528e9b35ac80480410e9958e615786952466013c68c4d4180823502b1bcef71fbe496e157920a867305f419c48a79dee3f7c37682af114e40246b58d18914f3bdc7ef88a706ba40341ab87732001229eb1b8e8f1dee3f7c157920b200a11ac01b96390dda3e9c68c874da416401433d936f201a158c6a088a724b61d343b9873b20020d2c7ff5637ac6e58e61668ffcac6f3bdc7ef82af00921bb468c815d1e5203ba77bc6ed2b99357e0be8d5e9a33346477b82c11e0d58d67ef82c11fd958b62b1904aac53158c82355cd85a60ae48055413857e0b447ef50538ee64022691d05d2826414a68cc2d7057e402a5eac2af01e9248e2b1804102fa1cec491492da022158c020873b12592dc65ea8b01ac5a309c5808d2511d623b48fe91a11a452c0658083911a452c061f8962d184e34645b88d1f16020c8c95f8d2399920f341e48ca12aca33aa68fc24900c93466b168c27040e16e4ae68d231a3258b461381af0b720e540e783f12c5234941298d1f00ca2c02691d6350316064c69156358b7258b461382072b9b57341ef83db199233ac1e69565194158ce1218e2cac53064cb1456318af636b2b17c11d124958b65ea83cd07923284a9c8cea9a470f3c691562b84862342b14cd2303163242995c1b32655589e1f18d70907f210c4a4883f0ae6040c278c70909e13f267e48270a9370e544314e2d822e38b29dfc2592bc60952279c4450a2e13ca9cad39528e5171e2d8875d0ba6171ca4d53bb8f1e4efa27ed3bb09f958962ff80d1063a5752b11c6110dfe3542b10c1930acd097e129825eac3f0f8c986561d81f64e5a74fce9f1d5532ee06b8cbaac3706bc2c241b180ba06c40eb5619865a582612084048f93180c3e45067832616b48335605848a4a742c792e6885f06a421755fb808a027c00d80f0abef182429a84daabeb180c0c9821eabe31f6431f43ed8fc622441f652e7848a4b9aac9c60501a6564a238c471031607540eb877327e157b6561928aabd7183c2fb55e5a3fa512a6e3c1bf0476371aaf1c1bf275d57863088d8a82df14440b755dd8092080a0aac1bf0476489c0aa92ecabb30a8481755d5915618b2ae9c0d1028d573e375892a927b06bc1ca893cab97045ca834899a5562262ae2c32b081557062f985e30a8210ac07484daa823184437f9410a9e31844a78546d837e51b2adfc26904ca0e02adad52d1aa14e1633a9384a05f08543cc83c089df123481784eeab5b1d743e055ab824e1f442f885f50a0e167c11c545581a651544875591a9a60bbc0fc5549867a49bcaa483baab1f031c36f921f055956263ab860f0fb246bc6d587af0f621a3c26387910e01560e09681d6ab031534213854e8ca314743285573831649ca95fc207257d3c660df823099ab3c640fc83211591325e3108c9685870b0c838431384ca099c18947c5837a3352370c6210f8a1b82457c21f260a03344575567802a0d22960c02d0fea4b02aaec23b252d556630886ff236949ae0fb81e70b4511de01a847724d64622aaac75d0c4d0e0e1ff8382aa9f1824ae5554985f61012aa3c39325b902fe0e5823d1bde101411b80bf060216341c45541a32e081c41c5539842a470aa95c7471235545629a8936a8db08fc2e193a1017e08ca9cad3e511d94b1e2d893951bc940de0e0809323b5) (q (ReplayFast.packedGroup 6 0x257a2fcc9a11306379c52283950fa659ec3c680dd14ae28b42a4d52b264112de08986b71382294408981510d6e263c4e08019005615240d589b71516064ca2f8a3907260854b3085f9083215646e58a810b72282c0ec9321104e1d1c44990e912d2144425b46b7938208546a641519382188c0df81510d6e29e42e1933b2a6929e608989c102a2373c528ca6f136e54e483646b7938205446e781bf0226282caae8851275e25a453780fb1b62289418e87991e6e17e420c85591b962a0424688c882a32704089856114b2170c11f86b70c16282c2b08a5d0e12199c330871b037e188c2e18e6f0cd61db411f8a4d02a223f2526c1bf047e08ca0a8c151149a54a4b2448cd919a250c4974151a86a4d1c4af918714a23c22089c9c102a2044c6e78978935f1d7c0d988de931b1e941b3456fa5060d742b7498b86a20d4c2ba411392f2085487489790a92282c28c899712f2522c08989af003200ac75581ab11e24aac4c58ad127d2256a4c5ceab11e24aac47788930bfe1d1c312948b083215646e58a7f096f006401380f11416123406984b70dda1ebc2a6932d1dde10040c98f5d072628da089c9af12f2189450580190832156401580271296146c2a4898d28e623bc6e58893131603c40d5896f2b26034c2b18112935f25e42a4897912ee29e4a4589ae94f316c4510919511e2522c4609199133926be51b9503135d28860c99392943b3e14503c5e30bea1fa20a8c9c102a225e62b089f882a305442a4c60f2cc10546b3089790b1e08543128a0b083215646e5815114c629ac8e18f852aba07e42e28961285229820a8c4190ab2372c4bc85f902a2282c503854913560f34a9c8a208a93163c505850d0a92517c10a8625003200ac01380211c7e470c94e82391f0a287411d80fb2c4a256a2a4ca0b0a1a10642ac8dcb0b1e163410a86250c46105c1c883e1253a3e14935823b0b8a15248a54a07883215646e585b1151a2a144dd848d0a1a4b6c47688ef11e2232c44988c12556517c520875f07224fa43bd89910b8a2b8c53e84b30e3a142a4bcc1510b62188c5058a0712f22a3454292db11e24aac4dd945f2a6a29040df93e9132125e65038151141616c43118db912f226ac96d945f2a6a26740df85cb12dd25e66dc821512f2470c1e68a2292f323ac47892ab28be08543119535035a06fc53c91c3079a25e26dcc5b10c46298c4d18a6b25b623c4955945f2a6a06b40df8a791309281e20c85591b9526661cd926e82a310642ac8dcb140e1e6479b860f042a16c4505850d25b623c447992ab122e054448f93af206206b40df87031b6236e498d8a79134656544cc531b94d656545114db9930a56544bc4a7983264fa456b8a3082a3282c2d892db11f2205c47892ab11da232c28687991e6e183c20c85591b96189407d8db929da1c0c94693d50b1a168494e815114c229e44d38a3327d2468c4c3955d12c5054620a8417263605640a88480a63715346c682589a9b187420c85590c163532115c51d045508a61038228907f147441f529f8e9a40724ecc9d91fb529464d080d314a1050647c8817028146169df950689fb1c2427e50dba61a06bc1f99492a0df064ca5d4fd581d61bfc94f41138a9a3bba082c1af0206146c08281129b631e64adb8f368ac359fc50585611b6214647ea88ed29a93f568c889e3053a26ea6d8d67f053a282c2b085ff0b62146431488ed2322278c50c4d8d8b8a105420b8db108fd278e3c293cc8ac3284c505967f0ac237a44f186670cc2363438d967b151a1f643ae870921d6418c12289dc9b1b59fc1d1931a93c759ec4c64561ad2259fc505856120dd276631b8fd48ac3083400c855f00565a440d5967f0746282c33386610fb24c6c38d856113c617048db92e71316436c4ec49e3aa52278c0c989911b1a46124f1cfd91fb61b0c3848a7c8ac30e8c98d80190abe00ac0d58561091a143c2be89e32cce264298dc60b0c3a379cb3949e38c1618741d185c11b4a4b9ca7289e30efe1e34b348990a0df00642af802b0356158430e83a312de182c3ec967913564c6c2e08da525ce2534b35899329ca1dfc837531b882a54a44d3845f263559e64b78019004246dca9489a708be14548bd85432cf225322b0c4150c02180c4d587d9236e54a422f8fd90ac245c2b48cde92cfd5a3e06595f48afb185c3c2857c94ff28d49f48a7e93c759cc4f1568d8b7a59f630784152cf95a2e0688f0aad130e7c97550db935630e45425079a1b60b1483c56878fb64d9aa78c0cb29e15a1619183faad070c8c1c883faa7b308ec0df93d8ad031d7c1c883d922892c065489307160159fe50083c9132d325e2e28c96a9e3105420c8a3529e22872b3ec75725053e760818f9ca30b1c248c2567b882a1d5c6d55679813e020c76f5677837e54d282ac1931fb13e3682a8f8d0e1259d6081896cace71e34a724e2d847638b2b38c5c304924b8aaf9c2432be559be3128252a60f105400c8419004e182429f84db09b21bfc077519b8a3a16d43618445260d408e2d3919a9ac7533c81147439ac61d0ab36c293061d47868f0932eacd7083c10689929dcf040c7735669891a083c30b86011c8641bc41d912312d9599e4dd8a8d114a29f2837c1af20dd59961ee96638f0a1c243df56618f263cdab1ac5bf0add3cde31182151e6d5736ae69634acbf) (ReplayFast.packedGroup 6 0x112e89f8371229d103631185f70b2a08ca1c1c2670026009c06091de84c34a742d0928c82f30464a8341598e3256aa0a8c719037e049cad582390b3a4e22067c603019e065410f4145aaca48ca089c97902f20a740ac81510226282c032814514de268c4b085b109ea040c9cb87030372567c518414592f205e414e8159022608840a880650042009c0948a0b12a6040c28e8f8b0a9a153c251845d0a3a0c8c08180190056009c0108f8707be05144a58e3f0bfe0f34a7895d4828b040c1918f83082a3e2428e959f0e060c0c27a92cd1f0226dc6218811104a24444c781450e6a06bc56b819127fd05e60ac8151022608845058667004e1984010871b02f20fc43ed806502523e4c9b3967482f3199c330871b02b2054450581792d0e29d20bcc15912f21e4c505899702f2178c307861104c22a445468a85238228a43788cba84c3184430785e30226282c4bc815102b2199c330871b132e081c20a875d0e124d9c82483bd0f521e9c82d906104c216c428c919d146e28d42b184b1121d09868ce8a3882f3282c089897902a2056433386610e36265c3c98561083215640bc875d0e124d9c6e083bd0bee09841c18a3884c31d7438483bd1b7a185c2d8851926ae13d447688f1232235c49f293cd01f6088c3c087830b0a112c20682610656254a130c5ff080a0c541c683b7296a510c814867304c2240c43d833682f3282c089815102b2199c330871b132e2a4428c8179065610141c684b701f650342c181af26c226447258a7c896f10143308021062e0e641494179952216c4505895f022505660a88a0b0cce198430581590e3605e425b89a313761f649b344b792f2044c1108a0b004e008425b8de914ea1c24032812912c2040c7c844b7803200acb3d81ab096e29d44c28a6b0e12064c7d944b7acf6182c3ec92a5186e1d1c9b38a4113222a341c992d482f3044c505817907e226ec032963f129905e608983f10cce198438d86250442282c00c80270042019409481790b824c1c31d80f10a1212dc4b68ee7160112de38483e3207d05e61f880652a523e343618a7d2c7e258a0accb0f02a325e40898a0b02a2056425b86b7130e05e44a5899b133a25ec4ad851d079a13bc0fc9623146925ee4ce80190056369468f9529146659ec4bd81ab0d86415451b499b92f2044c0ac84b70d6e05444c3817912963534102875f07be465c1c8883d23fa230444a899b2d0a4b744a68da5134d266e0898979096e1adc0a88159130e05e44a583df07221d7c0dc8d4d040a266c8cb49b5a9d607e24a5c94b136d261e11087d3136e094c621894b94721d7c0dc83df23420e4441e83cd256257bc51246b78cce198438d84b702b205444bc811314161adc3848a911376252c2848637130e46dc6d28a8509de25b24c3c1130442282c20a8027004254a453e86c322e2261c094896d02063e824c3c5432cf62b8a4a5ca0b022625e40a88159096e199c330871b0d6e1c2454889bb0442006401589d92a5229f428a86c31296347cb3d899103562a340c98fd29297044c1108a0b004e00840948f9d12d91ade11086b7152226ec4c386371296276453e49878442261c8db8da513b22a144b6850909dd261ea94951b14f91ade3ae83e32c7e4e444a388e922d61d7411087db0c6e35344a58205044e4cdc2c089b513b2261c4b1911f14ed12de0ac815112f2044c1108a0b0cce198453784b714ea1c6c38486b70c6e252c53089d99b4a3634127494b88ba1454361952922ed1ade35b8a612a52546a35bc9a30032009c8db8da514c603c44b080d31ef512de4d18d4d040a185c3e9817914621d7c0dc84b712c259c46d2967b130a29845358ded088a154c95193e8896f4f8c4098a63236e4024530415982a2280408981510c4a08840ac85b1141659bc3ed85190c5e23b48fe954113e6310c4bc415982b2054408989791416286450081790b62146431788ed23fa265c8d089f282b30544312811304420954b3785b11416146431788ed11964644970892f1c9629820a8c9790226282c3338661053a1c6c0a8894b0b621adc0ac85190c5e23b48fe88cb096d056628c87092302058c0ac816b24f23dec6b491388d6f252c0a88979053a1adc123832b080e0e341cc8de11e26290235bc94b0b62044c14e89bb26ae23b446591fd0d6e282a0a1c0d10285252e0a886670cc225e414e871b0f26044c4a58a910c1637a412689bb0f6259ec4c8896d0e8e3b54546494b8226088450580190056009c010870913b237a4126967b025206ac7d18fdb0206252c4a6819315a127664bc8a0b0e12044c8b583eb186e28e20a8c7d91426199c3308979053a1c6c0898a0b0b6205444bb824712bf146431788ed23fa232c35bca19096f1464689895282a316c42018401053a06bc0a8967d2d1a12dc9ab88ed11e2232c8c888c10d6e29f436192bd1bee290235bd4ab125e4af451944b7aa52185c22f89bb134e1c243ae8445119a39ac2c24151839e00640158027004206ac25b89bb135a1c2428c94ab272a267407d8150896f06bc2d89357287a23bc47880fb10f24aac0a88315054207e425b8a4127d22a3225bd4ab146e1c240c9949d1f8d054600c865924f248cc99c411382a2158425b89831342044c52c967b14ae064c00c802b0356282c4e085f914ba199c330871b0e123ecc12189d90a3a))) (q (ReplayFast.packedGroup 6 0x1740b280350bde16543648da710da21343fe869b08ba15442a7823911c51a6e01a85ef0b2a02240e7869a8d9304f457a8df48d3708e412b4689827a37d469b8035064b21b4422924d101d04f61928e07027a04fe3938e12827b0c94703813d0e5e382a09ecd37064a381c09f803510da21343fe85570d521a2409e8265002e378c02f808708ba11a4a7e8e028d130c94703872d1c1d0c9669b831b0d12117419286cb1c151a2669b803510da21343fe831b007609ac6d88d7b0d1235641798139010e017c6f1869b247e382a344cd37006a21b442687fd1b6235ec422924d02ca053c3648e0b0d1213dc70980b10e42378c91f8e0e8d1300ec15786888d9300d4436884d0ffa36c46bd8845249a1c94709830d1b2a378a34dcdf50d030c343928e12864b00ec135868110460bca0b2c165064a34da344c4a3099209c470144398c6e386a192cdf5064a00d4436884d100e2114926803b055e17ac2ab85dd1c0e04fc3978e0b14a211742348e030d1253f421c80510946137c6ac86c901b61a6c3578007050a378a528c13f006a21b442687fd1b62021c6bd805f1bc61abc186882f1c261c7c7074325864a386a411c55708ba11ac70184c72b3905960b28e1b064a208a436c03b055e09b2411cd37006a00ec157826d1c0e17ac2c88845109a49343fe880f1af6140402e8135159e1454043480f860a0c0470980b11bc50c9631b8da682cb0ca401d41378d12120201dc137064a00ec0fc82d11ab20cbc2ee858702ca058431d46818aae36f209bce1b101e34dc01a8325026e1a0401d8273108a213492687fd1046378c2f685931cce1f6a411c05f1b2a382c365832f08ba04ac043480f864a00ec0fc82d11b26356233bc5590aba0994036802d0bde17ac6c3809d02a60322274ca791b4d138e2358ad6864b00ec000826f1bf504de70b81370f4a386a137c3fd1b4d04de40781f8815307cc6d3403b89c637d2000c0011bc613a46fa83f9058a02a401d884710da04dc192413d8ab615643429458826f37d409b813d1af504de095812f026604dc6ac8d371c0e01140368d34827b1abc132813d0ab615648cf81f8827b37d470787211b5d00ee2748df5058a09b4137803b0cfa383a054c4e91bea382c054872b1c1d02a601d80a91b4d00ee2ab80430076380c2208d58815300046f18c1f1a6e01b42748df5058a382c33b826f109a201c13285590aae1574528804b104611e46158441005a381c2518d59015204f406d4a51983e34dc2748df51c1609ac7018a511ab20bbc69e4a51808a056c68b8d9114a211742338e07099e36a470d4a5189d237d4162867704de213445480011bc609942ad85590e4a29447098e170d6a516a60fce0b09d237d4162826b0aae07e46dc82ef08d611047014af582d6369a274c4e91a9a369a274c0011bc637fc1f985ef0bda0f042ca8301047235ec2c885eb0606141c70985931cce335c2748c1f0e12308a274cd0b07d2369c27481031c0e05ac57a4cd799ba335a0afc0450b22161c051809d02be11fa6dec45d08d611b470195f91c0d36e601a826d109a1ff40008de30e4a36c4709830d1af536c602e8133010d208e0258557104536be1868e129b5318dc2a8485390a6382a6d2c15b1b4d362e0d58d6983d2369a429c7731c2d208e3b9941f1c2d00062ab800110a6211c41186830cfa380c70784411ab20b448a148238002214c4238273005e00d401f8d371b22190e68b8da6800337fc1b78557104605ec422800126b60a1c705864304e6010c01a8e03212634da000c5570002017c13991631a6e1a0c70590931c05208e6ff836f0b260e342ca827f071217bc2f6855b0aba0f041a48df910460e9432683369a9b100c70d4d41808a15642ae80b7282d2be62a58af91c0d345e2ab855d03d206aa407c2d30572383a167c5570aba581a164c58726510b1eaf288ec856f21644078108856b0ad415b82cd05663cea15bc2cb056b0ad416b82c11e590ad67a782bf21bd0ac615882c7059e0ad483e42b1856e3c741588f3a856f0adc1648f0e9a2709e41b04cbb87222f8a637cc6f0a52149457d4c6f95ee14c468b44ad98de3dac8b784ad22e513ee30f859109f617da637cc6f22fe12a47bc4c6f894e12c47b94bd39f823ab40e990ee91c714d412a44778d4a11da140c281241e238a5b1c18503552c3672f8f4896030854a2b41438642050a571c7992a252b5e01b93fe811700dc045496d8a4225b2546c5b92261291e2d88a4684e3010c1384a218b4e28820ecc5b903b1248e33f892294ff16b4b104a7982ce4aba3f6c67d0fd929762fe90228fbb1a0c3ee47c98b5a1f22528c67f1a8128de6d4811286e70bb41b94a339b5e044a046c581011928963088fae941718449e149d98b6a2c32189c31323e1266e0d992b8930f56fc91c497b8c1e44424bcc61918dd12862ef84a08d27182c349496d8b56415a4b1c51d1a25257e2d58b6291930c84464494b8b5652e230bc6172aad24262878e78897717f425d49078c3e362a482c52917a51a760dc92408b5f16bc34e49038b664c2a43dc76b1d611b4e1f186d28fbb010c21244f38f761f7427947138a4e50aa379d19f285a1ade14683888bb70114a1d4561808a02ec2ed429b9152242437942718d0653dc1384003920a241c91592070536000c8c444358c1a10d225bc7132275) (q (ReplayFast.packedGroup 6 0xb9e05e82748187164c06142878df61382138c1cb282909be6d5923d24e509ae33d803d084106660cc91f9165906668fc95fe82fb194c6a241658c1638c20afc61109b5054e568946b184904fe3ca879724da546209bc1370d9504f600a80a082734bb40fd413196f608fc5ca40dfa986093a06cc1cb022e08e2064c535092e4f249a640a9873607fa042c2a103f1012e17c81f8808f1e941b2403b86de2e1a004c335066e00243268286800f0bd40fc4001800237242f685dd000e00ec1ae804705da1ed2023c0011b9200ec1ae80c8807702a401d8df50002372413185ed0bba036470782cd009637ec1fc81f904f21ed41a98085008e38143578d9881b3001c00083731b9102a60008dc9000e0dcc0008dc901520d4c0b240a9800237246c8804b06c61a546fc8dfb07e2001c0279233055e37fc1b583a5244a239a025c007000237242f685dd06b20dcc3da4007800237242f785ed0bd6155c2ee8d59000e02a41ab834b06b236446fc83c31c2e087406c8e032802012c90940d98aae158c09e8bb88153001c2ab80d92126380c6ac80011b9217bc2f680df1b2208745c985630152385a06fc0011b92001c024864281b300046e480070092155c2ae8d8b1ab200046e485ef0bda364410e80d901530d4c05440d990a637ea003cd591a6e00ec6fa8139000e0fc416580011b9207e417a80d91bf604c41ae8e17027e00046e4827901bd04c669b8dfb1ab216542c3813081bf00ec6fa8df3248e384c6f18649016103666ac80011b920d5c6c8821d0bda17bc1a580a9878637e409e8b88800f00ec6fa8d59059600046e48007007309dc0fc40078aae157400381ab007102166fd8df90b2616546f1838706da311a01cc03b1bea35646c8821d02a635646c8821d0bba00046e485eb0aae0d2c1ac8df91c2e248c7019401242600e4025c47909be1bfc90540398aae00046e48d911ab208741a58df906b2385c4918e032802128c39d817d007200ec6fa82cb1a6e04e406f880310ee04f419d4007807637d46ac82cb000237240e7804b1b2200e410e815f069637e40cb8821100a1fec0548d3702720364003808482bf35640258d91043a00ec6fa81539bf60fe45c5404b807637d46ac82cb03f20bd46b480011b9200ec6fa82cb06ae37ec1fc81f90bda17bc1a883c31bf234b42ab85950b0e34dc100813918aa2b2463483af075a092463586ff2362319470184a51c863a4a023c72b1c1500ee01d80011b92011c025413d874a37fa01dc0011b92012c17485ed0bba1ed46fd803b1a6e00046e4804b05ce35642ca858706ba04c66c881ff043a04c2025c03b1a6e00046e485950b0e012c1ae8d9126de35641ac821d1bf607fc098c1d3160d012e70b804b019300046e480531c2e0d5c9198dfb0d1604fa025c0011b9236440258dfb2416380c0648e0b1ad635641a58df9043a248a064cd91000237240258dfb2416380c2b1803b1a6e00cc2c885950b0e1af423584850192073c0fd83fd026235641b98e0f069606646fc41318aae327c2f585dd019604c468a84db02d60cba098c0d7179103262c8858700761af42428d371c0611ac2f585570bba4ab46d3816102d6356470384db09523452025c03b1b2216542c3838d03fe00ec69b81d3000237242ab920b1c06158c599403b800237240258dfb0262032402580011b9204f46ff8d9104c635046ac8dfb0bde17b42c985950782087401d83531bf20e141b583a5174900ee000803b1b9104f6064806902a638046d340c9809637ec0008dc901920d7470b813d1a9604fe3b98e0a827b00046e480c906ba00ea064c04b1bf600046e4804904c617bc2f585590aba164c2ca8d91027a0b9c1748d5901920874016806d1bc605941a983871a6637e209ec04b1bf600046e481319a92352c34a8852809700046e485ed0bba0d642cc80011b92011e1ac803b8bda177417487b4800300040238d908003369c09f8d7b007e04c4705803b0002378c350806329fe21b2000c13d02ce00046fd81f3014a0ff409885910b0e19dc025847f0bde165411c843904ad00ee0008dfb027a07cc09f8d7b007e04c4705803b04d60bbc022815b10da21149268d611b0a378a09fc131027a00ec0008dfb04d601a409f8da703e609bc0af82ee84df00046fd813d03e6380c135803b04de01a409882af0ab615642c8859314f202940af801708ba356418283010d7609c4258919f1c1d04fe0008dfb027a01a401f804b09d204c47058df510da04fc3408de284df054c5d4413f8262382c350813d00962114926803b04d6155c6fa953b1af604fc21f84790e5e381a09fc65b0d1e35041794131808e04c46c84047827a011c321413184de04f40008dfb0262381c23e80a9014904c601d826b026237d41788df3027d04c6284803b055e04f42ab90931c06010c3419189109a22a4403826f0bd6177409883251ab2136c10e84a9155e14bc21043258bd6177402282eb016e34e2098c5091c060abc2f585910bba35ec28081311ab20bac70784d9094e108422e8af8826304c405580d884df09bc6d3826b007604f40b382ee84df369409e41658bda17743da413d827a09bc7038d370d1235ec09a805d0b2217ac2808165006a21b45678ad3109a144cab4413d807604f41948df484df04f46fa8d37006a0c9409e8df5000237ec1378d371af6) (ReplayFast.packedGroup 6 0x30249258cd098432d349ba8b7696cb184437f93a6967b0f245b244f18bfe18ac47691fd23224fd4a7d41919726064462e4439aa7207e2087c0e30936086408792528323064427884390c4a2fbc94b955d277e2b4407d81270a622cf407d955d15a254e4b1281f8967b14c42ff8d07167a18b447c881702862d7eaec81f896830c84aea4b3d9a1e518c3164a8d81da486a52ad5390ce110e62788c7b087231a42ff879314aa1da4acf8719079a07e47ea8ad10eee320252acc690c4a1f6cb11867090f71e4c19e887b07760aac512443998f606442788c690bfe2a3459e8439044218947ea94eb2ab22b4412a8355069e396452a4a8d8c4a2cf43ed9623087113c60c88c7b151a13c21f6c3ed27512b5e3819256951b0e74adf81c30f260cf4937919d24b24c2443d85f305560c241838a2514af141c08944f189e2191a52ac7990eee32f49464647853a3222278c4f11b9e2fba278c207295623ac47688f911e647f44658817122e29a4647839f21922b44298896301a20c84a4f81431996051c0c580fb092e01f4a0291c524e21b0c66141919726064463d8b3309e22a341b48ad719b223ac47888c1072a295c52a85b30c4a18447d585f50c8e428c6ed46478c2233d4323945c95af336447588ed23fa18941298c172c3e06bc103806519ea2b443c693e31d652a3627881910c4a30d42788b330322189463d8c69151a567c92c86e5179e1e4c33b871902262892546c7930c221f6cb1187b1079a1d1c65293b917f51be637c82a505e913c6599819118f62a3462e92f111a2247c12080fb15a23aac47688cb2322434c6408c890a6213c2546cc5d0c4a2f3c3c9833d2a920e6492c838104a20aac1468309144a38340894a698dfe5564a7583270542299e1a982f094cb55941e68b4093b7038c9934179848205e20c8cc7b15ae2e4c69e8191189d10e61e68c8e83233aac308819119b20f3464c86ff0b9633d43c6953f0f690646308879319f206444ed9661042a367c1e6843913bb54e465249db9d5623b48fe91a10f2630bc4ed89dd079a2fec33b86ff2ab20a84ab092f31255064667c861114ce29ac687819108732c041a295030e8e2d7a0c8ca6914ca06cc75588f125562304476887d0b6618941298c21272e2a34032819115a203f421c4cf983663aac47892ab11da464443e85b30ec212ac67c838f29760f841bcced31d3e076c1bc818d06ea1e0491080b099f31d843c99191119618443128a6714d6308410a8f850b1e16542cf81c9038a372c6b9889d0916341c69d84fd01f633e48c2842b012e4d2269ec62516222d345ac8b650bfe532431588f1118255d41e687472ab22d020f1c1e3277934de59183cd2a722d0256bcc5d053a34dc644879318f6184431294c9166634f45c98c4f1d5623c495588c111da21f41208ad10f2608541df833118f618440d987612a060e4caa18df703b21fbc3a3837703164a943da955915ae10040fc898d01a2482c1b98f5a9a7b085411a840d01f6122c24b8d3d17ae1c2428c8d3b27ca15cc47689450c5217249e64d3d9d5623b446580fb190234ee38490f09a6f0a746448d371a73313c2558bee9a6f2d34a558b229a6b0a745bb4d33824e548c8a04d2d873a02fa68bc32101a23d1268acea5241a5a12685c79919b9029e1c980a68b9b173c2e64cdd842a188c3e580c3237120e61e491cc858f0f7c0dc8839058e23aa66bc60b2be117362e693dc98470fa4b314c1f8b8608fc0df81fa84af095c81047dd9f921f72400c801099246ba0b9c175008a05ca5d4c115092e294257cc793254a178c1e14af595ea0b1488c4af5a11e0b2c7904acd8aae54745b648e3a0f20ae44714a799a760c3a528c011003603da4d8c2b91d4d266e2c5858d0d7525b67768e7f03a63d12491c7930785201e491880721c5248e15982cb1e81238e83c82b3211121de43b88ab85720b147fe48779fc20acc7ef486da52a52f4159909089ff105c20c84ff0225216642c886d05660b3483e486da11a0b048384859858a0b4c73b485590aa3d141668f5e90ab0b5c16591128cf30d0c33c48538176493c422d3ed0f651f9e05d87e68e8b02ec156473f8f260d143a8873f0e891fc634187f0905320a486a82c520e920a615c82b321051d3e307878f0e9e1ec2411c017005206ac7134821840e06bc93f95f4804b00946be480fa1c20b2c1598f3e90171abc18b4807857e3d4a402c023002a03da3fec5572bd51fee08e91de89d3098ca0d8127022613a408e47e7808a03da15dc74d20150ac615882ba8f2f049c08947958fb2536a39dc60f0ae90b560e189b103fd0b0e0c3821a85770aec39d82d505851cee78882bd1e591b2600a818724cd1a6e011801501dd1a2612094668d0316542c983848cef1c543b3928c8c9b01f4ab6464981062fa2321c5311156463a2ccc2150781144e14d894289d3014caee44e18bea178ca7944df8c222152268c5310a4a2b32253cd63299e0e9c7ff447d873e029204ac247012a080a23cc1c11c3110fe3c9889c88731d7ca8183931bee06343f7805d0fce1fac91d88591abe36541bb43c5832620a45c243af871a52d2085c10b09a2202a0a0c14128e50db6b09896c86771e641e242bb8562423486f82bb1e9d0a6e955899b03160762135c67b053609aa19acb93064b0f2462e42f39c4230b2176cb6306c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36408b8ce92b8224922bbc905118e55ea23ec15318d10bce29788cd113e16e404189e483b7054c686825305e5054e5c9815308fa076c4098dcf17de31ec40a947715a231ec2bb88ed053a313c9da8c88902b0e7c0e19549257a0cf41238ad101a6149ca1f818b186e07fc1b1835f08061e943aa8049102a48ca484c98d05e1204e23e8de9190d191e53391b48af755141784095834a02520edcc5d08fa15ec0a98c7b0c8e2b444098de917562a245458909047a076a484ca8b151208f40df893b046e346c48481271a4d204e14e8de90a52034c106823d1a56326447788f910f2205c982818b073e080c03e814706361012323c57b281611f22bdcc5d17de191c23e8de92496321a23ecb930af611f4b02881316652c8e0698605091a51a4b1e481388fa19042bd847d0fb2054c63d8ad101a6182c591935f10262fba591c47d0fb21e4c30587b30f62054c95680a51d0a03d417594eb123f0d3c2034813835e204c64046418fb20934ae2457b923e19020e8c8cd12f2230444f857b03a24b7248fc47d0fb2182c12294a702a631ecb188ad101a63c34afd8b648c83247c62e847d0c161f640a98c7b0c0a19045918bd716e649549af8ad101a60a745bb83e91eca57ec9568eca97af186c246850f053a2ddc3c28709184625044a288b90ae65532320c47d02a631ec3208bd708fa182c3ec864718524d7c568847d0fb249d4612875d079622dc0fc838d1aed2f5e0a98c7b0c822b443028c2f053a2f5a617c5110afb12342be4bd7a90230ba320c60b0fb20934320925517ae31cc614d275185131ce3c286190c0a123463991231b8a55da639c90918492f5e12687d90c820a7494c8d1c923f081c1068c1688fb2e4c5998c871d5623e440b847d17ae1e4c10a83c102a631eca9c90e901ea2b440698527123e31cc17e82fb2a0e0ff42018f6121ca313a639cc7b15a2149c75588f3122e23e440b88ef112618140fc8321120a55ec0a1951f0e06122c07d8bdda282153248fc47d042a43a45689539123e07e407d814297af321c5eb829d1a7232225ebc47d179e0cf41cc925924de4c244f4930f05560a3418383090a0e044c4954b63809a2d8a5c1c18b127127a62f885f3077d0dee13f837a8faf177c325c5f10f6111f623e8c5c89d3035cabc447d990e53240a98c7b08fa552c4769191053a33e45ee8b830f0a4cbc9e693b1175a13a45eb447d990e53240a98c7b08fa552c4769191053a2ddc9258785265e4f349d88b23169a2dcc274c7030396597c699447d990e0a7423e8c890c96313a23ec29d02a627a4b2f81cb1d5623b48c88c890f0a1d743dd93cd0e0634cc640415389d2054c23e8d150c1258143c987d90f2a335c5c187b32c462b4426787d717f513a668a8153268e11f430482211bd21e4c3ec879519ae1eccb118ad10a1214d426781f91e1a03442744b6b8be217cc8e0415388fa34543ec91b7049a091412584a303222dac61b815296d7092c3ec962303f218243c987b30dda46dc1268ad1186e31cc5a68d3516d64ed4361852f122212f2639c24b049a2b443ec91b7053a52dc9c788b718e511f668a8de908fa2d6468a860919b24d1c67085b90d861f643ca8cd715a2142429a808319da416498c890b113e233467a4cd988fa2d645dc8d15049a09145688c17040e06bc3ec91b719c2020c297829d19ea4f6c6768535014a3b6265ec1c310f52f261f5829b119d2c4609b84868faf034478644e997921b0c683447d89d237a43eb847d2c05054e66c815318111f5e2748b110fae4d1c5e48d3b175a32f43af954717ba249c6f391fd27ea2e0a69dc4e90fae34ea279c70909e534ee3ec92b68faf2c44274824d048a2b4469d8bdd0fae46dc5e486c328d614bc5d68d070ed251ba274c47d094606446a041db873e06fc6f781db042206942748e3c9a832f6c1e58ca28427084c138447d88fa37a468a4b65a55a3a6223ecb65191235042518191190e11f49a386cb2b661f6482c4cbd975a2f24361842288fb35141228d4d197a10048db847d255a1b2c76f8ecb07d247aa6a6cb231a622d3265ed275181232f41f385129a8b09341208b751a5649d46164d419a2a0e6469ec7d91aed34ee5889275170534562518d0f8322321a683cb1117062f249d68bd699f347cc5ee4cd996ea09145914cbda9f630220c8c191172532962d88d1489e3519475242a5854a4bca0edd4f9023a08da0c8c19103b613c264cc5ff294130869258c8883b70a740c881db13d232245d5c23d037e2eac05fc39d046e56fc0938113017d2eae3c285ff11f623ac47682372322049c9e68cca93d327a46444a039756080a4f4d24b17dd076e0c881db09e30f2463441db832231ec14e8c8918423aac0ed84f1079623c444f88ed232218943c2924b13d22b4429885b327624f343818c81092e07c409392ef2b664ab42398c7293d30e6465244f19d5623b48c8965f19121e1492593b1279a1c0c7068c2883b73aac47892ab0b6613c40ed8ad119123aac478889f11da46442d987850c9614c49d893cd0e06332c24b81f1024e4bbc4f48cc283b70caca868241022e32640d6838d03b6456c03e8a02994b09449758bfa99330cacb044c218c4a2ddc3c2924b16465324610965f15a214c447588ed11e2464444f93b1279a1c0c5b9849703e2049c5b592ef0d864ab423944f189e2) (q (ReplayFast.packedGroup 6 0x349e30f95e09a3b040c8ff4d1b8c0e16ec995883d234134563b593de9a2716e410393b907c61d1cab994d08153070c0544bdf918252b45ef85789a1f06e495991a09a0f1d5c48d4cf98fa646bc3ab92a9098e36aa67ac7930aae18743ab8cdf033a36aa679c7592b8d33be19493ab054247b42a2881b06a2248c0b880910fe933b6287848d272251242594ce384e217d426f867099c3276c0b84ca98ed2056260bc7571b5632440d4860b0fa64aa406f9450854f1e4c1538c168c5b187c3b58ca88a1b143431693f6827306fc11d92270271337620b841914ad04fe09f951299b3467c66f4073854201ca668c4170a01333e9ea95bf11a1332e468928c943709a450d46eb8e061baa50dd4eb1435330e1f08fbe86f33aac47892ab11da464443e85b30ec20f841c781b306f2323a651c23b1c6518b69fe862c993f1404089444b8896430a647c38f29dd08c6118863a991346fc9218692886346fc8dd87170e2217c48cf84309903182c37f8535288a023c9a680c901da03949b98c28985f556437f81f10eaa0322088c2991b8e08540888d9f185d31ee0899516985f09240df92270f86044c6174c73873651b2627c535279530be976802d034a307a616c747140d2d365a6836098531d546894c2587922f92611c3e107c6302a226c3c919c906ee3f19203037611342c24c21897e03d260dd1a71c990ef63b083bc98331844a174c17a6a6467a604c0eb28212fee35991e2821717542eb820b04123f2c0854bef87922d725ebc1bf173d2eae60d91a119692e7e1c28389067e0a2cb174b77834a2d925bad39117d92dce3b0870907792d9613b836696b31844944413b83ae04ecafa40c98c1203225a6d2f506bd226629a93828b5b0f842d6838f11312cf607280ed27165052599c127126d2c8e10a91c095c7049caf14a8b99d6387c67242a7839a3a1c3fa82a695131d8430c9193037247d22d6c5ad20dd299e3c693bb03860e6c3b48e5127aa07e446886592145190e9dd878d03860e6c3b48e5127aa2e7c23083890de6190a506ca0d12351f3e3aa875111a21f3a433c5a910cd12e62b184b894cb18443c6909f0f661ec437a95612a31288e3a88ddc941f5584ae7407380e6495a4e2c7d3138928363aa95610f9e1eca45ec8bd0fed279630489dd8a6a4d324e2d1b9060a242a490c603170a248453f4949929253e408987fa9293056409385a1046d24ee3c687d08f9f1f3c37b929a92171f2c2d093ae8a23144459144cd897e13342fb48d18e32044c93648c9a4121fb2458c18b24c108c62f18230907309a4a7589c4902b57f467195fd0a2a33ba409c11924391eb62a1863884af0f2460c41db8f3247045fe419183b6064423e815313ca095c4288bef1a3e2b441919643189d1a9e3e991b92ac24a9a19ac345233d095e12b89e4864b044403d419188fa076c0c886a7064a2b4419180d3066a1eb438980fb2bc62fba3d6cad10c0a054c61681bf253a4efc07d81272a72349c651848d11910c96192955d17dd1a9e23e86a715a20c8cb218c4f032211f43538ad10a5213bc06981530442095425189e50f5a1f6c786956501e91eb6acf871919011a9e23e86a70f5a321a353c1db08fa1a9c5078a0d25f11a9e353881318423172353c32518861a9c3d6c2c7189d1a9e1038ccf0ebe465c1ef8391037220f41e692b12bde328a321c28b06121a9a0c8c47d03b6064463d864315a21eb461683c9102a33ca3d6c32315122a2c1e4964319e632f46674643879233cc7ea893a811f125c0f887110e2e568c33791a7011d10c649587b481bf037ca5341db9666076c23e89e514aa10c227bc2150f26367c30596610fa6337457186fb0f5910c65f78261840e1d7c0d9919707be20e20edcb3308fa279452a89e50b7211f41ca81db04ae30240d78261296e334495d893d1dae537449388431d12252439295ac84c3302430d860b02a61f4c58791b90f96093c38c875b2986332c661890b088a1b0c73888b084af2e7423e4235824e548c8dd41db88fa054c12b81db16ea23ac59e88ed16b247f48d08d3683b7095c23e81531a1e076c5688259064651ac06985292c8655bc21882350c8603ec8c28bee846b2b442518d1b185a34ac10a8261253a08d42c7859f09ee42b4996443195a20c8cab79643071e0f2429480d328d61d7c0d986050946204c6708c1719ea4634a21864314ce01f435e80fb0b1e167c2d08487229215320edc2570ebe11f41c781b31a1e181419a81db1d561494a81918d28864d8416387470b9601f435e83cd17de27743c982151b3e054ca9c81171f0a288c64f91ab20620724a828ddd24da10c444e41db88fa0cd40ed8815aa7224ea12bc47d13ca095c5328b4c8503467c323425788fa27940a98d0f0946205475588f9102e234456882590646034c8d180fb230a095c3ed8281189d095e12c82571e1a03d417582dd2b690a0675588f9102e2b448d180fb06461494ab6805d079a23cc48b87930746128c3b4959f0e061ccc8a4854d2032399c17f8ff70502401a468c47d079a279446892372a72323a468c47d02a60f344f2825300ca3024ab28bfa902b11f44f281531a1e333c40a8ad104b20c8c4688c2d127a520469595b11a4d299e0698323079233cca26864293cb0c9423e493b879a328a463c2072ae1205691b81da90270f2467940d98396) (ReplayFast.packedGroup 6 0x182c30e87090ca21af462b89f70b8208cc2f6877f26a64f3445a919f128209e419d8698846714743da84df0dda113462c41d5879207543ef8ada83ab0ac43a383c9072a16ac3ae860b01c20c8c2d688c303aa32bc0939491237632b42f885290f6a1a4c37683d283ab0c8c1e485ad0ce20ac43a383950326180c2d5860b0e12147432886bd09ee1dfc2fa93cd1282250c4a291d72556245c53f8b8503aa1ccc20d81ad00fa1bb411984830c6e1eba27bc51d0f6a137c3768cad089b1ccc069848d2ca50f4e35e89148677475c20d8a7e84df1454088425d84ba1f0c07081910b561d7419d8193072a0f2413786c325ba4db449888cd07a652ecb198cae867709743e1826f2c660cec1e484f686771d741e492dd16ae2304466426fac96097607081910eba182c06e8193072a0f24158874704ba295436183cd25ba252c9b681f912522b9c46691d70dfe137c5748a7f0be2313a12ec0dd072a1d7445b41118d8609ba06eca55118d030e06180dd04921b8c5f982490dc6182c98a825d0222113212ec0e10c16447c0c882490dc62dc451b85c30c761b0c08883c90a7a142452d8cf102aa11144598c1e82231e4c08840dd8792037412e80e103220ceca9582b0867725cc58d89710d4d09765f980dd8792030c1218b0f0186090c3e1860b286a03840c880dd16ba339467886c3114a1454675854329c50376b2580c387920cec3c6825d0c1618743e980c3264a53944e78a0d0ce1030e1e480c301c206443c687d315362aec1ca80dd0a922b6a061c3c90fa6182c1f8936501862c6c06f8bff28d63042061c0e103221e343e9860b0c3a4d8c2fc87cd0ece1d8c3388d4112361ecc0618747233e08144bf9067149d13de1c88db689df4e843cb946c8677097441342b18c061f0212ec60b0f2609743e986770f961f343b18719022619c46a88bcf233d097612e885117e509763c9860b0c3a0fc412e87d30cee2c3c3e587cd049e16342c987632cc213dc10a89c51a16242ca9c96550bee0c2c6cf833b234e07e425f83530561097633884ef0c061e4ca9c8b251582064c1ca95650b0630343a381b309be2dc48e182050789019e1de8d390d4a233c460875d0b561de4544874b0822019c12e885b050912e606983e10c0616ac3ae914523de0fec44a8897232221e44498ed32b5a175c2e9871d09724c123efc395079216ac3ae83e10b5a4fa469a87df128624cc59c49138b56064cadd49119692236c5a547c183260e542c1ce810b0627aa277c19101c32c9c07042a7a2ce458431b903a84df1c2439a89111196464449740e181c20a9c27783c9072a344c5f280e10c0e16ec648818b054e13bc3e083c92cf6155c30e826f187e31140e593530ce24eec4fb865b916a3362137cc9103521d5cb3d891304de196c4ba8243021925d63ab891304de196c32b865301c2181c2dd8c9103160a9c27787c107921d741ca81a3035259ec46182710bea25d2489c0e10c0e16ec648818b054e13bc3e083c90eba0e540d181a90eae59ecaf988c319c6292445b895c918732ac45b8ada81c32e7448987571312109c67a86070b7632440c582a709de1f041ca8d132cf630144e486711922068c0d495170c0a181c8f48757084e46d437685bb2506106c0c58cef019603840ad924929be1af45ef883511864ecc10f47c18eba16e4ab783e1265652ec4a187df0f8224cc3928e8892271d5c4c4842719ea181c8da86ed054e13bc1ca8d130b764a0c20d8c9103160fc4127884902ca14245ce875d12262af455c8abf0c0a0f846764913864655bc6028c07278e244c71149898c0e16ec3ab9283236a1a3c67c925c89df341c277882787923182277c671131213bc64881a90eae181c2dd92831a8a33d46f087d3054e068cb3d956516e218140c58c0d147a081c6e8882710f2545c10f80cb19dd262667a8de10fa60a9c68d8bf289df32440d487570c0e46d42dd92831a8a51446f087d316e233d41f8824f02ca26245ce8c0d15c213bc666498987e233d412788490a1237843e98d4516e20a9c2dc86070b761d5c941841b1922062c68d94bb27d62b024baccd90ce10a9e15388c787922caa153c8c7067a4eec64881a90eae181c8da85bb25063514a28967b0aae18743388975054d231e8fc8c9103521d5c30391b50b764a0c6a2945119ea1a3c60b841b034659ec59486ed0f261d741f086710dee231c4c4860519da2a7c10383bd257e4ed49028727117e56e254fc9711642545c15092df237e17cc38b947f078526264c48b1f077a34e4a8b82a1065232da463c3e10eba0fc41278165153e18146768aa1118e2c8254fcb1f118e2a7a60bc3f11a9a305c59b4d4d9a0e2fbc67ac6070b761d5c9418c910352155c30e82150f2646d467a86db28a22c8c2b64d458eae33e6aac8670982f33e460b4cf5842a33d26a0d4f50ce1331e3618cc69a77020c59b42bd81062caa001c2bd000534e61f59640894317cc250449f89fe127a40fc79d2b850a1e3088286812b0e7c04a45db806a207a0a4c1490bb51e56126879494ff180c53f4bbf82a62efa69bc55f1e0902362bf808c9a6b06cc91144718b6a11c2457c5d5115d34ce13492d8913b2f3c44e49d98a5e2762277c50f09dd1f162cd87c48a070abc28145eb847636ea282c4ff0a0912862f584a0935f16e44d74d2bacbe456a3f0c7e10f5d))) (q (ReplayFast.packedGroup 6 0x55d4a2e8c0c87eb1d1c50387af12460d2c1a682ef1f6a1104b164115892e14dc08a8ce087bf05545f141db940e470a033c3c90186317c1e681f901ba2c9c1fa81db2aca019c1e1c0c318a1019e0618067190d0e46a3385f683b7037406181db07920f341fa839107861da449d81f90e32044c621864315d50f0e1e683c9018607e462f80c3144619dc15095b729d62f3c19883c307be2b7c51c832905010f0e06195a118a21d7c687439187ea0f341e481db01ba030c1f88a8f15222c1467b95a5194e1e4c2d592f90542334ca57956b2b424684687883d066223041c883c287eb05540618bf087a71e94427892a870b288c33b8611234e46d4ab0881f1255095e1a795e91255076e0aa80dd01860fc4095825503b6095c1e48cf70f1a562c65981c30736398a12bc1db02aa030c12b41db82aa030c1f8812b04aa037414c81db03860e6c19e8c431c720e1454887932c8a22720edc0c303b6562c62841db8f26055406189df13c230c433b8a23079a2ff40ed95b70542467c2f9833b941e46d2152c0350112351c2ed415581ba0554152833b14aa23ac47888c10bfe4b1c2d880c307a631143dc83f12aea1d1c5038ca3158d0f4e19d8a550bfe4b1c7168ac6872330b4aba433b879a295447588ed0bfe030c0fc8391067617fc9638c4487230e441f08ca486774b1c4fc87b907e20f4c07d812718b6146ca2742a5879a030c21c89a884bb067c19f937a82ab0f3406e81550676097415243d3837e0e6cadf93bb0de608e43ed8d9c867710e41528b6927b20f24563878d02a24f640fc8b27032223ac47888c10b621d7c1c8877b0d7a55d43a383c911f2205c47788930186137c2a68c590a4e034c62d95931aae0c8c20d8c5728ea55b2152c439104d05560aa823484bb06fc3b48333073605440898b9f034a299c0fc93630f4e2d9211ac0c313510756152892a82ab2d7c0619539194d038607a860d2601037ea2882f881bb0f340fc88c72aca037406183f12a72094c71080df11d623b48fe91a11651037e0618b4f2b162a8a06ed539162d030e07080c30c36081c06e81910aa616ac30180df072a06bc1e4891327a20ac441096391242209441583f50e8e1d24338841b23fa245c48d8c0927322dc425884a50952176439987370daa1e2c35f876f121a237c275870a81bf037c06183f101ba347c46340df8ce2559406e80c301be03841f88d1f0322019c59440df8ce203841f880c30c16037468f819101be05543e9878d1236530ca7a874707922d4c46d8b5482ab037c1f880c301ba347c5f740df81c20fc4061860b01ba347c0c885ab04423f540aa94c3254e1d1ca1c80df10662dc446d8b6e82ab1f4c1f880c301ba347c59b40dd87920554563867101ba030c070815515a2019cab28ac482ab030c06e963f01c2064410383e327a20c8c1e4867102aa08d40ea8c5b2776182c62c89f913ee034c29491ff01f610c406e8155046a030c1f180e103224f441e48b2b0736170c103963f0ce2075462c80d318ae1b2c36188db083a219c3a3818b16ee02a421d8f2901e23d9a0eacc5b0c161bfc4ee80ed01ca28cc4fb8b2b1d0e075211ac0c301c206441e4806718890556338956501ba030c070819100ce58fc62680e1018658fc0c8875d040e16ac30180670ce205543c9832307c6182c62580d30a5247fc07d8235236a1bb479787370d7a1b0c3498c48846b312c3a3875511b6322462441558c161bfcaac8747189a14d424b8c2f09b21c0c20d962711a9019e2a983e3040e0e441de869d240a1b5439e806681bb030c110860b0c3a037411a81550fa61e34a7283c90ce2246c3d9895d0f9d08d606e80c30c160c8cb2181550fa61e341e486710f661bf437b8a2b24f907562e1839b1901055641380dd973a037407081910b56030c0aa891b0e8e50e44ad89570d4d055656a80dd973a037206fc0df1221037606183232c861e4c1e680dd0fa6288c48d8755143623443e640dd81860c8cb218c528187055406180dd184905560aa80c301ba07543384233885622720ead565197505560ea85c301c206442d580c301ba182c0aa9315049218ec29e86710eba0ca48f586cb0ef6406c49383f523222dd20aac671046a075407081910c06030c06e956502aa2f8c5f58ab7064612e20aad56505321e4c2d595590dfe1d1c519945d126620b411983e1179e300c305853f02a908d606180dd079a07e4ab2875d25ba24cc416823307c22f8a119d685156d075606180dd184a19c406180dd01c2064458b95650fbe2f8a0aac5ab09be1bfc3a3945d1252475c2b2841b09b2137424d80ed2951037630580e101ba170c11f863b032207541199435146e05541e48c5682ab1f0c2d585530a1208fc2e1875d0c321b0c0aa87851bca0f744a1893526660e342228a090bd505562e18155071a27dc2f54155a23e1f0c3ae92dd118223345298ce702aa252c0c58c1e8467075411981d501ba0f2411a839104b908d606e860b047e170c31d850903aa0f2411a823f18ae09747188be118b509764fc89f718e6311211ac32302224e840938c5a83ab214406ec25d01c2064430580dd07920754a1a82350fbe58cc6554235ac96075652a81d504670f2456341d58ce20374070819114aa07540e583c904ba08cc11a8c56846703840c8832305621d1c1e483950226316c9dd86030b56) (q (ReplayFast.packedGroup 6 0xcd23e6cc1d00ce2e023e0c207181d1b4e2e193fa820f20fc8c940b397ce041c62a400b8166002c66040b38da602ca3cbc5b52c6d1e2ea7c87fa8edf0c84ae940b38166300239ec06706462a9a399c45711311c2e08b96008dc71474a2746d59a7631da35bc1af0b664e5a045c12d011519c633889b28d4b1a6c10d467180ce29b20e2c1c52945194620b8419193d192e308864b02bd177e5ee86510bbe17c469f46518e021b745ee464d9eb2469c07a4649aa5a1ec2054c68b2466004402980a910d517e6008801b01dd01be3c694f480d701ac03745eb855e03ba2edc5e32c8d17362f093d68b8f178ca1145ad8be2497a2c1c1bf047115f62a7887f0aa114de17f91b90a6d13ce335841911a213ca2b2c15d008a46922a4c52f18dd14de9f687cc8a1b006451b80f083cb07d40f285a2889b11345bd44f9a71608e227bc6b10b450e1e743838680eb22642c58df080e304a403a8071025113ce20b8a5689d7074c0cb405f8d06010c02f846911464542175c2eb1ded137629884dc86fb0df446b42e98d220ba46a442b78156358403182b689bb14942958af689731a3c9f044b3954e2c1c254c0831719126e24d8bb1177a0f845d2432f855e0cba24dcbb317860f9c5d344738a422bfa230c649162d11365538b07172236b45c6443b8d862e02218c78d26e10fe658f91f316a90fd67748f010ac63c2a1c1c383279d0f7e0328c0e879b170c0df934087930abc8da87b527da21621e1c76b0d6d0de629b84972c1a35ca1b6c20d050103761de80dd1b350d0612392ea86770db470f433587d64812158d57d0cdd0a5e56482898106318a140c50f0af909fe997932b128504ce27c85a282231b0c2da852f0eba13cc46684450222227c099847284531d743848229088a1732114c75d0c321b0c46684452665089e122840a81bb09fc56b40c3a9b2049ca98407381a63192033c67100ce0e540e780c307e203740398253045223ac14088f12556559414b961f079206bc86d890300ca0a240c8818b0c1e089c1e7873b251610542c6833321465234576429787920a5c06e878d27aa1c6408987150e0608a414084df2aca17fc9dd807300ce0e544e78c13182a336428681910b02524a14bc0dd2aca08a42ff8073052d08d661f85bd26a6196a114c0dd2aca08d2039c3f10186037403381cf1f56178c0e580730ed2056419981db8226428a039c3f10186037403381cf1f5617d43ed8073140d03761e480dc82ab07141088f8481bb03740aa81db04523112140c06704c31d1c3ab8a21032108a603385b9054254e48e1952d179e17cc51183290cb2105c08989cd11a2141c0d7961c83b70f0c0aac0dd0f1a019c1ca81cf07e206cc0aa8c8f2a06524c0c587470322183c26f83a12239055606e806704c205540618c5e82ab1e3406182a12a7254b41e08bcf13c217cc511832881bb019c2dc8395039e030c1f880dd02aa23ac47888c103b632d4ae8945d17fe1d1c50382290322524c0d68f848453019c1ca88eb11e223042dc945d0e8e073c06183f10c1e3e14113c067072a163c0d68b832515076e47588f11182019c2dc839501860fc4a9c8d5b0322436c14091c282ab019c2dc83950186334c65995391816308c103963910be414c0c888c5198903760338395039e030c1f881b301ba23aca81949306f223b44788747032247f4307932b03b6163c50e8baa81bb1d7c03380c307e2037467b83e10fbe34d40c889431da61dfc3ed87e481bb019c13080c307e254e461887df1ab60642039c7e50e8e0ac40c8406787920f340fc8067044e03742308341073601cc3c68ccf0cb2190a039c3c902aa030c1f88255044e037403381c30736443a033c22900ce23ac47691fd234201cc622422982aa01cc5f242278ce2019c47588ed23fa0cd4039833b149608a407d8207044e16040d6838d01ba2c9c47c881711e2227c47791d70bfe055406183f10fb606441ef92c72396589c3bf87030e1253d462d8c5907f214945cc8c572ab60954563864d23b50f7e03988268677019c19a83c911d623b403988f9105a31841f19627148e1c941fd433580e6019c2ff8155052f2fcc9638be480e719c4039829707c6019c47588ed23fa4684157956529d656dc50d8345238617cc62989f3065319dc3c982a1233e0cea14bc67100ce23ac47888c10b620554061956529d656dc65d8bcf068a470c140867707be16c4aba8747236a27048cf428187e2281c3a3843080e719c406e8b2703220a84ab282af0746019c47588f9105a23c446088ef112623b48fe85ff0b6205540618073040e468411382290b0203ec4f989ef052e0ca419a8677144653acadb8280866b3f5462585252322232c1f887db18a610ecb138dd70b8e1bb43818c4d0966556caef429780ce23ac47691fd2342081c4f889ed044e06dc0da822911de21e40aa80c307e2095456280fd019e1fac4328297200501ce3c98b27054255941f88cbb07f60c6c03987db07ea095421d86fd0dee2f8c3af9575066a1dec3a381f303ee1af48f58a071b12248c6cf8345069619bc40d844128f10cd61f887db2c461e4c593875f2aea1dec3a386bd23d62ddc50385c51c96026c61589231b3e51e419a443b85422f443d78d9d06a6248a039c2a12aca0abc41c8677144653acadb80730c8e1bf446843f587e21f6c81c83f50863) (ReplayFast.packedGroup 6 0x4ac01981910e9e30ec0c581d9188d00ce75588f12556230447791d710f223b4106861500ce154c5108a7f2bea103c33f84a51c861e143c3878914e200cc660433380f2076c2ff8067168e23ec5b341db8396055403c8625075e1da41998fab1952178c0ed43afa776072c0aa80790bfe189403387db1f564ad42708d9d0e8e09845b0898516ce1bcc3ae8525075d037e90b80de82b317fca0c841d0a3e29742238449031e12d43a4874b09210556033807903f218941f6945f186605542ca85a103920e8459686a50f2608541e082a9077e0d146cf815910ea1f44665811305fe5584258843f0dc209ec3d4860f06ce4a447f846e380ce311a352ceab11e24aac31280670fb637840c893e9188d12563ab92cf0e750fb6033807903f20f2c62a42359eea3d843b98f7c82e7482c4c54079853a01e2070c759118502061c490ba80f318940708eab11e2230495586a5010254e403c81731166083445d83ec82e754e431181cb073256fc45740798c4a020419386a501c205cc75588f1255654e403c8c4528d621aa03cceab11e223b48c88785041a4cbc4f193b113de27cc4f689f1189a1c0c3838705024e219418a831703220a8c03c860f0a0e11c42f98c49085e13e20b9c625010254e4352853101c23aac476885b2776072c1cc817313f21bcc962823901f6049ca278c5a82e71d7475588f12b7e072c9dd88ed2322188c3c2820d13c64ec438281730322183c23884950de608d4962940718e11256b468a0482e73aac47791d710f223b42ff86150aa6064c5108a7f019e57d423185d9260a1d2c0668495290d0206352862501c2020475588f1255605cca45889707db314c0c8946b0c1e22f20b9d60318c1042e2ff810a81031a94298862501c23aac47c881711e24aac477887911da464442d82210dc607e4068832102860f2c0a380fb01060174040886b0f262f3c9d782150b1e07241e082a907da0644b3e817287db019c9f495f513da27c42eb820b04120fb2435cc57188a4fa40ec88c518b91b8e2988eab11f2205c477887910b617fc0e5945f07320f0cadf81f901a2050c1e580fb13f208e42f182050bea087cafa8a0b0316447462e46a58c4a038442d886b11aa2b5431280e110d6216c46a8eab11da17fc371450d81721a9215bc0270a1904be09782b6922b16a498845378ca2549a16ec2dd0a6d152609585488153352c0544753975217e2001c67d000510de3a984368da708fc36944b989aa12e2046c4110119023e299808e8de756fc379491387362f5a485ce51173d1b2601186c889631844699431399ba0c4a135c4b104d5231e0338e5c8dc754e42d988c70dc52356874950d2c32178c2c781ad071a24e4a49818b2516054a463d53923224eec1cc965f039656fc1e18ac712a6278c8cf8acf258a501a435c86b28be08543c98d2b022e231a42dc7470eae216a231ceab11e24aac44f88c111de475c47685b30c2a14ac36192dd27e2118a463ceab11e24aac4608ac52b1a4fa48cc8acb02a61d1c4bd486b9a5607e41e58ac6823b049c089811c8f3b09dc1b3804d05dd1b8e5629245158d045e3ce945281c31b8c08b80e1166e54e42ff85df8a62242a070cb37022e1b8c07041738c1e57b2070cc9911f2205c4768531118e46aca5888f1118204ac31181f9064203444888147042a1e4c5e788d5275e01f41e083bf0b1e16542cf85a103920aa415585b112ee2ca4070817305f60bfc2ef874712561dd435e86ba81c304ac201840101c21d1c3d287a706a61dd42fb8ff10d7a3874610953301e9038606883210256038468b8f471ea21dcc1b78f4d10d63c92070d48f01c22436b0383668bbf1f5c3d78dcb0bbe03d47b94173880e3d4c1a780f524ca1eba08bc6e30bfe2434a9c8b37152e0c9c1208117228e16c40b985090c5223b45959331165105ce3288173021924366958a968dc7517c1cc86e31aee244a371c90d122a2cdc1938c9911da46440e58399078656fc9dd945f0dc646ac11c8b2b12ee1e148cf93b1258a1c0c1e9827706251b8e64c88ed01f6049c3718b30922b517c489c1f912230f2c59548c781f6049c463490dacbe2a5a485cb2923c22caa46ac2152a0e536407d88c782861b8c59f48c383520d9a457c8af041a3182452c8a515d922f66298c770b7a4caa45dceab11e24aac47791d710f24fa40c98a2114fe57d498287470836032c45bd411199122ce65a958d03b24fa442f8ce4915f3aac4788a19115e054c307823508e231da11ac557277608d2457ceab11de475c43c8193144229fcafa93050e8e106c065941118fd22961e58ad8912f4fa462948659d5623bc43c85ff0c2a154c0c98a210e961d2445c88af1175217e0c583cf02a5216e5108152904f17144134437886e1cea231c553032629fc46f846303ad213e4db806714dd1fbe65f8067175d134e269900084bf08f40df9650810f3f14890856322690186110825e806737dcac687ef03b226bc35f803300c222f404348398232204c2cf823690671834af344718a5e020c460889f255611c229bc0bb0a6d11c623889d8905716742c68b10904f0e6c0e181a5013207fa275c03309d5207e7da962d20c9186e1078bb28c2711142da861b03721d7c97d893e8017184c00547fb9a0a4cbc65c47eb9ca234bc1c347dfa216453c395914c8463049c11847cf8f0a)))) (q (q (ReplayFast.packedGroup 6 0x12948ca88ef23ae04541888e1515890cde0d289e704050c461cf81d7067a4af493783b1268a49640e18681169a0c1c184828319ba32f41558e41125646d208ac5a71c2a0e8c116862504a21d74aa4895512b2045454c426ba8ee02bc1358310807b46544788b51147628fc01e431182a6465447892ab06224fa414e8b3686230c440a9919511e24aac14e889716a10c461238399187a4c3c42d8b3684d702bc188947702a60e8c13585a71c2a1d7459489f113da0452188d477015e054c13585a70bfe18ac47892ab06224fa41168be2862308b458b426b873249bcadf92590612091c987828d05560c1c66e892a848f091caa44125a2820c44092811f1cad075e1348263169900f60eb803c815f0a74057411588c600f2057c0af022a318201ed19511e24aac47791d710f223b48fe82070b4e064c51081af273257d453f81d90079075e3618a2108c61dc49b64115815e0454a3b8ac682b3184460d411582a602bc28f811502b22b1a01ec74903ae06c4055803d2811056622e832b232a23b4479891711e24aac47791d710f246448fe82070b4e2cac0c98a21035e4e64afa8a7f1206075c07d81b101565024065877300fa1fdc0b888090a12042438493cd0e621e0c16b826a807b00f43fb817b0f6e0cdc2aa411582a602bc28f875d0b4e38540ac81151536118c5724159968a118c655411582a602bc28f875d232a23b419588ef23ae464446585a70bfe0e6462b84632aaa1b0c29584fd130225f44c18b570236045467e85670196106c5ac8432822b1d1c411919511e2227c477889311da46442d3822d031606542b1836308de11d419f807d022a05641fc451f815e08b45f240af815e147ca3b85788d4b209c24880cb01ca33f4016818b08f115fe0e186d7067e4b1498195868af718440474579a4962b5228fc0af28ee12961168ab6815f054c1168625015e465492588ed23fa4fd4252825115c20e6497588a4894b02bc0a9851f232a23c495588ef23ae21e447691fd249608342d385530bfe18540c9930d035e4e64afa8a7f10b60ea41d2817f079606c401e80ab081e106c2ec84a5276e200c3f18a831812289a28fd24b166d056610e8158896b03ac248d3bb0dfe1be454682f905ea09e4151866f1d0e0f0a06dc7a12b1d02be1168bf3045a2adc10685ff0f0a18540a98553232a23b42ec848b11e2227c46088ef23ae21e48c8822d0922288453f95f5079619fc01e84a5015e036c40192110eba118c21044918f0a1d744f193b116421c0c71b8e0d02362c741fc92ef17324b72116c033045a012431281192aba461407d85ff2a7207e4068830d8a622d0212ec355069e11e211bcbd51ea508b608c80330092019caae8ac882330464024806718a9084e413825d037e244c08e962f0b3a024c5e64015802a080a0a0c15912290466019811903162c9c0c8822d0092019c56485b1041a019c1e58531292a23fc4878deb03f21d1c065841b2822319208cc033164e064411685b1041a01242ff8067042604641c68ac90796326429881f911de224c62393750ebe31b4a5a878d0e8e137c63280d3292a158c8e4815118cd04661098033037e04645938191045a012403391dd08f2389c03e809915920f2c29881f9188e28049ba8c6d046e31940698491028108de3c68a0109be0754ab0893a842700cc024811904ba209c1cd84791c4e084c0338a008427084c01641198232062c01981a7032217fc2d88067009208b4577862911de475c99a87470c4a1b2cad782370fb61e34ad7818b0b622bbc31488ef23ae4cd43a388f3122e0c34631941918c908de3d7917b2c061bfc2a8422da7b200ca08cc5ff0b62019c024811915de18a4479891711e2230411680330c4a1b2cad78b270f1a064411b84b50e8e1dd43af8c46896b0c342a88fd322f2158c10e84b1a2da509c7b6430d8c22137c3da8cd5281d08de0df876919620e6c1c4830d0472178c38193bb0f1a1cc437687b50eaa333a08cc5b1009200cc0df85ff00ce08ec36595af164e064408c862911e24134460889f1a6e1d1c2584119929e046411b44b18eea15e42bf838d1406318a116c033009218943ed84b10bfe16c40338aef0c5223c446087db00ce1b2cad78fd922f608742a88f75099e1ebc3a3822d0ee912c6033823b2c1d07563b38763233e1e34a7a84df0f8e0752248c0fb124911261349312888f15ec17c40bf805a49241924049853a00cc1cf8033047a06fc11b80fb009217fc202831b064e07e406885312ba901262248333006608f40df839f2586054c05f839f1b9e08f40df941b024253e4223801583fa17140508015009238f2224c033047a06fc1cf92c302a60ccc101819f088f0694a0d812701f604744b5964d12cd0fb638e91288667502c01940bf806606fc11e80be83b7137c0fc416990da214c880415582d211fa03cc6ff0f5d00ce0aa953900f2019c62a80330f1a0ccc75588f12556076c0aa807907da06443ab84df088e07640c583a11789111e03c81db0dc50fb675588f125564fa437143afa3aa0222199c07900ce2cb2019c07903b60ccc75588f1255623b48c885b3041a055431280670fb609843d786ff0ff60ebc01981910e9e30ec0c5949503b22b72019c6250fb6064c9bb8032875f01e41998eab11da464403381db02aa18943ed82610f5e1bfc3fd88f12556) (q (ReplayFast.packedGroup 6 0x1a7c232948510321ffa07fc07d015e040c07d81530b4e17fc31588f3122e00f4666839f092e4714a028cc724e1033618680fd0202040c31588f9102e14c4190814711e6245c47888c111de21a447691910f260e8c30a875d01fe056435f86c101121fdc3fc922b089e211c2c2827304464ea46b887830e3a0a7c16c405d920a55ec381848b239d003e0578153019a23fc2ff85a70c5623bc8eb85670cfe1d1c312822d025601fc14e811511e6245c47c8817112621a443c879307461d24007803700ba1d7c08591c1040a52545f5410b8a6217fc47791d70b4e159c207889310f223c42a9822d0c2a019c39c89c317f2087c20f8141041608241e886ef0376223202ec793015e054c2d3822d180a2fd4a4a8205238100de3c981da801f14c43c9822d0bfe0344190830d043e051c10285d50416082402e83c12af60a5400786ed236a184461389d70215003e01b8321081e12f416c938504b6003a085c531081e17fc08541418bfe5152066c07f0f2619e45e780cd02a6064c0ca818b0bfe08b42d380af0c5623bc478889f11262c5c1cf81d703f20a841938d7712122fac4df89bd138209dc0698141087e11e45f441d78c4a08b40a985a7015e04ac2ff862b11e201fc47791d7022a064c58b839f0a6203340ca818b11e6245c47c88170aa6185415780d106420c3407a814700ba01f41018be30ebe05dc2a8854d08ba47742728089035a1fdc2c2844f0d7e1a8c39a41779e96100c7b940cd80fe29a403f81530c4a17fc11685a7015e04ac31588ef23ae04540a98193045a2c5c1cf81f9015e03440a985a70bfe18ac47c88170a620c840a3807d061a08b447888c103262c5c3c986790c22063c0ca818b11e6245c476829d280a03343af81590d7a1b0c5f484792082362411941598eea442425e40ff9a025664aaa40cd81f6272c4e38c0d01fe301c24b91c529c249c203fc3ef073e02bc0a985a70bfe1894033862b11da23bc43c91d703ae033410380cf00fe23fc67e8567292a1d1c06580d1083619fc0bb83d1111a4844210845d02b20a7464e941115150566065812b276a056465694111919056622e80cb073e4eec0e183c302b2504462c415981962e6c50f815882ef17fc0a985a7073e18ac47791d703ae23b48fe924b27ea05dc14e88b7192505de1cf92f12776070c1e18177064e504454286f305630be417a8279095d05de5148ca1234e1734135407f853a05dc6308177019a054c2d385ff0c5623b49da8c45015e054c2d385ff0c5623b48fe88cb019a258c0bb83ef073e23bc8eb81d702564eec0e183c305aa0c9c03f89f918b6315c8cf85c5104e15ec15842d587de070c1cf80af0a6205dc0c580cd02a6169c2ff862b11f2205c03f8c5723ba07e403e876e80ff1d742d385ff0c5623b49da8531031e23bc43c8207019e23c444f88c1039e019c36195551c12158c1cb847508de220c03f858108224e5c07e89f50f6d05de0a985a70bfe18ac47691fd019a4fd41e5924b07de0a740fc8c53064e0a7405781530b4e17fc31588ef10f2081c067839f23ae075c478889f112604ac9dd81c307860b5450b8a15143231fc37980d302ee32140a08c77104e0ac62238279116a0ac216ac1c30a62062c2ff85a70c5623bc8eb81d711f2205c47888c111da232c8fe86110dfe2a3450c849105aa03941d78c770b8a1a94047857f190a1c9442043af8386062c2d3862b11de475c0eb88f1113e2304361857f005a0a2c1c4858d0eb607fc03e94410c4d033606684a507de0e7c6bb40cd894a17fc0a985a7015e18ac11687d5075e23fc5f285ff11de475c2d385670cfe106c207874710f223b48c88553045a1854106821f292a032c0669411184e275c3a4878513c6176445693b0875f08b41d78be4892717142bd43af8faa12941f7822d17e6019c2ff822d02a602bc0c5820d075e169c31588ed2322154c30a878513c61d742ec93b109161c0c2d385ff0c5623c4460812b045a18945f58bed01a6450407d87130e4a1c843ba856309750ebe3ea8bf3064e169c31588ed073e154c30a92450f0a17642098be30b4e18ac476919127621c14383875d0a6223bc8eb81d711f2205c47888c1039e270416a8725137a124a0a0c6c302810b569dd81c30de6124454680cb01ca59740a380fb00fa501416a8bcd26e5042e0688321061a051c10f805d021503fe02e9191119624bc07f83ae89271dec3ba83970e961d2496943ef89260fbc11680af09e6054c58b822d032609849bb84fd8f5e1bfc5f544f3894a124e0a985a7015e17fc315843307de1894116812b04a20a7495b849287df02bc0a985a70bfe18ac477887923ae0fbc0c98261086629fc20d84f3045a17fc5f2820d043e5254065941117d513ce05781530b4e17fc31583ef08661296116960317c90fbe3ea80af02a6169c11685ff07de0e6424985df16490fbe0578625045a04ac12892eb07dd124e23184a487df1f542ff83ef12222cec5a143ef845a2c6c1e58b18827b007409e416da3fa40940b693e309260fbc0db81b5112104ee0c9883b107a21e4955813a894b2d742788b5088c717fc925947d168910ce47892ab11de21e447691fd040e064c0d793992b0657d2135c6112781042e01b810a815f09ac057829d15a90fe632c84f286230944aa44115aa920c4412840af815e09ac2ff81530b4e) (ReplayFast.packedGroup 6 0x5de96b90ba81bb046406e820904e605dc0ca827f052a00cc13b8c5e852b01248c788ed23224cbc5c4427f832a0a74645820b80922e5a0cac11901ba09420bbc27302320374104829d046600cc13f820b15a601240bb8aab0b920f9c0ca420b84162c1213fcac1157609de1f38785032909ce08c80dd04120a74119827304a209dc59a85b100923a942f28b0a84ef2de40248b1484e72a545518049152508ce06e8327006608cc126c7d9080d08ce1108251023108268e1816f0fb254ba06ec0dd1bd208cc08c823d17e103761198de918a205bc08c8327053a0934119823d1bd21d7c13980dd191637a46988c5e81bb0c9c14e8de90066470c15094eb179e29a42f182170662191c37686fd0dee1e9406e82a1152208243ce8345087e326c337828f061d09ce0dc8b0528c234c41f583bd15d61c0ca75837b24ad096e35e87de849b08cc6f48b94846700cc6bb822702321f5411e8de90159089e593800484172b040248ab4841330c469285111a5105de5548aab156a05dc54941d986ce06141b041d783ae167c22c892483af471c28385f309f106ee54b8ad5156e49d456341958a264ea20c7c23d00922cd20b7c0331aed0496555818f1569046601992ea81cf162c2cf820081a72f946228b2b0956318203cc8d10fa100f65ad8b1b0b6200f2019c03300f2025e196816c80f301e414e803301a6284462f8c8b14260e7c59a927507322fc46288241084620dc3c580e7012e1c2a03cc033053a01e419980d3073e23ac47691fd232204641cc812517e64cbc5f141258bfe2404a0e411991d623c495580050c1e0e345958d11073221aa03cc03301a60a7403c839d17122e5cb2f80c3960e49d45bd4079972a2e1c019829d073e034c5c48b97160e4cbc2dc8423294a251c3be87472502552c5c786ff01d615042d684de806701e408c803301a60e64622829d18a637a459487d9187206545f14079823200cc1c68de90c16030c14e80790b763244973818b024a09fc5f985b907ca414a092cb371a622c5a03cc29d0232030c10680330fb237a41c6815302de06cc03c83e7032a4dfc0d9812526420f143a384fc80f32b5499183c50e8e01e463f416f8fb237a40ca8b370f0a0cd458b40c3806637a408c80d3071a2cac14e8c610b72030c0a985bb19224b9c0c5816e8187034c305829d18c237a459581b30fb20e349918b850e8e20943d891fd23221dfc8c993b1279a2f943818c5b048a030a0b7cbe507d6414a08cc03301a62e240b78119170e10c45cb875d0fb206548758b7a82df034c5c48aa700661d7c3ec860b1bd22c1c0d9838d053a2e5c1f3932f0846250c4a289470efa4ac42b988e90b8246dc9af837525ce2e3c5c883ad02de2dea08cc1bb170d00ce01980d3071a075c0ec839918a22b142dc88eb023200144788be30c1e4aac238930b118a31220ecc399170d075e01980d3071a075c104820b18be51ac63a829d19164cbc4a192ab03b24fa442f4223a4ea0f94645937f0faa1e343f28152841706cc08c80050bfe16cca6694ef0c56062c47683cf23fa315c9fa8be884132b1c56981190d9e2ada0ebc03301a62a9c5c48b95231e23b48c8829d265e2e5a019c0d303ae0e7c1cc8a97166a2cac59480330b6213c458b41e5966e492c58b41d7873e2c1a0ddc39d160d06561938226831f2a4c93a8aa482ef16cc922416d8fb20934205415990de53020a3c10b1729034e069860b0fb22a1c95240d387320a741c6953929d6034c19880ad000a2fc4628869d191502b60568b9482833b9476785631d15049654b937f156d0456081861282172e5c5838b7b09562e1a056cb97015a2e1a080c0270036004c01180cc81ff14642988ab081a70c9c15094eb2b6e0d3c1a6834b251615d417882ef0b7a12e2066cbcf258102be5e7879900fe19e444e40898b6606bc950950e80ff044c08d83f880bb11c4478403d88c62d72007c5331b1a070c249400582a6169c05785ff0c56003c2198625045a04ac03f829d11de475c08a88f3122e23c43c985530c2a14c402e8bcf000a00f4a3e81b90ebe4e5c2c28b3701f6110c0fc94eb0542470419395b72d120d143238315061e17bc37687030d6a39cc398876d233e1af40f28d8914f900f603f86250bfe08b40a985a7015e04ac14e862b11de475c08a800f00ba02243c98679179e14c443c8207019e23b41d18067019a28fc649803d14762904a758b6b05420c9cadb839f02da0d143238d77199a467c3d2871716ee0492066c089015e054c1d181f929d60a8419395b70c8e1bb406680d3189503362d385ff0c5610cc47888c100ce33f41e8888d110a0e5ca2e85630976312a044ca6903f10176057853102a6169c2ff862b11de21e40078207019e10cc312822d025601fc14e91d7022a23cc48b88f9102e23c444988ed23fa154c30a82af01a20c841868cfd028e040407e818b031e01f406680f501fe51f40dc875f0b0a104459b839f040605dc2a8854d08ba4774044805d0fee2a0c3db40ff8b4e04ac15780f50c5623e440b85310642051c03e88f3122e23bc44988ed23fa1894594839f040605dc2a8854d23ba017462540cd82a6169c05780d119fa062c2ff830d0202040c31588f9102e14c41908147040e23bc43c80cf086623cc48b88f111821e4c14e83a30aa6185430880cd01fe06e43af858502b2))) (q (ReplayFast.packedGroup 6 0x6c66d087270e5a460a0bfc7250e5e45f20abc157063105ce0b982d305a23c1a0b9cef505ae3fb2070c2b31dd6158c79a40db85960afc7de856321b1023e1cc804981b601249788b970b62036cadf81cb00920464b2f83c302e608cc04780ff0c5e23b48c88b8913c62e42047d65f0b62072c02481190c4a049c11c85e302fe4654aa5918f0b5e054c070894d155a16f4047417f8396049c11c85f50be61d742d8862511da23c48c888c11712265c3c293b10e0654948a0853314161df4ac34173ab7e506c09381131a59036e0b9817f01b60464864829482ff036c13f417381b64bc408c8b9704ee2a9a06dc17f25a200c40fc817f000a183c08c80310362100c06d875701be07640f281bb1fe2183c2ab87a1249e05ca0f2c60f0aae534c42c857101c61e943d084c507224bda06dc8eb11de21e406d41bb818e02ec927821b27da0b6c3fe40db8c1e155c06f8bc50336062c0dd80cb1fe2036ca6941bb8bfe21c410f820d17c906c66da817e835b4a7c15982ba82ff00c40fc811925e2001411380310c1e037c3ab836703160f2c0dd8b2b17ca03442d98cfc82e73554ac74119979e046401881730732091c95e925924de4d149dd809706120c1c9878cdd1d9905ce1cc833d06be0d840c587470eae23fc0a9416f87fe10040acc159058a0b4c80e41599fc20b347f6415585ae44da08cc6250732522c92c926f060e0c2466e83110f2619e49dd8399067a1a045e783b124de496495e8b270386054c14185a70bf6465447791d7169a38e4155843f04f619ba084cef9058a3bd2080c03103f1037e04b8173270103760aa8484812f482c2b74089a826558a01ec2ff05fa3372019c6d515a900c610480dd065a00cc044960925e2025c01e803101a7322c59a8c5f24ea2fc2044c209012e022401e8031053a046464580d318162d3c93a8cb281a72cd41c98c5f04462fc2061c9411286475c44f833a812f559404b40ab8f4a0d8204bc0ab0c1e1d5caac8033223a068c0d484490f26337c06e810129d6082c1a2809681570824019882301ba0cb48e1816f054253acadb8219042e0d1432387a50f3a082c04bc15910ad022601e8031172900f604b80dc806300cc06e832d053e00f4b0480c3000a00c447588ed23220224055878513c64ec43818757089227045f684b502362f1418a83170352068c43040ab80660374196960917c9022606188eb11da47f414f803d041223bc43c80312496034c9cc80fb13f200cc002875708924eec06e832d096a02245e2858f039a071c0d49659158639a405540d3806600143ab8449277603741968983096a02245e2858f039a071c0d49659158639a4a8b80ab81be10b4151865b051a0c3a018c03301ba0cb401e92f12c122fcc01880c3007a4bc410488eb11de21e447691fd261a512c4c881ad011300cc002875708924eec06e832d096a1bcc1e18bc52c2a0ac2018c0dd065a00cc01e960925e22fcc06180dd065a00cc01e960925e2082406981e511d623b48fe9399035e081c06e832d006623c495588ef10f200142ff92f10b6204ac12d8bc5031606a40d18871011206c41d483a5015600c40bf80fb142a285c63f852506261f8c381880d0c2e042212dc7570892183c07586ff252612d2069c03d25e20a7c63040c381a6082406e832d0066582414f82d504b6034c10480dd065a00ccb04829f2352030c585425b81a6082406e832d006600f4b04829f05aa56fc1f489a1096a096c13994d481a709fc01ec033053e082414e827905b2034c2ff822d0c4a554490088f1007a0a6c9868bfe81a708b46a780d285b308b447588ed23fa2fcc63082d91aca4fd45a842d998c20f9462942d581862df214fc29f000a183c3c9829d01ba0cb4019875719be1124aac911d0dfa1bdc0d481a323864bac1508b6b29d6082c10c830f068a0d4418a886f10361c6c32d816319a10a7eab282788233046406e4295960e2dec93a8b8884f3037413c81198482046213cc2790f720824085427fa5e22e5a13cc29d172d096e2928bb68417046c63d420981ba00cc1a041d78a9213742398afa836f1d5c0bb41958c16335ca53854a81fb26ec0028a9081c32abc1168afe81bb00cc69e80dd01fa00cc0e583c3023208f46bb81b72b7e4bc40eb93bb172a08241068c8b14261e1437980e1064e0ac406586190066054c0ca85530c0657d413c82e1106219bc45a91910bb24ec424586ea81c31d5c32d92c5185209e4070833f2829082608c823d0412317a0ebc23d031e2c4a0cac3d3032a2d8c1b041b781fa03740db8119047a00cc19382090466082c024918f11da46449dd95bf03962e244cb878513c61bcc9d88b910e06049c0eb952504722a342f98bdc84170374978820a8467012458341b781fa0124553419587a60d9a07ec23302320944593815301ba4eec0ca822704fe070c0198327039e0fc462f829517e21e1410685ab0c06154c3ae861906d235d48f988f507d223dc4188941036a06dc07e80cf111222e41da84130f6e220c50983970de6096ca3d429582320944119822715a509fe9788c8a8467065408c8251172a08cc593815284ef16c4752827391da2e246ba8b7a846703749788b97171217ec4808b7a832b559406ec119046603740ca824517c5065606e8c5101ba06540248b86849b2c241168b4e81bb0c9c019824d01b9) (q (ReplayFast.packedGroup 6 0x4ee09d8f2305ae42ca09dc2d30275050e7f982b9201d04ee1688f7882270b5c78140fd9ba637542fb40f3960603cc28c851d15fd03ce5818afd0a623482053c76904ca09a40e5838a812b13840fc407f85e2086201ec5e12a1500ae168907a802b42ec13e95672465004600c823d011e00443c5825f02a60e7c71388b10891004600881bf1b9e0e7c0d280950029008671e92330cae1d5416c40198226187c00c860f0056008414e803d136e26ec047899d00fe264cb3081791342253499789472502463c4b785bf2ced01fe01e802b004226dc047899d053a52ac4dd403d80322c9c00c8415007a062c3ab873a807b0064b46802b007a023c2d8829d014e4d5c03f88f114fa29044c888c12b19029e01e822d0056023c4e6936b12e501fe015803d011e16c401881f90226105467e8e150196034406b895b16b228d201ec01900560a740108415152200f44f0807f14b22c9c3ab967d131e1cec2d292bd0316029c51c407f805601760189602807b0064307802b004200c40fc966105dd00ae00c802b007a019c4e9822d2cf6213a015c019007a0174015967b00c10176033801905f22c9c00c860f2d1a59ec1888a6100ba213a01ec0190c1e268c015968d2cf60c444d39013109d00ae5938018804f133c0444021acf600664cb8067004200f403f80190cb2009c42789d314ea29ac2ff88eb249616c4a5588ef065a291451891d7067a0e6c0a28b4c804f265c010803d00fe054c07e8005004e28e40898419082e00ac2838399006207e462082ee80570e644f080fb2a22522452c402793c200c40fc83bd276a1c0c408882509fe33749f4850901f6263ca3b814312d100860898415003200ac01386610cb2008409d85350a721b1407989ad1356269c22f820f883a083a079c2b5022604ec29a8a3705f203cc4b242b580ce044c09d85390a6a0ad45308a7701e71f6407942b580ce19643308113027614e43628535056e1054361820f17ee00c40fc87d901a23dd2107d0450c6e45c209dca37007a194427f830b060a0b5409d89d300ce264a09dc07f146e194427f83050276019c10789ba827728dc27f803d0ca20c2c18282d5003200ac53582b50b5606ac09d42d58032009c01881f90fb203bc403413b8ca203ec4d182f9049e0c449cc8207032606bc09d8fac856b28dc32884ff060a105433086591bd2363417c86c514c21b0c297912522da0b845fb81f90dfe28ca107c3f100ce0f8c17c82d5127a445c4b7852f1b1a269a078c25b10b2100cae6403d80fe006420c8559004e03c401881f902a6083c07e817901de0ad41168969007a372c177403d806207e411682ef150200c40fc86670cb21e4c10a83c10e0200f49f742b58062006401380ef03f2106433385590cb226dc047899d129a0ad4a3988ed23224cbc4d08dcb0f26085438083c1007a0bd215ac41508321424293815f135505e601881130032199c0158417004e1964010881302f23254380832b1afe001a107c0f1006207e408980190cce00ac01386590042182c3ec82452c0a18fc6bf85350e022ed2078c997041e213c17281130f860be4305966100ce29ac52280f1056a0c42172c11300321064015866d023a46ea15ac193041a019c530886714c6297c51940f180ce044c3e182f9082a006401385c3047e553c0b280f114c6511c530420f80fe00640158027004208b44dd89ad0bf608b44d18113232a4b1c4d0945f133a172c571896e80ff01fc335866d0cb2234400c802b0cda047466e407f85ca0ad44db802b0042006401389ad053a268c3c681130cda264c8ca88f9105a083c03f871905aa567c816899c841f264c4d0820f022619b438c83f909fe4f5407d850929aa23b48fe8225062606e45184313a6a2465c51642e58cb2044c3e9832712361d1c15a80190cd600ac3368417004e00844d689a711b626ac4688898856b0a74033878d0226006420b8a6b0626298c308833b14660b9429a91e50fa61bfc15a943a8677019c2d581130c3e19b4427822d13a653948ca832d18860d02189c06714d6180c2d5878d0cda0c4c3e9884f0a4a08b431489d3065a0cec1a0ca3103724e5c07d83f8867719ac32c83338736333a196c067109e08b44e985ab0622018421982f88627019c53586030b56044c20a80190ab200ac20b8313064e213c292822d0c52274c47691fd065a29149fa8a31192e06ac188825304c2207a196d53702250c9e305935e8627105433086590d8a52fc53042b5862618fa079c1130c16128c00c8667004e196401892550e0203cc15a431382c6052c3284311930a019c4b7430d88ce3b1217cc94d00ce258217bc2d321210bd64a693ef13550ad691982b485df0f2c52c42b583f20a8c01e8ff0800f0ad400342e58226105420c95f685c30c8418f896084e709cc87182c1226d0b661a4836285ab268c191894c85770b949b442b1899e18e2155c5f30bc614fc26d42a385ee1d0c0fc42a187b25a0a02ec05d0a590a7e1e18eb8852b1c5c44c427f88124b4412842798bfa554213bc8951136232c9408d8282ff0c6c0bf81b084e70acc166910284b7096c85982c12101096e15c82d32205091e43189b884672e345c8826f172d089e4fe80671329088e5f3806716f5086642c81f8841344040fc41bb83764494896871f225d06ee0dd87290e4644ca0ddc3ed224d) (ReplayFast.packedGroup 6 0x36c01880070d2248cc00981f92416014c1b9873b02a603849e7827d080a0cf472087d90faa021ca3b824116b2051c0028c8b19062fc45b98c50810f012406d8031000e1a44919801303f2482c02983730e76054c07093cf04fa0cf43ec87d5010e11bc04bc8e5000a2b4a043c007006207e490586912466014c1b980490e76054c0708e410946004c06d827d279e0cf41db87d90faa0cc46a486ed010e37bc9bc8097172a2cd4068832112d9025e0a9803103f200148ca8b87160e23b447983210a6206cc1c9887d122e1cdc757910d09c60dda043c0db0062001c348827d2466004c0fc920b00a60dcc024873b02a603849e7833d0fb21f540a9803103f202b406883211619012601881f92416001c1b986912466014c0098049279e1cec0a9847901be091414e86410496025c131833b080635240be864b0a7e021c07a8b07028212a409240f59fa23bcc2b18f7c81bf012406d8031000e1a4404b878f002a098c19d81f924160dcc919805300264f3c39d815308f2100c0be864b02d60f0c0e181cb04a1025e06d80070d2200c402481f924160dcc919805300264f3c39d815308f2100c93d804f011e1f8400a404f8062013c0fc4087857e0862024c0312416001c348923300a61cec1b981f90f26054c024847908061922024c0312416001c348923300a61cec1b9815301b609f419e829d03f20cac17e83b72b0a184495287d908060fd4a838021815a00140688ad2800f036c13180310f5e4b1400392291ad6194c32a86570042100c024879304d619a41e04049806207e43a2874d1a4500863d7803103f2001c91486530cae021c3ec87d500920084027cc5f07962e52010c03103f248a432a8745035a194c02780db011e008404b85f9287659b204bc08f0bc200c40fc81ad1ad6032c06d920b28ee09040b1810b0906001404b84950b4a062c67e91eb01bd00860ad85f90d36380401040df81be0adc8964049806207e400392290caa194c32b80870e8a06b402787af0fb21f5406d826319be09ac40280f701ea51dc12090b70042012406940df85660b3487f408784c61e4c8da826b0cd254b2003d2c50062482c0fc8113000e1e4c66f847b010d001e0898031241607e4003805301bd001e0898031241607e400380df8e76021e0438152800f00c4089800724661954156801b0ca61ebc1d987d90faa036c0979477048242dc3078cdf01be1dfc1498e3b0e0602b49bc828711da23ac0694287a3fa46443dd8cff17e504be1a880310226001c9198655055a008c00d80c724160a1c34587af0766036c3ec82631c0211d41848381025e1544a8291d9085a07b4128412f806248cc32a86530f5e1f543ec8113000e031c905828708ea1c6c272868b06120ab406082630a6e1404241858b03ae596416c8f9f1ede449c8ba812f21990b660eb803103f20b6441b8005015911d600380312466195415680c100361a2c32980c7241607e471d914117ba0a4c079848308ea0b64047883688eb45f4893872522e90ece08980db0809044e3d787d9258a00c490584030766014c1a8923329d200c40fc8d1924160bfc17e80c706560a1c8a08bdd01e6044c82743b3806207e439d815307ea0b5c163d05d2c523ec2043c08705960b347b48f770ac63bc206dc03106b20d2c1d980db24661a4416340db80620d5c90583590e760ecc0a9834b03f2013c23a80db11ae4a941ff84011c820fd425182cb203e405c4968fa881b70ecc1a5835901b62be21d9c03106ae482c1ac873b03f20ecc009804f08ea4f3c0a980e107fa11e61fa82bf200a3e9c2b1900c81c3038440740db80620d5c90583590e7607e41ff8401101e054c06d83f488eb1cec01881f90f5e0ffc2008474876700c41ab920b06b21cec0fc92330766195434883ff080206b43a2847582a60fd41658087810e0b5c58640e181b6038458644738f261662238c35d0d2a3524101446f95a608b45534465830e0edc71e429f806205640fc418d8dca0bc2046d275040e06bc2dc875d0c320e4c1f58335276a233ca3090530b9e1e0c3c08927031a16143bc877b0ce6023200cc019053d118e00c8c9a88bf00647f1426b803209aa05fc019017d033600c80cc83ab00640ea42138032084a22cc0190fd5113e00c878a888f0064326437980320de21c3c019070d10fe00c84f884af006412b438580320e12194c019065110c600c865a8273006409c442d803258ba211c0191679108600c8642883f00644854419803231ca20bc01914c9036600c80d8882b0064353441380324be2208c01913b5103e00c8cbc87f3006443d4271803209c21f7c019087d0fb600c9414827f006409f43e9803230621f2c01912550f4e00c938a879f00643e243c5803222721dac01929510ec600c95da875f006451243ad803255821d4c01921450e7600c8e868723006484a437b80321fd2086c01902190d8e00c91de86830064386433b803222d2196c01925d90c9e00c8ac28627006494d43118032261a17cc0190f350bd600c91a685e30064337402d803200b2177d61b11990b9663a852118f90b862c3859504010b6616b8f6c85ab19146bc42c791ae46d2160c2c1058a0b4c89642c1a1560b3484542b785824372104c03104110ad65c382c716f5097e3978fea843344147e0856321f505e6018814303f1051683f82d11e79))))) (q (q (q (ReplayFast.packedGroup 6 0x133c2e2847f0b221bec1c8428f8d5e149a00ac40307fe0bec080828f0406014c04484f3002a1624170832b0a5b2f542f584d70f4202f2147c2e90aca022200ac3ff0806080c13281010a2e080414781810f4a0cdc1f780148227496c1748d8080a71a4402981128723171426784d5098a135c23f80f50b2e0e42293c17d0d72133c26a847e8a2f0b8410086d12866166c03b428d966209bc59740158ca6197c1468014805700ac15f85168a3f41d41688f308a2f0ae478d45138dba1f5c34694e68a23136c080450d97aa05ca0b4c00702d1140e79882b91e2913fe85e8f40805700ac79c44fd8212040227cc4cf17a913ce022804d040505560aa8f5289e3532c76944e5a0be0b4c7f9447183721392216c6550859063e122818e822b145c08a43478a06040217cc35908e10636133818c850f0a1c0804117979e0be41df8117068e0bc2275c2690e820bc216fc55d05bd107e0e5841e89cb13942e885cf0669139630c87610b0a233a025cff10095138ea62926289c326c474d4297852e019c25944d389a6031a26fc07b00590a5e14b8b2c89bb13746e682cd1bb1137616282d31c5d136e5ea813a89a70cf44f444bb8976449a265c33d074112f625e82cd05a63a6a25eceb5058a3a8225dc2d32111042625d82cb021112ee08482d11fc112d62c69032831b1aa40c642b580ce0ad45ca44af9e060b447f444ad83d20962254c4cb243112962528d090a3a2bca252c5310a322bc224ac95100ce125201ac0350fe10f562d986e887a30f5403383d0864b336c0338bba83630f4c192802c823304640d84499845a2e2a24ac49317b214545e544938a5614645e341bb8e6e3edc31741b18fe62f020bfc1bb02fe1cac0d8442d8cba12641c843ed8d760bc202bc263005a104402b84da855f072c3038557089e0fb408e842d0bea4ad4962828b0c6e14dc09286d91a2a1c6a092c31706320b6409240f5855e03d206fc2af01bd021e157808688e30abc238445f855e1d1200ac2af002907e622f81f8819b03340fc41d583aa07e2248c2af09a505a6157816883bb0abc0ee40a9855e02a2242c2af0fcd11e61578f5888eb0abc2fc4447855e111a218c2af2451108e157850c80df01bc0fc40f9855e03e2210c2af27890e0e157838287eb0abc5664329865207e21f8c43103f10fae21181f8879310840fc43b3985207e21d5cb2303f10ea6a7a81f8874b0abc5b64381855e4e721bbc2af10090096157802486df0abc3a9436b855e29421a9cfd503f105f6157817c85cf0abc1734351855e557a0a4c2af02910ce6157869a85bf0abc36442d9855e563a16bc2af19a90ade15793ce85670abc2b042ad855e595a155c2af114d0a1e157958884fb588c0fc4275855e4fb210ec3a903f10866157897a838756dc0fc4197855e50ea0a0c2af0ad904be1578274818f0abc063412d8dee07e2076c0ed03f1049616f81f882330abc5d140e581ca07e2089c2af246503de15780f682174b143d7863724a103ae07581f881eb17bc2f485f50172557c0ee820281df247c95240df8bf203bc1bd80bb0781036e00082b305723732045c3c9017601fa043c15d03b900ee30587b4806335bc9324021804200c40fc82d1000e0b2c6e680cb29a63fc414e8d67007651dc6f491010f521e84ac78dcf0116421405680d1010d00ee20380db000e00c40fc82d10596420c0658ff10fb21e940248af5210a00ec3b990f48077001c01881f901963fc43d487a505a20b2c84194d30dbe1b2c91f856d20d2001401d40db800e00c40fc82d1059637340658ff129a6359c20387a50f521e8497f958e804300c40fc82d1000e0b2c01084011fc1022e01881f902322b4c0688b94810f2b5456283eb08de2ada024cb3507263142010c03103f2032c8808007806207e406d800706ba1a541a98d49245200843d2804910aa021c01881f905960b5c8838eb51f8a087488d80df09d5021e024800700421e94018869524520d4c0fc80871eaa0b347a1408781b6001c01087a500621a5491480491a920d7401881f910aa0fc4045896d1dda021c7a3408b806207e41f882cd1d063bc47b181d3010f0e940434049800e00843d280310d2a48a46a4835306ba036c0fc84031a32080c17d838100923bfc77d8efd1cfa3ba40e9836b16510126024820305ae40d47d89359207a0dac10e8b0880930b5c8134021804200c40038695246600bc9148d4906a60d7406d81f90092022c15f90ef1f822f4c873821d21f2065c06fc36b074a575c40e408b87e23d047798f611eae074c1d58f65010f0dac473817b2c21012675682bf1d0900860248031000e1a549198013245235241a9835d01b6482c17d80211bd2182c06f8c371aa2190436f82fd0e0253a404384a3055603840458edf1d1608743be408b811643447ec8fa1043a04b4554408b81ea43147dd8f952196074c04540f589c63f4425940e19d0a3dac79584e31ee9008601880070eae0d4c07087932a120d7461b829d0d2a352402482fb2452036c1f892d104fe073c0108e851de63d847b28f571e560dbc19c9610804300c401081f881c30124003869505fe0bec0189233002648a46a4920b279e031c15682fd27da0cac91687b30c2245045ee80f3095a45bc76c90cf09c645ea06fd3cf1089021e36591b7245d012606d8406800f036c02484070092) (q (ReplayFast.packedGroup 6 0x224cacd42938f4a012a059c0b31496088a135c463093d08d61698ee282270e840cc81128433116c72a420384aa07f624c8c6a83cb032c8db9497071a0404026880102a61b2c160877d23d6208470e41d7886204020a2c14505960b446e641bb958e0af462b4195881205e600a840480d301a40164173a46a0f420b6c28b03f1053e00a84088227140c15f851e805f00bc83b82d102e500be15f8172804b053c0808025005e044a0a7c021000e00bc0128101029e05b20b9cf3305723c5a0b6c025005e56420a7c01509fd05166ae82c51aa500be01786df004a040472094e70d0a1a340a086df0202539c34686851c8200bc012801507fa08d4168909b216a1dcc857414182022bd487a877322021004092c12505a20b2c84141259e8a0b1478a409d802a13f2017c09d024a00940808e410816050417e851305fe0cac017414185fa040428992e30c8206542c582ff0a0d0496080809d1c82009400a8108805f00bc5ee84ae813b009404e8101004a044e00a8007218d034e0a282bf05723c7a04ec0072b2100961b9810117aa02740ad8025008a1214069844f0151034e080809d17aa12140ae837310d902761b9810102262f5406982bb0656027420340d382022f54a3b8377024a15c406d81410f521e843d280a901a60b9c97b824100a2037a0a0c10110da049600a810117aa05840bc411385d604040be8bd506d6044c0b1814f024a1b7c92782bb053a541c0b6840b29ce01343d2843702a60e641498317015a1c6c002853b106e34da092c2eb02020dcc5ea811302c621dc0804113820205f441782eb02020dcc5ea829d02da044c092840b0a2621b4120814b1c6a1b7c15d84b929ce0134346843702a6039c25b8005058a0b94854412588024e6a089c2eb02020dcc5ea9477053a05b408984010f4a05d4b058381025e014439d848302a61914471924f2b96039c8268fad03263872089c101053a05f41b9836b17aa102c0a5886d0dbe493ca73871b0f261a3418b87b106fa0a4a000c0010572377a079c76b222a1aea058c42324c902a605487a5002a040407980a92b221ea405880db0ae20d9c3d0835081ff1ea436d828f29cd03ce200810101520054ac887a90162036c2b88bd5067213541cf87a106a24bdc06fd5910202054cb0380de81630054ac880a9020202c41b384010f524bdc0a9844101bf22ac7d240b1802a5644026810101b615c405480b1080a0d341dd80d301c6519c14740b1a8ee0054ac8804d08020bb408080db0ae202a405881e501a71ea43d083a48163040405480152b221ea4a3b804d08020bb40ec8361089220a40a5815b0316190406580db0ae20d1492c87a105ce1354213841104d64a0c2d2850d0d5e43dc8f5804919fa1df2054c01500fd014e02980ff0a3a2f62040cdb31b1e158c6e1402f8a1203cc8ac81d6802b1f640178509002a0cac20183ff0202001c3ea80d32b9a1ea43d287a1010202a437a80df016214c463a40dfab9a022426a92310226120c15583190e361acc06f847e8227573404484d5105e37cc35683190556120406fc5870b12037a069c02f0faa1f6419582ff05fa034c0898509010224dc6418531159d044e28e85190e122c12069c2ff0202100c017800701a60cac1ff905b1b8236fc7f787a90f4a1e841688f0901bf0d441b340d38e3e1d3417f82d31fdd02d663a9231190502c656580a98a5614bc569408189a231f42948ad280a703fc559402f8202100c04080a9016a014c01780150656100c1ff810105fe0bf436f80b1000e1ea43ec87d50f4a1e84073834701a6155c0a095810aa2187c6938361076e0492069c0e7000a0d840698049076e467205ac0810806040400384ae81630bf4a83838281030ffc017837301020276026898c810f401c15c8fe8810300bc080832b002a0dcc1ff808080a700bc00a832b08060ffc0808053010e13cc040c7a508f202d429685950b26156c2f680df0101021e0588087005e04041ff840300a612bc3ec82fd05fe0ffc201802f0dda0cac18d809d02262e542d881ba82271b7c1ff8403206e040402987a50f420864002805d03b20cdc1e28c5e8163021c17e941b005e1b7c08083ff08060cac05887d90faa1e943d0821901ce00141a38ad30ee65a2a073cb95011e02b2058c08702020ffc201802f00a612bc17e82ff0656100c1ff87d9013b153c2be85512806162c2cf80e705c607f2043c40302020ffc017808900a70ba40298202806b01ac04e402f800e100c08081730722128c08982fd05fe00541958403020202ec7128087005e014421a845d016200d47f640b185a63a347f78fdd1fce02c433d88a2886b0cac0898e2500a2100c1ff84f301760404210808707221f6417e82ff002a145c2a794030b16167c2ce84351cc2149c1a384b31d21149e0808049006a00142598e8c8a2f3fa4169904e89bf16542c8855d09bd14362c5858f00f500d61698f8f20b63a5c82380351ff10e4619584030a1a0402089c4030225005600a82fb0806040400395cc85d70cac132cbd50201044eae68100802b0054089832b02022f5419c82650842581c05c8557016a0a3e3d0926484cb044c1b983ff1319044e17d8403020202a60038088802b0bec20183ff020200542e28265011202a4089426587fe100c00a85c504ca0cac080828f0a2e0bac91f810109aa) (ReplayFast.packedGroup 6 0xcb41b78175092a46b489541498fca581a0a0c55b01b6099c36f82f0825f05340ae850c824b42a415c90fc8243095443b403382420a7408080cb04ca18248db803309660f2c0dd8287254e3544b0292ad1bda1d441588553088e162c09287171a05049609781250a5e0a92097c12506421184146808303ea31c2092c75d0c322a5c5658acf156e111417741218202525c5ea410d838201ac0ff4109865e01fa07bd0b3058a44da05bc4010011010e086804280d31ac4a124045808a02dc03440f58cbe195c19d81da81bf1634a1b40c19db6003438f8edc8153372c12740a38012102a04ec28502a9022e0458ec322ba11ac8b0408b81163b04236915e811711a41864081965a2f9c6368c6b0956311a029c62309ae13542ab92f725060d442c588128087065c1b14009802a0404029808104ce02ec045809d009a101407b842128ee028c02484d5249e133c1b99011202e3f8402186830f260e8c2519015009a0d6c33c96070416157c2138175084a4c5c4508ff5249a05ec1b8800881470054202809d02020d5c0ac409d800e005404e81008117014c051804906e6011c00a808100a6028c0248025099e0404133804d0176108404581750416060ca74924e81470054080815901460d5c20240a380a6020400a810102b219a40bc81d724b60d644198153059a0b1a045c0150202022c0ac87a50202014c04080150116056420280a303de493c02080a92c0e085ca7440a9802a04040458159004a028c029840503de01140a484cf084e4c5c18b9277058a097c7f440a3802a0404045809d82b20104023408b8102014c00a810106e610140eb834b0caa1a5c22f89e911ae19a415984d88103005408081ad00a60dcc43b4053802a04040038108809f3e6c7cb85631efd01260038041802a012414980490f4a005414f810100820054012807f017603dc0288bd502960ab4024874101161a1c0c6880b0d8d0106024874104d2005408084a3010201fc16d84dd0176013c1dc83b70922133415e842d00821a1c0c684eb0d5a1abc9c18317029611d421081290d960914a908053000a11bc28e8c828083040400a82bd00fe02ec160808b08421cbc72d86750081022e080801505820af420080cb0c8251dc120815b097a120c2368b8d18ea2cbc5f48e110b66074c67e404f802a020403f80bb0202137416d8401009209a422f8355085a061c10d8465048a023c02740818f4a0122036d24f07724992024c08b004a005408080490aae1834040806d0c46090404e959109aa4bdc02683512506065c2fa939e813b01b4045802500921834134810102de02742ba92830b1e08e40608121064d01b6024808b015201b404ec10102de00943068557002a13542608d550f4217da036c08b0f42012404580250c1a4a0c2c48575020202a40b780f50fb202041288401084e155c00a84a924ca02740b889e7014601b418b9277028102760c282690352082a040c08b004a012400a8101013a0204202409d89aa0422040c60d069a15d2024c08b004a027426a84c509ae01240a980f5002a040406f80a9249e0ee40b78d9705be17dcb03808081bf022c012809d09aa131426b804901ea005408094f901be05bc92783b90819027604e804981ea1f64045801502021004097823d024a0d9c85b82b7067a01240028b8707262c1a11ec025047a094407482ed06cd08f608080bb048210841b3412f880203d400a8101015256441208339121903d604587a901161e84045802501ea08f400a9591020235540a282690952067416c812f09fa100414c8367034a0ed43658140847b022c07a8025098a08f492780bb07720b2416a92650b360a3a16ac595051f51dc08081dd084207ec20081fe847b009407a8015020215c406d828e81eb51dc00a81010bc605bc0549591047a0e7c07a416f8bea17a42f785e3076e0b62097c0bb2745022e080816f002a01fc02580bb0202022c308812f06cd0b4e28c8c66859716442ad83ec857f0afc394872321610afe852871d214d0aee15d820d0f810aee30d8b7e82671c6c30f81330bed06c62c581b0855306445d6428585960b347bc417f80ca47aa039c0731591018e029806709490106233817f0e520c2c1848fc51f3242fc02080630d42228c14242a598e21474565427b803a15740c0953c84c70e741c541f798d6019c5ca41f58e12526200bc269002e00a47dc4163a36e4cfc29a91af284104e63e491d12be903f628a904c81f30a94764871d1d8d02be131826700fd01de2d0858d03ba10840ff401b979e006c5118cca80372f3c20a928d271a070c5e78385075a0afc03b801b0b1e0aec9c681c3179e1e6433c85c503da07dc0fa854706ce09ec057820b06d605c203bc25504b246ccaf1401b979e4a341d687990cf2188403b827b0d2202bc10591b5258a006c21f85dd11ae11ec129806b069640aa03bc1c3271a4a345e78385075a0afc3e587990cf219dc3108077055203e4962804b233a058c09782bd06ce0e8409c82b5263903e63d480f90d1e03f40a293f927e60edc1b0888706c903f6250879902c604bc242836509060edc32293f301fa0b147144077a4b2036cac880771f850afe19782ff02ce05ac0b0952d236a03e4348868f09060b5215ec4bb059a0b1485242bb9866094a0e1cbcf0f32070c04289b507820d142f983288557))) (q (ReplayFast.packedGroup 6 0x4d1c0354063a13a43cc8b280c11f9900fe21e87af012a000c15180eb0202128c01f8163019203340938582807f10f400f8003054603ac08084a300de03d48408fc1220600fc33e88e1109a22a403180a90992153c86b90fa81eb040407a83a7019a0404192822d171101be080806f236e10f403f831b00d503d67e790a121f203048b440c984b20322066c2550193403c7da8ff30182417a054d0fd215245fc0608fd6807b04043ed403798ce147468e401f887a01fc151803d006e1d5c3c9827d01da03ac21e81010cf20eec06683c10bde17cc10a80a9003e0974a0f85da80d708cc0338c6d18c609bc633403d806e23741d18003087a00f40358fdf1fde3f940b9918a80d704dc064403d820210f413e8003006e1d5c713879307820a8c1af834303f20cf40cd80ed01d601ac01e40c984da2e8401f8fb081832324470406b8bde10f40808159268e01a4a0f85db0c660434035829703323a4201ec3850fb5007e31b8d6c800700f4001843d054603b4072807f0202007c06083d303f203241ad92c501ea29340d58cf307e2116c8f3876b074103260fc80e501da0f4c0648171035600dc07a8cf307e2345485d40c9887a056408081f90c46062c18d85c3047e1b4c0d3934702de011478c85ef258a01ac3a3875b0192019c11940c9ab5e2e2c0c8860312bd03060808226814310f40ac831b00ce091c4cf401f807a000c0c5843d00fe0c6c15180ed01ca03ac065810101921d1c3ab835b0eaa1d441aa80a11602217400f81f90216018c0608123064a34345e0820d0c0616ac8e98b4c824708b46fe8bbe81830304033832517b61fbc2d596808217048c1a0887e8183019c47f82a9177216c4b4040a18eae1d1c0c580ed01ca0404050801f803e19c411688ff13590286308843d02021f6c3d98791012a03b40b880e501d607e41f2845b023a21bc97284ad1ca900f621e8101007a030421e82a301da000c0b88747014207e408080eb007a09541ad87550ea20d5481b856b021504de425888f07a1042e0cd843d0546000c05081f9020203ac01e82550316039403f84a30d9605e43c689b511a20754733946725e64d3c16584cd0319032621e810101831ebc9d281da814310f401e826902020a8c0758255179e129c4fb403d807a00dc1aa83ba807b000c21e82a301da184401e809f099202840b88dab0355028621e82a30c22000c01e809f09924d1c36580ed01ca03ac06080a103de007c06481db0d3203d43c8831121750326060843d054603b401e81ef03c2184431e8003013e0394a3381590c3a040425183550f3e13342c9845902f5030621e82a3000618740729467007a184404f84bf0b8618f406081590202128c1cd817a8183184410082e1038217dc0fc879f089100f621e807f054604040ac861d0006062c18d80eb0196093c0ef81eb0b862c9c060826906aa07e43d781db01ea42eca2286370bda00f420d80c908524d4c19d40c9844608cc1038067032224642d48c62818310f4151807f06360394a3380eb0202093c59381e903d605640c580ed01960ecc1b080c102160324119410b8b86056430e86110a7e46dc9a1879f098617dc2c98591242a0fdc3578e050cc60e1c005802881831d1c03381910576180c10f883511b216ac2b4409f90925724b0340299ca6392438f8e4e800710f415180eb00fe05d4001816f0302060c08094070215000e0c180290aba05d430e842d020210f40c28181003a01fc15180eb013e000c70080c10217067c12740c1847e4d541808305096a0e2c2ce87650ed60bc41f2810b026e20ac14b800d01821ca43918ee08007027c0c180290aba05d430e842d087a056400e82a301d6040430884a31c0205f411f83a1033206847548e9d00063aea0d0c43d02ea027c3088101054603ac0c1818512460564014855d0c3a10b40be823f003a38040d081990742060425182970b82138c13d91e30376074c73a844b1889074e38f9099000643b20ddd14b22aa425c89e90c122ae19f41b884768343040431b853f052e06820d6c00d1d7a1c7c75d41a182020e840cc8ebe82fb18740c081830aba00741278c790b8609ec18c871b17f613da04fc43d02ea05640c181851246040425194f902f6027c21e82a302ea157430e8183099a1324075843d02024d1c0c08185005203b40728611027a1b2c0be879f0c7a0a5c74c417d8c3a1ebc34c863306760a0c3b58262813f10f415180eb02ea4d1c080801d01da184425195c9013e0a5c7478e9700063a320bac1830aba10f415180ed01d6040430884a302ea18843c681db2c9e13342fb84c302fa09543a3818b031b04040fb806311fe3fa43ee904282fb04040148949033e09620bac43d054603ac08084a302e905ee00590031fca000c81e41758fb605e40ba81f682f31f6c12a900f1fe6417c001c0030fd905d611694f90f5e1d1c0c5825911fe06845c941718eae06aa0b7c535092e38acaa78305091d01b60b7806c82b3182c93441558d0e13aa0a0c47518f100c61ae80310f4a4402018c35d0d1a01343d187ab006205f4a7381410dbe15c41d240318f460d7401880b9084105262b880db06a102e605d80b90ae2036c93240318dea1eac3d187a506ba21b422f803128ee19e40a4403190da099c07184cf09aa05542ae81830061055602680cb029200b410594b3076a) (q (ReplayFast.packedGroup 6 0x3a401484d5098a133c01b87a10f4a1bec0cd80030c22447c6d5802b02c2090c06d80ff009e086cb03961707422632015c0170c760b24027809f131a0d9426580430435002e0318045000600acac88037004e002c88f87db251e4f640bf816b1af22544033877c801700a401b87a10df6000c08993bb005e1f6c005805a805f49640138003005200dc3d2891b2c6602cc0174063ab22011401480370f421e9401386f5000615042138063223e4d1c2e080170226059c2438453075d018e0138029006e1e94213800300c6005c08980d900b5018e01b87db004e4b2400185411af200a43d086fb27b2018c9dd833280c707dc15a82d280b7094c0444045805237cc014882f0052009c01b80450d961aac91f8157268e24ec3ed4045805200dc3d080270336000cac880db008a02e493286cb0f4a03a433187a1009e104426a842700b64924b038091090226342e087db1be632c41d0404f8336060c027405b83360ed40cf804f85be0d9201bc00310da009c0148003006e013c86384cf09aa05740b0848329b619c409280650a56275411689a4809f198c01bc02700521bd40cd80030c2200dc3c987b107ca431c00084cf098a135402d80e902ba058493281251b96536c1bd845b009e48fc09784810929013e092906b090625440338065087500de01380290df6066c001803729b6058486340378232431c00084cf09aa03a4071815d029a05840928065006e013c835923f00c62dfc1e38b7c80c70f4c0e280bf03625402027c6bd090610ec0e2849306de104201bc067045a0f2c1ef4027800601a4013804f00521e843d286fb0dea000c308832f0fb6066c06d814924ca00dc4c68313024211d443b822f04b224ec1cd8a78804f009c027c003065e21b201fc78f0f46222a013c0290006009c00180690fa6000c30880290f42018c16b87a50336131426a8339009e01bc03c9265017a372c0ee832f11c6138443b822f00e2019c0c8803f159101c611783d709364bf4187406f86a2027c11f82ce80c701bc0388063000611d463c832f062901c6001806900c6000c0a0807080f30cbc06d4071800600a43e986f50e361ad4197830e80c7018c01487a10f4a1bec37a80030c221c5c037833900e24794182811f01b60524b27803705e21cfc10d407183361e8419c87d30f4a1bd4308858b0b3e16742c88133017a0d441b2821b068a111a037c00300d30cbcac840638a6a00a43d086fb0336000c308951503e238ac44c86350b3e164422b84fb2a02047c0318d7901a61c8c015406383360ce41a8821b0e7e111a014c07f054600a40b081090005016e0748a7b0b220de2027cdab0fb5009e31b8026808b5644267807e807f04d4027403581e2000a014d5cd0005007e436800380060404113801d8f1a076c3a8875503aa01e2005c0a70761000e0058101087a01fc001803f063601bc3ed400b820210f403f8003007e05bc3ed4003800600a421e81db0f1e179c2f6803f003e0a8c07280eb020200d412a824f0b8601fc18d836706ca0e6c1c681e706920074a9e800b06321c0c0608223007a019c4318b96807b2e2c63683bd188d002e005807f0636128c07d812924621b2c03180c1044621ccad7403784d20d9201ac43d258a00f49398a4d002e293408083eb26f60d9c19f83a0805300fc21e807f06360a8c07581010fb600a401a824f012900d601a810100520e841a7803f0fb61d5c21e82a300fe000c18d937b006e025408087db087a18dc11381cb01da047413881f90bb60a2c22a86cc806f00d408080290742072c1a78757087a0a8c075807f0e8e007c18d80ed0196361c9be838b06321d6c0644029820200fc3ed8003087a0a8c0148c1f274208fc9a38e44805300d41cd838d020200fc3ed801f087a01fc01480a113a229cc5178a4305761f3a014c0350736007c080800b007e1f6c2e1838d0ea21d540cd843d054603ac03f879f0e8e0c6c07680e5019618441e78029040a17bc10d801d2a7a011483985a30d660f943888223018256a401b8ac8808b4bcc18c82f10e6631e2014c611087a0a8c076803f0f3e0f3c01a839b069e1d440cd807f003e000c072818900520c0c43792f307c900a608082a301d601fc3ed80ed079e06240fc94450016073c07284a300b600a4182804503e605ea022c4df17f601ea014c5c30632011403881fb0c6e00a202dc2a303f2016c251859320e6554c26685f70632130c0228063011603e415f4035820200fc3ed8755033610f415180eb0f3e007c00180e51c4e0d7c01a858d0b42164c1bf806909de07fc161964f085a520c27586b1063101a6054801f00060d7c01a875b0b42389c080803f0fb61d443ab843d054603ac03f879f0e8e0c6c0658637049e01a41e183af25e6032638180c10192019c583949b172d03265c58c6d08fa2cb430187c903264f4a060cc5500ce2e22034c34900d2554c00e8b332696037c035403580060d7c7138101007e1f6c3a88755033610f415180eb00fe007c07680e501820f4c227841f079a18d431b83491b46066401a8211235610b418284eb035a138c14b40c180060d7c080803f0fb6066c21e82a3003e02a471387510eaa1e7c07680eb0202184431a824f079e07fc06083491b46061c09e85a3085a114c27540c187120cfc0b640a9820200fc3ed843d00fe0c6c04ac16f00df) (ReplayFast.packedGroup 6 0x1cf43e98b97171a1b2c3be806b002a0fcc153401580022e2c3ae92dd210e249c5bd919115c63794060401380121f4c5cb860b00222c1c2e18249262a57245c6853d263e2e42008c0010c162e2c0088b8d286a088c49e9275250e0c7c5c484e7000500460008b8b072a1d7496e8927118223345c887c31da2088a004c60b00122e5c48d874700222a9ca618b8d11b61d5c5c94011800200245cb815912361a345c582270646002c09683131cf50026000860b00124d7c5c680110a462e2c191800b00022e2c3be86cb002603041ee9166802700045c586cb0efa1e4c1d5822307c60a9a008c60b00124d7c5c68aa70a7a1484365877d22f50026000860b17162e440048aa72966530c3848b07171a142c66188d30ae6000c42189452cca2e24b15822307c64cdc2eb87be801300045c5812b0e7a00045c5860b094604ac0098b910c4a002c00480c10f0a0f743ae87bd128e23a40084013a94e152c31f401180022e2c4318d43072a04c4583400b800204ac251832f01aa08da004c0010f262e2c1d5963f0445001e00082270831001691f8df3062d000e00086e3170d0006003800500020cac00140058c820002001c0030012002c0128611003e03bca748205254a1d1c6f081530002008461b829d28ee051c00281391669002e00187930cf20004a3b804b19be581c00584072cb60d3c3d7400b816e01041af4009800209040514001800e000400f80010fb2000c003804129d20eec06280b7002a0404004804a8003000400983fd000e0404880800100260ff400381010046009426b800b000600040088215254a0d3ca7440118026002c128839f0001002e000801307fa002c133838d000e040430e824b048a005c06580bb17aa00cc21085eb03ba18248db880103ca054c92782b109f213142c3858b001a01b41b2874704ae004414a8205153a04e42264017802600041fe802a8027002c20582fb02020bfc00384e51fe63fec831802505a2128c78694c709f2135474c905100be412a005c0070002040400b886c8003002c0018001000e04043c980268017000400580070a21002ea4b91b70016000400381010066029411a8ea28017004c000c407005200940038001029e091418d86fb04ce002c00c91b7292e0a74251810105fe0bec05286cb00ea03cc4cd82332caa131c07080d1158a2a5c55b8bc915a900a601481948057001c10440298006009400387930c224a94014950904a2009400082670dea1e4c080819b07ca0d7c01881e903be07b40d282fd077e17bc1bd8283043100a600180250c224a94003800104ce1e4c37a86fb00320edc275840705fa0d540cd919d068600a46e793af0b2a167c2d081c9033a0bfc1f7805905f61aec03e86bd005609346288261170d00ae0018dcf0912063c583402984a2000c0128611254a001c0008407068637841db919d05fa0d541338793053a006417f8907005209741f7842b01320162014c31b015a00146458c8304de31d200cc025000e00040128007020202ec21080190c3a0ac41af858700d9006605d8025099e101c17f82fd126e0b7417d924f04ce135426284d70df6040421080191b9609fc07380772c6a0014a6b8ad317e2322c641810718a1006620385950aae17bc7328239003200a2013c91d09b5004e0808007027500463d185f68007001c001400988420d7a001c003002a004403f81010096117c37380bb018e010416d84dd001202dc1b0835f0f4e108434485f6800700440808013015e0274139845f0caa197433280030cd2008e07b82cd05ed004e00380110202096c09d80bb04ea0cac48e8bd4802300940808611002200543d080070002493c15b80c7028a355490f4011804a18440808169004a040400883fd000e000492790b88023001c01380250c220404000829d056e004c011805d172a039c047801102ee05c471e402797120094308800718be023c0db80048017184419d80030ea21ec2001c33b05ea2472000c00b000200240a180028003002c00180012b220054863400180161844013801f00020eec07780270df61bd40058611003e00049528003077613ac3a38de102a6496414e84730f26133c065831b02c20f04102802b1bd246dc158858b052a049454e8139046500ae0928029812e14c4297851d0169007e05b804901550006001800b004e066c308802900560ce400f83fd1c7a05dc3d1800106a100ae01580028053000c014802b82c221b2014c0030016009c1cc93bb005600a40cd8001016100ae12081cb0786111a014d3bb00160e6400180270052135437d819b0c2217b42fa87a303b211241b383e9009a00acb039283005a163c0cb823904a100b6208814b02b60a44286402b8ed6077c0f68283071100a626286111bd21e5414387d9048a0ac419c84230592581c3d1803f07320d9a013c0350015005e1fe8142801700a437d8003004e00dc3d287a1008a002c26784d501d2038c027802b084e120c04d8091002e00b2015c00300521bec01b87a50f42002c027802b004e133c308802f0086021c029841106de1252027c19b0aba013c07f40538ce2019429587cc80871f6c267902f010e20e4029402f8fb6038c07484cf033605840a580db11c603fc027802f047640bc0218053902a0f1c4a84043899e014c00b8536805f086c24a8bcf06f100ae013800b01c6)))) (q (q (ReplayFast.packedGroup 6 0x4c3403088ef159221e42198c69000e020405984e701a221c40c587570e76496cb0b4007800216cc7558ac9086631a435b810318ce23c400087190c1e1e3449d95bd0b1a4cac62340058002001c03380051592003c004801318c6002c1798c66801700040038067000a004c00b800f039e0294564828918c600445f380090f721874113800d0a6a319400580c10b6e31a43ab8c910352068ca3582af0005002eb1d84390c6e0c8400540178002318c2978ac880270004003806700222f9c00781cf000a2b240098165002e0064a48852918c9005e000800700ce004c004801117ce001411380c10f0a0004033853908a22b248de812729221c0c38887170a02319403993b107ca122c2f886050a522504155803a80270004009800700ce00145648c670a3a00445f3800f039e005c106801918a9005e000800700ce004c0028ac918ce1474004801117ce003c0e7801718ca14fc00c80c113c6250443c91d70796007c3a387570f9231a200fc001087a019c21381db18d25a3c2d640198002019c56482150f2610e41df8321065e132c75b945f0331005e0008009000e019c633870900222f9c0028ac90c0a1234140857708723152009c0010012001c0338c670e1200445f3800515924d1c6328605091a15dc21c8012802300040038067000a2b2400781cf00120884103824f0022318c0b28c67107e4cf2008c001039e2b2422e8083014a1b2cad78e94801f00040038067165a004400080070012019c0028ac9002e4d1c11f8be70f72089c0078c670e1208ac01e840f0165003e000800700ce4d1c11f8be700121ee411381f1001e1c0c01e40178002001c0338c650032170c00b8c67003e2f9c11f81bf0461007e000800700ce319400b8c670c0a002400f80c1164e31a42a99596803f0004003820700ce00145648c65002e319c22885290c0a01cc00c80090f72170c1138299003e311c01e93b5066a1c0c45f85d31e4e4564135957b0dda42b401c80850545007e14c882724b226641848504802f0004003860500121ee403380051592123438480168033000400487b9000e019c0028ac90a7214fc6338c65091a1c2430280178aee005c5f3822b007a139c05940178002001c0048605047e06fc94e801386da0302008c001000e019c59685c300220024ad780051592318c29786cb0c1618ec3ae823f17ce089c5938013002e249c00f801925b9007e00085b5000e019c0028ac900121ee4623803d022a11c43818c670886226200cc001000e081c033800515922cb45938c69044e002400b8831019e1d744fd89ff06d2103c1cb80c111064d7447b81b525d1005e0008d75276a31542078002802700040338c6918c63194039841d09610046000800700ce2cb4000800700ce00145648c630a5e170c00487b90022319429a8c6700d6044411483210efe18dc1d4401180021b2c00380672b5e0044000800700ce128c6318b2718d24a1410740118c6e18c45938001000e019c36595af0012318c2e18c6911b61d1c67d8c47002246d401d80c10efe4cbc1f380c3071a1e5a008c41d0946567482240058002002400380670c16004c6328005165a170c98a82490c76318c29e931f18cd00160008009000e019c00b8be7039e004c632806524ea3154002853d0032318c36595af0a4245ec31a80110002001c033801318ca14848bd87930c16187427386f101ae47dc7b687a507ea0ddc1b996072c2d0066000811b0a7a1e4c0038067002e2f9c009860b00121ee42e08e3708a2556c2f9849d0e061c5c01e8117187e55fc4f4869302aa46d2002c00100121ee40038067002e2f9c3ae927518aa01942dc81af00263194305822718ce1c242878979007a318c2e0854519d20014000806709ce467406b837b104210bc634400599d20e3493784e724b20cf48ce830706120bec37880d726120dec8be80051ee2014406e40178002001c033801318ca182c00487c3286a319c63195af0eba16e428781d080270004305800700ce150c0098be70f86090ca1a8c6718c61b2cad780fc80270004004800700ce150c88f8b2d0c1627ec113927518aa043c1a9808d00060fe492c833d0b1e071c0e6839d09a646743d680570822057c2e38055008d00460cc83a122a50026000800700ce31b411387d312361d5409f40078002089c0038b8f00122e5c3e984168013002458386250026004409840138002001c5c78b8b00122c1c88f873d0b861ee49a3954f00d500460008007171e004421e8b8b00122c1c88f8aa70b86089c1f1963f172214d4a22933f13ca07e42ae81bd002618b400791fb171a1df42979160802700040038b8f17160024583911f0e7a000c46395a6802300040038b8f17160024583911f0e7a089c1e38b89081e214400188c72b4e088a004c00117160e54008873d002d001e0008b8b00121f4c5cb80130e7a001c5838395002f24f4ab7886316f6000ca2f8b88800f001c00acb271725001e0008017002a00245c580130e7a2a9c3e98b970946157c00c8b9100022e2cb1f8b7b17c2001c00140198002182c5c586251c6204c4431908717121af43c98692802f000400a800900262a9c5c587d3172e128c4638b27172618040008b271726154c41385c31716089c10982232c7e2e4429c84511c8e024cacb8b8905320fba00ac0010012004c55385291716) (q (ReplayFast.packedGroup 4 0x1c0fb8067160e089c006800307420f6414d83c711e2007413c8b8e801b00040038067001600140fb8fab195232c42f18b910e061c3c38a851909da00043c6800700ce089c10e83af063e39b45c7400b80020014003806703ee089c2d8800b27b205445538b911d4a23b447888f911e6232c44f882d122e003406082a1000632c4381919b04262e32006c001000a07dc003806700164f64553873d037e089c21c93af01f650c41c28b8e8017000400380670f1a00140fb822704460024ade93d517221c0c27a8aa70016104c5c4400b878e0f22004c007000a0ad2003c001000e2cb40048b2718d100260008009001631545c5800503fa07dc47588ef112623b48fe85b1000e2cb45f382070bfe1854113855318860e146238c6503721d7c292822511be03ec221800d18ce1c64283848b0be613a4327400d800200140fb800900163154113838518ca14945c588eb11de224c2ff848d09d2070a005c00100121e345c5800503fa07dc47588ed23fa001c59685ff17ce4fd400187692b7a319c3bb8ac907960f22004c001000e2cb400281fd17ce07dc63694ab00062e2c47588ef23ae16c42ff890118aa089c3c9800918d20e6c19e8b4d0826139c46b820305f21fa2004c001000e2c9c5964007800200140fe8be7171607dc0e785b31d56) (ReplayFast.packedGroup 3 0x16cc0d9838f042a53a4198837511024ac4940894309e10036000800700ce00245cb800503ee0034583800f2ba2088a007c001186900360008005044e517c19e839b233a104c9c08e3906f609540d288fc80170004003806700122e5c21c822307c600140058b0703ee193c1028b2709ce2e4ca3880028017001c0338009000a073c21c84e7028d0026000800700ce00140fb800b160e003411180090ed2003c946938d0e062e440828061154d003e000800b000a0034111800703ee019c583822701820f6c1ea8525078e00745c7400980120036000800700ce002c002800d171230cc96585a100350036000800b000a))) (q (ReplayFast.packedGroup 2 0xc06083dd232a4e1c3158b930bfa2e3c0058b8d084e1d1c3ae81e280170004002852b03ed000e00380670012001400680ad0002003c003806700122e5c006800307c2002c00281f72bc6557457180fb154e2e4418e851b04ee231c1fd400f8002001c0338009172e0034001876107c200140fb8b07028e) (q (ReplayFast.packedGroup 1 0x2400180c127ce2e5a002c001000e019c005800503ee465400a400b8002001c0338b0700122e5c00180c127ce000400281f70b66001c0338009172e) (ReplayFast.packedGroup 0 0x4002800700ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40611 : (runProg 6 (evenMask 217) (s40611,get4 s40611 0) p40611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h78 h84 h87 h90 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R Z7322 u16 16),(R u1 Z3 1)⟩,⟨Z616,(R (R Z4276 u20 20) u84 84),Z616,Z616⟩,⟨Z1670,Z5248,Z1670,Z1670⟩,⟨(R u45 Z2334 45),(R Z6420 u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z152,Z3578,(R Z7422 u64 64),Z152⟩,⟨(R (R Z957 u20 20) u23 23),Z4632,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1885,(R (R Z5397 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u49 Z2531 49),Z6725,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z305,Z3773,(R Z7626 u64 64),Z305⟩,⟨(R u87 Z1180 87),Z4882,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2044,Z5762,Z2044,Z2044⟩,⟨(R Z2783 u120 120),(R Z6925 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4079,(R Z7841 u64 64),(R u65 Z434 65)⟩,⟨(R Z1407 u95 95),(R Z5064 u78 78),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u43 Z2223 43),(R Z6140 u95 95),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3117 45),(R Z7054 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R (R Z7342 u16 16) u64 64),(R u65 Z27 65)⟩,⟨Z724,Z4340,Z724,Z724⟩,⟨Z1754,Z5271,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6456,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3632,(R (R Z7467 u64 64) u95 95),(R Z190 u84 84)⟩,⟨(R u87 Z1070 87),Z4744,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1939,Z5487,Z1939,Z1939⟩,⟨(R u49 Z2579 49),Z6789,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3847,Z7669,(R u87 Z343 87)⟩,⟨(R u56 Z1217 56),Z4930,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2061 56),Z5818,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2844 56),Z6944,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z489,(R Z4148 u78 78),Z489,Z489⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5096 u78 78),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2240 107),(R Z6232 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3186 126),(R Z7166 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R (R (R Z7376 u16 16) u64 64) u95 95),(R u1 Z44 1)⟩,⟨Z811,Z4512,Z811,Z811⟩,⟨Z1782,(R (R Z5322 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2486,Z6541,Z2486,Z2486⟩⟩,⟨⟨(R u65 Z232 65),Z3672,Z7525,(R u65 Z232 65)⟩,⟨(R u30 Z1104 30),Z4783,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1975,Z5671,Z1975,Z1975⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6856 u95 95),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z375 u16 16),Z3882,(R (R Z7711 u64 64) u95 95),(R Z375 u16 16)⟩,⟨(R u90 Z1284 90),Z4960,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2088,Z6007,Z2088,Z2088⟩,⟨(R u113 Z2928 113),(R Z6970 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4192 u20 20) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5152 u78 78),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u107 Z2273 107),(R Z6284 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3236 u64 64),(R Z7226 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,(R Z7395 u16 16),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4556,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1840,(R (R Z5372 u20 20) u84 84),Z1840,Z1840⟩,⟨(R u113 Z2513 113),Z6660,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3719,Z7576,Z276⟩,⟨Z1127,Z4848,Z1127,Z1127⟩,⟨Z1994,Z5719,Z1994,Z1994⟩,⟨(R u113 Z2718 113),Z6878,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z393,Z4012,(R Z7803 u95 95),Z393⟩,⟨(R (R u90 Z1355 90) u94 94),Z5013,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2173,Z6060,Z2173,Z2173⟩,⟨(R u43 Z3018 43),(R Z7000 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z593,Z4236,Z593,Z593⟩,⟨Z1579,(R (R Z5193 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u109 Z2316 109),(R Z6348 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,(R Z7295 u16 16),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R Z7327 u16 16),(R u1 Z9 1)⟩,⟨(R u45 Z625 45),(R (R Z4286 u20 20) u84 84),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1674 u94 94) u95 95),Z5252,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 Z2357 109),Z6428,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3591,Z7428,(R Z165 u20 20)⟩,⟨(R Z962 u23 23),Z4674,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1889,(R (R Z5407 u20 20) u84 84),Z1889,Z1889⟩,⟨(R u113 Z2551 113),Z6758,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3816,(R Z7642 u64 64),(R Z323 u23 23)⟩,⟨(R u87 Z1187 87),(R Z4909 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,Z5769,Z2049,Z2049⟩,⟨(R u56 Z2795 56),(R Z6929 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,⟨(R Z1411 u95 95),(R (R (R Z5077 u20 20) u78 78) u84 84),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2227 107),Z6156,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3125 45),(R Z7061 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R Z7350 u16 16),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),Z4368,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,Z5292,Z1769,Z1769⟩,⟨(R Z2457 u16 16),Z6470,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,Z3639,(R Z7478 u64 64),Z194⟩,⟨(R u87 Z1082 87),(R Z4756 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1956,Z5653,Z1956,Z1956⟩,⟨(R u113 Z2602 113),Z6808,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,Z3859,Z7675,Z348⟩,⟨(R u87 Z1230 87),(R (R Z4940 u20 20) u84 84),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u56 Z2065 56),Z5846,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2852 56),Z6955,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4158 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u30 Z1470 30),(R Z5129 u78 78),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2244 43),(R Z6244 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3198 126),(R Z7176 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R Z7380 u16 16),(R u65 Z64 65)⟩,⟨Z821,Z4518,Z821,Z821⟩,⟨(R u43 Z1793 43),(R (R Z5354 u20 20) u84 84),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2494 49),(R Z6606 u95 95),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z244,Z3679,Z7547,Z244⟩,⟨Z1108,(R (R Z4789 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1982,Z5686,Z1982,Z1982⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6860 u95 95),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z380,Z3886,(R Z7732 u64 64),Z380⟩,⟨Z1306,Z4993,Z1306,Z1306⟩,⟨Z2097,Z6020,Z2097,Z2097⟩,⟨(R u60 Z2949 60),Z6975,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4206,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1522 30),(R Z5159 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2300 45),Z6298,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3258,(R Z7237 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,Z7399,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4567,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R (R Z5376 u20 20) u84 84),Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,Z3741,(R Z7589 u95 95),Z286⟩,⟨Z1134,Z4852,Z1134,Z1134⟩,⟨Z2006,Z5726,Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R Z6901 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z397,Z4032,(R (R Z7814 u64 64) u95 95),Z397⟩,⟨Z1360,Z5022,Z1360,Z1360⟩,⟨Z2178,Z6076,Z2178,Z2178⟩,⟨(R u107 Z3044 107),Z7018,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z602,(R (R Z4255 u20 20) u84 84),Z602,Z602⟩,⟨Z1588,(R (R Z5199 u20 20) u84 84),Z1588,Z1588⟩,⟨(R u109 Z2321 109),(R Z6372 u95 95),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R Z7301 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R Z7332 u16 16),(R u65 Z19 65)⟩,⟨(R u109 Z657 109),(R (R Z4294 u20 20) u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5259,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6436,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z174,Z3609,(R Z7433 u64 64),Z174⟩,⟨Z982,Z4708,Z982,Z982⟩,⟨(R u45 Z1899 45),Z5449,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2555 113),(R Z6769 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,Z3826,Z7647,Z331⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z4915 u78 78),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2053,Z5782,Z2053,Z2053⟩,⟨(R u87 Z2829 87),Z6934,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z470,Z4120,Z470,Z470⟩,⟨(R u60 Z1420 60),(R (R (R Z5081 u20 20) u78 78) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2232 107),Z6182,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7065 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R Z7356 u16 16),(R u1 Z36 1)⟩,⟨Z772,Z4476,Z772,Z772⟩,⟨Z1773,Z5306,Z1773,Z1773⟩,⟨Z2475,Z6480,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z206 1),Z3651,Z7483,(R u1 Z206 1)⟩,⟨Z1096,(R Z4761 u78 78),Z1096,Z1096⟩,⟨Z1962,Z5657,Z1962,Z1962⟩,⟨(R u113 Z2612 113),Z6823,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3863,Z7680,Z357⟩,⟨Z1254,(R (R Z4945 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u56 Z2069 56),Z5960,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6961,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4169 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1475 30),(R Z5137 u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6264 u16 16) u95 95),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z7184 u16 16),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R (R Z7387 u16 16) u64 64),(R u65 Z68 65)⟩,⟨(R Z825 u78 78),Z4524,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z5358 u20 20) u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),(R Z6616 u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3686,(R Z7560 u64 64),Z261⟩,⟨(R u30 Z1112 30),(R (R Z4793 u20 20) u84 84),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1986,Z5697,Z1986,Z1986⟩,⟨(R u49 Z2686 49),Z6869,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z384,(R (R Z3987 u20 20) u84 84),(R (R Z7747 u64 64) u95 95),Z384⟩,⟨(R u90 Z1341 90),Z5001,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2101 u120 120),(R Z6040 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6980,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z573,Z4214,Z573,Z573⟩,⟨(R (R u30 (R Z1541 u26 26) 30) u62 62),(R Z5166 u78 78),(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R u30 (R Z1541 u26 26) 30) u62 62)⟩,⟨(R u45 Z2308 45),(R Z6320 u95 95),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3263 u95 95),(R Z7277 u64 64),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,Z7411,(R u65 Z125 65)⟩,⟨(R Z906 u20 20),Z4585,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1859,(R (R Z5383 u20 20) u84 84),Z1859,Z1859⟩,⟨Z2522,(R Z6685 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u78 78),Z3760,(R Z7605 u95 95),(R Z295 u78 78)⟩,⟨(R Z1143 u94 94),Z4861,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2020,Z5737,Z2020,Z2020⟩,⟨(R u56 Z2750 56),Z6913,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z402,Z4054,(R Z7826 u64 64),Z402⟩,⟨Z1371,Z5035,Z1371,Z1371⟩,⟨Z2204,Z6092,Z2204,Z2204⟩,⟨(R u60 Z3056 60),Z7024,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z606,(R (R Z4267 u20 20) u84 84),Z606,Z606⟩,⟨Z1625,(R (R Z5203 u20 20) u84 84),Z1625,Z1625⟩,⟨(R u109 Z2325 109),Z6392,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z7305 u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,(R Z7337 u16 16),(R u65 Z23 65)⟩,⟨(R u109 Z664 109),(R (R Z4312 u20 20) u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5263,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6444,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z182,Z3616,Z7450,Z182⟩,⟨(R Z1064 u23 23),Z4739,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1924 109),Z5458,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2574,(R (R Z6778 u16 16) u64 64),Z2574,Z2574⟩⟩,⟨⟨Z335,Z3830,(R Z7662 u95 95),Z335⟩,⟨(R (R u87 Z1200 87) u95 95),Z4922,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u56 Z2057 56),Z5795,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u87 Z2833 87),Z6940,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4132 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1440 90),(R Z5090 u78 78),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2236 107),Z6208,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3147 109),Z7114,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R Z7361 u16 16) u64 64),(R u1 Z40 1)⟩,⟨(R Z776 u95 95),Z4496,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1778,(R (R Z5318 u20 20) u84 84),Z1778,Z1778⟩,⟨Z2482,(R Z6504 u95 95),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z225 65),Z3661,Z7494,(R u65 Z225 65)⟩,⟨(R u30 Z1100 30),Z4772,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1968,Z5664,Z1968,Z1968⟩,⟨(R u113 Z2617 113),Z6842,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z365,Z3870,(R Z7686 u64 64),Z365⟩,⟨(R Z1278 u26 26),Z4954,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2080,Z5980,Z2080,Z2080⟩,⟨(R u49 Z2898 49),Z6966,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4186 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1510,(R Z5142 u78 78),Z1510,Z1510⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6276 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3211,(R Z7207 u95 95),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3505,(R (R Z7391 u16 16) u64 64),Z87⟩,⟨(R Z829 u78 78),Z4536,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z5365 u20 20) u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),(R (R Z6628 u64 64) u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z268,Z3710,Z7571,Z268⟩,⟨Z1118,Z4812,Z1118,Z1118⟩,⟨Z1990,Z5711,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R Z6873 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z388,Z4003,Z7759,Z388⟩,⟨(R u90 Z1348 90),Z5006,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6050,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2992 90),(R Z6993 u95 95),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z588 u16 16),Z4224,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1573,(R Z5173 u78 78),Z1573,Z1573⟩,⟨(R u45 Z2312 45),Z6334,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3306 126),(R Z7286 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,Z7417,(R u65 Z130 65)⟩,⟨(R u90 Z927 90),Z4600,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1876,(R (R Z5390 u20 20) u84 84),Z1876,Z1876⟩,⟨(R u49 Z2527 49),(R Z6708 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3764,(R (R Z7611 u64 64) u95 95),(R Z299 u78 78)⟩,⟨(R Z1147 u94 94),Z4869,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2034,Z5755,Z2034,Z2034⟩,⟨Z2770,(R Z6920 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z408 1),Z4064,Z7835,(R u1 Z408 1)⟩,⟨Z1385,Z5050,Z1385,Z1385⟩,⟨(R u43 Z2213 43),Z6112,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7033 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z612,(R (R Z4272 u20 20) u84 84),Z612,Z612⟩,⟨(R u30 Z1636 30),Z5214,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2329,Z6406,Z2329,Z2329⟩,⟨Z3352,(R Z7316 u16 16),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R (R Z7324 u16 16) u95 95),(R u1 Z4 1)⟩,⟨Z617,(R (R Z4278 u20 20) u84 84),Z617,Z617⟩,⟨Z1671,Z5249,Z1671,Z1671⟩,⟨(R u45 Z2336 45),Z6422,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z159,Z3581,Z7424,Z159⟩,⟨(R (R Z958 u20 20) u23 23),Z4645,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1886,(R (R Z5398 u20 20) u84 84),Z1886,Z1886⟩,⟨(R u49 Z2532 49),Z6727,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z309,Z3774,(R Z7629 u64 64),Z309⟩,⟨(R u87 Z1181 87),Z4884,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2046,Z5763,Z2046,Z2046⟩,⟨Z2787,(R Z6926 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),Z4080,Z7843,(R u65 Z437 65)⟩,⟨(R Z1408 u95 95),(R Z5067 u78 78),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u43 Z2224 43),Z6144,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3119 45),(R Z7056 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R (R Z7345 u16 16) u95 95),(R u65 Z28 65)⟩,⟨Z741,Z4348,Z741,Z741⟩,⟨Z1755,Z5276,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6464 u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3633,Z7469,(R Z191 u84 84)⟩,⟨(R u87 Z1071 87),Z4746,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1943,Z5494,Z1943,Z1943⟩,⟨(R u49 Z2587 49),(R Z6792 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z344,Z3848,(R Z7672 u64 64),Z344⟩,⟨(R u56 Z1221 56),Z4931,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2062,Z5827,Z2062,Z2062⟩,⟨(R u56 Z2846 56),(R Z6945 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4152 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1466,(R Z5097 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R Z6236 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3189 126),(R Z7171 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R Z7377 u16 16),(R u1 Z45 1)⟩,⟨Z812,Z4514,Z812,Z812⟩,⟨Z1784,(R (R Z5326 u20 20) u84 84),Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3674,Z7527,(R u65 Z233 65)⟩,⟨Z1105,(R (R Z4784 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1976,Z5674,Z1976,Z1976⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6857 u95 95),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z377 u16 16),Z3883,(R Z7717 u64 64),(R Z377 u16 16)⟩,⟨(R u90 Z1286 90),Z4965,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2090,Z6008,Z2090,Z2090⟩,⟨(R u113 Z2934 113),Z6971,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4193,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1517 u94 94),(R Z5156 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2275 107),(R Z6286 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3237,Z7233,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R (R Z7396 u16 16) u64 64),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4560,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1841,(R (R Z5373 u20 20) u84 84),Z1841,Z1841⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3722,(R Z7577 u64 64),Z277⟩,⟨Z1128,Z4849,Z1128,Z1128⟩,⟨Z1995,Z5720,Z1995,Z1995⟩,⟨(R u113 Z2719 113),(R Z6880 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z394,Z4016,(R Z7805 u95 95),Z394⟩,⟨(R (R u90 Z1356 90) u94 94),Z5014,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2175,Z6064,Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R Z7012 u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z594,Z4252,Z594,Z594⟩,⟨Z1582,(R (R Z5196 u20 20) u84 84),Z1582,Z1582⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,(R Z7297 u16 16),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R Z7328 u16 16),(R u1 Z12 1)⟩,⟨(R u45 Z627 45),(R (R Z4288 u20 20) u84 84),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1675 u94 94) u95 95),Z5253,(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6430,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z166 u20 20),Z3598,Z7429,(R Z166 u20 20)⟩,⟨(R u87 Z979 87),Z4676,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1890,(R (R Z5411 u20 20) u84 84),Z1890,Z1890⟩,⟨(R u113 Z2552 113),(R Z6763 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3817,(R Z7644 u95 95),(R Z326 u23 23)⟩,⟨(R u87 Z1190 87),(R Z4910 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2050,Z5773,Z2050,Z2050⟩,⟨(R Z2813 u23 23),(R Z6930 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,⟨(R Z1412 u95 95),(R (R (R Z5078 u20 20) u78 78) u84 84),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2228 107),Z6160,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3127 u62 62),(R Z7062 u16 16),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R (R Z7352 u16 16) u64 64),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),Z4470,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,Z5297,Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),Z6472,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,Z7479,(R u1 Z195 1)⟩,⟨(R u87 Z1083 87),(R Z4757 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1957,Z5654,Z1957,Z1957⟩,⟨(R u113 Z2603 113),Z6812,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3860,(R Z7677 u64 64),Z353⟩,⟨(R u87 Z1235 87),(R (R Z4941 u20 20) u84 84),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2066 56),Z5856,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2853 56),(R Z6958 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4160 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1471 30),(R Z5130 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6248 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u126 Z3201 126),(R Z7178 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R (R Z7382 u16 16) u64 64),(R u65 Z65 65)⟩,⟨Z822,Z4519,Z822,Z822⟩,⟨(R u43 Z1801 43),(R (R Z5355 u20 20) u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2495 49),(R Z6608 u95 95),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z247,Z3680,(R Z7551 u64 64),Z247⟩,⟨(R u30 Z1109 30),(R (R Z4790 u20 20) u84 84),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1983,Z5687,Z1983,Z1983⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6862 u64 64) u95 95),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z381,Z3976,(R Z7742 u95 95),Z381⟩,⟨(R u90 Z1335 90),Z4994,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2098 u120 120),Z6024,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 Z2960 60),Z6976,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z557 107),Z4207,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1527 30),(R Z5160 u78 78),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2301 45),Z6300,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3260 u95 95),(R Z7247 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,Z7406,(R u65 Z116 65)⟩,⟨Z883,Z4568,Z883,Z883⟩,⟨Z1853,(R (R Z5377 u20 20) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6677,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3756,Z7593,Z289⟩,⟨Z1137,Z4854,Z1137,Z1137⟩,⟨Z2015,Z5731,Z2015,Z2015⟩,⟨Z2731,Z6904,Z2731,Z2731⟩⟩,⟨⟨Z399,Z4046,(R (R Z7816 u64 64) u95 95),Z399⟩,⟨Z1361,Z5023,Z1361,Z1361⟩,⟨Z2201,Z6080,Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R Z7021 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z603,(R (R Z4256 u20 20) u84 84),Z603,Z603⟩,⟨Z1591,(R (R Z5200 u20 20) u84 84),Z1591,Z1591⟩,⟨(R u109 Z2322 109),Z6380,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R Z7302 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R Z7333 u16 16),(R u65 Z20 65)⟩,⟨(R u109 Z659 109),(R (R Z4296 u20 20) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5260,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2382,Z6438,Z2382,Z2382⟩⟩,⟨⟨Z176,Z3613,Z7440,Z176⟩,⟨(R Z986 u84 84),(R Z4733 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1905 45),Z5453,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2556 113),(R Z6773 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3827,Z7648,(R u87 Z332 87)⟩,⟨(R u87 Z1197 87),(R Z4916 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2054,Z5789,Z2054,Z2054⟩,⟨Z2830,Z6935,Z2830,Z2830⟩⟩,⟨⟨Z472,(R Z4124 u78 78),Z472,Z472⟩,⟨(R u60 Z1423 60),(R (R (R Z5082 u20 20) u78 78) u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2233 107),Z6184,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7067 u16 16) u64 64),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R Z7357 u16 16),(R u1 Z37 1)⟩,⟨(R Z773 u95 95),Z4480,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1774,(R (R Z5315 u20 20) u84 84),Z1774,Z1774⟩,⟨Z2478,Z6484,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z211 1),Z3653,(R Z7485 u64 64),(R u1 Z211 1)⟩,⟨(R u30 Z1097 30),(R Z4763 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1964,Z5658,Z1964,Z1964⟩,⟨(R u113 Z2613 113),Z6824,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z3864,Z7682,Z359⟩,⟨Z1267,(R (R Z4946 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2076,Z5964,Z2076,Z2076⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6963 u95 95),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4170 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,(R Z5138 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z6266 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R Z3208 u94 94) 126),(R Z7185 u16 16),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R Z7388 u16 16),(R u65 Z69 65)⟩,⟨(R Z826 u78 78),Z4526,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1818 107),(R (R Z5362 u20 20) u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),(R Z6618 u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3688,Z7567,Z262⟩,⟨(R u30 Z1113 30),(R (R Z4794 u20 20) u84 84),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1987,Z5701,Z1987,Z1987⟩,⟨(R u49 Z2688 49),Z6870,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,(R (R Z3988 u20 20) u84 84),Z7754,Z385⟩,⟨(R u90 Z1342 90),Z5003,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6042,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2989 126),(R Z6981 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z579,Z4216,Z579,Z579⟩,⟨(R (R u30 (R Z1542 u26 26) 30) u62 62),(R Z5167 u78 78),(R (R u30 (R Z1542 u26 26) 30) u62 62),(R (R u30 (R Z1542 u26 26) 30) u62 62)⟩,⟨(R u45 Z2309 45),Z6326,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3293 126),Z7278,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,Z7412,(R u65 Z126 65)⟩,⟨(R (R Z907 u20 20) u26 26),Z4586,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1862,(R (R Z5384 u20 20) u84 84),Z1862,Z1862⟩,⟨(R u49 Z2524 49),Z6692,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z296,Z3761,(R Z7607 u95 95),Z296⟩,⟨Z1144,Z4863,Z1144,Z1144⟩,⟨Z2021,Z5738,Z2021,Z2021⟩,⟨(R Z2759 u62 62),(R Z6916 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z403,Z4056,(R Z7829 u64 64),Z403⟩,⟨Z1374,Z5036,Z1374,Z1374⟩,⟨Z2205,Z6096,Z2205,Z2205⟩,⟨(R u60 Z3067 60),(R Z7026 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z608,(R (R Z4268 u20 20) u84 84),Z608,Z608⟩,⟨(R u30 Z1626 30),(R (R Z5207 u20 20) u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2326 109),(R Z6400 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R (R Z7306 u16 16) u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3403,(R Z7338 u16 16),(R u65 Z24 65)⟩,⟨(R Z665 u78 78),Z4322,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1731,Z5267,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6446 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z185,Z3618,(R Z7452 u64 64),Z185⟩,⟨(R Z1065 u23 23),Z4740,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1925 109),Z5459,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2575,Z6781,Z2575,Z2575⟩⟩,⟨⟨(R u87 Z336 87),Z3831,(R Z7663 u95 95),(R u87 Z336 87)⟩,⟨Z1201,Z4926,Z1201,Z1201⟩,⟨Z2058,Z5802,Z2058,Z2058⟩,⟨(R Z2834 u120 120),Z6941,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4142 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1442 90),(R Z5091 u78 78),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2237 107),Z6216,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3150 109),Z7116,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R (R Z7372 u16 16) u95 95),(R u1 Z41 1)⟩,⟨Z808,Z4509,Z808,Z808⟩,⟨Z1779,(R (R Z5319 u20 20) u84 84),Z1779,Z1779⟩,⟨Z2483,Z6508,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z226 65),Z3665,Z7496,(R u65 Z226 65)⟩,⟨Z1101,Z4773,Z1101,Z1101⟩,⟨Z1969,Z5665,Z1969,Z1969⟩,⟨Z2626,Z6844,Z2626,Z2626⟩⟩,⟨⟨Z366,Z3875,(R Z7687 u64 64),Z366⟩,⟨(R Z1279 u26 26),Z4955,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2082,(R Z6000 u95 95),Z2082,Z2082⟩,⟨(R u49 Z2902 49),Z6967,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4188 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5143 u78 78),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u107 Z2269 107),(R Z6280 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3232 u64 64),(R Z7214 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z7392 u16 16),Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),(R (R Z5366 u20 20) u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2510 113),Z6640,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3712,Z7572,Z270⟩,⟨Z1122,Z4838,Z1122,Z1122⟩,⟨Z1991,Z5712,Z1991,Z1991⟩,⟨(R u113 Z2712 113),Z6874,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z390,Z4004,(R Z7762 u64 64),Z390⟩,⟨(R u90 Z1349 90),Z5007,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6052,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,Z6994,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),Z4230,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1575,(R Z5178 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2313 109),Z6336,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7291 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3561,Z7418,Z139⟩,⟨(R u90 Z929 90),Z4604,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1879,(R (R Z5391 u20 20) u84 84),Z1879,Z1879⟩,⟨(R u49 Z2528 49),(R Z6712 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3765,(R Z7617 u64 64),Z300⟩,⟨(R u87 Z1175 87),Z4871,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2035,Z5756,Z2035,Z2035⟩,⟨(R u126 Z2777 126),(R Z6921 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u1 Z411 1),Z4076,(R Z7836 u64 64),(R u1 Z411 1)⟩,⟨Z1386,(R (R (R Z5057 u20 20) u78 78) u84 84),Z1386,Z1386⟩,⟨(R u43 Z2214 43),Z6118,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7035 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z613,(R (R Z4273 u20 20) u84 84),Z613,Z613⟩,⟨(R (R Z1650 u16 16) u64 64),Z5216,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),Z6410,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3355,(R (R Z7319 u16 16) u64 64),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R Z7325 u16 16),(R u1 Z5 1)⟩,⟨Z618,(R (R Z4280 u20 20) u84 84),Z618,Z618⟩,⟨(R (R Z1672 u94 94) u95 95),Z5250,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u45 Z2338 45),Z6424,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3583,(R Z7426 u95 95),(R Z162 u20 20)⟩,⟨(R (R Z959 u20 20) u23 23),Z4648,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1887,(R (R Z5402 u20 20) u84 84),Z1887,Z1887⟩,⟨(R u113 Z2549 113),(R Z6730 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z315,Z3810,(R Z7632 u64 64),Z315⟩,⟨(R u87 Z1184 87),Z4897,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2047,Z5767,Z2047,Z2047⟩,⟨(R u56 Z2789 56),(R Z6927 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4084,(R Z7847 u64 64),(R u65 Z440 65)⟩,⟨(R Z1409 u95 95),(R (R (R Z5073 u20 20) u78 78) u84 84),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u43 Z2225 43),Z6148,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3121 45),(R Z7058 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3432,(R Z7348 u16 16),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),Z4352,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,Z5279,Z1756,Z1756⟩,⟨Z2435,Z6466,Z2435,Z2435⟩⟩,⟨⟨(R Z192 u84 84),Z3635,Z7475,(R Z192 u84 84)⟩,⟨(R u87 Z1072 87),(R Z4751 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1950,Z5498,Z1950,Z1950⟩,⟨(R u49 Z2588 49),Z6800,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3854,Z7673,(R u87 Z345 87)⟩,⟨(R (R Z1222 u20 20) u23 23),Z4936,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u56 Z2063 56),Z5831,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2847 56),Z6947,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4154 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u30 Z1467 30),(R Z5127 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2242,(R Z6240 u16 16),Z2242,Z2242⟩,⟨(R u126 Z3195 126),(R Z7173 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R Z7378 u16 16),(R u65 Z62 65)⟩,⟨Z813,Z4516,Z813,Z813⟩,⟨(R u43 Z1789 43),(R (R Z5352 u20 20) u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),(R Z6568 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3675,(R Z7530 u64 64),(R u65 Z237 65)⟩,⟨(R u30 Z1106 30),(R (R Z4787 u20 20) u84 84),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1979,Z5675,Z1979,Z1979⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6858 u95 95),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z378 u16 16),Z3884,(R Z7722 u64 64),(R Z378 u16 16)⟩,⟨(R u90 Z1287 90),Z4991,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2093,Z6012,Z2093,Z2093⟩,⟨Z2942,Z6972,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),Z4194,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1518 u95 95),(R Z5157 u78 78),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u107 Z2277 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3239,Z7234,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,(R (R Z7397 u16 16) u64 64),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4565,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,(R (R Z5374 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u113 Z2515 113),(R Z6670 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3733,Z7584,Z283⟩,⟨Z1131,Z4850,Z1131,Z1131⟩,⟨Z1996,Z5724,Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R Z6883 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,Z4020,(R Z7808 u95 95),Z395⟩,⟨(R (R u90 Z1358 90) u94 94),Z5015,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2176,(R Z6070 u95 95),Z2176,Z2176⟩,⟨(R u107 Z3041 107),(R (R Z7015 u64 64) u95 95),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z596,(R (R Z4253 u20 20) u84 84),Z596,Z596⟩,⟨Z1584,(R (R Z5197 u20 20) u84 84),Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z6352,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3322,(R (R Z7299 u16 16) u95 95),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R Z7330 u16 16),(R u1 Z16 1)⟩,⟨(R u45 Z628 45),(R (R Z4290 u20 20) u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1678,Z5257,Z1678,Z1678⟩,⟨(R u109 Z2360 109),Z6432,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3601,Z7430,(R Z167 u20 20)⟩,⟨(R u87 Z980 87),Z4692,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u45 Z1892 45),Z5443,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2553 113),(R Z6764 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,Z3822,Z7645,Z328⟩,⟨(R u87 Z1193 87),(R Z4912 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2051,Z5774,Z2051,Z2051⟩,⟨Z2827,(R (R Z6931 u16 16) u64 64),Z2827,Z2827⟩⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,⟨Z1413,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1413,Z1413⟩,⟨(R u107 Z2229 107),(R Z6168 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7063 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R (R Z7354 u16 16) u95 95),(R u65 Z34 65)⟩,⟨Z750,Z4472,Z750,Z750⟩,⟨Z1771,Z5298,Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),Z6476,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3642,Z7481,(R u1 Z200 1)⟩,⟨Z1093,(R Z4759 u78 78),Z1093,Z1093⟩,⟨Z1959,Z5655,Z1959,Z1959⟩,⟨(R u113 Z2604 113),(R Z6817 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3861,Z7678,Z354⟩,⟨Z1241,(R (R Z4942 u20 20) u84 84),Z1241,Z1241⟩,⟨Z2067,Z5903,Z2067,Z2067⟩,⟨(R u56 Z2856 56),Z6959,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z512,(R Z4166 u78 78),Z512,Z512⟩,⟨(R u30 Z1472 30),(R Z5132 u78 78),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2246 43),(R Z6255 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3205 126),(R Z7182 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R Z7383 u16 16),(R u65 Z66 65)⟩,⟨Z823,Z4520,Z823,Z823⟩,⟨(R u43 Z1804 43),(R (R Z5356 u20 20) u84 84),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2496 49),(R Z6612 u95 95),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z249,Z3683,Z7553,Z249⟩,⟨(R u30 Z1110 30),(R (R Z4791 u20 20) u84 84),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1984,Z5692,Z1984,Z1984⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6863,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z382,(R Z3980 u78 78),(R Z7743 u95 95),Z382⟩,⟨(R u90 Z1336 90),Z4996,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2099 u120 120),Z6032,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6977,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4208,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1533 30),(R Z5164 u78 78),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2306 45),Z6302,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3261 u95 95),(R Z7267 u95 95),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,Z7407,(R u65 Z117 65)⟩,⟨(R (R Z904 u20 20) u26 26),Z4570,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1856,(R (R Z5381 u20 20) u84 84),Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z6680,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z292,Z3758,Z7594,Z292⟩,⟨Z1140,Z4858,Z1140,Z1140⟩,⟨Z2017,Z5732,Z2017,Z2017⟩,⟨Z2734,Z6905,Z2734,Z2734⟩⟩,⟨⟨Z400,Z4048,Z7818,Z400⟩,⟨Z1362,Z5024,Z1362,Z1362⟩,⟨Z2202,Z6084,Z2202,Z2202⟩,⟨(R Z3047 u124 124),Z7022,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z604,(R (R Z4265 u20 20) u84 84),Z604,Z604⟩,⟨(R Z1593 u23 23),(R (R Z5201 u20 20) u84 84),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2323 109),Z6384,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,(R Z7303 u16 16),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,(R (R Z7335 u16 16) u95 95),(R u65 Z21 65)⟩,⟨(R u109 Z660 109),(R (R Z4309 u20 20) u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5261,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6440,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z178,Z3614,(R Z7443 u64 64),Z178⟩,⟨Z1042,Z4734,Z1042,Z1042⟩,⟨Z1913,Z5456,Z1913,Z1913⟩,⟨(R u113 Z2557 113),(R Z6774 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z333,Z3828,(R Z7651 u64 64),Z333⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z4920 u78 78),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u56 Z2055 56),Z5790,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u87 Z2831 87),Z6936,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z477,(R (R (R Z4126 u20 20) u78 78) u84 84),Z477,Z477⟩,⟨(R u60 Z1432 60),(R (R (R Z5083 u20 20) u78 78) u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2234 107),Z6188,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3143 109),(R Z7094 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R Z7358 u16 16),(R u1 Z38 1)⟩,⟨(R Z774 u95 95),Z4484,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1775,(R (R Z5316 u20 20) u84 84),Z1775,Z1775⟩,⟨Z2480,Z6488,Z2480,Z2480⟩⟩,⟨⟨(R u1 Z213 1),Z3654,(R Z7488 u64 64),(R u1 Z213 1)⟩,⟨Z1098,(R Z4767 u78 78),Z1098,Z1098⟩,⟨Z1965,Z5662,Z1965,Z1965⟩,⟨(R u113 Z2614 113),Z6825,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3866,Z7683,Z360⟩,⟨(R Z1275 u26 26),(R (R Z4947 u20 20) u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2077,Z5972,Z2077,Z2077⟩,⟨(R (R u56 Z2865 56) u64 64),Z6964,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4171 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1492,(R Z5139 u78 78),Z1492,Z1492⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6268 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R Z7187 u16 16) u64 64),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R Z7389 u16 16),(R u65 Z70 65)⟩,⟨(R Z827 u78 78),Z4530,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5363 u20 20) u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),(R Z6620 u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3707,Z7568,Z263⟩,⟨Z1114,(R (R Z4798 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1988,Z5708,Z1988,Z1988⟩,⟨(R u49 Z2692 49),Z6871,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z386,Z4001,Z7755,Z386⟩,⟨(R u90 Z1343 90),Z5004,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6044,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6988,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4218,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u30 (R Z1544 u26 26) 30) u62 62),(R Z5171 u78 78),(R (R u30 (R Z1544 u26 26) 30) u62 62),(R (R u30 (R Z1544 u26 26) 30) u62 62)⟩,⟨(R u45 Z2310 45),Z6328,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3294 126),Z7280,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,Z7413,(R u65 Z127 65)⟩,⟨(R Z908 u26 26),Z4588,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1863,(R (R Z5385 u20 20) u84 84),Z1863,Z1863⟩,⟨(R u49 Z2525 49),Z6696,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3762,(R Z7608 u95 95),(R Z297 u78 78)⟩,⟨(R Z1145 u94 94),Z4867,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2022,Z5742,Z2022,Z2022⟩,⟨(R u126 Z2768 126),(R Z6917 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z404,(R (R Z4058 u20 20) u84 84),Z7833,Z404⟩,⟨Z1383,Z5042,Z1383,Z1383⟩,⟨Z2206,(R Z6100 u64 64),Z2206,Z2206⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7030 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4269 u20 20) u84 84),Z609,Z609⟩,⟨(R u30 Z1627 30),Z5210,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2327 109),Z6402,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3339,(R Z7308 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R Z7339 u16 16),(R u65 Z25 65)⟩,⟨(R u30 Z688 30),Z4324,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1742,Z5268,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3619,(R Z7463 u95 95),(R Z188 u84 84)⟩,⟨Z1067,Z4742,Z1067,Z1067⟩,⟨(R u109 Z1930 109),Z5463,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2576 49),Z6783,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3842,(R (R Z7666 u64 64) u95 95),(R u87 Z340 87)⟩,⟨Z1215,Z4928,Z1215,Z1215⟩,⟨(R u56 Z2059 56),Z5806,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2841 56),Z6942,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4144 u78 78),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1445,(R Z5093 u78 78),Z1445,Z1445⟩,⟨(R u107 Z2238 107),Z6220,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3151 109),Z7158,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R (R Z7373 u16 16) u95 95),(R u1 Z42 1)⟩,⟨Z809,Z4510,Z809,Z809⟩,⟨Z1780,(R (R Z5320 u20 20) u84 84),Z1780,Z1780⟩,⟨Z2484,Z6524,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z227 65),Z3668,Z7497,(R u65 Z227 65)⟩,⟨Z1102,Z4776,Z1102,Z1102⟩,⟨Z1972,Z5666,Z1972,Z1972⟩,⟨Z2628,Z6845,Z2628,Z2628⟩⟩,⟨⟨Z369,Z3880,Z7691,Z369⟩,⟨(R u90 Z1281 90),Z4957,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2084,Z6005,Z2084,Z2084⟩,⟨(R u49 Z2911 49),Z6968,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4189 u20 20) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5147 u78 78),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u107 Z2270 107),(R Z6281 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3234 u64 64),Z7215,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R Z7393 u16 16),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4552,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R (R Z5367 u20 20) u84 84),Z1837,Z1837⟩,⟨(R u113 Z2511 113),Z6648,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z272,Z3715,Z7573,Z272⟩,⟨Z1124,Z4839,Z1124,Z1124⟩,⟨Z1992,Z5716,Z1992,Z1992⟩,⟨(R u113 Z2713 113),Z6875,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,Z4006,(R Z7797 u95 95),Z391⟩,⟨(R u90 Z1353 90),Z5011,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6054,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6995,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4232,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1576,(R Z5182 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2314 109),Z6340,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,(R Z7293 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z7419,Z141⟩,⟨(R Z932 u84 84),Z4620,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1882,(R (R Z5392 u20 20) u84 84),Z1882,Z1882⟩,⟨(R u49 Z2529 49),(R Z6715 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z302,Z3769,(R Z7622 u64 64),Z302⟩,⟨(R u87 Z1177 87),Z4876,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2038,Z5760,Z2038,Z2038⟩,⟨(R u126 Z2778 126),(R Z6922 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4077,Z7837,(R u1 Z414 1)⟩,⟨Z1388,(R Z5062 u78 78),Z1388,Z1388⟩,⟨(R u43 Z2216 43),Z6120,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7036 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z614,(R (R Z4274 u20 20) u84 84),Z614,Z614⟩,⟨Z1668,Z5217,Z1668,Z1668⟩,⟨(R u45 Z2331 45),Z6412,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,(R Z7320 u16 16),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z7326 u16 16),(R u1 Z8 1)⟩,⟨(R u45 Z622 45),(R (R Z4284 u20 20) u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1673 u94 94) u95 95),Z5251,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u109 Z2356 109),Z6426,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3585,Z7427,(R Z164 u20 20)⟩,⟨(R Z960 u20 20),Z4656,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1888,(R (R Z5403 u20 20) u84 84),Z1888,Z1888⟩,⟨(R u113 Z2550 113),Z6742,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z318,Z3813,Z7639,Z318⟩,⟨(R u87 Z1186 87),(R (R (R Z4905 u20 20) u78 78) u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,Z5768,Z2048,Z2048⟩,⟨(R u56 Z2792 56),(R Z6928 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,(R (R (R Z5076 u20 20) u78 78) u84 84),Z1410,Z1410⟩,⟨(R u107 Z2226 107),Z6152,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3124 45),(R (R Z7060 u16 16) u95 95),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3433,(R Z7349 u16 16),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),Z4365,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,Z5291,Z1768,Z1768⟩,⟨(R Z2456 u64 64),Z6468,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z3637,Z7476,(R Z193 u84 84)⟩,⟨Z1076,(R (R (R Z4752 u20 20) u78 78) u84 84),Z1076,Z1076⟩,⟨Z1955,Z5502,Z1955,Z1955⟩,⟨(R u49 Z2591 49),Z6806,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3858,Z7674,(R u87 Z346 87)⟩,⟨(R u87 Z1229 87),(R (R Z4937 u20 20) u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2064,Z5838,Z2064,Z2064⟩,⟨(R u56 Z2850 56),(R Z6951 u95 95),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4156 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u30 Z1468 30),(R Z5128 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2243 43),(R Z6242 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3196 126),(R Z7175 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R Z7379 u16 16),(R u65 Z63 65)⟩,⟨Z820,Z4517,Z820,Z820⟩,⟨(R u43 Z1792 43),(R (R Z5353 u20 20) u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2492 49),(R Z6604 u95 95),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3677,(R Z7541 u95 95),(R u65 Z239 65)⟩,⟨Z1107,(R (R Z4788 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1981,Z5679,Z1981,Z1981⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6859 u95 95),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z379 u16 16),Z3885,(R Z7726 u64 64),(R Z379 u16 16)⟩,⟨Z1293,Z4992,Z1293,Z1293⟩,⟨(R Z2096 u120 120),Z6016,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2946,(R Z6974 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),Z4205,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1521 30),(R Z5158 u78 78),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2299 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3242,Z7235,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,Z7398,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4566,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R (R Z5375 u20 20) u84 84),Z1849,Z1849⟩,⟨(R u113 Z2516 113),(R Z6672 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3735,(R Z7587 u64 64),Z285⟩,⟨Z1133,Z4851,Z1133,Z1133⟩,⟨Z2003,Z5725,Z2003,Z2003⟩,⟨(R u113 Z2725 113),(R Z6885 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z396,Z4022,(R (R Z7811 u64 64) u95 95),Z396⟩,⟨(R (R u90 Z1359 90) u94 94),Z5020,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2177,(R Z6072 u95 95),Z2177,Z2177⟩,⟨(R u107 Z3042 107),Z7017,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z597,(R (R Z4254 u20 20) u84 84),Z597,Z597⟩,⟨Z1585,(R (R Z5198 u20 20) u84 84),Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z6356,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R Z7300 u16 16),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,(R (R Z7331 u16 16) u64 64),(R u1 Z18 1)⟩,⟨(R u45 Z634 45),(R (R Z4292 u20 20) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5258,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6434,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z172,Z3602,Z7432,Z172⟩,⟨(R u87 Z981 87),Z4706,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u45 Z1898 45),Z5448,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2554 113),(R Z6766 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3823,Z7646,(R u87 Z329 87)⟩,⟨(R (R u87 Z1195 87) u95 95),(R Z4913 u78 78),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u56 Z2052 56),Z5778,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u87 Z2828 87),Z6933,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z466,Z4104,Z466,Z466⟩,⟨Z1419,(R (R (R Z5080 u20 20) u78 78) u84 84),Z1419,Z1419⟩,⟨(R u107 Z2230 107),(R Z6170 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7064 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R Z7355 u16 16),Z35⟩,⟨Z752,Z4474,Z752,Z752⟩,⟨Z1772,Z5302,Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),Z6478,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3649,(R Z7482 u64 64),(R u1 Z201 1)⟩,⟨Z1095,(R Z4760 u78 78),Z1095,Z1095⟩,⟨Z1961,Z5656,Z1961,Z1961⟩,⟨(R u113 Z2605 113),Z6819,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3862,Z7679,Z356⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z4943 u20 20) u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2068 56),Z5956,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2859 56),Z6960,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4168 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1473 30),(R Z5133 u78 78),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2247 43),(R Z6256 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R Z3206 u94 94) 126),(R Z7183 u16 16),(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R Z7384 u16 16),(R u65 Z67 65)⟩,⟨(R Z824 u78 78),Z4522,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1807,(R (R Z5357 u20 20) u84 84),Z1807,Z1807⟩,⟨(R u49 Z2499 49),(R Z6614 u95 95),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z258,Z3684,(R Z7556 u64 64),Z258⟩,⟨Z1111,(R (R Z4792 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1985,Z5693,Z1985,Z1985⟩,⟨(R u49 Z2682 49),(R Z6868 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,(R (R Z3985 u20 20) u84 84),(R Z7744 u95 95),Z383⟩,⟨(R u90 Z1337 90),Z4997,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2100 u120 120),Z6036,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 Z2978 126),Z6978,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z565,Z4210,Z565,Z565⟩,⟨(R u30 (R Z1540 u26 26) 30),(R Z5165 u78 78),(R u30 (R Z1540 u26 26) 30),(R u30 (R Z1540 u26 26) 30)⟩,⟨(R u45 Z2307 45),Z6304,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3262 u95 95),(R (R Z7271 u64 64) u95 95),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R Z7410 u64 64),(R u65 Z118 65)⟩,⟨(R (R Z905 u20 20) u26 26),Z4572,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1858,(R (R Z5382 u20 20) u84 84),Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z6684,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3759,(R Z7596 u64 64),(R Z294 u78 78)⟩,⟨(R Z1142 u94 94),Z4859,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2018,Z5733,Z2018,Z2018⟩,⟨(R u56 Z2737 56),Z6911,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z401,(R Z4052 u78 78),(R Z7822 u64 64),Z401⟩,⟨Z1365,Z5028,Z1365,Z1365⟩,⟨Z2203,Z6088,Z2203,Z2203⟩,⟨(R u60 Z3054 60),Z7023,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z605,(R (R Z4266 u20 20) u84 84),Z605,Z605⟩,⟨(R Z1594 u23 23),(R (R Z5202 u20 20) u84 84),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2324 109),Z6388,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R Z7304 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R Z7336 u16 16),(R u65 Z22 65)⟩,⟨(R u109 Z663 109),(R (R Z4311 u20 20) u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5262,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6442,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z180,Z3615,Z7447,Z180⟩,⟨(R Z1063 u23 23),(R (R Z4735 u20 20) u84 84),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1918 109),Z5457,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),(R Z6775 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3829,(R Z7661 u95 95),(R u87 Z334 87)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R Z4921 u20 20) u84 84),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2056,Z5791,Z2056,Z2056⟩,⟨(R u87 Z2832 87),(R Z6938 u95 95),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4128 u20 20) u78 78) u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R (R Z5087 u20 20) u78 78) u84 84),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2235 107),(R Z6204 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3145 109),Z7111,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R Z7359 u16 16),(R u1 Z39 1)⟩,⟨(R Z775 u95 95),Z4492,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1777,(R (R Z5317 u20 20) u84 84),Z1777,Z1777⟩,⟨Z2481,(R Z6492 u64 64),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R Z7493 u95 95),(R u65 Z221 65)⟩,⟨Z1099,(R (R Z4768 u20 20) u84 84),Z1099,Z1099⟩,⟨Z1967,Z5663,Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z3868,(R Z7684 u64 64),Z363⟩,⟨(R Z1276 u26 26),(R (R Z4951 u20 20) u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2079,Z5978,Z2079,Z2079⟩,⟨(R (R u56 Z2866 56) u64 64),Z6965,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4172 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1509,(R Z5140 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2251 43),(R Z6272 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7197,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R Z7390 u16 16),(R u65 Z71 65)⟩,⟨Z828,Z4532,Z828,Z828⟩,⟨(R u107 Z1827 107),(R (R Z5364 u20 20) u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),(R Z6624 u95 95),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3708,(R Z7570 u95 95),Z267⟩,⟨(R u30 Z1115 30),Z4802,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1989,Z5710,Z1989,Z1989⟩,⟨(R u49 Z2694 49),Z6872,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z387,Z4002,Z7756,Z387⟩,⟨(R u90 Z1347 90),Z5005,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6048,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z6991 u64 64),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4221,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u30 (R Z1545 u26 26) 30) u62 62),(R Z5172 u78 78),(R (R u30 (R Z1545 u26 26) 30) u62 62),(R (R u30 (R Z1545 u26 26) 30) u62 62)⟩,⟨(R u45 Z2311 45),Z6332,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3300,(R Z7282 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R Z7415 u95 95),(R u65 Z128 65)⟩,⟨(R u90 Z926 90),Z4592,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1875,(R (R Z5389 u20 20) u84 84),Z1875,Z1875⟩,⟨(R u49 Z2526 49),(R Z6700 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3763,(R Z7610 u95 95),(R Z298 u78 78)⟩,⟨(R Z1146 u94 94),Z4868,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2032,Z5746,Z2032,Z2032⟩,⟨(R u126 Z2769 126),(R Z6919 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z405,(R (R Z4060 u20 20) u84 84),Z7834,Z405⟩,⟨Z1384,Z5046,Z1384,Z1384⟩,⟨(R u43 Z2212 43),(R Z6108 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7032,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z610,(R (R Z4270 u20 20) u84 84),Z610,Z610⟩,⟨Z1630,Z5211,Z1630,Z1630⟩,⟨(R u109 Z2328 109),Z6404,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,(R Z7314 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R Z7341 u16 16),(R u65 Z26 65)⟩,⟨(R Z693 u16 16),Z4328,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1749,Z5270,Z1749,Z1749⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6452,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z189,Z3620,(R Z7464 u95 95),Z189⟩,⟨(R Z1068 u23 23),Z4743,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1931 109),Z5475,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2578 49),Z6787,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3845,Z7668,(R u87 Z342 87)⟩,⟨(R u56 Z1216 56),Z4929,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2060,Z5810,Z2060,Z2060⟩,⟨(R u56 Z2843 56),Z6943,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4146 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1451 90),(R Z5094 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2239 107),Z6224,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3185 126),Z7159,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R (R Z7374 u16 16) u95 95),(R u1 Z43 1)⟩,⟨Z810,Z4511,Z810,Z810⟩,⟨Z1781,(R (R Z5321 u20 20) u84 84),Z1781,Z1781⟩,⟨Z2485,(R Z6540 u95 95),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z231 65),Z3671,Z7508,(R u65 Z231 65)⟩,⟨(R u30 Z1103 30),Z4777,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1973,Z5667,Z1973,Z1973⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6847 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z372,Z3881,Z7693,Z372⟩,⟨(R u90 Z1283 90),Z4959,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2086,Z6006,Z2086,Z2086⟩,⟨(R u113 Z2921 113),Z6969,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4191 u20 20) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5151 u78 78),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u107 Z2272 107),(R Z6282 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3235 u64 64),(R Z7219 u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R (R Z7394 u16 16) u64 64),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4554,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1838,(R (R Z5368 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u113 Z2512 113),(R Z6652 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z273,Z3716,Z7574,Z273⟩,⟨Z1125,Z4844,Z1125,Z1125⟩,⟨Z1993,Z5718,Z1993,Z1993⟩,⟨(R u113 Z2714 113),(R Z6877 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,Z4008,(R Z7798 u95 95),Z392⟩,⟨(R (R u90 Z1354 90) u94 94),Z5012,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2155,Z6056,Z2155,Z2155⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6997,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z592,Z4234,Z592,Z592⟩,⟨Z1578,(R Z5186 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R Z6346 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,(R Z7294 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z148,Z3575,Z7420,Z148⟩,⟨Z936,Z4628,Z936,Z936⟩,⟨Z1884,(R (R Z5396 u20 20) u84 84),Z1884,Z1884⟩,⟨(R u49 Z2530 49),Z6719,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z304,Z3771,Z7623,Z304⟩,⟨(R u87 Z1178 87),Z4878,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2043,Z5761,Z2043,Z2043⟩,⟨(R u126 Z2780 126),(R (R Z6924 u16 16) u95 95),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z429,Z4078,(R Z7839 u64 64),Z429⟩,⟨Z1401,(R Z5063 u78 78),Z1401,Z1401⟩,⟨(R u43 Z2222 43),Z6124,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3105,Z7041,Z3105,Z3105⟩⟩,⟨⟨Z615,(R (R Z4275 u20 20) u84 84),Z615,Z615⟩,⟨Z1669,Z5247,Z1669,Z1669⟩,⟨(R u45 Z2333 45),(R Z6418 u95 95),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,(R Z7321 u16 16),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40611 ok40611)

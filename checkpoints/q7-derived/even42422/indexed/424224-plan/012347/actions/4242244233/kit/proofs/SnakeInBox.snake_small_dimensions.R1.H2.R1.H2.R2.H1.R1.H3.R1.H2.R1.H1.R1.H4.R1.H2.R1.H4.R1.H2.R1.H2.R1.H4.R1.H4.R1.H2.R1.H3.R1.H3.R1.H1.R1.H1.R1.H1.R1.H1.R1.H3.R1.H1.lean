import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30117 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 199949) (lf 5637) (lf 5637)) (node (lf 14107824679) (lf 27421874206) (lf 14107824679) (lf 14107824679)) (node (lf 5840189336398889988) (lf 8174200038640648) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28625445) (lf 8175856285416508) (lf 28625445) (lf 28625445))) (node (node (lf 27022140041) (lf 209221) (lf 27022140041) (lf 27022140041)) (node (lf 32128196267) (lf 33333768246) (lf 32128196267) (lf 32128196267)) (node (lf 5984022775292528652) (lf 7329639273875476) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 121453)) (node (node (lf 2285640201) (lf 219517) (lf 2285640201) (lf 2285640201)) (node (lf 16791892478100) (lf 6767791512250408) (lf 16791892478100) (lf 16791892478100)) (node (lf 28105609360) (lf 8599302482993188) (lf 28105609360) (lf 28105609360)) (lf 6705727369733253172)) (node (node (lf 81439) (lf 34129116176) (lf 81439) (lf 81439)) (node (lf 11126791401141300) (lf 16246155302932) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 47691) (lf 67205180) (lf 47691) (lf 47691)) (lf 17488635880682))) (node (node (node (lf 3412485) (lf 207141) (lf 3412485) (lf 3412485)) (node (lf 31182900360) (lf 28498241576) (lf 31182900360) (lf 31182900360)) (node (lf 54366919) (lf 8600947992350728) (lf 54366919) (lf 54366919)) (node (lf 27577895) (lf 17623916009552) (lf 27577895) (lf 27577895))) (node (node (lf 44906123) (lf 218453) (lf 44906123) (lf 44906123)) (node (lf 5516420955310679586) (lf 50380864) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 31863442061) (lf 8597238751192084) (lf 31863442061) (lf 31863442061)) (lf 122479)) (node (node (lf 14313150027912) (lf 28505319448) (lf 14313150027912) (lf 14313150027912)) (node (lf 25683650199) (lf 12530323844142) (lf 25683650199) (lf 25683650199)) (node (lf 32940337813) (lf 13078997004326) (lf 32940337813) (lf 32940337813)) (lf 8883537143515316)) (node (node (lf 17052177) (lf 52465688) (lf 17052177) (lf 17052177)) (node (lf 8740695583) (lf 108088) (lf 8740695583) (lf 8740695583)) (node (lf 108235) (lf 67215440) (lf 108235) (lf 108235)) (lf 34560400061))) (node (node (node (lf 51718789) (lf 197939) (lf 51718789) (lf 51718789)) (node (lf 25412589221) (lf 66148476) (lf 25412589221) (lf 25412589221)) (node (lf 31325523653) (lf 32785885196) (lf 31325523653) (lf 31325523653)) (lf 16267923017)) (node (node (lf 14038137640068) (lf 200035) (lf 14038137640068) (lf 14038137640068)) (node (lf 8201201189) (lf 28508203086) (lf 8201201189) (lf 8201201189)) (node (lf 32132404935) (lf 17624974026772) (lf 32132404935) (lf 32132404935)) (lf 16455422287022)) (node (node (lf 11422413333) (lf 99936) (lf 11422413333) (lf 11422413333)) (node (lf 16257413687) (lf 7190830493237302) (lf 16257413687) (lf 16257413687)) (node (lf 111315) (lf 14316489175082) (lf 111315) (lf 111315)) (lf 66973415)) (node (node (lf 24337795717) (lf 27425544216) (lf 24337795717) (lf 24337795717)) (node (lf 25954184863) (lf 64071284) (lf 25954184863) (lf 25954184863)) (node (lf 66435789) (lf 34406428722) (lf 66435789) (lf 66435789)) (lf 34560931567))) (node (node (node (lf 52252295) (lf 215355) (lf 52252295) (lf 52252295)) (node (lf 8468059687) (lf 25817022516) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701663880) (lf 25270188046) (lf 8177645701663880) (lf 8177645701663880)) (lf 17073763356840)) (node (node (lf 23529857679) (lf 205173) (lf 23529857679) (lf 23529857679)) (node (lf 5550549658663143444) (lf 6766965536346142) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 25469519) (lf 6626916047021092) (lf 25469519) (lf 25469519)) (lf 65923827)) (node (node (lf 48049811) (lf 19352530960) (lf 48049811) (lf 48049811)) (node (lf 8471737907) (lf 14519710525452) (lf 8471737907) (lf 8471737907)) (node (lf 25473621) (lf 49313848) (lf 25473621) (lf 25473621)) (lf 9024343486091480)) (node (node (lf 24606232199) (lf 25795002392) (lf 24606232199) (lf 24606232199)) (node (lf 17071673) (lf 14526165583932) (lf 17071673) (lf 17071673)) (node (lf 120549) (lf 14319173532728) (lf 120549) (lf 120549)) (lf 34560669944)))) (node (node (node (node (lf 69253) (lf 203023) (lf 69253) (lf 69253)) (node (lf 14103628297) (lf 33327476766) (lf 14103628297) (lf 14103628297)) (node (lf 27567426181) (lf 26342361096) (lf 27567426181) (lf 27567426181)) (node (lf 62247653) (lf 8176268602279996) (lf 62247653) (lf 62247653))) (node (node (lf 13766479907972) (lf 218441) (lf 13766479907972) (lf 13766479907972)) (node (lf 32123997839) (lf 52465722) (lf 32123997839) (lf 32123997839)) (node (lf 28105348805) (lf 23929578516) (lf 28105348805) (lf 28105348805)) (lf 28625485)) (node (node (lf 10876100105) (lf 213375) (lf 10876100105) (lf 10876100105)) (node (lf 8470687283) (lf 6767928951204904) (lf 8470687283) (lf 8470687283)) (node (lf 42515) (lf 8385585177187366) (lf 42515) (lf 42515)) (lf 34021435093)) (node (node (lf 25677344399) (lf 13213492084752) (lf 25677344399) (lf 25677344399)) (node (lf 34007775925) (lf 15348377084964) (lf 34007775925) (lf 34007775925)) (node (lf 42523) (lf 31993683006) (lf 42523) (lf 42523)) (lf 13378667733375068))) (node (node (node (lf 18094597) (lf 202023) (lf 18094597) (lf 18094597)) (node (lf 10488934797427722) (lf 34135407656) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 54365831) (lf 7329638200133644) (lf 54365831) (lf 54365831)) (node (lf 64869095) (lf 17624997619822) (lf 64869095) (lf 64869095))) (node (node (lf 18418970661892) (lf 218455) (lf 18418970661892) (lf 18418970661892)) (node (lf 32662447763) (lf 27432884296) (lf 32662447763) (lf 32662447763)) (node (lf 8318658068976780) (lf 15962810118164) (lf 8318658068976780) (lf 8318658068976780)) (lf 33349199)) (node (node (lf 13380115) (lf 100012) (lf 13380115) (lf 13380115)) (node (lf 13081309170838) (lf 6767930561817652) (lf 13081309170838) (lf 13081309170838)) (node (lf 7755433910044820) (lf 8175715893671974) (lf 7755433910044820) (lf 7755433910044820)) (lf 8883537139837108)) (node (node (lf 18979) (lf 49176) (lf 18979) (lf 18979)) (node (lf 17062723103) (lf 55409726) (lf 17062723103) (lf 17062723103)) (node (lf 104091) (lf 67227752) (lf 104091) (lf 104091)) (lf 9024618900871388))) (node (node (node (lf 3936775) (lf 212277) (lf 3936775) (lf 3936775)) (node (lf 31855040141) (lf 45642798) (lf 31855040141) (lf 31855040141)) (node (lf 29180138181) (lf 17617455708172) (lf 29180138181) (lf 29180138181)) (lf 16267907625)) (node (node (lf 10615529999) (lf 212331) (lf 10615529999) (lf 10615529999)) (node (lf 15717393957) (lf 55623764) (lf 15717393957) (lf 15717393957)) (node (lf 8389164252632262) (lf 23933772836) (lf 8389164252632262) (lf 8389164252632262)) (lf 29153897)) (node (node (lf 28635900549) (lf 26213924894) (lf 28635900549) (lf 28635900549)) (node (lf 8739121705) (lf 14594320924730) (lf 8739121705) (lf 8739121705)) (node (lf 111255) (lf 34404331562) (lf 111255) (lf 111255)) (lf 16271069753)) (node (node (lf 15691170269828) (lf 12530312829976) (lf 15691170269828) (lf 15691170269828)) (node (lf 34276212383) (lf 29977243698) (lf 34276212383) (lf 34276212383)) (node (lf 65119) (lf 17617465669682) (lf 65119) (lf 65119)) (lf 34560925375))) (node (node (node (lf 9804456457) (lf 205117) (lf 9804456457) (lf 9804456457)) (node (lf 14914706987) (lf 28501387316) (lf 14914706987) (lf 14914706987)) (node (lf 20223499) (lf 31712663566) (lf 20223499) (lf 20223499)) (lf 29152811)) (node (node (lf 27824823947) (lf 214393) (lf 27824823947) (lf 27824823947)) (node (lf 25414690453) (lf 8948808938970142) (lf 25414690453) (lf 25414690453)) (node (lf 25469517) (lf 17616119817252) (lf 25469517) (lf 25469517)) (lf 8813030826419378)) (node (node (lf 12528190825606) (lf 23391656976) (lf 12528190825606) (lf 12528190825606)) (node (lf 16524801587) (lf 28356669452) (lf 16524801587) (lf 16524801587)) (node (lf 25473609) (lf 60870712) (lf 25473609) (lf 25473609)) (lf 17625670865112)) (node (node (lf 31052357287) (lf 28479367192) (lf 31052357287) (lf 31052357287)) (node (lf 50691260) (lf 16795923703876) (lf 50691260) (lf 50691260)) (node (lf 124647) (lf 16793084132408) (lf 124647) (lf 124647)) (lf 34560143552)))) (node (node (node (node (lf 71303) (lf 205077) (lf 71303) (lf 71303)) (node (lf 10421728490833928) (lf 23397948456) (lf 10421728490833928) (lf 10421728490833928)) (node (lf 8036632798268098) (lf 67178504) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64346853) (lf 8388199470112828) (lf 64346853) (lf 64346853))) (node (node (lf 11279883) (lf 210255) (lf 11279883) (lf 11279883)) (node (lf 16378768215182) (lf 49210) (lf 16378768215182) (lf 16378768215182)) (node (lf 27567950477) (lf 27956125716) (lf 27567950477) (lf 27567950477)) (lf 34019333805)) (node (node (lf 21242381) (lf 221567) (lf 21242381) (lf 21242381)) (node (lf 8470687271) (lf 17339889251368) (lf 8470687271) (lf 8470687271)) (node (lf 108179) (lf 27960844326) (lf 108179) (lf 108179)) (lf 34022484661)) (node (node (lf 15281266961550) (lf 41434136) (lf 15281266961550) (lf 15281266961550)) (node (lf 33873296044) (lf 16795915315236) (lf 33873296044) (lf 33873296044)) (node (lf 114397) (lf 31189946436) (lf 114397) (lf 114397)) (lf 13378666925963324))) (node (node (node (lf 37032581) (lf 220457) (lf 37032581) (lf 37032581)) (node (lf 5372024291182003210) (lf 88122) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14114132549) (lf 23927481356) (lf 14114132549) (lf 14114132549)) (lf 62770887)) (node (node (lf 18427024513540) (lf 211297) (lf 18427024513540) (lf 18427024513540)) (node (lf 16654588274322) (lf 33875359816) (lf 16654588274322) (lf 16654588274322)) (node (lf 10622897679) (lf 7331288541329428) (lf 10622897679) (lf 10622897679)) (lf 34288293583)) (node (node (lf 47000211) (lf 50364451) (lf 47000211) (lf 47000211)) (node (lf 16930540702870) (lf 13218323922996) (lf 16930540702870) (lf 16930540702870)) (node (lf 45639) (lf 17618536269862) (lf 45639) (lf 45639)) (lf 33353271)) (node (node (lf 84517) (lf 13215362726936) (lf 84517) (lf 84517)) (node (lf 8471207455) (lf 55418960) (lf 8471207455) (lf 8471207455)) (node (lf 25475669) (lf 67233908) (lf 25475669) (lf 25475669)) (lf 8918858818762940))) (node (node (node (lf 37556871) (lf 210231) (lf 37556871) (lf 37556871)) (node (lf 31859235469) (lf 27694505006) (lf 31859235469) (lf 31859235469)) (node (lf 29178038921) (lf 19901458446) (lf 29178038921) (lf 29178038921)) (lf 33481411273)) (node (node (lf 4866635143709728266) (lf 211313) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 15719494197) (lf 65073248) (lf 15719494197) (lf 15719494197)) (node (lf 8389164117101710) (lf 26349701156) (lf 8389164117101710) (lf 8389164117101710)) (lf 25303559753808)) (node (node (lf 14592727393412) (lf 26218119214) (lf 14592727393412) (lf 14592727393412)) (node (lf 16255314473) (lf 13769690353728) (lf 16255314473) (lf 16255314473)) (node (lf 114375) (lf 25279625266) (lf 114375) (lf 114375)) (lf 13237654827085880)) (node (node (lf 7394316839) (lf 24184383512) (lf 7394316839) (lf 7394316839)) (node (lf 34275679903) (lf 16795918985266) (lf 34275679903) (lf 34275679903)) (node (lf 114335) (lf 17624176581682) (lf 114335) (lf 114335)) (lf 9024756340341950))) (node (node (node (lf 4758336132710927364) (lf 213313) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14910508559) (lf 34138553396) (lf 14910508559) (lf 14910508559)) (node (lf 61710027) (lf 16374323245070) (lf 61710027) (lf 61710027)) (lf 62248651)) (node (node (lf 27829018247) (lf 221561) (lf 27829018247) (lf 27829018247)) (node (lf 32930883221) (lf 8949358694788126) (lf 32930883221) (lf 32930883221)) (node (lf 25469457) (lf 16239836557348) (lf 25469457) (lf 25469457)) (lf 16807945813)) (node (node (lf 14955017) (lf 25807585296) (lf 14955017) (lf 14955017)) (node (lf 5660817894048293914) (lf 58530830) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 23368217) (lf 131128) (lf 23368217) (lf 23368217)) (lf 32831035)) (node (node (lf 15828877659782) (lf 22590017566) (lf 15828877659782) (lf 15828877659782)) (node (lf 67207868) (lf 19094576136) (lf 67207868) (lf 67207868)) (node (lf 124611) (lf 15970863194168) (lf 124611) (lf 124611)) (lf 205711)))) (node (node (node (node (lf 99979) (lf 218399) (lf 99979) (lf 99979)) (node (lf 31317117577) (lf 25813876776) (lf 31317117577) (lf 31317117577)) (node (lf 8036632797480068) (lf 7331286930716680) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342693) (lf 8390123615475772) (lf 64342693) (lf 64342693))) (node (node (lf 53287563) (lf 211285) (lf 53287563) (lf 53287563)) (node (lf 7933291059) (lf 26893914176) (lf 7933291059) (lf 7933291059)) (node (lf 31867642573) (lf 32787982356) (lf 31867642573) (lf 31867642573)) (lf 31869737645)) (node (node (lf 28089589385) (lf 51206168) (lf 28089589385) (lf 28089589385)) (node (lf 5588619561984091158) (lf 8951009304419368) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6128138514200037396) (lf 67193894) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34021427925)) (node (node (lf 25443865) (lf 47212568) (lf 25443865) (lf 25443865)) (node (lf 8740697647) (lf 55399466) (lf 8740697647) (lf 8740697647)) (node (lf 113307) (lf 31193092176) (lf 113307) (lf 113307)) (lf 34023009005))) (node (node (node (lf 39131781) (lf 204075) (lf 39131781) (lf 39131781)) (node (lf 31452649643) (lf 54089806) (lf 31452649643) (lf 31452649643)) (node (lf 5912387943877872708) (lf 26343409676) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 8671741968485542)) (node (node (lf 23257750149) (lf 218465) (lf 23257750149) (lf 23257750149)) (node (lf 8202250803) (lf 53526604) (lf 8202250803) (lf 8202250803)) (node (lf 6020685853485730830) (lf 17617726241812) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 32138698415)) (node (node (lf 7400970914441363) (lf 54101582) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664855577) (lf 14180660311094) (lf 7664855577) (lf 7664855577)) (node (lf 60999) (lf 25545964586) (lf 60999) (lf 60999)) (lf 65400551)) (node (node (lf 10280715586651140) (lf 13216704909336) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 17062194735) (lf 61974124) (lf 17062194735) (lf 17062194735)) (node (lf 32815701) (lf 15966836650034) (lf 32815701) (lf 32815701)) (lf 13449173917023294))) (node (node (node (lf 39657095) (lf 220471) (lf 39657095) (lf 39657095)) (node (lf 16243074880652) (lf 33868544046) (lf 16243074880652) (lf 16243074880652)) (node (lf 8177645701663940) (lf 8385307078052878) (lf 8177645701663940) (lf 8177645701663940)) (lf 17073763371208)) (node (node (lf 27821153931) (lf 218023) (lf 27821153931) (lf 27821153931)) (node (lf 8201194005) (lf 34156379256) (lf 8201194005) (lf 8201194005)) (node (lf 21274189) (lf 31986867236) (lf 21274189) (lf 21274189)) (lf 49420488784)) (node (node (lf 14430743) (lf 33337176160) (lf 14430743) (lf 14430743)) (node (lf 16257413657) (lf 17070915895380) (lf 16257413657) (lf 16257413657)) (node (lf 102039) (lf 31722100786) (lf 102039) (lf 102039)) (lf 34559355625)) (node (node (lf 5299825683971458054) (lf 17066889341976) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17480430476446) (lf 31730751544) (lf 17480430476446) (lf 17480430476446)) (node (lf 54887) (lf 15968178829368) (lf 54887) (lf 54887)) (lf 34560932601))) (node (node (node (lf 27022135943) (lf 220481) (lf 27022135943) (lf 27022135943)) (node (lf 25681548967) (lf 27428165686) (lf 25681548967) (lf 25681548967)) (node (lf 10891856397) (lf 22050523156) (lf 10891856397) (lf 10891856397)) (lf 62772907)) (node (node (lf 7259959083474570) (lf 212349) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32930876053) (lf 8950045889560606) (lf 32930876053) (lf 32930876053)) (node (lf 28105347729) (lf 7331290688813092) (lf 28105347729) (lf 28105347729)) (lf 16807938645)) (node (node (lf 15480339) (lf 28491950096) (lf 15480339) (lf 15480339)) (node (lf 8740173365) (lf 14523739169812) (lf 8740173365) (lf 8740173365)) (node (lf 65385161) (lf 31187849276) (lf 65385161) (lf 65385161)) (lf 66451187)) (node (node (lf 7661178405) (lf 24469072926) (lf 7661178405) (lf 7661178405)) (node (lf 104131) (lf 22047377416) (lf 104131) (lf 104131)) (node (lf 27576901) (lf 34420609080) (lf 27576901) (lf 27576901)) (lf 200969))))) (node (node (node (node (node (lf 5639) (lf 203021) (lf 5639) (lf 5639)) (node (lf 14103629321) (lf 27690310686) (lf 14103629321) (lf 14103629321)) (node (lf 5840189336935760900) (lf 11700579357704) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30722629) (lf 8386962519522364) (lf 30722629) (lf 30722629))) (node (node (lf 11564235426948) (lf 213321) (lf 11564235426948) (lf 11564235426948)) (node (lf 32123999887) (lf 33870641206) (lf 32123999887) (lf 32123999887)) (node (lf 5984585725245949964) (lf 8596276678510612) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 32823915)) (node (node (lf 4464141) (lf 221565) (lf 4464141) (lf 4464141)) (node (lf 8597930391455892) (lf 12392079583272) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 28105085072) (lf 17623367602212) (lf 28105085072) (lf 28105085072)) (lf 34022484723)) (node (node (lf 16530959) (lf 10877029858320) (lf 16530959) (lf 16530959)) (node (lf 21732013667380) (lf 16795911120916) (lf 21732013667380) (lf 21732013667380)) (node (lf 63069) (lf 27967135806) (lf 63069) (lf 63069)) (lf 129661))) (node (node (node (lf 18092549) (lf 208165) (lf 18092549) (lf 18092549)) (node (lf 31182899336) (lf 44089384) (lf 31182899336) (lf 31182899336)) (node (lf 60658375) (lf 19095624716) (lf 60658375) (lf 60658375)) (node (lf 29150759) (lf 17624184446032) (lf 29150759) (lf 29150759))) (node (node (lf 53302923) (lf 210263) (lf 53302923) (lf 53302923)) (node (lf 5516420955041973266) (lf 33336389696) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8318658068976836) (lf 17616115622932) (lf 8318658068976836) (lf 8318658068976836)) (lf 29152847)) (node (node (lf 27955371148) (lf 51167256) (lf 27955371148) (lf 27955371148)) (node (lf 33201942195) (lf 13217510224942) (lf 33201942195) (lf 33201942195)) (node (lf 32941386437) (lf 14315952304166) (lf 32941386437) (lf 32941386437)) (lf 8883537143507124)) (node (node (lf 25440785) (lf 53516312) (lf 25440785) (lf 25440785)) (node (lf 17062723127) (lf 114232) (lf 17062723127) (lf 17062723127)) (node (lf 128723) (lf 31736256616) (lf 128723) (lf 128723)) (lf 34560391869))) (node (node (node (lf 51726981) (lf 202035) (lf 51726981) (lf 51726981)) (node (lf 23264578189) (lf 66672766) (lf 23264578189) (lf 23264578189)) (node (lf 27030030985) (lf 67180556) (lf 27030030985) (lf 27030030985)) (lf 31773257)) (node (node (lf 14041895736452) (lf 202083) (lf 14041895736452) (lf 14041895736452)) (node (lf 8201201173) (lf 54050894) (lf 8201201173) (lf 8201201173)) (node (lf 27836386959) (lf 22323153956) (lf 27836386959) (lf 27836386959)) (lf 17486886575278)) (node (node (lf 9714463336047620) (lf 65111672) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 7664849433) (lf 8738942876680246) (lf 7664849433) (lf 7664849433)) (node (lf 114393) (lf 16240641863722) (lf 114393) (lf 114393)) (lf 66973367)) (node (node (lf 24338844293) (lf 45137944) (lf 24338844293) (lf 24338844293)) (node (lf 34276212407) (lf 64077428) (lf 34276212407) (lf 34276212407)) (node (lf 33880910028) (lf 6697973865543730) (lf 33880910028) (lf 33880910028)) (lf 34560931519))) (node (node (node (lf 6977933276680327) (lf 220475) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 6319525391) (lf 26890768436) (lf 6319525391) (lf 6319525391)) (node (lf 8177645701662856) (lf 25538624526) (lf 8177645701662856) (lf 8177645701662856)) (lf 17073762832552)) (node (node (lf 27824824975) (lf 203659) (lf 27824824975) (lf 27824824975)) (node (lf 5552520258781471780) (lf 6415534129699870) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 21274129) (lf 8315765919867940) (lf 21274129) (lf 21274129)) (lf 64349875)) (node (node (lf 41758343) (lf 21244165136) (lf 41758343) (lf 41758343)) (node (lf 8471737899) (lf 55384076) (lf 8471737899) (lf 8471737899)) (node (lf 23374409) (lf 49839160) (lf 23374409) (lf 23374409)) (lf 17625670871272)) (node (node (lf 31052354215) (lf 17068231524376) (lf 31052354215) (lf 31052354215)) (node (lf 17070649) (lf 16383604743228) (lf 17070649) (lf 17070649)) (node (lf 124645) (lf 15968447265848) (lf 124645) (lf 124645)) (lf 17695063011520)))) (node (node (node (node (lf 71301) (lf 214291) (lf 71301) (lf 71301)) (node (lf 14107824649) (lf 33864349726) (lf 14107824649) (lf 14107824649)) (node (lf 28641168005) (lf 27952979976) (lf 28641168005) (lf 28641168005)) (node (lf 64344805) (lf 17618542037052) (lf 64344805) (lf 64344805))) (node (node (lf 71179) (lf 212301) (lf 71179) (lf 71179)) (node (lf 32128196239) (lf 53516346) (lf 32128196239) (lf 32128196239)) (node (lf 31864494795) (lf 38826004) (lf 31864494795) (lf 31864494795)) (lf 32823885)) (node (node (lf 21242383) (lf 215423) (lf 21242383) (lf 21242383)) (node (lf 7664854567) (lf 12529518537768) (lf 7664854567) (lf 7664854567)) (node (lf 109267) (lf 43544614) (lf 109267) (lf 109267)) (lf 34021435061)) (node (node (lf 15277104901262) (lf 7191375148781584) (lf 15277104901262) (lf 15277104901262)) (node (lf 34007775917) (lf 28362960932) (lf 34007775917) (lf 34007775917)) (node (lf 63051) (lf 32798992446) (lf 63051) (lf 63051)) (lf 13378667733375036))) (node (node (node (lf 9710085) (lf 208167) (lf 9710085) (lf 9710085)) (node (lf 10492234943714850) (lf 45701166) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 60657287) (lf 8174063136557068) (lf 60657287) (lf 60657287)) (lf 61198023)) (node (node (lf 9434636550935556) (lf 210267) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32662972051) (lf 27701320776) (lf 32662972051) (lf 32662972051)) (node (lf 8318657665534092) (lf 16375128551444) (lf 8318657665534092) (lf 8318657665534092)) (lf 33349167)) (node (node (lf 4938833749578622995) (lf 51210292) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16930540709030) (lf 12531129150516) (lf 16930540709030) (lf 16930540709030)) (node (lf 8600134121530516) (lf 8386822127777830) (lf 8600134121530516) (lf 8600134121530516)) (lf 126583)) (node (node (lf 20003) (lf 65073176) (lf 20003) (lf 20003)) (node (lf 8471211567) (lf 58555454) (lf 8471211567) (lf 8471211567)) (node (lf 128667) (lf 32005741676) (lf 128667) (lf 128667)) (lf 9024618900871356))) (node (node (node (lf 10228231) (lf 214325) (lf 10228231) (lf 10228231)) (node (lf 25412586125) (lf 25815449646) (lf 25412586125) (lf 25412586125)) (node (lf 31327621829) (lf 7331424906542092) (lf 31327621829) (lf 31327621829)) (lf 33481412297)) (node (node (lf 10615537167) (lf 203117) (lf 10615537167) (lf 10615537167)) (node (lf 15717393941) (lf 33341632596) (lf 15717393941) (lf 15717393941)) (node (lf 7825252091006094) (lf 43020324) (lf 7825252091006094) (lf 7825252091006094)) (lf 29153873)) (node (node (lf 24198325380) (lf 26216546344) (lf 24198325380) (lf 24198325380)) (node (lf 8739121689) (lf 17068231524410) (lf 8739121689) (lf 8739121689)) (node (lf 108231) (lf 6697972791801898) (lf 108231) (lf 108231)) (lf 13237654830239832)) (node (node (lf 15692244011652) (lf 23379074072) (lf 15692244011652) (lf 15692244011652)) (node (lf 25683648159) (lf 14525089216562) (lf 25683648159) (lf 25683648159)) (node (lf 48671) (lf 8386961177345074) (lf 48671) (lf 48671)) (lf 34291441343))) (node (node (node (lf 9808650761) (lf 207165) (lf 9808650761) (lf 9808650761)) (node (lf 14910510607) (lf 47235124) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 32786409486) (lf 54368971) (lf 54368971)) (lf 6525512327493358634)) (node (node (lf 27829018251) (lf 215971) (lf 27829018251) (lf 27829018251)) (node (lf 32932981427) (lf 12528166399006) (lf 32932981427) (lf 32932981427)) (node (lf 21273105) (lf 12941289091108) (lf 21273105) (lf 21273105)) (lf 125557)) (node (node (lf 6564361) (lf 24196966416) (lf 6564361) (lf 6564361)) (node (lf 8471209515) (lf 14525079255052) (lf 8471209515) (lf 8471209515)) (node (lf 31769177) (lf 61921336) (lf 31769177) (lf 31769177)) (lf 17625670340824)) (node (node (lf 31050256007) (lf 17070915889176) (lf 31050256007) (lf 31050256007)) (node (lf 34410429628) (lf 16799283079276) (lf 34410429628) (lf 34410429628)) (node (lf 118467) (lf 34409577528) (lf 118467) (lf 118467)) (lf 199939)))) (node (node (node (node (lf 75399) (lf 214297) (lf 75399) (lf 75399)) (node (lf 22726658697) (lf 24203257896) (lf 22726658697) (lf 22726658697)) (node (lf 7473132551373956) (lf 12937530994696) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245573) (lf 8319479992864828) (lf 62245573) (lf 62245573))) (node (node (lf 37558923) (lf 215375) (lf 37558923) (lf 37558923)) (node (lf 16380782793870) (lf 65073210) (lf 16380782793870) (lf 16380782793870)) (node (lf 29717011141) (lf 31177363476) (lf 29717011141) (lf 29717011141)) (lf 31871310509)) (node (node (lf 21242377) (lf 51191824) (lf 21242377) (lf 21242377)) (node (lf 8470160935) (lf 17477328729128) (lf 8470160935) (lf 8470160935)) (node (lf 109141) (lf 31182082086) (lf 109141) (lf 109141)) (lf 33484557013)) (node (node (lf 7824008685366414) (lf 44060696) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33872505004) (lf 16797525927972) (lf 33872505004) (lf 33872505004)) (node (lf 113363) (lf 31726819396) (lf 113363) (lf 113363)) (lf 34560407285))) (node (node (node (lf 39129733) (lf 197931) (lf 39129733) (lf 39129733)) (node (lf 23533541003) (lf 50419776) (lf 23533541003) (lf 23533541003)) (node (lf 10890807817) (lf 36728844) (lf 10890807817) (lf 10890807817)) (lf 62770855)) (node (node (lf 23257750155) (lf 213345) (lf 23257750155) (lf 23257750155)) (node (lf 32527967890) (lf 34143796296) (lf 32527967890) (lf 32527967890)) (node (lf 6020685853485732934) (lf 8597925945964564) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34288293551)) (node (node (lf 40709779) (lf 50366016) (lf 40709779) (lf 40709779)) (node (lf 8668436843023510) (lf 8738942608244788) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 61017) (lf 8177090283216934) (lf 61017) (lf 61017)) (lf 31247927)) (node (node (lf 10277415441155076) (lf 21231582232) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 17062196783) (lf 58564688) (lf 17062196783) (lf 17062196783)) (node (lf 25475661) (lf 12943168139314) (lf 25475661) (lf 25475661)) (lf 9024618093459644))) (node (node (node (lf 39654023) (lf 213303) (lf 39654023) (lf 39654023)) (node (lf 12942525941900) (lf 28499814446) (lf 12942525941900) (lf 12942525941900)) (node (lf 31325522569) (lf 22048950286) (lf 31325522569) (lf 31325522569)) (lf 33481411241)) (node (node (lf 4866635143709728262) (lf 213361) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 7664323093) (lf 66123872) (lf 7664323093) (lf 7664323093)) (node (lf 107089) (lf 27960320036) (lf 107089) (lf 107089)) (lf 49421015144)) (node (node (lf 28501420676) (lf 26220216374) (lf 28501420676) (lf 28501420676)) (node (lf 16255314457) (lf 14594324080704) (lf 16255314457) (lf 16255314457)) (node (lf 126687) (lf 25548061746) (lf 126687) (lf 126687)) (lf 13237654558650424)) (node (node (lf 5298136284355380230) (lf 17066620905496) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17480567057582) (lf 16797529598002) (lf 17480567057582) (lf 17480567057582)) (node (lf 12391577405141072) (lf 17624981891122) (lf 12391577405141072) (lf 12391577405141072)) (lf 9024756338244798))) (node (node (node (lf 4758337232222555140) (lf 215361) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14914706959) (lf 47739958) (lf 14914706959) (lf 14914706959)) (node (lf 54367883) (lf 34396991502) (lf 54367883) (lf 54367883)) (lf 62248619)) (node (node (lf 27829026447) (lf 199555) (lf 27829026447) (lf 27829026447)) (node (lf 25414683285) (lf 13215362741278) (lf 25414683285) (lf 25414683285)) (node (lf 28105874121) (lf 16377276035108) (lf 28105874121) (lf 28105874121)) (lf 16808995413)) (node (node (lf 5047131659050690568) (lf 26881331216) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5660817894048289818) (lf 14521860114452) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 31765017) (lf 25550683196) (lf 31765017) (lf 31765017)) (lf 33355323)) (node (node (lf 15829951401606) (lf 45169694) (lf 15829951401606) (lf 15829951401606)) (node (lf 35395) (lf 5991532002289672) (lf 35395) (lf 35395)) (node (lf 16661580728514) (lf 16795500060728) (lf 16661580728514) (lf 16661580728514)) (lf 209815)))) (node (node (node (node (lf 99987) (lf 198949) (lf 99987) (lf 99987)) (node (lf 22726396040) (lf 26887622696) (lf 22726396040) (lf 22726396040)) (node (lf 101959) (lf 8175711867140104) (lf 101959) (lf 101959)) (node (lf 60132005) (lf 17624179203132) (lf 60132005) (lf 60132005))) (node (node (lf 40705675) (lf 212309) (lf 40705675) (lf 40705675)) (node (lf 15449483827) (lf 27430787136) (lf 15449483827) (lf 15449483827)) (node (lf 29717011085) (lf 67184660) (lf 29717011085) (lf 29717011085)) (lf 34019318445)) (node (node (lf 28089588361) (lf 26219669528) (lf 28089588361) (lf 28089588361)) (node (lf 5588619149531696150) (lf 8954170400372776) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 6128983214411523092) (lf 12254361707558) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34021427893)) (node (node (lf 17055249) (lf 47737880) (lf 17055249) (lf 17055249)) (node (lf 8740697631) (lf 58545194) (lf 8740697631) (lf 8740697631)) (node (lf 114379) (lf 31729965136) (lf 114379) (lf 114379)) (lf 34023008957))) (node (node (node (lf 43326085) (lf 207147) (lf 43326085) (lf 43326085)) (node (lf 16103756617354) (lf 55662676) (lf 16103756617354) (lf 16103756617354)) (node (lf 5912387943877872648) (lf 27954028556) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 119401)) (node (node (lf 27552717445) (lf 220075) (lf 27552717445) (lf 27552717445)) (node (lf 7664330277) (lf 33339535436) (lf 7664330277) (lf 7664330277)) (node (lf 28105873095) (lf 8599300335509524) (lf 28105873095) (lf 28105873095)) (lf 34288279215)) (node (node (lf 76309) (lf 55674452) (lf 76309) (lf 76309)) (node (lf 16255315509) (lf 24452822070) (lf 16255315509) (lf 16255315509)) (node (lf 36375) (lf 67195946) (lf 36375) (lf 36375)) (lf 65400503)) (node (node (lf 24338846373) (lf 17065010286616) (lf 24338846373) (lf 24338846373)) (node (lf 17062194719) (lf 61980268) (lf 17062194719) (lf 17062194719)) (node (lf 32815693) (lf 16241715605554) (lf 32815693) (lf 32815693)) (lf 13449173914926142))) (node (node (node (lf 43851399) (lf 205113) (lf 43851399) (lf 43851399)) (node (lf 8316454338906252) (lf 34136980526) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 7614145052117128) (lf 6626363338413070) (lf 7614145052117128) (lf 7614145052117128)) (lf 17073763371176)) (node (node (lf 21378702983) (lf 219505) (lf 21378702983) (lf 21378702983)) (node (lf 15719492133) (lf 34157427836) (lf 15719492133) (lf 15719492133)) (node (lf 13040393801) (lf 32792176676) (lf 13040393801) (lf 13040393801)) (lf 124531)) (node (node (lf 14429715) (lf 37761040) (lf 14429715) (lf 14429715)) (node (lf 16255308313) (lf 55382024) (lf 16255308313) (lf 16255308313)) (node (lf 126615) (lf 31990537266) (lf 126615) (lf 126615)) (lf 34559355609)) (node (node (lf 24607806119) (lf 13769684058136) (lf 24607806119) (lf 24607806119)) (node (lf 98881) (lf 32804497464) (lf 98881) (lf 98881)) (node (lf 58987) (lf 16380497262648) (lf 58987) (lf 58987)) (lf 34560932545))) (node (node (node (lf 22720877189) (lf 222127) (lf 22720877189) (lf 22720877189)) (node (lf 23533014671) (lf 27696602166) (lf 23533014671) (lf 23533014671)) (node (lf 14651005453) (lf 6274108103346196) (lf 14651005453) (lf 14651005453)) (lf 65918635)) (node (node (lf 7259959083474566) (lf 213919) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 12943601780884) (lf 8951007962242078) (lf 12943601780884) (lf 12943601780884)) (node (lf 28105611464) (lf 8175715625236516) (lf 28105611464) (lf 28105611464)) (lf 16807930421)) (node (node (lf 41760403) (lf 37797904) (lf 41760403) (lf 41760403)) (node (lf 16794286651) (lf 28358766612) (lf 16794286651) (lf 16794286651)) (node (lf 33342990536) (lf 31724722236) (lf 33342990536) (lf 33342990536)) (lf 66451179)) (node (node (lf 5513169417) (lf 41448478) (lf 5513169417) (lf 5513169417)) (node (lf 100933) (lf 11288262494216) (lf 100933) (lf 100933)) (node (lf 27576869) (lf 34421659704) (lf 27576869) (lf 27576869)) (lf 201993))))) (node (node (node (node (node (lf 9739) (lf 206093) (lf 9739) (lf 9739)) (node (lf 7661177353) (lf 28495620126) (lf 7661177353) (lf 7661177353)) (node (lf 28642218693) (lf 35680264) (lf 28642218693) (lf 28642218693)) (node (lf 30722597) (lf 17617736727612) (lf 30722597) (lf 30722597))) (node (node (lf 13763258682500) (lf 214345) (lf 13763258682500) (lf 13763258682500)) (node (lf 25681546895) (lf 34139077686) (lf 25681546895) (lf 25681546895)) (node (lf 5984586550283113484) (lf 17614236567572) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 28628557)) (node (node (lf 10876100109) (lf 210303) (lf 10876100109) (lf 10876100109)) (node (lf 16792832788628) (lf 8738116363905064) (lf 16792832788628) (lf 16792832788628)) (node (lf 43603) (lf 17624978221092) (lf 43603) (lf 43603)) (lf 33484564181)) (node (node (lf 5155429569463331854) (lf 8948394743058448) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 21732014455348) (lf 58542116) (lf 21732014455348) (lf 21732014455348)) (node (lf 47643) (lf 31188373566) (lf 47643) (lf 47643)) (lf 16807942717))) (node (node (node (lf 5511685) (lf 197927) (lf 5511685) (lf 5511685)) (node (lf 87595) (lf 33330098216) (lf 87595) (lf 87595)) (node (lf 52792967) (lf 19900934156) (lf 52792967) (lf 52792967)) (node (lf 27037223) (lf 17623922301032) (lf 27037223) (lf 27037223))) (node (node (lf 7118946179815563) (lf 214359) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 24609384083) (lf 33873262656) (lf 24609384083) (lf 24609384083)) (node (lf 7754883078391948) (lf 12939141607444) (lf 7754883078391948) (lf 7754883078391948)) (lf 29152815)) (node (node (lf 27955371144) (lf 51199006) (lf 27955371144) (lf 27955371144)) (node (lf 33199842983) (lf 17478134035502) (lf 33199842983) (lf 33199842983)) (node (lf 32939281045) (lf 15965226037286) (lf 32939281045) (lf 32939281045)) (lf 8742593090398388)) (node (node (lf 25461273) (lf 54041624) (lf 25461273) (lf 25461273)) (node (lf 8740691487) (lf 55408700) (lf 8740691487) (lf 8740691487)) (node (lf 108187) (lf 32004693096) (lf 108187) (lf 108187)) (lf 34021431997))) (node (node (node (lf 6907426824589445) (lf 205107) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31855040165) (lf 24204830766) (lf 31855040165) (lf 31855040165)) (node (lf 31327621831) (lf 15961736376332) (lf 31327621831) (lf 31327621831)) (lf 31773225)) (node (node (lf 73231) (lf 207203) (lf 73231) (lf 73231)) (node (lf 15719492147) (lf 33876932686) (lf 15719492147) (lf 15719492147)) (node (lf 32132404879) (lf 6626091413294116) (lf 32132404879) (lf 32132404879)) (lf 17486885526702)) (node (node (lf 9716666117399556) (lf 66160252) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 16255315497) (lf 8950049110786102) (lf 16255315497) (lf 16255315497)) (node (lf 111303) (lf 16378081341482) (lf 111303) (lf 111303)) (lf 64868023)) (node (node (lf 30783396517) (lf 33331146776) (lf 30783396517) (lf 30783396517)) (node (lf 25954180767) (lf 131295) (lf 25954180767) (lf 25954180767)) (node (lf 49759) (lf 8386823738390578) (lf 49759) (lf 49759)) (lf 34560929519))) (node (node (node (lf 70153) (lf 198973) (lf 70153) (lf 70153)) (node (lf 14910510631) (lf 27427641396) (lf 14910510631) (lf 14910510631)) (node (lf 104011) (lf 26343933966) (lf 104011) (lf 104011)) (lf 120427)) (node (node (lf 27829019279) (lf 211321) (lf 27829019279) (lf 27829019279)) (node (lf 5552520258781471764) (lf 11978410581022) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 13040392777) (lf 8386134664569892) (lf 13040392777) (lf 13040392777)) (lf 64874163)) (node (node (lf 48053911) (lf 22586347536) (lf 48053911) (lf 48053911)) (node (lf 8202774059) (lf 58529804) (lf 8202774059) (lf 8202774059)) (node (lf 31765077) (lf 51415096) (lf 31765077) (lf 31765077)) (lf 17625670871256)) (node (node (lf 31048683143) (lf 17343110479896) (lf 31048683143) (lf 31048683143)) (node (lf 21998972991544) (lf 16795921606716) (lf 21998972991544) (lf 21998972991544)) (node (lf 117443) (lf 16243326221368) (lf 117443) (lf 117443)) (lf 34560669888)))) (node (node (node (node (lf 75397) (lf 198933) (lf 75397) (lf 75397)) (node (lf 10418427941898248) (lf 34132786206) (lf 10418427941898248) (lf 10418427941898248)) (node (lf 30791801541) (lf 31174217736) (lf 30791801541) (lf 30791801541)) (node (lf 61196997) (lf 8177093236006972) (lf 61196997) (lf 61196997))) (node (node (lf 3938827) (lf 216397) (lf 3938827) (lf 3938827)) (node (lf 13080233331854) (lf 54041658) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105348749) (lf 25271760916) (lf 28105348749) (lf 28105348749)) (lf 12815647313021004)) (node (node (lf 4463113) (lf 217471) (lf 4463113) (lf 4463113)) (node (lf 7664854551) (lf 8738253802859560) (lf 7664854551) (lf 7664854551)) (node (lf 108227) (lf 25276479526) (lf 108227) (lf 108227)) (lf 34022484709)) (node (node (lf 15281266963606) (lf 13763247902736) (lf 15281266963606) (lf 15281266963606)) (node (lf 34006723245) (lf 29973573668) (lf 34006723245) (lf 34006723245)) (node (lf 63003) (lf 67206206) (lf 63003) (lf 63003)) (lf 13378667733366844))) (node (node (node (lf 18098693) (lf 214313) (lf 18098693) (lf 18098693)) (node (lf 10492233332311050) (lf 47274036) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8106588688450694) (lf 8385169370662924) (lf 8106588688450694) (lf 8106588688450694)) (lf 61197991)) (node (node (lf 18427024513546) (lf 212315) (lf 18427024513546) (lf 18427024513546)) (node (lf 24474904210) (lf 28506630216) (lf 24474904210) (lf 24474904210)) (node (lf 8318658068973708) (lf 16787446984724) (lf 8318658068973708) (lf 8318658068973708)) (lf 29138479)) (node (node (lf 39660179) (lf 51211318) (lf 39660179) (lf 39660179)) (node (lf 16930540709014) (lf 8738255413472308) (lf 16930540709014) (lf 16930540709014)) (node (lf 8599858840176788) (lf 8386959566732326) (lf 8599858840176788) (lf 8599858840176788)) (lf 33354359)) (node (node (lf 22051) (lf 66123800) (lf 22051) (lf 22051)) (node (lf 8471211551) (lf 55412804) (lf 8471211551) (lf 8471211551)) (node (lf 8811378329097370) (lf 67229804) (lf 8811378329097370) (lf 8811378329097370)) (lf 9024618900863164))) (node (node (node (lf 10231303) (lf 219445) (lf 10231303) (lf 10231303)) (node (lf 31859235493) (lf 26889195566) (lf 31859235493) (lf 31859235493)) (node (lf 28104297097) (lf 8175849842965516) (lf 28104297097) (lf 28104297097)) (lf 33481412265)) (node (node (lf 4865508142411944966) (lf 207213) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8202250789) (lf 33878505556) (lf 8202250789) (lf 8202250789)) (node (lf 8389164252632206) (lf 25275955236) (lf 8389164252632206) (lf 8389164252632206)) (lf 29151825)) (node (node (lf 28493292676) (lf 17480963652648) (lf 28493292676) (lf 28493292676)) (node (lf 16257413685) (lf 17343110479930) (lf 16257413685) (lf 16257413685)) (node (lf 126675) (lf 8177090820087850) (lf 126675) (lf 126675)) (lf 13237654830239800)) (node (node (lf 15692245060228) (lf 12531118139416) (lf 15692245060228) (lf 15692245060228)) (node (lf 34275684015) (lf 14526162962482) (lf 34275684015) (lf 34275684015)) (node (lf 114383) (lf 17617734106162) (lf 114383) (lf 114383)) (lf 34290392767))) (node (node (node (lf 9808654857) (lf 209815) (lf 9808654857) (lf 9808654857)) (node (lf 8468057615) (lf 33333243956) (lf 8468057615) (lf 8468057615)) (node (lf 61709003) (lf 67181582) (lf 61709003) (lf 61709003)) (lf 62773995)) (node (node (lf 23529856647) (lf 217465) (lf 23529856647) (lf 23529856647)) (node (lf 24340417173) (lf 6767927609027614) (lf 24340417173) (lf 24340417173)) (node (lf 25469513) (lf 14315683868708) (lf 25469513) (lf 25469513)) (lf 16271074901)) (node (node (lf 14955029) (lf 24465402896) (lf 14955029) (lf 14955029)) (node (lf 5658706694147429402) (lf 16795909023756) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 25473561) (lf 62446648) (lf 25473561) (lf 25473561)) (lf 128635)) (node (node (lf 12530342776454) (lf 33317503000) (lf 12530342776454) (lf 12530342776454)) (node (lf 34410429628) (lf 34422236782) (lf 34410429628) (lf 34410429628)) (node (lf 124651) (lf 15969252575288) (lf 124651) (lf 124651)) (lf 201987)))) (node (node (node (node (lf 99975) (lf 218393) (lf 99975) (lf 99975)) (node (lf 31317118629) (lf 24471694376) (lf 31317118629) (lf 31317118629)) (node (lf 8036082504795268) (lf 15961199505416) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62245541) (lf 8389848737566780) (lf 62245541) (lf 62245541))) (node (node (lf 40704651) (lf 216399) (lf 40704651) (lf 40704651)) (node (lf 16380782791822) (lf 66123834) (lf 16380782791822) (lf 16380782791822)) (node (lf 31864494789) (lf 31714236436) (lf 31864494789) (lf 31864494789)) (lf 34019330765)) (node (node (lf 19499129481) (lf 99864) (lf 19499129481) (lf 19499129481)) (node (lf 5586648824694721558) (lf 8738940997632040) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 15725791765) (lf 31718955046) (lf 15725791765) (lf 15725791765)) (lf 33484556981)) (node (node (lf 8139281) (lf 88088) (lf 8139281) (lf 8139281)) (node (lf 97855) (lf 55397414) (lf 97855) (lf 97855)) (node (lf 113355) (lf 31995255876) (lf 113355) (lf 113355)) (lf 34560407277))) (node (node (node (lf 43324037) (lf 199979) (lf 43324037) (lf 43324037)) (node (lf 31587130027) (lf 52516936) (lf 31587130027) (lf 31587130027)) (node (lf 14112033289) (lf 25269663756) (lf 14112033289) (lf 14112033289)) (lf 64868007)) (node (node (lf 27552717451) (lf 215393) (lf 27552717451) (lf 27552717451)) (node (lf 32528492178) (lf 27702369356) (lf 32528492178) (lf 32528492178)) (node (lf 6020121941324106766) (lf 17617457805332) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 34288291535)) (node (node (lf 47001235) (lf 51216448) (lf 47001235) (lf 47001235)) (node (lf 8739122741) (lf 8881054487193652) (lf 8739122741) (lf 8739122741)) (node (lf 45591) (lf 44593194) (lf 45591) (lf 45591)) (lf 65400563)) (node (node (lf 10280715587439138) (lf 12392068042776) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 17062196767) (lf 60925544) (lf 17062196767) (lf 17062196767)) (node (lf 32817757) (lf 13080607617074) (lf 32817757) (lf 32817757)) (lf 130687))) (node (node (node (lf 43848327) (lf 214327) (lf 43848327) (lf 43848327)) (node (lf 16243074880676) (lf 45662254) (lf 16243074880676) (lf 16243074880676)) (node (lf 31329723081) (lf 22317386766) (lf 31329723081) (lf 31329723081)) (lf 31332864681)) (node (node (lf 21378702987) (lf 215409) (lf 21378702987) (lf 21378702987)) (node (lf 15718443557) (lf 66649184) (lf 15718443557) (lf 15718443557)) (node (lf 10892384841) (lf 31181557796) (lf 10892384841) (lf 10892384841)) (lf 49421015120)) (node (node (lf 77335) (lf 14594751899712) (lf 77335) (lf 77335)) (node (lf 8739115545) (lf 14045642004552) (lf 8739115545) (lf 8739115545)) (node (lf 114327) (lf 27963990066) (lf 114327) (lf 114327)) (lf 34559356661)) (node (node (lf 5299825684777029154) (lf 13218583964696) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17480567057566) (lf 28369254456) (lf 17480567057566) (lf 17480567057566)) (node (lf 52837) (lf 13081949796408) (lf 52837) (lf 52837)) (lf 9024755801373886))) (node (node (node (lf 22720877191) (lf 217409) (lf 22720877191) (lf 22720877191)) (node (lf 10633247847107598) (lf 25817546806) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 8247326714725514) (lf 6697969033705486) (lf 8247326714725514) (lf 8247326714725514)) (lf 65920747)) (node (node (lf 6132957785691270) (lf 201607) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32932981413) (lf 14177439085598) (lf 32932981413) (lf 32932981413)) (node (lf 28105874065) (lf 16789594468388) (lf 28105874065) (lf 28105874065)) (lf 16808995381)) (node (node (lf 79387) (lf 27418204176) (lf 79387) (lf 79387)) (node (lf 5660817756472759322) (lf 55388180) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 56994505) (lf 26355992636) (lf 56994505) (lf 56994505)) (lf 32298555)) (node (node (lf 15829952974470) (lf 23395327006) (lf 15829952974470) (lf 15829952974470)) (node (lf 101059) (lf 6624850704607240) (lf 101059) (lf 101059)) (node (lf 28627557) (lf 34414305336) (lf 28627557) (lf 28627557)) (lf 220075)))) (node (node (node (node (lf 13351210519684) (lf 202021) (lf 13351210519684) (lf 13351210519684)) (node (lf 31182900388) (lf 27424495656) (lf 31182900388) (lf 31182900388)) (node (lf 20746823) (lf 17617454659592) (lf 20746823) (lf 20746823)) (node (lf 8601235784829092) (lf 17620154753092) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 44899979) (lf 214357) (lf 44899979) (lf 44899979)) (node (lf 7933290003) (lf 27699223616) (lf 7933290003) (lf 7933290003)) (node (lf 31864494733) (lf 12251945788436) (lf 31864494733) (lf 31864494733)) (lf 17349179197644)) (node (node (lf 19498866824) (lf 26220194840) (lf 19498866824) (lf 19498866824)) (node (lf 5588619561984085014) (lf 34136456250) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32940337861) (lf 8386134933005350) (lf 32940337861) (lf 32940337861)) (lf 34021419701)) (node (node (lf 25443857) (lf 29720) (lf 25443857) (lf 25443857)) (node (lf 17062723131) (lf 55403570) (lf 17062723131) (lf 17062723131)) (node (lf 128735) (lf 31998401616) (lf 128735) (lf 128735)) (lf 34560404205))) (node (node (node (lf 51714693) (lf 208171) (lf 51714693) (lf 51714693)) (node (lf 31452124810) (lf 88160) (lf 31452124810) (lf 31452124810)) (node (lf 5912387943877871624) (lf 31712139276) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 31773287)) (node (node (lf 27560059533) (lf 221537) (lf 27560059533) (lf 27560059533)) (node (lf 7664330261) (lf 33876408396) (lf 7664330261) (lf 7664330261)) (node (lf 32132931271) (lf 17623363407892) (lf 32132931271) (lf 32132931271)) (lf 17486886587598)) (node (node (lf 11415071251) (lf 49187) (lf 11415071251) (lf 11415071251)) (node (lf 8739122729) (lf 17341768299574) (lf 8739122729) (lf 8739122729)) (node (lf 60951) (lf 8386135469876266) (lf 60951) (lf 60951)) (lf 66973427)) (node (node (lf 23264053893) (lf 45118488) (lf 23264053893) (lf 23264053893)) (node (lf 17062190623) (lf 62498414) (lf 17062190623) (lf 17062190623)) (node (lf 58043085) (lf 16379155083314) (lf 58043085) (lf 58043085)) (lf 13449173378055230))) (node (node (node (lf 52240007) (lf 210235) (lf 52240007) (lf 52240007)) (node (lf 16243074877580) (lf 24474840116) (lf 16243074877580) (lf 16243074877580)) (node (lf 8177095005538440) (lf 23928005646) (lf 8177095005538440) (lf 8177095005538440)) (lf 16042568028328)) (node (node (lf 23526186631) (lf 210291) (lf 23526186631) (lf 23526186631)) (node (lf 15719492117) (lf 6133646834028574) (lf 15719492117) (lf 15719492117)) (node (lf 21274185) (lf 67192868) (lf 21274185) (lf 21274185)) (lf 30729779)) (node (node (lf 14433815) (lf 10877012553744) (lf 14433815) (lf 14433815)) (node (lf 5622748059043647512) (lf 58527752) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 8670640303869078) (lf 32795846706) (lf 8670640303869078) (lf 8670640303869078)) (lf 33484559065)) (node (node (lf 23532490375) (lf 14044563013656) (lf 23532490375) (lf 23532490375)) (node (lf 8740698681) (lf 32807643192) (lf 8740698681) (lf 8740698681)) (node (lf 6381115388755739682) (lf 16792815695928) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560930497))) (node (node (node (lf 27015844485) (lf 202053) (lf 27015844485) (lf 27015844485)) (node (lf 32123999911) (lf 28501911606) (lf 32123999911) (lf 32123999911)) (node (lf 14649952781) (lf 11289873106964) (lf 14649952781) (lf 14649952781)) (lf 61707947)) (node (node (lf 7259959083209862) (lf 215421) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16792832795812) (lf 11979752758312) (lf 16792832795812) (lf 16792832795812)) (node (lf 14390073069712) (lf 8386821859342372) (lf 14390073069712) (lf 14390073069712)) (lf 6705727369736931380)) (node (node (lf 41760395) (lf 33323806736) (lf 41760395) (lf 41760395)) (node (lf 16793237045) (lf 14525081352212) (lf 16793237045) (lf 16793237045)) (node (lf 48733) (lf 31993158716) (lf 48733) (lf 48733)) (lf 66975475)) (node (node (lf 14103629349) (lf 25811255326) (lf 14103629349) (lf 14103629349)) (node (lf 11428729413) (lf 8174062599686152) (lf 11428729413) (lf 11428729413)) (node (lf 30726757) (lf 34422185016) (lf 30726757) (lf 30726757)) (lf 206089))))) (node (node (node (node (node (lf 4650039322884967428) (lf 197903) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14107824677) (lf 41467934) (lf 14107824677) (lf 14107824677)) (node (lf 30789702341) (lf 25537051656) (lf 30789702341) (lf 30789702341)) (node (lf 26511909) (lf 7331843665856572) (lf 26511909) (lf 26511909))) (node (node (lf 7048438653193348) (lf 216393) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 32128196263) (lf 50364474) (lf 32128196263) (lf 32128196263)) (node (lf 5984586550283110412) (lf 11702189970452) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 32823909)) (node (node (lf 4464137) (lf 211867) (lf 4464137) (lf 4464137)) (node (lf 93751) (lf 12529508576296) (lf 93751) (lf 93751)) (node (lf 58963) (lf 6626366559638566) (lf 58963) (lf 58963)) (lf 33484564149)) (node (node (lf 25677346447) (lf 7050087903559696) (lf 25677346447) (lf 25677346447)) (node (lf 25953659565) (lf 14523743364132) (lf 25953659565) (lf 25953659565)) (node (lf 42571) (lf 31725246526) (lf 42571) (lf 42571)) (lf 16805837373))) (node (node (node (lf 9705989) (lf 200999) (lf 9705989) (lf 9705989)) (node (lf 14376787499) (lf 33866971176) (lf 14376787499) (lf 14376787499)) (node (lf 60661447) (lf 22048425996) (lf 60661447) (lf 60661447)) (node (lf 62771943) (lf 17624996046952) (lf 62771943) (lf 62771943))) (node (node (lf 72205) (lf 217431) (lf 72205) (lf 72205)) (node (lf 32662973107) (lf 34141699136) (lf 32662973107) (lf 32662973107)) (node (lf 8317833031813260) (lf 14313536385044) (lf 8317833031813260) (lf 8317833031813260)) (lf 29150767)) (node (node (lf 27955370120) (lf 51204136) (lf 27955370120) (lf 27955370120)) (node (lf 33201942183) (lf 8950048037044270) (lf 33201942183) (lf 33201942183)) (node (lf 8600134121530564) (lf 6697972254930982) (lf 8600134121530564) (lf 8600134121530564)) (lf 8883330578753716)) (node (node (lf 25461265) (lf 55617560) (lf 25461265) (lf 25461265)) (node (lf 17062723119) (lf 58554428) (lf 17062723119) (lf 17062723119)) (node (lf 128715) (lf 32810002536) (lf 128715) (lf 128715)) (lf 34021423805))) (node (node (node (lf 69127) (lf 211253) (lf 69127) (lf 69127)) (node (lf 31859235499) (lf 24473267246) (lf 31859235499) (lf 31859235499)) (node (lf 31325523593) (lf 34396467212) (lf 31325523593) (lf 31325523593)) (lf 27562537)) (node (node (lf 10611335695) (lf 209251) (lf 10611335695) (lf 10611335695)) (node (lf 7126927893) (lf 34145369166) (lf 7126927893) (lf 7126927893)) (node (lf 32132402831) (lf 8174203796737060) (lf 32132402831) (lf 32132402831)) (lf 8953285932850350)) (node (node (lf 28635900563) (lf 66684542) (lf 28635900563) (lf 28635900563)) (node (lf 16255315481) (lf 8951011183467574) (lf 16255315481) (lf 16255315481)) (node (lf 126681) (lf 16790399774762) (lf 126681) (lf 126681)) (lf 127609)) (node (node (lf 12392635386500) (lf 34136456216) (lf 12392635386500) (lf 12392635386500)) (node (lf 34276212399) (lf 28366630962) (lf 34276212399) (lf 34276212399)) (node (lf 48719) (lf 8597929972496434) (lf 48719) (lf 48719)) (lf 34560929471))) (node (node (node (lf 5509489161) (lf 203069) (lf 5509489161) (lf 5509489161)) (node (lf 8468059663) (lf 27696077876) (lf 8468059663) (lf 8468059663)) (node (lf 20748875) (lf 27954552846) (lf 20748875) (lf 20748875)) (lf 28628523)) (node (node (lf 23529856651) (lf 213369) (lf 23529856651) (lf 23529856651)) (node (lf 25414690469) (lf 6767377853209630) (lf 25414690469) (lf 25414690469)) (node (lf 21273161) (lf 8597240898675748) (lf 21273161) (lf 21273161)) (lf 65922739)) (node (node (lf 48049799) (lf 45162512) (lf 48049799) (lf 48049799)) (node (lf 8202774043) (lf 14523737072652) (lf 8202774043) (lf 8202774043)) (node (lf 23374361) (lf 54566968) (lf 23374361) (lf 23374361)) (lf 17144231350488)) (node (node (lf 24607805063) (lf 17480549957656) (lf 24607805063) (lf 24607805063)) (node (lf 34544647869) (lf 34418293822) (lf 34544647869) (lf 34544647869)) (node (lf 120551) (lf 16380765699128) (lf 120551) (lf 120551)) (lf 34560667840)))) (node (node (node (node (lf 99973) (lf 202005) (lf 99973) (lf 99973)) (node (lf 10421728490834952) (lf 45174824) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 28642216581) (lf 31979527176) (lf 28642216581) (lf 28642216581)) (node (lf 61196965) (lf 8317830725410876) (lf 61196965) (lf 61196965))) (node (node (lf 11278859) (lf 218445) (lf 11278859) (lf 11278859)) (node (lf 16380782793894) (lf 55617594) (lf 16380782793894) (lf 16380782793894)) (node (lf 31863445189) (lf 26345506836) (lf 31863445189) (lf 31863445189)) (lf 34019333837)) (node (node (lf 10876099081) (lf 219519) (lf 10876099081) (lf 10876099081)) (node (lf 15986880051) (lf 22573773864) (lf 15986880051) (lf 15986880051)) (node (lf 124627) (lf 25544916006) (lf 124627) (lf 124627)) (lf 34022484693)) (node (node (lf 15281266963598) (lf 14038125811728) (lf 15281266963598) (lf 15281266963598)) (node (lf 33873296052) (lf 14525085546532) (lf 33873296052) (lf 33873296052)) (node (lf 6237280849675981850) (lf 27968708676) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 13378667731269692))) (node (node (node (lf 18106885) (lf 216361) (lf 18106885) (lf 18106885)) (node (lf 10492234942923786) (lf 47798326) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 102985) (lf 22316862476) (lf 102985) (lf 102985)) (lf 64872167)) (node (node (lf 18427023725572) (lf 207763) (lf 18427023725572) (lf 18427023725572)) (node (lf 32528492723) (lf 52478024) (lf 32528492723) (lf 32528492723)) (node (lf 106063) (lf 34398564372) (lf 106063) (lf 106063)) (lf 17074789935)) (node (node (lf 40708755) (lf 99898) (lf 40708755) (lf 40708755)) (node (lf 16929599868054) (lf 7190830224801844) (lf 16929599868054) (lf 16929599868054)) (node (lf 8600133718083732) (lf 17617730960422) (lf 8600133718083732) (lf 8600133718083732)) (lf 31780407)) (node (node (lf 26147) (lf 66649112) (lf 26147) (lf 26147)) (node (lf 17062196791) (lf 58558532) (lf 17062196791) (lf 17062196791)) (node (lf 113245) (lf 67230830) (lf 113245) (lf 113245)) (lf 9024618898766012))) (node (node (node (lf 18619911) (lf 220469) (lf 18619911) (lf 18619911)) (node (lf 31855037069) (lf 27426068526) (lf 31855037069) (lf 31855037069)) (node (lf 31329718981) (lf 17624166620172) (lf 31329718981) (lf 31329718981)) (lf 31333388969)) (node (node (lf 4866635141830415366) (lf 205711) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8202250773) (lf 34146942036) (lf 8202250773) (lf 8202250773)) (node (lf 8389164252630158) (lf 25544391716) (lf 8389164252630158) (lf 8389164252630158)) (lf 28627537)) (node (node (lf 28501420690) (lf 14594747181102) (lf 28501420690) (lf 28501420690)) (node (lf 7664325145) (lf 17480549957690) (lf 7664325145) (lf 7664325145)) (node (lf 108183) (lf 46690354) (lf 108183) (lf 108183)) (lf 13237654830231608)) (node (node (lf 85543) (lf 13218315528216) (lf 85543) (lf 85543)) (node (lf 34275683999) (lf 16246163167282) (lf 34275683999) (lf 34275683999)) (node (lf 130783) (lf 17623371272242) (lf 130783) (lf 130783)) (lf 9024756340350174))) (node (node (node (lf 4757210232804084740) (lf 211265) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14914706983) (lf 33870116916) (lf 14914706983) (lf 14914706983)) (node (lf 53843595) (lf 8386131711779854) (lf 53843595) (lf 53843595)) (lf 65919723)) (node (node (lf 27824823943) (lf 219513) (lf 27824823943) (lf 27824823943)) (node (lf 32930883237) (lf 7260508821941278) (lf 32930883237) (lf 32930883237)) (node (lf 21271057) (lf 15964957601828) (lf 21271057) (lf 21271057)) (lf 16271074869)) (node (node (lf 7656974857) (lf 37778448) (lf 7656974857) (lf 7656974857)) (node (lf 5660817894048293930) (lf 55385102) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 31765065) (lf 64022584) (lf 31765065) (lf 31765065)) (lf 33356411)) (node (node (lf 15829952975015) (lf 33855422488) (lf 15829952975015) (lf 15829952975015)) (node (lf 67207870) (lf 18826139656) (lf 67207870) (lf 67207870)) (node (lf 120515) (lf 34411153464) (lf 120515) (lf 120515)) (lf 203659)))) (node (node (node (node (lf 75403) (lf 217375) (lf 75403) (lf 75403)) (node (lf 31317118601) (lf 44069928) (lf 31317118601) (lf 31317118601)) (node (lf 8036632260609156) (lf 6909074462504968) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342725) (lf 17623373893692) (lf 64342725) (lf 64342725))) (node (node (lf 44898955) (lf 218447) (lf 44898955) (lf 44898955)) (node (lf 91699) (lf 66649146) (lf 91699) (lf 91699)) (node (lf 28105345677) (lf 31982672916) (lf 28105345677) (lf 28105345677)) (lf 34019330733)) (node (node (lf 28089589389) (lf 26213891096) (lf 28089589389) (lf 28089589389)) (node (lf 5588619561984091174) (lf 8880640559717416) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 6128983214411523140) (lf 31987391526) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33484548789)) (node (node (lf 17055257) (lf 45636632) (lf 17055257) (lf 17055257)) (node (lf 8740697655) (lf 58543142) (lf 8740697655) (lf 8740697655)) (node (lf 128733) (lf 67209284) (lf 128733) (lf 128733)) (lf 34560407229))) (node (node (node (lf 51712645) (lf 203051) (lf 51712645) (lf 51712645)) (node (lf 31586604683) (lf 53565516) (lf 31586604683) (lf 31586604683)) (node (lf 14114132489) (lf 25538100236) (lf 14114132489) (lf 14114132489)) (lf 60657319)) (node (node (lf 27560057483) (lf 217441) (lf 27560057483) (lf 27560057483)) (node (lf 92725) (lf 28507678796) (lf 92725) (lf 92725)) (node (lf 6020685853485732878) (lf 8386957150813204) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 34288291503)) (node (node (lf 47003283) (lf 52528712) (lf 47003283) (lf 47003283)) (node (lf 7664855593) (lf 13218583966774) (lf 7664855593) (lf 7664855593)) (node (lf 42567) (lf 25277528106) (lf 42567) (lf 42567)) (lf 66974455)) (node (node (lf 10280713976038404) (lf 12529507520536) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8470158879) (lf 60931688) (lf 8470158879) (lf 8470158879)) (node (lf 24422989) (lf 14317562916914) (lf 24422989) (lf 24422989)) (lf 13449173917031518))) (node (node (node (lf 52236935) (lf 219447) (lf 52236935) (lf 52236935)) (node (lf 16241060825228) (lf 33331671086) (lf 16241060825228) (lf 16241060825228)) (node (lf 31327621769) (lf 6626088460504078) (lf 31327621769) (lf 31327621769)) (lf 33481396905)) (node (node (lf 23526186635) (lf 216433) (lf 23526186635) (lf 23526186635)) (node (lf 15718443541) (lf 33887942776) (lf 15718443541) (lf 15718443541)) (node (lf 13040393805) (lf 31718430756) (lf 13040393805) (lf 13040393805)) (lf 49421013072)) (node (node (lf 8139287) (lf 26222837824) (lf 8139287) (lf 8139287)) (node (lf 16257413673) (lf 7473269960645704) (lf 16257413673) (lf 16257413673)) (node (lf 126663) (lf 31185227826) (lf 126663) (lf 126663)) (lf 34559356649)) (node (node (lf 5299825134215644166) (lf 24452819992) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17480567053470) (lf 28371355704) (lf 17480567053470) (lf 17480567053470)) (node (lf 54885) (lf 14318905096248) (lf 54885) (lf 54885)) (lf 8989227831901374))) (node (node (node (lf 27015844487) (lf 219457) (lf 27015844487) (lf 27015844487)) (node (lf 5444222897720151054) (lf 26891292726) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 105037) (lf 8177087061991438) (lf 105037) (lf 105037)) (lf 62772939)) (node (node (lf 7259957204161670) (lf 211325) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32932981397) (lf 17475986551838) (lf 32932981397) (lf 32932981397)) (node (lf 28105872017) (lf 34402758692) (lf 28105872017) (lf 28105872017)) (lf 16271059509)) (node (node (lf 15482395) (lf 27686640656) (lf 15482395) (lf 15482395)) (node (lf 96829) (lf 58533908) (lf 96829) (lf 96829)) (node (lf 65385173) (lf 27966611516) (lf 65385173) (lf 65385173)) (lf 66976507)) (node (node (lf 86569) (lf 24200636446) (lf 86569) (lf 86569)) (node (lf 102083) (lf 8172963088050184) (lf 102083) (lf 102083)) (node (lf 30724709) (lf 16248963387448) (lf 30724709) (lf 30724709)) (lf 198921)))) (node (node (node (node (lf 68101) (lf 204069) (lf 68101) (lf 68101)) (node (lf 15965644998792) (lf 27692932136) (lf 15965644998792) (lf 15965644998792)) (node (lf 20745735) (lf 17617723096072) (lf 20745735) (lf 20745735)) (node (lf 118375) (lf 17623375990852) (lf 118375) (lf 118375))) (node (node (lf 53288587) (lf 217429) (lf 53288587) (lf 53288587)) (node (lf 5514450355327091730) (lf 28504533056) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 31867640517) (lf 6626913899537428) (lf 31867640517) (lf 31867640517)) (lf 17349179197612)) (node (node (lf 14313150027912) (lf 26894700568) (lf 14313150027912) (lf 14313150027912)) (node (lf 25683650215) (lf 12530313882670) (lf 25683650215) (lf 25683650215)) (node (lf 29181184661) (lf 12941557526566) (lf 29181184661) (lf 29181184661)) (lf 8883537143515348)) (node (node (lf 25461279) (lf 50364440) (lf 25461279) (lf 25461279)) (node (lf 8740695599) (lf 58549298) (lf 8740695599) (lf 8740695599)) (node (lf 114331) (lf 32803711056) (lf 114331) (lf 114331)) (lf 34560404157))) (node (node (node (lf 43330181) (lf 216367) (lf 43330181) (lf 43330181)) (node (lf 31452649098) (lf 65099896) (lf 31452649098) (lf 31452649098)) (node (lf 28104298181) (lf 31980575756) (lf 28104298181) (lf 28104298181)) (lf 27577929)) (node (node (lf 27560057477) (lf 197987) (lf 27560057477) (lf 27560057477)) (node (lf 15718443571) (lf 34144844876) (lf 15718443571) (lf 15718443571)) (node (lf 32132931215) (lf 17624168717332) (lf 32132931215) (lf 32132931215)) (lf 17486886587566)) (node (node (lf 11415071237) (lf 49219) (lf 11415071237) (lf 11415071237)) (node (lf 8739122713) (lf 17479207777334) (lf 8739122713) (lf 8739122713)) (node (lf 6165082517612825622) (lf 13491852308522) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 64874167)) (node (node (lf 30781297317) (lf 26888671256) (lf 30781297317) (lf 30781297317)) (node (lf 25954184879) (lf 62504558) (lf 25954184879) (lf 25954184879)) (node (lf 66435797) (lf 16791473516594) (lf 66435797) (lf 66435797)) (lf 6885977045520137278))) (node (node (node (lf 43855495) (lf 212283) (lf 43855495) (lf 43855495)) (node (lf 89647) (lf 47215668) (lf 89647) (lf 89647)) (node (lf 8177644761352328) (lf 37253134) (lf 8177644761352328) (lf 8177644761352328)) (lf 8741766846058664)) (node (node (lf 27821153927) (lf 202101) (lf 27821153927) (lf 27821153927)) (node (lf 15717386773) (lf 11566093717534) (lf 15717386773) (lf 15717386773)) (node (lf 10892382737) (lf 12254093272100) (lf 10892382737) (lf 10892382737)) (lf 6669628066400871474)) (node (node (lf 41758355) (lf 13213483675664) (lf 41758355) (lf 41758355)) (node (lf 5624718865320142888) (lf 14525078206472) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 111193) (lf 67200050) (lf 111193) (lf 111193)) (lf 34559349465)) (node (node (lf 31050257063) (lf 14594320924696) (lf 31050257063) (lf 31050257063)) (node (lf 17071677) (lf 13081955302460) (lf 17071677) (lf 17071677)) (node (lf 118501) (lf 34409052216) (lf 118501) (lf 118501)) (lf 34560406209))) (node (node (node (lf 27022135941) (lf 204101) (lf 27022135941) (lf 27022135941)) (node (lf 25681548943) (lf 47759414) (lf 25681548943) (lf 25681548943)) (node (lf 5984586550283113540) (lf 6625951826855956) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 8812479994762410)) (node (node (lf 74257) (lf 217469) (lf 74257) (lf 74257)) (node (lf 16792832795796) (lf 8948810281147432) (lf 16792832795796) (lf 16792832795796)) (node (lf 28105611408) (lf 8597928093448228) (lf 28105611408) (lf 28105611408)) (lf 6705586425683814452)) (node (node (lf 21247108234) (lf 33860679696) (lf 21247108234) (lf 21247108234)) (node (lf 16794286645) (lf 14526155098132) (lf 16794286645) (lf 16794286645)) (node (lf 47699) (lf 32798468156) (lf 47699) (lf 47699)) (lf 66975467)) (node (node (lf 7661178377) (lf 26885001246) (lf 7661178377) (lf 7661178377)) (node (lf 5840188786643076100) (lf 22315813896) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625477) (lf 34423760952) (lf 28625477) (lf 28625477)) (lf 198925))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c8ca0a09d8a35450d176450512348391217c7cc4e35e5f172e48e5a7c55f1b1dc9ee97c5cd5636b8f7a78291a1295ca162955f1329a8a6618e4a4f2858a4d770ca167705f0f3248ade035883a26f88757c2c80e25351af46c91ad7c1cb823d45f033228ea17bfcb9e3ec8e6e3e85d3f2858b7e38e9d3d295ce1e2955efb2f580397bdc3a26875ef3428916171fda261059c7d7bbcb823d75eeb0e886397b9c4ea7b8d21a41fd1b241f51f33a7865719591f17b7d13a4385edb7ae8e9d7b5c2920a380397b4cc8621d5ecf2df8f617b2c8d62d6465747d91cd194c6522ad86557b1cee237a9ec31be8f197a4ce862e78fb67a45ebf2358a05786cb322c89e197aedc8e4735eb737b8e9d77dce5a77d5eb318c9eaf1b890a67aad1f642f5ea728287fa28b5e033b79e01428d20e4284d673599e99738dce24285ea378291c97a7c83a451d20e4518a7d7a6ce7a3a08be543cd0f643c5e97486912b46c91297a4ceee3e85e8f38e8b7e3d65e8b14b82b218c5c6739786767195e872b79e833218ea1789cb921de9e2579fcad22768ba579ec1c67215e773bc8f5979ccba21e09e1e77182f600e4a572df8a5579bc1ca7215e6b18c90ab47590a9799d16a409d1d64095e6339c8e6a2f95e5f47d91f23c75ddb776920946fd1c646f5e5b2e787923e88b560c65e573bf8efa2f95e532878efa37450672859065793c4d66be5e4b0718995791ca162de8a55790ca162954a4f2028a4d78fc9ea235894978eca16293517345d917178dc2621565e333598d6e2f95e2f3838e2a2f95e2b3b886f63c647d73ee87921f55b8714c9b85789cd563dd5e2319c8631787cba21e09e1b0b28319785c2fa06a831542cd0f642c5e1345c917643b44773398475783d162782d20e4825e072e48e621d18f71780cb9239887763dc5dff1d59b9977ec842230513b47d91f144dd13a3c691d647e45cb14c85c9441c87a44d91f64415df72e48ede7758f7277cd1f277bd1f64845deb3138f9d44bd12e47c5de72858e267258be5778ce063868be540cd17640c5ddf45c91764775ddb48390dd775cede3c65dd339b9dcf38b9dcb2bb8ec9771c2fa0c6436f017836d770cb7a2028a5131bcc6e31a8ab976fccf235f5dbb3a18fa1756cc6e7565db72f6826e1595db311a8be540ad17640a5daf3048cb532fcc1a2278cbd76acaf23b25da7339812e1248479762cc6635f5d4b0508b5940edd4a40e506b2bc8ab9413ce6e3b3504b30b8e4112dccda12d4baf33484d604884592eac09a13183522eb83ae2ea8bb20da9d8a7664baf0d4904a41391e647a903641a836a2eb9d99434d19e4345da33138d7d767c2621789ce5766c1221318459765ce76764caf232b8ecd763c7e623e8805762c95a40d5d874639035760c8462305d7f4fb933275ec3325355d7709880720a55d73212803975bc7e628a880175acbce2f683ea0098569134ccd21345d67008802e0fa8bd215a5d630d48c0a16d8369757caea2ae5d5b03083e5727c0827274ed7371855d3b1cec62a38ed571ccc6602d9c71400d1ea4005ce348391c93f7d06e3f79ce1755cbda35f5d5333c847174ccc4e74c4fd73f5800d753cc2a34f5d4b47190cd751ccf62d651974719195750c7e63018a2a201501f40791c64015d3f2ba8a5574ec93e2478b59420d1e64204f672d389513d5cf562cb8f6520cc7ea20c5d370308ab974ccf9235f5d2f3138cb974acc4e32d5d2743f91c346791c1748c076125838d747c0b60f85d1b04e8d89463d1e641250530218c360e54fdf3f790513f9cbba3f9918d263c7ee02e898e3188859745cd3a744ccde3388b59743c2ce1985d0b3718e41422cf3e3ac8e413f8cfe24225d071fa808630d8829740cf923f35cff1fa808630d882d419caee296495b4799065253c95a2ca894d466cd1a057919a402d15e4025cfb4019cf747190f90e4c08630d839173cd1c640e5cef30080560dc5ceb0989ce73718565461cfde4618bb9738c35a02684c60eb5cdf3138cb107dcc263d441f307c802207d5cdb1ab86821ac936d735c68a1ad93a9734c1462d65ccf3718c1638f5ccb04e9cc7339847d730cc663368d8d72fd1d247590e5443d1da331d1b24434cc33318bbe3305c832e69c8172ec4fa72d489f22788822ae5cb733c8d8172cd75e5d68ab972bdad23679ad572adc9635e5ca771d8326728c2fa00e48c7211884a0fa48bb2318a8a22e5c9f1fa8a4a30b8831726cf8e3f35c9733b8cea2d65c934599c8f47d9135722c2fa052512f47d9165240c8ce2404feb3fa912d721cb9a21088d62798995720c8422675c7f5ff980a1009819362ccf211f4d873628bce3615c7b3a28be571dc2be0bd832571cc5120fa4d2b3058cb1347cd1e34a8be571bcd2234b8be571ac66a1cb9c6714c8631718cae61a38e9d709cd9a3659c25717c31a0bd8295596dc5e596968619c9665717d3c64ec866a4e9565b1a5867e596413304a81322d644d30d684d21b18455716c2621585c570d4836d) (ReplayFast.packedGroup 6 0x360610373e87fd83fc6b63228ea583eccae3b460f70dc90db436904583cdb2e28a993583bcd6a3588be583acc2620a60e70be81d20c560e32168ab9837cd5a36a511f447921d7aedeba3a560db3f691dd835ce624059215481cbd239050c71b890c648160d32378955833cdc239060cb19d8e9d831c84226460c339a8dd182fc83a766600f2d88ac227287fa80360bb06f8039076c326073c1ce076803982de0763d860b33ec8eee82bce6e3e75ffb3989ff982acca62f960a723589a1828cc3620c5ccf17d9cce182609f44a916d826c9ae76660971fd8dd678e60931e78319823c6a63a7608b2d38f61821d12a4868f79441c7fa2db910628c5edb7b68a35820c07a20a604b81292197a5c9667a58f6d81fcb720a08df628d607b0b28e861e7865981dcb4e25560733a1879e3eb606f32b8ca620a605b396a05981ac0260a5502f44a902d819df622d65f233759f21818cd563dd605f29e8e9d816cd523db60572368be57e2c7967e2605334788da251604f39f854e37448172c58f6d03fc0fe20588b5812d12a25b60473968f6d810c02e0a5603f2f48e3d80ecd0236a60373b9a0333968b9580bdc9626288e97d1c68e7d1602b2108995809c83a25a4d3f3088d3d467c2ce46760237248a2d807c1022bc8cae7ea513f0c78ab62d58fad446d11a44f601b4289c657f7cb6237b9fdd805c9727a58f75804c7a27bf600f28c9c8e4598ba5802c9663688feb3fa91b5801c83a7b460030af80397ffce5a7fecede2e55ff71e983217fccd1636a5fef31d8ecd7facc2e20a5fe723589917f8c83a25c4e533568971391ce522f18e457f7cba67248a357f6c2be09c5fd731983e97f4dc963605fcf06289697edc7967ed5fcb1b48b1d7f1cc1a20a5fc33138fad7efcaea7905fbb3509fb70ed85297e2c3b61985d0f0f09d0d7c6cd163685e734529e727c687f63758a5d7ddccf211e5f1b3218ea579cdf5a4528c8621c9e2729c8ea1779ceee3e75d9b2338965763de3a790829220a5cef3b387f631d887173ade3a0208829735c8d62655ca735587723de5c5f0ed8651245c9162d6520f354896547dcede78951eb39d8ecd479c84222c51d7044806601b8a59474c06601b8a51471c2ce46ec0ae2ae51b32069e39467c2c200e51933829de5462cb6a7dd51830b29e7145fcba272951772e89c5d457ce627c6515b16e9f890dbcc0e0db43570d59d99455cbfe76350f71ab9cd53dcc5d273a45430d49ced0e9c3560e9435f0d78541151c35e151453f0d7853d0ebc3560eb43ab0d583a9116c35a11644530d68451117c35a11744570d68455118c35a11847ff1f987fd200c7e620048071f988050dac3520da43730d4837125acb8e25a4a372828a3528bca0a28b4ba72e28ba52e5cb923dc430b2e583093ddcb923dd4f6f2e48f6d3dfcb923df49732e38971259cb8e259496f2e3896d0d9c3520d950c743d90c5418d0f6418509f43d909d3f6d1763f6511345d9111003d1c60034ff74718ff5453d1ea4534fd747a8fd5446d1b2446505f46c905d405d1d640542574758255416d1d6416514b47591d1425d1d64254cd747d8cd5445d1f6452510347d9115424d1f64244dbf4838dbd2c7d20e2c750bb48390b9436d0da4404ffb4578ff942dd19e42d502346790212eed1e62ee500f479900d36fd1ba36f4cd74648cd52eed17e2ee51534628bb9453d1822ee4b1f4558b1d452d15a2c74a7f4538a7d405d14a29f4fdb4548a7d095d016095400f3f6800d0ecc3560ec5e7f2e29e7d422cc164225fb300b8565293caea2de8a4d3decb923de5c633979c6177acb9e77a5dc72e89dc5750c05a7504baf0d68bad72ecc6672e48231fa882120bc7ea20b4dd32878dd109cca2209c4a5f2858a5d294ca162944a5b2858a5923ac7f223a48271fa882520ac7ea20a49972e68995216c7ee216499b2e68999264cb9a264499f2e6899d268cb9a2684faf2e78fad3e7cb9e3e74fa72e78fa50c8cba20c843172e883150c6cba20c64fa32e78fa13eacb9e3ea5eff3bb9efd7a4c7867a45e5339e9e5171dcba271d43272e883257ebc8462ae5c432748d167105fab21089ee23048ff23388fd7e9c8d6254431f2e8831d7e8dea23a75f9f27c88b57e6cbd232d5f972da8ede3969f757e4c2b218e5deb3a09de97e3cb9a2108ab97e2c5ae16f99d5785cba27855f872238ab9465ca2a5e050fb46590f97e0cc763b45f2f36b910b7cb9109447d1764475f7f3078cb97dec1aa06d80397ddcad647c8f197dcd1ce3a55f6f26d9f3572fdcbe1f25f6b2768dad7d9ddda1f25f633bd8ef22f95f5f2cc8b563d85f5b47591097d5c3a26855f533a891ca482d20e2e4920a3dc508747190853b2ce223b25def3b98b921d78e623dc50bf77b90bd7d3c2f67285e4b2e8884227b9e497d2c68a7d1ce5e3a85dbb2e8879e76e5f4305389097cfc17600e4a332828a317cecc8a6d45f3720e88757cccdb24749f2f47591a9295caee2955f2b3ec8e6e3b25f271fe8871)) (q (ReplayFast.packedGroup 6 0x4c295be57d875e57755bf2e68b9e1da875a5a3530b0c1872a2e78ba235495e21cb87d257c529b2e68b9e2e8830657b8d5257a418f2e895c6063830656f418f5d3872a2e68b9e1b0973e15297461ee95c21da96324a6818e00e81724c255c32e887d257055c70f98c5a364976d134d7765d38b9a2ce8b9e2c880260f383ba13486c25cf856a37197863d88f0a58d8d5258b44d32e78ba256f960e589445704b8b9e11f8d8a2f38bda2f7977e115972e8bd96e213995ba13480260f0856a571973e1b09649134c72a15b8aa62aa83ea183865a5d1854a1ee86ba00e806201c96ba0b796ed115cb9a2e88c4613783ae023809a07e96e1114e3268c6856e2e68b9e5b2974e12a97361b1836640d918e25684d25df8d8612f84561148bb200181220eb96e2144972d0d9c3522a88aa62aa8a860db83667589cb201597862509c9e5bb55bb2e78ba257e95fe1da95b98cecc4e2e68b9e8cdccda35e633331183ad8cbcb9a2e78d85571cb9e2e895c58cacd262f963278c697098c8cb9a2e78cf23198d8d8c7cb9a2e78cf23138d8d583c776583631b0dda3118c5d73612196c98c4cba28c3d4468c2d3e20cc93258c1d73e176a3035bb97460b693258bfcc6674762fb01383658bdcb9a2e8813a02d81f98bbe2ee5d162f316785a667f62ef5db840e5c262eb4f98a7b4ca862f0cc947918ac62e29e86298b9c412602415701487fe73e8155841ccda319897e84162e32269d0564ee2e264e85b266f62e3161858263e61c31e2a1c13b2cfbe3b262df3578f758b6cd5a270896d8b5cdc6158624f018822a89362d33368d398b3caee2df8e1e78e62cb0749c89819cb8281962c72298c1a01b882d8b0cc123088ec18afcad226d8ba58aec25e04d80398adcad28accb6a2e960633b9a0618abc2ca1e083218aac9c2354a2263db8a6629c8ba68a9e09e2596227486921e44a91722599a4b2988ba5663cad227682a511cc47211f812e12e58033298ecd5fec06e30688a620a4187121807606152b31a886761a9936d4a9d5a289d94114a8ce5a88952974ac92a64a592a2322868a0e89a490fdc3f6677998e0ff97f90fdc3f60fc840a60043f760a83f669262a346b916d8a7cb7e2e088318a6c85e32c627b3098c2e3d557ff89e84120fe97fd89ee27a5fc6297182826215a6293005802e0a6628f00480260a6628b2b589d247862870fe999969fca2a69f41f72df8e3207d9e398a0d4fe4b6a27f0d19335450d1423a8627b101998589dc3324d56273540952614c94d989bc02e0a8626b3ed87dd899e26689a99ce16b98f589ac5aa1699941899db7e64e85be66f626301c82a1897cb662e9625b1e49f79895cb662748ba5894c1de0748039893c126060624b04b8181891c07e297624301f8086294623f2f08d8188ecb0e25962372c58965447c8ce354890a4478f6d88ade3a88a9e4188cdc6e3d7622f7909e3a098a22b0208295889ce9e7a88f6d833df62833622331b83e9887cab20b189962398039886cb520c95dc32ba9dc1885cbce32c621301c807a2945f7b8779f79883c3ba1465f7b7de9ca387783220c782c672841bb7a68fa906bc1ae06e8039882c0f603a80390e6c0760e64fa73b88f19359cfa23598fa5881cbc61576203040824987fc9c20a961fb3b982a587dcb4e25161f32a48ab222f61ef21481be26561eb0cc93ed879cbf67159d860eb61e30ce92b5877c2f60af8319876ce6218c5fdb0bd9fd97abc2ee1be8ee27ab61d72e0a1d334d8f5d873c2f62d649ff25f89fd872c9ae871c8ce25b60030b1a001483c9ce233883a48361c3070831d7abc5321d69eae7196153397a15186fc2b20ab93f186ece5e396950986dc78a86cc1c20c860db8368ea186bc4ba73284a586ac7923e85e9f2e39e9d869cee23458f1d719c2ba719612f84b8309719c75a71961a32daa155867cefe3eb619b73c9005426d09a172615737aa155865c25a0b461932f48e49571e192571877a1d995d5571d5c61da963d864e18e1d78776572618f1db87561dc95ed22acad622a618b0728249861dea23a853d33de9e0e2e948ab2b28ae64f4488b22a888a2ae61833158c522ae617f2d88a355acc9ce44153d74f58ada5ac6133305a13185ec36a40ed03a1c2612784982e585dce620a9c2a62e9439b30a849e0e66173071831585bcba22e787b185ac2b27195fa31fe8a312e5cede7e88b95478ce9e450ddde2e94477124847542cd0b2488508f77b9e0a423509f42791e1426d14242661673f99045172c6fa1726163718a15f7a89ded856de0a77b615747c9ec579ace6279a9215854dfa277b614f25684590a9d20a458429f0a9801a0a7614b8278971851cde63a7614331683e97eec18a7ee613f3558f7984ecd5636b613704e803984ccc123d55d4f3399d4d84bd02e25c612b1fc8b59849c0ca22e608f37aa08d848cca63b1611f37d9ec1818c766818611b0ed8439845cc9e32a8be5844c3ba10d610f3368be5842c3b61105ec33b89ec1841c512) (ReplayFast.packedGroup 6 0x2e68b9e54194f65428f0a35497768ce977d575d29a1f88451574d7465ae83fe5cb55cf4a687d21144703114929a0c1818e0fba2ee1c08c5a57380aa43583e5573d7465c2840a5ae530b5d1818e4c295ce54086864d555cf5d186b61a29335571cfc21f8530b4a6830611490d71df87d1114d29a1149309311c04e0468bb3134837123dcbd60f580391eec06202a81060f981667be474b31683e5114c4525d344e713995f11c2c76a59b47035d1970a0fc972d1b1cc5a132c0aa0f943a733384590c1cb9e2e883061c387ae13283a65d544cb2e88b9e0c1870e1eb94961d297550e9cba21d283a61de876657943a72e78ba257c87625a74367505833256943070e983660e997562e78ba21d287ba2ec8305124cc660f743a75d384ca1ed849206383ee15b88f65b883a65d1a32e5df87025db84165ae80aa0f686c65cd848a36497751c0e32e5df818e0e984ca5b888f61ed84920fb856e31683de0f880aa5ae86c68c5811a01082021c2815240290d51b1cbae41c90d21c086c61b2975618f973d23dc4ca06396e25d1972e100976e23d84e2131977e8c7973523dd5d68cb977d132c7b6124818e15b818a5d3974623d972e0ff96ba311811604e97368cb870a5df90ca33484ca85344930638b9a2e784925d38d865b895c65df88f65cb97460ff96ba311813a5cd84ca57355cb02d83d923dc3ee2e68b9e5b888f602d9d1e5cd83da319977e1f4863e5cf86ca5469492357952d571d5c60d9818e57288f604e972e31196ba0ff9745572d7565cd86c61eed5ca1d2c74a1ee55cb2e78ba20c195e61de969d571c4925b847bb2e78ba21ee964a1d495c91eecb9e2e887361ce95d1124d5c612495de57a87ba1f4830557ad5c63c18b9e5f387d23f255df5d584ce5cd449357195de124a3225cb84da5d555df57194aa1f494962e8833e4fa55c75719745575cb9a2e795cf5288d5252d55c706383a62e68aa62e78aaa5d395ce17685f25cf97863c2977685b95c61979cc25df55cf2e68ba25bb82da4d29322065932d571d74e122973613586ca52443a75c297460fc840a0fba2ee5cb83a65ae445702a83d90e9c0aa07ccc5a0f8418f8c483a607c818e053856e0dd84a611596e2046970a8be9042402804e0818151115c8f604e8c4610d43a706381f20e9814e12983765cd974e50b86ca8c143a7063856e0e9a3120dd970a5d5a2fa13f84f214090365b8972e115977d463dcf28be445746384552c8cb222a185da1779e41570c72a1f443a71ca81f21f483a50ecc85e27d43a707c930a1ee83b207c818e053856e12997565c283a6761a2f91eed74e1ee9745124d77e124975556fdcba10f55bb1b39fc94c2d30a55083324cf530b2e893f927ed40e0d392c51d6c3360cf92f5137c7521d1873a57544d386681510ecc37650c8ba20dd93e20dd833e51143ab1dd875e57943072e78ba259195ce1da964d07cc1f25c28376179a30107cc306063870e15ba2fa410900a40d895a463804e5cd84d207c811e05443070ea856e063a2fa40d900e46383621c383b2137977e0e997561d6972e0c196e223dc4f68bd430704680920808306066475b025a3310e9cb9e2e887ae1ea84f218383a65cb44df2e78ba2137975614087ad137c3b20328b9e137850613e96e25cb811a024820206683a61dd8742139c75a5a744df56ea31e8c8843d0eccb9a2e78ba212f87ae5d5a18e124977e33c8d8e8c88c3e0ec972d124c4be13984de5b8a2f65cb43ab063804e15ba2fa410900a0ea930a40d918e2e68aa22a98aaa2a196ba5cd849205788ee23d88fa5d99cb222689fa07f8151124c116001811a5b88c4612f850613d84925df530b3408362053844a12b4bb31d8876657c462331983e1123c6d6184835d0eac18e123811e112856e8be90424029036256918e013870e134815207cc11e256918e2e68ba207f82065b881f212f845a2ec8cd25df85125cb974618883a9123d7761239735134d7361349755063c18e4a6c71a1c39299134cb9e2e884d21eb529b2e78fca5e2474b2e78ba21d3874a1cc95ed0ecc0960ec4c472e68ba22eac0a207e46bb07f8181178c0b614281f9115c09a138a3310d9cb9e2e887ad063c18e8c9a31a15b8b9a2e896ca5d3975611584aa5cd836640d918e25684d28cb977e2eb96e204981fa02d808e5cb84ca8cc44d3134977e14385165cb8baa5b844d312f8cd22eb845a5b8800614284938cc972d115c18e5d596ca8c9a31a15b84925dd8c020da9036463845612f84fe13c85025b8972e5df809a8cc44575d3845204b975615b9776300836a40f90b65d38aa62aa847285b8bc22f68bde18397461ae86be3a382da0b896ee85e96ba3c18f0a5e18e3e1789ed602a865d114c7c65d1418f114a32615b96ca5d384925dd8c020da903640f918e42d8456063972e0e986225d143a712f83aa0e98c46026977e14196e1063d74e15b84925dd8c020da9036463903e42d845604b8b9a2e78ba213e84f65df96e2134818e0ed929a))) (q (q (ReplayFast.packedGroup 6 0x1298d027d0605f3228e99400d14a81740df0549002037636f3218a1175cc7ee75c56531a9868e59460977d8a36d400d0023fc4ea74529f5a3a9a09621c63a73a1879a3eb63a30ed84358e7c28244d639b39786823a763973048cb18e4c376243638f2339cf18e2cde63c663738dc80398e1ce823eb638338d8e1678c637f3f48fa18dece3234b8f618ddcc862738dad8dcd19e0f080ea06f8852031502f26c81960c2902e7be636f3d78f5a3849c6d2c7c8ce4488b1e29b9d998dac07686652072ef92058d9dbba16c99e964ed93a6759b661639949431d0c67b063032efa3016fbe18232c560f2f587ee2f787f2583588b6fb988a23e9bd97b6caca7b641eb04980a207a60a3198865239f8565441c08682848270b682e244148232098822741806e30684458d8e27a208635f3968ee61da9f518d6c47e2f08bce32d635701f83958d4c8ae330618b27ba1898d3c102110634b13f9cc98d1c37618262978a585f98d0c262159633f3a28e7e71b6187396a032322a1858cec3da0f780be31b63332b982ae0b9632f051847d8c9c0ea844490f03a83c210d49072418b0224363230dd84a58c7dac21619a9d5b8d6e247f631b0dd84b98c5c7e21f487863f05fc72259fc576bcc128c09dad338cc263388d398c4cc2a0e563073398d398c0cbce34e5c4b3c29c498beca8e2a486598bdc0da0b962f30288105592cede59262ef19486620b08565191c6461908ab98b9ce863ea564b5929ffd8b2ca862d6628b2f18bda34e62371e187d1878c8ce26b8d5e8898f79871c84a23061a706f824982ec1b282e619f0f18441866cc320e5619721489a1863cb9a21096c9078c1e200e61271fd8a2a849567f59f91ed857c7660a9614f18f843983fc38612e60cb1daa03582ac37684660931e481c60c7607f3b782a54afc8424af602f397a0c9808c9ca1fea0222e9602b1e387d17fccc323905fdf26689a22108a057f2cc227e8e2d28678d3959fde0a7ff55ef37b8a354b0c73235687ca36b91ae43a47431d0873659f44df13792c257b5f471bf8dea3c65f333569efa3fa8da97becd5a871514f7cc8ea1344cdea3458f15342cd12342914d7adc7ee2868ab97a5cb6679f5e83059817200e49fb1d689f9781ca9a28785661975d876b887c66c047bf1ef87c61f09ae51efdac61ef9ac14b0c7364b05d632b29eb5757d2127aa86e173cca0a2db9115730d27600e5cb349680393a6ce9a2998ea5441c9ce3219105729c60a17d8dc615a59cb27399c96e2c1ca67ec9ee80a59e73968ee63549e95672cb6e1fe99c907dceee3e88d662a381f5672cae67a18c8647391da7238cc628c82d621e57ff1ce872e54255e30b287960c853672db9fa14b0c72e1ce95e14aec3420d292f50cdd2ba0cd833e4b052bb4d9834e4ae57cf72b9acd5e2cb7686956b32b196b15e1cae683f577f2b49e815ddcad67f751072b191050eac7460ea47db1c387d95dbc40e8b957673989ca55d7c2be0c553d716ba2f136fc8aa4f540ff2ba80fd284cae67d142572848255283ca0e36f529b2d892991b7cc2e1b7574f3b79e055d1c0a686548e7239a2c9061c12e061573f0b2a0910dbcace81f43530d4836d455c05245557373728bda2f48d823738fad5cbcee61cea0315c2cd5288d8f755bbde7e276916e5b8d1ae36c56cb2859d5d5aec9b620e89655a7cb5a04fa02d47cce5a47c9dd502bc0ae22188595a3cee68aa56731bda1a559bce223d5564f2f58bca32d513737d913628d564b484913a3c4511f26c911d591c70e1f856373ee96331e387dd58bc47e1295627899995a15d9905583cd7e26855ff2d58f5d57ecb668a255f74a0833248a55f31c587e157ac47212a55e72bb8a51577c2ca19855d70dd8445574caf283e55cf57395d267985826ed55d315d857267e55cf6729b7a1669b894c2c37617e52bf06c88e62654cdf8b48d3a3378f9d4a6cac22e94b1b2759ff10fdd7fe0fd46df292882d1b6c6de2c686d93c8cc9a82a4f173c58b063c851bf2b9a15e7d150770cc93292c8c18e2c89465410c33a4af4ffb004801607e4ecb0cca1e111dc12e11d4dfb33f8be536dc3ba0314baf8b382992cfde2e3b34b230638ba24f9833e51e48f731683dd1eec04e2ec47032e78fc91b1c42e1b146133fe9041142c32e4f944530ce95410c1d4fa547875e567427331983e5063cb3e4a68306114818e0fb8b9a2a98b9e2aa8a864c287020e18b223b385de17c82725d397465db973e10084165cb96ba02a850a19697560f986c21848c6659f9672354977d142c0aa2cf8b361df84f214283e623d87ba0524b232c8818e0fb830611495ce1df8c5a0f980aa00a850a14384f24a6974e1c0838a4c296ba5cd977e5b881222eb906e41d91be4028db612796ca08080420544db73a3856e2ce8b365dd8cfe78b8be65e18db63c28bfa37e4b2311495ce575930a3ac97865cb974606395d24a683061df974e1c08aa62a18eca5778686185973e2c885da8b196ee5d78a2a4d355df) (ReplayFast.packedGroup 6 0x2d5973d776c3763c88439756c4b217984ad749c0c20f85b8f3979ef9431cee214c86fa43159ff25b9161673ddda77b59433048ec541ec16e05f80393f7c2ca0c64e031d9a49d199e41e3a1a2fe19943573f7835537ece6e3ea45173e4851636149fb2868a1e2d08b4637e475b3018a2a75b9d2638043e775683e602f8ab9150c5be150445327e875a11492e127ec9fa4fe5057673905641e85b61609941673db8e67399fe16599c1673c58616e99cd6e3d8f663f858a641507b415993e1649965415c5be16c858e6e3461316f8c060dc8a2a40f90220a2445b011861203943af415907a0eb800611665930b2a41e2d58325963c79289a658b458a587782a061705c2f60c553c307995e14d8c1b60c5504341085a61639b81410d95e15d99450a1c2520a143370cd936241093c160ed83a21a9c15960c8e22686577005a575821c9b2821657f09782fd95ecb622d9956d95dc13a94251371be9135184c6120d451432b591418f5cdea397a3d5869c9ee8696573414839630788bd90ecdea90e656f04e847d95acdea8f56567111843a8c4c0aa0fa438f8c484b20e35ddf2b58c8679f9dde3a5656348091724a6640b9028395957c06a956cc1e0e565572888a160a865536d48d9a6d0654f354896d8d5c5f28d5654b95299ce6e3859a6df654b95299fe15d9bb9952c57216099e968dc66e0e8853268d496f4489e0a25b4e9f2b986b23a744eb0e884e9951ce4e5798e41950c0aa109811163ed8fa16599e9838cc6e838653f1eda3c659651e727991e594ed9826ff85a66826537097829594cca162878e4d94bc1c20c9824271d82c67a05eeb397868a7ba641f3a18fad25bc97225b8a722055a5b1dc83a2696632f156855e0098bd20fa61a307f930e27796a185fd94a65685b663e5efb2b5a1a1592cb6a2b58e5a7ff82a65929216367a41d46ccca23259e55389ce262bb91b11d0c9b27be44df1d084dd75acac285f4ce32478ce14d9cac64d9575f0bd975d33eccfa8cb5d6718f84f27599d6a11f52975939295887c2be88756732dd967194ac3b68bb65273258ec1948c8da33f651f177a51b3718e4d945cc9621188b1944cd7226864cf350a4cd943cc3239356ef32396ed942c4b28c484a544dcb6a2b09135941cc963b465033b78f1d158ca22287856193fcd769335f0b27c9f0993ec84e265515f1a1915d865c8d686564f73c88445594caee79151533788df245455ef2b595ed4e7d6524e786764ea64f31ab97414afc9ee4af64ef27b824193acb6a7b164e7237814984aca1a84a481b2069e55938cb6a3c764df1aba05d4c3c9da278930d936cc6236064d73218da1934c95625388d628064cf072a4cb27aa4c72358999930cd363d8608b37ba02d57bcb6257b4a4b2538952292a08992fd12e3c764bb2888a1e15a63eb235a3ea2685ecb2e69ec9078ddc27678a4d075c1d607864b73a49acd92cc0d621d64af23589e683164ab3a187863ea5ebb32196ed28ddeba28d64a72138ab9821cd528219d99928e18232d61e32d9a1e1927cee67d4649b31d8da1925cc8a7d264933549539923cd3605e871a8c6648b1c6a345814c1028f659cb2e089f20408a4e2028e1222e8c9e814a115209c82667264877908a5e2ba9d05920c7f623f647f2078a5d20ccc2620c560358093721a8939d580c6a61ad960191ecc020da64771a086b24eb64737a0823991bdc66738dce27a146df02086dd91acb665bb5e732768ade2df9e71919c6821ac9335918d4fa1fe94f17dacc867da5f533969f51917cb8205e8d36900645b1c69479915e04e3478f614dac69a1ab86b24da645308e824e27b81f91d0c7521d0644f8a88dad912ca4e4d164473228dad8e9ce128e963db27ca3d97efcb7e7ef5ecf38e9ecd910ccc645b643f21c910f4439e8590ee3be473913a344643702d83e590ae42a0cf933d7bac2ba1db9ee990ccdea80b4feb3568fe990bc0720a6612f26e883a065a12d90ac33290a60db2b9868e397a0d990ac33e5505cd727a9cd5909de8212956af27689c25ab6423485a41f4528e9584bc762356a12d394c83a394639f2dca39d906c9f22028949905c6ee1f46413480917279f61472b2a145903c6f654844d73219341118c4d6118640b2f28039901ce861e6a37d900c8d627a89518ffd32a0dd93258fecc0e0dc63f7884818182fc9aa82f63a778ca3a58fcc3b63a1879a19863ef26e8dad8faca962d663e72028aea75c80ee22d63e32b78c8620e8a0a83663df47e914a8ef5e2b2dc9e298f6c17a09362a720e89b68a963d72da91e32b591e18f4cdee3a64feb36b8fea25c433f0cf832e4d4504b294904a790500329a90018f3c33e56963cb2638ab93a9cc862b7914a3a98a727a163c71a0869a1ac93998f0cade321a0318efc6a2817470b1dd87098eec6f21f24a2f2b28b6e28b63b73a29fad7b7dede1f263b338d8e162f963af77a8cb180cce5a0bb876a3b9a35e80c92124859eaa4528e96168857e1b863ab0ed843d7d0c4aa)) (q (ReplayFast.packedGroup 6 0x730669f2d58f519a6c67a1f266971cea691993e64e48a5cc32d89cc1835c2b28359ded9a4cee63548f75730c7ea007803600c802a730a2ce4a266871e79efd9a0c5321cb9b69993c34a4a0656338b82957adcaee39d9eb567ac70e8c65627899962615e858e67a655f10ca55d947ce76881cba20b29eb5861cb462ce8ab97dbcad27db5f7705d80fa09355ff2cc95fd71ecb7e78e5a5b39d8e863f35a4330ca51d652cdc63b59ce68bb803671e58276b184c268557eb3509fdd52bcb6a958a11d507d41e1e294ad58ec3464bc54af52a949f4cb83464b4549b37d9d69508c3464cb541f507878a4cb94221e2948a1e4878a52d878a58e872a9939491508c78a508870e5155423508878a52c878a4cb87921e294b62b68b6a58e878a1ca8e623b79ffa0a9921e45c998e89589c2526949e79e94a1508d0c21e2942252b878a1e494b62b5963a397878a1ca932e52482b21a38ee677b9f524858c7632190aa526a68e18e5423430963a1e287921ca94ae5088ad61a2949252d8ee6861563b1e0878a523541f1e294a94e3e2060e5537b4de994a0b897e94dec2da0b5982511ed37a11e878a515447b4de860e5158ba2070a1c286d938e2d282fa2a48ab60f98bce319847a149538f070a1c2146852a0be9f754ded41e18384be0e8963a0f6937a69087565185387322a6814dec3a212f86861a2938a4de8fbe3ee9386520938e2da8d563b78e621dc998e696937e36181c67928b520c7537b69787564de563b507872a1e4963a9a186864ca563b4de963a0ac915e42a92167fe89719a1c792521941e0e88e621ca9dee48590aa18e82b24ca66832709141850c436850844599ecb827b262db8af883a852497352194829a0946651e897299c9a4b9a187665184973494897212f81c21e2a1c286da68672894622cc8a923989dee4ca8ee6977921e2b6947645ca2562d8946e663a67925cd4565188d56818921a487912a45ca692517a2ae8d9818a51c89c28b689722c09a499a4d32a398a06248590aa452a64e0ac915e516941e1c487e23ef947e284868e31d8c8618e946a9a3c39e8d3668b3b98b662748ada0a96687517a5fe5156683779947996dcd5296d667f2708d5267f667b204946999dc75e99366731d79461993ce629939ded99bc3162d49e4999ad21a44aa0bd999cc867d466633878f59997c29e657665b0fc9ad1979ce1697966573619b5d994c97a361664f42c9e230ac85327885f8b0b28e767e260e374da0e1873ca22873664b78d9a9d991c2b24575d131e287dd2a9cb7e285a2ce3878a563b19dca1fa8c1a0208aa639c8e6a94d8be67d89d11990c3464b3663f1e087dd98ecbd23a2856619666370ce92cd98cce7a157662f1e487dd0b4c02a00d82d27ad509b37d82820db8672426662b1a19a15989caee3b4662327c8951987da1a63084c669b661b1438491779c34a4ca43df0f784923a09de50f6c3de57283da2f58012728661742a862984ac03200d82fe84a55ef0a095ed6e1c72e6e15d137448f51984c92e7f15d6f0169d6d983cb9e3f360eb01ba0e9982d2d637a92fd377c85e0424a0f073917d14dce5e377853628343930e48a5983ecaf239da0f9436d0da0d4601720ea015891c08689166075cd8565980d73e2d5a07197fc1c257865fb8008ab926fc83a26f8971805cd5e80565f73b98f7567fd9fe4a665f32b58e5a2c58b020a9441b0e8841997bd0aa7c44b973798e5a2e5572b5d0973a185972997ad74a3c29781979cef2813481720596b9978cb7e2858a56387a2ce3d4808274ea0e9977c1c27dea2124748239976ce2e59465d739b9d91974ded679065cf2df8b598facb828fa5ebf7af89a1482ce5648265cb8608cb9971c74e87865c32bc8ed196fd166723836d7e3caf27e362272d989ae88963e72048b522cc89f2770a41a097a53605aa3e67b548132d48b3227c881205d89493dfc7663578ee63df60b72e08d3682d64a3307a4a18d5cc328d563870f784928e165bb3048d39936cb7a2028945908c7a20798fae2d38b562688ab20c95df72dc8de677d601b07384fe8775edb37b86a67b65f4714c86721579b657acc712430cfbe1f8500333383553fac1923fa4a6b3b88dea1bf869a14c8e5e4008b0a7d1a15647b8a6a806500339786e27ac90024305b0f16e87c96c2db0a6c48d926c35d6373e815d083c20e08197dd2ecc11a0818c022ec563f5f8821a61146d71b584c2189963d70ccaba725a4d970ace5a7585c27314a182227882e2bb8cc141accba32d8e7641a5c1f70a9c267068d927075c2b7089c2a3679c318d9c1c68ab617f0be8315713ce5a908a0c9712dc4a71360f7017a0f61ff515b85f915a8d959bf16d99bd812c58a95259d7675857e16a99c1675d9d61649b653dbcd5e064a04a3db65b74489e0a7668a723db65b339d865996bc68e7a165ab1c387d1969c78a1f4512f44ba25d968c7821f4659f3b9875e757c5327579ded966dae21f39ac5889cd5e233a2268b7659776ea49f) (ReplayFast.packedGroup 6 0x505595b1a9828237b9959915d5a63bb8b560cc973e5055b970d192fd0d9e4563bb952a54185324d68efa15783666e1954a2d595a60cc94169ab8f82730831e87081c652c958a1d58d5a6e566af3bb83666e187de55243673bb935a6e1954a1e483656dac53219d9b699aacc1a3059e39996cb562cb8aee7728ed23139191993cf821f74d3f096a1851d4c7529368a4e05e8d3d915ceee5375b873bb9b865378eee1ed871e6e1a2aa9158f866c066270d294d5964cc6e74d561f15e9969585d61614c961d95dc33e5035b871ed996e6e1a3cf548a1ff0d293396e1cefa2d5973e157a3ce1bf8eee1ed871e87f834a95d9b864cd65772d5973e3e19b9214c933587fcefa2d5973e157a3ce3bb87b61c7a1fe53f65632f983d30f4a2ed952c7b665b65430a09351515d4621cc9455915ceee1ed871e1ef64234148c329515c0b3e58f82702641b68684e26be641386088598f3ceee8b287b61c78efa54aa3ce157950619aa1a58f3e49e3bba3ce50562ff0b281c20c962cb1bc95298aac6f652f56e334596e259c6267838866187fc66a1bda1a714c9b65754ca9a2a78659302c5021209d510dccc0a0dc5d437589d41857c85e32e610f2878a22159483301b8831286cc4e2878a1a304a10d812ccda3605ea701ca555659c93a28156bf5be82de5af59072a0a2c9582c6aa58256ab2ef8bc235f4ac72b19ea54f5d3d627589d24c653d74c589e25aa49872e68a962618b59456d15a64193d663f85aa65959d756b8df656559bf66f99d695259bf81299bd12dcd7e76f84b584be4d2281590745693d616685a2641612b3f38fca3ac8f61849c2620a6611f550903b4ae93520d392b51d6d03a0dc46130168759015c0561844bb30138bb169ec12695d564b3b79649089c22669e5f7727c9f756e3c6766e360f303ba1a548bcb6648b5e072889e05201cc0e2015d4f1229d4d07ac22a07a5d6f3019d6d836c06a95060a31408d89583d60e0b44e272de8e25206c7ea206609f2e0a455823cace8494a4b2df8a4928dcaca28d4b1f2e38b1d7ccc9b27cc608b2b9a08d781ca9e78160232b2a089580cb72847536b4da96011d4cb7a906470b1d48709179c5e601f8295201c05e2015f9b36ba2a24a65f739048fa574de16e0fa80be74d4e4f2ef8bd239c8c9a9898e4d144c5128bf5f371759d1b09b9ce5733ddb67255cc34bf9c7f0d195a5689d4d64cc83464b5440783c9b61100da2266983fa6cc43ff0ff9c7e68583ff0ff980a1019ad10ffc4020ff9819661d986730999610099a9661d986685840e6895cc30fea65972cc01600c813a7285a8b398998d69ec21a61d5a574c983465115a3b1419d1968bc58e16f85a66a78ed66b75a130b2a0a167fc1c214a59e7217885965be42a4fe93220d2940d63ecbc67e657f335da42157de2c609055e70dd9ccd451ce5e0ac91454a4d1622e94a6726b8b662998a722e9a09e766527310397f149bcb662338ede8aa481739888150b4c2d249748173548815493cc8e7cd52431fa801e00d8aee2de9e3a95884ef2de95e50b4c4ee0b4928538fd17289542d34a0927213ba6a6490928a2708ad62da8ba6459913a93a9256494870e4589e0a638928e2e7916a452801e2f8803600c8bca00a926e72ca49649383768a59ca61f487e238f8a421e48f8e0b4526f4a0927213ba6a6490928a2708ad62da8ba6459913a93a9256494870e8c552432708ad657d91622e9929a2d78b0249d92424a399e620e929249b55f778298e24a3a58e57d9249490cb9e49058e33b9a059490e58e49052932ba8b7e1fa801e00d8a524a49e39637ce5a2b58ee68575237379923562ce256827a0bd589c2ca8fc529f0aca0d94a4ce3a0a552471ce9df5490ceee84a523f0bba12d48ec79e96452373c6913a7dc52331e782ca0c8522f2b0a02113bd28248a834613b928e9a9922a4a0915e6374f7f3ee801e00d8f7e7748295457cfba98b4f7f39b8fba2e787ea2bb8a522cb8fa286a87860b44d8f589a26615f859263e44ef993926a363928257d84ee49c9226007803600c802a4929cb22e8a5fe0b2a2ae7ad818a2708d5267f929d363d22a4a0875e3988ada3b99272730a1fd13bcf6a49c8bde2f584be3578d8e457924648b8ba24a4818a13b82ca9479eb62bc924248f89b667f44ef357876612f8be200d8bd600a856a48e83ea3988f7e486907e13b923262c9a3a14c86ca48d870e69558b36ad86166b644ef2f7803212f847e13b98e269e52932f7803212f847e2f880362f5802a8ab856a48e83ea62c929269e9a12638c6166a252931319a2d48bd5f648b515f3da8bd62f784be363927245798de57d9291637c332492515f3578766637915e0ac9259637cba200780360b287827ad9bce0a682da65b515f4968e623df921642a915e4a08e623df921e45c87663b987ea1fb8ada730a2be0a9924e49b89a62bc8cae22c58b363798e218598b166fe54a9aa99be67566ab95285a267566a799392699a8cfba37e5cc34a08b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x102d8221029ae12dbc7ee1fc89920b44ac72db8ac59adcb7e3bc8e123d6638f2e3a38d8c7e31e9ad99158c7e31e9ade6b6167857a6a866b7646857264465cf285a5cd9acd34e502833256466a39a894190a8c02600482a19a8c3324d766832769141996c1ce728664f8d982d27de580727387fa24157e75f982d60b698055f9d7e60b8990d98ecfbe1f7662f0508315970cad62e9653b08a8315768cb7e29742ff09b82fd642ccda76855fb2789141410d04257e9909934e2ba2d664c339d86611dec77a524626f005a26d92fc57e5c3649f0198295915e5362d6639f843a39d908e53a8f7e3de16a85ae64263df65785be67b5b176c59ac58efc7661da93e96c5db1615f9aa58e7df362d6633356894fe52a940e7e2944580fcbbe80f62733078cb51f6cfba1f6a125884ce6e97061f33a182ca198a6021448321874cb562cca1d1755cbd275561a769592c985dcb829305d1f87782ca0c89a1298e9d1d3e8ce6e3e8612739b82de3e8611b2dea06b2bb9e39810c9f234d894d7fccd362e0a4d166adad210299a97d1d42650b942a6e3944d08fcb522cc817627a81c6252806e08f5f1b071824577fc9d27c651e33968ad64788b064a850fb1d1a175346cbfe70990fa3465a0b19aa681585c57615f9a09581d6165815cdb0a7a12617e53b35869cda1aa867a4ec569f5a78325664ddfe6649aba15d99b5664c5aa15f999177fdade66585926a75d7b7b59dc14c1cf223b143370cd92e20d2832e4c15c272ff80521ff561b58693727369375586d61a584868e58a561b19f9cda5865c0b27093496f4c9d24d45bcf4cb8d5a4d25bcb54d95720d29345381ce063745b9b2e089516e1caee20b53db2de9ec936fcaee2ae48ab36f88aa2b08ace4f65b7f13d8239697e22a0a741bb3be8efe78c81b9675cace8e748932248af565cd15a8d099bd60fc01281a563705e895158cc9ea26455fb67b857a674512f274912e5e251e71579b9146ce3569084f7f0f186610d9c01681042df0b783664ce45cb37aa3de93a43673be91b215783663df85ca0b793524cd85326e393563ee9abd46cc2de4d485ca1e18f7e0d98b4e99391b1474c9da52b51b32daa6a24d58ad693a920245c8ba679f89a627093428319349425e4be2e94f7f0b79331172c2de6e1933d0f4e42a4fe42df0b783666e183d254386fa3bb871e3be8b5665b973e7d194e90f4c2de3be83d25488f7e15785c9206c67286945cb53f867220643d30f48fba172833298b93f53dfc3d21e18edb3ee87dd37ec3324fc45cb0f482de3ee85ca0d98eda1be8ada8e783324748aee3df8b6a4258dd63c6920245c9e7e2e9a2562708dfa4ff940650091b220291e537ecfba39b8b9e1e4a65a37e51d33be8b56529940a5cf879215794fa14c9dfd425cfba39b9dc9390dc2632e46170d192dd172d6360f442df0f49b865308fba58c94d687a8b9e0f49b865308fba39b9256172879237ea65a0a78efa3bf8eee2d5973e522925652f855e52e86861d5942665c9b9a3c882de1858ec660f9a5e393a311172c3d26e194c23ee9d7a4fb87926f59d7a4fb94be172948a1d5a49e52e45cb75e93ee6e194c22d5a1c268943d317294d63be85ca0f4952256886a6927855e53f881b14c9a9d0f4d09617283663be8eee568940e54886a67ab86fa53f83d23909ff230b8c16308881a1d894aa846944632286a637a940e2d38b2e3a691ce44e8d1251e9572255817a412c32a4bd481b1e1881a6f19bca3649bcd206e59a70243d34749096172836654895a25039eae53f87863a186a63be83d209d95227ab94fe1be86a637a9bd21d894aa206a52a511481b1a98dea8efa43a477957240a8a4e8cc80da55743d30d995225689eae53f87863a186fa37a8efa3bb8b2e4128a5e2ba955e3218e9a473913a34495722069bd21d883d252a51d3172836654895a21be8ae63b6a39e56450971729b8655047530a0953d172c3666e18b56172954654394c26e394ea5cf996d172c5ca87aa49e17283324fb85ca53694ba1a38e5e0d999d63b687926df8dd69059189172d9d62b683663be8eee2d58b4e2cb85ca1a983460cc875242587926df831a8778e4230b8c163088a92412829688491d2255a1f237aa272539951639795f989cdb8e93a94f253b91fa2748ea5425d3f26e393f51d4c36637a8b6a3bf8eee2d58b4e5cf93f64b1a4ea48091fa45c914a2e98e9a2698c8689593fe1d49401172cb5617286724259501172c5ca2d590975cf92a5172c36654986fa6758b6a3be8eee2d58eda2cb95020cc94121e49b7e375831a2a4904a09d85ca42591fa3c65b7f2d58b2e0c6a1de2a4a229675c3663be8eee0a78e46915855e9aca6b6540a27267586726df66b737a86a66569b7e53e853254766b33be855e3bb8e460d98eda52f94da53494ba397868e379918a6ff9b7e3e186c26f464572d5a4560cc973e4fb64570d98b5691583325cf93f5915cada2d58eda1bea39e0cc973e50243673bb935a91583659abc332) (ReplayFast.packedGroup 6 0x7be647f0a48b7a91f45131448661922dcda922639b1a09cbe8e64feb2718c863fa670b44a9d997eec9ba20ea0267ee89659c1c8d6929a0659c0e3f287c580338a98014ddc7b64dd5667674966587cc79e87c604305ea0414ecc7b64ec4b972b28b959bfc5d278d5c2723e9c25381ce6a38162ff1e5a2fd54fc30654f661301ea61168bc56e68b51472b9914562ccad262c63eb2e6a3e97b6c2827b64a6b1cb8a699bedd7223063f704ca3f517bddc217b8a4d9bdc03a074917d9bcc7a206e65d39aa8cb1929cb9a3a2a4a58fbde563eb4d671fb87f29b541f71e881f506ec1ba3595eb707087a20c78b3297756571a5965573accfe9488b2a73a9e41475c2d22e69eb5471ca1647191d5797e0ee89951a7356a3ed2c5cda280291a62c59e5d357caee38ba5d1064cd5e064666b7949ba9763ce2e763a6aa47a626739d8aee2859d9689962df357a66a8b765c73578a6697166ef26582d1811cd168115f2b2bb8e1e7ca66eb39d9dcd58bcd2658b651727ca5157c9ca4e32e41af0b481ad7c8df2217e49cb2729f259b2d7428ce9a159b0c74e5d9866a7d966b3749865d815c4f210d5c8b1e5865a198854a0f38a0d705c23a72280f6882a002705530b1c6930978fcb8278f480f8ca894e254880e8155f237c885f5749caba31b9d257fbdfee36c59cf673a6999a3c72e9a64fdf1e58fdd369cc8e369665b0f184398cacd328ca5efb1969efa111663b8828435577ce861e795dd98bc7a2932a1de0b4a659932c7a25fc81e62ad83217e5cf423f45e4f3a1879e3eacfaa7e58fad69bd8c27939a6d906e41a63064ab1e88525909cd8a68ea62d064c19213a493724689362d6641712aa36a12c53a34e8866a4eb62c3222a0e178ccbd28b05bab35d82d278c46276d99a3e1899ba98b2d93678d9abd8b0cbda3605f0734d9f05892c1c6932623b004837a03da141886ce6e38a8e0e78c8fae14a83be7955cd70719cd5878cc8e36b615b0718321839cebe83850db26e90d9824cd5a5ae605b2748dad811c9d236a60173458da5077e0e6077803926fcd5a06489bd801c3a27c4a4957e5ceee3f45e5b2e38e5e1a38c8626e9e8620e91ca4a7912288e4b1f26c8b1e47b57eb2b980d28014feb20e8fe9566c8e233f4e7f39f8659565cc8a7c5547789284a9502ddf2818530701a84a549dce6e8b08cdd22ac3768c9a4250c1d51e22a8306566a6b2963959e8b2a0927ac94d10c1d5924d38ada54788aa0c1956e9ac927653ea25651d9162856959d49de6b2564934e2b6951e22a9276502959549dd5922b692764c1959756787820b295920c1956e2748d16895926e458916e5609e0a46ba36681894a607983262d497ea36a53071e082ca96c854e39d8fba86aa4aa2d58efe4c1540b3eea63925acb2a2d38f5922ad51e564896a22a830655b959a565a2564589e0a7e5a016567940a3b98e5a77ba036818a05a81194fa1ca94a65608d4279682ca8865f97963a6b17bec54a882496b547934e25a959222a8332502830655b8f063f08792905912d796c30655ba36697f95825298766878496b564934e547959625a94d21be86a637a9b8e7be9f969ac94fa3959e5a56753070b286624c1832596bcd9a6bc5e5b0b29e590c1c8ee0c19591852cc8a1ad8e01824d34e99d94f9805d59e8329595425cb6a3b886fa425430755b830654756af2b58b6a3b886f61f290e243990ee44e914a45c8f1e3a88d9e2e943074d3a6b29b096ae53e830649da58e1e4959a2da9476565868e39783464bca25a805914227689c25569582204a091805d276321a6ca55654771e487da51d56af9baa6b20c19e9256692760b2963a896973e86da2ae8d98812529818a56096ae5568d5a20ea14a8ad563b4bc83464d343074d3963a0c1a6c29ac82ca5678ee649d878286da2ae8d99f7a0c694a606295822048766270a01655643072b6a6b25678ee653e8306398834a99d953e53483464bca5ae5659eb25668b6a0a9947626989c205e9f1a56065af77b921642a914a0ac8e621a391be96ba49618e8c76556a68e51066eb54fa6e70d2934d25ad64651d43570d589699b8cb2e2d389499b7c01611f66db0bd823e00e440b102998583fc17e83f66d726882d125bc9c225b66d3349846a12c66cf39b8fad7cfc16a7cf66cb7dd9f799b1c92e12e66c30d2953d9a4cb06816663b1e4a125886c1e68869fdd8b2c78298e5e0f7839e7d757c76a0bb8ee67575307319851278b9305757c6fa757510f26e86b644390d98aac70e57a524f1daa691436cae2036924d201d0da2015ba759994c1674c6fe8b256678aa94dd1d4c7524cf56137788f554ddd3764e953730928062091536f4dc869619a936d4dcd61219c9371582c5966a753774da86961a493754e9d36a4e9960a59959473979141585d6166e099d216a9ba5587d94615c961d651db9216799459afde36908561758599ee1649bfd572d5ca11582399aee58e8ba643710a8c5a90d440b66e840a1b19ae20fc9a31608d9ba)) (q (ReplayFast.packedGroup 6 0x3b88e5e1bb933e1a3918a37584de54f8ad60318a92791a635031d33e0d192e251983ee3b88e5e1bb868e4628dd6137953e1d5926a2b5a47e9c895320d5953a07183160bd80c50d5c68e1d58e5e3b88b6a2e2a2be26d883a458914245190a242e91223208b122c39f921b9844e0d567231bb9dc298dd12e6f2647f1a38b6a2b5839e7e490a642b90a244e91724728f1e2e98d9e28464733e48321031de160c5a20a2cca4729c880c58dfce8e91fa6363a3862e8df81c240e66373a3862e8df81c29b5637f1e8831e0c88b562ada37d445ca0a2dc911595de576550647f18b996d47ee6364f9481323d9a1518bc70e520947e4ca870e51e8b6a2b6946249486ee44b946e18b93e69ec92ce896a47e3e9920247e91724529e7e718946a51788125cf647f3758de691f83059ecc70e9ebc34651e462f1c3862d9d3de7a4d262df0719cd62ac8321391ca2639161932efa191885cdee54f60d7621a0d66d660ab82a933219a9335851c2762958751835c8fa6cb60ab19f869652e5fff3b78ee654a4e470a78e46656436f44c836d7cbcc4e9c444df3798b7285186563e943ab13783a960cdf5a436567b323932547cd33e47c95454f3cc8a80c52372dc93cd3decf763de8ede3b98e6259e51f35438ae65538ede9d3953e8588b7247c923660c94ea1ad8c7647b9432782a0aa1d39ffd7b4cc8653b589b37a9add09cc27200e44a325184a225258972b79ed1493c2ee493568347b8f15597d65e19c96815a1c2ee967565b2e4a0d54e7d39e59650f743d86865a1568b3239f2e436563f3b9a2dd083c20e58f470b2f0a215139d89a36798950eac3aa13996890eac70a0ea421b602821a61967ab1da877653967a72b7a665863d2be86363e32e3a3e14edd3ba17b93b5576cc5a74d43ab0ea95d99e8c7a2070a6b205c9ca17e4ce5e7e445d317486599e7dcbe9c741df0b281de0c5679b345a7499acc1c208e654f271a54d089c22660582225f75df7152a6b1491d34e49193394f3cb7655b421f08798454f2d0f658653bf4f393ca77d93bd60ccb728e251f32dc8de62b291f1133c4ce60c5d8b3369d899bbc28e74f62871699bad865cd760b4a7996a5d48a0a0932d3e5cb9e3e59a9576fc7a67285c1b09a8559703d03a76f933d60cdc1a60c886a7034dd37d88dd271b608301a83951fcc7ee1fca6ed81dc01a1565dbf0d1a11d650cc22650506b307906a23d5cb71249a6d704cc6613e9dbd41acc5a07c80c241a5a972d681423625a533bba1d546ec85e28140a702991b9693c06a8665a0f6628f5d67dd05238e9105670caee2bc9cfd3d9cb2e3d9598b2cba07563acc4e72d58b72d5831d41ac0be41a58af280a19628157ab3079d2d5afd6be5ea53d72f887f26eaa081219c9de4f544db8a5855d114cba211443f36629a526ec83f267d44cf1339c1221b982d130c4c263a44cf218886660d44c313398ae13098b5133c4da1339a0d63fd93e670857a63f593f15d85a664f58eb63a9a4e1319a95694e2866625a3f4da93761a793c536fca1636f598b694998a1039a3d9e6c50206e679751394b20e895059e4d54a9b7c34a4d66417866a6de905678f0088016044678b95782419e1ce0a77267839d395499dfcc1e74a65fb2e8a5f99dee0020c9677710e8c669594163467865d056c0760218955000c15a00081619dcc04203962e71e6a2e59b5d33e4b8834655057cb5f297c228a96f9820c7ee9b5482b2178829057c11e0575f7f028a08122bc8ae7df501f4d2834a54e428b40782899dbd16e46b8da19d6c89674162a38a8a2554c5c9e24c541570468155840c8f2758e102058415708281551ffc05275887fd73ec05223e9c2673e8161820c2320435f7f31384327df53172749315055c86223c8bf205553172769315595cc2682053a34e8867e5954b972e5934d924e49255357ff9d697fe54b8746539675b543954e1d794e99d4e7529d694921cb948d9d4d50e525875653a474f9d4a76e1cc874e54b676f524873a52d583b60e9c2d9d6c7321cf94e5528e75a3548d56528676b4d4a6765354cf733da56d4c7c9ce4c767671d894b52e5d3564d78b964d6676344e8fa5135c4d64d5675f5048c864ff675b52d8d5a5635d4b3398cfa752847d9d5ddb62d66753525950e1d9954d9d3d546379953d9d2cb7694067474c08d564b467434cb8d564d75d4733e9d455a5d5a6345957148dce5a3b79235493cee68e3921249356935a4969637996999cfcede675673b098a261149e22e88a82c296c4273119852609c85199cdc59616b86318fdca168fd64db235a4d99ccc25a88a62df1d9a2dd9cbced688b66b73ef95f1801c68a80151e79ad91e59cac9822ae67278779ce53dfce8a3df67232a29e41863d19e86363a738ca3a55a7cba25a7648b0dd871a922671f39786823a85ea3396a13e7a8a4959c6d30a10e852e0e786299c5c39e10e560f0b481c658366ab9aa8cb5113ceea11386e525bcd5225b67132228cb19c3c55a6825efb0b29e16) (ReplayFast.packedGroup 6 0x1ca947e1a3a5990cbc70e1e997fe6c640c70228fc2031832e74494650cbc70e0d192e1031c08a3f09d121c894ea1c380c6040a052862954e54d926e54e40c73b88b6a5ff954e6a29531022c08a569808a548861a031808a4d442e338aa121031cee21b9808a0cb87b603186ee15b872240e82e251186aa87c94fe1cb82b29a390de43890e64289c8e44e905a409967255c817a0da95922dc9e2a3c78de237c8d0610694aa98b838610b441b3408ace0ac927e49e83a218e8e663f99046107955e27c894e1fd8a320b58542106441f32380da107442f1e881c266798c62ec986d0dae5da17b82765578ae28bd42e340e927e49e92820c08e6e1bb856e0fb837620884e2564836a52a87ea19f82e253f879e5779efa10b980d1facb723b89ae21f29ac666590e23e4913a6b69e2a3c78d4a3538de237ca16691e44e34a08e6e2e78a1638b8aee7739eb676498023b3955e31d8c9a79584e21e782ca98087ea79744e352a86ee53f867e1f29ac643a8f9274d91ae6b69a1646984e256181c662f48231cb87328cc46e702280c6568461f1cb87324e4408b022861b952832d022c32e1ed808a1c845d36f49345022c32e40e832e87f832e9b78bfa2c38e6e0cb834a48a861a1e795de0b29e1a980a1f27de83c281e85d2771a4260dd817203d808a175a5d635784ae093892a208461b0cb8bfa0d2932e2c38e6e1bb93361cc8b6a186932619e83a29a690de43890ee428913a45c9f1259c8ba679f9346270a74e4d0461b0dd861a2b08ad24d3934238b9d91186cee22da8b8a44b934605ea0524d09e7e458916645a917a42e913a43c8f1e1f28d0212b844a1b986da2c4861e18690167a7883673593492fec32e87f832e2c3a6de39b97f20b486ee0d2a5fe98ba7a24d2933603d80fa270872e4c993428ad9e129a64b0f0cb80c623dc34a4d544071c3a2e90cbc32e1c3a2ea2c3832f65b84060cba1f1204ca162bb9d25101c40655045eb3e4831d139cb322a4a5dd101d96e543933e1c88406451832e5528ada39b86ee2da8ee220494ea54f94321a1912e54d88f6525a7520e88ca654c8af28848ece17a84e523dce6e5fc88f654e8e0e2708ece4a68af245a983254c44e713983462e9862b4b889c279e9539139cada44b95361a182b249992623b88b6a458916645a90a2723913a409862a18e8fa63c7834636e8e662fe8d064b891523f9817a27c900a411a08e0008a3213985423e498526158d9a6164ca70369e7e323841e418917923dcb6a5fc87a254e89c24a68346459916a4b8913a7d6817a3c790da34095327c289f26ea8f663eb481338b8aee3b3440754384064cf462f2708d5a7e644071c891460cb954a3b88ada39b86ee10194ea50c912e1a1953618b94960e8881118bcb6a2b697f254e89c20d18ba64b8916645a81c205e913a7d68f1e4368d0254c89f257d894d101c40623d94ea5259432173c6867d544072da8ada39b86ee5fc94ea50c953a0ac912e1a189c254d8ba697685ee45a827654c90268bd432f0cb84061e18eda18b440765b8ca60cb84063a1879e81e85ce4ab9efa8474ca7329996d457ce2e3bfcaee47a4ca7101832e4cf8e8681e85ce1e783464b8926a7be47eb383a04d101d96e0cb8e861e782ca81e85d2175854e3299dba3bf91469ba8f221fa84064aa51470319545329c32e81e854e577879e0b28f7e3a18b9e3f48cae3298ebe8819e563c8a072358a0e22d2973d113d3220d192c50cbc32e113870e51e444f0cb95410dac44e98b432f0cb836a8ba4c839ab93590dac36a2c3d15e18b487b0cc8ba627693fd0dac7220cbc3ee03186ee15b870e0dd832e552950e4989266551933e53a8b6a3b88e6e2b683320ac93fa5fc953a44b89c254d8ba6458916645a913a7d68fa63c78dd62fe8d06764953220e860254f8a0a3789e9e3998bba40d8ffe0daa6d607f817a000984d180caee73ba119113c0f69e8432f1c380c61bb954a54395464cfa7522da8ada0d192e20cb8dd63e9920245c912e54da05279f95310cbd33e0d192e239b832e54f83324fe8ada3b88b6a0dd9d9254c9e7e44b9162459953642e9c8e44e817a3c78d0212b844a1b986da0ba852e18082768a38a3285087f603d894e0a6823209683150cbc3324fe8ada2da8e2e2bb9d923b3953231d9e7e44b89da45a95367d6a11a1fd887a21c80d220d883a4b89cd654e40c73a3862e1138b0e031a37e52a935254886b21cc832e503879e3f49bd52c3c44e031a4763a3862e3f49ae1113ce8e18b9542031c0c69b78e8e031862e55240c73a3862e65b8e8e18ba37e031834a4ce932e2c3844e4cd4b0f1a08e5e1cc96ad137ca4e4d040c73a3862e0f48e8e18ba37e03194ea113cfd296540c74cf950e5258ad61d5868e03194320e89f920d5d0a2472a495031c6ee3979466543933e1a384de54f82b2525875618383464b88ee249a8b6a2b5837603182760a4828e7de83560b183128509e8209180ca26982e67998ba50d5d26a785a47e98e40c7))) (q (q (ReplayFast.packedGroup 6 0x52e5e5f79787561dc952d797d4921d794b578ad4fe52a87565485e1356995221be94d5780c7921135dd756a95a653f94aa42c9351773d40e56994fe54894d67ab95a176ccb522cc894a1278945478d3564d785d29d091e176ac3322749401763e1ea4cc5d3703e823a09389ee3fe5d234d0a7426155d1335594a973bc92a9b1476f4c993364c8876e4cb5ceb55f8d1656d53074c1a5094f7dcc24f75b974d583464be4777396a0890aec2ba1dd9e6a78050b3991877242c9ff96d3db964d653db53f940e7ba94a94bbc9c227892ed412cc8a6d3444f1138ecb3b2904a4d4444f113940d1dbc76e7bd48132dd8f111fcce7620486610e4c60a0e485fd07ac1ea08d87f27a04bcb0b481ca2f24393176839149acbc22f3926903fc9ee21080fe86350e78a29205431d3da43145272bb8525203c80a29390e627c8e0a2035ccf12e84b20e29db172dc78e4ed5ca73758f0a9268ecd4f5cd566154bcb2f293d5705c18a99f5c0f01a806618251474519bbd4efd3be2149f4d2f5cbd62f78d7e2db5bd735593d1208c8225d95a3f17ba0fd673c1b6092599f1c78fd26c0593f2858e1e8b3889e3b3585b3ab9f8551dd47612e585779f89da323a44d614c1c699b58334a69c9275a582301aa409603cd926ce57eb2f095e95abcbd280f9205595ccfa2d655f739c9fad579dc7615953db3759dc94efca164f653b73eea1254a4cb827358a967b2496f25b92914e7c4e60c1539383984454e2c7821c987d14e0c5ee8c6537f72da61d39fc54e39f44e71e2a1b6139a1c14abc3be13ea3ed4aacbe649ade569078cf233684a9494c9b296d506b10a90693e5c5023e552470fb9a3d481c5ee8a551f317b9ca50bcc7f288742570bc8255475c68e7e450f71aa90f546fe53e4e7486707f8865462c1fe7035153166993d451c7ce6b050ef17ba34543ac5ee8c850e72bca515437ce6a9e1508b17b9ecd418c5ee7a3505b17b9089181c5ee18145ff17b85fd182c5ee18245fb17b85f917dc5ee17d472717b87251c7c5ee1c750472509655381cef2381500b17b9d213decbc273a4f1f85ba5913b6c5ee5794e6717ba09d022c08a8c54e4f17b9f21175c5d68e74df31dfa529353e10e73341931dc8191352caee7634d1b27797e9329c7829934bfb23e8d192ecce4e48141cf07982d2073407317b838618280721294b131fc93727de4b0f1dc9ea12b8c9e263748237b884e91fac17a2de9d4a12947b73558f791c8c5ee1f4471b96885ef02285ee916471323589ea87b9eca0bea6d91c3cac22b6934d1b9cc869a0463b1a0a79d17bc08a1c69de602287121c69465150d3f60cc933914ec33250644e39909329102c40a1329821101c76652340c74d783464c040b71d787664e4408b02d95a602280b603195a9095c53a09540c7031840665b441f782a0ca4a940c702d952210180b60228fca1c895421ce93521bba11e031a5fe53f974e19f9f65031c73a4a086ee52aa0623559212488913a43ca79a1f2957219f86aa05e94fe51182ca6d78d8690980c5101c70e02d9479031c1c62359c1502dc0b69e480b61c3948102dc0b6107a1fe54340b7031854239d84e23b7808a1bb80b61ed873a3f2834e0d2a6ea4ad934e2b0912e4d18406818a6963dd932e9339349101cb6a484921e44e91727759e7e3759daa4d040b702d840665b423f4d1932e4d09e6e4d240b7031854239d84e21bb82ca18e870e1e09e1e7868322771866206280b617b83062b0912e4ca925251b834646092ce08fa67e51c461b18692d118ec0c61508e761388b6a02286ee3f2933e0d192e297f94968189212487913a45c9dd679f8dd676a953117bd1d63574543031808a3f0854287f863a543454313885ee1bb8ede1ce834a2da93563968ad6663912e15045ef0228fc203185ee18ec70e98fa2e918acfc298f461b07992ed17bd33e1c8808a1388ede0318b6a1bb8ada44b91f265b834655195364b88e5a17ba5fe54c874e66344e3022832e02284e255340c7031a1fe031808a0cb834a1ed87224cd873a1bb8b6a0d38ee20d28e6277b99ce663921244e96721ed92b66f293268149341185c34a4cd45431ed86ee4d593426f285ee491432f0d2935d031c0c6107832d0dac6164ce432f54380c7031836a150832e101447b37e93350cbc70e0cb8ee22da8e6277b875e663921e45c946a4ca8ada0d18ba64b389c211ea01e51c45431c3808a521436b65b808a1bb954e3b88b6a5ff94ea7fe8e62484921e663913a45c95325e2953617b953e4a689e218a40c703184060da44e31c394850dac3d2031c0c60da841f1c394610dad50e031c36a031808a107870e3b88b6a1bb94861d78e6277b998e484913a5e2870e1bb938a8e283064e085ee4df441f0318ee20228b6a1bb954e1d78e6277b998e484913a5e2808a1bb93c64ed93bd031c08a031841e0da442f1ad9f01107c41e1c3847a990441f553954650c841b32291bd031c0c60dad4ea0cbc70e51740c7031808a3f0832e51987de) (ReplayFast.packedGroup 6 0x4b492de2da87668189212487913a45c9e7e2dc92e67658dd67b0871a4b544a33b2940d049c77203387861f6844e81e81264a095a24d484a278494d61a990de6b09f3678741271dc844e1c68125128c7860b28e7e0dd85ee3df8e86743926a4aaa2aa34c8c22304860a111806645fa24e86b41271dc87860b7a41e03387da113812681e8e867439eb62788d422da8ad62e9916e46b8dae0b29e1e1f483227719f3607b897e92d9b3d049c7721e180ce11382ca3dfa07a1f68e8674392264be92b64b784a217b837639f854a49a92aa57a8c22304860a111806600e917e049a1ad128d2f62b592260b287860b792d690786fa171912e4ba9e1a78787d20c89dc6460881e2d481ee25f84a1231c37686b47730338de62318ae253f94aa56a9d1239897661dc921648690aa46b8b1a55c8eda4d4952278894d617b83764bfa13a36a8c76340a5662f395e94bfc9de271955e5618cae9dda4ad3b6cfc25689ae21a393512b8c8c63798ae289f94222789e5e2da8eda0318ede3989ffa355998e0d182a648693421c391ae38b8b1a9124edb2788b6a0318ede3989ffa355998e0d182a6484921a689836a4d0870e44e91ae7b08b1a375a4492b8cb6a2318de63f08eda539950a5238ae25404edb2da949e2789ae27ad868e4ce98de4d748c737980ce4bd93024b692d22da8ede39897661dc998e48792e645c8b7232b92de4ad9e8e2b683760a9a25610ea77626992ee4ba88c67f94b734c08fc22dc92f9379c44e1e487da37994fe5689e2a6b186761c894d5379cde63b6a27d437c6a66264edb379844e1e487da7ad89e22da8ad62e9916a452a4321c8933252794be1a387566b14de711387921f692fa4bd92da1e487224b79b8e4b54b734bd964a591a609108c3062dc83760c196ae379a56631d84223b6507f7728305417d0de157502b3b183fe6939985324e41657a4b974d68a376e3933525be32a68f482301a99851decaf257d461b39c8af294144eb4e581924eb442309d8a35079c1e6198436f1da8779079d7565d49d25033e1a613a8422033844e1e082ca787862a0c88b4a39d86621869c7e1e082ca39d86620e783220629e1e2d58b5296c9e1a2e8834654895aa19590d696a81e61759586149a54e0c1836e535465752a9d121d99ee6818461b0628ba24bf92f64c08b6a2b6865612f81e618692ee25b4657749a7462bc98564b944eb03384224d4935a2da92b64ce833a4c89e1e2d58b522d2878278682ca2e8862a39da5b2278866213a90d696a85d6689852652b830513add222bc9d25108c0ce87c844d064c68a0e897661dc8b0e97b9215033e1a68a08192033935254895aa1a1875e03393da7a79ac50cac7723558821064c0ce0da844e031875e77b921a487907e46b9172064834673090b27a3941e96a419303192b64d689e28ad9342064878a1c89ac619b9a25064d32e9d0819213a8b1a4d2818a7219345033c0ce78087d9033e28203386564d493da56895224bd95aa0ca84be1d7940e5078421195db962b5868a0da844e0318ba21d79ffe80d9f524858c9242a84221e2941e0e8a6469b293422ba8b95108c44e87787d217b855a6da9a25033c44e1e4a1de8a09f4e322868a19593524bd9f860ac8a1203391da477905e40a84220b9836209d91f268b9a25195df4e1a2836a2b5a49647290a257e86566759b9157edf4e1a295fa79a5b934b49f024ad59d71e3a5a93f9d85a9724c4b3489c6e798a525300cd1642546eb14c86fa6e446373b89dd5171cee21be834667592f10ebc6361ba85c63c58c4a33383ae3008fe537eddce15092a637e9b8e9ab40b752480b67bcd5024d5a67656c40b72b5a1ba02d9ef249694f254284e62d989d2101a1f97bccad699d928e55f84e68959ec645890a285a40b786e8ad6174934648a935e2d984e602da1f9524d5265399516497952e2b5a25613991625249e0a5d95c674d593464cd93222b5a2567bc9c654a1d2824a1925e4969b8e4a2609f0cca67650660775489526539951254a8e5e2da86e5813d56653ba6765315dd71be99d5638ce5a3228ea28d791ca4779e0a45c98e2895940691794014f3d3224cc93562b593cd4e1d52e4ce95267e18e5a3228ea247291de78291728959516917951a9a4938514ec53a0cc841a504538f81d938d4f6ddd6511435753f83564f6603f0cc93ea1d583a20d591d57bad3224cd93563978ad67ba84be32286e6450823f6f489c208f5eeb4cd83567ba5faf0cc93f2506a6764fb5f9b6e392f97e4d2fa85892d97e1cada2b995a17d3d2fa7ad95a17c4df125245f234d793224cc9d5e4cd5f134ce952e42c94e57c2d4b60e895097c0c3a21d591d57bad3367ba932d7bdc76a1d793f1101de5e1015ee34b487664c05ecf2b98e017b1de5e52387665425eb70d1935557ecb6a6e58e5e57e5ea356d9506537a6764d65e9f1e2844d7a3d3024b692d699d92b557ecc8a57e5e6b0d19359195d2fe4be92de98292d62da9ec6195a05d799d50653986fa)) (q (ReplayFast.packedGroup 6 0x1ca808a1f88fba0c18ffa17d8da6435800f2db84be28281fe56a927a49f9352569940e53f95725488b927ffa1be2b3965a0bb9ffa493921248795867239cf240c81ca23288d20c299fa027955e067936600390112dbc3061c38b62320a6a23b7847a2db8e624c88edb76a82a5369c0c602287e23ee87d21ca8eda0c195aa4d495a650395725a5952252a8b927ff9d1248d82ae0bb902e8189586484921a487913a73c91ae40c8f12232830a375818a01c99fa5118da65574edb1c3a6a215091160cc94023b693e9445d3463b6932d17dc30603187d21ca808a1f88fba05e85f64b590d6258ca0a56a9352569940e53f95222e49ffe86f8ace59682ee7fe9212487911640c830a062896247452d703192d305e92cb56a9352503952252a82ae0bba06248790320c2818a06591d3474824517dc0c605e8ffa06383061f4808a1f88fba1c38b629a89ffe4b187b22f580720dd8eb285385f54b1c0c61f4872a435847a39882a626989c209181ca49a4bd79a88b621ec8bd615092aa74893254aac87a0cc916296193e92f5ce762bc89f27dd8bd6091818a489a0ba99f926b4d28332501522728882c277d51d327a9585460d4e66a295113fec30602280c61f88fba1f48ffa1c38c8246091d24ce8f8e7c8a0521df8b95474e1ea18d8541460cb62454a1ea96f8879454d33a4cc91d24d04ffb569935254886365354f8f4ce933217494ad2e5c17a2e58f8e08e824e86b9a7a27a8ffa94291470e58bc211f4f8f9e3930611f8ce62f0a08212e4bab54b935e18d94e12e5c17a8f689f24c1824604e9a3a92b8ba92dbc33239885d20a94b3f542935e7c286869b24b0b3b79ffa3dd8d5659048e373a95665bb94511fade622bc8fe61de8b3d1dce1ae08e47630b489ee2db468b040a451022c08a57144231d884210d5c0c61fa88e267e408b1f892a62e5808a0d544231ad9ac50d5c68a2e5940e54894fe39793527e182ae56980c61f4a02a3e48f8e52a83568c3837610891461dc955e2ef8bce48fa2aa5618d3a21388d658c468b3208b9602286891fac0c60408b091a2c7d280a8f863e3847a2e5818e0318e5e1a2a30e0dd842228591461dc8bbe2f3a2aa1fa8d39451ca160dd80c62ba810210d95da575468b2da8ad6031868a150a03e7ba4b971f88fc288d8b967639dcd2e5ddce1508dfa2e59355450d1425419e6653994ee2da8dea7dc514319d8e5e81d9b8e505a46e558486721993164c79319437cc9a86750c33b59e761574fdb64e9152167857263d4f6f13c84a93b2d6066a74b732dfa095162cb462cea1827d844eb2b993e24faa14a4fd44a37d8a23110bc37677b921642a8ee61d7a1527d48dd631da719033cb627b640c7033871643080c50dacae610b40c70da80c6568436b0338716128a5a203194fe03387160da80c6128a5a62dc84ea1f4872a396941e84f921642a914a4d482b21a39c6218c9146375852e1629a564c294d513ac4ea2b986b652a8c8a0648e0259d4b7303384a296380c656a44a303184a12c1ce5a2b591422c19f51031c36a7ad80c63968ad60da89e211380ce1c587d21ca941e84f8b7297c8d563b29f164868b062d98f6e0c191ae36a83463409346135934a279a4d93dfc53299240c711380ce96380c53b2ce5a2b58b625708b710dac36a4bd4e7f4758c769c54b0f37592050daceca03387160da87d21e292c50daceca03387160daa5a24b1436b3df8e7e3b292c64be836a4b6a1ba4b78ad680d9216487914a45ca2564ba8b0e0c192b67e4a36e3758a4e4b94b0f0338ad64b7a036487917289592ea34d921645292d22c392ca3b992261c58b62808929a66392d64bb92e60dd99ea68fa4ae12a816e800a4253dfce7e4c04edb09ea06139fc0ce379cfb657c427f77c91f509ece3e487400f09f827a0034b732789bd52c6d2062f4a5652c2e1165754aff1ad92b21a29399033c0ce4f780ce6d34afb7a895292b8dd4611f40730dd860a14da292736a42e01c9cc667a4a370dd9cda01c8066815496f3679af11f6d9be78d91591dce56632ca3965fa476716799810ebc0f2871436b7b892dd049d67e93a40cf033812611383ae0da9f8a18a436b049844e1e287220eb836a1c6d4fe56aa76a548436b0eb8126113878a1c680c60d1836a689a1de4cd8532156875e6a9471b7a392dd0ebc44e04980ce589812667583ad14dc60a09885f90ebc0ce049844e1e287da12f83ee1c694fe49e927e54895a253593527848ee2397867614c8dea7e182b2822a15647291ce4778afa2c28afe42890ba14d909244e83ae3f6471b1c683460da9a2628d93551c6d2da4b79f9a4b5465753f940e56a952275794d5171c33277341270338772049844e1e082ca3df85c61c6928252a95aa74495221d9a0626c69b124868fc275591ae39da5b22c69d0e19895720e78656062975e45f896e159471b1718772049844e18a94220b2878296c80ce3df80c635587820da871a787876676d8d7e6c445c70338772049844e4bd9302) (ReplayFast.packedGroup 6 0x6b846e2c2921a46b921244e8ede1e48fc202b960e05c8166800855205393da53f95725a59d120dd8e622dda79a4478f125618dd66148072481955e2bb8e6a2739ca511bc1ae00387d21e495a906bc0c600387d21e487821ca87e23f080ae1e2960e05c816680085525078b6a1738ede06b8ada11b827b53c827a1ed446f2b68ede2da80c61f487921e2960e1ca941e7fe8e6242c92120a99c8e269846e17d83761a28e2e18285367b5a20a673468b0dd80c61f887d21e2879258387820c18a0a596883601c8e4e3aa8eb692ea5f917dc9d250e45cf2da80c600387d21e487821ca87e23f080ae1e2960e05c81668008552053935e73a957e54b8ada274a2563b89166440913a241890a3c487f623288ce375958e79281c6238831601c8b3281a45531c68afa2da818e3b781ae2b6854e53994f2799912d153cada39882a611ba67627494c911bc9d254542db509a67650b41af06798522e4418f4d794e22b681ad02bc0c600387e21f487923f087821e2817a02b8afa063837657295064d6944e9e5a629063c17a1dca5da06340af00380c61f887d21e48fc21e0878a02b871a11ba5da0b6877111bc0c600387d21e4878205e80ae1c6878a06382db0dd93d902bc0c600387e21f487923f0878a1ca941e1e08ba22da80ae2bb82da9768e2e1dc8a4e0dd854e1548ede2b6819d0b6c0c600387d21e287921f88fc202b8b7a2bb8b6a1ca941e1e0828e9cb82da3b7819e460a04e78387b50b6d35e54294e254b86fa20640af2da80c600387d21e4817a1f88fc21e2960e1ca941e1e08ba20c18ac211b818e0dd838a0e195ca0ca8ede1548af28f689f203b82da09181c606a831200e8a221de87ea349894e1fd80ae28c8aba4829131154cede2da819e460855253b93d650a45532da8e6242ca1fa27694350cad35e54285ce51442db09d8386031879205e878a583941e1e08ba22bca3da27c80ee091818a06a831200e8a227f685521de985a8ca832a0b697cd153cb3e514432b4cd935e0caa3fd11bcb6a2ea8ede0a39152460a04e0ae828217d42bb6a294b90a3c17a27c9f76814824694281aa451a1ad07ac0da21d41af73a957e54b89d2425418f296802e8a491f1058d4d65489352569909a53f409f9ea93f5022c77e9588e0a149400f02280c61f887d2027816207a90d600383768c981ae05e816695f818e0a38e2e4818be27a0418f0dd818e2e18a3690b8eb238a8a2210e9d163db41af0dd90ea11984f213f850210e8d663ac9ed628d400f03187d207a90d6058809e1ca808a1f88fba8c3846e003828e0a48e2e06b8aee285818e09d854e4a094fe55c969654895aa4d495a65038e627fe868686f921248582ba44e902614ba79a17e86ca0e2868a08e80ca5d18fe60b98ece2988aae39c8e6a798a0867338cda96095851a2c49e1219a85153cc822daa6a211e90127ff8eda067922a83c92be7b5400f031800e0c1446f03181ea435808a058818e02787e205ea6d211b8a162bb828e0a48e2e4908e2606b9e6208e8ece5d18fe511bc306031817a1f481ea435872a02287e23ee89621c38b629a89ffe4b141eb058818e027808a03187e23ee87d21ec8e761a283768e487723698a162bb828e38b915e60085fa326854e18f864610d87ee07a9ed62f9846e129477305ea1ae29682468a49cee1d8ce2e846468b02280c61f88fba1f487b2058809e1a28da64578c761d895aa569940e52a957274491f648691ae805476345782920a3818e1dc87624af8b92320a6a20cc926a49b94011dccd4a2d788e232485411d8ce7675c8c965b2919e2f78d7e1d8468b02280c61f88fba1f487b2058818e027817a1a28e762858aee0a48e2e4908b7a389915e8468a4e32e91c62f38bd2860824e08e8f020b38912934468b031872a05e92ca06383061c38bd5058c08a1f88fba05890d62be865609fc8d27c89339058c08a027829e2bb983e0d980c61f487e23ee87b239d827e00d829605c807e019877100dc01a00d8262058427f2db8b961a2969656a95a65039e1252a957209fa7491a2cc822daa6a21508c921a2a01e32b81022e48d86111a1ea0cc84861be93ea07e9a6d324cc922b692a9324d3422b491152e5c3e207c8bce8c08c923b34b6f05e8b968148a5a836824e08e89ea07e4a5b58b84b906bc1ca06b45f72d8918244d94ba6a294c5027c08a0278aee28580c61f4872a1f88fba17d818e9768e2e29685fe1829e42741852e0dd8b2a2d78b6e3fea30e40494fe56a9352569940e1a182b9404cb9211ea6a27ff8ed93feca1639d915e190889d3b6cada3988ed92e4d35e4d6934649b93492dbc8426e286461ec45f7022809e2bb87d21ca87e23ee85f654895aa569940e78494d63b886560bb877e52aa0624849eaa1b8852e8c745f717d88d21dfa6ae2b68b6a9a8854287a86fa0cc92aa7708acf44b9401234dfae15045f74ce935e4d693321be8b6a7c8877e4cba062484913a7b0a79a3759e464d1419f4cd9a8a4d0409f03187d2))))) (q (q (ReplayFast.packedGroup 6 0x5a5a501067d5aa548940e1da94aa818921244e978a4b49571058d3520679445049d352503841e56891ca1dd40330078c82003801e17b8032763401f02b802a00385ee0318ba21e08ca60b29e1e97fa3668779dc668487de007862a96c8b4a7cd9d1e8828e76764837a4e44033003802a1bb85ee02b854200ca6a239d80c604981e60588df22f18bda2f881e20228ada0cc8b7a2b341e72da81e62b683324aa912e8149401079cb6a4cba062484921e44e91727b09e7e3759d924d04127031800e1bb85ee00a80ae15080329a88126058877e39d81e22b6833244b924a500817a2de8e26149808a382846a34991b212b41e339d8ee22da93221da81e24d08ad22769e7e663912e459916a29c934644e9f5a1808dd67b041e348a8e7606b8b92072a18e27b937106bc17a2de880d058c3069cf91523e394ae79b9c09049c00e17b802a00ca6a202b8e761bb85422daa3be8c381260c18aee078932e058a0621f3921206ba761078e3be067c69e96641639d09b120799d560b386228bb41279cf9602502932d00cc00e00a85423f080329a886ee03187de058872a0cc812650440af02b802a003818f17b871902bc02a00385ee2be800e00a80c617b86ee2da80ae53894be52e8ede1d79dee0ae9212531913a9e69332532a052509868696640af2da800e00a80c602b86ee078818e542925a4cd86362b6830644b84e653c9ec652387b6484921e44e91727b09e7e3758a4e53b418f078800e00a80c602b85ee1bb818e87082ea967928e2ea939d063c02a03181e26e39ef23b88b6a797827a063a676067a0528078b91063c0c609ea23a00a80ae583800e0789b8e7bc853217b935e2ea818e19c9f7a0c18b7a1f38aee9cb9b8109ec02a79781e214c827a99d9dee4c9932e48583a219ba61509ec00e00a80c617b94b60ca817a06341e32da800e00a80c602b85ee1bb952e497933a5398ede9cf83061399f120789e5e0b6a05215341e32da952e53995123b78e62797998d02bc0ae56980ae00a800e17b865502bc02a00385ee1bb80ae56d9416541952a5a194dd02bc00e00a85ee09f402b00385ee031802a1e181e202b402b00a800e17b80ae1e493b6031a1de156928a541952a53795ae6da875652c84e64d68e460c140af00a95a6320802b00385ee031802a1e180ae078e07a877a5fe8d9a60502bc00e17b82de00a87869078d424ed8e8602b81e200385ee1bb80c65039352568952253582ee0ab863637a86a63b8830609e955e3218e9a47291ce448913a3449ec23c595722d78b02340817a900958648f9fba52a427b4a0a05203f969655c95863c58b762c741e302b800e17b802a7638b6a17b87864ed86ee03185420589f860cc941293a912e480940245ca05221e41632da93562b5a4ea44b92024d191728149e7e4d040af003802a02b85ee1e193b63a186ee031940e4d495a25119522535928218d8dea90e84220c1978655c94aa476a4fe3319586436955e0789dc27dd865a0d9919d02bc00e17b802a1e193b6763803315080320cc941217293e100cd356172932500ac00e17b82de00a8fba39b93b686a872a00c95d202b816106bcdd637d907d058c1624d494fe54894d60c1867214c81ad02bdd8e11e854214c80ae18d86720c181af4179b8102bcb6a4c891520bb90c60c1403300385ee00a82de3ee8e6e86aa0ae72d80c68c3849240a9dea10285ee40297aa74da55900ac00e17b82de031802a1e3803286da4ca0708ab698b8bca2c48fae9e88d6e03e80f6132827a27d403300385ee773800e17b80ae1508dfa4a993227ab933500ac00e17b80c600a803288e80c606b925689641af0319286896403300385ee773800e17b80c602b854237e80328149c6502bc00e17b9d8d00cd14237e935500ac00e17b82de03180ae1e483da09e802a4a5a25a51182a60b4806a0ff402b1e480c60f6800e17b82de06b82a60b483fe00c806a044802a7de403387780ee03e982200c9f790b4e77e89c8c523eb42a703199865939dae896801605ca35a12b427b1e480c68b782d20a9a25a7dd8cc209e94450a9c792031a2de0b4800e17ba25a7dd8cc206b827b20883fd06bdf4651240af003a30e17b80ae1f392a62bf9ae102bc00e17b82de8e1876e37e85c64fb40732b6a2b1003c00e1f4872a1e0879202b81ae00387d21ca87821e2827a1e480ae01c95aa2c2921244e8ede1c693da55c96960dd99ea2dd8f128a28b0d09ec07200380c61f4879202b878a1ca941e1e08b6a11b8ede15485ce2b6827a2b68ede2da8e6242c82a626985f62318245173cb921739f19154c46e3b78b6a031800e1f4879201c80ae1ca8782154831209189a61738ada15394e652e8c0253c45cf06789ee2e4446f2da800e1f4879201c80ae1e2941e1e0935e73a957e54b818e2b6a2563b8916644e8f12375832a0dd90e667a432b03195ca0ca407300387d21e480ae1ca878201c81af56995064d6952a56d957a398a68901cc0c600387e21f4872a1e0878a) (ReplayFast.packedGroup 5 0x4d1a48e917a30e4d28c8a2708d52713a5f24a68dd65ae84de0c1408b00a800e1c5808902bc0ae00340b7003871600aa5a20079d8d02bc716570402b05880c6003871600a803202b87d21ca941e969a1ba2b58e8e84f9216486921e452912a45ca25606489c24a6a5f2565830682480b604994920789439049ce3a9238a4e50d40b702d8125064cad6064836a067943a54581e353c868e10b419f923a45e50f4193049a45e4d24163031800e1c5802a00c80ae1f4872a5078ad64d7950a1a3816255fa256274916245a90a245291d62d99946801a36e0e78c76514a34e5594163031800e1c587d2507a5a6923817a0ca40af86e8ad69a881629ea833202b933a4cd84be4458192923a30d058e6a22b58e8e4fc93f64c8868e14e842e8c340af2b58e8e0cc933a4cd80ae1078b66472934692580b7923932502bd33a3b9a1fa663823d027de7e895955100ac01e00c802a00380c62b594e252f94ba49593323b9841a77b875e1a3a666509921e53199ca45ca2565324033379800d00ac01e003871600aa5a675f402b00c801e003871603194be0c194ba53893323b984062d89d7e153828e00a4033007800e9639d8d00acad6396948a5318d5627693d1007c00e9ad800e1c5801e96892a62b580320038716007a5a200a809e1a98ad6003871696890d60cc93f69d78e024fa409f4c8933a135a03100ac032003801e00a8ad6031800e1c5a5a21f490d61ca83324fd84ea80da0524878e3e500402b2b580c61c5a5a215b93224ce93ce107a0324c9916231d8102895a10a4d1817a2e08d3612c8cfa988401f00c8f6a0079ef2549401f00c8f6a15b800e1c580c600787d2969941e1ca802a917828e3618d5605886a66b6402b0038716031801e96980323968f6a02d80ad007c03200a801e7bd809d00ac0c600380320678f6a814802a0cc93f282793f5067cad63daa30a4ac98e24e1401f05886a60cca75e00793fd058d336135934219d801d049cad63968f6a4d185d29d08b664f440af0c1a57a37b9eda4cd86764784033003871600c808b7a4a5a29a840330038716031803296387d24d7950a4a395b21ca952e2b6a16a42990ae4289c8e45c91ca57ba2568dba4960c1957e55999ca51440330038de69a8402b7199339007c9da2c1400f00c95a600c800e17b94d600c801e02b802a00385ee1bb80c650395aa54892824d482ee1da8ede18d83060498e76058819e1df9c5e37c852e2f18bda1b8808a42e8b5e2de91ee)) (ReplayFast.packedGroup 4 0xaf2bba51e0b28e2e39d9f8a72282920e4408b003a2e900cce7e284402b8ef836e4fd401f52a9446535952268d94fd003c00e00a9eb2003801e56895224a0802a1c580c600c94fe7a4a5a297995aa5038e5a0bb876a8329216486921e45291ae40c93520ab836a0c29446435818a92394aa744957240b95860d5a3765574033003801e568952200a93527e1868e00c95aa106842e511402b003a6b6003801e1c580c6535928254895a24d49f861a9803256aa67653fa5a2503a3c280ca0ca0bb841e1da82ae5578c76322921e472944640c9c2a1f490d68d3830a0c194aa193819603f9585007c00e1c5808a968802a00780ae504401f0079eb200340af00aa275022c01e0039eb202b808a007802a003871603195264d595025048ada77b87d2507921648790aa45ca646895944a923957502bc01e00a800e7aca275007c02a007800e57c8fbe536408b022802a00395f27ac8fb656c408b007800e57c8fb6538402b02b808a39680b6031800e1c5802a9688ad604993f64c8a036485921e45291720daa2568c3a48e500412702b808a02d80c6003871600aa5a22b58e8e0cc933a832841e486916244aa256)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,35990282253),(3,98989),(7,3284965971166579808),(10,23395368511),(12,3473578306840468942361),(13,8667953517373066),(21,8049449511442),(28,24206058496025),(34,98974),(39,12398944617543768),(41,8670640303837831),(43,4493092100119550111),(51,4265430962432537),(55,369367790883069758468),(76,8811378329066123),(85,7226434788877),(86,8318657665518213),(87,18427031591428),(97,27425327757),(99,34140941408),(107,4493093614637374097),(110,9024753373904047),(115,12047287393924),(117,7296520127323780),(118,1792763079078849356932),(119,3735818856693310596),(122,3027142627265470812697),(124,16035036089990),(125,4620675447976976031),(131,19095687185),(134,18826162193),(135,5005812439456777),(137,27954057233),(149,14816682486278163),(156,469962149454550259981683844),(161,9714466960714244),(162,9470375512777732),(163,1894418788710492749457),(167,55666837),(168,28501420679),(183,66975412),(184,17625666382505),(188,7332595706436740),(191,24066471562),(193,55673428),(197,21381065870),(198,25543128214),(199,25543128206),(200,25543126158),(201,13078081645710),(203,34124382785),(205,25811296272),(207,33311),(212,39209685029),(215,10774259678341171),(217,47262347),(218,25854794551833),(220,20081804331524),(227,3393051811661551748),(230,31856872077),(233,20493045880330),(234,17480564685887),(235,8177645701649031),(236,28105611337),(244,50412608),(247,4620675443810980007),(249,2273100658525699920039),(252,8175715909400617),(253,15965241806889),(255,31182098473),(256,8177090298945577),(275,81040),(276,58556560),(277,12530342776457),(278,1299467168106156550),(279,20492646372874),(280,5372203513187933706),(284,8319617449154212),(285,31855302285),(291,5516421299310716459),(296,1211263700332495927605421),(301,2347050043953120626828),(304,3429362083382720559),(306,15829951401609),(307,4186672297880359484),(308,20136957580292),(309,33338479128),(310,8601642183780004),(312,45162593),(315,17139791923348),(322,23126901273),(324,4439964179568340111),(325,17693037657743),(329,4494185362573848244),(333,32796657811),(335,10770410850248210),(337,10774259677816338),(344,28367743155),(354,4566490142589682838),(372,53518872),(373,4512235083837045427),(376,7261128526208650),(377,25410480786),(378,9059939213194382),(379,96949),(382,32796664996),(383,32796664980),(384,794233480273973953433735750),(385,16791892478100),(386,32796657812),(388,2238015589686994965),(389,24453087798),(390,34425130697),(391,6415521649817112),(392,16447352950406),(393,3429362633117036599),(395,7159867022895),(397,8601358592537),(398,2183407450398947383),(401,4006810751191576243),(404,25549431974),(409,1206512725327685582138511),(430,14037734197265),(433,31320526473),(437,6415521378227751),(438,11052161512006698),(439,32935873173),(441,4265430964277816),(442,4618312929239658037),(448,34560130752),(450,33347719880),(451,55624281),(452,2309813579856415899281),(455,66158781),(456,50691253),(457,66157228),(464,22962928639502),(466,16036109831814),(467,34141723711),(468,14594315676181),(470,2237308258632092164),(472,17139791923381),(473,4620281191284896309),(478,8776812700734102),(494,3522015591930378),(495,49903681),(501,17556937472159),(502,8597930526197813),(508,2300626340998507221142),(511,3523669570886154),(512,11406619797654020),(513,5782654701605),(516,13378667733375053),(517,6893260551313199671),(521,4265429349732889),(522,15695472822345),(523,15696547383940),(524,16315023723145),(534,15833181032070),(537,27432919121),(546,4439755275993715350),(548,17071611159237),(551,4439755275991616150),(554,917876358394946531959953),(555,16455282543241),(558,15970888681608),(569,14247790450827),(570,16108059989642),(573,33317503553),(575,5984586550283639364),(576,5984022775561750540),(579,12598390104711),(581,2310120247737570400922),(589,4511425017169654925),(595,16245767637132),(598,199467),(601,11759150178276422),(602,17626207196860),(603,15968180150844),(604,17477874295420),(609,8811239142405263),(611,32130567823),(612,16383207118022),(613,14321487285390),(614,16383207117966),(615,16383207115918),(616,16383071587470),(623,22962927590929),(626,3027142944476187890246),(638,8390129283606186),(639,16452059996303),(643,1792763079078311431300),(644,25854790888985),(646,32140284627),(651,11971017158466116),(652,11969020535539732),(658,2337772031964966103692),(659,32805067465),(660,15147331848340),(661,34022468244),(662,3699578336848189578),(663,16797136160916),(665,8192407150157),(666,4406370307436085),(670,88095),(671,7642263195390348310),(681,17626208512692),(689,23380213668425),(696,4006951485453448330),(707,16654588528757),(709,591312330503306348366908),(710,4403688541922087588),(712,58556597),(732,2365748992359982004397),(745,24202299093072),(747,8918783633990788),(748,9024549506869417),(750,7011619336587609122),(766,4370366807968269),(770,16449640158885),(785,3522015591931405),(786,317525544645907203103364842669),(795,8142874722520726),(815,1173420042735280538865814),(816,33347178664),(817,217929),(821,7516304245514867754),(823,4620675383697983692),(824,33885099717),(829,33734350479),(830,53304491),(834,7083677136777937954),(838,11548799724171793),(839,8918308121844418),(842,17075374771400),(847,8848211428584083),(851,8425243860363443),(855,4493340454054859910),(865,34154060974),(866,32123737738),(867,16791486146613),(877,3573019803754500231),(879,8777843493670038),(884,1197032073554855144809645),(887,9914027673673),(896,2292093078379196463),(897,34022483634),(905,33480354509),(912,1102418325931987847687300),(915,6131276118674681941),(916,11757088458169870),(921,2338025325771463683765),(934,25854794059832),(935,13237654830219801),(937,3887010409665827738168),(945,34425137384),(946,3284965970342342696),(949,32931145907),(959,17143959759543),(967,2272848033012354993814),(968,8777570231616681),(981,17626207213756),(985,17280318675596),(988,32932980373),(989,26267917802558),(990,1182846419240939062399146),(991,3284963962837298741),(997,4602095831370792619),(999,17626477227246),(1000,17626477228734),(1001,13378666921752635),(1002,8989090392932542),(1003,17557085609150),(1013,7081983121665035268),(1014,6626916070095413),(1015,24607800986),(1016,204595),(1017,622565893696947187022376073),(1018,8325679046161),(1021,203529),(1024,3842111726177807),(1027,199439),(1029,7588219999861902358),(1031,27699233358),(1032,204565),(1033,215833),(1038,73793),(1040,17616119867445),(1041,31862131341),(1042,16798722615337),(1043,17556950864088),(1044,26488164517),(1045,8597929985124405),(1046,17693852422845),(1048,17626208774837),(1049,17143954770068),(1050,8213242651954853),(1053,45138463),(1054,7226151114709638),(1056,199475),(1057,203571),(1058,17419644021429),(1059,41506600503),(1060,213813),(1061,2255606403492247093),(1063,193333),(1064,211767),(1066,215863),(1069,204601),(1070,211771),(1071,196411),(1072,4620602808131479731),(1076,204605),(1078,22550610727449),(1079,17142202061448),(1082,12461489607308),(1083,16791891169940),(1084,222017),(1085,8738942860153369),(1086,1173569424516829970999),(1088,213837),(1089,28507736741),(1090,189257),(1091,4265428543361561),(1092,219977),(1094,174925),(1096,211791),(1099,4404724131723323),(1102,213885),(1103,8988395661241998),(1106,215929),(1107,2183901411239043128),(1109,22279762250253),(1110,16792828323893),(1111,17142344150709),(1116,220001),(1117,6697421582707332),(1119,3501489288103136388),(1121,7155734524663464994),(1122,98321),(1123,27288622090765),(1124,1178133293932505732580506),(1125,16795894581781),(1126,1145665438433118786564),(1127,13356179985540),(1129,25302746829359),(1131,217969),(1134,28105056329),(1135,17068247836729),(1136,204661),(1141,10915478740159513),(1145,2365748391472712939570),(1146,17143959761079),(1148,12531281242258),(1150,23126941793),(1153,16800080816804),(1155,22969371630153),(1161,2272956329959754387603),(1163,7984500742729),(1164,34273574542),(1166,17555458440846),(1169,8738942591724073),(1172,28398221565517),(1180,5779596979229192),(1181,4620675384100630732),(1188,4566453168409228433),(1190,47270111824),(1191,2183407864999603737),(1192,2292129434753871928),(1195,1206476516774534385062567),(1198,37782041),(1199,27835835019),(1200,960674627753884807215),(1211,27686650449),(1219,7050087910122048),(1240,10947105727111),(1241,23376050819604),(1242,13218342826553),(1243,6767928949369384),(1245,17066633495097),(1246,12939161532441),(1247,1737278697243063908399),(1248,16242135356044),(1250,17343260219551),(1251,12531150966949),(1256,12531129156153),(1257,8738942620824116),(1260,17066901930553),(1261,17556937473204),(1263,2309687373375488999044),(1264,27831131807),(1266,8738942889292345),(1301,23399006783),(1309,4258588602668228740),(1318,11971289486223892),(1320,34145393775),(1359,55617600),(1381,4476741065661993),(1382,8812479994764970),(1390,3810949247288091113011),(1391,4313618197298628744),(1395,8386823752571957),(1399,34273578143),(1400,24607800974),(1401,8527698952273550),(1403,11971014608316953),(1407,17626205091995),(1408,26130200688181),(1410,12247785040405),(1412,2365749661415635518652),(1413,17624981915701),(1414,8738942889259560),(1415,9020142445949493),(1421,4259152931316128401),(1422,28491956820),(1423,4473854447875631),(1428,17143954774676),(1429,4511425704490522266),(1431,1885033075967638139417),(1433,33870086717),(1435,9024618764531893),(1436,26130198594107),(1438,22576140824),(1440,28329232095292),(1442,3875789110268441),(1443,4475093413303355),(1444,4548368742997065786),(1447,1182799977204654135915670),(1450,34154072750),(1452,3665026206672904),(1454,11759152459977801),(1455,7436841672275993),(1458,8670639898856598),(1464,4405204094321211),(1467,7434746761769),(1474,6893260549031496766),(1482,28366687287),(1483,26267917517371),(1485,8988741414250158),(1487,34273574554),(1491,26267918565943),(1495,41756302),(1499,18281157157),(1501,4263986241497620),(1503,13237654825243192),(1506,26130198591547),(1514,16455280185509),(1522,4402950633113561660),(1523,31736307768),(1529,11702210941977),(1532,17556538482335),(1534,31326309001),(1535,34141727807),(1536,8777844433971881),(1537,11688644665709068),(1539,16383181378128),(1545,13078995426859),(1548,7984500744212),(1550,4619862287038059068),(1556,14251951205521),(1557,7572185715241),(1570,4259574310397581880),(1573,11548799858412552),(1579,8388269809147015),(1580,7572182309449),(1581,33738538638),(1591,2292092597885236783),(1594,16455281761451),(1598,33349817000),(1599,3392981027888591413),(1601,17209454072986),(1602,17486887375534),(1614,6626916070092853),(1615,2338007381193423950486),(1616,34425133797),(1617,2183408072502833207),(1618,4421776471481214630),(1622,8595173534886425),(1625,16314619994253),(1627,98462),(1628,8601642183247925),(1633,31182112809),(1634,17280317884556),(1636,32795871285),(1639,33887977532),(1642,15964957594121),(1647,16792832002101),(1648,33477200549),(1652,33839938101),(1657,15833180736585),(1661,8918509842419877),(1663,8386960789421713),(1666,6697271503384117),(1667,2365749202915385505932),(1678,62740111),(1680,17350247147173),(1682,6062657890975286),(1683,16860475116169),(1684,9024756732229805),(1686,34558804151),(1687,8600134112848530),(1691,8386822673037359),(1695,3536811502715556885),(1701,12392882002965),(1730,16386971761726),(1731,5768728569670822421),(1733,16793100385333),(1759,6169038598510728),(1761,8776605868591748),(1766,8917891906114700),(1769,17343125158452),(1770,17556010027183),(1778,53575756),(1779,27694521880),(1780,21273112),(1787,2291601657314299973782),(1795,32796643973),(1796,34154043047),(1797,9843956296271),(1798,24474904215),(1799,8390129546786876),(1801,22279759104525),(1804,595922200399177536163624086),(1808,9023445001355853),(1810,4620287254184906813),(1813,20079519484420),(1814,16654588274325),(1816,25854794034713),(1818,5588619768545176086),(1819,8918308121838765),(1820,32125832847),(1821,25543124622),(1822,17418833472196),(1824,16383207117454),(1825,27836912270),(1826,2272450765578961759364),(1827,213845),(1828,181077),(1829,8425243860378778),(1830,17694256365759),(1831,32936921749),(1832,13357121608836),(1834,2347050046295766572186),(1835,31736242744),(1836,25546276491),(1838,32132126375),(1839,25915983165496),(1841,31855302282),(1842,31855302287),(1844,4511425704489727115),(1845,14252498304657),(1846,8599580594743940),(1847,17074569464008),(1848,21388028580408),(1849,32930621074),(1851,7367647749560996),(1853,203589),(1854,7500104736781),(1855,28506688165),(1856,17694254268607),(1857,27432946341),(1858,8883537139820723),(1859,16930540704391),(1860,23387233888),(1862,32930621083),(1865,2272956331814239162006),(1866,17074569463976),(1867,16455287541928),(1868,9058839049895598),(1870,4511953607518947994),(1871,17414668774036),(1872,2110363382354023428),(1874,4511953608862424235),(1875,33885083301),(1876,28369841842),(1877,34155126446),(1878,8315973302561420),(1880,1804118820294498820),(1881,25682597543),(1882,23380216818196),(1883,22280832846357),(1885,24206191245),(1886,3844293517498455174),(1888,8178677569393288),(1889,67205185),(1890,17486887345319),(1894,11759150178277958),(1895,64317077),(1896,17418832677012),(1897,62215821),(1900,7332463239318171),(1901,31588443803),(1902,17626477194911),(1903,2346238058601734020228),(1908,17626476948149),(1910,2300987368115119936166),(1911,4265433515735113),(1912,8918790232984770),(1913,45138497),(1914,17626477220583),(1915,51304494647),(1918,8177645703238280),(1919,12956453654544973),(1921,28368005286),(1922,211839),(1924,33870102589),(1925,21380014731),(1926,29712019103),(1929,13237652943834680),(1931,8777776389260469),(1932,32677665966),(1933,24474904213),(1934,16797136956100),(1935,8915898636247692),(1936,16797136956052),(1937,16796599294612),(1938,14252096437905),(1939,8989089307127455),(1940,34289608370),(1941,17557215627458),(1942,4264878787554841),(1944,17144362944706),(1945,17341782981174),(1948,3887604774796762845752),(1950,14252499091089),(1951,47270115401),(1952,6837676288580230),(1953,25854794568248),(1954,5590769657777778201),(1956,34291942071),(1957,47270107721),(1958,17556679805122),(1961,28367202957),(1962,213819),(1966,8329577674825),(1967,4294794630850486414),(1970,8811239547181722),(1971,2292093074486091289),(1972,13768354746934),(1973,7507627165947014),(1975,26190861072440),(1979,9024618898758332),(1982,595888885037785379316514449),(1983,34291970750),(1985,9024618900855469),(1987,11548799724179985),(1991,17486886589134),(1993,4403727031147535016),(1994,34291970773),(1995,1173420150927638642926230),(1996,7432326897166),(1997,32932980379),(1998,34420617769),(1999,7226147490568838),(2000,1569562788739218667510346),(2002,13237652943826473),(2004,2292129433137478712),(2005,11414963772969),(2006,215881),(2007,17418838702235),(2008,17419776673986),(2009,26328300025912),(2010,25305036669513),(2011,11547633910583816),(2013,27567399557),(2014,13357121610372),(2015,7367300248048260),(2016,17625670856809),(2017,65057305),(2018,17135757513375),(2019,8777841881485974),(2021,17694253744317),(2023,3898336713567707784),(2024,4602555018545043646),(2025,8318658069502604),(2026,8177645567419016),(2028,32527967883),(2029,8386479753870990),(2031,17418832679572),(2032,8989227830595262),(2033,16039743163012),(2034,4602555019621144766),(2035,11761417921008710),(2036,2208537054542600690842),(2037,16448428265094),(2038,23932512403),(2039,8388132922269838),(2040,11759150178275854),(2041,16383207119558),(2042,16863704746628),(2043,6638076497936570448),(2044,4564869389424599180),(2045,4582425151189888142),(2048,13352958760068),(2050,1985390905812358214),(2051,6677217972756),(2052,17557489016479),(2054,6837817086647940),(2056,25854785908277),(2057,11757088458445326),(2059,13237654554439221),(2062,49454308432),(2064,8915760660437649),(2065,25305573540429),(2066,16455824940206),(2068,14114515931793),(2070,25303558701645),(2071,25854794035241),(2072,51304494639),(2073,1196884210842746260915354),(2075,8776947720344196),(2076,17557083483807),(2078,34273584287),(2079,1173624206928308641854),(2083,678095970094618283689914902),(2084,11758256689549871),(2086,11759152459979334),(2088,32128194186),(2089,16383072373902),(2090,24474845753),(2091,17626477228782),(2092,34291970798),(2093,4566241923537394316),(2095,22967089928777),(2096,17213353486002),(2097,16383207118025),(2099,4530356617359754420),(2100,8318657663932555),(2101,17623912880205),(2103,25303283965487),(2106,16313948932745),(2107,8988677133934274),(2109,3523669570906149),(2110,17625659043497),(2112,1804294742154942980),(2113,16455819415183),(2115,55404723),(2116,12048634286215),(2117,8530729728574633),(2118,17143954774724),(2121,17626476936372),(2122,2374991083035235025084),(2123,4259152999362928780),(2124,17626204326588),(2125,6837538849098884),(2128,6415535634976902),(2129,8918783074789909),(2134,14250474810513),(2135,16042568011849),(2138,5588725115503012377),(2140,14246312750225),(2141,8918858810620077),(2142,2237308258632093733),(2143,21380013195),(2144,8213862748890262),(2145,17281662946454),(2148,17075374237876),(2149,9024754859204267),(2150,16860475116164),(2152,13769686417425),(2155,6626642404384396),(2156,13080230440081),(2162,11759152459979278),(2163,8811378326978195),(2164,9024612846361243),(2165,9024618890623149),(2166,5588936221332890646),(2167,49888915),(2168,25303552397865),(2169,970293153752857971716),(2171,14321487258247),(2173,8847524773337796),(2174,1173497366922792041531),(2175,25461306),(2176,14320673301134),(2178,6837401410671753),(2179,6697079466695815),(2181,14584800116789),(2182,1206504493135420416938638),(2184,2051487103508289498246),(2185,2292127780511710255),(2186,8600134121515154),(2187,8600134121515187),(2190,6415536173163141),(2191,16454885153966),(2192,15147331832453),(2193,16797136145029),(2194,16383072353937),(2195,27417975433),(2196,7296517979840132),(2197,47270113357),(2199,24202298040397),(2200,14592727393421),(2201,1178123763716456345064086),(2202,34291942078),(2203,28501420683),(2206,17626203261628),(2209,3753615057550068245),(2210,33886689996),(2211,55650951),(2212,55650955),(2214,17073763371081),(2215,17416687291012),(2216,49551814733),(2217,12427655529665609),(2219,25952075406),(2220,24206058500176),(2221,24206058496073),(2222,6836439740124292),(2224,1163855207281272557227670),(2225,31328406153),(2226,17616660882452),(2227,34022468292),(2228,17349448419532),(2229,16860746704530),(2230,1985003053085659662),(2232,14389802781321),(2233,17626474049199),(2235,8672011196655782),(2236,11564237001348),(2238,29175148210),(2239,12599194104977),(2240,33885114060),(2241,17349177612459),(2244,15829952974473),(2245,17350644824247),(2247,25279670325),(2250,8530935485400237),(2251,12531150970023),(2252,4228728980262942),(2253,17486887374030),(2254,4006810749039628455),(2255,8918651709779629),(2256,32527967893),(2258,31859758735),(2260,17073757835401),(2261,32927468181),(2264,4620602260527876796),(2265,14250883759761),(2266,16860475116173),(2267,25854782762521),(2268,1912739255313095791748),(2270,4566454682265155757),(2272,4602590134457166511),(2275,14680278366460442),(2278,2183829662864013367),(2280,12599196731528),(2281,2356526325178800107183),(2282,8175373521340552),(2283,4620675246526417096),(2284,8918513877615797),(2285,4169151857939541654),(2286,11263474171408437),(2289,12531135709753),(2290,2273262788112289967247),(2291,33338),(2292,13237652943040565),(2293,2256063799249366581),(2294,14114515919496),(2295,17614236609077),(2296,2183899827331690518),(2297,7508385776350865),(2298,4566455298993501326),(2300,17548074373782),(2301,2309849961116707397773),(2302,20075361880580),(2303,24336683032),(2304,8318657934729868),(2305,4602555294889897647),(2307,16802415165),(2308,1102362877613788389780614),(2310,8386822136166447),(2311,17557083487415),(2312,17624978237493),(2313,16447353732758),(2314,98335),(2315,28493292685),(2317,16036109568655),(2319,572496578926753038764088),(2320,181065),(2321,25305036660777),(2325,2309849960702907853444),(2327,17413864512145),(2328,7473130102884918),(2329,24459379257),(2330,7435687598665),(2332,9059939213192334),(2334,20080730591269),(2336,5987719060522049101),(2337,8600133716494996),(2338,4566242402556531332),(2339,8915757970051729),(2340,17482446331456),(2341,25854786694697),(2342,25320069060688),(2343,24198325385),(2344,2291601445794934246038),(2345,8142461599575702),(2346,8988393650863758),(2348,3027142627265470812689),(2351,3807312189445138980),(2352,17136699133078),(2353,16383207119502),(2354,34279874207),(2357,12956178777677897),(2359,25854794039849),(2360,13378667731272252),(2361,7224499296082059),(2363,7296997136078984),(2364,28351693353),(2365,4494115953346693256),(2366,15902170780814),(2367,17551303466641),(2371,8883330574543013),(2372,8141842048179854),(2374,8883328695494835),(2375,17140191948447),(2376,8812479994763946),(2379,984044991516927798616712),(2380,17350251357876),(2381,24199899780),(2382,5604918132284041),(2384,12907211285),(2385,2328711811237892155540),(2388,34420662383),(2389,28367202948),(2390,16035841395332),(2391,31320001161),(2393,8178604277584548),(2394,2256065244646371381),(2395,31452649103),(2396,1995876232958808756356),(2397,50412640),(2398,28507685469),(2400,16386830994574),(2402,47412180527),(2403,34291942047),(2405,34426678943),(2407,4472546357176858),(2411,15968180675132),(2412,17136699139222),(2414,17349179200204),(2416,24205521631312),(2417,4475091667943983),(2419,8918855859934362),(2420,4475784624112511688),(2424,2365749697491745738906),(2425,34020880053),(2426,16795921611373),(2429,26267914632251),(2430,2272848033494997996676),(2431,24607800977),(2432,34288004767),(2435,34559082176),(2436,31327619725),(2438,16449638322343),(2439,6626366581143599),(2440,4259152724754768524),(2441,24176257049),(2442,11414825880601),(2443,34271477380),(2444,17556666149043),(2452,17486880018094),(2453,17626331438190),(2454,15973970956964),(2455,17620687417364),(2456,4620604877913041596),(2458,8988814572872879),(2460,23118773815),(2461,8735306836505),(2462,8918854247750298),(2463,8740414987790),(2465,17557489020575),(2469,26267906507323),(2471,9024618093459611),(2473,100032),(2474,4475784624112511656),(2476,12047287130248),(2478,34291942060),(2479,4620283536368027701),(2480,4472890088778287),(2483,17557086395582),(2484,8282440212503180),(2485,50405440),(2487,33855423041),(2488,17276559788172),(2489,28479629377),(2491,17414668774035),(2492,9024753373896351),(2493,1912739500917042777220),(2494,2143720754809997430916),(2495,25414952597),(2496,17548074368662),(2497,313751150474343358440606086294),(2498,14960928038361670),(2499,1755725650759892364853),(2500,1173420042735694469767830),(2503,13237652943831607),(2505,16861820446367),(2506,2273262788112291829398),(2508,4403268670215761557),(2509,2861375151288637205525),(2510,14592735259277),(2512,34136972824),(2516,25817603135),(2517,2310084218940549589171),(2518,16039743163045),(2521,8948804627494431),(2523,24272767602768),(2524,4758337232223605254),(2526,3501489288640009348),(2527,17074569433253),(2528,8883532701166144),(2530,4204685593793600652),(2532,33873262689),(2536,4600509437272990344),(2537,4476815290956856),(2539,45101585)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30117,get4 s30117 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30117 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a08a1e2e448ab8b38fcd1e3cba273f8fca3f38e1e670965222a802e05a81aa0bea4e611985ce1e38ac122adcfe3f38fca1f588aa3e399c23878b7a2f2817a3818f6642290513e3ce1e6708b7a30d892a381905217b908a2c7830a3b34e07009837688a48ab73f8fca3f38e1e59499c22de8a1630d8ba222a803a0e582f60988e062e487732f388da1dc4f7b53a954e4cf94c299d950d3dbc16a3c8c2fa9394f170cb95a93b6c34a4d04cef0d2934933ac1aa06d8cee33a8e6139fd32e39ac34a52a4e6717c9a427f64e632e8a1ce00e881a02189492c7ce6a39c871a18d8f611e3ce2638b8aee28582ca457830a860878d022cb1e022428f0a38089079c1e60224e4758d808938fe23a0224b2f2cb808906bc1ae0224a5b296808937eddb20224df386b80892c2cb0a0224de751d8089374dcee0224da74e080892becafa022427309c80892b3cace0224d7f6948089359e48a0224d5f43b8089355d0ea02248d3234808921ec87a0224d4b7c1808934de1d60224d339b4808934be45e0224d278108089348dff202244b712d8089347df420224d1382d80891f3c7ce0224ca775680891edc7b60224c938148089320e48e0224c4b8f680891e1c78602247831e0808918dc6360224c0334980892f9cd22022449b1268089127c49e022437b0de80890e1c38602244971258089121c486022417f05f8089122c48a0224483120808911ac46a0224467119808905bc16e02243770dd808912bc4ae0224be334c80892f7cd2e022437f0df80890e2c38a02244a71298089059c166022417305c80892f5e1760224bcb34d80892c7cef23cc8b1d2eac2ca8ed44a3128808905ec17a0224b1f34b8b1d1d1c7468764acb2b282b92e5e17e00e4b931dd8b871fc8ecd2dcd52214c94fd2dbe542535417705d875d2cfc26e47c8559162ccf218a430b0c285892cbc30a2dc44a30c284a106bc30a06b4b1f0c28c49075c30a0754b130c293bd2c2c30a41e4b070c2a2511c4c30a1c44aff0c292ad2bec30a9e841df0c281dd09cc30a09c4acf0c28dd12b0c30a76f4a7b0c2a5f928dc30a9de4a0f0c2a3a525cc30a7be49630c2a6f1241c30a9c141f70c281f5238c30a28348d30c2a329231c30a72248ab0c28d5d21ec30a22a48230c2a219206c30a7cf480f0c296111fcc30a79847ef0c29d79076c30a07641bb0c281b91fac30a88247e30c2a3e51f7c30a8ec47d70c2a0011f4c30a80647cf0c29dd91edc30a94b47b30c2a4f51e4c30a8e0478f0c28e651e2c30a8dc47870c2a33d1e0c30a7a0477f0c2919d1ddc30a3c847730c2a0651dbc30a8ae476b0c2a0cd1d7c30a7de47570c29ca11c9c30a84547230c2a0ed1c6c30a7d847170c29e2d1b8c30a778469f0c29ed51a2c30a464466f0c29e99196c30a79546570c2917d193c30a34746370c29c6d18ac30a2f9403b0c2803917dcf925aa45cf0a5829e0209c79172e6be58545c76b09ade16d9995154cab22a49f9d12ec4ba022454f4db866e1a4869e4ea454b15b87d9150d03a9b5453b50c8527511850b0d29325003c00e1c744eb4da937658a44e74c3a1a24c444e366e9ae215d9abd137c4de5c597b6164978d137c4de92f9721137c57616a97a112cd9ba6b885aa6d844ab5d691965ba4493843a75511ece6e39d87a511bd29a724949910bc87e21644238748089107cfda63f441b12a8089003c00e1c9440b2efa23d101dc963de43db0d293310e7cb2e87d43930c2a1350dbdd9e8d08dce3d843578a8a0450cadaf61f19ad50c2c2ee9a943073e489a10bbc00e02242db12c80890b4da7268784c663142bb1bc8dee8e642a73bb8fb2998408b4ca808a519850a02294660ae82a6517872e51842a702294660ae82a697f9455022c2ba0a98a7a4f9808a5219a4a022948699c82b9022ca7a4f9932a0ae872a89a948251e808a517872251693b619c947e0b4a3d50aec2ee0ae82da51e932a0c187260cc87d64f943070aea6ba0b6c2ba51e808a5179486398932a2b683320b693e50bbd47a51f932a0ae808a5178e5e2b5868e0cc93e60b482da9638792520872295a94590b6c2d20a994860ab89710aec2ba51e42d30a989c227489da51c946e79e94690b3cdd63c29fed0aedde651942af2daa07d0a9d2ce9eb932909fce5e5df4163058942509ec23e55c89b2561423f27089d255a41e72dfa379078c16a067c8de6e641939549b5d058d4321bc942d031c0ae6cc9b463659b4902bc0ae3678d9a6d540af6039b35022c08a03180ae00384e27a4800e25c40c702b800e52040af003819251680ae1e1872102bc00e02b81620c19486031a3668ab9c1651c419302b800e518830618d9329058cf06003938a00391f900ac02a506a76654b40af02b8f0600387268c541273079cdd03fcada2b4934102bc0c61e082ca96c80ae9c987827868525031c00e4f9800e41d40b73899f2502bcaee39d8a160038e2e457808a2e887820b2a51e96c86622ae854a03080ae1fc906a899860a0a4a6f5) (ReplayFast.packedGroup 6 0x9e0904a5514163058809905ac50a50c416398b806a2be401f007816a058825202687a20709c7693f837a0df83762588fd27e2855a99a8eb206b9cba11987ea110425302687a20708b8205e8bca0de82da119825228d41af3dba20e00e416305a809a00787a20709c7606b84ca804a77e3bb94fe93f817a2f58bca1e49a4e0b69cba0f983fe05844cb026801e1e881c206b8d6e05e8552753851a132a6b1154c17a026801e1e881c206b94fe05a9c7693f82da1309cba11983e60e18a362cc82532d482510f9c55a18993a21539661094c09a1e881c215441af97f801d05ac09a0078d6e17b809a1e881c205e8482126851a3db816a2cc8b5205689561f58656883905105ac1c22e8a2fe0c68a362a48a9e2ad837a0f9401f05a871e026816a17b82de094878e7bf8c0a05e8d4a1f88252026816a17b82de1e3819a78c9dba1579efe39b8ba206d81aa71c831206b9fda00e837a007478f026816a17b82de0949dba0668b8246f878e2058cea3608c4e2f297cd205c5ee2f2817a9e297cd1e3c09a05a85ee0b7825276e91be27c81261e3817a1208d4a1f8cf6e5d7823a1fa9a4d1e3dc7208c84420ff938e3b242530668b8205a94aa17b809a2e88fb23e48f4205e84821e389562d08b527f4973e31982511e3c09a3e480861d745530568755094d1be6099a6905ac09a05a9e3209485523ec8f920268eee2e08bca2f581761998f6e0c88c322a487d60e1a24239246672e88d8a33e802200582fa2d68a9e195417768e8175154c09a35f8251130d5a69039541094c4c2094417705d82d9130c09a3e08f92130816a78c87e201f80860de801a0e1856601a8f8a3f484ee94386662a485525ea8ecd199c6661e347e33e4875d130c09a3e484c20048755130c09a3e494aa71d87e200e83860de86223629e1213047e30268f9271d881a0be9cb2939478f5699542548a7521bd9ae505ac09a27a81c62359cd687b8ab206682523e08f920c98b3205a425356995422059521066c8d627aa1ee0268b823bb929205ac2fa398409b066816a0bb82520268d4289294a292481e22da878e27c8fc279f916278287e2354871e54b88171bd9b011f8c1c2563974e57894f51e3c09a350a24a528817a1f8409b05a82ee094878e07084be07f830223b817a026871e34c47e307082451e3c16a1e395aa99589ea2359e4a55989da6d0478f066816a0bb88d21f895421e38d8654e89c22059c462b489f254c478f27a81c6931817a1e348172da8ede27088162e947e3066816a0bb82521f88cee2ac9cd699547e3234871e1f895221bd817a1e39c351f8cede1d38f7648791722d48b6a79f834a22a87e24d048d32cc88d25508cee2ac82ca735867e3619bf933bdb5e85c8d852d7c17a36948d32de8b5e2ca8ede22a933e2058b5e2ca9e7e01c95322709e4a54e48ab1c388aa0d29e7e8ac93422709e4a4d248ab3b788174589e0a1d38f75066c2ee094a792569409b6219b5e63680020468ffe40381a2066895e0268d7a3199a311e3cd867559cd690083a721388d1094c16a0948d2e05e8bca07f88ee69d98866d680020478ffe25683a612f8d860f8d4a26d7432f17b8bca05e8d360cb8f5506bc29e01fa53606b8e263878aee978830a3b0432f2d38b823cc8e3a255a62273f42530948b820bb816a2f2817a1208f5634d95fe2d3998a8bfa6221b79cfe2958e3a0a2d1be6b842532e0816a07f88ee2f2817a34b84823d58d8634d8cfa3bc998a3bda6221b7847e73f802e2898e3a15994a26279c366e8997e000825201285860a2416b0bb83e23f2816a02188aa01d9e3e2e088163d0894e25589a62328e460cb93520de878d0cbcf8e33b832e3b64f8f4a6a6e50cbd16244896ba354832d391d53e550953a54ca4928a99299205cfca05a8fce0f8808622a807678f877a3ed8e4654f9542553953a54c929a20e8c8e45894324489e0a205970a53a9f8a1d34e473ed8fca05a808601d9e3e22a83e23918fba3e3834a59e93413e3c08601d9e3e0e0a6e61de8f8e3ef4fc35598d525554fbf4a6916672391624488b8236a8d02255998a2328f623759d6a3ef93420a094c53efd6ba33b4fbb05a8fb60f8955e3238fb93edcfca05a808601d9e3e22a83e2391877a3ed4fbb0de94453edcfca78f8dae92481e23e3c32e3548ced391c77a4689e0a391954256a95869a59521391d1b645c91a2448929a56795825568d5279f8b025ae478f1de9586557944607896891dec77a56189ba557477b27689c255543e33f2816a0218d25078d5aa354958505acfca05a8fce27c8b822e88bca3498d2e39181e230d8b4223687d61fc877a2278d7a031416b1e38b8222a8fce2f2817a34b816a255894e2d08b5223787d63f38ba20f88ebe3aba1822ae936221643e33e383962ef8e0606281b60709f7e0f883fe514943e511a67e5104f8f1f5829e0c581b6070823200e875e7f687a618f844105acb8217b8e223d89f5e0e7998a08b816a381c7d60c5467f53f867e4d44ac3)) (q (ReplayFast.packedGroup 6 0x334860e5ca97529869779016c05a0239731016c07601285da016860e0e285f217b856e39497825d2973a5dc8dba1b2849e0d796c63f8811e41c845e3328d39016c08e5cc805a1279771023c48a5dc405b5d0807601285f21768376016844a32985ee15b885e5e0975a5d2973a5b18dba01486ca0528a1a90d874a1b1977a5b7808e5ad8202048906e4218ff60d7a7721a180e1052c07617b974a01285da5ce86ca17c97820dd82ee2858a9a2a08ece4ec9691016c5ee5d2973a1b2972a539404b01d814a17785ee15b804a5d096ea5d6974a5ce805a0dd848a1289731012c07605285de15b8e5221782ee0dd84aa5cc81865d096ea5d6973a5dc96c601288fa709943a54d90fe1aa90220a144ab01d85ee05283765d285de15b97425ba975a12a9739128c6ca12844ab1b2805a128c2ee543942e1aa867a0a18462406439b0bb950d061ce52061414b01d885e12a814a15b8a1654f951e1bd837651097825ba975a93c8611052c5ee5d2407701d839a01a8a962a0a55e22c84a2120850e2d28b4228880ee08c814a00e450f0bb8541128c2ee0e684a2693810215044a339185950e6c2ee391807621784a212097320e684a2120849a0668a822a588be30780762178a1e2858e4a3258cae27e8396004850e153821a3b2450f2888a1e1599d52781850e07c44a32a08a9622f8c1e2878a162c984a23918bfa39889ad128e5323928eb232584a1398ce625c1859e5ed4e6316885ba5bd4bfb28597ca5af934d165ca165ba974a12a978216e94d10e6c49a0bb819a2878a221c785663c1839a39885963338bf93b2d6d25ec9cfa5eb45975b096da16596cd398d7025f585965e7439b5f496fe165979901ddea60bb839a01d8a962a08eca22fa5723078cae1258a162878e4a3984ecb2a58a8295788b208d8541398cb462c98f6228596ea5d2977297a84aa5e085ba59a4e530bb8b4a2d18b422a78b26150996e27c9e160c581b63984e4701fa555278c9d227892e9181c60641581ad105c41649c4e27182915a06b4d6f0988039271cd6e4bb89c65614d83288825e74e4d6f4bb92f5041c0a604149af33a94c106bccea06b48ff26b88fd354d3664469805352cfb235f4cef46891b644891728248b0279f4ceb9899331324c8da18a4c4b785975e1fa4c0b03d875d2eacbaa5684bb755795927ef95a52ead59229595a51f6c5361f649cb2b489c91dccbc21dc403700b80352bec56e65c438f0e384a511cc472106466b1a686692b3cc9a9964a0f26e8e5126ac2ee90a42b7017a3f90a9cb7e0a942570ad8255263cdc618a49072e6890521ec5ee21e495f26e9689256cbde2b349173bb8a0d231c2ca23147ef1fe87ed22ad3ca4ec88aa58648d305f82111add33e1ad954522ad0f64f1481b6439a7e6a3420b61998be0829acd1abc0a20e4421f1ab86aa4d542130de84b9058c16260582125f84163058821d1f6d9721f6855666f481713a93a514fcbca2534463256908214f835e0028bb611741233348122118466b19a9501162cc4e16247ef26a9c391f8c69a19dc67653a47931a686964d5478f3f78ae113ac56e49184e916adc9618a45771e385aa15d97a51e3d72615f9711164d7ba164971919cc6726b59ab215e992919cc6721ba857a64b8d9264946eb6b48d926b646736ad8d926ab466717ba341189c2ca70641132178111186c65a3eb45bf2e88ba9154db2e2189b41030c0220308a79084c20a5f741630848161087c21e63344d31349c55146c2de76e449b126800d145c9ce5a8450b66a841266544b384384dd126c49a0668f423d284b1132c05275043e724c89150f6c5ee09b85590cbc32e6409a0216b99d90cbc32e65d85aa653432f16985be6f9428f0bb996d094cc4e316851d066c5ee06694d506bc2ee530419b17b82ee53085ee0f6416b3e19655058d8ce0809875007c162026816a0dd819a06b8f921e7871e007895e78c855e0949b021c79666799954a1ba950d094c71e6e99b01007c19a02681ae1c7879e3e4816a0dd816200781c678c958a533951a53d855e1ba401f007809a06b879e3e4816a0dd82de0de817a05d901e27a9cd67218b120909cfe9579bde6fc988e63981566fa41af05a837a1d7419b05a837a1d781620669e32026816a0dd82de0de8f9a3e4879e352855e06b81b606a803a3248a227f6898e29e8a420a741af026816a0dd82de3e48d4a35f848205e87e105de0aa4cf94c219c94e905ac01e02681ae3bb81763e4879e9868d4a0cb9a4e4148d265ea83fe05a417706b81622f2809a2e0817a7bf817617b90522558b520c682ca46fa7526b141772f2809a3bb8b8205e82da05d866506bc17a0078d421c782520b68cf205a828e5528b6a61581ae54c428f007a6de007825205a801e2da871e05e82da33c8d4261581ae3b64253007816a3368d0200781ae0948b6a9e44253094834a5bb9341094d6ee54c41af1c7817a05889f20a38c4a7dd824603b875e06a81c614587ee00e8d823998c4e1869d86) (ReplayFast.packedGroup 6 0xbb85123f39d2a793996d061cf2e3d081f201080360bb851217b81e20af996e06183360cb43ab12884ad0d7cba200b826e1e3a53a12b432f2e882ee3cb8f463d081f2010803614485ee3f3a0721e78c4e3538c0a32c832e1c943372e88fce6969f2e81c432f2438bda155878212b82428e8a56d0afc26275da3420d9a49e12b8bda8e8847d08fc25e89841f3066800e3cf8036664412719b8fad02ecaea0a740433af8eb200d82ee0498042003826a17b85ce06140430bb871e04980423ab8ebe3ac80360bb8f423d18f2e65b8ba20788cae326854202e81f22d68cfa070831507cc5ee0f69db60be9f8a11f40bb1508ba207884ae05c81322e88aba1d780ba0c5975e312824a0f6878a8b0843502ec30e02e86f9049ceb200d8665010cebe3ac85ee0038f4601081260969a5d067c55a664412700d8eb2010800e3ab8ebe144819a17b812615d819d049ceb2010800e3d18ebe17b8125078c19a17b84b1067c5ce0a7801a288a2ce64f8e41010c5120bb80363ac8ebe3ab800e3d18f2e3ec804206685ee2958d8e84381860a38ba28608cba7e3889e222832e2718d2608f85d256481e20a099561a5835d061c19a36385ee0ea404306685ee3139d2e0108d8e843818607c83aa06741f30668d8e17b8d4e2e8996d061c5ee0668d8e8439db665b8d7a1899f8d010cc4e17b80420979a5d010c5ee01081270989a5d010c19a137a0c215d85a900fc2be697403717b8042956801a00d803e63e856500fceb217b8042414a55a01f90663ab8ebe14381fe00f801200d8496120a55e0bb819a31d824e08e996e2e8a6b207181f2049854e06182ca8438646222a411049c3366459ade04998650cdd7e6206934d049c11e054900673d9aca28a84ca75b9592455a469010c036125849a12082ee0de80420cd812612a8eb23af8eae3f28f463cb996e17ba10e2e882ca13a8ab9164ca0299e8a0513adf8a17ba55e88b9cfe13aa652164855684b809a27d88e61e244eb093854112ac2ee0108fcd101c79255186a64cf433732b8fcd049c0420bb8fce17b803615883da010837a10a8496120a55e0bb8ebe3ab8c9a3f28f463cb855e706855a2f6802600b819e049885a29e996d049cb9a2d68aba26189761489ff6049419f35e8b9a9ca8b59010c2ee1b28041049c2420588335010c0423e48f8a17b82de2e7837a10a8036125849a95782ee3f481263cf8f460128406067866222783da253969e65b419f2a48ab2706877e22da22e0679105101c51217b804231380362e782ee049804a3e2a7120eac62665b404317b82de2e780360bb8512003a10e3ec804272683aa12aa7122f4840512ac64270644070bb803617b842a101855d0eac03617b82de0bb8042144a55e125842a0038f3e3d18fb272683aa101d5de65b43ab17b82de843800e2e7849a06683da9bf855e706855a2d68bd22f6802e32c889e768894e46f996e23a9c8207184aa08692b665692f9010cfae907a63100dc2ee1c785ee13a807e956842a12684820bb8f3e3d18f2e0108ebe3aba0c23ec8cae1dd80360ea8ba2955a536101829d00dc03617943ab06687aa0ea9b15010c5ee13a807e956842a0fb8276125848295783620bb8c76179825a197804119ae1de65b404319d85ee46f819a010834a2dc9a9d037c8f65684043066866a6a78b720d398666029a1669a811e01080960374677066866a1bb9546550950e53a8ad639785323a8909e170466b19a8676551465f696865d1d2ccae73f46870148bfe23e9199164ccae1dda52256689f515fc2ee3f344eb0038f3e15f991613a819915fc19a13a9ade582819915dc57616445130bb857e3058c1e2f18bbe1448ebe3ab8ca21a1819a17b8d8e65b8ba20b286ca3f28f463cba10e1598aba009826e5d786fb26188591b2cfb21c746c737b9add1a1cbc617ba342199d992066451315f8bc63f38fd26968f46144866681e996d144c5ee0b78c1a3058c123078bc60668d8e65b82ca81c879e144a3f232a840a579897e071898a0cb894621945130b2a0721e785661449c75184c34a564457f0668c1630785ee2f1857e7169991164c5925e4457f3058c1e2f1857d165c2ee3f4458f53a83a2525457f06685ee1578d8d15ed65e4ee421305c8211076c7d607644eb13a85ae15e9ab913ad93215f991112ad63a56444a30509cd1123c4fe1418fa9118c7d25d7445f73d9155022cf560228f59107cd362f299890d7d53626c95390d6e5e618d42873c98f01080c66e3e7418715384ea0b2a4c1052c41e64e408f023814a5bc85b25c3414b16185825b9412311c80e333c8cda106408f5e5971e16396f901dc2ee4b8405b1be950d012c04a2858e52441404b394807615b85ee01285f217682ee0dd808e01697425d6974a5cea5ea55e88fa5b184865cc86ca5a696221c1867a11890c9023d74201d804a17c8b462c985ee3d8848a5cc835a287863630f8f060dd85da15b97825d6974a5ce8dba1f98c061b2870643390ca4219186118848e))) (q (q (ReplayFast.packedGroup 6 0x66442bf00f848200d998600f84820bb80360aec43a14e425f60a976e5fd41e32e88a220bd9c762d684f633e418f76d847d03fc2ca0c68b5200f9cb28778ba21208f2e3d18f3e17b819a033847e124a2fa1738d8d033c2ee97f8541027c03e3cb809e0668ba200f84823cf85ee03387a2877819d033c03e1208f463d08f2e3cf81e20af819a17b847e33e8492664409f0b2809d02ec2ca81ca5fe909409f1e7a07268e832100fc0fe00f82ee17b854265b816605c817a1d7933e1f5872a02e95425438f7a55395362b68ee697f8b66525a22654e9852962809d02ec2ee4cf8f3e0668fb21e7954653a8e5e550950e02e80ce54f40ff0bb854200f825e06382ee06686ee059817205e877e65b8f166f2875e97f872a03f95224d49d1297d86967d940ff0d2933a4cba74297da5c6487934a45c985203fa255097c18e0bb850e05c996e1e7875d063c2ee150833e0bb816605c825e3ec818e12aa3ce06686ee1f5875e1e981c20c582ea3c5834a9679335097c2ee3f382ee65b81720bb8f423cfa62e9d482ba54895a24d484de09742bb23d83da0bba752066a1fe0d293360ae854d0a0c1721d7403f3d084ae00f83d20cd836256a82ee548833e5038f423cf803606685ee4d4a67653f8542026957215f8efe0a791060a043630cd83d200f8f4212b82ee0d88fcd12ac34a4c843db2b68ad64d543630bb8f3e00d85420d883da3bfa3ce3c5870e0cf834a4c8934e0268b621748ba6458a5fe782a0624cb43db17ba0aa8f3861606686ee14c834a170908e4d743373d084ae00f83d20f6834a3ec833615343db3ec836206686ee54895a21a683da2dc94fe170872e42490e21f243db3ec95a23cf819a17b83da2898dee0a799310f6d3520cf940e1e782ca3ec95a23d18f3e17b959289191760f643d300f8f4212b82ee3cf85ee543933e0f48fb255180ba0a784ea64c43d30bb8fce0bb85ee3de828e5508f3e00d8efe54f91ea2bc99c254ca00e54d809a3484283612992a23e991d00fcf4212b82ee3d18f3e066827600f8752851a4863cf82ee54395464cf80ba150809a0f4403f3d0803606685ee0cf803e2898b6e0a0870e2d893224ce83363ec935e3b9873a0d392b602685d24a690fa4589336782a0623dd84d635087966c243373cf819a1e486c64d5403f09d82ee3d183364d38a5600f433709d8f060cd8e8e0d28ba90cdcf3e3d182760cd833e0bb8f2e3f3861292183da56894120d3879e13292f90f6e3ce0bb8fce0cf8f3e0d2940e0d084b24bd43370bb8f463cf85123ec854e13885ee0bb81763cf83da12a8335153cfb20bb8f4600f934d144e3ce3c58512145c61653f4513066a676150996e4d3809a92144eb066a21655144d76a594a5132c01e90780990e0c9d214542a70a08611038c382135837617b8e6e04884ca03882a6388a68638f8d65038c5ee038a2d296ea30265085f625ca565132c37617b84d6038817a1298a5a008801600b84ca577843a1f391f263a8efa8a48b1273544d70dd87a2877887a11984fa1fa8435132dfd61e782ca19543830e09a3a71c837617b843608a84a50e0e6861e7a07a7e282ca1d7800e8778c0a0c881c65cd85660e080e21ec43333218ade90f425f06694fe2b2959100fcfd23cb8f3e3f3a60e7e58a1600d819a17b84064cf833e4c8933a0cc9e4271ea22a88b836600f808209784ea13293350ccc0364cf8fce4d4819a10193560d392b64ce833e4c88a922ba84d6144833286c932d144d3524d089da13586ee066869a0d392b60cf932200d87a21e7932e4cd92c26f899464d289ea2d99bc913acb5a3a1a0723f78a7a2609c31138c34a54844b33f4819a10184b21e7a5fe3c18a2600d819a101834a2ed94aa32183331cc9bc502ec00e3d18a1617b82de066840655080ba2979e422ba953279c8332449916a4fe85427a59e7e6f28b02207871298b953a824949502ec00e5508f463d0803613894ea02e83324fe40bb066840628985ee81e826275da22e179a49e02e8a3e54c8c866779bda60a988a0368805138c19a10185ee1838f7d137c03617b819a10184b278d83da132c5326829b766dc9d023649b7912cca260f684ab0038f06066872e397834a85a9ce22ed43db0d294fd0cdc34a568410b042833676780360eac4e2066435f12684ad0cdc10a00d819a58585ee003849a8d08dce3d48b7e0a7432f1639431042c036066a4220bb996e0cb8c1617b9d0a3d38dc6392a10e159826a2e8810a3308aea860a6a9042c49a0cb8c1617b9d0a3d38dc61579f362e88e4a843856609a802e1e384ae3cd85d600680260cd8a522ba83aa0d781090eac5ee371856609a855e7cd843618f83190cdc9227fa97fa227864a10d432f00d904206641f31d29051061c73a5cb804342f86d900dc1f200d8dc641640370bb871e14381f206183da17b856201080360bb8512156855e70680262f48dca3f3a60e32da71232c8102850996e1e887b50afc1320ea418714381860af40bb02e9a5d0afc042) (ReplayFast.packedGroup 6 0x93496b0bb9535251c2ee9c389ad248c29e052490f3b18ed239c87150f4cc5e35e400f00383d123ec00e90643630038361133c00e13348f70039a0d067c00e06744930038491084c00e08448eb003966d023c00e02341230038121022c00e022441f003841d181c00e18148d300388d1239c00e35247db00387d9108c00e10848bf0038d3522dc00e60e488b0038b1d21ec00e34448670038bd50dbc00e0db45c700385c5079c00e079485b00390c1207c00e2be481b0038b2d203c00e296454b0038549201c00e47947ff0038df11fac00e37947e70038dd11f4c00e4df44db00384d91efc00e25a47b70039a6d1ecc00e35f47970039f5d1e4c00e34c478f003880d1e2c00e8c7474f003961d1d2c00e736438f003838d12dc00e12d4727003a1291c7c00e4de4713003a61d1bec00e34746ef0039c1d1b7c00e292414b00381491b2c00e8d846c700387bd1adc00e57346a7003a27911cc00e11c469b003a1311a1c00e5b546770038f59199c00e7004663003982d197c00e6ba464f00397c1192c00e3d846430038f5518fc00e3d7462700397c5188c00e70846130039af917dc00e70d45ef0039c05179c00e6ed45d7003971d174c00e5d245cf0039ae5172c00e65a45c30039b6516ac00e65845a700397bd167c00e6a845770039835158c00e6bc45570039bb1153c00e6bf453b0039bb9146c00e68645130039999142c00e6bb45030039bad13ac00e61a44e30039ac1137c00e63044d3003989112ec00e70b44b30039bbd12ac00e6c044a7003871a1939eed126d5463219531125c8d693e441b00384a624e8419120c00e129445f00391590fcc17a143421f08786b50eac00e0ea99da16799f10eac00e16ca2850d9d83254f435f2f282890cac00e0fc42eb0bb8fc50b6c85e28042a704e830e2b8428b0038419097c85e1b741f7305898d069c00e6bd419b0038329061d75e0a3415f6e9966601640ff0039d85026c00e389406300384b9010c00e0b64037142825d003c2ee00384de057400f06184960a3849a0bb850e018803606685ee03f851a1e582a6026800e1018f06623804274181a6225824d03fc2ee00d85ee0a2818612580fe0a382ee143803606685ee0a98e6e0b78f9e007800e3c18aa6851910682a8042623418703f82760a382ee00d819a17b81860a9851a0ba904103fc28e0bb803617b81860a9851a003817603f41a70aa8d86071a4ed061c2ee057c19a10184b103fdf2a99740630bb85420bb80fe057806217b822a0a5975e65b415f00d9ae2061815e00d99b9061c03606685a664d415f12580ff05780366214043126804200d9bf66a480fe6f7415f057814e010835d057c49a00d9b5a07d811e17b8186414806a866814e12680360668cce6d8a0d66cb80521a181a605741f7010803669d41a74018df61174187010803669d842600d9a3217ba55e6d48c4204783ee1269b5a0aa8bea4008d9e6369b4208c897e27f8a0223b885e22687fe6cb410b68e8322140a425010c00e120849a00d80423bb818682b810a0aa4187061828e00d85ee010851a13484820668d8a0d99041061c00e0a3803617b804214684d2120819a07d829e410404312a82ee0a9828e112819a1bb804254895a256a9542061854297f8b71010c28e12a83aa0bb800e120849a112803606684e20108fde0699f3641044e30d284aa0bb82a60a3844a06686ee4d5933a4cf935e0618532150a5fe4cd44ab0bb82a60a3819a10184e213a84aa31d85120f6834a4d5933a4cb8e024d7451352a952256893527b395a913ac19a0bb82a610183aa120803635084ea54895a24d495aa3b98ae68f792a113ac28e06682ee0a984061388f160a3819a0bb82a610184e21d383aa87f8d42120844a00d819a1bba5f64849eaa1b6852e41044e30bb82a61128042551950e525954e55082ca2b58e0231da42612ac49a00d82a90eac4aa3dc848200d83a912ac00e17b829e2df8a160d9828e2e884821268036069878e12a44d312085ee3b584a90aac2aa6d4418f01384d1050c14206344df00d85ee84982a512ac03606685ee17242eb3b5a4210aadb5a3649b5d0a9c5ee0a984aa00342a717b82a60a7803664d42a765b8036066875240e82a64d4934e13782aa83e93426b885ae169922e66e809a6f242ab17b86ee65b8f1640e819a05d93360aaa6c24cb42ab06686ee070a3ce14ca59e77b82ea485831642a82aa1d144df06693261a484b300d9ae10a9c2a606644ab00d8aa5016c05a5524493646993216899150f4cbd22f1871a2f543636bba5ae6be433f6ff85ba657433713e86210afc8da05641a72cca69d068c1a200181a50aec3fa68a41e33848e3218a419f25b9aed03fc11e3338685027cf8a8f2403700d800d00fd5221cc94a900dc28e00f84820bb8f2e3d18f3e00d819a17b80fe02782ba078819d010d7fe06686ee54394ea55385320109ded027c0360bb803e120809e03f87a613c82bb66182b903fc03e1208f3e06680fe0af9d66)) (q (ReplayFast.packedGroup 6 0x2e94ea09f8d420a4de5a4cf427f0bb803e1e883a23ec954602e94ea39785262b78c863bb8fae39e827e33191da7a18e961f88dd626b8376481427f0bba4ca09f803e4b8852617283a23ec9546346933d09fc2ee149803e93285ca20e877a1e883a23ec954602e94ea3978eee4cfa1de1a3a36e0ac9e5a0cc91da8f88d421fd8cc654f8fae67f98962df8a8e2ad8e820ee80ca294a5d2238807e11140bb0bb83a23ec803e55185260b29e4e35080ba932877a09fa3f250c427f0bba4ca172a5fe4b8a4464429f0d02ec2ee0e88fb27938d4200f95461498eee261933e09f85ca3fa92e202e895e0a040bb1e780ba1d781720de848109fc2ee00f879e0b2876685692e1027c97e0c8403f0bb83a23ec827e149821200f95920a483de53f9e4e0b28af62e7832202783190f7ce5e1a093520d082b24bda3e25618d2e20995710a4c212149827e321803e5648ade0e8879e1e88f9253f94aa397a71e47691ae46995864d492ba209a24a55c427f00f82120e88fb23bb86c61e787a23e485260a4916a452827d0a4c9da0d39e964a692f255b94a68928972560427f14989da3218ade9c794fa4a6916a7d683de53e8b621499eba340827e0a443df0bb89ae8f1a3d10a4d4fa2d889da3218ade0a093b293786e63758a72219a46221c427f0dd84722f3870a959403f0bb85260e682120f7829200f827e2768b7e28583a23ec8eee2e785a61cc86167da8db23508d027938fae192908a2a38ab638ca3c66fb8555185c9da46a834a1f08ea62a4832240e81c24cb45a714982120f7829200f827e0e88fb23bb86661c281e619b9fc232c427f1ca879e185868272f827d00fc2920f785260848ade0e685a600f869a1e7863a53f469b0e6852608483de0a485a600f85cd169c7a2932850e561a5fe4d48b8e20e94fe1cb85a64a742930f782123bb839a14986f233a8e3a4228866340869a55c89ce4d486b23bb908a3408e3a2b7903a36c914e46d8a72397911221c94fe1fd879e76882921d7469b0bb9bca2d99eb90f7c21232185250e8c2ee3bb839a1499dba0e89f2a2df90621a689ae21683de08486f212e89c620143df0bb94ea55185323219b9d0e8c2ee3c189f60e895460f786ca23989691b2c2ee139852623b86ca28187ee70e49f73bb9dba14989f63218e8e1a685262b787b21b29c3e918a71e477917227e957295e9e7d27ec7fa7a5959127dce8e1a68eee1498c8622f85261b2896a70f87ef1fe953d1a6ceee1a6a3ad0f7c2ee3bb9dba3c183a25518e6e82ba01235088e61fb8d6235a86e21e3895a14b83de03889ae851a2c90f7c2ee3bb9dba0f7832e68c47ef0bb85ca14986ca25a89f662c87ee5a949c714c9ed125ccc8633b91a50e6e3ce0e645cb0bb95390b1c2ee4cf42730e18061007c2ee2da9e7e45b91ae2768d422b4835636a896a340817a0078061084c5ca271877a40e83a20c0852627e84be1e881c2877821254895864d48272350895e0a0a3327e280e2251427362da6cd084cb6a08481c21e8a6ce2d583260b182de48ea1de27f828209c87825bb838625c42132b4a2b245b91ae2da8d426158daa0a08d02084a62d27fdf8a1e88e6e14aa4aa9b38afe0b78efa0df8e2a48149fb39f89c61de903a0e88f0614989fa2b4a2b245b91ae27f8a021bd9666546871e35698b283782825458d022d74a03184834a6f349ff0bb85ca271877a0e8852627e8ad28ac916e46b8b6a40e8f06350985636a828234080e2048815e142801e27d49fb0bb83a23c184c200f89c65618d5a25d8611271d03a07185ca39b97f20e889c648e89de0bba7521738e7e1ed8cfa2688a8a2ac8a963c788f9271c2ee1728e6e5fc83a240e89c69d48976277c2ee3c186f687f84c1271c1c648c498f0108482262cc2a34e49771738f9212a48b70bb8482010837e0078d39172c3a217282ee3c1999d172c6f654943a322d95a256983a24bd83424d443a3548a68653fa01252a9f2a564a0b23ec8eee14985ca38880e219d82820f78b820e895721b287fa69845cb5648cea0a78b6e1bc85c922dc34a4d5935a0bb834a15082ee82c8d42804a6869d49f2a149933a4d38b6279f985645e828243c80e233a81768ee471f35689b687898564688b02448a091198cd1606945275578eda25d44cf0dd844511dc6f67b796710fac2ee667409f2d2809d0e0cc8e277a4b10a0c5260bb943108bc2ee41184aa08b8282070838224e89f65d7a4ca3f28fce8b3a42e1c7933d0e0c22e0a081c209242830bb828108bc2ee08b828365984e6142422f05e82ee0fa898612a822e25a8382142422f11d822e1ed8cda74c82810fad04625d814e34088b6133893a659896a27d822e198a4ca26184761ed871235a8f921d7832200482ca0fa46630bb88b63f28fce8b3953e35487fa19882d64cf49870bb9495260c2ee55249770bb9531146c2ee1748ba28ce832e14648571c58ec50f5c8560f58c711d9c2ee46245a30bb815d0cfc33e168876525ccd02018496f5fea75a) (ReplayFast.packedGroup 6 0xb9c2ee1eb427f0bb87a5095c2ee1ea411f11083fe0a040e70fd843e0a0404b2bc9b85011ca160129cfd007c2ee4589e0a011801e03940470bb91627828046039c3260cc40470bb933e1a38e5e2b5916a4528ea231d9c622fb9166150836a31e8282040804617298522a49fa9011c2ee15082823bb8dd672391024cf868e0ac8e5e4628ad62e289c20e0953e28295ee376901620f80465308a2a0398c826f240e7270890223f814e09f40470bb885e4099c8e44082b249892660b98a32823804627c80e625a8fee3fc950e2338bba34282563ba8d46335890a0478fd50e0cb7e2ba8a4e1929c7a25a8d0292043470bb93f90ccc2ee553432f0bb9ff50c9ddee543431b22e85250b8cb2a2d3863d0a4c6e219d427f3408da508bd3662b185ae6c3421326da2d9037c2ee037954506ec8d6060e0c6149415f6618281050e6de29a80d30bb851653a40cb39f898500fc2ee91980d1007c2ee00f839a00780ca1bda6de13040cb00f801e0848e8e0fa40bb9109f6d007c2ee0e6852600f89820078986932877a05080ba05795420bb8e6e93285ca20e8ee22b48b6a44ba2b2499926225a916645a913a7d6a4e23c68d023438d06375860254f960237889ae0608876032820650c8376844806214d8b09060c2ee26b8c7e3238bba50c90360dda47a144415f0bb8e6e93285ca1e889823b884c20578ad22daa2b245891664489c8e44e818206e8c7632394320dd843a11183ba08b9c0e14d8ece2a488e108bcdd62088f120628d927f841bb0bb8ad28ac916a7d6a4ca172883a1e88876032820650c83761118eb206e42070bb80da4cf41bb20e8ad28ac916a7d688721fd916e46b91624488e6e481860a3be82763eb8d42368a0be3c2896a8468365060ddd23e881ba54f8efa38a838a1368e4d050c2ee02e94ea00789861e8803e26085263f4954639783ea130815e2da9dde06e8dd62f180e30e2920502ec2ca007a702261401f00784be2e7852602e8282323856217484aa3308ebe3ab851a0b29d2657740bb0388142340803e2608d1625a88d200780ba0e683ea39b81820b2879e7438655060c2ee26b84be53aa75214c8976167a32e23e41430bb801e06980ba05092e213984de142996608184e9050c2ee12f801e0e681a626b80ba00f898205094ea9d48532060844a75386da15290ba3759681060c4be1ed87d21c48cda22d8c668c4822d050c2ee0b782ca1e7a07a0c995e6050a28a05e84ca12040e3143801e00f8982038827e06940e30bb84be02e803e00783ea038923a9d48b9e0608292892877a1728d5a17b86261888f8624c9d4a1ed42938c0a28a0dd92063aca565060c0e239b82e217d8cde356a24a17240d30c694e9007c2ee00f839a057898214980ba13081820dd89da2b4a2b245b91ae459913a2da84be3b880d24b8801e48e827e36c8f1231d8dd62c6427f3408d16369817a25a40d30bb852600f898202e84c206089da2b4a2b245b91ae45891222da815e07f89be172827e0a48a8a2ab80d23c29eba0b395450a4debe267427f0bb89da3508d6235a9f6a36b954631d8e6e1c58ece3b18a9291c40d30bb8526276803e2608ad28ac916244889be172837645a9f5a4599c8e2da8a8a2ac8aae20d80d221d8c7612698023b38e2e383953e0d98e4e09d87220dd923a2cf8315034c2ee034933d060c2ee2768ad28ac916e46b916a7d68b6a0a096ee878871e3458d42172896a892a0a64b888360e040bb02e8182074c2ee55041830bb81c64b883464cf40bb0bb818a00f8982149877a1728a0e44891628ad954100fc2ee00f83a23ec95461498c8602e94ea0608cc64768331060c2ee00f827e26185260e88fb25518ade32182924b884e63fa85ca06081d233e832e0bd82fa362899a2689fde62b88362c288721fd8d210cbceee0c78f928fa9fdd074c2ee060803e09f89860e88fb255185260a492e23fa85ca13980ba3218eee2e781d20cb8d0217aa3ea2819fde2678b2a2d08a8a2ac8852213864a8888d2a6a69a6613198ed0cbc2ee00f83a23ec9546149829213980ba53a8e5e2b78c860cb41d30bb818200f827e26183a23ec954614982924b88fea17284e602e94ea3978ade32182f60be81d2340832f453831b1a3933d074cb522cc85262b78c861e58dd63a591da46b8dae350899a7f798ae0d7815a00e41830bb8eee0e88fb200f95461498c8609f80ba9d4831a0a489864b88fea17284e60cb91da46b8dae3508db2340818295b870a5da80c66c2830e1644183074828a010837a0608b062e08a220bd9ec90cbc2ee14994ea32183310a4c03e09f89860e88fb202e832e17282ee149954653a8d5a0a4432f0bb83a23ec803e55180ba53a8526321832e0ccca124cf432f0bb803e34b896a14991de45c9e96550431b0bb803e09f80ba9d483a23ec954653a85262b78c860a0832e7d291ca42891d64cf427f0bb83a23ec803e55180ba53a8e5e149a4ca172827e0a0910e4cf427f0bb803e149a4ca17283a23ec9546)))) (q (q (q (ReplayFast.packedGroup 6 0x71c1c601d41ab06a8075059c16601d417305c807506cc1b201d44771cc84750a9c4fe0a9416b1e8816916ace7623145432e088f50a1cdc20a145272f286dd016d9d201644630068461147cbca6e6410f217810d146c85e20b450f2178cc1132c8c214944b322c8525128c9e6149449f225852511ac89a14944532028525113c9f2149442b27b852503ec0fa14944172208525040c10214943eb32785250f0cc9614943b722385250ebcca2149438f22985250b0c8a214940ef03b8525099caea149422b2128525086c84614941fb2bc852505acb9e05a41e30e89225067c84e9444163357828104fc596965413332b852504ac4be0a0a33a1509f55047cb822f2862502fc71a18d864902cc19e069408b4419d062ba808630da29e01180be220808a67d8e123878e3a327863618a876a20683de02c84860478aba04a8b5233f8f8a15f412b0219d0602f808a67d842a3279106384863630d862a38e8e1e1da881a02c84868a7a75a220811e2ba80460f78aba725959a04a851e04c83ea15741331218652132827a1949a466a09b6e1b59bc104ad1067418aea22080460f783822ae411f30d876a01183de04c808617b40b3441808a3879d0602f99f630d8c9e20683de38e876a384862a18da75a021a29e01181060108162128846a2b8811e02c826600e411f441808a3879d0602f99f630d8c9e20683de38e80868a7876a01181062208aea2ae857e3a184ca4419d062ba896e086408b02f808630da29e7419106022905281b8c9e206871a1928be61138086414a06e7418c364418c9e20683de8a78aea011860a227408b441808630da29e92180be9d69d062ba804604185da022864a1278162047888a3258959047c3760e8a4a202c813e1a7408b0229d0602f8c363bb871a325857d022c3764419d062ba80be9d6808630da29e02287be9dfa0c610540bf4419d062ba808630da29e041838e02f881a04786762ce812a0dd80de7ce828104ad1067418aea0119052110860a31b411f7418c3644180be20680868a78aea0e3810667d8e3a11083c61329ae102fcc3644180868a79d062ba838e011810604799f638e8f3a3c9844202f9d82078812a5f38aea2308aa204ca6fa0eb9dfa13283b60319c960bda3f607ea20104ac04233c80c502fc10604799f61108f263ce910638e8c36021a29e7418aea0e3804621f845202f84b213283c204a83de2ae412b2aa877e0b0813208a40bf3ce8c6607883de33c9c965b2804204a826602f803912ccf3a0ea44533ce8e3a2ba838e15f8f8a3a184ca0eac6ea6b5421b01da3f6086411f30d9106021a29e7418aea0e381060ea8452192871a31a811d114cbe6113c66e15f43ab04180864419d0630da29e92183aa3ca8aea0e383de1138aea760895a176a22d058c162090c24201d444f441808630da29e9219d062ba838e21f96ca096844e02c813e00e444f127810608343ab2ba838e1928eee15f438f387888a3b3422b0108392083413f1db813e19d83de97341870ea8186640859a16a41870ea994d041c38e01b844e041816608a84527fa80ee061445301b8681041c1060e38061113c38e041806e1fa438f20ca0ea0e383a2221889a5fe844e1e196ca0b2828d113caea2f78be61c080de74f850e04080ee0a085421a78c8a4af827a6f8438f83a806e2f7a29e20c8be6041838e3ce9c9e38781e211384ca114444f2ba8a1616f844e040851a114c4b267b995e16c81ad0e3caea88b820b66481ad041d7fa01b8c360119106741a2e22ba88861ab8be60e3810608284521c084ca1e196ca0b2844d1c0ce1e2e1460b9cca485082c7026b3410701d849e0e88376041a2f218282090e3c6ae122849e741910601b8c368a7a2e204080ee67d838e921869e09181aa0a346af741910630d806e1ab850e04080ee0e5a6ee1e046af741910601b8c368b8804214381020e5a6ee1ab82451c2cf2a3d9470301d89d627895711b6c6da56946e72e3a70a29f46db9b789811b2c376168469b1e8828d111c7a29b3441709e9b4100dc4460a0803610599aa606468f0d285c9061c1861e046831e5866b381828d057c43a057466732180dd17ac5ea069463b0c984a9189ceee19245eb17a8611167c062308859d188c0628d2848108ee6ce0c9420f08e820d185db7e13d820f0838075182c7f2262878615043fb31083fa87946031428d9618445ef1f5828d17acd9215845d35d78b95169c5ca27081d10dcc5b60dc459f018a30612040f303c8525164c84214943bb24583b901dd03a01d42ef0bba751114c2ee114421f0bb821d163c2ee19a405b0bb805915ec2ee163454b0bb8579101c2ee101448f0bb848d150c2ee22a451b0bb8815130c2ee13041770bb817511ec2ee11e45170bba575139c2ee92444cb0bb91bd131c2ee5ff449b0bb9e4d11cc2ee1d4444b0bb9d0110fc2ee6f243f70bb87250fac2ee69643df0bba60d0eec2ee90143a30bb8b210e2c2ee1c043830bb9c990dac2ee53a43270bb8fc9) (ReplayFast.packedGroup 6 0x408781035c7662f28702234851902fc00e2f287a61d986ad023c3f200385260a7401306b800e2398b822f28282004808e02f852614f870a7e9a26e0a8905202083f600e835e098811e12340bf00481ae0038b822f280be219836e0ce839d02fc01205fa556023828206b88e62e08bca3878f263aca36a9ce823e123835e7b2811d023cbca0678641004c1ae0038bca295801222f86423bd8f660e78e1a8da86e205b817e01287f241081f61468269004c1ae00388e62e08bca1e2801214f851e1c29fa641488da23787a60fd835e1b88e1a0df81861bb85a61bc8399004c00e2f280128da90520e78865004c1ae00388e62f2835e1178eb20319c12057400f2f280be0a1800e06b80d60a0808e121a356693905210780122398eb219c9c120ff401303582820a1800e06b808e121905210780de1a88c8a2e08bca866815a23582be0058012693a35630c80be15f866e07b844e1438395023cbca018800e05281d607683de3c980be2e0817e246808e91541db035828206b80de1a8800e37589a62f2a05e47691ae9118d4207684a214382a9076c7b20e681ae13986f212a41d7052800e067ce1e0a7411f0e6811e1ad9c12661411f1398d921a4811d023c1ae955808d035c3ca03780d606b800e0a180be2698b822f2843a10888be1ec839a2d18b3a3bc904207f825e2b78c86662817a05b817e2b8824e0758a4206741d703781ae39281da30586f212e419f0b88e32206819e35c81d60aa825a0c241ff10e80be03581ae0f2904222f8ef22d1800e2f284a207f845238c8a42206998a0fa821a05f82aa0a58c5e34f448f069848e6718572678448f069859a1609b75052c1ae02f814910ec3ca00380d602f8b822f28062234891a0f78f2606b814a955a4550f2c00e38780d606b80be24840d706b800e0a180be2e08bca1218c32035837a1d9844e13f843a1238e1e1468956834841e2cd88da3ad8eb21b8844272e83ca31b86720968039123c43a1d984fe113800e0a1848606b8dd626980de3218ade2e08bca1018e9a47291da4488cc6157883a21c87f625588ca17ba02510ec766113837a0038c320a1848606b80be2f2a55e08c843a037840632183aa0e59bf2112858e0a5443b0038b822f28e1e14683bb255a0d22d4866907bc20e12381ed082d9e62ae400f0a1800e08284864148879082c0be082433b4149991047c6f2155400f2f286422198ef6047800e1d9817a21e857e01888d230d804a2e441db074953e0cc8b620ce977639698de87e834609d89861ca9fda07642871d982850e5d9526dc858615542872f2817a010426b086a18507fc8be2ce87b22f284222e08e4a8648c1672a82a902fc0be10e41f709a877e8b540d72e08bca2d0804625540bf02f9d1a03580be2e08bca07f8b463bd8eee0a1836e3b59ce609a81ae0e5854205e824e92989061b881f630c80de32184ba65e85b2681439707f80be739826a3b58ef63bb82860358dc630b84a60c28e8a8618c622f282a907fc1fe24483969738ba20a3439702f8c2e14680861f941ff84380be2e08bca99e824e05e895683488da07f80410dfcc66828994907fc28e3b58fde11f410f05e8061035c0be37189a62e08a8207f80d63c9810e392837e09b990699e88ca06b84060378dd615f8c863a691ca448855e0e583ba3b5455f561868e4d2439720e89666f38d5a39a89850dfdce602f410f02f80d63c98a862a08c327468bca24d8061035c1fe2a18a823718bca1088772739802600b801a0358c161a98c32150835e05e847e0aa84fa04340d72f28e4a28e80d507fcbca3ad8e1e3869ce6006851a035c3f215040bf2e08bca003811e0db8642159855e009801a06b837e15d80d602f857e012887a207817a0e581fe437457707e857d0dfc37e10ec766113437f2e08bca0db9e42003856600680d614683f221e410f039843a04340d706b801a00980d630787d9035c1ae1ef837e30d828221e817a04380d6323857661085ba5fb47bf2f287e630e460318081a509cc17209c47b7070824503cc7d671d865603c82291ebcc5a85747ab05e82451e9cb2a2d386491e1c466355478311386d51decbca165476f24a88291dacc4e857475f1b286211d4c28a2508481089c22601d472704b86b91c8c0a604446270188c1285744cb0f0862512cc4b204184c91c6c722264409f0b2879e027a6011c5c8d616f470305e853d1bac1c2578467707086761e8913d1b7c59210a899d1b5c17a01d46af05e851d1a7c1c6174468306a85d119dc7a20708321194c59212c462708684b1182c1fa04c91e917bc18a083422b1f5803a08a8db5176c1fa16484c916fc59226541ff07f8ddd043c1fe04342db07f91b9093c1fe0b641ef07f81ed01dc24e01d42470918075092c24a01d444f113807510ac42a01d40fb03e8075040c10201d40ef03b807505ec17a01d44ff27a807508cc23201d423708d807503dc0f601d41cb0728075070c1c201d40eb03a807506dc1b601d41bf06f8075)) (q (ReplayFast.packedGroup 6 0x90810a086838e0b08aba0a38c720b28455031c1ba2e7817a02d812624f80121d4814a2f88c022f281be080859675280c60504127052817a02d8be23008bca9b881f20498132165820206e412705ea6e205280b62f88c0206e812605e80b606e8b9e07c8c022f8816e06d8bca052a6e23e7859607e8eb2846828e01d80fa0ed8fe60678a7a0c4848a3c841bb05281ba06f94a20789b5d07cc14a05e80b60d881ba2f286da06f839a1bd808e1699b39052c14a1c58193071828d052c17a06f819205281020c6801256f8751052c1be05e81920a081f2004853e253a04a05280de1659f3907cc1be05e819201884822f29cba1b684020ca89de16941ef1d5828d078c32615f86ae0038bca38887a5076cc4e81241931029e32313858a812819225341d71a68125072c1c20a341bf05e87b60a3415b056828d06dcb262d08949067c74a02640b702d894d064c01212b41871549b5105fdf1e313a1968578eb203a8d6e99a416f1fc8c5232d414b07e84c9050d7625da8d9a5de412b21481be26540c728780c5000c0024639005047c52a14884661df8255042c10209040c319b8619029c6f6198408f2618d5a172404b336a581006c6161204017005849e11a801200d4017004801600680a60a2401b005801201e8481005c016004804a006808e118828d023c47e2f087e620a404b012806e01e801600487e6018820e0b683b20729cc5012c0160128012029803a1f9808e018882a7f182362f08bc630b80e611f83ce15a8605005c0160298012030816601840c302980c1012c082029804a030c0121f9808d012c012030a61201240c302080a602dc01201840a7309876d023c0620a2807a1c940877128856199404b08d8035011c0620a285ea08d9cba039401301180b60048326042404702980c20218c3601280b64148e6e0b78b9e0118ece81b81f22de96521d9a22a88b817a3609e5202340a702d80120308c364148046029810a3ac828e16882de2e7811e3b5a51a73995de0f1a07229182f61a2411f0e681ae81e8176602850215585c221b85322dc85da27094f5030c10a02d81ae0048c3603782ea10180c274285a2170828e81e839a2dc85320508369030c1ae10180de1b681ae37a85a214e404704280b6004859601180b641480a60218c36012811e0428eb20a38ba23aa876611080c204a87d629e8c6e1a7842d04ac16606a820d047c28e0218c36012810a02d801241480462e883260b78e6e3b3a06e04c8926244a4560218c3620a9e4614640a704280b606b8012414808630d804610c8426047a2e224a892e249891211a8042146812a05d84060128e763bf8e0a0a38ba20b280a68bb82a6174412b0a3876608c83261d58f960ea411f02d9052109810a004811e0a3812a05d9acd04ad5de0c9411f02d905206b811e1d9810227681d21a59351047c76630d80b641484320428012021810220a851a165832627689ba72b804a39b8ece561891e38283a61c6410b02d8012032c5a212a408f0238c922544013004808902dc0b630d808620a808a0dd80ca1b6810a0b181d22b687660a3812a16a814a3958e6e13183320ab89a6047414b02d80ca4418e2e0a380460218c3620a82661d983a23b3814a0e3849e1f5816601d412b4418e2e30d808620a82660e8804604a8e760b2814904ac2820da857a8cea629042c0b60dd80ca0a0810a1d98129042c08a1b6910604286aa19e93524cd915e31d89d25b8839904ac28e02d808a0328c36021910620a812a9d6816e02d910638b8c36021882a099904d04ac43e04a8f6a05bc3266b8412b04a89d26b3412b0e895aa39b9ace09e859207182f236f411f1ed81c2059975e09280ee00e410b25a86aa4d140cb02d808a0dd85960a0821e6b840c70f0862902dc3761d9817a021828e02d80ca2ad80c606d8246083875624aa352010838204282a9031c0861d98ab60088a8e05e83760e88c3601185d21a7803a07082f6031892a928811d031c0420428ae22498b7a01da2c603140cb02d83760a3876605e808601180ca2a4812a008c0221a0412b01180860dd876605e80b60328a920a3812a06d82460838e0624a88928d48b56010908a04285960aa412b01180860dd876605e80b60328a920a0821e0a383a2174803a07082f604a877a6b8412b010a56e33c8ae22f3892632f80c5032c28e0e8816e05f81aa070803a07880d204a80c9056e3561779fd902dc3760a3876605e83a20218c36011804a056816e05f81aa1f5803a02d8e2e3888e6505fc246083872211340b701183a20218c3601283762ae8ece0528c5602d851905bc0a606d820d056c28e05e8ab61fc8e6e39d8c021e4804211e832e16381b60e4414b3b384162ae411f3008bca19b85960f48191044c0a204440d726a834502fdaaa1b09b0502cc23a165408f02c8c4e02340b300485a202c408f00485a218040131d9800f0038bca05e801202381ae018a55e10197cd023c00e1b5401300380120238a5602f8e1a0358766) (ReplayFast.packedGroup 6 0x7e8449056c21a164a335041c10630980b1052cc2633880b606041431e982e23758eb293780dd00bc52e00b400300083b104dc0021ae413300084b1022c0020224107000810504ac0021674127000898d047c00209e41130008549043c00249d410b0009fc9032c0028c040c70009fa1030c0028a240bb000a24d02dc0028b440b30008d3901fc0024d14077000896901bc00255c406b3b98399010c0420da405b375827605881ad011cb5204a404377b839900ad32e971935d009cf920c940031d98001003c1ce08a4003009802a13f844e000800e2f28b8205e8016662863e255a0d221e88da38d8e2238587de037857e3218042018837601a8281010ce826ea827201883d600e8376056400300a844e000828232386da13f89a60118206010404700a844e000828232386da00989de158404317281d202ea2b5006c01a039400305e80420008046072820d011c0f698b828d010c63a00086da00a832605e84fe11389a602d9b5e1e48d7a2f483be0088d0216887ce199807d008c6ca018400300a84fe0008d8652883266d74003016802a009804213f841a008804624a893a00d80f608c89320fb8b9e23b9cc6045806e75282de15b851200084d23e181ed01bc5d6193806e1a140231b689de010802a11384fe1b6805a106802626985ca07489860238b6a33b821206281960d185a205e8062083880e340893230080f60be9cb2008a4d62a48a9e037816a243405b009802a1138282323856200a844e13f828201689de1b64043009802a13f844e0108282323806b01685621f19ad1016c5ca074871e2614043009802a1138042037859632186ca12e40430dd802601a817a010805a083813a36285a217a405b01a802a05e80420de81ae00984fe08c80762de829e01685ea78c878a7ec8d8901dc17a00a80160ee406b0b781ae2e786da00a89a624a893a30a848a01d820e01a842630080b20f9a53613b805a1c494aa52984d611b40b394c8ac101dcc2a0b78b9e0de8c0201d802a08c80263b18ac211083e6841828e0c380b101dc02a08c8c0224c892a0b78b9e00984fe94c83e604da5369518bd278c80c20c385e2110406f303818d009c0c6009817a1e4802a13f844e1b680763139f1e01b80621068626304846686584fa8a68eb210d809a03d817d01bc0c61b68076350817a31d802a13f844e2698c1e1da837606b80ca0108d0236891b645ca2b607495861bf883a01ba009032c02a03186da01d88ae009817a141820d031c02a005817a113887a0038bca38880620dd850d01dc02605e879200a801613f844e01d998a01880423078466075839a3078f0631d89a60c980c601f84c216886f63c28f0e0e8837609c85ca1399c52143a15e05b82125f68eba3168c56062a18229e811d01dcf0631d802a13f844e2698d0201d832601f80c717d80b703f84e501fc39a3c184c21bda2b6139a76d01dcc12009817a1e4802a1138b9e01d807e3ac80b632687762b080c21969e520f987a21e6826e0bf878615640b730487ae8578bd202d881e06b9206577828d02dc48a1a6825101fcc1200989620a340773048d023c189a6165850e8a68202258a2e62f482de0dd85160e68ee28ad8b6a459913a2c38f11009cc7600a84fe11389a60098d022f281da1b68db246d91728ad94aa5618d5a130861100bc5fe06b4027009802a005817a66284fe11380620108c1e63a80760e88376143a15e2f38bd231580b63ac8ebe21985fe02c8cfa11f895600b8b26191856901dc02a13f817a01098ea0188026005998a113800e01d84ee01f40b782b83e101fc6da01881ae01098ea01f83263ac80b602386fe12484e216b854d02dc5a20a385e681c817501fe0ae12a833e5289a421d39bf901dc6da06b8c1e0378596031850d009c02a005817a66284fe11380761b6810e307807e01098ea02d81ae95680260378596031e29a37a9dea2ec94a2714402701fa55a391802a13f844e32680ca3af8eae0e28296009825a08240b700a810e307844e0dd850e8578bce00a80161d8817a010a29211f407700a801605e887a00385f2018406f2c08b1500ac02a01b817a06f81e201d83e293181b2004880d01dc06e00a817a06f80b6004812500ac06e05e80c606f894e078802a642818500ac06e078807606f810a00a9b1901dc07601b81be04482e5049dd8a642815d044c06e05e81be0428d8612d81c6125410b01b81e206f83e2071a4c501dc17a2538be201b80c606f81e2049990a01d84328579b5e3159fe6528406f05e828e042824601d806e0508012188410b05e810a06f87fe091410b05e81b62538c2a122814a1ea817a042828e01d831201a8b9e03181323e48596044836210c8ebe3f941131d78111052c17a37e894e122828e1b5806a050a4e628d414302881aa877803904cc17a02d8be2300810a0318482004a6e208081261da837603241270048185042cbca02d40c704980121d4814a05e80b62f88c0206f81ba2e7866e0318b4633d865a))) (q (q (ReplayFast.packedGroup 6 0x172400700d80d607489d200c801e1b6802200180720b1402300d801e035803200880c201083321b6800a39b85ca0748ad262c808e0e687a244b85a204280e2031402300d86da34585ca23381d22748b6606982c601c916645a91027d6890a053800643680220a0400700d81d2459916e46b913a01083320028e6e2d981fa01780063b3405f00d80420cc8c760f083ae77f865a3508446023401f00d836a07480d6017806e03789d22d9801e970406f00d89d201083323ec9f2a23a864206b8dd611c8365017c03600c85ca07480d601083322f78be619b805e037a01282c8fb202381da62c81fa3b4405f00d8d0200c81d22748b6603580420cca5c245b91ae01787a20238da9017c03607489d22d9a5c2340916e46b80420cc8be62f7866e3bb8fae3508da900cc03607489d22d980763508032037a5c245b91ae80e80360da80420cc80763588d6a00c80de0748ad600286da2748b66970916a452807a017806e03587960c7407b37587de80b81ad017c03607489d22d98032037a5c245a914a45890a2010833200286da3bb836a397807635a8d621ca8f9a3e4805e54fa02206b87de190895a0b1803e7a2405f079881900cc036010833201d8d4201b805e07482c62b680327bf83561b6400737580060e6403300d89d20b18ada897916e46b80420cc8e6e35a8d62350839a3e4803207e807a1b69f8277f407b1b8878e3b08d02926403300d89d20b18ada897916e46b916672380420cca1e20a080321b89f2a54f936609d847235781ad00cc036274a25e45b91ae459913a2d986da77f912e001803231d85a2375808501dc03601b80d60108332932805e07489d22d9a5822688cfa232807682c86da0b18d1601c9166440890a053812501dc03603581d22748b660da80de002a5c200786d901bc062035405f035806e01780631d981c5017c0360748b66035806e1649e7e45b91ae45a9f5a4528ad201083322e788522a58a8a2aca4ca888884e20d89d20da83220c58b322d582c61d9a36e01380de0a0806225e8d623e48292017406f00d806a20d81d227485ca01b88ce7f3406b00d806a074406f00d85ca20d8ab207489d201083320c887a20239d9a01ad122458a2562b682c5017c0363508ab22a286da0179dfe3e48c7619580f6110406300d916e46b916644e8aae2a2839a82c86da00182ce5e2405f00d810e710404301082c5015c0362d988ce5a3405332396b1013cc8e07a40430a3803607489d22b6a25e4589e0a012898601a804249485c9012e0620e640434f0804100dc07601f834a01b4033012994202c401b04084cd002c00a00681d1004dbf61f181a5002c9aa0e680322dd89d2037a5c245a914a459913a0028f06165967226182c61d986ea0da801228440330d1801b3c1859603f400b037839a3c18d162748b76970916e46b800a0a0916a452916644e91624288ad612f98de42596720cc81ae0d183760b1813e0da82ee00c40132dd89d2970916644e8d163b88f123a49ae1002cc8a36c40073e98ee21bd80763458811000dda61228c76000820e0069cc9000c006122801266980166688bf276982320028c8e0a080ea03d828e12287561748ab21f582ca051846609f80020c199b9002d84e00599a20148232629811a054900673d80fa200828e28999ba5d7829a01e98f228a99b5001dda6001800a1039865002dda6001801261d800a5f7801661c8bf612282820408c860d4903e47090b613a986616687c685e86be3c1860e030812a1369206044988261887fa36e8dfd002c006769801261d801661c8ce621a84121168096024985e61184f695b400731d80361229da6002807a01380120158116001811a73184be0fe805e08c98d9017d8ce13d9a21015c48a769800a01e8bf6063840e6b8400b2fd848a002811a311818e10385c5002c01200284de08c8509002c0123398106017804e2fd806263585b61ee8116001800a01598a20e6806673184be0fe98aa02a84f200e98c609886c262e40630139da6122823204e9b3e16d83721ee90360029082018407b3ce8129018c0a20159922019803a0989aaa36e854618880bd017db1e08c98c9004cd9a0178012339848a76980620419b2a61c99a20888bf601e8c4668e98c901ec65e1669ac9018c01276989a608940371228035004cd9e018805e6c9801231d8035018c0ba0178d9e6c9801201889a602b807a03b80ca66b40ef04b813502ec9da273806d017cbf2218815a0178c761fd89a60c68d9e61e80ee08580ba63440ef0178d9e2fc8862056987a12199ae26980ae31d87f60c680cb03b81020a083360ae405f2188bf23669da6056987e769848a2fc8862056984e01784ea05589a631d80ca3c181323ce986e62085b60ada0f61d6903640f89d626c90d2403870668e87321cd81a2611415b08888f20149d61055d88666e804e088a101032c0ca76988622699a3a0568156057811d055d88605598d9057cd760c9415b68ea04a33e85bd04ccf920568132) (ReplayFast.packedGroup 5 0xfc00a4d4876600180364d2800e6f380c64cb802a03281fa0e68fb27ca8e6e1c3934e025862e4588c7642891223b080ba3888a7601081ad009c026031807601c8b8a970803e458917a428912243c80ba0078a7629b863256e8399003c00a1d9800600d934a01d935201c80ca26a93220e681c2015935e80487a203783da71da5c2459916a440914a012803e4cd8116651a4968ff82820308102119800209c800d012c9aa0339321001c00a4d489aa4c8876603e91624489e0a02380de016935e021934a00481c6005a2ce4d3804a4cb839a001802297d9dee0a08d427ed9335012d35203e9162016935e7828049016c00a02380de4d480fa45b91ae45e90f24599c8e03289aa4c8839a804a68682c9f2a03d8d424d3a1e201f80b20448059023d35203e916e46b916a4528ad226a93223a38c8603a9336023935e1268d42036408f4d480fa4589e0a0238399001c00a004801601e80fa45a9f5a452807232398565bb810a6c88d42340883600189a100dc42a0044007050800500ac00600a8035046c6e600d400b00286d9045c9460014113001822e00d410f0028bb5042c9ca00d410719f800503fc74600140fb7a5803503dc61e00140ef58f803503ae71e00140e38e68005036e05a00d40d78e38035032dbd200d40c72998035030c6fa00d40bf3a7800502ee09a00d40b728b803502cd22e00d40af7cc803502ac82600d40a71d08035028dd9a00d409b03f8005025e25e00d40931b18005023d72e0014087483803501fe00e00d407b1fe803501dc8ce00d40732d9803501bc6aa001406b1ac8005018c72e001405f0d08005014c34a00140471bc8005010dc6a001403b1a5800500cc73200140271cf8005008c73a001401f1f28005004c766064824605c81660a3975e00e8046381400b0a380360108f0600280320048326009801e008401300d80063458f06004994202d40330018f06014803600180321d980420e6867611d94a900cc0060108032980867d00cc0063c18051008c0360018d16066401f00d8f060028e6e007810a0088c123b3809a4d481fa2bb82760a79592067803201984ce0a040430018f0601080530c980fd010c00600d80423c1839a1bd80a659c912e47b91fe0d28abe2988ad244891ae014a09a77f934a31d842a0528651014cd4219d9bce07186dd010c34e001403300d80da014402330a80c5007ce6e7bf80c5001c0d600d81d200180420cc879e98082ca0c8806a350818a8728062)) (q (ReplayFast.packedGroup 4 0x39f8600094fe037828e00f8a0a289807a0a7a28e00d958600c94aa07087a2877a62e90b806608340330018e5e0ac84be356811a010883e31d8c8a0a0837604080e67f5981e11699b100bc006003800253f80de00a802e01a991500bc0063759f8653f803e03782760b5802e42891ca925a36e0a08102043981628a8016604402f001827637580de39782b201a86329cd802d00ac0620e640030a3800601480020278011000c0060028eee81c8d4200f800e7e180de56180423218006002800e0379f8600f8eee81c8d42561804231d879e00a828201394aa78c804a340800218d80ae0e68c6606280320b4404b002800600a82821e7800e0379f8600f8eee81c8d42561804231d804e0128399013c1023f781c28ea82fa0de80f1012d4aa04880320dd85ce01181ad010c00601a8dae46891aa448914a78980a100ac00a001803e00380de01a9f863bb828e322802a81c403f2698012047402b3508dae46891b646a912245c911245280963a88a7201380a2009c036561400f0028fb2026400700289aa1d993224d480ca01c800600d934a003932e00a80269a180de970916244880a60629231009c76600180360039bce4d4934a4cb80ca4cd803e00980dd) (ReplayFast.packedGroup 3 0x37806a9e99f5231d8019003c00a0dd876600095aa0fb828e0c0860e3a38e222b3a33218285360d680ee1e582720779585000c0060178006014800a001800200f800e037806a7e18eee53f82b2397802a00480e202f91ca47390a272386320e680461b486ce06b801600b959202a80d6009402f0028e3a00d4017002803e1fd801602d9b3e38e9591004c00253f809a0a3802a00f802e00c801602080126c1a62e5618f9252a8d5a6ce4033002800600b800e00094fe0379f863758e5e00f806a3bb803656480326b24037001800a01a8b7e78e864a0998d02321914d00cc006))))) (q (q (ReplayFast.packedGroup 2 0xc006014800256a4017003800209f8091004c00215f8099003c006014839a001800a0a38002003876600f95aa0a0802201b86ea74494aa97d9596486922203791ae43c8dae878801e31d81fa01181ae38891e9003c00600381ae00e8046138400f001800256a8ee600887660039f86) (ReplayFast.packedGroup 1 0x1481060018002003839a0148012005828e03494aa0aca67677b81c206b92165d790aa03f852e0028e2217e85fe02283862eb401712f8015)) (ReplayFast.packedGroup 0 0x1805e001800e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  intro h14 h16 h22 h24 h56 h64 h76 h78 h81 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30117 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 5 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z998,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),Z998,Z998⟩,⟨Z1755,(zp false [3,18,51] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.1.2.1,(zp false [29,30,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z186,(zb 33 5 (by decide)),Z186,Z186⟩,⟨Z1189,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78),Z1189,Z1189⟩,⟨Z1965,(zp false [9,17,39] [] 0 0 (by decide)),Z1965,Z1965⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z354,(zb 61 4 (by decide)),Z354,Z354⟩,⟨(R Z1357 u92 92),(zp true [19,25,31] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [17,39,57] [] 0 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩,⟨⟨Z724,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z724,Z724⟩,⟨(R Z1541 u22 22),(zp false [9,53] [40] 1 0 (by decide)),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨bk45.1.2.2.2.1,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 17 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 41 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1276,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1276,Z1276⟩,⟨Z1988,(zp false [9,24,57] [] 0 0 (by decide)),Z1988,Z1988⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z402 u88 88),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1398,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1398,Z1398⟩,⟨Z2197,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2197,Z2197⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1578,(R (R (R (zp false [23,27] [40] 1 0 (by decide)) u24 24) u88 88) u92 92),Z1578,Z1578⟩,⟨bk109.1.2.1.2.2.2,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 1 [63,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 24 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1126,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1126,Z1126⟩,⟨Z1866,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z1866,Z1866⟩,(zu 51 0 [50,59,35] (by decide))⟩,⟨⟨(R Z295 u78 78),(zb 48 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1312,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1312,Z1312⟩,⟨Z2034,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2034,Z2034⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨Z475,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),Z475,Z475⟩,⟨Z1420,(zp true [26,31,37] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z923,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u22 22) u76 76),Z923,Z923⟩,⟨Z1604,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),Z1604,Z1604⟩,⟨bk109.2.1.2.1.2,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 28 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1159,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨Z1888,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1888,Z1888⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨Z334,(zb 57 3 (by decide)),Z334,Z334⟩,⟨Z1328,(zp true [14,19,31] [] 0 0 (by decide)),Z1328,Z1328⟩,⟨(R u56 Z2057 56),(zp false [17,24,29] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u76 76) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1467,(zp false [5,9] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.2,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z970,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u76 76) u112 112),Z970,Z970⟩,⟨(R u16 Z1631 16),(zp false [29,33] [40] 1 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 6 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1005,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78),Z1005,Z1005⟩,⟨Z1770,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1770,Z1770⟩,⟨bk113.1.2.2.1.1,(zp false [29,33,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z191 u76 76),(zb 35 4 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1193,(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1193,Z1193⟩,⟨Z1970,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1970,Z1970⟩,(R u56 (zu 53 0 [55,49,37] (by decide)) 56)⟩,⟨⟨Z360,(zb 62 1 (by decide)),Z360,Z360⟩,⟨Z1361,(zp true [19,26,31] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [18,20,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨Z767,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z767,Z767⟩,⟨Z1558,(zp false [17,24] [46] 0 1 (by decide)),Z1558,Z1558⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 18 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1063 u22 22),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(zb 42 4 (by decide)),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1290,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1290,Z1290⟩,⟨Z1993,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z1993,Z1993⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u22 22) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1407 u92 92),(zp true [25,26,31] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2203,(zp false [18,29,51] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u76 76) u78 78) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1582,(R (R (zp false [23,30] [40] 1 0 (by decide)) u24 24) u88 88),Z1582,Z1582⟩,⟨bk109.1.2.1.1.2,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 25 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1131,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1131,Z1131⟩,⟨Z1874,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),Z1874,Z1874⟩,(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨Z310,(zb 52 1 (by decide)),Z310,Z310⟩,⟨Z1316,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1316,Z1316⟩,⟨Z2043,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2043,Z2043⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨Z505,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z505,Z505⟩,⟨Z1424,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z1424,Z1424⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R Z932 u81 81),(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1608,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 29 3 (by decide)),Z159,Z159⟩,⟨Z1163,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z1163,Z1163⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,bk49.2.2.1.2.1⟩,⟨⟨Z341,(zb 59 2 (by decide)),Z341,Z341⟩,⟨Z1339,(zp true [14,22,62] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨(R u56 Z2063 56),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z559 u76 76),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1473,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1473,Z1473⟩,⟨bk43.2.1.2.2.2.1,(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z980,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),Z980,Z980⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(zp false [33,57] [40] 1 0 (by decide)),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk113.1.1.2.2.1,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1015 u24 24),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1778,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1778,Z1778⟩,⟨bk113.1.2.2.2.2.1,(zp false [29,39,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1197 u88 88),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,(R (R (zp false [9,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1976,Z1976⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨(R u16 Z368 16),(zb 62 5 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1365,(R (zp true [19,28,61] [] 0 0 (by decide)) u93 93),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1569 u78 78) u93 93),(zp false [17,57] [40] 1 0 (by decide)),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 19 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1068,(R (R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u93 93),Z1068,Z1068⟩,⟨Z1849,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1849,Z1849⟩,bk113.2.1.1.2.1⟩,⟨⟨(R (R Z273 u14 14) u22 22),(zb 47 0 (by decide)),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R Z1304 u81 81),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2009,(zp false [9,29,39] [] 0 0 (by decide)),Z2009,Z2009⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1411 u92 92),(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z883,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z883,Z883⟩,⟨Z1586,(R (R (zp false [23,39] [40] 1 0 (by decide)) u24 24) u88 88),Z1586,Z1586⟩,⟨bk45.2.2.1.1.2.1,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 26 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1141,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z1141,Z1141⟩,⟨Z1878,(R (R (zp false [6,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z1878,Z1878⟩,(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z324,(zb 55 0 (by decide)),Z324,Z324⟩,⟨Z1320,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1320,Z1320⟩,⟨Z2048,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2048,Z2048⟩,(R (R u56 (zl 55 0 [54,53,51,63,39] (by decide)) 56) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1428,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1428,Z1428⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z941,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u112 112),Z941,Z941⟩,⟨Z1618,(zp false [24,57] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z163,(zb 31 1 (by decide)),Z163,Z163⟩,⟨Z1167,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z1167,Z1167⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z345,(zb 59 5 (by decide)),Z345,Z345⟩,⟨Z1343,(zp true [14,26,62] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨(R u56 Z2069 56),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1489,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1489,Z1489⟩,⟨bk43.2.1.1.2.2.1,(R (R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R Z985 u81 81),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 14 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1031,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78),Z1031,Z1031⟩,⟨Z1782,(zp false [3,29,39] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.2,(zp false [29,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 41 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1255,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),Z1255,Z1255⟩,⟨Z1983,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z1983,Z1983⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z386,(R (R (zp true [11,21] [32] 0 1 (by decide)) u22 22) u76 76),Z386,Z386⟩,⟨Z1383,(zp true [19,38,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2177,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2177,Z2177⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1574,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1574,Z1574⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 20 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1858,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1858,Z1858⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z285,(zb 47 4 (by decide)),Z285,Z285⟩,⟨Z1308,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1308,Z1308⟩,⟨Z2021,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z2021,Z2021⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z455,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),Z455,Z455⟩,⟨Z1416,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Z1416,Z1416⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R Z908 u22 22),(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1590,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),Z1590,Z1590⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 26 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1145 u88 88),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1884,(zp false [6,18,54] [] 0 0 (by decide)),Z1884,Z1884⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨Z330,(m.conC 9 (by decide)),Z330,Z330⟩,⟨Z1324,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78),Z1324,Z1324⟩,⟨(R u56 Z2052 56),(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R u56 (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) 56) u64 64)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1432,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1432,Z1432⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨Z960,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z960,Z960⟩,⟨(R Z1624 u93 93),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨Z177,(zb 31 5 (by decide)),Z177,Z177⟩,⟨Z1185,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨Z1956,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1956,Z1956⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z350,(zb 61 1 (by decide)),Z350,Z350⟩,⟨Z1353,(zp true [14,31,62] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2088,(zp false [17,29,39] [] 0 0 (by decide)),Z2088,Z2088⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1520,(zp false [9,24] [40] 1 0 (by decide)),Z1520,Z1520⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z991,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 5 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z999,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z999,Z999⟩,⟨Z1756,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z1756,Z1756⟩,⟨bk49.1.2.2.2.2.2,(zp false [29,30,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z188 u76 76),(zb 35 1 (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1190,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z1966,(zp false [9,17,57] [] 0 0 (by decide)),Z1966,Z1966⟩,(R u56 (zu 53 0 [52,55,61] (by decide)) 56)⟩,⟨⟨(R u16 Z355 16),(zb 61 5 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1358,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1358,Z1358⟩,⟨(R (R Z2101 u112 112) u120 120),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1544 u14 14) u22 22),(zp false [9,57] [40] 1 0 (by decide)),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [23,30,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 42 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1279,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78),Z1279,Z1279⟩,⟨Z1990,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z1990,Z1990⟩,(R u56 (zu 54 0 [55,52,38] (by decide)) 56)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1399,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1399,Z1399⟩,⟨Z2198,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2198,Z2198⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1579,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88) u92 92),Z1579,Z1579⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 1 [63,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 24 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1127,(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1127,Z1127⟩,⟨Z1867,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1867,Z1867⟩,(R u56 (zu 51 0 [55,59,35] (by decide)) 56)⟩,⟨⟨(R Z298 u78 78),(zb 48 2 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1313,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1313,Z1313⟩,⟨Z2035,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2035,Z2035⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1421,(zp true [26,31,59] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z926,(R (R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u76 76) u112 112),Z926,Z926⟩,⟨Z1605,(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),Z1605,Z1605⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [24,29,30] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 28 5 (by decide)),Z139,Z139⟩,⟨Z1160,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨Z1889,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1889,Z1889⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨Z335,(m.conC 2 (by decide)),Z335,Z335⟩,⟨Z1329,(zp true [14,22,26] [] 0 0 (by decide)),Z1329,Z1329⟩,⟨(R u56 Z2059 56),(zp false [17,24,53] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1468,(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1468,Z1468⟩,⟨bk43.2.1.2.1.2.1,(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨Z971,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z971,Z971⟩,⟨(R u16 Z1637 16),(zp false [29,54] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 8 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1009,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z1009,Z1009⟩,⟨Z1772,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(zb 37 1 (by decide)),Z194,Z194⟩,⟨Z1194,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1194,Z1194⟩,⟨Z1972,(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1972,Z1972⟩,(R u56 (zu 53 0 [55,61,37] (by decide)) 56)⟩,⟨⟨(R u16 Z362 16),(zb 62 2 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1362,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R Z772 u80 80),(zp true [7,35,37] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1560,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1560,Z1560⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1064 u22 22),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk107.1.2.1.1.1,(zp false [5,17,51] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,bk113.2.1.2.1.2.1⟩,⟨⟨(R Z269 u14 14),(zb 44 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1296,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1296,Z1296⟩,⟨Z1994,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z1994,Z1994⟩,(R u56 (zu 54 0 [55,62,22] (by decide)) 56)⟩,⟨⟨Z429,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z429,Z429⟩,⟨(R Z1408 u92 92),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2204,(zp false [18,29,54] [] 0 0 (by decide)),Z2204,Z2204⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1583,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),Z1583,Z1583⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 25 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1138,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z1138,Z1138⟩,⟨Z1875,(zp false [5,30,39] [] 0 0 (by decide)),Z1875,Z1875⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z320,(zb 53 2 (by decide)),Z320,Z320⟩,⟨Z1317,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78),Z1317,Z1317⟩,⟨Z2044,(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2044,Z2044⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1425,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1425,Z1425⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R Z933 u81 81),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1615,(zp false [24,29] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [24,30,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 29 4 (by decide)),Z160,Z160⟩,⟨Z1164,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [6,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zl 52 0 [53,54,60,36,20] (by decide))⟩,⟨⟨Z342,(m.conC 8 (by decide)),Z342,Z342⟩,⟨Z1340,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1340,Z1340⟩,⟨(R u56 Z2065 56),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1477,(zp false [5,29] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.2.2,(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z981,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z981,Z981⟩,⟨(R (R Z1674 u80 80) u92 92),(zp false [53,57] [40] 1 0 (by decide)),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 11 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1018,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78),Z1018,Z1018⟩,⟨Z1779,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1779,Z1779⟩,⟨bk113.1.2.2.2.1,(zp false [29,51,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 38 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1198 u88 88),(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1980,(R (R (zp false [9,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1980,Z1980⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1371,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1371,Z1371⟩,⟨Z2155,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2155,Z2155⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z776,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z776,Z776⟩,⟨(R (R Z1570 u78 78) u93 93),(zp false [17,57] [46] 0 1 (by decide)),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 20 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1071,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1071,Z1071⟩,⟨Z1850,(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1850,Z1850⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z276,(zb 47 1 (by decide)),Z276,Z276⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2017,(zp false [9,29,57] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.2,(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1412,(zp true [25,31,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.1.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk43.2.2.1.2.2.1⟩,⟨⟨(R Z904 u22 22),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1587,(R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u88 88),Z1587,Z1587⟩,⟨bk45.2.2.1.1.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 26 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1142 u88 88),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1879,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1879,Z1879⟩,(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨Z325,(zb 55 1 (by decide)),Z325,Z325⟩,⟨Z1321,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1321,Z1321⟩,⟨Z2049,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2049,Z2049⟩,(R (R u56 (R (zl 55 0 [54,53,51,63,23] (by decide)) u24 24) 56) u64 64)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1429,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1429,Z1429⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [23,24,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z957,(R (zp true [11,25,59] [] 0 0 (by decide)) u76 76),Z957,Z957⟩,⟨(R Z1620 u93 93),(zp false [24,57] [46] 0 1 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R Z2456 u64 64),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 31 2 (by decide)),Z164,Z164⟩,⟨Z1168,(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1168,Z1168⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk113.2.2.1.1.1⟩,⟨⟨Z346,(m.conC 0 (by decide)),Z346,Z346⟩,⟨Z1350,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1350,Z1350⟩,⟨Z2076,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2076,Z2076⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z589,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z589,Z589⟩,⟨Z1490,(zp false [9,17] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R Z986 u81 81),(R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,9,20] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 17 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1784,(zp false [3,29,51] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 41 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1258,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),Z1258,Z1258⟩,⟨Z1984,(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1984,Z1984⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨Z392,(R (zp true [11,25] [32] 0 1 (by decide)) u76 76),Z392,Z392⟩,⟨Z1384,(zp true [19,61,62] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨Z2178,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2178,Z2178⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1575,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1575,Z1575⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 61 1 [60,57,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 20 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1091 u81 81),(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1862,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1862,Z1862⟩,(m.sepC 51 (by decide))⟩,⟨⟨Z286,(m.conC 10 (by decide)),Z286,Z286⟩,⟨Z1309,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78),Z1309,Z1309⟩,⟨Z2023,(zp false [9,39,57] [] 0 0 (by decide)),Z2023,Z2023⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z459,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),Z459,Z459⟩,⟨Z1417,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1417,Z1417⟩,⟨bk43.1.2.1.2.2.1,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z920,(R (zp true [11,19,59] [] 0 0 (by decide)) u76 76),Z920,Z920⟩,⟨Z1591,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),Z1591,Z1591⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 27 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1146,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),Z1146,Z1146⟩,⟨Z1885,(zp false [6,20,29] [] 0 0 (by decide)),Z1885,Z1885⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120)⟩,⟨⟨Z331,(zb 55 4 (by decide)),Z331,Z331⟩,⟨Z1325,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1325,Z1325⟩,⟨Z2054,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2054,Z2054⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u76 76) u78 78),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1433,(R (R (zp false [3,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1433,Z1433⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [23,24,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 59 1 [57,63,43] (by decide))⟩,⟨⟨Z967,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z967,Z967⟩,⟨Z1625,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1625,Z1625⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨Z179,(m.conC 11 (by decide)),Z179,Z179⟩,⟨Z1186,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z1959,(zp false [9,17,24] [] 0 0 (by decide)),Z1959,Z1959⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z351,(m.conC 7 (by decide)),Z351,Z351⟩,⟨(R Z1354 u92 92),(zp true [14,38,62] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [17,29,51] [] 0 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1523,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1523,Z1523⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,bk109.2.2.2.1.1⟩,⟨⟨Z992,(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z992,Z992⟩,⟨Z1731,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1731,Z1731⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 5 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1003,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z1003,Z1003⟩,⟨Z1768,(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1768,Z1768⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z189 u76 76),(zb 35 2 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1191,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z1967,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z1967,Z1967⟩,(R u56 (zu 53 0 [52,55,37] (by decide)) 56)⟩,⟨⟨Z357,(zb 62 0 (by decide)),Z357,Z357⟩,⟨(R Z1359 u92 92),(zp true [19,25,59] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z750,(zp true [7,19,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 18 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1042,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78),Z1042,Z1042⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.1,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z244,(zb 42 2 (by decide)),Z244,Z244⟩,⟨Z1283,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),Z1283,Z1283⟩,⟨Z1991,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z1991,Z1991⟩,(R u56 (zu 54 0 [55,52,22] (by decide)) 56)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1401,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1401,Z1401⟩,⟨Z2201,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2201,Z2201⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1580,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1580,Z1580⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩⟩,⟨⟨⟨Z87,(zb 24 3 (by decide)),Z87,Z87⟩,⟨Z1128,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z1128,Z1128⟩,⟨Z1869,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z1869,Z1869⟩,(R u56 (zu 51 0 [55,59,19] (by decide)) 56)⟩,⟨⟨Z300,(zb 48 4 (by decide)),Z300,Z300⟩,⟨Z1314,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z1314,Z1314⟩,⟨Z2038,(zp false [17,18,29] [] 0 0 (by decide)),Z2038,Z2038⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1422,(zp true [26,31,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z927,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u76 76),Z927,Z927⟩,⟨Z1606,(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u64 64) u88 88),Z1606,Z1606⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [24,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 29 0 (by decide)),Z141,Z141⟩,⟨Z1161,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨Z1890,(R (R (zp false [6,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1890,Z1890⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z336,(zb 59 0 (by decide)),Z336,Z336⟩,⟨Z1330,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1330,Z1330⟩,⟨Z2060,(zp false [17,24,54] [] 0 0 (by decide)),Z2060,Z2060⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1471,(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1471,Z1471⟩,⟨bk43.2.1.2.2.1.1,(R (R (R (zp false [23,27,33] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨Z972,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),Z972,Z972⟩,⟨(R (R Z1647 u24 24) u64 64),(zp false [29,57] [40] 1 0 (by decide)),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 9 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1010 u24 24),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1774,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1774,Z1774⟩,⟨bk113.1.2.1.2.2.2,(zp false [29,39,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 3 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1195 u88 88),(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1973,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1973,Z1973⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22)⟩,⟨⟨(R u16 Z364 16),(zb 62 3 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1363,(zp true [19,26,59] [] 0 0 (by decide)),Z1363,Z1363⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1563,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1563,Z1563⟩,⟨bk45.2.1.1.2.2.2,(R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 19 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1065 u22 22),(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1833,(zp false [5,17,54] [] 0 0 (by decide)),Z1833,Z1833⟩,bk113.2.1.2.1.1⟩,⟨⟨(R (R Z271 u14 14) u22 22),(zb 44 1 (by decide)),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z1995,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z1995,Z1995⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1409 u92 92),(zp true [25,26,59] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2205,(zp false [18,30,54] [] 0 0 (by decide)),Z2205,Z2205⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1584,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 25 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1139,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z1139,Z1139⟩,⟨Z1876,(zp false [5,30,51] [] 0 0 (by decide)),Z1876,Z1876⟩,(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨Z321,(zb 53 4 (by decide)),Z321,Z321⟩,⟨Z1318,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1318,Z1318⟩,⟨Z2046,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2046,Z2046⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(zp true [19,62] [32] 0 1 (by decide)),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1426,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1426,Z1426⟩,⟨bk107.1.2.2.1.2.2,(zp false [20,39,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨(R Z934 u81 81),(R (zp true [11,25,26] [] 0 0 (by decide)) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1616,(zp false [24,33] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z161,(m.conC 5 (by decide)),Z161,Z161⟩,⟨Z1165,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk113.2.2.1.2.1⟩,⟨⟨Z343,(zb 59 3 (by decide)),Z343,Z343⟩,⟨Z1341,(zp true [14,26,31] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨(R u56 Z2066 56),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1487,(zp false [5,57] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk43.2.1.2.2.1.2,(R (R (R (zp false [23,27,54] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z983 u81 81),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.2.1.1.1,(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 11 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1019,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78),Z1019,Z1019⟩,⟨Z1780,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.2,(zp false [29,51,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 38 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1199 u88 88),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1981,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1981,Z1981⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Z380,(R (R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u76 76) u78 78),Z380,Z380⟩,⟨Z1381,(zp true [19,31,59] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2175,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2175,Z2175⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u76 76) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1572,(R (R (zp false [18,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1572,Z1572⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [23,33,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 61 1 [60,63,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 20 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1072,(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1072,Z1072⟩,⟨Z1853,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1853,Z1853⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z277,(zb 47 2 (by decide)),Z277,Z277⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2018,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z2018,Z2018⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1414,(zp true [25,41,61] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk43.1.2.2.2.1.1,(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z905 u22 22),(R (zp true [11,19,25] [] 0 0 (by decide)) u76 76),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1588,(R (R (zp false [23,51] [40] 1 0 (by decide)) u24 24) u88 88),Z1588,Z1588⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 26 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1143 u88 88),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1880,(R (R (zp false [6,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1880,Z1880⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨Z328,(zb 55 2 (by decide)),Z328,Z328⟩,⟨Z1322,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1322,Z1322⟩,⟨Z2050,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2050,Z2050⟩,(R (R u56 (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) 56) u64 64)⟩,⟨⟨Z512,(zp true [31,41] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1430,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1430,Z1430⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [23,24,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨Z958,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z958,Z958⟩,⟨(R Z1621 u93 93),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 31 3 (by decide)),Z173,Z173⟩,⟨(R Z1173 u24 24),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1939,(zp false [6,29,30] [] 0 0 (by decide)),Z1939,Z1939⟩,bk113.2.2.2.1.1⟩,⟨⟨Z347,(m.conC 1 (by decide)),Z347,Z347⟩,⟨Z1351,(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),Z1351,Z1351⟩,⟨Z2079,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2079,Z2079⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨Z618,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z618,Z618⟩,⟨Z1491,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1491,Z1491⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,9,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 17 2 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2574,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z2574,Z2574⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1266,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),Z1266,Z1266⟩,⟨Z1985,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z1985,Z1985⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1385,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u93 93),Z1385,Z1385⟩,⟨Z2195,(zp false [18,24,54] [] 0 0 (by decide)),Z2195,Z2195⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u76 76) u78 78) u93 93),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1576,(R (R (zp false [23,24] [40] 1 0 (by decide)) u24 24) u88 88),Z1576,Z1576⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 20 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u112 112),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1863,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1863,Z1863⟩,(R u56 (zu 51 0 [50,55,59] (by decide)) 56)⟩,⟨⟨Z289,(zb 47 5 (by decide)),Z289,Z289⟩,⟨Z1310,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),Z1310,Z1310⟩,⟨Z2028,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z2028,Z2028⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨Z463,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),Z463,Z463⟩,⟨Z1418,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1418,Z1418⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,24,54] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk107.2.2.2.1.1⟩,⟨⟨Z921,(R (R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u76 76) u93 93),Z921,Z921⟩,⟨Z1592,(R (R (zp false [23,54] [40] 1 0 (by decide)) u24 24) u88 88),Z1592,Z1592⟩,⟨bk109.2.1.2.2.1,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 28 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1147 u88 88),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1886,(R (R (zp false [6,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1886,Z1886⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨Z332,(zb 56 0 (by decide)),Z332,Z332⟩,⟨Z1326,(zp true [14,19,22] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R u56 Z2055 56),(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,bk49.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1434,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1434,Z1434⟩,⟨(R u107 Z2241 107),(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z968,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z968,Z968⟩,⟨Z1626,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z1626,Z1626⟩,⟨(R u49 Z2505 49),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z180,(zb 33 2 (by decide)),Z180,Z180⟩,⟨Z1187,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z1962,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z1962,Z1962⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z352,(zb 61 2 (by decide)),Z352,Z352⟩,⟨(R Z1355 u92 92),(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2097 u112 112),(zp false [17,29,54] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1526,(zp false [9,29] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z993,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),Z993,Z993⟩,⟨Z1742,(zp false [3,17,51] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 6 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1004,Z1004⟩,⟨Z1769,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1769,Z1769⟩,⟨bk49.1.2.1.1.2.2,(zp false [29,33,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z190,(zb 35 3 (by decide)),Z190,Z190⟩,⟨Z1192,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1192,Z1192⟩,⟨Z1969,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z1969,Z1969⟩,(R u56 (zu 53 0 [55,49,61] (by decide)) 56)⟩,⟨⟨(R u16 Z358 16),(m.conC 6 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1360,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [18,20,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z764,(zp true [7,31,35] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1556,(zp false [17,24] [40] 1 0 (by decide)),Z1556,Z1556⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 61 0 [53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 18 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1057,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78),Z1057,Z1057⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z247,(zb 42 3 (by decide)),Z247,Z247⟩,⟨Z1284,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1284,Z1284⟩,⟨Z1992,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z1992,Z1992⟩,(R u56 (zu 54 0 [55,50,22] (by decide)) 56)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1404,(zp true [22,31,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨Z2202,(zp false [18,29,30] [] 0 0 (by decide)),Z2202,Z2202⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R u16 Z797 16),(R (R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1581,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),Z1581,Z1581⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩⟩,⟨⟨⟨Z88,(zb 25 0 (by decide)),Z88,Z88⟩,⟨Z1130,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z1130,Z1130⟩,⟨Z1873,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z1873,Z1873⟩,(R u56 (zu 51 0 [55,35,19] (by decide)) 56)⟩,⟨⟨Z309,(zb 48 5 (by decide)),Z309,Z309⟩,⟨Z1315,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1315,Z1315⟩,⟨Z2041,(zp false [17,18,51] [] 0 0 (by decide)),Z2041,Z2041⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z495,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z495,Z495⟩,⟨Z1423,(zp true [26,38,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.1.1,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z930 u81 81),(R (R (zp true [11,21,62] [] 0 0 (by decide)) u22 22) u76 76),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1607,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1607,Z1607⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [24,29,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨Z158,(zb 29 2 (by decide)),Z158,Z158⟩,⟨Z1162,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1162,Z1162⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z340,(zb 59 1 (by decide)),Z340,Z340⟩,⟨Z1338,(zp true [14,22,31] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨(R u56 Z2061 56),(zp false [17,24,57] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1472,(zp false [5,24] [40] 1 0 (by decide)),Z1472,Z1472⟩,⟨bk43.2.1.2.1.1,(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z979,(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),Z979,Z979⟩,⟨Z1655,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z1655,Z1655⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1014 u24 24),(R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1775,(R (R (zp false [3,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1775,Z1775⟩,⟨bk113.1.2.1.2.2.1,(zp false [29,39,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 37 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1196 u88 88),(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R (R (zp false [9,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1975,Z1975⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨Z366,(zb 62 4 (by decide)),Z366,Z366⟩,⟨Z1364,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1364,Z1364⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1568 u78 78) u93 93),(zp false [17,29] [40] 1 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2312 45),(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 19 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1067 u22 22),(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1837,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1837,Z1837⟩,bk113.2.1.1.2.2.1⟩,⟨⟨(R (R Z272 u14 14) u22 22),(m.conC 4 (by decide)),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z1996,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z1996,Z1996⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1410 u92 92),(zp true [25,31,37] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2206,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z2206,Z2206⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1585,(R (R (zp false [23,33] [46] 0 1 (by decide)) u24 24) u88 88),Z1585,Z1585⟩,⟨Z2329,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2329,Z2329⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 25 5 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1140,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z1140,Z1140⟩,⟨Z1877,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),Z1877,Z1877⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨Z323,(m.conC 3 (by decide)),Z323,Z323⟩,⟨Z1319,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1319,Z1319⟩,⟨Z2047,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2047,Z2047⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(zp true [22,41] [32] 0 1 (by decide)),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1427,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1427,Z1427⟩,⟨bk107.1.2.2.1.1,(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨Z936,(R (zp true [11,25,31] [] 0 0 (by decide)) u76 76),Z936,Z936⟩,⟨Z1617,(zp false [24,53] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨Z162,(zb 31 0 (by decide)),Z162,Z162⟩,⟨Z1166,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),Z1166,Z1166⟩,⟨bk109.1.1.2.1.2,(zp false [6,24,54] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z344,(zb 59 4 (by decide)),Z344,Z344⟩,⟨Z1342,(zp true [14,26,38] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨(R u56 Z2068 56),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨Z579,(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z579,Z579⟩,⟨Z1488,(R (R (zp false [6,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1488,Z1488⟩,⟨bk43.2.1.1.2.2.2,(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R Z984 u81 81),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 14 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1025,(R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1025,Z1025⟩,⟨Z1781,(zp false [3,29,33] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 38 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1254,(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1254,Z1254⟩,⟨Z1982,(R (R (zp false [9,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1982,Z1982⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨Z383,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),Z383,Z383⟩,⟨Z1382,(zp true [19,38,61] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2176,(R (R (zp false [18,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2176,Z2176⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1573,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1573,Z1573⟩,⟨bk109.2.1.1.1.1,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 1 [60,63,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 20 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1078,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1078,Z1078⟩,⟨Z1856,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1856,Z1856⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z283,(zb 47 3 (by decide)),Z283,Z283⟩,⟨Z1307,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),Z1307,Z1307⟩,⟨Z2020,(zp false [9,30,54] [] 0 0 (by decide)),Z2020,Z2020⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1415,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1415,Z1415⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R Z906 u22 22),(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1589,(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),Z1589,Z1589⟩,⟨bk45.2.1.2.2.1,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 26 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1144 u88 88),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1882,(zp false [6,18,29] [] 0 0 (by decide)),Z1882,Z1882⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨Z329,(zb 55 3 (by decide)),Z329,Z329⟩,⟨Z1323,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78),Z1323,Z1323⟩,⟨Z2051,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2051,Z2051⟩,(R (R u56 (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) 56) u64 64)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1431,(zp true [35,38,41] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨Z959,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),Z959,Z959⟩,⟨(R Z1622 u93 93),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk49.1.1.1.2.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z174,(zb 31 4 (by decide)),Z174,Z174⟩,⟨Z1174,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1174,Z1174⟩,⟨Z1943,(zp false [6,39,51] [] 0 0 (by decide)),Z1943,Z1943⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z349,(zb 61 0 (by decide)),Z349,Z349⟩,⟨Z1352,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1352,Z1352⟩,⟨Z2082,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2082,Z2082⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1519,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1519,Z1519⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z989,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),Z989,Z989⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,9,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.1,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 17 3 (by decide)),Z35,Z35⟩,⟨(R Z1038 u88 88),(R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨bk43.1.1.2.2.2.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2575,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 41 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1275,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),Z1275,Z1275⟩,⟨Z1986,(zp false [9,24,29] [] 0 0 (by decide)),Z1986,Z1986⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120)⟩,⟨⟨(R Z401 u80 80),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1397,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1397,Z1397⟩,⟨Z2196,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2196,Z2196⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1577,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),Z1577,Z1577⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [23,39,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zu 61 1 [63,57,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 22 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1864,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1864,Z1864⟩,(R u56 (zu 51 0 [50,55,35] (by decide)) 56)⟩,⟨⟨Z292,(zb 48 0 (by decide)),Z292,Z292⟩,⟨Z1311,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z1311,Z1311⟩,⟨Z2032,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),Z2032,Z2032⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨Z474,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),Z474,Z474⟩,⟨Z1419,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z922,(R (R (zp true [11,21,35] [] 0 0 (by decide)) u22 22) u76 76),Z922,Z922⟩,⟨Z1603,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),Z1603,Z1603⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 28 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1148,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1148,Z1148⟩,⟨Z1887,(R (R (R (zp false [6,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1887,Z1887⟩,(zl 51 1 [50,49,59,35,19] (by decide))⟩,⟨⟨Z333,(zb 57 2 (by decide)),Z333,Z333⟩,⟨Z1327,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1327,Z1327⟩,⟨Z2056,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2056,Z2056⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u76 76),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1435,(zp false [3,29] [40] 1 0 (by decide)),Z1435,Z1435⟩,⟨Z2242,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2242,Z2242⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨Z969,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z969,Z969⟩,⟨(R u16 Z1628 16),(zp false [29,30] [40] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨Z183,(zb 33 3 (by decide)),Z183,Z183⟩,⟨Z1188,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1188,Z1188⟩,⟨Z1964,(zp false [9,17,29] [] 0 0 (by decide)),Z1964,Z1964⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z353,(zb 61 3 (by decide)),Z353,Z353⟩,⟨(R Z1356 u92 92),(zp true [19,22,62] [] 0 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [17,29,57] [] 0 0 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1532,(zp false [9,33] [40] 1 0 (by decide)),Z1532,Z1532⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z997,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z997,Z997⟩,⟨Z1754,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 5 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

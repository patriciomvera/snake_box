import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s28945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 136349643374616) (lf 31338833174565) (lf 31338833174565)) (node (lf 132505178595529) (lf 138552290541646) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 97868346441776) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13490135177) (lf 89620398833688) (lf 13490135177) (lf 13490135177)) (node (lf 12953460905) (lf 1490972) (lf 12953460905) (lf 12953460905)) (node (lf 16711885013) (lf 1135043457754038392) (lf 16711885013) (lf 16711885013)) (lf 136905641205941)) (node (node (lf 10134659219) (lf 1491011) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 100067639017502) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 8781388844198808289288) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548161054703804)) (node (node (lf 2080595979) (lf 109964249628744) (lf 2080595979) (lf 2080595979)) (node (lf 99135754491495030974873608) (lf 864783492532666408) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 66528037642281) (lf 8707745989688981749780) (lf 66528037642281) (lf 66528037642281)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 100065759297560) (lf 57728186064937) (lf 57728186064937)) (node (lf 1744981) (lf 105565331554368) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 130853695766576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1206980094170578948) (lf 109962102112284) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16308936883) (lf 123157382692892) (lf 16308936883) (lf 16308936883)) (node (lf 1007643) (lf 9371873836529263165504) (lf 1007643) (lf 1007643)) (lf 8523800691)) (node (node (lf 117108257235077) (lf 16912769148) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 936852085713534984) (lf 1990887) (lf 1990887)) (lf 3227907)) (node (node (lf 105014166282391) (lf 1135023667417153620) (lf 105014166282391) (lf 105014166282391)) (node (lf 8560262142083443753096) (lf 9298167911833444024360) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 107764757299268) (lf 136904835899593) (lf 136904835899593)) (lf 3178809))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915941000) (lf 1143997876692156440) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 679959) (lf 1144019870549000256) (lf 679959) (lf 679959)) (node (lf 132507057856689) (lf 15570796648) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 927828394254614662) (lf 100066161614878) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841255) (lf 1080973869248479260) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810525) (lf 9150593983432754987092) (lf 1810525) (lf 1810525)) (lf 13872496543863466164280)) (node (node (lf 10268893319) (lf 109963377926216) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 8855392005370522796062) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 8707610877302113878028) (lf 7315693605) (lf 7315693605)) (lf 3244301)) (node (node (lf 303139) (lf 900803493189877784) (lf 303139) (lf 303139)) (node (lf 100344827939109294114947084) (lf 13423263816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 6494001601647080685604) (lf 7315742763) (lf 7315742763)) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 107213658325027) (lf 40133852209157) (lf 40133852209157)) (node (lf 15906250893) (lf 864777994168942620) (lf 15906250893) (lf 15906250893)) (node (lf 1630359) (lf 900825490804768832) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 8707908152260916215888) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14027202701) (lf 900827139132686376) (lf 14027202701) (lf 14027202701)) (node (lf 12685041819) (lf 7822176178857304195102) (lf 12685041819) (lf 12685041819)) (node (lf 778319) (lf 5239505895649074839560) (lf 778319) (lf 778319)) (lf 16980599027)) (node (node (lf 88520954929301) (lf 900825489529700416) (lf 88520954929301) (lf 88520954929301)) (node (lf 6912811079) (lf 100067639099432) (lf 6912811079) (lf 6912811079)) (node (lf 7449944167) (lf 8781388847497343172622) (lf 7449944167) (lf 7449944167)) (lf 3375389)) (node (node (lf 12148056197) (lf 8855148807692109463576) (lf 12148056197) (lf 12148056197)) (node (lf 8781650092566125297806) (lf 138551351017536) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177963) (lf 8781587017975575740452) (lf 16175177963) (lf 16175177963)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 864790094702706712) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174948559) (lf 138552693194836) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017742) (lf 936852088397889584) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1138699) (lf 1080947480969109528) (lf 1138699) (lf 1138699)) (node (lf 16174817457) (lf 13825064988) (lf 16174817457) (lf 16174817457)) (node (lf 15101272217) (lf 7822320312737077985344) (lf 15101272217) (lf 15101272217)) (lf 139104664330421)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 954862087652933662) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 846767998537875464) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1139544861982818492)) (node (node (lf 1269907) (lf 1135017070347386952) (lf 1269907) (lf 1269907)) (node (lf 128106595147973) (lf 9371810772940340330536) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 130851816718356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 1135007171857055768) (lf 92919941079177) (lf 92919941079177)) (node (lf 102762974726248130400632852) (lf 116560447832148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 114361826410552) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1207006483456303108) (lf 116561319460892) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 8929043885775664726162) (lf 12214435868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056413) (lf 8855446067257749012544) (lf 2056413) (lf 2056413)) (lf 16712130791)) (node (node (lf 954846693886673028) (lf 12215287971) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1441187619047669808) (lf 8265006123018195828766) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 1117015860944044099) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15772278987) (lf 1491124) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803241) (lf 936856485370658884) (lf 136905372803241) (lf 136905372803241)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 1342130965958639626) (lf 8855392002071987912728) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 974871) (lf 1144024268595511368) (lf 974871) (lf 974871)) (node (lf 1085498367919390896) (lf 7674728344649111994430) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026924173) (lf 89620801486878) (lf 14026924173) (lf 14026924173)) (node (lf 1107989974220161174) (lf 116553870311452) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321693) (lf 9298276029010826690656) (lf 6510321693) (lf 6510321693)) (lf 1121531563521933528)) (node (node (lf 10671546503) (lf 116561320263764) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 9298239963929923944478) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 12617613324) (lf 15906709733) (lf 15906709733)) (lf 3244303)) (node (node (lf 1351843) (lf 1116976278524887064) (lf 1351843) (lf 1351843)) (node (lf 61028197523471) (lf 15033876576) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 792723698129174564) (lf 15906726091) (lf 15906726091)) (lf 3244363))) (node (node (node (lf 9740205152083657170950) (lf 711652308504789016) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062946280492531852) (lf 954849988058529820) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6510288981) (lf 1008911881861857344) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 129757942218856) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14027202721) (lf 954855485616750627) (lf 14027202721) (lf 14027202721)) (node (lf 855787295240175770) (lf 12080889886) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827023) (lf 6124958618387998687240) (lf 1827023) (lf 1827023)) (lf 17114816747)) (node (node (lf 119307817394313) (lf 954868679756480547) (lf 119307817394313) (lf 119307817394313)) (node (lf 15503843527) (lf 954862088324022312) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 114358739402766) (lf 16577798375) (lf 16577798375)) (lf 3522845)) (node (node (lf 10847144904496058220550) (lf 7379454317788934766616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523156041) (lf 131954818023496) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980517101) (lf 7674638259462424887334) (lf 16980517101) (lf 16980517101)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 954862087250280472) (lf 57727112241161) (lf 57727112241161)) (node (lf 16175079633) (lf 138553498501216) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788341966) (lf 107763951239216) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 2885804043) (lf 1135014318682636312) (lf 2885804043) (lf 2885804043)) (node (lf 16174817457) (lf 16643981340) (lf 16174817457) (lf 16174817457)) (node (lf 761931) (lf 927847081589702720) (lf 761931) (lf 761931)) (lf 9298276040563618382004)) (node (node (lf 46731190542357) (lf 14228676692) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114341567) (lf 1135006072748081182) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 846773496096096264) (lf 942183) (lf 942183)) (lf 14093884496544365527102)) (node (node (lf 1279072873654468628) (lf 138551552344140) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 128107668906181) (lf 9371846801737359360040) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 11007164452) (lf 132506789404873) (lf 132506789404873)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 7600923333064909127704) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117540287063797563540) (lf 138550680387708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 15570108472) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 43432789794827) (lf 136350381572124) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702859460757) (lf 900825483422728220) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 8855392028460266979400) (lf 1826971) (lf 1826971)) (lf 17114783975)) (node (node (lf 1237015) (lf 123157382692899) (lf 1237015) (lf 1237015)) (node (lf 106115624304800) (lf 9371810767442782191646) (lf 106115624304800) (lf 106115624304800)) (node (lf 8929278100447367282850) (lf 6051171644292049518604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 123705863954585) (lf 1144046259834699888) (lf 123705863954585) (lf 123705863954585)) (node (lf 42336231399437) (lf 13825900622) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 1044949473497514064) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 11879669925) (lf 9150593950447406153752) (lf 11879669925) (lf 11879669925)) (node (lf 2023641) (lf 1080980470881976404) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 127556100358206) (lf 16577896691) (lf 16577896691))) (node (node (lf 11879587983) (lf 11275624488) (lf 11879587983) (lf 11879587983)) (node (lf 35737953443865) (lf 139646433067036) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369933) (lf 122607358967856) (lf 8389369933) (lf 8389369933)) (lf 136905708339416)) (node (node (lf 1253401) (lf 131954483052656) (lf 1253401) (lf 1253401)) (node (lf 117111478853765) (lf 12215189544) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 8560226075896518934540) (lf 16443613413) (lf 16443613413)) (lf 3227925)) (node (node (lf 1315073083908046852) (lf 810734804546076696) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100949364644900102929432590) (lf 17047142526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 96768029491236) (lf 16040943787) (lf 16040943787)) (lf 3457357))) (node (node (node (lf 13490004103) (lf 10201096216) (lf 13490004103) (lf 13490004103)) (node (lf 1450033) (lf 11274616860) (lf 1450033) (lf 1450033)) (node (lf 6510288969) (lf 927851486615552072) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320629) (lf 134156391448686) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 936845490254889100) (lf 1080971124227833896) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1126003272882405530) (lf 10603823134) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 12986944728738600517712) (lf 87970057486344) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072701)) (node (node (lf 972861642219094152) (lf 1008913531800387648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 40136939708425) (lf 864791195288076328) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 87970862792724) (lf 16040911015) (lf 16040911015)) (lf 3473695)) (node (node (lf 127005875298439) (lf 12215058456) (lf 127005875298439) (lf 127005875298439)) (node (lf 62127843434569) (lf 15033172044) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574823) (lf 1044926379994841126) (lf 69826572574823) (lf 69826572574823)) (lf 3539287)))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 1135006072345427992) (lf 31338833158153) (lf 31338833158153)) (node (lf 1745107) (lf 139654083887216) (lf 1745107) (lf 1745107)) (node (lf 62129856946257) (lf 114361021104176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624270987) (lf 1335324) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 105565196386332) (lf 12282405043) (lf 12282405043)) (node (lf 1007699) (lf 1135012667535753280) (lf 1007699) (lf 1007699)) (lf 2023543)) (node (node (lf 99516071190675) (lf 16643981347) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325175) (lf 954863187164561438) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 96766150443016) (lf 1990885) (lf 1990885)) (lf 1148555359906676926)) (node (node (lf 10551960965571011592206) (lf 1008922877850550356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7969930299079227113608) (lf 8855392010868080934952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 11946688562) (lf 128108608430249) (lf 128108608430249)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 792726454291169416) (lf 9371810764144247308312) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 729159) (lf 927847088434823232) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 1044942878306795588) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892706443) (lf 756691601501478942) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319574676) (lf 1135012667535654940) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056395) (lf 1135030259721961548) (lf 2056395) (lf 2056395)) (lf 2039929)) (node (node (lf 2080563219) (lf 138551552802940) (lf 2080563219) (lf 2080563219)) (node (lf 1597507) (lf 1080950779504328734) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 7231862344203410636812) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 15100813465) (lf 10200776728) (lf 15100813465) (lf 15100813465)) (node (lf 59928820162573) (lf 16644472952) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 15570567272) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 15906201765) (lf 9298275989428408090648) (lf 15906201765) (lf 15906201765)) (node (lf 1728663) (lf 1135030263480287328) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 127556503011396) (lf 16846315699) (lf 16846315699))) (node (node (lf 11879424137) (lf 98967321337896) (lf 11879424137) (lf 11879424137)) (node (lf 1405158271937216536) (lf 92369580261406) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 16980386013) (lf 122609506680912) (lf 16980386013) (lf 16980386013)) (lf 8389615723)) (node (node (lf 10330573011789929414664) (lf 139650191573027) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670170696942895236) (lf 123156577386536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 130851279847436) (lf 16443547813) (lf 16443547813)) (lf 3424537)) (node (node (lf 11342749829) (lf 711652309108768792) (lf 11342749829) (lf 11342749829)) (node (lf 131405532717199) (lf 116561118134336) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 12617809956) (lf 68727060930637) (lf 68727060930637)) (lf 3457359))) (node (node (node (lf 11342520453) (lf 107214598766616) (lf 11342520453) (lf 11342520453)) (node (lf 167133284016168) (lf 92364077334556) (lf 167133284016168) (lf 167133284016168)) (node (lf 5973286937) (lf 139650191573068) (lf 5973286937) (lf 5973286937)) (lf 139104933028069)) (node (node (lf 3422724115) (lf 1474627) (lf 3422724115) (lf 3422724115)) (node (lf 16980123837) (lf 131951999451166) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457315920) (lf 6493992579054663139336) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1711436586065690716)) (node (node (lf 2080612379) (lf 1135012670153392192) (lf 2080612379) (lf 2080612379)) (node (lf 57729259970569) (lf 1080963977402253352) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 1098966279941685268) (lf 66527500755017) (lf 66527500755017)) (lf 3195173)) (node (node (lf 8486322021408760414342) (lf 113259898847256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192781) (lf 17046683724) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995278) (lf 104464745218086) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448521) (lf 123159530176596) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735759) (lf 936845484885475376) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13490266249) (lf 107212584878104) (lf 13490266249) (lf 13490266249)) (node (lf 1450153) (lf 12885426204) (lf 1450153) (lf 1450153)) (node (lf 14564368537) (lf 1144050657008795768) (lf 14564368537) (lf 14564368537)) (lf 136905641074869)) (node (node (lf 10403094675) (lf 1597622) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472885) (lf 900818892124389406) (lf 139101174472885) (lf 139101174472885)) (node (lf 8302034753247350751392) (lf 90169080578056) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548161054572732)) (node (node (lf 10671579283) (lf 927851487487967304) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527523827993837576) (lf 7600923341861002149928) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129453998121) (lf 8707800032884510294036) (lf 62129453998121) (lf 62129453998121)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 954863186761908248) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135043605) (lf 109963378065480) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 134152230699056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887797112474035109892) (lf 109964249595932) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 136351522422812) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608356753915930) (lf 8855392024062220468288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523800679)) (node (node (lf 117110136316053) (lf 16913031292) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356228145) (lf 864777994974527518) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 1044938476770623496) (lf 1892547) (lf 1892547)) (lf 3252619)) (node (node (lf 105014166282383) (lf 1144030866671910996) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302231115) (lf 9371954888128416448552) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 1540256) (lf 136904835899561) (lf 136904835899561)) (lf 3277113))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 163830118498314) (lf 9298086838244058185752) (lf 163830118498314) (lf 163830118498314)) (node (lf 778263) (lf 954873084245606472) (lf 778263) (lf 778263)) (node (lf 132506789224625) (lf 15839232108) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9597722761) (lf 100066498166814) (lf 9597722761) (lf 9597722761)) (node (lf 105015642742935) (lf 1117002666804314140) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 9298167936022699835476) (lf 6510321749) (lf 6510321749)) (lf 13872496543863466033208)) (node (node (lf 12282175639) (lf 109964250497096) (lf 12282175639) (lf 12282175639)) (node (lf 1630403) (lf 9150593953745941037086) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 8707655913298387664908) (lf 7852564549) (lf 7852564549)) (lf 3293453)) (node (node (lf 319523) (lf 83567984214040) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1491020) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 747687701855387684) (lf 7449960491) (lf 7449960491)) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 1597475) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906152589) (lf 900806791724777500) (lf 15906152589) (lf 15906152589)) (node (lf 2023575) (lf 105565330702400) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 127557308317776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11879587977) (lf 92364077334563) (lf 11879587977) (lf 11879587977)) (node (lf 12819259563) (lf 8264898036627138740254) (lf 12819259563) (lf 12819259563)) (node (lf 1040479) (lf 6051162634893771505672) (lf 1040479) (lf 1040479)) (lf 16980599019)) (node (node (lf 88520954929289) (lf 900827140743299136) (lf 88520954929289) (lf 88520954929289)) (node (lf 13893181639) (lf 864790095776448552) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 12617629710) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 15369412773) (lf 9297870665461944008728) (lf 15369412773) (lf 15369412773)) (node (lf 8781650092566125265038) (lf 139650862661696) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484331) (lf 114360215797796) (lf 16980484331) (lf 16980484331)) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 900818891721736216) (lf 57727649128487) (lf 57727649128487)) (node (lf 132506252353737) (lf 139652204838996) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 1044938479454978096) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1006739467) (lf 1080947480969371672) (lf 1006739467) (lf 1006739467)) (node (lf 1974449) (lf 14227767324) (lf 1974449) (lf 1974449)) (node (lf 16711885001) (lf 8855337980866691924032) (lf 16711885001) (lf 16711885001)) (lf 134705544077493)) (node (node (lf 15944596496403) (lf 1597516) (lf 15944596496403) (lf 15944596496403)) (node (lf 69823350956063) (lf 1008905283181477918) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 8560036922513145774088) (lf 843877) (lf 843877)) (lf 2089087)) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 110514274869385) (lf 900812289551695912) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487591464) (lf 747687708834709540) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 1144014371111813144) (lf 128104447402149) (lf 128104447402149)) (node (lf 134704738771141) (lf 123157517598816) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510992464) (lf 127555966140472) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155211) (lf 123158389325852) (lf 1155211) (lf 1155211)) (node (lf 134702322573477) (lf 116560447045660) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 9298276011418640646208) (lf 1810587) (lf 1810587)) (lf 16712130743)) (node (node (lf 954862087250813074) (lf 13087719604) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 175926222979120) (lf 8855301933377975222302) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925283) (lf 114358336749576) (lf 1925283) (lf 1925283)) (lf 3326211)) (node (node (lf 8191210140077751713934) (lf 1135030264486920288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893197963) (lf 12886376512) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 1062957274937262148) (lf 132506789159081) (lf 132506789159081)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 1400971) (lf 9150539907251877609496) (lf 1400971) (lf 1400971)) (node (lf 103367511432038938879508502) (lf 139650057355340) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367650955440) (lf 107764890763326) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805698697) (lf 927831144039825438) (lf 10805698697) (lf 10805698697)) (node (lf 1107986125593821334) (lf 131948912148508) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820749) (lf 9372081019704308629600) (lf 6241820749) (lf 6241820749)) (lf 136905708437736)) (node (node (lf 12282224791) (lf 123157516910627) (lf 12282224791) (lf 12282224791)) (node (lf 55530505183301) (lf 9372026940224896368670) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443580645) (lf 7674701295563557027852) (lf 16443580645) (lf 16443580645)) (lf 3293455)) (node (node (lf 1368227) (lf 1134990677302804504) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465414) (lf 16107618416) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 8560081973902582349860) (lf 15906726059) (lf 15906726059)) (lf 3342667))) (node (node (node (lf 9740205152083657170948) (lf 878288798956634136) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062952877965000844) (lf 1008893184392282140) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5973385289) (lf 1080969475899916352) (lf 5973385289) (lf 5973385289)) (node (lf 13724936103172250681444) (lf 130857453863016) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 792721504878035080) (lf 954855485616971816) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1126004373065187498) (lf 12215107614) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2089183) (lf 8781289765007005958152) (lf 2089183) (lf 2089183)) (lf 2089211)) (node (node (lf 720660063086346376) (lf 954868685058244672) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893165191) (lf 1008905283852566568) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 8781695092272004923406) (lf 15638257863) (lf 15638257863)) (lf 3359007)) (node (node (lf 100616656707719) (lf 756688305382555672) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412365) (lf 136352864600136) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484325) (lf 8560081975002093977638) (lf 16980484325) (lf 16980484325)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 1008905282778824728) (lf 31339370061861) (lf 31339370061861)) (node (lf 1080987069898670280) (lf 139653010145376) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144045712696983758) (lf 8560226095687728234544) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476770955) (lf 1144003925751349272) (lf 11476770955) (lf 11476770955)) (node (lf 168228701880338) (lf 16912449564) (lf 168228701880338) (lf 168228701880338)) (node (lf 1007709) (lf 954868679756578880) (lf 1007709) (lf 1007709)) (lf 9150688575524852891828)) (node (node (lf 46731190509573) (lf 15033720928) (lf 46731190509573) (lf 46731190509573)) (node (lf 140200686117047) (lf 1144013272002838558) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 7674638242969750470664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884494345342271550)) (node (node (lf 1279072873654468620) (lf 139651063988300) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128106595131529) (lf 1080956277062467624) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 792724804620124198) (lf 132506789404841) (lf 132506789404841)) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 7822284261949826400280) (lf 97318121808009) (lf 97318121808009)) (node (lf 9003002018649834406036) (lf 139650192015486) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 15972810808) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43432789794823) (lf 138549404860444) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702322458773) (lf 105558217064476) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 9298113886230101524552) (lf 1728715) (lf 1728715)) (lf 17114783927)) (node (node (lf 1677910035) (lf 123157382692931) (lf 1677910035) (lf 1677910035)) (node (lf 869299194305052832) (lf 8265042151815214858270) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1876069) (lf 6124958620587021942796) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 12953329823) (lf 1144052856904466556) (lf 12953329823) (lf 12953329823)) (node (lf 59928551710733) (lf 14228553812) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855486620552901755048) (lf 13959954512) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 11879669901) (lf 9371954879332323426328) (lf 11879669901) (lf 11879669901)) (node (lf 1777815) (lf 1135023666410520660) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 130854635290686) (lf 16443662515) (lf 16443662515))) (node (node (lf 14027071631) (lf 13087604776) (lf 14027071631) (lf 14027071631)) (node (lf 66524816023593) (lf 1080977167783411740) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241755165) (lf 130852622024787) (lf 6241755165) (lf 6241755165)) (lf 136905574121688)) (node (node (lf 31337759301641) (lf 138550679928867) (lf 31337759301641) (lf 31337759301641)) (node (lf 1026937276696404162) (lf 105564391079976) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 114358605185036) (lf 15906676933) (lf 15906676933)) (lf 3293461)) (node (node (lf 10773348921001831055364) (lf 819742003800817688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967755) (lf 109964048269376) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 103365099323428) (lf 15772246187) (lf 15772246187)) (lf 3359055))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (node (lf 62126769446953) (lf 98967321116700) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 1080973873946427464) (lf 8120967257) (lf 8120967257)) (lf 139104664576213)) (node (node (lf 936845490254889096) (lf 1144021519011135528) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 1126004372394033306) (lf 113260301500446) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 12986944728738600517712) (lf 103364831543304) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675347548)) (node (node (lf 972865490711134344) (lf 1080969474624847936) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 57729259986953) (lf 100066833039400) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 882793497827508244) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 819747502366670982) (lf 105563317338136) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 62128917192783) (lf 16107044940) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 11140530214) (lf 69826572574799) (lf 69826572574799)) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 1144013271600185368) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 138555109113976) (lf 1728707) (lf 1728707)) (node (lf 62129856946225) (lf 127555160834096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624500363) (lf 1597468) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 109963242962972) (lf 100617462112403) (lf 100617462112403)) (node (lf 679963) (lf 1144019866924712000) (lf 679963) (lf 679963)) (lf 8121147507)) (node (node (lf 117108257235091) (lf 16644333688) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325151) (lf 1008906382693105694) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 1044909887320424456) (lf 1876163) (lf 1876163)) (lf 1148553160883421374)) (node (node (lf 10551960982613777399830) (lf 1080980466318344227) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560226109437932765320) (lf 9298113868637915480104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 12617777208) (lf 136905372803301) (lf 136905372803301)) (lf 3162419))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915957412) (lf 9298059816646293913624) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 974937) (lf 954868686199095360) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 13154877508) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671480967) (lf 756694358199435294) (lf 10671480967) (lf 10671480967)) (node (lf 1098977826827436180) (lf 1144019866924613660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1663131) (lf 1144046255204073548) (lf 1663131) (lf 1663131)) (lf 66528440393785)) (node (node (lf 2080563207) (lf 139651064430718) (lf 2080563207) (lf 2080563207)) (node (lf 565315) (lf 1134993975838081054) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 8560027917512914272268) (lf 7047258149) (lf 7047258149)) (lf 3326217)) (node (node (lf 123708011454617) (lf 98966247276568) (lf 123708011454617) (lf 123708011454617)) (node (lf 59928551661581) (lf 16912908412) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 15839002732) (lf 1925227) (lf 1925227)) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906201741) (lf 756691601501437980) (lf 15906201741) (lf 15906201741)) (node (lf 2023647) (lf 1144037462735044704) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 129755526299716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026907785) (lf 107214464679976) (lf 14026907785) (lf 14026907785)) (node (lf 1405189058262794264) (lf 810740302506950686) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16980353237) (lf 1728700) (lf 16980353237) (lf 16980353237)) (lf 8523833459)) (node (node (lf 10330573028832560988180) (lf 139650191876222) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1026937276495052932) (lf 131952670539816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 10738581518) (lf 15369543845) (lf 15369543845)) (lf 3473689)) (node (node (lf 15369314469) (lf 7600770210677578252312) (lf 15369314469) (lf 15369314469)) (node (lf 131405532684431) (lf 123158187999296) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408036) (lf 104464611000356) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127))) (node (node (node (lf 13490004101) (lf 878307490654584856) (lf 13490004101) (lf 13490004101)) (node (lf 167133284139057) (lf 1080956277062172700) (lf 167133284139057) (lf 167133284139057)) (node (lf 8120901657) (lf 1144027567264612430) (lf 8120901657) (lf 8120901657)) (lf 139104933028053)) (node (node (lf 3422740499) (lf 1597620) (lf 3422740499) (lf 3422740499)) (node (lf 1548469) (lf 136350046027806) (lf 1548469) (lf 1548469)) (node (lf 123709890961569) (lf 738665109437841416) (lf 123709890961569) (lf 123709890961569)) (lf 1711436585663037532)) (node (node (lf 1946378259) (lf 1135014321366990912) (lf 1946378259) (lf 1946378259)) (node (lf 57729796874249) (lf 1135007172930797608) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 10738630676) (lf 66527500754985) (lf 66527500754985)) (lf 3227941)) (node (node (lf 1035927981061849222) (lf 116558433779736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192777) (lf 116562057658446) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 114360350015526) (lf 140203907735787) (lf 140203907735787)) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 139648178307096) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353743) (lf 131955623329876) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 1044931877552980016) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 110512261243017) (lf 927831143637172248) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 13422362652) (lf 16174686377) (lf 16174686377)) (node (lf 15101272265) (lf 1144052856032051324) (lf 15101272265) (lf 15101272265)) (lf 139104664461525)) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (node (lf 16980123837) (lf 98966650322974) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714764448) (lf 6494001586253917896712) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548160517701820)) (node (node (lf 10671579275) (lf 954873085252239432) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877768) (lf 7822284270745919422504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 114359142055956) (lf 66527500509225) (lf 66527500509225)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 1008906382290452504) (lf 57728185999369) (lf 57728185999369)) (node (lf 102762974726248130400632900) (lf 12215287884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 12617924658) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1207006482449645572) (lf 10939367452) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16308953267) (lf 139650057355292) (lf 16308953267) (lf 16308953267)) (node (lf 1810643) (lf 9298113881832055013440) (lf 1810643) (lf 1810643)) (lf 16712130803)) (node (node (lf 117110136283269) (lf 17046986878) (lf 117110136283269) (lf 117110136283269)) (node (lf 175926223028280) (lf 7600923336363444011038) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 12617580552) (lf 1892515) (lf 1892515)) (lf 3285391)) (node (node (lf 8191075032088930599054) (lf 1080987068958376032) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5167996939) (lf 9298239969427482083368) (lf 5167996939) (lf 5167996939)) (node (lf 128108474212521) (lf 1044939577892864062) (lf 128108474212521) (lf 128108474212521)) (lf 3309881))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 163834346430498) (lf 9371873814539030609944) (lf 163834346430498) (lf 163834346430498)) (node (lf 974919) (lf 1008916279774150728) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 15973449838) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805698701) (lf 100066161877022) (lf 10805698701) (lf 10805698701)) (node (lf 855784546461073558) (lf 1144024264971190300) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321741) (lf 9371954912317672259668) (lf 6510321741) (lf 6510321741)) (lf 13872496543862660726840)) (node (node (lf 10671546515) (lf 12215148620) (lf 10671546515) (lf 10671546515)) (node (lf 1663171) (lf 9298167906335885885470) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 8781442889593360089100) (lf 7852564517) (lf 7852564517)) (lf 3326221)) (node (node (lf 352291) (lf 927825091356753944) (lf 352291) (lf 352291)) (node (lf 61028331806735) (lf 13825917006) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 8560036937906308562980) (lf 16040960235) (lf 16040960235)) (lf 3539273))) (node (node (node (lf 9740061028098481635332) (lf 89620398440472) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 846773498378748044) (lf 86866519113756) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 9076798002143725928598) (lf 927847088569040960) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867109) (lf 129756331606096) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14027071625) (lf 92364077555752) (lf 14027071625) (lf 14027071625)) (node (lf 12819194011) (lf 9297915704756752678942) (lf 12819194011) (lf 12819194011)) (node (lf 778271) (lf 7231754255613330292744) (lf 778271) (lf 778271)) (lf 2072827)) (node (node (lf 88520954912905) (lf 105564055633984) (lf 88520954912905) (lf 88520954912905)) (node (lf 15503794375) (lf 900818892795478056) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 8781532962685419290638) (lf 7449927719) (lf 7449927719)) (lf 3440925)) (node (node (lf 8412526037914533249156) (lf 9371657641756916432920) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8781650092016033906830) (lf 116561655005256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 127554355527716) (lf 139104396091621) (lf 139104396091621)) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 98966247669784) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101206729) (lf 131956428636256) (lf 15101206729) (lf 15101206729)) (node (lf 1080995317913796814) (lf 12617908272) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2885787659) (lf 1080971123154092056) (lf 2885787659) (lf 2885787659)) (node (lf 12953460905) (lf 15033171996) (lf 12953460905) (lf 12953460905)) (node (lf 14564270233) (lf 9298059838636526469184) (lf 14564270233) (lf 14564270233)) (lf 9298276040563618513108)) (node (node (lf 46731190509587) (lf 13826023502) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953575607) (lf 1080962877219536926) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 91268592222216) (lf 876645) (lf 876645)) (lf 14093884496544902529118)) (node (node (lf 1279038238836817932) (lf 113262784528460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107132035269) (lf 7600959370658021179432) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 792723705108496420) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 7379562404179991855128) (lf 97318121824393) (lf 97318121824393)) (node (lf 134704470204565) (lf 131953610621040) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510795824) (lf 1540152) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155205) (lf 131952334995484) (lf 1155205) (lf 1155205)) (node (lf 134702322573461) (lf 123157516910620) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 9372081002112122585152) (lf 1827019) (lf 1827019)) (lf 17114783987)) (node (node (lf 954862087049461892) (lf 116560312827939) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 869299194305052832) (lf 9150449838557864919070) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990851) (lf 127552476479496) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 10805829785) (lf 1144037463741677664) (lf 10805829785) (lf 10805829785)) (node (lf 15772246155) (lf 13423247432) (lf 15772246155) (lf 15772246155)) (node (lf 136904835670185) (lf 1098986071956291652) (lf 136904835670185) (lf 136904835670185)) (lf 3440961))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 1925291) (lf 9298113859841822457880) (lf 1925291) (lf 1925291)) (node (lf 1777875) (lf 954876382780489806) (lf 1777875) (lf 1777875)) (node (lf 1085497268139327664) (lf 8707800055974254477374) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879440521) (lf 954852741804097566) (lf 11879440521) (lf 11879440521)) (node (lf 1107989974220062870) (lf 136347495530524) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369941) (lf 9372081028500401651824) (lf 8389369941) (lf 8389369941)) (lf 136905708437720)) (node (node (lf 12282159239) (lf 123157516910659) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 9372062969021915398174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 104463000387596) (lf 15638241477) (lf 15638241477)) (lf 3391763)) (node (node (lf 1400995) (lf 1143997876691763224) (lf 1400995) (lf 1400995)) (node (lf 100948774286038799349235726) (lf 16644489336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 8707655926492527198244) (lf 16846282987) (lf 16846282987)) (lf 3375437))) (node (node (node (lf 10268778631) (lf 10200834072) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877562298508) (lf 1134993975837704220) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8120901717) (lf 1116998272918945856) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028083) (lf 134155988795496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836692953890952) (lf 1080956280485314600) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1126004373065187482) (lf 105563719991326) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1826975) (lf 78074452492296) (lf 1826975) (lf 1826975)) (lf 2056435)) (node (node (lf 7969714099905612644488) (lf 954868679756505152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8486430125394151096454) (lf 1080962877890625576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 127552879132686) (lf 15638257831) (lf 15638257831)) (lf 3408159)) (node (node (lf 127005875314855) (lf 7822176175558769311768) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434573) (lf 13825065036) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063399416036) (lf 8707655927592038826022) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 1080962876816883736) (lf 26940786647049) (lf 26940786647049)) (node (lf 696403) (lf 136355548954736) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 8707800048277673082928) (lf 1974385) (lf 1974385))) (node (node (lf 10403045515) (lf 1144021517937393688) (lf 10403045515) (lf 10403045515)) (node (lf 168232929878050) (lf 17046683676) (lf 168232929878050) (lf 168232929878050)) (node (lf 761883) (lf 1008911876090331200) (lf 761883) (lf 761883)) (lf 9298262528114529304756)) (node (node (lf 10182981044251920580612) (lf 15033983072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200686117023) (lf 900819991636017182) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 8560081958509419560968) (lf 1892581) (lf 1892581)) (lf 1148555360443678942)) (node (node (lf 1279072873654419468) (lf 1008922871206674467) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128107132035209) (lf 1144006672785178664) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 91270202982438) (lf 136904835915977) (lf 136904835915977)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289445) (lf 8855301930079440338968) (lf 128104984289445) (lf 128104984289445)) (node (lf 9002984002601856041108) (lf 900825490670551104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 12752224318) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1216014781350232070) (lf 139648916504604) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 846776247694688404) (lf 954868679756480540) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056403) (lf 9372026963314640552008) (lf 2056403) (lf 2056403)) (lf 16577781943)) (node (node (lf 2080579607) (lf 123158390014048) (lf 2080579607) (lf 2080579607)) (node (lf 106115624206496) (lf 9298059819944828796958) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315726437) (lf 8781289767206029213708) (lf 7315726437) (lf 7315726437)) (lf 3211529)) (node (node (lf 15100813471) (lf 711652306021744664) (lf 15100813471) (lf 15100813471)) (node (lf 59928820162629) (lf 15033860192) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 1062977066146562152) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 15906250923) (lf 9298239960631389061144) (lf 15906250923) (lf 15906250923)) (node (lf 1728711) (lf 1144030865665278036) (lf 1728711) (lf 1728711)) (node (lf 16846348531) (lf 8707800059272789360708) (lf 16846348531) (lf 16846348531))) (node (node (lf 14027202703) (lf 98967321116707) (lf 14027202703) (lf 14027202703)) (node (lf 66524816023577) (lf 1117009263874179100) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369885) (lf 1310803) (lf 8389369885) (lf 8389369885)) (lf 2056315)) (node (node (lf 31337759285257) (lf 138550679928899) (lf 31337759285257) (lf 31337759285257)) (node (lf 954873085387358340) (lf 109962437656616) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 8781713105571002810380) (lf 15906676901) (lf 15906676901)) (lf 3375385)) (node (node (lf 1315106069256880132) (lf 7084261376612771282968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405666967695) (lf 12885524544) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 1044925280483213348) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408207))) (node (node (node (lf 110511187370119) (lf 107214464548888) (lf 110511187370119) (lf 110511187370119)) (node (lf 167130062790696) (lf 864783491727163420) (lf 167130062790696) (lf 167130062790696)) (node (lf 6510288921) (lf 1135017069474971720) (lf 6510288921) (lf 6510288921)) (lf 139104664576181)) (node (node (lf 936845490254872712) (lf 1474595) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 12953559221) (lf 116558836432926) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 10738532360) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436586065756268)) (node (node (lf 972865490711117960) (lf 1080971125838446656) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 57729796874309) (lf 954863187835650088) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 936836693356052500) (lf 15503777959) (lf 15503777959)) (lf 3522847)) (node (node (lf 1035927981128999074) (lf 109961363914776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 53331750395977) (lf 16643981388) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 1044938478783889446) (lf 69826438324303) (lf 69826438324303)) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 864791194214334488) (lf 57727112224777) (lf 57727112224777)) (node (lf 1990867) (lf 139654620758136) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 8781713125362212110384) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155085) (lf 13087719452) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 12080218140) (lf 133602945179827) (lf 133602945179827)) (node (lf 1007691) (lf 7822347334334842257472) (lf 1007691) (lf 1007691)) (lf 8523817079)) (node (node (lf 117110136283283) (lf 16643981379) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551833759) (lf 1135007172259708958) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 9127264264) (lf 1876131) (lf 1876131)) (lf 9408965512754617893054)) (node (node (lf 10551960982613777399822) (lf 1080980466318344259) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262138234951729288) (lf 9371900844932887904296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 1310776) (lf 132506789388489) (lf 132506789388489)) (lf 3277107))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 8560081976655523119240) (lf 9371846792941266337816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 729111) (lf 1080969475765698624) (lf 729111) (lf 729111)) (node (lf 132507191877809) (lf 1044949475376562256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13892706439) (lf 10940039198) (lf 13892706439) (lf 13892706439)) (node (lf 9002857884217955877012) (lf 109956263641116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056347) (lf 1144052852273938508) (lf 2056347) (lf 2056347)) (lf 66528306077753)) (node (node (lf 10268893331) (lf 105565331415104) (lf 10268893331) (lf 10268893331)) (node (lf 581699) (lf 1144001175227039774) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 8707601870102859120652) (lf 7852630117) (lf 7852630117)) (lf 3178765)) (node (node (lf 15101075617) (lf 100065758904344) (lf 15101075617) (lf 15101075617)) (node (lf 100344827939109294114947140) (lf 17047126142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 15973220462) (lf 7449976939) (lf 7449976939)) (lf 3342661))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 11879620749) (lf 10603446300) (lf 11879620749) (lf 11879620749)) (node (lf 1826967) (lf 1135039059573309552) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 130855037943876) (lf 2007157) (lf 2007157))) (node (node (lf 11879587981) (lf 864783498371137576) (lf 11879587981) (lf 11879587981)) (node (lf 12819341491) (lf 819747501761691678) (lf 12819341491) (lf 12819341491)) (node (lf 138553499295956) (lf 1827004) (lf 138553499295956) (lf 138553499295956)) (lf 8523833451)) (node (node (lf 10330573028832560988168) (lf 139650191573059) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630279) (lf 138549740404776) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 6125057700878335901710) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490073)) (node (node (lf 99517145063557) (lf 7822131139562495524888) (lf 99517145063557) (lf 99517145063557)) (node (lf 8781650092566125297862) (lf 131954281152576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144652) (lf 8781532974780047196196) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3211601))) (node (node (node (lf 92919001325701) (lf 900809545872900120) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369155863667154984) (lf 1116985074618007580) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15101272277) (lf 1135030263614505056) (lf 15101272277) (lf 15101272277)) (lf 139104933028021)) (node (node (lf 3422773267) (lf 1490979) (lf 3422773267) (lf 3422773267)) (node (lf 16980091061) (lf 138549069316126) (lf 16980091061) (lf 16980091061)) (node (lf 123709890896033) (lf 7231862342004387381256) (lf 123709890896033) (lf 123709890896033)) (lf 139105067245805)) (node (node (lf 1946378251) (lf 1144019869408149568) (lf 1946378251) (lf 1946378251)) (node (lf 99135754527527676485877828) (lf 1144014372185554984) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 96766955749396) (lf 66527500738633) (lf 66527500738633)) (lf 3309861)) (node (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (node (lf 12396716473473078755400) (lf 123159127523406) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192090831) (lf 12617859114) (lf 132507192090831) (lf 132507192090831)) (lf 3408225))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 100067638968344) (lf 31339370061863) (lf 31339370061863)) (node (lf 15101206735) (lf 136353669906516) (lf 15101206735) (lf 15101206735)) (node (lf 140203773452495) (lf 11811618864) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7379454317793297612932) (lf 954870333587488792) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1581233) (lf 622620) (lf 1581233) (lf 1581233)) (node (lf 16711950553) (lf 900825483691229248) (lf 16711950553) (lf 16711950553)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 927840489888661534) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976714698912) (lf 747672308692598792) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9335178535360133824700)) (node (node (lf 1302683) (lf 1080973874818842696) (lf 1302683) (lf 1302683)) (node (lf 99135754527527676485861384) (lf 8855301938875533361192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 127553281785876) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 1116992773347541016) (lf 97318121824421) (lf 97318121824421)) (node (lf 102762089264516544363790356) (lf 113261912948814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722499121) (lf 107764756545592) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1207006483456303114) (lf 13086851100) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 16308920467) (lf 105565330604060) (lf 16308920467) (lf 16308920467)) (node (lf 1810635) (lf 9371900858127027437632) (lf 1810635) (lf 1810635)) (lf 17114800375)) (node (node (lf 810731505810817156) (lf 17047249022) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926223028272) (lf 7822284265248361283614) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 104462731952136) (lf 1990891) (lf 1990891)) (lf 3293443)) (node (node (lf 8191210140627843104918) (lf 1117015860944044067) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291179273090748661770) (lf 9372080988917983051816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803273) (lf 12751994942) (lf 136905372803273) (lf 136905372803273)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 1342130965958639626) (lf 8265096191712208519192) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 581655) (lf 1080973873812209736) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 16376103028) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879440525) (lf 900809546275553310) (lf 11879440525) (lf 11879440525)) (node (lf 1107989974220161190) (lf 113254932774940) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389402717) (lf 9372026969911710318676) (lf 8389402717) (lf 8389402717)) (lf 13872496542763149099064)) (node (node (lf 12282159251) (lf 13087719500) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 9371954882630858309662) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 96766418878476) (lf 6778560549) (lf 6778560549)) (lf 3162383)) (node (node (lf 417827) (lf 954846689523630104) (lf 417827) (lf 417827)) (node (lf 61028197556239) (lf 14228570196) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846266603) (lf 91270471270436) (lf 16846266603) (lf 16846266603)) (lf 3162443))) (node (node (node (lf 9740205152082650513412) (lf 711652306357305368) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877965000868) (lf 927828389891653660) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1777753) (lf 954868686333313088) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 130855843250256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14027202697) (lf 107213658619944) (lf 14027202697) (lf 14027202697)) (node (lf 16845889707) (lf 9371702681051725103134) (lf 16845889707) (lf 16845889707)) (node (lf 1843423) (lf 6051171642093026263048) (lf 1843423) (lf 1843423)) (lf 17114816755)) (node (node (lf 119307817394325) (lf 107215269232704) (lf 119307817394325) (lf 119307817394325)) (node (lf 13490512007) (lf 98967321411624) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 107761669537806) (lf 16040927463) (lf 16040927463)) (lf 3473693)) (node (node (lf 10847144904496058220550) (lf 92369177608216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1712209) (lf 123158724870216) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 792724797640802342) (lf 16175177957) (lf 16175177957)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 927840489486008344) (lf 57728185999399) (lf 57728185999399)) (node (lf 16174948553) (lf 136354475212896) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374734) (lf 104465416306736) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5033271307) (lf 1134996726496591896) (lf 5033271307) (lf 5033271307)) (node (lf 16174686377) (lf 16107044892) (lf 16174686377) (lf 16174686377)) (node (lf 16711884953) (lf 9371846814931498893376) (lf 16711884953) (lf 16711884953)) (lf 9298276040563618513076)) (node (node (lf 15944596496389) (lf 14228414548) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953575583) (lf 1116991674238566430) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 792708304966385672) (lf 876647) (lf 876647)) (lf 14093884496544902398014)) (node (node (lf 10478164980977407000588) (lf 116561319460940) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912455598217) (lf 8855337967672552390696) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 1071946882005975076) (lf 136905372803303) (lf 136905372803303)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289447) (lf 864774696439644184) (lf 128104984289447) (lf 128104984289447)) (node (lf 9003002018649834406084) (lf 136351657132152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 13959299128) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171471) (lf 131954482479132) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 139650191573020) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 1080973869248512072) (lf 2056415) (lf 2056415)) (lf 16577880247)) (node (node (lf 954862087250813060) (lf 116561320247380) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115624304816) (lf 9298023791147809767454) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 134149546344456) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 106113677910169) (lf 1135039060579942512) (lf 106113677910169) (lf 106113677910169)) (node (lf 1053955576127045770) (lf 1474636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063176) (lf 13154648132) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 15771984011) (lf 9371900836136794882072) (lf 15771984011) (lf 15771984011)) (node (lf 1777863) (lf 1008922876843917396) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 114361960628286) (lf 7852679219) (lf 7852679219))) (node (node (lf 14026924169) (lf 954870333990141982) (lf 14026924169) (lf 14026924169)) (node (lf 9076653868811560468630) (lf 138546787221532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 116011094310920) (lf 6241820701) (lf 6241820701)) (lf 1121531563521933528)) (node (node (lf 6715326495144419672198) (lf 123158390030432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681115941660810297348) (lf 12080971816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 107761535320076) (lf 15638241445) (lf 15638241445)) (lf 3178773)) (node (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 16912924796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 8781442902787499622436) (lf 16040943819) (lf 16040943819)) (lf 3391821))) (node (node (node (lf 11342520455) (lf 10939990040) (lf 11342520455) (lf 11342520455)) (node (lf 1062952877964951692) (lf 1144001175226662940) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5973385241) (lf 1144019870683217984) (lf 5973385241) (lf 5973385241)) (node (lf 136905641320661) (lf 130857722298476) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936845489046913160) (lf 1080956277062393896) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1126004373065121946) (lf 109961766567966) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1843297) (lf 792721504474628104) (lf 1843297) (lf 1843297)) (lf 2056427)) (node (node (lf 972865490711134356) (lf 954870336271843392) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1646665) (lf 1144013272673927208) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 792721505279934484) (lf 16577847527) (lf 16577847527)) (lf 3440927)) (node (node (lf 127004935774343) (lf 12080840728) (lf 127004935774343) (lf 127004935774343)) (node (lf 53331750412361) (lf 14227767372) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 103365233541158) (lf 1957999) (lf 1957999)) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 1116991673835913240) (lf 57727649128485) (lf 57727649128485)) (node (lf 679955) (lf 138554572243056) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 8781587024572645507120) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 107212987154460) (lf 11476787339) (lf 11476787339)) (node (lf 1378164161560985618) (lf 12215287836) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 680011) (lf 1080969471202000960) (lf 680011) (lf 680011)) (lf 9298276040562678857908)) (node (node (lf 10182981046450943836164) (lf 16107724912) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819292319) (lf 100066161950750) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 8781442887394336833544) (lf 1925349) (lf 1925349)) (lf 1148555360443547838)) (node (node (lf 1302559) (lf 1008922871206674499) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769540) (lf 8855364989270316662824) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 103365905481776) (lf 136904835915945) (lf 136904835915945)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 9298023787849274884120) (lf 128104447385737) (lf 128104447385737)) (node (lf 9003002017000365523092) (lf 105565196484672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 936856487249707076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671480971) (lf 139651063988252) (lf 10671480971) (lf 10671480971)) (node (lf 1098981675319574692) (lf 1080969471201902620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728667) (lf 9372081006510169096264) (lf 1728667) (lf 1728667)) (lf 9372063017957968363702)) (node (node (lf 1677910023) (lf 136352529547384) (lf 1677910023) (lf 1677910023)) (node (lf 106115489988768) (lf 9371846796239801221150) (lf 106115489988768) (lf 106115489988768)) (node (lf 7852597349) (lf 6125057699778824273932) (lf 7852597349) (lf 7852597349)) (lf 3227913)) (node (node (lf 12953329817) (lf 756688302966538264) (lf 12953329817) (lf 12953329817)) (node (lf 44535388872717) (lf 16107602032) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 1099005863165591656) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195205))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 11476967565) (lf 9372026936926361485336) (lf 11476967565) (lf 11476967565)) (node (lf 2023635) (lf 1117015864970772576) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 114362363281476) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805682313) (lf 98967322124328) (lf 10805682313) (lf 10805682313)) (node (lf 66524279021593) (lf 1144052852273938460) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305045) (lf 116012436914256) (lf 15101305045) (lf 15101305045)) (lf 8523849851)) (node (node (lf 10330428896601853558792) (lf 138551552819324) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1026930679425286276) (lf 116559507521576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845)) (lf 3408153)) (node (node (lf 12148088997) (lf 7379409281792660979736) (lf 12148088997) (lf 12148088997)) (node (lf 113813078204559) (lf 113262583201856) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 11006312484) (lf 1941613) (lf 1941613)) (lf 3440975))) (node (node (node (lf 10268778629) (lf 100066498117656) (lf 10268778629) (lf 10268778629)) (node (lf 1369155863667154984) (lf 900812289282998300) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8120901705) (lf 1144024268729729096) (lf 8120901705) (lf 8120901705)) (lf 134706483601589)) (node (node (lf 1543675923) (lf 1474723) (lf 1543675923) (lf 1543675923)) (node (lf 1581245) (lf 123155906297886) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 6125057697579801018376) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1711436586065756252)) (node (node (lf 1269787) (lf 1116998271643877440) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 1008906383364194344) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1071944682177413140) (lf 1908841) (lf 1908841)) (lf 3178789)) (node (node (lf 1035920284480454790) (lf 10201169944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843418185) (lf 16912449612) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291535) (lf 12617826342) (lf 69826438291535) (lf 69826438291535)) (lf 3440987)))) (node (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 900819991233363992) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728659) (lf 139654889193596) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 129754184122416) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42333143932939) (lf 107215269134364) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170899) (lf 116560312827932) (lf 12148170899) (lf 12148170899)) (node (lf 614427) (lf 8855365002464456196160) (lf 614427) (lf 614427)) (lf 8121147495)) (node (node (lf 99516071190661) (lf 16644595832) (lf 99516071190661) (lf 99516071190661)) (node (lf 1144019871287656606) (lf 1144014371514466334) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925351) (lf 882808890184990728) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 10551960982613777367054) (lf 1080980471888609364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443769480) (lf 8855446054063609479208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388457) (lf 104466222415934) (lf 132506789388457) (lf 132506789388457)) (lf 3309875))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881915957384) (lf 1134990677303197720) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 974931) (lf 1135012671294242880) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 13960183888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892837519) (lf 13087522846) (lf 13892837519) (lf 13892837519)) (node (lf 1098981675319459988) (lf 927851479636181020) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956932425629850) (lf 8855392031758801862734) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543863466164312)) (node (node (lf 10671562903) (lf 107215270101056) (lf 10671562903) (lf 10671562903)) (node (lf 614467) (lf 8265096195010743402526) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 8781388846397831544844) (lf 7315693637) (lf 7315693637)) (lf 3195149)) (node (node (lf 1008911880453079192) (lf 864774695634042904) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 100344237589254090412032012) (lf 12886392896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742795) (lf 16375873652) (lf 7315742795) (lf 7315742795)) (lf 3408201))) (node (node (node (lf 22541666164743) (lf 3539327) (lf 22541666164743) (lf 22541666164743)) (node (lf 15906250917) (lf 98966649946140) (lf 15906250917) (lf 15906250917)) (node (lf 2023623) (lf 1144046258828066928) (lf 2023623) (lf 2023623)) (node (lf 68727597867123) (lf 134153572876356) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14027071629) (lf 878307491728326696) (lf 14027071629) (lf 14027071629)) (node (lf 12819341467) (lf 756691603917439006) (lf 12819341467) (lf 12819341467)) (node (lf 794719) (lf 14966980688) (lf 794719) (lf 794719)) (lf 17114833147)) (node (node (lf 10330573028832560971784) (lf 139651064447102) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 5302198343) (lf 139649252048936) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 7231862345302922264590) (lf 1892455) (lf 1892455)) (lf 3522841)) (node (node (lf 125906229469349) (lf 8264852997332330070040) (lf 125906229469349) (lf 125906229469349)) (node (lf 8191291231262545068174) (lf 136352327729216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 8560226089090658467876) (lf 139104396091627) (lf 139104396091627)) (lf 3375445))) (node (node (node (lf 11342651529) (lf 900827138058944536) (lf 11342651529) (lf 11342651529)) (node (lf 1369155863667154984) (lf 1474588) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14564368585) (lf 1144037462869262432) (lf 14564368585) (lf 14564368585)) (lf 136905641205973)) (node (node (lf 82814444134824463330082835) (lf 1491107) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2072765) (lf 139648580960286) (lf 2072765) (lf 2072765)) (node (lf 123709622460577) (lf 8560027915313891016712) (lf 123709622460577) (lf 123709622460577)) (lf 1139548161054703836)) (node (node (lf 2080595987) (lf 1144021520621748288) (lf 2080595987) (lf 2080595987)) (node (lf 99135164195684672269221896) (lf 7379562412976084877352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 12617678868) (lf 66528037642313) (lf 66528037642313)) (lf 3326245)) (node (node (lf 26940786663461) (lf 131951596797976) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573321) (lf 136353267253326) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 8560226092389193351210) (lf 140203907735783) (lf 140203907735783)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p28945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20474e4fe189ce3f027efc58d10713f7603b806d003d3f6e14883369fb31a747a34f2d89be11cc2638f2c9faf10541a484249fab20e436147eb90aa1fac2254fd38d5a1ac42984f6f9ede0ca27e8c4e70816121428047b18f661ec27e7c85b0fb320bc3ec4fcd8dbe1c5a777c6891ddd3f2e084865d05713f26088815a9f8f0be41994fc588e6132427a4fc38e1e3dac27a4fc18822141a7dfc4ed063639e2219c12308653ef623b857f0d893eee14c82b889e311c41fd84f09f73107425f4fb78ada16ca7dac40907c53ece35586cc9f17166c79e8530904f0be47c547a38f46144c413880e9e7b177c37186fe9e1f06447878f3c9f5f13b47d74fb188b6118c7d7c30f1cf13eb626d84329f5713247af4ef588323bd27d4cf5f026a201c0cd87758f661dd27d3c4bd0e053e9626484751ebe056c7d1c7ff1f4320f43ac4f9f8d521a942984f9d90aa3cf278dcf1b03353e6e42588490df13e6626c8f8b8dca1c0a7bcc4e309923e2a3b5cf790ed53e5e1ea860c9f2b1ba437385309edb1074373865a8ee71dcc7b683269f2713ac375831b0e393e4620c84329f1f02740c9442f883210ba7c6c80510053e2e23a8f7109e93e260c887630ead3e1e0bc81351e26066a741ce8302b53e1626c87029e57166c7954ea38ace15247514f838ce21a042984f33822210547994f8185320ba27bfc29905d93df62fd85ff0a613dee247816e9eef138c7bb4f7990aa1fea79ec4e31e793dde27a87fb10aa3cf63b588531e793dd62478f289eb3138c7ac4f3f89aa3cfa0c2c185016e06927a1c46f082a3d0a7b9ce771ee30c947b7c8031edb20143d74f458916169c36847e19e8a1f827b5c7fb1ed321544294f678d56052c7b2c29905913d8e3fd8e769ec30c5c0a58e789e7f0c2c79f4f5f88ea13d27aec70f10a621547adc7a906493d662638f151e8e212421d884b0ffa13d27abc4e71e693d561b1839e9ea7212c4244f518ffa39da7a7c3871e9b1f843dfc84b0f7d1f8e41e87e29e97133c7a4c41508d210a474d8e769e8f138c36b8f150e1e21247a2c84b10ad3d0e214815b1e831f8442587569e7f138c36b8f151092212c3b688571e7b066c224870e9e771bac3538f3989d60c4438b4f378fc2212c3b64f35890e3c7a799c4291e631f8c41e876503213cbe2b387149e5b1bdc27a8e939d262122795c6a709d6163c29886e90bf61c52794c14302dd3c9e33686790a613c9640287729e470c240cd4f219d2a06423b1c84b0ec53c7e26c85049e3b200c40288409e370c9478cc76b10aa1ea278bc1430d660b2278ac6d70ded3c4e0c88f118ed63c3e42a87609e1b04fc73c43ad875a12fa75cc4e71d713c2e3538f098d063c1e24086cc83a700c40e9478185aa11ec0ae457580ce1e0442187328ae715d42b984649e0b17443054f038dd63c0635987168ebb2104402875c904715242d8477984ea208c3bc4edd8ada3b7277fc48b08c93bf62e182469df715b41178ed09df32d4414c8b4e89ff113c22884fe9def159c30542478122091a77ac4d708653bce3558ef1891616b43674eef89b61c0a3ddc7f90f753bb676787769dd70d941cf4ee986ce007a773c779104609da772c08b01413b8e30a85ec9dc3152c2d94ea38c6616ca369c0411d451b2e36584510da5206641a88189dbf062c0c4801e9dbb014c0fd473f908a1cfa38fc71f000d3b6e0c482ec9db31e04421879b8f2609d23a8c751106a1d02398c8430f351c26398875e8e031c04254870886b70d041ad4ed780b2119276ac5670b653b4e2b385b08bb7176c13b87b5904620823c4c78910861ed2768c05303ed208e42287948e5b1cb44114ecf90861e02766c1c90086156c0f24785903e1772391c7230f09204e289872d10253b2e2f68ec98b8e172425f4ec784ee3b163c088430f253b0e298801f03e214c400f86b5029a0b323c1c7830f1721143c5479d81f20a4a392c7250f393b0675e873c9d7f0d04021855b06ad1d4e08a87298e521d4a75ec8430f111d0e3fc87429d771d043dcc8350f711dee41a877a901b1c8c40685129d73135c23e850283cf071402681e69d6f21543b54eb58aa61bfa730c3f70afe39821d0c04b07413ace11f82390a9e16ba758c6530a961a32697cd1d0d7a34ba757c5710b8a184a756c69d0d8a0ca441d883d0f5913fe27384ff0e2a12e41ee47c3905e1f0a755c4e7090a103428145b996062c3c2bf8b0c8b6f16e428a85b699ff082c0ff8cfe9d1f139c2438504872313a4747438987220e242324ea98ba21832753c2f11d4b1bbc37685308743158c0f4439b8742113c1cd4ea3868210b42ab835a9d43173c2e684be9d3f12340b84e9d891a05ca74dc7fd0b1b212c3f0458b8b1a142c2c54e99899e109c0c787e3107a1d9274bc4c9031e13cc74ac7631d27212c3fe47db87460efa397c72f0fb53a4624284e707fe3a34253850088871124221870e9d1f0d8c1f14e8d86c6139c1ff83de9d171bac38c4e898dca1c1a308cd051a1e083c68a460f8c22147c3074e8789ca11ec09a82d5033e3a160ae8e838ed621543aa4e81891e05ca73fc70f05d71dcc402885c82eb174c25f416b82ea114c0b542e985d612f41744e7d8a9616ba73dc5e30bd614c273cc187034d39de26f8469098613d273ac47509e139ce0e081d299cb39cc015802519c939ce69c802119f9) (q (ReplayFast.packedGroup 6 0x42562ec862aa12715fc1c3474f8e3e1d3a848c44506f9423e36f8714a11b0e8c1e5508b8aee0902844c2990589421e22f86cea10b1f4c1e55075885e3e4409283569f8b01041ab4f339e6602927dacf41084d3e962f983ca9f0f16b41cd4f498a9a0d4a799c7210e813a6635586ce9d2f00cc01b843099ff042421a485589ae1402425c5d70de521160a3801e90870ef41e587d30f9920f624190749077123c402483589be3e92417c4e51f0d20962678f329043105474c481d89be3a5a408c4c31e91203e2748fb483a7151c0e9480b89aa3c52404c4df1f89091e0e182468f3b082467f44f9838e1e721d0c21107410676272819c852f137c27c4295838e0a52149c1c7052d090e0e38292838b07141214245838a0912124c1c504910d3619d834c869f0cec1a741d5838207521e6c4e1079910a620a8428884b105421244f789be13da387c4e30e1d06662728198833f13940cf471189c61c42386c4e30e190f4627083d0879713841e543cf89c20f3a0e8c1c103a11c8641a87208e6f20d439b47ef908a1fba3dbc8450f6d1fe642288208fa320bc3e847c7907a1f1a3f6c83d10751f2e42587ca81ff212c07f47cf90961f3a3d3c8550fd91cae3d3872a8fef1e9c40e47bd8f4e1ef23a5c7f90e951ce63fc87388fe7210c3f943a790860e9a38fc8430e3d1fd642188248e8f210c3a34513901e144a3f9c8090a251fc640885128fdf202c28944a38fee128a3f6c7f309451f2e3fa84a288971fbc22547c98fe2112a3e3c7ed08950e9e3e383a68e9b1f241d3472b8f960e9a07fc74d01fd001e39580068e431c8400341e9838607a2278c4df09e1066e272819a89e7137c279471389c61c4a797c4eb1e5d412e247904a9e3f13ac78f4edd83963b7277ec1c51df93b460e58ed0a10715c47544e8b89d63a2a0f2c1c903c90d4e1a0835286b30d041ac465b883a196a083c41f020d07e60e581f883f7072c0fd450789ce141a282c4e70a09140e27385028a03139c28041f7839607da0fac1cb03e907ce0e581f2886f106421b4431883210c221ac41908690ebe1a283ae86ab0d041aa435786820d5a1efc4e907bd1426273850886db0d0c1b643e189d20f821eec4e907b90f8e27483e287cb13a41f2471d89d61c7238ac4eb0e291c6627587188553073c154508182863a020d2c4ed034939e62768e78834f13b40d341a989da06a238bc4eb0e2d1c6e275871a9ff70c5c7fd500d8dbe40327b6c6ad1ed93bee0e58efa9f171b3436590110d4a3e2a0d5c4ed035541fe1b28464a0fb0fe42ec8e649f470d8c201839e9ceb11d426f815d1f4639d283dc48b0b4e1b22797c6b11e5d41e6274836308c941de32e86cea0eb05bc0b9811b1fb906162768184a0e70c5c0a582c8a0e31f9c427506f86be1f6c1bf87bf8f7e1f3a836c54f0b653d7e0a18170900b1a9c36686d10ce23caa401cf4d06f91d6626f8f5f10061ffc402883d10821d6482e4fab89be3eaa7f5c47b09aa3faa82ec47b05ae018c2c2905ca0d704fc7df44f589be13d2834c47b05ae018c2c2815d0ebb1d74362506783623d82786c4e703623c32832c1231fe1418e2728135033541861f7903c9d0b11e40318e84a0bf1b8c37085308f8320f43e05029a0521b2a82dcfa302ad402e2f2905a8f6719f4805475f8ebe0dfc3d987c48ed31ecc3b44fc189b23f0282ed04302b9416e2ef8530a0b313647e85057856205ba82ac6c5106e214e42a84e310a61c3a829c4e71e3d414678e86c4a09f1aac826c67d0d993dde7bb843d087639fa825c6ab0da1412633e86ca9f83139c0da8fc0a08f0d241c34433890610ca780c4ed063a3c02213c415084d411627384110a013cd627381b91e693c662728f18a0871124362501b84e6406a820c48909ce13640dc8504a07f0b4c194503d86be0e12415c83b107a20aa81dc1b91d553eb62408faca073123c36650378da215ac23250358d4e1b32819c34906f940c601f8128a05f1e7c393c0070ff21c9a807c319201d40b626481791f5313947d444338d1210ca815c13502b53c8e272869908923c8c16450298c661c02813c2d31b39409608481909e0713ac7815023844a340a810c415021210a280ac30920391d6e3e1875a907f1b142f99015107d1f9e40287e68fa721543e9501f8dca0bf433e8702a03b1b9417e8f7ea0371604756415f89b2139c0d884890a09055e0af843d02ad4066250849303213eb620c8faca02f06b47b050158c5e20b6417882ca027114c23186cca0231aa42c786c8a01f0a6478b500389be400a806c4eb0d4e1c5a805c70120161b327d6c67b1f593f262378fc88867106426d8432a01304fc27681ad034a05cc0b780b7201118466f582250c21402e2f285df1f3d402608c8fdca00f200c40287af0655401627681ad1e19400e7b78fc49e3704440c8484989ca3c6a163c2c7109139fe2718e7ea0033f7c3614f5d89c63d727ffc10902b13fae20a81111fd53ff6092811d003d3fee276814b030e06aa7fcc46108be0b227fbc10905713fd626d87069fe719cc2984fc389be131c36b8fc2858f212c41c42c5858a118c1634e7f9cfe066a7f8c143090605ba7e6c4eb1f993fbe25484ab05d93fb620a8feb8cce10a27b0c4ed1ec13c0e18c8f029fd3135423d86671e653c660cd8f1906513f9e2bf85d91b693f9618c8f649fc7) (ReplayFast.packedGroup 6 0x48be01f804308611d3e29185290c190cf628b860c830307ec35885710e39045e0119063033e126c0bc818102fe01243e38117067a1d3a916c4c709e543c6878876ca45711ec0ad522988fa135c2825227893a0f2a912d0db1761488e32992218aa21a3a90dc42f24363e4290fce7b0e0948767c8842f020a486e0208126a43312a425582eea42f0eac00f521587c60f8423084bb0355484e01c803d086148462bf8e6aa41f152411e520d80f201bc00f520b88ea13d279cc6eb1e71482604180f2a40f1624902c7f70efd48061af837d0f824802901c187035148063ff91809ddb14ec7398eed03d1477e04191dea173130c85c5161a2c20d32851c183214547fe36182c70df547f609a8834a3f71624033881b8e72206a8fcc3eb07460f3a8fbc5e90e0942de2f98712828b05240a24fa587ee0e8c1af8fa4a1370fdc1d1909b216d47d620385069aeb101c6ba51b38bae46ca8f9c485081a14228f8cc5f0afe31228f7c1111af547b60bc9062a3d71fb436251e98bd21c028f3c485081614228f2c3af097d478e3488dbea3c31dec3a051df8b56103c1cd51dd8cce313a8edc5e904dd474e23991d2a3b317a41334e83826a3a0c83151d7892613d28eacf6b09e5474e236847b148d47462658428a39f15ac2b4846499830fdc7a74a4b949611d466050b589960f0485a8428a32b152c8ca4f519ea213ca8e6c349084d472e8388f14a3933c7427947db86921f6a8e3c09103894716202850685030a0413751c3849a14c23c5c78b0f2947061b18401073d44de2649136a33b13248ce8808a37f02148dec1431d3946ee2278500a37346341cb51b78d0e1c028dac30d05ea0a647f751b38bde19128d8cfa11f913d4642987fa825f1d8c7a8412b825e003409551af852246b617c9196a3570c3c19751a9822220d28d3c6670d85469624585a7072d468e18682f505220cba8d0cf2b0d95467e2b681faa33b1ff43b19136a3370a9414c8694a33311ac85b480d812e007a3a6c80d0e99465e186832ea32b15243805193851a0cba8c8c5490d953c8608884cf02f23c847d5518f894e14028c6c03706b5462e1a284bea3131564346518786120cba8c2cf8d1ced460e09882c8a303130c279517f8c060f728bec3491c6d45ee23181aaa2f31c5c38d90350da21ba437391778ace152c2984f959f2a1c528bac45308a20c347b25173830e4072818c299203a0ae415b8103206145c634e86c2a2df16642d28530a2db15442e28530a2d7094417447bb8fe21eec1a651698532459e37582eca2cb16b43685163842a381a8b0c7bd0efd457e30386050a6145767c8842f0dfe04848adc55306ad45662bf84770d3a138c1d1835f0be60f2c3eb87d9227e216c24c870ca2af1f4c1e6515582f2066a8a9c36d08c945461a48e5a8fb7132c3ed90b50849453e2128fdf9fbe1afa86cc7d710b2436289fc7c10f8e0e14098913ea29b1f1c42c4fbb85fa3eea8a5c54b1cfa148434751498aae0d4a8a3ce9509e9451642091439f1a13d28a0c5e506ad44fe02e8172a27b050c0b9513b86c60f7289cc18510791bde3b18f530ded44de0bc8190a26b0f9406983dca2670e8c3d351318d4a196a897c03d06a944b6231816e86b3155c1ac512b86be4232894c48f224f16a43685125898611a41fa83492165448e05e801ea24316a436550b9a17210a288fc05303f5447637282fd0e0d1e163f98784a23716fc3d351198d4e1b4288bc0c507bd445603f816aa2271b7c888c6a70e29443e03f8172a21b0a9432d472b889e11840b840078e56001a885c5a30a6144260988198a20f123c0b851058b56103c147839b04820104881c55b06b53ac615a8eb1057d44062318172a1ff1f6440050fd827e05ca87dc3eb211943e62d3839f0736117c369907aa1ef0c2438b50f59ed21f4c36b85f30e1a11141e850f3861217bc38e50f18ec6063a7a7c34909963d3c2135001a00210a2877c03d06ad3f3e1e58fcf0e193a5e74b8240a1db10048645097a12e10a2875c7c106fd43a63e88766a1cf16b42d18356a1b71b5c34e90daa1cb0c6c871c6eb0e2d438632e86cca043197481050df8dae1c3286ec4490d85436e2f9870c9e833d040ab429d8d5e0a7432d50d98796435e24e870ca1ab1284387485588fa2152869c53121a30ea42fe83dca19f1b5c866c69d0e193e1e0c381aa80330064093435186a23e1a7a6cf4d08490a6e0a3829aa1971a743874ea19d420f641d750c986c60f7a863c69d1f85205e1af83cc8fdf161c3f78816a18b121c2844845829a2112861c4870a01430609a8179033142fe26186671cee3a6e74d8424a17b132427a817921771fec75b81989f47020c24585ad1f4542e62c687fd09e942de1a48427077a42d63e887e4a167109c2c687fd09e5200e26583491006109a397c3cb0c561cbc41847bf86fa1efc1de4145828a007a858c69d215f1b5c38750ad830e069237bd0190ded42ae24585ad210e0e72854c84d0ded0a6e14d81068d2f155c1ab46918d2e14643484fd588de199c26684291e8616342248fd4a14f3b9c73950a587460f32851c145020d42862b881faa13f10dc75f82be8e331b7c38c4fb589a604447e483491f691c9e39387f08f931aec3e4509d8a9a0d5a84dc6170795410e7d087ed08f6410c7e4509988f604447f590979e820562848d0910d7d))) (q (q (ReplayFast.packedGroup 6 0xffc7aa4ead86163c6421e8eac9eb70c2c7ad93439d6e3da49a15347861621242508f5c9eb70b547ad4f198d3a0c2c1948f190f52128442953458bb21bd29a1c30b2683432c2509062a67f3adc7b4819d0942432a99ec47b05aa1b1299dc69d18dd30fe61f866718754ce60eb823896db0d0c20d846494f72db42c28a7aa66f13142785335815602b400f5333853e4c6609e8106a25b1144896405b8282016a693cd271ca208746ed5317839e072c16552ff82864c640b9508581024c5c97f4f4d873e0e6441fc54d06b51b1e20a84cb0f951b062f986c10c5e10e484288288d831a7441f406b9e9a0df2034c12322290006034800100d510ee360843b0d8d443e0a1910ea6631a741858f46a65f100c864532d8bb215fc1fb83a306be1cba995c48507fe140a904c40f24114ca62038503089e114c1ef84bb03494a9626591cca4d7072c9525169841649aa660c46b19813a862538ea09e9f11ac7a7480388d6200a85fc21524ed292e18c9168882f474c52543a788d242fa07fc41701fd0cfe19f83a69e7f05e479f531d89d64c72931c3032635208e2b38822a2e7015c9314659890e40d20e9c31722e507060e081d28caf195c29385210c1a196438e50b388d2130c85941af827e06ba8bcc47d22f13ad62448eb4a64f136486153258dca3bbe17e8eee9edb0a847b6526582864992971c5f3244e1c4290bc6d706163dda0efc3e307c20dac90b41dd8532077c0ee92e2835f06bc7d75323897e3a8604c8ea09fcb1acc7f248438746210a990c1ad027e05cc0c28fdca63f0e8c1e6531d88360d0c24786a708c94c6e33e8700a63311441654939925e199c49c53178a46146c2da92f30b614c5603f85b2a627215c7a986f2a62311f426b842ea60f0d1429483430a46101c983530f86820d0c291851b090a10341cb8399010616c2986c28706030c0419b530b868214b428d8483086210bc091868ea61341c437a53078c160f72982c60b07c94c0e25e8704a603245c2f98926a5e7103c97c479d99f24bcc3ce8dc5042a342a97fc341068612341ce52fd8892066a97dc30525db0a1c19b42e585ca12fa4c6c4eb08360d0c35992ec93071b9425f4937868224dc92f892e930326041f583f5130526064c683ef13014be61a08343010212341cc52f7881245fa8bec3e922f945fe1a2834322fd4bd62f483070e014bce67c8d151b96080c6f551a586820d0c8d252f1891e413a977c48f08360d0c35592ed82861192975c14b05994ba633e848f20694b9e4b3834912dd4b964c9898b0692268a915c2d524554b8e16281eb03da3b7c970cea505d94b7e17d92dd83ae0ada1d5c0b907560f7a2e3d2610bda171c38a509b86be134c23c83490222109c40187df0fa6426a8bcc4d70861442e2cb910a904b11bc41245cd8ace173429846fb890e1a9c8bc46f58dea124c37d52db89123c7a96cc49309423ea296bc55306b54b56004800b0181248649089230a614b4e0e781cd05e13b160268ec48743070c1d052d18ada07d2967c31f05d9075601581d4a59b1cdc3c641f9846207e2965c299063d4b263be873900c94b1e03392c58e721df2961c747016907568f081d4a5832c9c1a48b2083f315b402881f8a57f170412452bd85f6337295dcc1f182e4ae62f98c00a56f15c40fa52b58be62a22029c05303e54ace2de85dc9eff0c2c5df44b1896212bc7bf52b180a207da957c05103e54ab63c5827aa5570144954c56d03ed4a9e3cb877b24f947868f080a0a54b07dc00b8530a5471b5c7bb41f183e20b2a948c04b25214a861168051253f15c40fb529d8122092294dc04b03d14a662e18248a52f187c94ac5610b114a4e02692918aca07a2947c5c325014a3630a9260a51701342b181e8a50b1744942528982f213240c752878da21b342c78f82a49f1a0c927518188d24602942c5710c254a0e3fb8786a5030244936d26d04e949fe2b88ed0a4fb00ac0e8527b8912141293cc48f0da110b615b842d0569028e016834d1d76028a93bc0251ce5481e2b09206a4eb023493752078a76481c9394f978b8a15c431a8f96a4e700ac7395271871e3afa937c5c304f249b63c58248a4d701342b18ec584f23b140f452698a16143c2ee47bd80ce1cee3de873aa4cf023412443cd86be0fbc1e65265891206ec0b7526388c61c5438b8571058607ea930c5c50bd9497e24084db0cf610ba92ec60106d20f72927c48f0246493c21a525b8a921544364525988e20fbc279522d88e248b292bc471052d49560298180a2d30bec8b4476b8872111c279876b0335494e1f985f324a61c3421d844509e643fc1e5525390b621743ec8f8d079610e42795251890601dc090816c8b47168c367524f8d56050c3678171249b00dc2a6839306ad492e17c8330a49320b4400524789b60d6a88fc36f0b5d34162a985570e012db6560858114ed29ee53d857f14ed2d965b6857f16c933e667c82170416088c67b4cf999f208741028d0499f3447c67c524585f248da921c033010d49060748da2a47f00240098128a47b3fbc38248238c66208a91dc1df24731a1c15b4333850e0cca91bc287065d48d62bf8e409d6b06ec829468589b61a1475a842ea3934724362511f84223702828c4730b02414427a4039807204b20cac571223d06360c68495032948ce26d85e50d0a1bfa918c4c509e5) (ReplayFast.packedGroup 6 0x44da86dc47328121fec7b48b8717120fe486d8db308062e0a46ec17908e650243fd8eb7026a0664057902d06121ff43b187ff1f42131c08b840f285e3e3c16b805d010601ec038815916c6237446f8edf02120a6414d8ff91b66007c1f583ab17051e9ea19902d022e1e9ca1c8c35187a1764a1b851f1b7550e6184829917a60b14a1881ed17ba50de35c85d90afe36ec9d48db88f4f05e423994090ff6131c08b84e519aa3c0c5e983f51b6610245eb87a717c550d608b89f29f1f103c7c780eca85f05e47c7942ea867045c54147a787461b5c3d354318d7216dc6dc857f0b0a2e1aa17c179026a05740cc805d015e0a2c075531f851603d40758409015e4c7c64e542d87ea3222a15d0b10fc24dcaa14c67705393ea62638fa8a39b0fdc8e6542783ae0a0c11c51a788da469aa12c6672121508e0bc8820a843197496f51d7a3ae432a999c1892665507e03f828302e6090411c8141233d507603e941b823e05aaa0cc27316b920ce7818c1e8fe71fcc41953c3863e369a3a8c1150ea202923a9d3c3064913e627c80f90ea532be09a878100ba32ba08bc79f022d505e6df8db90d7a36729fbc48927ed1e7e17d8da28ea71d4c3cf541585aa3672a06c3ed15114eb61de93ad0de51dce3b9819aa817367416a93c6a80b13fc3018405094e12a41ee845f0e294f1e78189f0a2570fa489550e9874643a41df4117822e2eea8eec47306161a7409a934325b224b63fd940d1cfd045e35c93bf278e21747c6892d23c6045c34891dc822f4f1c42e8f8d23c624c408b8a1310ae1d8c6158ff115420424a0251e388e65022496d3bf23c624b424493c710ae1d8c612814302de042454e940582f2502a9b9c4cd26e524b6914892d0cce3cfc86a89ba925b24b408b8a10a77f50145de4caf82f2064c0cc832b013a4efa5c9d415195e16145c954158b0215fc5c5541382124672a08c40d1d71503e2448502a1d743ac3ff540d892a13d2a05c4d50321502626384f4a80f0c2487150dd887a43729e1d3c310914fc616a902aa3d711248f551e3a80a2eec26891e324524fc4a0381791856485c61953f1a80a478c9148bbb09a24fc4a03caa108e613d43fd8f69278e2a929f8d40523c648a45dd84d102f24fc490b8bbca7e3316c498811727e2284c1698483221e2daaa02cf031751500e26886f9093a0ef2a00c40f0c994ffe34c90e2a7871eb421e93c2a7fb3c0c5e751e3a3c62eca9fdc2710c894fe6139832aa7ef1044284509187ee42429faca7f27e704444f753f18d3a0c2c36b8f5ca7df0c2c5de51e39776199c35c91e2a7db0b5450353eb85a64142852c3eb21494fa61698b748d830e8c13986c096d30b4c5b453e786924f9a848c4cb069215fc84853e788da132c21253e5888e066a9f1c5d70c9141fe35a907e96ef0b4c5bb53e18d660c6438d53df8aa60d4a848c47721214efe05793bea7bb0d8c2018f4ca7b7050c0428e9ea7b31a1c33a8530a7af11dc2658349084a1af41be53d5880a21529e9c09d04c9453e236914ea7a31c8c3a053cf8aee197435f503387ee40ca9e0d3c114654f3624283ff0a01424621287e50b1a1f0c41c9090a797160421d53c9861628122e9c5d3075d4f1e18590b0a78b0a6496f53c38fda43729e0c34927614efe13880ea9deb11f477a53bd890a0d8c1ff83989dd30d0c77453bb9ea61bd29dcc3730f8d4736265857f239a200c2c6844510723ef29dbc69d194d4ed60ac810922f14e6682f9398a3730ffc1b1848523723c629d9c73f0e69435616a847b0d3a0c2c86a53b19b523d246d844ff8c0610148e284ff0a014ebe7be8714a75b0d1c32e9310a75707b416553a98a9216ba037c1d7050601ba9d3c3a30d8d4e961858c7e8aeb0e840258574a74730341398b58a743075c8ed539f8616304a965c2f125960bba0adc6b10e39045e16a813508f6139434e830b0dae1c3c9a0885910ba20dc3aa8f250d861e040ad8667022d4d0675b8f6926814e762018390a7371b7c8fb53998e0a1c0c3398e7a905710ec415862a87a70f4c209539780c605729cac03b26b51a3e28d852d0d1d4e4e0fd83690ae20f9228fc5150a3d1ade291852d0d6e2db29c8c51b0a4616ba76ec2391dba09029c7c52303ed4c1629183430a520d14982500188da40028eed1dd1b7d440e0219102a71b34141a9538b807e079286ac6c3106e3adc7b490d520c54e260f88e7aa70f04249c2c1d7057d4e0e35a86af1cf507ce0f981f500ae15ca34bc47d1dea1a5c8bc538183ee015c164537f908a1192037c06f26fb07ac11c537b8392073413253799ed2432a9bbc241047215b473e53758c2a16045b2509d871a42729b9c46d1fd94dc62a985c90bd94dbe2aa81e4a6db172c2f6451f8a3e17b29b5c45108a60b2283cc45308a20b2c98b9078a6d34d8c9105367949e0d2451e535184764d441205359a6c64d629b2c6b30e3538ce7038e330c3e38c29b1c5190a4e17b29b0c24b20f148c61f59230a20b020c88251238172448a9afc24b05dd4d76766839aa6b715640f253598aa21a329abc6df0e0941e60f5801e8a5f1abc2979078a6ab1784298535386220cba74dc3f506923a6c279507986c641e41d58844a13f427c7c8516b861a0a64197916b0569427e23f909ea6a301440fd534f83920ad29a6d2d90e1d4d2e32e8706a69315fc89f4f19890a)) (q (ReplayFast.packedGroup 6 0x1e0440e828f1fc2065c37282fd108222ac0498aac9083144c147806905fa1b943c0843301f6207488a8109032e21040498aab224a2aa2420c8a9224a229a40ed11500fe0a3c6d18a7f19ea1b7c1b78433283a0abc120823922e60d540b98daf08a20ddc38a86391b651e066ce82d513711b0622783de81273414a0e807f221e0a6483c818b2596025c04980ea8afb1b0c41b91d710810dce3c090cb06e645322bcc7fb24ad144e07d836f0d72065c36090270a2616dc2be857916f22df42bf830b063e36922bcc06901f61b04813851306de1ae42db8db90afe2d94219829905fa2e645c985790e4b0d246d0457d96a2050c35983191df20b222bccebf24720d4a289c51300d23f848138b588a272e2c0bc90270d8203ec03488090ff61ff43ff8eb70b1a1f046ce8be90a262df45b0830b0866066c9f48447171a2dca289c6c1028601a407d9027171605e440487fb1d6e1ff42c687ff0f8236745f484c908ee13945b7869d06163ddc0cd84990dba1b6c223813b0272144c46b88d511b2236c5b383f527ae2da42418ff1107a05cc89f8109011201742be8579103a1c9c016837e8a272e2c0bc88090ff63adc03480fb08ee1b0481384c91b3a1ff42c687ff0f822fa45b7830b033604e42238f770db61b7434e843305320bf453d857d0af21c9447288e30a251c961fa93d711d223ac289c5130e4a0a4c6cc4b6f96de2e54219829905fa2e748928fcb1d352fa67818b5097230c2c1924b8d87ea4f5a5c5d02714e12dde1af92570ff61f4c87d4b5596aa0c923d7d1430f5d2d5642491eb0f592b1634e8abf0d8a124c8a24abf8d3a415238ec6990e3929ee40487ff0fda03ec23b86bf0cba504c15c4a7785aa04d423b84e50d3a4d0c1858e7f106e1d5483184990d8a1e049dc876e8d83367416982d513cd03ee03480fb16aa122496d8fe109b23aac28184070d8201fc8878a7702f205cc0988c770d3a0c2c0cd877510be1c4c63985f318e129de5aa806909b23aac54246c196aa01a426c80fb0912140c20383e71d563f8496d86c102f229ec16992db1fc2136475584890a060f9c20386c102f229ec26c84890a063aac7f092db14ed29ee5c88b8d17162e3c34e830b0be61c4c42d885d0fb23c949f2908c94ef122453d913d01ce29dc7034a7b98ee3ab46394a7784e62fa2360cac514ee2b0453d8abd157e0b4c3604b5581f62d5461f8b77237d4c2641b849326f146fe2468081032e44f486dd3a52785341608c933296ef30fc07d8b5516ee46fc5e44b77987e03ec5da900f16ee367261fcb5501f64c2486d8d05187e2a5a98fc30b155d3416246808100d210cc89e8fe3155e2aac098830b1cee1fec75b8f691a094c2607d8b552412436e04090daa4133c0c54051d79ed23e348eb51bd839e072c167512d8f561d8c80c50db954e4672756c2730b023ab25aacd9d17ce03ec1698a85233a042488a8b5481f701a407d84d91d5650544fa4fe189b23f827fac2fd1b4536de3448ef49b4f3c7c2288fcc9847197477a40fb81f650544fe42438ce6443207ec209252103eea0a89ef282a308c0cb8db70ff6201c75b87b1278e4f247fa82d31b4e0c7c14c8d9913ce020c67a80010e661cc412180fd01f6066a7fad3c906493fb617e8d9a9b2f0c8c6cb4f8f851e48226dbc473101213d426289c29b6b1604139862e9a0b432c250819a991f073c0e682e898d334141ad4c498d123fd2611cc2317ce27d473b87ff1f4204d416a8fc91509308e6348c45141647746248f03184531a65f28b7fa64a01a246ec109013a4a22034c06911b91e8602e8aa685b31e8416c47e58ec644da3e1c28b04dd01a608b8bd5022e436c8de80690f86199c5bf87e5212231aa5bfc4d1010231ac2ec816b08da199c5bf47e58f8611b433391bd21b613446348117191617643f2911516ff04249848fec8fcb322c33386b90b6e2dfc2c08db726b236d23e1c11718d22f62034d1bd00d2436c24484d1022e050c8878c8f08ee3e3c333909106922e1c21285850fca05cc3e1805d22593e3e647806921b612248de8c69022e328c1fb8c3b201e329c2849159080e3272647c06921b6122488791bd022e4c7c99d91f31916323c5bf85d90d3a16047c7533b82863f8c8078c34a63f436c0a18c69022e3f8c64451bd80d24fdc86d512d88ee453c2228382a2130d7c1f4837e9f1f11b433386bf277620e2634d22900d130fe04091bc954f04240b5406980d2045c35c879f0d2230fc6df47a7813a4c7a1d5c7151eda3df2034c3ab00d21e9c08b8a09090630840a1910f1fc650c461a40698f4e0eac553811713e601a4091816b010250c463049bf8aa61544217493d821244da1d5c3ab022e2eaa1d5c9bf0f4e045c2728aa718d211cca0491090ffe4cec66a8a1d0906048c999816f02d63e3c098846118c21f1c1af893d127e31947ee8409075544263d389bf154e05e408b847328121fec75b87d321b6120c091816f225a3e3c0988c6103360c2438d85ef0c06318c8958c64a1b71e9ca1a4f8f8ffa1d8c3fd8eb709aa05e40408f8f02da02bc8844aa7822e41944f949bf8f4e045c4df8a9920ca2a9a3adc75b20791e9e08b8be1286605e47f4811717b248a408b8bdb11ba045c3d38bd491bb045c5f047a7822e2efca19847328121ff43b181170f4e23746ce8f0305ae436c0418cf502aa) (ReplayFast.packedGroup 6 0x1ea25c2ceb71ed21c4438984a125f92e0e2ac869496ff09ac9b7826496f31fec27b4b7385460b225b1c6d70df11fce32e8f148cd71fcc33547558eaa3e8475b87ff16c52dbe8858b69850609025b3cf8d1e4a2d8e905849520c52d862cd86ca955711d4a044aa985aa286a496d2d9026a11cc34e934112592a9e05885f70e4d29d62ce8a74952f0d248494a7b83ae0ad253ac5910a6128d620d918a945b059411f496d85a64f2a4b4d189056923ae3bd927291d315fc31548e58a3614b434948e3898e3c5246ac2a3263122ae0e7934e80eb01d474f4813898e50243f8ce930df11ca639487f08f8f197c40947b784aa0bba3d3c4e924ba1dae2988ea51f710e961b4880e82170fbc8759258812713248a3928880db3f7c2144069813e024c03484e500da042c1d284770ed6325464984d909124b6c7f08503082a326c64b83e7080e1a74648835f0be64d2486c476b813e1e9c24483a500d24b6c26c850307ce101c049876b0f6e31bc8ac8c648f6f1e9c03480930ed63f84635476b874a042c04f809300d21dac3d384d909124b6c281910f07ce101c3e387b70afe456464e87c9a27a3ca402e810919811ede6518b870f6e327a3e3cca7171232843dbcf290b0a0d7c08488028f4f01b43db476b80da024c0348fe117b501b604984ef1756024c5ed83a5013e024c036876b00fe22aa3b5c09317aa0e94036847706de027c034843301260fd426284f30ffa1d8c3b59431127a44523b5c7c702d501b60498bd5013e01a4219836f0f4e01dc1aa807f00da017423b809307ea131427987ff0f821f240bc88d506921daa46ac477070e44246d4858508122e0a3b5c47709e61ffc3e0896f12d6319c5c28585070a3b7c80a876a8f9311dc26283f509e61ffc3e0807f00ba10cc55a83490f920e1a3d3c09317aa11dc26283f509e61ff43b187fb0fa6027c0348433012623540b581090f8e1e9c94448db88a2440246cd12517a9235655391248f93161453a47c782122acc8928ab48edf15dc31543a5874a027c040848d227a1dba3dbc09317b51dbe0498bbe8ebb044421443bf822244da1b9c341085d03ee007801b024d027e0498069013e13647f08eab01f628bc51a8a2d07ee15fc1b98a39077e28c42038eb927810efe34e84770afe0fdc1d1835f0be63e943978fcf0fae175c36a87ed0d7e0bfc9a5437389b23aac5168fe1146a15fc1fb86df1e3e48a428384511466101c38a9091146217bc32e83a306be1bfc2eb872e81f7024c5ea809301f601a404f8fe109b23aac1b983bf17a611ec09a86b909ca1d745ee83f70afe1dbc34e87c70f921edc632840727620d2463347c9825630ec61c81111ae91ede1fb84d91d563f8417e829924762f5c20385031b62114422993ab0b5d1dbe1fb8ca70692426c9d8840719411d763db847b0d7216dc3ae876f07ee15fc2038db08f6f11ec16b90691f6a4eda3aec47b170e328c16b8fb4878311ec16b85810eba3f221dfc09f00d21364755809308fa0efc3db8c36877f0efc04f847d01f60dcc03484d91d560f043dbc689262244742a990748783024c75c84071872139404980691fc204d423d8c3d078231023b7cb89170e2e0c1e0c69d0f8d0efe04f806909b23aac1d2c09317a50dce23d813500d2136475581790126139436f8f1f1b4e48a42838cd508a20c24203871520c617bc3b6876f0ee21dd42c68fa10fb20dcc6438c931922133c0888fc906be1f24214437388f62f4c8958c9d02224a921a7c3072709027e04989f30126042c04f8bdb08f603ec049806909923eac81687fd061216345ec811108524a9432e8c63186e043e17e9030813f024c5ed80fb06e6042c0fe847b026a05e404980691f561fec3fe8eb70ec6066405788d501063e3c04f8cf502aa4a2404e828301d5042e0498b7f1755027e7d587ff1f421ff43e784c9235220d40ae8c93194625a44b6810f021601241fc80670e661cd438f87b7013e0e941df83c10a7e0d3a46acfab0ffa1634816830908f6321c6448c350222474417e865d20623182455c36f28610dce04980691fea0dcc6ce43b187621b1a3e3c3f71f4a17cc1d1835f0fae3f3c24c87c6903b3e4421b847f1d7d1e067d0902a8a271a64879437394120b5c5b140fb9506024e07d88d9103a0dcc049851300d222ac3c088d509b2122428183e7080e30cc6129159184d236640e83730126144c034878111aa3f846164781903a144c1b98093221e4454244878091af3d74896832491ab4454a098c2a91570dcc03492db103a024c28991150f0304248ce8bb486e722ac03487812816024c0bc80fb08ee23541b9857f16a90dce7f088d7142a0dcc62f48d791aa3f844ff817908ee0dcc7418109022236dc66348d59fda4fba3c0c78111570b544f7881d9fea01a23c0d40b01261e049cf89fd02f204d442447819012201c3d883252792202440387b10ffe3e843fe87630ff63adc2648cae89373cbc9d48e7d0dfd024e3c081970936024c98f93c281271ae440e80fb06de22ac2bf80690a261e0424d8db92722065c53f86e500fe0bf414c8093045e4bfa455c81d151d126e540900f14fd0dce09a847709ca1a74185934314ee20dc3aa849b09420dcc362457987f615e2420c3fb052d20762898781222a04240348fe101f6207454b8aa1221e120c54f91251539207603480fb0a26)))) (q (q (q (ReplayFast.packedGroup 6 0x116c35486a5020614c482f9282a86b0a440d98334a8670c341984f8b89b6120433d8f8a9fb706dc7ed4db1804e36c2a18c5fb0ba93e3e3448f8ea85f005c00e814f16d950766f882171bcd50560dc8da099ab05e42378cd4a827100489d4f4f80c604447a7510b8372442a64ec4cf1939502e3bd81c0a7db104442a44ff89fe180c2549110a5073b2437f517d86de4f7c8be46bd8a9a43ba112c6230d7a0dec112858a8f1f02441e2878f04913ede241842e8a23012403340f981f21442026c563009a4a0a117c22f1f6d4fa637286fea7cb158c94153d7806e456a9e5c021076e36c2740c07f1d014ec60dc8068a30306b40c281a5283a007a7eac1111fa945960da8f609ea30c2c5c24d93890a0ffc8c7913a9b1b122c355916499df364c6c6820319dd367e9d88c7090b70c148fb449d851a01fc07544919b3e46021e6c47307de12441e687d30fb21fec42d84f30926432a248c4730d3a12742488f508e1f05e43b9832708921ea43d58f690ec6406438753c38dc20a729e0c1b722294eee0888426813f06fc04f53b9861640b29dbc049026e05629d8c7df0fa644aa9d5c6a721c54e2e0de8e8ea703135c23e868326224c6c83a5379826a05e41858e7ea6eb0a1c0d9832ca6df0a1c8d55367899e1d729afc2d521ba48aa854c7e3094242a29aec4d9203d4d662678111031d4d3e35390e4a697136c25f534982f231929a1d09d0d954cee2eb8b62a66704fc0d690aca653123c0c1532182f20c2c0c987611d6e3da48aa8449215d1f6e23b86670fb501f603e8170a00f20241699006a63f01fc0b8531b8a9a1b228c3c179230e418a98cc48b073d4c5e1ea860ea0ab156482a5309839e072c1624db18a7236c2123c1870dd60c6c17741e79d9e3af40f3850f048d4a0e0f492830b0d35ae6b58d6506f233aa97fc69d0e25425e16985850d3a425a672c02719c9056e0fa92b702b54a962f48d9aa53b15242f64fd9899a199c7ec529b8d56123c82586cd0a962e527a0c2d10222018c7a0505ba0b613d2949c299061a0ba415b825106593dc67b88faaa4f7042477a4f9985fa3e6292cc1cf039a0bca92acb0306922c222a2c54524ed491618581790dae3d7422488489ecf0c5c7b352398d563c22919c4890372443a77fc5b30b621aac77f52179c8e1af4720520b862249128dbc01f1dbe4d7a2f2c5e5236d47ae2fe913aa3af103c2d3935d0f3947460d6906aa393123c8b251318a6216c47528671054244c28dfc54124e5462e3e98f69211a4626222870ca2f71aac164515d88ea3f0a8acc3f909ed00ce7ba9081006604b28a9c5150ada1a54367514d825a05c23d9c48f0f653e762f48f9ca18f11cc86347af8f5e0c9a756c2d31d59451e14c94209ecb1aac7b2514580b207da6cfd0150ff515a638186cb0d9a15a482f44f188e61a742bf84f126121afa6cdc6e505fe1c12085c47106be042a3ddc33b0f75365e6cf8d971b35450e13b87970e464a4a89fc56d1da144b62e0929ca21b0ed41bb834ca21712242845109872643ca880c61b2565426e2a2802f1ce51e46013909b00cd1e3e05a874b0f1d1e1e3c3879103d2001412450fb861620ba87cc1b523e53e563018fd31f2943ce2a685b4a1d710342428500a1d306e493d4fa58bb2135436b8fa51f361f527a0cf4118e143662698ef5262204241a390e90319321e2038c86834b05040d680bb034939be69283791c752b2630f86251cdd130e26184c509922b2285dc179217613da86bc1c9039608e284dd2c5038132e626984d51971425e23991c8a12711cc85e4f1d836e02040b54eab836a3aaa288cecf0e624a6c288829289e311cc2bf84f11e3a1afa83cc03520df153c0f24c47883e10640964b65a6ea2d942c28c469c47386c35e8e22a0d341a470d861d1c3141a6310861f1cc53fce26d92331fe61bfa82ac2b3271540c602490278042019a0c0d32322f505260c09255029206aa0a9c479088e054c1c241dd861a077414c82e9058a0ad415b81ed03d63ff43458677049e14c20eec30d03b9214e36b830b02f21dcc193844910a540563e98f69079d402618586d70e220bac8314ff1899a32727efc66721a93f2e23d82d50d85308e0848c2296c31aa435285311e4e2d827e4c21724e53ee604580a49bab014411480869b9337246ea820b1b853ed62b991529f0b1b7c7c24c2fa7da30ba7cec30726353e4641488310fa63e3427b8297092210e41e54f8f89b61b7c37f4ea1a6ce2902081c103024d3a4e18c86fa87a30c8403443cf87a20f3c22290d6990f02fc64381b5094e12ac1ef8461034939f637587149b630de41a6482789b619ec4134da582f21dca6d0c4112189060e8048183264135d6353912899ab0444741496992d20ae2657c4c909e9329e3338f2c99470b1429086af270132860a682c8993b0444417419f8616067a64ac1430d564c5a0cfcf691d6e067a649c4c709ed32460e781cb058a23fa643c1b52651235625d8ea08313062446a4c738d5e4432638c46b254931be23b913e98d70fb48ac41dd83920772633c4db22b93196263921698c7122c87c4c3f88de3ed261bc46f212d30b61f4906e97d30fb484d4b9d8b2a1b225ccc2ab172b194c34a47f1898e1fc25c9c30b0be62e125c6c5711e092e2e1858c0a9713166c367444386163e720cfc19d033e1284221485390a6) (ReplayFast.packedGroup 6 0x34c0658398877b0a644b442c78cce1a74163880a86fb06f48f3406180c222fc48f83bd090e139c1e4840b088a25fc353837d078d11161de891f0a0a11140de8da08a0b06f47ab4445923e3cec20583bd271626cc4d883410a52146c26b89930bda17640de91f325ca36aa205c3bd123e102c385890d0a52148c0de8da10c1252746de440b877a0f2448f890d12ce11141f683e912ea102c4b1444587920ef428284d712de1054260889f02f2243427084d912f61b5c4b383a309461f8c36388570faa247c22289750816258ca0a92e708d64eec43d44458be6423422290de8a0b17dc1e4891f077a121c48685010a0a1d3c4b790e90822103443d8975113e258c5f489668e9f247c1de81b928e517de48f938b077917d623784cf0eda1634a3a875c87930f2448f83bd09ce240c977890d0bea18541e38993112a0fb42fb840d28e61854a3e45f7912a18540088529003a146c99389b30bda22dca3981290bb224ec6c145f589ce4bbc1a08011002e3c0c44a89b1081651344c9898b11e6021c1f48063082221549728d2887930f2448f83bd1206243427392ef0022005c439891708165134208890b1212021c469849587d2018c69543c9921a0c2c1de891f120651c409883c90616455444d444389ce0d1420d84d913050f262f987710eea1f6442f90b70e22111436b92e307ce0fb49938990878f247c29485230d4e183473e437f82f206721bed415285d0ce61be832a80c3018448f890d06720dfc1e383bd1eae50fc48b892309a2510a1e3c1b5077b018448a437f922a121ca30894686fb46c43d64339924e4d3c48f4061923e0ce4030434b90e6245c97989088673240c7b388fa82ff40545bc40619216247c030817f0e9e4f84481417f82fe245a19ac0811d3d05fe29485230c12249c48685f309de24341f5834106863e446de8e5d1cce039406f84131ab2122c1dd876f0739018645f890d123e51dc4c094a516ee0cd448194a328ee185419c923108ea04d4483886103fa249c2fb85f506164b6414b8b670eaa1fec3fe87ff10ba067c22187cf0f824d3405983c9078e12540bf86a11212218c485837f077a01841be834b154d218609a88611326262c47984c500c60b4473a4861826a11d419c85f70bea0c2c96c829716ce1d543fd87fd0ffe21740cf84430f9e1f049a680b301620f241e3849502fe1a84a4088e711c221841de837f00c21c9c1a5837ca9030b440ae8063121148c643992ef257a23ea19ad477121211c448592310ff63adca40829110e60cd41868902a9030a4409a889b22aa23ec18487ee96ef52045bb890aa94b242ca3b8981121a17bc5bb9481a8ee2422895c47122561f4ca4054a38d4e39f2a50c90b293f0d2448447ef85ea0cba1dec7ef0a7214d41de546b825251aaa4ec5f3122d52161849154a8d717cc6bb948510e50cd60db8334a8ab0bd4a2a493ba8d624eaa4dc1bd24513c6e2648f1a906b0b5c41a54998a5214b4291851b1241525e33381bb1b7d52563338998a92711fca46c4db0682004400e948d086135ce0888d72935f221c3338890933f267c33389ae9313199c4c45085891a443c8425491835a04fc7f142c7858e469aa46d48d085d39b616a8e2c9b0f39b46c384231cb1523e1a08011003a45e4988948d8d12049aa45c1111b0d5226a44905291530d0442a8e57069222a2a44c4510e9e423aa43c4ef037d52160888910a90711a474d546b86820424088946b134552063fd9230a8ff12f437f547d916e268c4d88be9131551ee0de89669d0306b4740531d827e4c720d0c6a70342518a205c40b234951e626c8487208951de20791a486ff0d7c1f7906102ba0dfc29c82d10fdd51d632e8658834340340d08f56a7f30b449fc54738682004400e917926221a0c093502b9f1240aaa38c6ab28c551be372946696db12043558b6ca8db06fc08b546b89021a0c21a542f9e064394a1754698d065122a33c4ed030e28d2a32c2f90dca0d04008852d003a146c381812722f21a4a932c1bb002200749329293025951262419448a8c7139c2438b6ca0f308dc83c524b8366492aa30c6ab09da052c5b6545f82123dd2a2ec3e725f22602830c47120c14c0e2559302a47b1b9491e53558bce4d52a2dc4d90a0120d62649051089220d25ccc55917311d36065833686c30d7c1b0874ca8b32a145438349151520860888820a8af17cc6de519f8472467c1205455851a0cb2740c13f1d01492e187924a89230fcc2f98490a8a70a3c2d4864ca30b461442e54518fb244aa6d3c31b1b4d2afe2bf8abe89371b7c24d5227890e413a866c35f07e217cc91390cca89f4d0441b933ca7870804702466b8cea4f0a2a1c5430cd551363559446a24f1aac893544b88223ae274ace950319512609184349ec73d447b15447890e449aa22c6831de9510e1f685d90dae2d8c2f9918b108d510616a8fd4a5270bd4949543f836a36828c6c4871fa2102c2d38f4509ae1b2c22f918ca6cb0c749b2543d880e442aa1dc2d519a946361cb93190aae4632a1cc45f0d4a434a7daced71f6901ae235834907d20d7c035543782f220929f1c00f01f61a5a788c179226e3c440cd4e278692389a0bac17505e54a0e2f793e2a2db1aa42c786d09e0f19348b6864a99f7343c68381ff19f5116e26d841924be19ec7d686cb1e0e0d042a6804101f6)) (q (ReplayFast.packedGroup 6 0x13648e242438dda090a457c6f1022d22a698280608ba74c1c03044b38966235204dc09b0ba5227e8bf8060913b4bdc03043ab8dd60eaa446d3091d85221e887941e8a5f1074297488388da2a5a036c46d00d921fe23691cc90f7120c633487989964662420c4711081090e357824290eb13648fb48638d5215b493c485b94360444552484b8dda31ca3aec54722c207023a7ccef0eba1d3c6c5475d8412081c67d474f84263652308c74f0eba1844110821f1a151d763a78d071bce088c6f8474f8e9e1d74104820b1a351d763a78d0f042238123a7c207041e083468a46c78e9e1b1c6e48207041e372a3a7c74f283a084c10d8dea8e9f370c6e082211b891b1e0ff820527851a3668e82031bad18262a092768a0b1d1c39e4443965e2c9c3338b2c88633efc2318f92878f01fc88340b3811602cc799437d83724fda030c51b0a4614b4294844312420f1c44d837d00c2241c9a4889e80c3110c294852d0a46146c490806106fa241a030c061078e110c44d837d086218243468f030a0a491479f82d5135d1a363ae88791faa2522304c061078e226c26a844306fa10c43048179068245e498881090cba064479f87650fda3e849af88791e062252304c19728da25c2218c061078e110c44d837d068210c44b889ab129e22bc4d68f3f0cba216ca248934886301841e393b106fb23ec03086b908860df448185290a5a148c28d830d211246d4985868d278a49aa1bec061078e110c44d837d0816240c439860911f60c341a08523002e0bd48ba91b5053210bc2188755058a197408481f72932245426a847b1012024c3fe809d1ea6249c14086d71095182636386090e9e21ca304c011003a04a435c852d077a18223a7d1d30e9d1b1e008801d02521ae42968939077a1b1a42dd49513551b1e3638948877b0bd41de474f929217dc4a74609a3a624e443a892f0bee24d2222c1d71d610df622180610d7214b428d837d29361a321bec0610d7211141be930e888b0d04988889b08860184486844524ca25241a09311113624340308443088a49944ab80610886226c4869497088b0d049888011003a04a4304887f088a261408881bd1af118261a093110c121d3c190885b00220d04988801d0252220c088947b1af1216e1a09311131d18261a093110c12216c49781bd2526252242dc341069206f46d646098022007409483410c12199c1a48891037a35ca304c3e90d7214a428d89a1037a18242f6899f27223f9a304c1bd082236ca221c0610c12110c483869385f21b9435c852d0a3617a442d870109b61a4c8da890290c313649524443921a01841e3860910c2218c26c844302ee416420890e910aa21ec446830b110e21fc16a889c910f29dc4438882913b261466a887e910f0d041f48a771cae0d24443488d97f2262c44a89a3026a0b5461f487b90c21824208945b08a2136437284431f9a0b7c8fb4863a0b2229c45183e9082222a2430c40b122a23ec03083c7124e4774481806108e6182430a8299113621cc48584c928ba0d2c21990971222234ca108e9a8c1318249058861111a0f1a304c917121a018443088630a52148c304889b124e245435c8011003a11cc65787fb0fa63da4866890312124214a49946a90c72184030890d0a52148c4318609113a238443d9457116d21ee1e38061121a21ec75a806890f7136435c8011003a523c094887b11ce519243dc97f10f625bc2f981111aed239e17e8011291e0074094916b28ae257a470c4d90d7225d48298eb528ca45d44a8489d878e0c84446c06900c1218ea448861878e01844308863111a3c0c48a889d12a21ae4008801d261e4ec49c88943291e21e4094857f29162522457d00f126922364708863134a110c0bb88af00c226c426c83c711ce261c53b90e91119239e4d280610d724c3a470c5290a461824457886310c20f1c03086b9121a23842f989ad261e0f1c03086b906824e444c5857f1cb24ec4a4792e491c323844d686b9261e1ae49c892111315238618589151ca6110c16f8e44915f218c4308061121a14a4291897512e222bc4bf86090be625d435c930f12c64e4490848af9e0624fa431c863113f102c493486390c20f1c0308473121a218c1f982970ff62e4c48348638e1625d445788090ff64c047a84861878e0184430889b036e0a1c2398caf0ff63adc17c918710e521860de89148faf1a749bc47ad8bb239a21e3c3c7117e4594481476f88c643923aec2d510f10f1e1e38914886b1f5c42c90cc878f22fc1e381af036610d23aac42f056610c221acfb100c21ae421a875524961d7449c830f121a14a429190e5286a184c9808e708ebb0c3c34747558a5a146c925868c886b3ebc229830f0dea1a3c21a474f931e199c4c846c78cce255a347c2f5066510d61a08011003a049c34784348bef044485c43c7917e241c20589270bee1b1c23f83410686240c7b083c71ff51b1e2fb840b09da018435c86c7027e120c0d68f610d6d1b1e2fb86f50d8e242237ac4db28dd1b1e486806107de495c3fd8f690fa6433440387b10ffe1fb43fe8f530d3a102c29485230c26226ca4c8873122e13245b182d5267a0cac2eb857727f517de2fb94670daa51bc4918911194e01822fbc4ef09ba240c0e988fa8a0b25fc4d189b3116e510444a444593122612205cf0312050f2633386f4878f) (ReplayFast.packedGroup 6 0x10fc36b84e309aa05e479f892326421db47a987cb128616fc29e83b30f09248e0bc8922935f100c306468f861a06dc34749ad979e40345e849ab98d62bca4d2c30f2869144e4048801105a1324169827327d636d4289900293470fe484a49a1810642aa4cfc1b51ead1b6636c911b0df1264e35590389323120474c4883860e4e1a3d0c7a1110505ee26a8f892455017e0c6819102ae00840be817b00be3cca22bcfb50595060622b81808def135437b498fa6223f1477a498d880a43124c5c48f2099102e18d840a85570aac9ad49898c2e4aca4c3c53f005a0d3231ec63b0c7a0e7a4c2c53b043a39ca2bac737204d080e025820300cd0846108857485cf023410182e6930719b432d4575804215d211ac54f046a16ca4c0c48b073125fe115927e8f1744b43c58278882f105c8e9846908de29424bdc47d2435239647285b6806300c485349758c363e6a00cc00b00310b3e2b982ce92e31204217867f0d9110be2a6854b085d25be0df8da292d31a9c24386590a961b424b3cfdd02d9258e03f92b092bf0c2416441a7827e06c40d34951802607ea4a7c03f20dd25262aa920e924f3ed416649238616248697e90ae923f186c4a1445988ae1164164491785f6336a48ac61b0b7a0eec2ee49118832440a485c20b2515242610593d12515106e20e841b22ed115620c8455089a4b5c9ef8037073d0b0616090a0920f08a495849038e721e6413a48fb806e4b5a474c53b040a158c2c448e58a9a0e6231bc63711a7171430648bf83c60ada44dc78320e2202a439c2d315b920e628a85170c151fc64a687268fd339ec6cd478388d63f5a389c48d010a3d52349c4a707b915e62bc8d4f1cae0ee472d45798af239941db8d568af30ed41dd8d528a53314c5848a9f10a63152291cc8d06923292173c5c305cd146e35586a7063d0b9e948878304910b9617382e4884b041409442978fe20a5a205c18722cd0d2e1a991492635035603080110812035448a8011084a0d2c48f91a512120fd4485434b884a102c4838011113e249c1a2806106860f7c06a89150c2a242c1fa834b017e477445f44258022227c49380d5122a102c483806106860d141ef80af12161314212891f08e613cc3fd819f017e22fa212c0110a5a146c2948523084a2484485834124be4694488949f1cad1096008889f124e035448a840b120e01841a1834507ba17bc1ef80af0dae109448f91a5121248b43fd8f69033e1c4445f89030612052c7b288fa884b131c349440b8022227c493806106860d141ee85ef01aa245420584251246131c2bc891f0d2711cc8ea90ce8af3004444f8927084a248c36b80d5122a102c030834506860f7c05f88bf07ba17bc05791a5121248b43fd8f690e1a11244a4889a884b102c06a891500220d044858425123e497c8d2891112120d246d490b3036e21cc088889a884b1a4c008440b80c20d141a183df017e22fc00880af01aa245430a890b07ea24241a591a5026a247c849889a86073dac86740d581aa0c0c0de8906860700441818061080a430c26b89111136130406a9405124e06e46438873117e044487d43038022102c18188fb0cba4bd2181c0610022102c9ea8911123e11b4202890b20b224241a484cb084a163441c87e90e121f7c7b484d90a0212244399405124e1a741a1834507ba17bc1a08e5f0e2641747e588e50612234c48383032325102e0308011280a249c48f869d06860d1420283dd0bde146c49190cf10ae21642c687ed08162444333846d0d7e242c2bb81a123722422205c06127aa00420d0c66727cd03560308343068a004420283dd0bde5014493851b218a22dc75c891f1246244434e90cf08da199c266885710b216343f684250d7e15dc8dc94a08023242c20580d500c20684484801112220f962038854834301841a083451d1a032c9de4011922e004449185d90a3614a42f6834122a100461f280d500c213a41a084d90dbe28d40bb80110d4e4c9c0d0925f201a518c1ff88bf12220c240988909099611ac0cd83490eda1634a3a84248023035448b85230a36247c008891111d2516c242857891d3247c008891101aa245c03085230a360ffc2bcc9090b5e15fc1a48578802303541f283410022007423e931122f21a24093898d120515e61a08e5888170354030840b09b247d2205c40b122e248c2ec80d500c2101c4a7440b81aa018420390c487cb174c06ac91700c20d1429483430a46245406a89070816182c454892707ba02bc05f8403117e24240cf857881ab2454030834512be22fc06a8403265e4be4057887308ea04d485e889a81ab148c2948061068a0d0c1f2860b11520f7406a80d311d2240c1868fc691d3245c48a890907ca242c99b87fd1ea6131449389230bb22d8a1f2c9090a3614a448b8061068a0d0c485920b124617b447485d907ba0f940698dba91d317bc48b891512164cdc400882d07f6248c2ec88e912a1257e0308957817e06cc187920292a33cec48f494f923e245c0308343068a0f74291851b24c2242c98785af1cc224224a4c4c92175220e1fb8882928f11cc562475d80621d722fbc4690bed250e26a8b62927f065ca43406b899601aa49dc6e9286112760db849c927311bc9dd49358a7e4432497c4c52905243602e8ce491e711bc9b348e7875247aa470c0351ba923562648cb8916f))) (q (q (ReplayFast.packedGroup 6 0xaea00ad4a30c060184353832121ca06fc2ff85fb1e06005436588c31f0500563538f452946180c03085ff0bf63c0c872859b0b5218ec95b80151f060eaa00ac015001e072445d80870e9d002677b816b0011145e92d84d90cf21bfa0b5c16b0842145a290c5211ea9145e35386eb0e2a145c79a86a70dd61c5424786590da21a543c285270c5d145e28a85170c5f50f430642ad84e62b620b5c6a7091e1b444b486590372442c8748407095212ac38a8f2f1bd605ac7b582ad1d520bc2004cef70c5e244c38d91d108d2123c35384cf08422ea40a1831927c23c5c1668571054613d458680090ffa01fc3b1893d1ebd1c6e77b900f179518be77b89131e062ea423484cf09ea201c3d886a71e061bac400882d091e1c6c368865d0d0219c479788111bd604240b89173284e18ba38dd00f08d2133c27a8801105a201c3d887fd0ec6123c35386cf1eda2dbc317cb5104e603542bb86a7064e23fc184871b0bde18bc1fd83f31782388c5e24b6f8d4e123c3678577201e01fc2d68f6d0d4e2dbc19383090e3617bc31783fb17812dbe06a827105f64b7c0eb81cf057e2dbc084824d27a60632489c913176928d651a82ca92273bdc24786a70d9a1a043688fb10dd63cbc6f589130d4e438c1848f03131631f419387ab091e1b3432e86f7021205c40988da515ed244e3538e7d0dd6123c36686710d0213ac13893a301aa244c8e4933905f6457c8b98cdb1f693ec6247931d1f5f244c0c14f9ba0c202d27c8cff118f93dae15886589eab149c3064ef7a69e3bda799c4dd2645168e7c1884b0b4614c277bcf331ded3cde33e86589e674f1c8068f0306122bac0bc9063205a17d45e44ef79dee3c0c5754ef7a78e4ff47f88edb86124eaa711c5a122bd370e17e866b27b2402c74447d7980e1f5c4fd493b9fa6093449d47d79d3e370c71187d69b87301c6e181871766292c5e34dc39b862f1c0e98bb29b873ac46e18c0b1812300c26a91e3178e1fec3fe8f611ff63da47a980d101a6433c9418b629d870c1c9d04eb5a19e46cc4a14eb1980a105e6038417178d396e0d8906a9b7713642814417882e36ec17a93b120ce2bd26ddcbc71b76105c80b8af49b773a7c20b81791806132440487fb1d6e36ec5d9814305323c8c9f58b569b7705e440487ff0fda1fec2398bb300fe3adc0a182991e460a0c0eb92df279e09020c0c6e509b2060220bc9fb180e105c6dd8dc3a2ca2f1a6ddcbc71d3e3c0c3ebcc0b1eb62bd220bcc0513f6301c6018bef082e2f1c7fd80af017e1f5c2f793e11cb51f5e7d587fb0fa647e45fd441785ea300c5f783f9037e370c20b8e9f05ea01a417f8b190dca0c642898ae10506365a261c1b50931105e5e38c090fae30145f784ef082e130c3fe8f530bb2250c6dd47d7980e302417a8dbb17b227ec36b87d715ea45946014a7b85f629ea74fc2f517b13a6e5f783eb07f232c465f848d01024f72658c3f907ea32c274bc5a903ae4d42746c14102e539d60db930c910f075c443459d8bce16743264e7187fe1422730c2f72865396e6058e5b17f5397e0de8e5d85ee368a72dc5f318093966353925b0b8d0bd617a8bc69ca712e425d82ec85eb2ecc18682f5246d388e7818bc69be3129c25c87029bab1b2c3528694893b02bc24e40138596375400981f688af4a6c22b4deb81024c526f3c1e110893756247916d225200226e5c54f0ab21b3a6e4c90f1f0500260fb92b1001245326e2cc0b269230226e1cc0b17b24ee457a4dc187e64052657c7fd195d36ee7818c0a96e7118c22985a90d9d1dbe997937689331dbc7df44978932125a0c0c18709da0c6c87281811d150bae175843e93d32dcc0194923924627a26dac26f04ca26fc9b64dad81360b923aacebf0ea9125e24b8fce9b5748bc74b484789ae11f48a5842f131d1f362f986d709a217641d1918b0f9a211c9d64da9a572307a6cac47d26d226fc4c74d8b891206c409f816c9af30fd472b43a58c020e926bbc03b20dd35ce1fa92569ab334946ec821d1c81130e26184f49aaf1024301831b242933ee23a905a85f333ec17c8fda9aa73b1c9454d4f8096158c8fd4d159a2a379468182231ba134a67118e069a371b941784c6b868a31aa108c3790421346625582f09a2b345468e82131a31345610c91629a1f0d0c1a283dd00c1342e14f8eda9a0f164c2984cfba35e0a442f48305235621846cd84db19f6341c68587010cba343c2fb8b189a1f1c0432e8bc7026a23cc3ef832f1d6e5212685d1af1501341e8d789f0942f285c2d38a0a99f746bc5e44cef89961e0a672c6490ace193265cc4db0dc219cc381478f8b861e3a635c34318d60182653c00f003604a44554ca591e63cdc8f64ca189c24e9a646c4b924ba417a61fc12b01f630fa639c419269531ae20483de98cf003c00d812c987f417c7f94b61891e45b47938b6120712de69fa8bb289e711cc2794b77825647ba496c92d13752d9e2e286331ded2cb6247865d1f652b168e785b4954f15cc8e786c690f30e8c43c4a9f8032040c8f24a978a9e16c251ac56d256228d2528c583208d28d60a190811d3a16da4f5c9eb058927b684493e1053227ae2b881f4936715cc95849b1a0aa41e436541f583ea07dc3598ca0924727ac1a489ec80eb050403a47858dd63cba32dc2a10cb51a8629e8784887f0c2c85786a10d46) (ReplayFast.packedGroup 6 0x4424786f100122ef45d481431cee1fec26788f911ea2ba40bc93ef1eee3d8c0cf8b930dba1b6c2f785f1015e2ec42a18109031205bc0b8807701ca077a438c49f202e1d2c5d4486d861240123a5c86d0012001c24f92f110e21bc449e81510e9526861908f7f15d51d2e3a58aea927b0c8418f89ac90db001c37282fd030e4b4c436849e90e3001c24f92f1179121b60089328893f21b44f7886d093e2ed47908ae890db2684003849f127a002450282fd0cfa1bc426789cf10da21c40bc93c91eee3d8c4f886dd0db617c414c8ff70a8526864fe893d800e127c004893d05fa19f495e84cf0842268473b8f210ffa2bac2c686ab053224e457882b9056e0d2401f8aef0252122c779841f028e27a643782ca9343044426790fb15ed24f66098f2115fd127e49e89ef001224f45de8bb517523fec05f8e770ffa1d8c08884cf20323c6c24f9253176124f600381d313e2001c0e981110cfa133c5e48e770ffa201c2c687b112724fe41a38b5113422f048928bc29187230c51547a582123ca23a5ce770ffa1d8c3fd8eb708d2133c0bc830b1726067c0c987af1ee64554045827302760b6c05a874b0f4924ee37286a50542260a48fc30725b9244e92a8b04918731fc7908b1e821f19f408743398dae1d843b483389117075c96f887da0420ad2437c4650ae64512408c4cf102120967cf86ce9023209485488f28a8739dc3fe858d08d220442a184268e1f2cb47ac43399ed2214448f8710855f1b3477086d0800f002421082af090e21bc8b280070672050c0dc923302e63dd47f1878100ba0424184888b10fa305ca0c870e90fb333465e8ba710fa32da445cb4916762b9443e8b348673001c0048c1f06720c2c64e8a029113327450c4339855e21bc8b28afd000f0abc4379165090e00242678421000e050c0dc923302e63dd47f1805d02121e04184833911122be40bc81910ec23adc7b4892091133dd4084814302e6017435588891e7e214c32e82730d9e3be451a488995e22bbc43e8ad88673133c19c8b4b197632d40bc88879e6231c219cc4cf067205e40c887630f560c9c1398b5e8f03050c3558f6513d10ce659e8ae710fa2cda003c86f055e133c20a878109c61b5c19c888702f20c2c9908ff11116222421f885710ba1d8c7a987cb1e4a06444a1808f0b7e06740cd8113021a0ecc059813b000d221e8b28af88853472c214433986720c2c79f88531fe2197413989e7278a27ba19cd165139e2ba444382ad15b20b4419583390f5204c42248f691eca0c248574887a2ca04442678af10bb2510c5b18af3109e3e8c3f38c7115dd1e064378009055e221c4618a0502f2133c088846f03221e045af48c380122814a1b865d278a2ef2443d16515fd1e063b282d10f0121be4378bce8ee70c2c0bc870f0ee604240988f7a90df0abc2678321110e22ec7bf8853193a2f2c1398b5113e221bc5d448bb97962bac6438bc528862f0a443c00917a10abe00482ae9107278c1688ae4855f220c157888711760c2c64e88c31cee4d243fe8763226e280c0848bbb10c70a6443148c3982227f45968f3e91772ef444182af110e0a646098f211cee1ff43b1913702122814431c6ab091e050c1659107263e218c958488786420c7c2a58bd106160bec71a464f8d56050c94d82c88a9730cc6159349186115169a48a28855f220c1578ae915d61aac825814313260a642a5865d0596218c6f591070212204457b42af91060c840df8da3110e2bac14c89cf1b3a3664355842102220b446bd923f05620abc6df86cb2026364432782cb052a15b439881f70eee08c42a28cf4910f10845bb89d09107220c7b390171ff63d8405f80d301a2183c5db842102562de46c28d890c4235f2441cba9110606b43cf4883979627c444184cf022240645e48e770ffa3d4c5e788858df217645e148838ec61ff473b8bc891030bfc8f4487d8b063302437c4890372221a1d5c803060e1b7c44e939b0bd2179425383ab1efa24ec73e483ba7b2220a401c6751ed91e161af83e9100501f608f807c80133c0c004476b831a0eec5fa474f8aa60e6a38dc14b1fc900260048bcc8e2b280457d8f21181d1bfe24c80d1002919e6359831d25d5115e84785e31fa5106e17d8246875f0c6c7454015a1ca0c6c2318f8680170c6c0c382f28013002400a837d0012002c00a43aba6064b4a16fc2671aee09aa005c3ab0dd644442ff85fb0c064eac6ba86a709d6108416f89290842002a16fcf4524f240e4030848f028632545b0841b08ad002e93c863b0c66166c81c806116c2106c03084dd1b5a13fc16f876b075e002c05581e504d113fe133939504d50eae3539279294618cc31d889d107607240e682fb04cd00560048015075619e427f84870cb2446432e8577142e283c0358a0c8cf34eac18486790d4e4634a2386a721ca3c0c317cadd162a3d0458b43ab890e1a9c1d5904509521c5c184862f0cf317d48f643ab875618be27f8061090e463432c9119100a19742bb8885110201ac43e43ab8d4e439427f8061090e1a9c8c69447100a231c45d8f411191005600a83ab084204ac1908197037e47bc4f743ab9e0600549a78b00802b002400a83ab0cba528c2fd85ff113a3e0ca1b886e875710847b6889d0756468200ac015001108ee0e581c9051e08ea1d5c1cf001e006c0e4816b8252)) (q (ReplayFast.packedGroup 6 0x177c0728648811f093c0478361a6922eea047c48f0a961aac0bc84e30c2a133c20a8c59126224cc79f88530dae4914990843f0cba198c334885710b241ec36787631ea61f2c3e08c450aee16a40c88b630b7e023c2358b6b08460d82127c48f0842093c0fe8ba90d56050c7a289930cba004c151803322922c2c7a5810902e2244c5828b0301ca35e2009c48f22da050c3558012867f02042079318849f093c355912915b5093e56d912908c6123c8b685a908420a3c03f8241047e05c401f89510259043602f8007282a001c02f824f02190c8e08f81e10569043615880070706017c24f830b02f20c8c30a84cf021a0cfc2348e771ee61ebc4a989550ff61ff43ff8eb7033e1d8c3e09155226e064c098813b02720424089808b078e441c19a872116f6017463a874904423e6a19fc32318210436185817909c6133c20a93491e7e1b5c33493211296253421f885710ba1d8c7a987cb1e4a06445b1808f0b7e0dfc089810d07661774059833f103d127e1278aea8563017c003800905610c8e372867d1316412417e901f0b3640a438084ab0bbe18fc9698d0f1f3d0ac61588bbc85b701fc7af42b197a2093e0a186ab05320b2c95e92ef091e093c48b886e849f050c35582990596341464a848f0b5201f40f581ed078e1b3c76f801f0b460ac4340824f1d4d08ee7cf9286831b1aa4352935482af21bc166405f800e0e0c210832100be51e40df8ff50256055c3558f4523de21c45098a0b125e28320abc42102560c840df91ef140d017e0038383001208ec191854500be0b6c4e786ab1cee1ffc7d081110bee197483d818d11062cd4572806302ad06362678e770ffa163449c833b0bee04447a987630ff63da423486150dae2d8c331818d0776127c1848f791f861c4416886a30b7a22e4350449f864213bc0df849f05a22b7a24fc111084246a46b881311eca04aa02fce770ffe3e843fe8f530b1a1d8c267849f163a274c46088c515ba2d8c088893905a206341dd805e8a8b0024003838304760c8c26785450d5617c4243918d208a45b436886cd094e15dc32e862f06163cfc65288911476223c51f878300d61f7c50c8a431d6e3e0c202837f0bfa02bc1f0462f899e18bc4f189d91136275a317c8f30fc621344058b3515ca3d0459d45f18d5617c418589fd1fe233541688ba08be30c840df8421168a277c571811110220b446b8865d247e41ec599924300c633c22a2c009000e0e0c11d83230e9646342a2830b13e23fc466a82d116f5151631789d286470c8c2f885450c9e3c84502464f93ca2b9c1688b1323523dc409883091ec917c619186ab0842139c243918d208a1b4436684a50aee166c32e919b0be250dc44988951482286c51e806b250e291420290d108c227a22f8c9e515ce2cf47a08b368a8b133c5d18b4714a60b440bc811108de40aa191c5f1163e193c8c68a2b16fa31e47a08c7685b74d249dc8a0284770e0c003800904760c8c16d85450f464d2444447a387062ba22a2c30b15d1127e9a493b914510b6e11d8009000e0e0c1918e770ffa3d4c0fe84cf093e0a642a287f305b64d2450142db9cee1ff47a987fb1ed211a426789e310d2219c7b98fc30dae3c545b186630cd20b6c35187110b7a1e8a3f9d4210bed1516184830b1eca2bf43f98b72893f08ec004800707060c8c24f854513a5127e21085f70cba127a191c32109de06fc210888b0256216c50d8d71051e35bc58983232059222e2f8829908d2133c440ce770ffa16343d9c2fb111517c627788c284770e0c00380090be208ec3d9944d17691ece0038383099e26843a59121288e197434c8f47186108ee0048007070617c411d944d0f662bdc64e89fc8f670c2c57b423b800e16a41c184cf0e96121c890944722da08ec32e86710d3226847a387b3286e2c723d9c5a9112210441478f068e971d2c58d8f9114491d2e1858b1a8be316a421085f118b6121ca269121288e45b420886a5051e514c34a855526a117c63a5944d168e4e7c2f8474b9826121c8b688808c9f4e942f8cb4719963fc45294383800e17c41c1864f08424ccc0ef80611d0206b409f848f02de43f463389b1019a030c0678b610bbe19242e882688c9f412433e86e5030e0bf4814870125a618fc68787b28707001ca1f864e86c30ecc1b0821f0705193e2f8874b08423d9c18b864e927b035400f4881850a3a5a3a5c5f103be22045d48061035a04fc24781831ef61d2ca488109224a2502440cc2500c2123c4a281828e9701842478fae8be3001ca1f80070be21d2c4fe8f9d27ea22023a5c0070be204443a588819e9621c632e88808e9717c45da8f9d000d17c600485f1177627bc3a584cf022211bc5da94090ffa1d8c2c68f53031a24e44a183bb175d1d2e60f8a1b10b6133c2378c5b28121ff43b1858d1ea640640c689390df20eec62545f180123d9c5e78f6717a227c423781111ece133c2a194090ffa1d8c2c68f53031a24e44a183bb1785150e7b38bc8893f0bec14585a903ae4b7c12082bf00f21092008d0770bed001e0038011093e4d745db449f800e00440048f35264e101c307935d177a108409593f51b1217cc5d841df817e4cca008c011181a2edc00381df15f23c844ff92f11795077e00381d3179501de071807700fe035c7ee824b16fd004624f874b10e2001c5da8ba9192a) (ReplayFast.packedGroup 6 0x120488c90350cde24a4795412d81e204b40fa8bb709022eec5d782978992108a0facbb5025b03c434182b1025a03c40ab81f524720b3414b82bb94524ee46424297a4724d2426484810bb907d609680f1052e1a0c24081f4852f2f3c5e58297099212042d189f6852f1a0c24084751f562f2c3fe87630f9e3d4c14b8bc283eb3a6414c83191fca4f841629309029a15c40fa822b0576049452584ab06e63b7a166cafd0d060b32156c8070f620cac1568af8859b273c57c84811f561ff43b18f530f9e11d414b8af0825b03c43418157025a0ac419081bf059a48e486d42cd8d062f2414c831927c24f144f542b1a0260d42096c15715ed03c60ab8007078e03c40968c4e854744dc7888763087a32ba096cb0918a64d2462a8bef0d4e528c2f786031e8a1752078c007078e055c1588c53178e03c40a1848f17de13243558b0926920b8466383191e2e1e0416682a3054a454c1e9810902ca04b489b80410ec61ff427b83e707d632c465f836313010f4e4b1817085c3132435583f909ee1ff47a990e1268903c65e38321037e2c246298c511b8a4f842f783190dd613ac0bc8bef09920fe42ec84f70ffa20043b18f53105a064c9a2862b0c5a027432e857704e2137435586cf1b2e1134245936b05c212fc79983d301e10f1e0ab8007092a18545e38f03078e371457a43c785321aac95e8b3f1986265c4ca8cc502f2135421f830b10ae21743b18f250322418c0cd8109148e04c41e38917091e27a224ac00702ae2f1c3558c030992125443190390212047c32e8e9b09ee1ff437b8c08892b0c840df879e86db135c3418ef5262204949a190c286a31a0c0919469220e4934365415d87d6198c8fc4157800e18bc0ab81b5133e50fc9148c8717de30242698c0528862fea0abc0070d42055c0ae8351027e06b480b81df030a0184494883c86a327bc0aec5bf1ece27c20abc0070c5e0d440c381510d4213b40ae815706da0c5c5d441579f561fec3e986a10902106427684950d56052c18b8ffb08ca02bc05f835d02ae30048528bf682af1aac24084191f561ff47a988e30cba055c355848108323bcc493449597520576350815d0dea19a20aecf67179e3d9c7d588070f621ff47a987fb1ed21f4c23a84c90d42120420c84ed1286175c24a81f30a862f2c5a882d11ef205741848131088e3e1c05780bf178a42945e1415d9f56201c3d887ff1f4211d40ae832b16a2018c11182091782169c17d8df48a874fe45a844958dae3d9c3418481092a150c2d4828f0d9e1a647e1870d061217bc7c38e7901a6191a2a1c6d7110a2f2a24ac4631e110d46003862f0a86061c0a886a109da30ac18b835106db120420c86e509b619ec25f921d05fe394a1a8cffb1ec2032c05d80b7017e034c1a8836d18210d46355814b062e46f42768b6d090210641689073059a2dac1518fb506a2007a1b6cf611ff6034c06280d1017e02dc05d86ab02960c5c8de80cb090213b420c836d0c9e21bc5f88bfd16b2475c24a8be686db0db49d1832b1c32351c3d58f5317e20ee44a1436d8902106435584651b1a40dc1b646a197663d9c5e34687836a48a2334c6e5030e0bf496984ed09b6061c20c8fad24be010433d8481127644748ad8ec9137e3e7c5ce85308c5f4d3c3178bbc8cc743fc27b464f829613b43558465062e16a483982cd04820a8c7da8ee900860e6a317cf6717a117c61048df688470fe421184f68bbb2fe45158c8517963eac1fc84238ffa1d8c3e78f53084517565fd912b17c916fe09f81ad02463dea2d1c3f909ee1ff43b187cf1ea6280c211d3450cba176421186f88a970f7c030429787f2176414b8423a80640641a38cfe8563001c601405b890219ec81a4013899e221a004c14305320bec68281d700fa067c9658edf00e607ac89e82390596034422f805a800f108c2a585a300120c2c0bc80130912001c26781b9179a050c7948fe3021206443b087651d6e1f8c0cd843d084e0ac45fa45a38a96001c57d8013190e018424480071236060a235c1b9027e0614643806108d5152e00480070a960c2c64e8a008a97004c0038bcd22ca2bea2a2c1b51ae1127e270913288d73f7400f811f1b15004e0098423800e2ee21c1c4ab1f4d02ce25d8edf0baa02cc29842b186922faa127c87d056d07c614c8f81058a4dac22c824d0ae649aa0cfc24d049614c400f80b38d6a07c2047c2991f023fbc162936b08b209342b98dc280df1a1c45f405f851601bc0eb933523b5004e0048013000e093c08684cf011e39dc3fe87630ff63adc02f829905fa2bec0bc819f22aa44dc0c9808b026204ec09c810902261c5448c891d066a1c8415c8beb0e92197405a892f0165093e02f81d3011f001c0098009011e05be57d9349183504361858afa811f004c004805f1cee1ff43b18007202e023c25086d71e362962047ce770ffa3d4c2c68763000e133c5008c1b022224e43b586f880bf001c5e64013800e303a004c00700123072003c00700be50541588009000e0e0c02f810d049e0c2c0478bb51ec639dc2f787fb1d6e067c8aa80af026205bc24784210d5632544c9912922da197433680131e960a8c084803302e2038c0728c6b201619220b7c2b106163d8c2f78007021a017c49589291cee1fec75b915502621ff43b18469091e133c3d7913704e204245b0817102de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93414f82a1241a496411f859f1a0d00be24181510832048c14c908902e215cc48392b1045a35f46e88e01005e13e2151c91b003d0a5e3758f0081e303c40ab41f58032315a078c0f10082006460a8019000e3ac4219848318360a5c5fa40f181e209a4020801903ea2bec9dc8c1c84d33c0c07d40f181e2055e00c8bb881e303c40038019264a3ac2078c0f10082055c0fa4243803230720fac0191401055e00c8fab0ff62f347fd80af017e305460e8c1b17fe0fcc87a414d860e39ec62440fb80322f32078c019179a052c9b2831d1e0212f437481ab017e18342b8867880830064607403393b21f344ed4019800e055c00c8033282a121c9f6947901f601043559127231a1b3432e8af5061603c2020c0fb27da51e458c80410cba3cfc60440418082302207dd3ed181607d40a68487208a12a49f68bef280a3b6c44e91110bde17ec2ff8dc9231a03ec4fd41f5a7da1964605414da7da2bd2078cf3f149a2e6c659813523da0b447424041a48a288c89082d116e900ce00c8157006603c4121804103ea197433d814d1e7e305c32e8f3f0cf648cca0c81b90ee505361518c190cf60a8c60f8243249e0a8c32e81790372517c0a6404182ae006401980f104860104134865d0d0619ec1668f0318310b3679f8c5c85633da421f4041806601040fa86830cf62eea0fac033003209a4078404182ae006401980f10486010432e86831e7e3c0c5de414d89aa06443b48851268a312a020c4d500660064a39815701e2090c0bc84d7090e139c77a93110cb2042402081910ec2043c75b8925029a25ec90e810122f60c248318a04829b212c35584191d3210bc87382b10b663a942988389029a07d442242b1a39e15b409894852111090e1218af88547139c9778c951d25090e12182690cf62bf2134c6ab09ae43ac4b8898e82eb3a940ba85308487135c42a90eb080e3c0c57f8aef15e63e9457841f59dbe0eb2078c019006603c4096c4d721d103c600c803301e207d422d8bcb04862eec096865d1e7e30ca096cef5262204241a3812c848730c426b90eb27560c24747885501be03a435389710b8e106420384e71b5a1354121810922f23afc1344243905e27ba0fac03306da0062096c17909aa06443b387630ed2043c3e887ab10a228ac63c93f90bb22df4a0183ed07ee04b2087c30b0672214a078c15715d500ce00c8157000e00cc0789327244e3cd426c90eb080e2fbc57a8c511e0631541858a11189a17cc07dc17920c61dc46219451189903c6003801900664d746144033800e3024003801901e2055c07d8af503ea139c9778c9502861aac2438e930066331c79f865d18a23a6414c81b9246628d2019c4e702861aac243810f037248cc7ba8033083e04144f4410f89ce4bbc64a8e9309aa05e408783270f5606e43b190251ee907d627392ef192a0c2418586fb181503ee57a8f031716302407d8179133a266c5248cc705d6418a07dc1f5021e03ea0fac8531b4a04d4527410f84e6302c5ab91471e7d03ee29484d502f228448318c550eda1b5c4ba900881e3001c5e3405b89a62fba00cc15701e2006407d848109b619ec7d6925f1e7a40441a0804100b61aac8278993059a41ec8a08c3e80b73eb408481f5021e016c151895b0485043e08784331601090e92f83411f1507d608784331855043e992845a81f703c400c800702ae03ec08789930cda1aac247916d225232547ce893716c2402c14582ff049a13fa087c10f180603ec7ce8f030561043e7ce8b0881f73e74614401981e2055c003810f03ea0b841a8824315d23eb407d925f0682010400c88450cf6136c240921d0992016c08486ab06c244dc3b187fd09ea10f49e48f1086c3257c816435185c2043c1a882438902136c33d86ab0d9e10bc64a925f06823eb412182ff1d123f142ca8e7a86a33eb407d925f0682010400c8845020619ec26d8481243a0c840df8fad24be010433d84db09021064121834105fe3a2468d915b1cf60954779907f27463342170c10f17650ac61b08c5483eb055c0788007021e2f1c5e48aeb1f5a04240fa82a386160a8a0fac05b186504b663b8fa318f5043e33e82b1021e120426d8fad24be493c74c948d085e049409682fd03e904b67d68125090219f474c90e724bd043e15892f105c204b41588f0306a2043c1b0d3b913f5043e527810f20590d465a08ae113ba043c1b042e1856219f49e2410f8612043a158c12d05622f1c17083511f5a04242198373061605e42648f770daa4ee47d6812508661204a46925f09b619f41838c4922b626fc2f1887712760f1e73d8f9f17390dce5be8a2b05a247f21a8c43306a22f2c4e98add06c33eac13982d11edd0d464d08b1e85c32bac170902d1f5a04942198481291a497c26d867d10ee44742f189bf21ce2092170c6f106120c2c4d642b18d4e3c24974900d061204b458c902d144507d633e8299223a0adc2f1915b03921654898412d979248e460140f181e204b415882e103ea0d845da41f583ea2ef219fc0610812343a170c15705622ba2166c4810cfe2e2215dc3e9102d0ac6078923901e21a0c09682b1024651a415d8ebf057f0bec15f42bb8102169c395833e856303c40ab812d03ea0ac457582bb26922f42158c15701e204b40fa8b1b05621a6478442b198fa31fc51286d726f107d67818f0b113a) (ReplayFast.packedGroup 6 0x3e24211417b94363c0c503405b899e016a0afd0eb092904b60a684d902f612240dc8503080e40ec02081b1025a057c57789ab15e105ee020812d02be05ec096815f03621854214845b0e16174c57789cf029a13640d88615003200cc20b8041025a069c32e911d090a11b40af869d09ce22f4575866b278a39ec56c83c1203604c4184907f096e407222dc12d02be01040bd80410362185400c8033082e04b40af89cf022221fc5784429825a057c57441b183620df4096815f15f106c6096815f08522be401980190fae04b40af814d20b2275c0d88b02885300cc00c87d7025a057c020842913c20b540a6812d02be2c3426c81a70cba447417e836f00662ce49ef8e26885321840a6415f829a057c0a684d91d5610a48b28bc0885300cc00c87d70082116c16a8111190e10a48b28bcb0afe21fc821843517d9116e8b289f088533f040a641b1834e19747cc412d829a1364874812c83031974848412d808204b40c081b1029a13648758019093600cc75889cf05aa069c32e8e311f3216e20d8caff030306d40a68da7006600640968eb1036201040a681d3030206d47f641b180660104095885b15521512096c033003205347f081b90fae1044a2d84511f8204b436f9405113a423c2ff85fb0362416426c8f9905fa4f6438288c9119645f446341b19e062c02096c14d1f82185409641a7899e116c020418185aa28ac0c089d2829b06c40a680f700820c849d8830b0066006423587d6829b053457e81b51ec22f3a0a6c041036200cc00c84d5095a12240dc814d1d6211b433384290f4a22ea0a6c4ad0372122402080330822140c255814d24660b1c64381a700c20c247ec890f03062eca163c04115ea0b1c259c2d315b105360a68fd906123c344d0414d95ea104424481b90a0612ac0d2890f029a2eca256c03300321f5c1a884ad13e111ae501843fa87601020d8c1b1106606c45e74423808211b408893f0836301040d88321276206c4211843f1e0611aa21fc04106424ec421f4495943e424451041b18362108c7818494895b45944e7449586a2125472d81b906fa01043338b1717964d14427884d0fce1fb49b9896d0212445456e44958986273a22dc11105aa116a235c35113e1116e7a18449200106c622d84230066010400c866715fe122409f81b11b7e368c82b869088bf0bec9aa828503ae092c133445b8846307c21fc3511409108e01980191d620df43eb414d9a0a11aa096c861169500ce096803281f7417c0a6403381f64c94019416fa3860bba07dc0fb09ae43aa07dc423008227bc16a80fb02de2ba207dc04113de0b549f193ed0066523c23e84d700322ef478f849b0a0203a40728e3101f62d92211d165175110063ec908c856314b4158406f860e01ba1e9c53513110b1e16380408793401c020400b8dd6002a1d9c02513090eb61dd898686e71bb432d43618d4a260a1a8d44100810ce62678938864f009c49a431d8a763f22179c2f515690bae01e909c85c3100447342bb895a12ca0c8c8090081006635c801881ef1b5c26a8041061642c442b8f530df20aec27281790d3a39fc22087cb07662174792819d0ec60644014808b26f203dc7ec8750859f1aa4a1c42bb89aa4c82158c4030a5d001e1e4800681f3083407c42a387d21f6a121d19d008100ce019922882f70b544e7410f8d6a043a0bac6ed285105be020847b02f24354185865d24f63a0a087c45f0d5e434a086c1750d6a0b3a019d3ed037205ec42a84d708fa06d4875840701d2037c019875509ae11f4086403380821ae426b88471b2a00cc307810f169233347ad8a54821f36a47108ac91cd500ce42a83e7021e2854019816f143500ce01989e4821f090c586810f18bd090e020885507ce090c0878c4b23e21eb2121cb13160a1f34583417b9e062f3c78181b513e213540208bcb05aa11ec5758179026a05ec424810917860c2477a85d90cba4ffc8ff40fb8dd611f4342898f0ce6135c20c84e7047e45cc2b987e88083010407d41898372512a0b7c4d502f20c2c79f86d70cba3bd40848f0e82af046c0c4410f89aa43ec6118f3e808300640038c07003201040b7410d85f636d2020c10d008200640ab8c1b15f6246448e84d502f23cfc32e8ef5021206443b0810f0561055e3438040821b00640038c07021a010400c8157183a1a249888db7024a13647c790eb22b50436020824300320aec0868a0115f62fd40bc906309a61db43b182a303210aee8b28040854704246db8bb88487410402041f5a14609a20b7cf031839010600c8041177103c61d182ba808303c40fa843305460064121816f00810a8e00c8c1d01e2403c07d4243a57a03c400c82430e1607d42418187027e34140d69017030a069492886b70545090e00c8243183909a609f81ad030a259a121d1d101e107d600c8007180d03c600c8a0105c2006412180f103ea4ee458741f583ea03c6078824300320b849dc8afa81e3090c170800700321f5c07886151352269c5a18135061645543ba885f087e332426d86890bd24472121c26904850b8600c82e11401017e183805e85c303ec7b08317030e3fec05f80d301a2010417081d302ad0b867d587fd1ea609a4078815700320a641668c1d0bae00644a18c1a859b339432486130ba21bbc179422d86361bac0c39259113a0bec20d840b0496)) (q (ReplayFast.packedGroup 6 0x201c3d8804116a2001c5e786e500522f2c7568bd102f62f0a014cbcf05a60eac5c88bd0800f010400481910ff600bc5a882d311fa05e43ff87ed0ffa3d4c3b184c909be090c0c98029022610548d38667000e0e9c36c869f0d3610ec29a83bb0b0a1eea089c00903221fec0178b51079209cc5e5817918ca2f44020847305a61bac40387b1064a0c240ad87fd0ec613240c9805f0486042448b82710052027445782fb120223f495e87ff0fda3d4c26f812d00322f1c2418113033602bc8498441089204e486e86d90d8a045432f86650af61ca2089c1630225066e23980ef0812103c5e18bc5178244ac2c285ef0e3a1b12089c3351bde07fc1058dd31c56078c56240f78f6629ec0918eb081630c1c3358d051fca1b9414c88a900de0c8c12781c9033e4b2c9818edf27064e22047c2990f6501f602f812d001206443ff87ed0ffa1d8c020847303ae0a14761809d251204241a7865d0d7e15dc03f8240805f023c02f92bd001206443fe8f530ff63da40208417025a02c408980f70612268406a88bd15f2050c14c908926d607ac03e8edf203a2bf44718943219e199c30d802f15e903de089805f025a02c400481910ffa163402084c908e6105c8638afd08662bd43d9829915d502c600480410992105c058869d15b24fac57c40b180be105c09680f7082e01044398009055a0642047c11300be04b40478d050162050c14c819b06124c24844936b059203540f581ed00fa1abc22f801e8337017c00481910ffa163402084c908e6105c09690c703360a6417e923b0cd610cc0a18d0503ae0a143d9832323b2233c466819e8337105c57e413b85f64e12047c05f257a105c09681130276050c14c819b06124224648845926d603542b992b102e20bec0478123058e2bf208fc05f025a0a6403785e9008200240c887fb1ed24bfc2f790cb0942050c68288070f621ffc3f687fd0ec61324239917106521974138884b05720adc084811f0392063c04e826b067e067a0cdc0410012064440387b1082e12cc192413b822600240c888070f62010420b89a110e60c92089c05f082e04b405880f7a01e2bfa058c41715d5017e5d48f03025a02c407b86e500be05e400481910ffe1f043fd8eb7008211cc9f7819b06fe111c0578bbd176e3d445c985ef17624e745d68baf0afe13c4819865d10f62eca058c45b00be00240c887fb1d6e03dc5d48f0327de0dfc09687fd0ec602bc21193bf1ea217bc147807f08a22ec405888f511f231ac0fe8179033604ec09c84490c2a0bfc21e8279176610bc3cb8baf175a1c84089912488b7002402f8ba91e064fbc02084c908e61eba228c409101e03bc46e872a887b17a409690d7001206443ff87ed008211cc0ab84db05b610a408481210cba024c35f809d0aee09ac9b0823e884706443fd93ef100e1ec40208bbd1ea217bc5a782d3207e251c13885770b0a17a4323840f175903de5d48f0300be2ef407b8bba85b7120c16d417b87f2144a0a6c1710262118c87b915480bf105c574400982be05ec14c805f025a0534211845b086601fc020869d0e16105c00980190642075c14193c514f6090486b865d00b604242bb800900da266202fc04100be0b4c0098b5880bf0534211805f08b6010418581790d3a004c7ae8325268e235c3a984930dba1b6c3d487ab087a04e409d81090cba3d4499f876316aa064c29b85610052022c7dd845088b703dc0098c1080bf108c0a680410026017c185817900821a740098f5d064a4d1c46b875309261b7436d87a90f5610f409c813b1ea24cfc3b18b550ac2064c29b8029011624cc498872688a3252c3f8405f85a62daa004c07f05fa0a6491d8d050dca19ac0eb93c500be0024141848d26ed05360a6817a885f44149ed442380262bdc20bc12d082e10bc211443f9d6a0102217c86d087e34140c38041085e0b4c09f90c701aa11440e988ff23022d42228d017179d10fe80b8ba8885f064440387b1200a0c24192442985fe17a47444423825a405c0bd441b80c202fc63588a8882f04b480b91d117a10ebe8ad826e836310bc2d8414d9e0605320bdc0131791057e0098bb4829b004c609412d80260104190812d037e057a096c14d02f604b40c887fb13e23fec05780bf13f206062f98dc082f7004c190817b037e010403489ce82f7061c0a6870b025a13240c887fd1ea627c418b8f611ff602fc06880d313fe27bc14c901d14064cec166415f87a2273a0a6d3c7140904b600989fc8067005487283af083602fc3588ea8802706c4096803300320104190814d27621f5c0bd801309b243ac3728ead06424ec417f87030cba057c4f789e713ea4f140c089f682f70c840a68041025a13649d8801313de185400c82fd02f63c0c8758a1f093648d20bdc321025a01049d88a04802700cc00c8041064204b40a693b10fae05e40bd830b087e004c4ff82fd0dca0c8426c93b120b241147cc870508a2114c9c6865d0bbe38ec3a982d3194e248c20b8299059603540f68dc2882f287c1a48a2080270534019801900820c8409693b10fae05ec185843f02f2285482c8a0b141a4fd4009417b836205343728041064204b426c93b1006605ec17e841720b2104482285e51f324e3422886751c763a84781889f10ee4eba20bcbcb1e06295a0d8c03300320104190812d27621f5c26781790222) (ReplayFast.packedGroup 6 0x71e06b8da282fb039c7068d25038e0dbc24290eb23e61034a2d84a90956135c0dc8e3f02fa03140568d631d223d34024836506ce0cec6fe921905e2471c3c784250f1a39146bf87370582008c2f885108677096c7548e431c8a189c1e28ad282fb38fc6928e0d1a92008419d8e43067e05f41268264867f17b494e874e86770ee43138aca838f34940dd8d4901ce38340e3829381be368a0e3c8551c7e44bc71d8377158218a431086271c82391472185490ace4ea42e293270bd906ee0c88407151e48241494191848a2a1a073c33b01c6039c06680d9245247cc28490c51c7e141c6a48453037613648568a65159a06441e881c68677349419d90eb23e6103426c80d101ba38fc6b18e911a92012454383b91c86095428f8dfd0c6e1e3c722433b9a4a0cec6a480dd01c2031c056825304c248a471f8d6306aa37f47218e3b01220c9c3c492be86770a0c6929241066b442c1228abd1386018c53c4325864a0edc72188fb1c750cae28892cd238d0ca604e8e4304de0eec166432587720eec71f838f1c750c8e1dc8a86860f086471642fd85ce37da122c855037638fa0e2cecf1d7a471c0e282451ac6001428785c303d2391493f8df6859b3afc71d42c99ac6079c6fb41bb87720edc0dd42c787aa3aa215cca8715120fa454242ad890a39c2149c60f1c8a090e95a8a948083010460941ff80d227220f5c4a114ed071e5598ab9156e0bcc55885d9069206ee72193df1c75069e2688b6283372c8c2ec8b2e832306f46d1417d84b215546fe9261011a39140508ec12531056e1d1815a82f732ac0348b2e82df4b04591415f874617cc0adc3ed09c61f2c3ea885723120f2a0a6c0dd1b4501062f98bfc8073041401c402f803201040178bb4823f3c4c860402fa9360bdc017404180820bdc08f8a13050e06dc19b41398f4231c209bc09d0939026604c8c72826706dc7304041823e0102096c0071411047e00c89ef0376397208bca1d276231b2017c151005d04565ee85f317ad044e752816e82030c3c17b9374805f00bc17a40f785ee465a059c101243502c60038bd8813f001c5f0407d8d3a17cc03e835f092d01f634e84e30afe10d41af8c6e80bf001c5ee4041800e2f6a014c00717c500660038baa8027001c4f94009832e027a003c013000e05441908009037e00a417f8da2801300a40048307008239b40034009801200a4276800702a2006417f86e5062e061c7fd82ef017e026c63987d7005f04ac0888d7e80530024014807d005e0104003805f106500be0048029005e01f4058803305f63fec05f860f25763912058cf031ff602bc05f8191100e1ec43ff87ed0ff63da43e98041000e0b541958c1f0d3a4cf45db8c010c52187c1e7407d80260c84020800705aa054403e81bf1b3901f600480410052001c16a8f710612054400c83510fae00bc03e803305320bec0c38ffb1fde0bb41748c8f0daa092c20d80bb1e5a3ff432e829b086e0af4021801e80fb01040c887fb1ed23c0c7fd80bf176e48945de402f805e002435980410052001c16a94071ee1017e8ee8afc805f0024014805f17764af400c8013064206443fe858d0ec60104264800705aa054414c82fb005e38943eb81c7235204440d386611e360ce4099813719f60a4c0be833b004e40ba02fc02900be001c0a8801906a21f5c004801306422ef495e802e80bf010400382d50322201c3d8832b04e21ffc3f687fd1ea61fec7b4869d087e15dc99e40298052057a017c2fb12de052c20c829905f6061c7fd8f61062e0bb40688c8f1fde3e04376841b01a602fc05d80b7019603141668ffd0bce096414d810d057a007c21580448053001c02082fb1cd90026003804105aa38b417d8ba8800f00240c8802f025a017c03e900f11fe00a440182fd000e03543fe876303ae01fc1418241047215b473d826f04ce0274126883b251101f602f812d000e00240c887fd0b1a01042648473003202c414c80f7005e00a405881790012017c0968007028606443fd8eb705323c8c03e40b180be00a417e802f082e0c8418f8bd1061638d2014c05f025a001c00481910ff63adc01787fd0b1a0104014900f0dd62f3c121810900fe0534241848d178e2f040d08bc28053017c004802f02f206440148299025a001c3fe858d09920104239808f14f6048c6e24029979e31945e84007825a017c0148433003202cc758800705320bf43358143005e4af400481910ffa16343fd8eb7099201042398417064201bc05881f1015e0c241bf40b380521b94003805f05320bf409681431fca341433580d5005e00240c887fb0082105c190806f064617a408982d311a22d7c0cf8f51259617bc059411380be4af40968007028600a417e866b053201bc0f88309064600bc0bc800903221fec75b8f231fca341406a87ff0fda010423986c3023e19744928383033e346a014c12d00be001c0a1802f02f200240c887fb1d6e13240208fe505323c8c08a82d320a200a460b8c65183100a60208009005e05e4003812d00be050c7f2811505a6006408b81910ff63adc14c8f2301aa4af43ff87ed08e60bec14580290226371208acb5d18ca2d7a089c6c50d86469c703865d16ba0ae411181651a5d00a60a184190906048c83289e91ebe22ac15a82b90d5e1ad4072808101c6078c2da8f06800f00240c8802f00be))) (q (q (ReplayFast.packedGroup 6 0x336c66e8dd9045e38fc0e38d490056091471d8341249a154c47d93d7006e390423f836f071614ec314831d042e481c3be877f1c8a1d0c3fb85c51dca028447485891ac602246fb855f0396065429886af26fd09166ec802b076e02a43a0877b06a1071e0e38202845f3764706820301b63524015822f072a0f3c720422f9bb2080c12e80db1a9200ac70693d71c760f2c1a8420384ba091412f82451a4a09746ec832b1a920b9c7208203045d0b9e692832b1a92091412e832505923762117c6410a9208bc12a8df71bfa0b9c72282831d450cae122826104b90b2601291e1076509166928e0d048a0cac6a483ab1c7e0b2472082230c52108c1b7841707dd0b266928245065635241d58e3f0846008412e85550392096416483671bfa1cf471d808d1d7a0d0488192991c8a18cc2b39261197239ea211cebf1c760edc1bb8abc87573494706832b1a92008412283ab06de10bc211443b8da635fa217cd4904ba18fc12c8dfd011a028439e8ebd24ce4a642dd8e450ace26ba1d5cd251c1a0cac6a4802104ba091475f8e3b01ce3904737853907561d04164c259014202346fe40e79a92097407384ef0c7e09642098dfd011a028439e8ebd2532391475183d503fa08ac164432b848a0c8e131825c848b38346928dd9042a09141b783231a92105c3be927c864734941228e0d06de376410a802503a21df439c842e848b34947068dd9042a0c8c71f82451a9203bc1958e4106f60c7420b877c865735247068dd9042a039c1958abd082e0fe41f7c79904f10cae12e8549042a009407383f507de0fec1bb88a5114e29e40548ac7159638ec3a087430bc217a405f85930b523f143bd87991f2a2b3c5328acd1afe426c13f8ad1098e4cc2122c3231c7e34941228a848647039c277825d064635246928e0d1bb20854012843b03a10c8e6928e0d1bb2085416080c91c76358c02483231c8239bc3c8432380920b0471d8e0d1bb2085431f841304b60f0c0e08dfd0eee0244961425d84ba390c6a4832b0645118e0688da286574904195445f877638ec22dc38d1d7d0d561068e2c865709746a48e4306560c8e1918e3e86570cac19d8d24866b18e419a432b87ce09746a48e431c1a116c195836f06aa38ec1c684239c82088c21b84231ac50cae12e8d491c860cac166445b9a9200847218e0d1bb208548df843b8efa1d0c7728d63086f034c6d1425d9c8610dc07080d91c7e09741124437838e38347218d25086e095c6fe82931c7e189c21d8e4104461e2c0c8443b9c1a349421d8453843e38b221dce431c1a349421b82571bfa0a4c71f86270f16358c229897f1bee012c21d827906de1e5c3c987371d7a019c00192be88a7390c7068e3f0c4e192454744379a4a38347218dd9004a0854304877d0e720a4c21b836f085d11463148d52888f4a640018e728883349471d8e6f004e14e4288881b252d10fe1108e2c887b0ed43ae443b9d7e091471d80270f7a0c9a21bce3f048a10be2888190884b185c94a42259bb234942128e3b060e349401286090efa1dfc39c87f7085e15342ab8e411c8e0894716442f9a4a43bc1b780670092031c6b144259bb234941bb83b5060e1d72124c2790f2e1e4c40c8ebd049214342878588882f00843a184168847008477293b30a21080e692836f1a920c946ec802101421d043bd8737076639042118d631df6080c6fb44239bb235241839030882f1ce405083fd800a019a1adc35b1a910f3e18e83cb8efa1d0c77283c9819e358a1d5c22310321cdc94b80670a2239140258d631f2e37da1b3c36f06aa390c1adc02d1c7e0edc05487410e7a1ee475e834d0a1a499c12c8dfc86ab00b41dd83ad1d7602a219fc02d029a0cfc3a0873d0f723af41aa8e410a720dd41a643558c6609647228dfd011a4a621a8cdd90382084e1098e2c81470234016833f01461cf47208ebd066a4a64722433f829a02a219dc0e51b450cd62b3823720d90cae71f802101ce13bc29f83bb01521d0439e87450f721d1c3968db1122a3904722863908260f0c1ea8d630092022c05a40a386ea0edc29c80a2864b023412a8dfc85bf490471f41bb9c7e390c32683b503750b062a990ee848b0dec1bb8e4103771af471d41919ac603146d1417d81c6368a0a6c3b9076e390c9eb8e3a81cf2a340a691f302fa03140738c6b01ae349406e8e0d21d612a425592d3090a104471f88550b3a02b4055835b1e9a38ec8ef839b06ca3ba40c881bb1d4e0a7c16f417d829a47cc1b780e7082238fc42a86151a9205f406583251ac60ff404587dd0e7e029a0becd491a4a00840a690eb094e43e41b780e7082238fc42a861505161674077817d1c760edc1fe80a90e7e1f720bec48522060d6c13792d5280a504c5b391c0829b053469281c702f9064612d8a87076a390a0bec0e7082205f20a6c14d1c1a039c2088e3f10aa06446a4912f1c760ddc45088a3157a0ed472181bb882238fc1bb80270c2a02b42f3825b04c637f46ec821506561e446b18047000a012c0628edf24de37dc2838e450ae248641608ea68323039c2088e3f10aa0cd41228abd06f60ddc7208e3b0b3e0d4a0a6c0e70822053469280d902fb06446a4414d81ce0a3c2088335029a3522073c0e71c1a05f40dd90eb23e6103404184d7037a035c71f8d49064a2b2c559827314f106ee0be81bb1a92) (ReplayFast.packedGroup 6 0x2d6c0c8ce2d0432086c0dd417d800605f40fe81a3044e040c0c8826a834705f4141826682fb37f404480071c86000c0be8e0d0346070e93f8d63255a44b20d1c17d04d638b404480071c1a000c0d18b870442087c0ddce41255634920d1c2930c9105f6044800705162f72093d27f068203bc204928480b308ac2b6854f0b6a07e483c80e511c23dd4159899280af3c0c0ca404d8ada4aa402c8056803b15c41a08f048007000c0fe80891c8637dc003801d02fa383409381a3009a39043128d531ac61d340e1404d9c8638346a48089000e07f413782371a4a0cbc0268e450ace0c4478286150b5618e413f8e3f1d7e1e5c71d87b906ee0eb20d1ce43034607f46fb8e0d1c8218940dd8d63018608fa0ddc089000e354a0d1ce0d1c8607f40d186271c7e095c70682eb1c76022400381ca834738340dd82491ac5049e0be8e0d0112001c721800303fa37f42e081271a920234936412782fa007400181fd066e040c0628d62803b02240038df71c86000c0fe801d1c8205f47068625024e45a46b1826f03ae070c0d18c3c8387022400383551a49049e00e8e411c8605f470686250112001c6fb800303fa049c0618d531ac5068e067864c824f00740be823f0005019631182de803b02240038e43000607f400e85a90b2e16b40be8e0d00ca186c3138e451c7e049c6a4826f04d608dc1638d251ac6008413a87950e7e0ca47dc41279c8605f470680650c4e38fc00181fd03ce095c15581039c1a02240038e431bfa17049404065800600742d48022803b0224003800303fa05f4706801d0f2e09d200ec089000e05f47068df71c86070c6a4800303fa09bc11b8d25009a39142b38021009638b49bd81d903ae076c39b824500ca3acc0a881550c72368c6bf81bf0206049c07781a3003a041497041c382fa383404480071c86000c0fe81c30c2a186c3138e451c7e159c1758e3b03ce08dc6928eb306de0aac01389030a21079e1758e3b1c1a0224003800303fa072e6ec87790381070e7068e43032206ee0fe81bb1bb21e2c12b8dfc83770224003854104ee1e5c3bd9277038234949268e3a82fb0a0c001414d83ce1e6a01dc02525921822011c05f151d000e0be8df70006008c720803b1c1a390c31291690406358a01dce0d0416390c31288f10112001c5c388ed0a6a34940a6804d1c8a00ec6a4826b004217448b48d4f1ac60dec7378e3f0ab64c5c07ccfd31e7100ee105804b1c86189447785350ac6070c01d825701f237f43808e470b821e1c5d287c727c905366928e430a6a383431283b4804705f46fb80031c1a390c0e580231a4a05345ad86270c3638fc0fd8e44829b008c6928e431c1a000c0e58dd904de053406d8e3e829b189c5cf814d06de0e4c21e8e3a829b189c5c780c307ea05346b140238006022470681cb1c86001c0dd80231c7e0134722833f06de0e3471d82cd1a920d6c39d83ac859b008c71f80070396095c6fe85c125020aae0648d628047012c0e580070c4e2e7c13c827f1c8a1e5c19f8737048a0dbc033800100463a547d541bb9c86383404481cb000e37643bc8608809b186c13c40039c1a390c30a80030d7206ec720864d0ac614d4105804d0b0e358c40a8ecf019e0e8469241bb9c1a390c04480070b4e072c1558d25075618e471f81bb26f609bc6a4826b006a41e41dc814d1ac6013c04b80871a0a3f6c46f8fdc837738fc7068e430186358c0dd814c8557169c0e5861504f2391431c8e3f04fe1e5c3bd87b90c120c9c1668dd88007185470680031c8219342b1820b0556033c7628d62855738340018e410416390c29a86151a4a0f24a008ebf1c7639bc1b340f9a0aa0aac6bf8e2d1c4a055407c82d88793349472185351c1a0ed604480071bb20e2e01290a6800738347218089000e0e2c0018d250756159c31c91091c7e38ec1da814d1ac602243a686391c7e390c2b391091c760ed40038b808757383430a8089000e192472291430791000e30a804b04f2391413f87970f261dec39b8ebd0c123764054836f048a019c6a4800304ae4afc6fe438b839638321b3c0271a9d0d5676383a082fb05f4143835486b7012c81343558112001c5a9417d9bee0d540be8d2486b33b34344910286a32f6c0038a8c80af015c77f43419e064ada19fc54f1da90cee2b3860f0c1620e42e790c91da90cd619a8e3906f6347a19ac37506ee348a195c5630a76161c9029272864b1b848ca85cc8477072411d43238ace15bc368430789d608e48cf91731dad06ae2a78ed2828b05140d540a98ace153c2da40a7814e000c05442e7a2060e3442a42799d8e03f212ec36f06ad09260628336848b0dbc2ba422f9df6358c77e878d0ef60c1c30442038196368a0fdc3950669072e1038e2c838f15c42e881fb1e06182a0a6c6271d8a09e43da926881cf0f0c30640a38ae217441ea81951e06184a050d10101fa0f4c29f853d1bee390471d8e470ada08ac021838d21e64d6c3418358811302240be82028113022407380a304ba05341b78d491c1a02847208e3f0c5209646fe808d087e09220a6c0e71a92028c71f80a11c8202241018ebf029a38ec1ba8abc81cf0c8c04440a38676080a050c0890406097412c924d1bfa098c71d8d49014238fc1ad836f067e028a050c25d0112080c1318d49249a38ec016839501cd0226706820304ba)) (q (ReplayFast.packedGroup 6 0xc31a86331c7e39041bd8e2d066e03146a4827f0f2e20643dc87370b164f2c00092171c76055421d409183fa016430a8e0d0142349404480070006358c0a68e4101223914325844104fa1e5c3bd8737038a3764012831d0a2235241b782c0838b103c75f40919ac638340a68e4103fa18540448007000618d471f837b012237f412d8d49206206ee39c879904f902466b18e0d000601240fe86150112001c048827d0f261d1c05a83c326a63aba0a6c1fd000618cc0a68e44832b068c00140a384c6352202cce0d1a4a028c72080a10112000c0ca80591c8a06ec71f837b0c3e1584111800704fa30343cb879310321fd494b850d0bf20fac5f941bb886e0652018cdfd04b200c46ec405980b20cba0cacd25014639046b181951c8a38341118089000e187c13e87970ef6000c08181a384b20ecc6ec41959a4a358c05180a10ae2000c2e28e0d009239041118089000e18341e180f904b605f66a480a58116029207cce0d0112001c6fe8091014b02d43a3879a814738346928453014215b469280a3014a03e4768805f814208ac02f40f99c1a391471f8621000615242b68d63078a05345cb83910b65029607c80a51ac503e60518e45000615242b68e0d0112001c0a680f90b6505367068089000e000c1158dd90206096c6a492a704e9040e7068089000e4a3c6fe40a380060cbc1888b66814302841488df71a4a0284706817d0412022400380030c6618fc72280a31c7d02861438df71a4a02847228565029a3832050cdf701423494706810302fb39042b1814d8412012c0448007024f3b640f441039c1a08240258089000e000c751836f120603f6001902700ce352401282631bb103e6481802681430a340fe8d251bee012c0448007000638344a480a11c7e028c72280f91c8208f4314837b04c609fc6a485750f2d03e600185c516ce38340fe804b0112001c06a82750f2e1dec39181e90a1649dc6ec81c901f1028605080a581a60cda050c28d1ac607f46fb8d250112001c0018e0d1292028471f80a31c8a11447208b6724164982051c62104f102866b18df71c1a3494001894903fa022400380a1014603f4052402786de0e3428880271c7503f62e28567135e16ba051cdf71c1a028469281fd0112001c2cb80a3014b391476c80fc8147000c2e28f3b0c1502866fb8e0d03fa000c11e825900cb0224003814d1bf9017e8cb8edc80b317142b8860b0626065201dc335007501467938df0808f1074373871709d60b9201dce3d1a420de471b40318a760e2a010c343068a152a00ec551232100562f584568007000c0448e43000e019400a82511c1a00740fe822b0452390469286250062095c6a4827f0f2e1e5439b873f007600846b1403b80ae028c3268b8c804300848188fb906de0ca2018ce43002a000c00e822b1c8201941288e0d0c4a02243228031066e0cbc1848c0d061e06dc0288af880630054001801d04563904721806504a21914706862500be022200ec00300ca0054128801d0062465c95b4031802a01940018e43003a391412b8d4900620944706861b0112001c01d8e3b1d9a011c184830f181a2be473a8051a05a27fa023c00300ca0054128832f003900ee29f861b122a1ed413d401d84a200ec2b8801d120e095c093403b84a2383404480071c86391430d8bdd0063390c1288e0d1c8a186c04480070c8a192412b8d4904f61e5c3ca87230ff200c4692845f014100c61ca8058802b019400180a50062005401d8571008e4d4c78240479bb205f4137403b802a00c40fe8dd91c86029470685410112000c722861b007639043228281013a15842de861b0a82001c13b85db181a1e5c3c9879509aa1dec40c87f50ff218240e084250bf244042388c2c807707f40f38e0c802b00c40fe8dd91c860294032800304de040c2b8817d1e0a071c02b8015008e0144692803b02a225ba0bec1fd1c8638342a08089000e18540fc864d01b60712081c0a50112001c7218e0d1c8a186c5ee8e43014a3834722861b006207f46ec8089000e000c32282311a4a3b9c30440319bb2390c0528065000605f413780311c1a15040818e450c362d6a018ce431c1a15040818e450c360224003803082fb37641098e0c820702240038571003a4ac430a8d25042a0e2a018c6450c920bac0188e3a814b0a0c1438089000e05f45a940659c86337466d8003014a185408180651c1a18947208191845606ea032c103014a18547218cdd19b6000c11381bb00ca3902081c10304cd05f66ec81910005040e6fe8e431bb20294001826d0206391495080e1044a38fa081c6170c32390471f80db045e3492052cdfd0112001c721800302fa068c0fe81cb044e08a47068d25066e040c6b180c51a920234010827f0f2a1cfc05283b901a638fa0e5c1a303fa05f47218dfd0112001c0018dd90a820a3470681fb1c8a072c1208051065e0c3485041cb8112001c0fe8e430a82072c70641fb84ee1e5c3c9877b1d7a111a0fcc1fd03cf022400381cb846207161c58d2483871e5c3bd90be8347072c6fe8e0d0112001c0d18e41038609dc0e28792838710fc70641a38006068c0e18cdd19b606ea0e1c1cb1c1a37f404480071c86000c0e1826b1c1a1914324856d01b638b46928ed1043e040c6b141cb850e05f20ddc54f009b013496841a384ce05f46ec80030512) (ReplayFast.packedGroup 6 0xcc0039333027e020405780b117ae12445ee840f18c505260868149021200cc00380b111b22f4a0a4c061001604fe247813f035a3a04999900503ea09a40b682dd05c6003406680c316fd0436086800700660c72086c41b001604340a2c13f035a44e2086c033021a002c09f8007083605140c381ad030a06946208d051fba506c00f4145828a524400541458066001c5f080070066002c0a2885d230a3e3464482132459051680290170612069a058c033016104360868033003100a60198028821b002c247841b030502ee0038c38816f185c70b4033835e002a009c0d50225002e0058019001600cc0098315036610c44ab92030bde02bc612815d184d00ce14b801380662694009803380160062009c1b3001613240c3830f12ae06a40578013176e3eac3fd80af177a06045d8401393fe28144fc85f307e605fa005c00b04ea074c101400b816e09d401986ff269e0bec123824d0496102c15086eb0e36061c18d8149000e002c00984c9045a227424c8c6d16e21d646308a750d8e18440f080cb028900ce01980b784ea080c20d83290026061c13a82fb09da0c5c0a58ffb1ec20a6464780b70176032c0628fef05da12d4376832b0fae3ff414d801f03c20a74022868b08560432195cfab0ffa16340038bdf1fd62f82194cf6704ea080a193cebf075d0c760e98bbe802709d400941dd811e077417a431981aa3ff217ec27722410bce32e8109057d045630a811485d7081419542e783a2390216fc2fb213d072e1f481ca85b330bc61042cd85ce3afa165c2fb194d0b0617d842c82ab0bd40aa42bd85f63e0215bc2fb0bc90ad60e8887485570bec258429d85f60af2149c2fb056d0a2617d82b485031b841b0427f83a23e120cfc1cd033d07c617d81f084fb311c54f427b85f6111213cc2fb2595093e17d824e83bb0bec0ee415d898a0572124c4870a2d054e7d587ff1f421f043f687fd0b1a1fec23a84df07f615fc7de8153049109de32e86830bee0bd213ac2fb26dd092620a811106721fac1b88158848b11ec16b9396846329bc0038b30845f050c7b242279652001c5354225995a001c56b400b839e07340054215863227b2109d42d17dd082e3418990841319c414e412f8212048c89b812f05e9074617b81d0829b001c4ea8b2b02aa2c945f4814c8407001c5df41fba80a0184243880483970d2426581ca83f351646d7411f82f2047a0e8c1f909de07420fcca8303d30bec07c41e7800e044450441d185f600ba0e5c35f1085071e3558143059507163eb8ad483872cbc0038a6c8377121c36841a7a16231b2050c4cd0141068e24f87de832b11bc088815882fb259400388a482ab2c9c0038a68829b2c840038a62824f05e41bf81990612460a08ac11517c5040e23b8abe81fb17cc4e240f9800e29fa073c5d9034d02960038a868147001c52e40a189a22fba048c007152902260038a9080cb001c549405f8616297202cc2d1272d01463eb82f2809b0f8c1f0844f094e140a018c00714e1009e0038a848043009410e837b258e0eca001c02708c6349402c8e3f004239041bd80271ac60124001825f1bb235641d992c501f900860108e451a4a009c018800304c201346a4402180b200c4000856700063a8c41185c50a920084044800706761834353932f0b8e2414028404d8006152466e8cdb04aa097c6fe804d05fa376202cd241004d00c61418027804e38340008d250112001c0188e4104462d4a018c027000615240188cdb19ba0132018cd251c1a37dc10480010112001c5a980278062016471f8e0d1c8218a40008089000e3494654802700be327c1f58c9680bf38fc7068e410c520224003837b191602fc3898b2b127e368a018c1fd006208ac6ec8e0d1a4a02240038779004a0742018c1fd1c1a34946fb804b00be00c46fe405f80960224003800304ea049c3cb87930a16143c3bd8ebd217e499c0518dd880b310dc013c0271c8238346928d6303fa022400380591c8a187c13e87970f261dec75e81951dfa37f202cc0591c1a34946b1804903fa0224003800300ca15c400185c5009207f407380f880b3009c7208e0d1a4a358c02481fd0112001c6fb8563024d009e6b181fd1c1a00046928089000e0164722805f0456009c71f862117b9009e001809104b638340248089000e352413a80a50f2e0f0c39b80270825017e7068d631c8a34940248089000e37dc2b2812680b334946b1804903fa000c02c8df70456017c048825b01dd02466ec8e0d0112001c6fe928104ea14340e1405f80063834044800700be0196841825b078605f202fcdd91c1a0224003826505d609d471d940b0f2d01667068d251ac601240fe803100ca3832018c089000e000c12d8259024e09d46a48dd90a1623ac3cb4001850e349404480070006383402c8615000208541118dd91c82098c3198d491c8a09646fe85c3255a499a000c00100b202840188d63066e49fc89f80d30c9500c602c86151c1a34940448007000600c4722810304fa1e5c3c9877b0e6e1d1c02f81a31c81017e02480030a9218fc71f83c501fa02d41b78377011638ec8778d488063012430a8089000e000c31a86331c7e39041bd81bb01f900060008e45012207f402c86151c1a349404480070006017c720864b006249d40648d48800302440fe80590c2a38346928089000e)))) (q (q (q (ReplayFast.packedGroup 6 0x4bea008c00102660044413813f028a0c340738bb8828b00040998011104e2f3409fc001050e46b45d481330022000434484db05be0424182936f233a2baa099c001050e46b454040e785321a2448f80168177062c1258d1a80030bdc9b7800080c316343b1935907620ce2020c17921e247b2000c0e725da06f460892ed037a039c57b92ed037a039c60680bb02f204cc00092ed037a039c79d88d5028a1b5c5e48bf100c204fc17a804117fa10540ad414580024bb40de80e71e76304a09fc30d05320af48448ff91ca62e3489a41338176039c017412587ee160c7a740e78176000400880e7177601845e740e7800202ec00880b101ce018457540e7817604940008f3b016204cc57c8fab0ffa3d4c0738af0826702c4589412581764bb40db80b1139d02ee14380f715010006000828701ee2f32000c145050e0cbc186828700020cbc1848133017639d40928a29027e3042092c125218e2f2205dca91017605160de930d026502ee05d8287065e0c3455640bb80020a1c1978309061a2a4c8638aae80030004189923680030004099814517910006099814501762bac1438337036e00045e74145837a4c3205dca91151a2a4c2398133050e131c540830123c61fec3fe8eb70b1a0c4c9848133050e08545258fe521120af48ba93e1011e075c9e281dd02ee12ec098846103da3aa417a8897033202ec057876e82670a1c1978309066e06f40db8145026606445514133861200bc0c2902d02662c420c8ca5f154224b45524145850e05120c2ca19016227420c1c4db2731060625a84af239e417a0bfd05f243d05d62418ecd245e4d6c7db415da45e484c137415399de0bcc892414b844234b20a3cdf31a1a08646e3414585ee4d4a09fd02d15f9044e6ea86d0803f3a9476f801f05da0a9c089413980e63a32099cb0f218e2c4a097c2011a0504a64dc82d71521049e6f28e31043234b2092cc1301622bfa08ec5e3078d04361ef83e106d23c1207fc02f151902ee06580d701ca099475483df094e36d2058c0b501622ea205ac28701ed02c673a80008127323c8db4001812605e400083091f5227c200bc299058a02c400b938e81630af4126824b053205d405882890526049408e868b111902c615e824b05560bec64781e103c621140f84093861a000627782fb000101861868299058a0aac20c868304160644149403387f2268c9248c92802300445d4813305ea00cc73b87fd0fca00449f982f480030cc419780e3000100ce05a801180c2004414882fb26a60bd40198e770ffe1fb43fd8eb702f20be414882fb08d202c405d81b70d1e024c196830922aa04c42248fe301fe2df46428c770cce161435f40ff9d6e3da44908bce817702c417c82f5099202ec73b87fd0b1a2f3c7f589f081630bd40198e770ff63da475b817905f20a4417d80ff036e1a3c19683090162248464040ff85f213245e680bb861a02ea019c29105f64d4c17c829105f6002c01980ff036e1a3c1968309163e002c8638afc81ff00cc17a800b01fe0c2418681270cce17dc86389e481ff00cc17a800b099202ec09386670bee273a05dc2f508d20a648ba90890556116427a87fd0b1a023c1278ca3077a48fc01f81f70252051c2b94061825e02ec0304093836e05e404940bb85f606dc07f8bd106220cca058c3111905018607f8bcb002204bc07f810d02720bd473b87fd0b1a1ffc05d920b13e23fac058895312aa018205dce770ffe28ac4ac895d017504e6008812f021a0bd407f8e770ffa1d8c1df8a26821b043417a800b09921a3c09f8139042a2d2a09fc29908d2220209cc00b042a2b9c5a689e5022220d209bc2fb05320c3415e91ad04aa48f2097c01105ea03fc09f812f0289024e9e0945502120c240498137033904be73b87fd0b1a06dc3ff87c1027204bc78e413997962f345e081391785051607f82f5028a2f2a0a4c2fb1a1505165e688fd120227c4030869d02a504fe07f810c824f002c58e40ff85f60bd423484c905320c3415e8e770ffa16341278251065d004600882fb1e760bd414882f91fb61fbc184830d08d2132427a87fb1d6e3da407f8179205a28ac4908a2881ff002c58f800b15fa11a426484f50ffe3e8400589cf1f86044417e82770d3211240ac8add20f6018c58a401180220bd40938e75099211a473b80ff0ff63adc17d8bcf13e21b9433e9263070640b48c383090f6d049e008812705ea0bec73b87fb036e04fc26482f508d239dc07f8f3b17a104fe7b48eb702f224841848332824f0bd40088e7708d2132407f82f51cee1ff43b183bf13e103fe3fe858d027e1fec75b8f3b05f60a6418686ab05d2049c1278f65015e22a407f413f839e07241274011802204360058aea80230bec17a84690016132414c830d26120ba47b2822f09ea1ff42c6824f021a0c3414c845905561aac844917503220042086c86b01ff092c6f340bb8162018205ac00b15d1018673b87ff1f421ff42c687630ff63adc0bc8469022217dc09a90c126b20ce441a8060816315fc2fb81530d76410a030c66102b24edc0459031005a1ccc398871f052a03fa019c00b15f500a628280b48017002c8e880290016077c0198007120a0184385800b028a002c08680b103be002ca4880330016001c9999005015e0c245ef80bb079a30d2058c00b03be0524030800b021a) (ReplayFast.packedGroup 6 0x1494353828d055d07de00c848703a207ec0e781cd00b241120f1c1e919b5077e54782731505074e17a8a33000e271a07ec0fd1399071615f801881f303e454c41c18c8618fc137406182f201848f64019800200620d3d113206a0c8c30281a6836f13148ac41a19ff6032c7b0418980be2a0a0c0c3e910f105ce0e6818082db074410e40bb85fe02ea0adc2cb11ed053e1f58585069211cc900410189ae0552063c519042501de47b8076808f1ab40234013991e004a051c243045901ce0398487287e4114051800d095612a4385832104f20062051c70b287e017c2088855090e001c190918d057251647278e570a360d2a039c00703a201cc2088855014643e40809459018d04069ef9103225e1f0a063c1b51b5d01ce0448f5b0616065c00383d105ba001c208885506fa271c43289c30e160c840e8807309b24164a2d82b7271a270422783491cae0fa44e2800d0406434438181f104f212ec92e4073800e271c7ec89ca80cb473c775405989523462022c4d703a2057434b4039850a075c039937c803f129c360400d8516003400f93d51e9200e4a028c8700be01640578405039a0df403280cb0202031c861859b0b1e07dc25384ab029e172c12c8b6704020f742308045025606a41b94045808a07d41538106829f10142cd84871e9200e40e8826f0c92174410980070af22a72080c1d10bd20ad410a8648818f501464382ce80cb10140e8898d00c900369ea800c812f06dc0ef400d880a0a2c00682590c9900360068039190e016404b8405039a093406385090516074413791db06421014a0284e7019606e408090c3031a192c25284a909561b2430083db03521194155815b008a074c967410f85a60b444e441018516476c16740c783a200e41458059001a007ca028c8700be02bc20284e70c2a1134243848900ca032c27d864b07b20b947078ddb1c9e353469381c11c950196003832101ea07fc02e80a31d0e0192006c01f0072074475f828b001a09bc23e93de801b007c75f8059017a00e4a028c87000e10140e884e7039a0a2c19391db049a09bc00680370bce4f7c22a84d70312263c861865d018e0f5c08086770402043c7298299029e36ac5538a9514fa296c86a89b6821f0b8c1604101897612e4003832103a2139c149922308ca394c96782c3047a1e7453940c78bce49740ef820102ee19dc0038aa51376297c5518a771535007e02c80bd0072025c6438321039a007c06582ac803f0a2c1708485280a074478c93bd0a9a078c2c8801f008609bc5b38d92803f007c158831e807301640618039090a4ef401e93dd018a504201cc059190e030c12d9405064210140e884e7039a095c06280bd131a3f8475c80c7225e040432383db015a07740db841f0342122409e8d050a0605b42328691095200e42ae810f259d040605686bd080a016464380c51d72263405e80c303a204040d08489027a05ca0d0c0070642028c0348065959a2b0c39281c480b3001ca028a9510c25014643805f00b20b5c1b18007080a2a145488a932162215c2c6885515160684543405f800e017c54a4059880a0b142f790c3094e0b5c1b1898d0d720dac4308c870642501430a81b900b251342d49453063e4e4c12c825b052d01660038a950642019436b871110b23e840188007150a26e452e8479026a016216fc405058907660ec826e85af10141ef84a705ae140216ec1b913750b5e20283df094e430c4308c87280a11f424482cf800e0b3c4dc41ff83fe26d2167c00715222a4c54a8a8b1fbe2972162c3e307c2113c8c742ab880a0a8642a812a8303159c0c042979bb60a5c728429d86de021a14dcddd06f2340214bcdf905d63532149c5e911ee063414941c18056151c1db81c1214e1df40038743014d0a568f08e72852719449104291823624f2143c0071399072e2f781ca83d30bec0f4827780022eaa13ac35d214909a609a8c368497372c340829284770af412581d2845f1a9435481af03321c1a116c0010045088634e84730af9047637086fd0bd6047210ec4d90e0d086e2b68a968433166c0c841818ba2064206ac0d50301060e06a818282ff03540bf40b581aa02d208ec0d50239007e06a801e81270354049421581aa0c92109c0d50475043e06a810e81f7035407d419f81aa067a0c6c0d5031901de06a8076802b035400a420381aa3232100c0d526a907de06a82ce83eb035489141f181aa4f620f1c0d514e9077e06a87a683bb035499a41d381aa21120dec0d50df506de06a8ede836703548b741af81aa417a0d4c0d51f05069e06a8f26834b03547e9419d81aa3a9a0ccc0d51cf5064606a8530824f049c0c8821b043a34720c8d0231bad062e591800714c906161b785b282b715445ca4147891e1b3a097c1470d1a08340974145800e22c209fc007113104de00388b48267145419e410181aa07344064019803229fa07fc0d50e02007426c84870ad103de86787e103410186030876c81cf0fcc1fc8bec816f25cc00388ac816b07348e140b1a0d2388473586291ccd00c60188b5280230044311861d1c39004605b8e14800302d40008e5f179100060808011000202c417c91a3179d02c614380f7150202c457540118022397c07f401180020be45dd8a7f001602c457440018266000409b800101ce00445e44133802200045da80e7837a)) (q (ReplayFast.packedGroup 6 0x4576419180020c7a0c6c00117c502a60eb8018812f025c05483a9097612e47e8854f080a430c0e49405190e0e942da828f046e03bc12b812d831a0642054c40523760f7a04bcfd10a9e101486181c9003e07dc2fe863b01520aec05e812d012d024e0a4809283ef101400f864901a2141a00fc405003e18cc0dd82c50196101400f86331b26009c42a93df03ed007e202801f1e32009c42a93df007506ee2848507089e1a4a0c6c00104920a5c152831e82271e74048c23d0061013606180d70099007e00f85e7080a175ca02818d04be192c2e285e9022601cc0484113880a192c30085ef190e0df40e48191080a215402e9405044a121c0638112831b101442a91b9190e0df447d805d0bae501417b80cb01c60b7c16582650bde00342f48225031a06ea112c00100a20224112823105fe070a112c001044a2f8417fc69d0cce133436b931321bd0896000822485ef101417b4225844a2aec51c813521310bde17b8026803f101406180d70a12007c2834127824e00c217ec68903f50bee0008bd685f303940fc42199f3a0062040c081004d072e2eb81ca830306046cf86170f090836106821f1bd108261cd8026835306a4365820904310bde6dc8db306ea36ba042c085004d0bd60eb80308113022417442f38ec6044480c8ca0852b061c18b829905290bc689d802680d3000403442ef85aa084a176c1d704810bae145864885d300045ef42e583c209ba0efc00103bd03267cb80c882db19740b642b18bb2047211dc23b1ec9009e01382b081ff19f407f42b180022f4a018c001006105f6000817c822741e408941f7856207dc1bb820285bb000416e42a980022efa0e7c143027a0aa20b5c00106a1051600081f9127e0514000822d01223ab4018414580fe000a00dc0011505003e00086df039e003c00d81c911ee0514974867d1dde05aa170c1af056507a60b38a2d02c215ca01dc1e9007504b60f4812c85bb07a44b740b783d202da16bc1e918d103e60f480f8838307a40e042d183d2476a117c1e9045d0b3e0f4939a81ff07a407f42cb83d24dea0aec1e902b9060e0f4818282ff07a40bf409383d2024a163c1e91be1004e0f4801280ef07a403b42c383d2394a160c1e91a350afe0f4935684d707a4135424783d2091a137c1e904dd0ae60f492d2856f07a48ca426583d2099215ac1e91fdd06760f4819c856707a438142b183d238ea157c1e90e0d09b60f4826c84cf07a413342ad83d23362155c1e919ad0a9e0f48cce852f07a4177429583d20bb2149c1e91c150a460f48e08851b07a4690428583d2342213ec1e91c5109e60f48d10849307a4178424383d2390211ac1e91bed043e003810e844f3ac4267806c800707a40014145828a25da10ec1e91c19086e36b8812819307a42b880c9058e09b210acbfd07da2fc2109c1e91c59080e0f48e3e83ff07a467941fb83d21c020fcc1e91b4507de0f48d2483bf077c53841d98c8a08b40ec8e6b1cd2186c70d41e780560a520eccac91c3e185c3128e2083a34c9c24380df20a506f6145864c834b12aca3f419b840a37b20becbdb00162a0a0b7c001050600c2090c12105210536141919e8267089c1fc818a826308ac10d412d815a0762095c1e91a9104760f48e4281f31c0408e870281c300143c840b783920734133409b8b8a069202cc64d01521922023c0dd0a1101160e8817c8047011472f8022808b121c0fb81fb1cb2038432c81d109d6135c42a868321d643a402384070dd60114135911102ba174413e4023a69e008a023c4871d1e037c28040239e0602dc0118487080e140425491110c0e196430281a9094a43140fb81fb1cb2038435381d112d22e5402c804704de035c06283071d220aba023c659016e008c24384070a0212a488886070c0a06a435386d1094a0384275910304ae41e49de80ef07b6119409880f9004650f405b8487080e140425491110c0e196430281a90256011c18481f703f63964003809b165605540cd816f03ce360204dc00722aa04b42fa8c3a8047121c0fb81fb1cb2038432c80b70d4e074401190e9095639f429081330da20c8c0b9826717320672011c6eb0046001c24381f703f6396407086590cba0744888852102661a5404d818b13aa2cac5928155033605341d183ed022211bc85a840d1b060274159826e8137001c023830913e647b42fa8bd8808f02dc0de4023890e07dc0fd80471cb22a1c0118a930bb250347324047890e1a9c206834b03f2121c0fb81fb1cb2038432c86a703a213f406f826f04d6156404d80470ce21b440b98e7c808f07ec32c8047170507ee2438659016e1a9c0e886df09b20924889866d064605fa070c48703ee038472c8f5701d24c9a070c1d101c205f626c935681c319640fb86a7090e07440708855218a140406880dd094e12a4255911102fa4cbc29081330da205cc1368b9905e105f635380e1090e1404254911103ee25a436882831da903860fb86a7090e074407080e9081a101c74784a92222148409986d1064605cc11a826c816f07dc24381d10392073447b80b71e6e3964136826701ba47ca05bc8f7039a07240fb848703a23cdc05b8e5904cd02de0e8848703ee23dc79b81fb027e25840ff80b7039a0724007851d0d4e39641ab938102fa09b44b585d907ee0d240708e5483ff22cc003897883f7) (ReplayFast.packedGroup 6 0x1ee03d8026833f169c01340838106009a0bdc599004d05d62c8802682af169401341478b2a009a09fc5a1004d04f61ca802680e301c4013413988fe009a09bc365004d04c6245802682430bdc00389bc82370c3400389c4822b0c3c0038ad081ab0a1c16f407d826e0a5a03bc13f062101be1f8807c802f19ac14c806f033d005600a82be8013001c1548077011203e4277800704ee002407c81a9013e05e42648007201e05ec0c6801706124a8a03bc0f90352001c04f8179099201dc781818d25460c2400c84810d560a6406a868304960ad483a407789de000c91c82dd03f2055c03b40f9800e07da075ceab004d039e2d6802681ab169c105404f8d3a0d7c2bf8477086a3f3c39787ed0daa013a063d4252122027c32e827e8167153476940a3891e069a04ac1af03320aba032d103012a3afc03283590ab60724051409580ca156c75f91030392025476680a38b32060a04ac1d722063afc23f803100ca116c04a80430ab6491c0e480f9059a0b1c97a8131035608b489d80e70133386471782071bf5019604a806522063afc23f80430ab6491c0e480370132060c05181fb056617a425780b303ae08b404480310b0238c40638e1a8167440c75f847f12223b3411f80b30ae5028e75f855b220607240c18043248e11fc04c809500ca00dc1ac8689047e07b42b882d903b217a4719822c813319ec11786ce812b010c2ad924704be366a03ac0a30459019601b804322063afc2ad924700ca2074339843308fe07240b88075027a073c05d893c80cb440c21980430ab6491c0ba8ebf122207243698095013209c406a8065055d03560b084af0dc604540754065813209c404a81610da6440c21980430ab6491c0ba8ebf08fe24440e48065071a28b40c182b3095e15ca032d1030392156c06a85e904c60264138809502c2046c0218ebf122200dc11680ef03ea039c66f847f00ca060a06ac1b90129026604a816122061b4c021855b248e3afc23f81c901aa1b4c021855b248e072404c822f028d03ae0f481ae8133026412f81fa813334a40444095a20610cc021855b248e05d475f847f0272072488181210da610cc021855b248e05d475f80371d3a11740dd81b3055e097c0758095013106ce46d8ef10112072437186e10366505a0ddc0430ab6491c369826327d100de00c803705ae0bf447d81a9a64a0062059c0b31039062e06880c504d505ee09182da813f027c549416d89c21004225415587fe009a0a5cd3b1a62242c69b4149891a009a099c2411a2a00c2034c56b0ace0f8a000c069000104b66768d6706f235b208ac1b30caa0e22083ca89000e0bea080c40d004d028e0518007022903de1ce802681cf039c10a40d581aa0aca06cd3cd004d031e10f814a8187158c1028eec814b0a44695821f04f902861cd81328137103c0134097822209a2043d079129e05c2036c26f26da099202cc363004d014601384070d264caa027c6bf0bae05b2026c485004d011e1f383f705e10106183800714cd00ee0918f5e806b011413f85511f9a026c38c402f806a241c4d98515257a079200fc0a5051d00362029405003e00bc01d8041001a0a2c13780c3009a035c2f7898d116e022402383df094e03da023c0891d72321c1b1802702f601a40c5823102aa0c5418d8cee8083099c06c826c807701b401393d500760034017801f280a0104233848709120a2c044805110c209bc04e81bd0aee321c027804703860aec18282ff062e05e441040478142011a027c2a505be2fe411881110692508a023c6670d3a0162020c28b010e101428084a90956130400f803b009e00bc13785fd10c202741b584610c024f5400681cd280a321c0ee837d0032052414f83090322041c0d4810900a2011c0e182bb00820bfa043c02f003e1014145826f0a021424253911680db013c9ea802f003e10141b18485277a3d3431e803d04dd01668a7806d06920c0408882c4809f007c20282ea808f0224a1582a505be3fc4118403b805e007c1458266805f02a42028047005e007c01d826b0c9a192402c854f02e617f424380c7003100ee04b84a7009e011c01384d72206101404380d100760f82043c04f008e009c04b84d7220610140dd803b8c7600ea027c097094e101402783df06d6021a027c04f010f00d4023801f080a04041be8086820308dc119864c808f025c26b9103094e101424290ed277a032c284402f812e135c88184a7005e43b406193bc805f009c04b84d9098250142778c87008e03144c6808900d2062c11881c302020d24039869d0cce08948a7802f0b0a0bd2023c09704ae129c20283df089e011c2028097094e0f842fe8c8724ba12ac25481c9003e5014326854f0259025e04b81bd880a007c0de40f7990e3ae49958069004e062c11881c301ee055218dc7e1219d04ce01d802680030004099409f8002027a0c5c001031506260008188846300041184009800200220e1c00103850c5e000852285b3000416c4115800204520bdc00102f50c560008442822f000408b431380023dfa188c001120906fe00081be861f000464d430d800228c2183c00116490c160008c988603000451742ff800228da17bc00114390b7e0008a38858b000455942bb80022ae2152c00115750a5e000897c851f00045ea424980022f6a11ec00113e508960008a6083ef))) (q (q (ReplayFast.packedGroup 6 0x40442a800900a206e404787d7011200f400381f7047a05e400580351fd2027a005c00900a206e404787d7000e08f4088803d03ee04d40bc828f00ee1054044846d00d6016c0318101009a00341e1818d0d3a0aa4049809f10c219ac116807507820fb40b6803106ba002c0134093882a3fac36b81a2811f016c0048063020200342708051037200f40038023264e027c0fb823d051e3a7c0c6817907463fc420a846f0dae0c4c251830905321f8c0e681e1049d01ae02e800d001201440dc803d000e07dc11e828f1d3e05e409a82f30eae0652031c00d0012001c035828f00c615dc2c1822d08220a2c42a864d0c96072c74f406380a2003403580090372001c11e803d03ee04d414783e9011e022403184791e9e40f474f87c5288a1c247ff408f80c611e42c2875b048901e605682e480d700c40eb8283001a0d7c0048051037200f4003807703ee08f4147813508f2134c1d183e900d63a7c23e84d7011e01e4049826f04ce057404e80ab012a1a2c86c409580ee075c004825d22f24c4418c8677047207bc05a409389ae11f40eb82830bae26fc3df8347262219dc341823903f615b4100911e80f3135c23e847900ba035c03c838504de1f144df870904ba4ed2047c009000e00c40358e9f03ae0a0c028908b01ca2152035c00d000e0a3c1f4800900a206e411e803d06be04441a4878500d615dc02e81fa80d7001c0fb823d026a11e43af8158801b002402881b9000e08f4035800c80ab013402c81d8801b015401e8009000e07dc0838e9f080e133c088800d015e047a030c04d045d0036004800d045a11bc2678007007a07dc09a818d00c2027c99380890d3a0f0415480310126023c18493410fbd0186004800d000e00f40fb818d0dae0aa4049830900c20a3a049c299057a0b0c0864055801201440dc8023011200d404f805502f201ac7f487d680d700241f2810680ab00f407c4035801201440dc803d000e1b7c77781f70012008c26c82cf1d6209fc32e88f30fbe3adc8f6830902b600d2028c00900a2101c083800900aa027c003806b01264b6c11e409380d600240288101003e0e8c208822d00aa027c7ab80890afe0f9c01e800700f608c416f848908663ac43e4811680f717cc027406b80120144080801f082208b402a809f1eae101c1f3815117d21f5c23e8f1f01290156003828f0012014420883e70202101c1168009000e041c04a802301124cb42f793e10551014601e8009000e3ae402d81f7051e3a7c052809f00a20154116809903ba01ec0408071095208f47f883090125015602e8009000e00346d081070112199c04b823d00fe020401881e900d50146003803d051e029404f80091d723a7c04d808900a2027405580ad016608b4006828b020e03cc15180c1009a01540ec40b3800e002475c8e9f051e509402681d900b2041c1f68db2814b002426c8fe103ba08b404cc3f71b65014600380091d723a7c14780f5051608b4141803100a2027c26c940f0131014607a828b045a022414180310b0203b40578271000e002475c8e9f051e50942ec804d00a2041c96a83a307da0764318835d22ae20a2028c009009a08bc02880590166009a04dd0c5001102660ee81250479025608383a3045a0024003818d00ea3e9404f8f57009e022201ec03d000e0aa201ed1650011002e00484d9011215dc0ab817b01f6025432e82268013001c147800b000e08f4124809907ce0fe41fa83eb010208b40a48107051601640dd8027068e067c17480091d3e076488183a7007a0b4404f4099800e09240ff800702fa07dc0bc8249099213dc3fe8763013200c4400882d0b1a002c11e807708d2029400c81d7049e054c0a480851a56042c084818f084e027414181fb0136069c1dd826f04ca15dc0ab817b045a0b8c315806d0332195c03a40a58032001c04c8031014a017412484c909ee1ff42c681d702a6039c0fd40a580ba001c1248099006213240be84f70ffa16343b181f700ee029400c410b83ae3d7c0b88141029902962108179099244dc0c98109013a07ec0eb8283027609ec144815304de194c0bd81988133001c12484c902fa13dc3fe876303ee002c11e809900ba44dc0848163045a002474f810b05d20aa41458f5f029202940a78409020d058e003824902fa07dc005823d03fe18543fe8763226e04240fe858d000e108400c810b05d216041548f5f029233bc0a981c30cba440c6c3410b800e07b41544099800e002c11e810b1b6607f4156828d0556058c071816913660262085c007049213240f9822d01361024083810b069207fa0f9c007049207cc0ffc0091d3d07ce003824902fa07dc26484f70ffa1d8c89b81090ffe1f04234801914a24af40fe8007001608f40a4808103fe0a9c7af80e903e609e414282070425002e0b5800b02a20b7209bc137004d00be9578143005d08be02c81a7037508a60cf822c844b06f401b8026843f3d5c072932683bb01340ee421580b2069c1f141fb85060bb20fac09b045900ee241803a83db123c7af41e98b0a160c0448da10459079602c81bc83bb040428141d9804e20fc0dd41cf80b20f7a017c229005d014602c8050839b324411d406189ca0182004c00b001107261b7835283870dbc2db4027873e009a0dec397004d06ee1cc802683670e3401341af871e009a0d3c403004d) (ReplayFast.packedGroup 6 0x16014853b0042085c002801104b604aa008c08b01310016002801101ca033c6ad40058022010c2bb802d025a096c01081390052085c0088043005a00dc29d81a701da00946708ce90056026400280c2804b14ec1d980250efa1ce40bc8067009634ca01bc57719d635946b58d3501c201aa016c0210052085c09c825904aa15dc02d80d31b790046008825b04aa03bc2bb8057012d0046008802d1ad100a612c80110052378a016c0cb1b6500a601480e504b23642014c0210272096c12c82550aee00b4057803700860a6c02d807101da0f0c6818379121a34e46af80630116012401440718aee044a02dcf97012100de010813904b6096412a80110aee00da016c0210272096c12c8255002215dc016803781de015c6f0402d804204e412d825904aa15dc02181a7006e016c0768cf900e2339c67e8ce319ee00b4484806280e315dc48680711a6235741088d5e80e3144439987351d9e1cfc031814a80b704e46ee8d011ac234fc01682230a224ecc031403784b2095406981130192363a010c2550439004606f801100b609542e58021006e3842010c05b04b6096412a80df01760f9c2bb80ef00ae35146e78d1700d60014010405784b2095408980570251016e060811c802305f42bb834707ce0dd410485390176030402d801104a609446aa8d3d25423504102816e802305f406080df0a720dd402d8d4304ae37341f380110aee0d1c1048071010600c494f819a82fb096c06f825904aa14e41ba817c80b70edc016805a82fb351c6e8802b076e016e1a68ebb00b505ee02c8158806f00dc2a980f082f30ff404c413f82f2007a02ac15500a901ce039813f028e0b8207cc55301f204ec17840ff81fe0062059c04d02aa016411240178166005a0bcc2b1002d00260048016809f013c00b415382a6005a063c0c7002d01ee03d801680eb01d400b414f829e005a0a6c14d002d011e023801680db01b400b40018002005a0a0c141002d05d60c080168193032400b4095812a005a049c093002d05c60db8016826f04dc00b415f82be005a008c011002d00ce01980168007000c00b41298252005a093c127002d049609280168207040c00b406f80de005a08fc11f002d05b69a28016822f045c00b41118222005a086c10d002d05a621a801682c7509400b410b8216005a0a8c841002d03ee07d8016828b424400b41439056005a07cc0f9002d03ce079801682774a3400b40ed81da005a09cc61f002d04d62c08016822b09cc00b40fd8bb2005a078cee3002d03a61f6801681cf0fdc00b40df8c52005a060c623002d02ee30e8016816f0fe400b40af8b06005a055c57f002d0276318801680f3037c00b4073856e19b40a3817e802f005c0fc403981020b7200bc00b00a2006404e814301560514044807302c606b40ae808f218e027c09a80b71a0a0a6403c80bb002e24f41608039034a00c432e82d304410276028809d00e613bc0df8ffb015e02fc00f8d730ff61f4c0788106813b01cc0fa80e7013a0144781811507d6080a04ec0510e16039c1e181f500e613bc0df814501563fec0d080c501d203f413780c1005e184c04e820881fb022423985d7026a086c04f40e7820e01cc27781bf028a02240fa8187017e016409d821501fa0f7c2f780e7094e12e415c803502a2027c09c81f10031054618191e2828b014478180351e0601cc0a8803d035a023c0a2870f013d054600f816900a201cc2778151037e3fec05f810682d301cc2778145013e2aac3fd87d302a206fc0b480f1015e3fec028416980e613bc0a2809f15561fec3e98151037e07d4098822900a23fec0d080af04ea009a039c00b02d601cc0b1c03502bb3c0c02840e9849a03a4135415b836a05aa0acc04d0379055e14a80508167185405940098c2a00220a9c615030901d630a8074829f185488f414d8c2a070a0a2c219045901b630a806c828318540a2413b9aae08b2064c6150191025630a809480e701cc1164039807208b209cc429045904de30a88d2826b17a411640038c2a000a094c6151719049e30a833a824b18540d5411f8c2a06c208bc6151da5044630a88e4821b1854765410b8c2a4a7207ed0d1045903ee30a851e81f318549b840f38c2a4d8a076c615210503a62f0822c81cf180411640df8c2a182a060c649045902d60a48081037502ce54b81c30ad602c602681ba813b05d411640978c960272021c043012e06cc0d7802f024d025e02181af005e06cc5b44043805e07e406f80e904de154c0e480970352010a04bc02f03f2037c07480e5038204ca021c0df01d209bc2a9806c807705ec09b402f8032440c04b803b2206025c2ad804304ba04e4488924d03ae00bc018403b8076014204bc00b00ca025c2ad80432206097405880b3016a49c400140b5813e075c00f80b3045a00c4139821d04be41f40b540b3833e082c02840b1812e0db4881409783ae025c01840ab851608b204bc0970425029e1c08439070d00be01782350486083c10940a5829201340df40098dbe008c004409d816208b204dc20d1a25001e00381d48133001c0f34097800e04a204ac00703bd024e00380fc811f001c0c4406b800e0b22031c0071dc9016e00380a680a3001c540403d800e26e201ac0071529006e0038a8a801b001c52e400b800e006a004cf2f223d001e00c800900c6)) (q (ReplayFast.packedGroup 6 0x4413f80450cba175c0a180770bde0052004c003036a3d84028400780061364013400382d6002400182f90405000601e800100660032000c007000205ac0ae804b0ff6065c01a808f00ea2e12000c007007a009c000804302ba002c044925f02d6006c0138001034e007401281090cba004c018834f0031004e00081a7003a042400b81510ffe1f041f380af014e01740f680508017002c0b54007800e12240148012800f00ac00f802d080e004c0dc8007020e01bc01a4013804e00ac007801f01aa024c08d8013009e04840449227003100b6013800f003e13640008503264e06e404480d50236004c03d402b804e13640ee81b90079007e013801f009a0404a2d401f804e13648748023011209fc32e801f03a61a2400c4029880e0002003c0070051002e0a0800a804f001c04f401f828a007a012c92f003d008699e800a803b449400f40178692007a009c3a3003d004616a800a801f039c00f4009816e007a002c30b0015000600f8013003e00140e784a7000203ac0088202800300040064005800202fc0064001803e001414180310002039c0578e63000e00040028283013e002415b801c8013007c000800501ce03446d94001800e00141418031013e01640008131044a051c00480cd1da208bc032812e8013001c04f80590262089435c8215039e049c253800f00e50006003800900b20014141809f032e022400080a5002e0892000c0011b65005e02c800501c6034408880248013001c0134005800e001400b809f015a0024010802b09b2013405981dd01ae031402a8069023d00ae00380170012008402c809f000a065c16e8149016a07e4112854d018a009608b82148013001c00f800b002e00c408a8005015a027c0cb932705ba00242478059010202d411281d90a9a051c0124017803e001c01580e7002e001404f81d1011236cc0dc802d006a002c04480ab06161a74a27803c805b007c0638855003500ae0038017004f0134a2d809e802f001c0028197002e016404f8083015a0b740a480b50056009c01d854d004b10cc47b8182800b001400bc01f0027039c1014005832e001401c8002802302dc0b5400981ce3862002c007013e136406c801f01ce36cc00381b9013e004413785eb04ca0014003800b013e4c9c0448197007a0b54009800900be00d40f581028027007c0738e628023001c0088065013d004600f819700220124003809f002603d2008c007013e0044993801701520086018814d0049005e02c80b10042032c0418125042900460cb81bf0022016405a4011832e06fc0088017004a00c403f80a0804b007c00580e7022a02bc7094017832e06fc2a78017019601fc00ec06902a5005e00f80e7032e06fc07780a90062053404a81ed00a50046003801f00160b2c0cb84e9007e027c00e802501ce005c0df816502c2059c07780b9017a24f420f8105023200b40ed80a10456473c0a780a30502071c02f819903220042016c031010e02540578292802f001c0058025003a027c99381b9011202ac01682a103ae00c400b8095021e3812016c007013e4c9c04480ab005a08dc173402d807e415414e9311247d0096003801d013e065c052822f03ca032c01c80830a9e085410f8116803b001c00f809f032e03d46d980e7002700e40268dba8023007c7248e4d0776352a003c01f0022001c1f380e7009a142400f80fd023a007c008800701ce03a41f386f10026038c08380f900c1004e00f800701ce0f9c00886f10026032c00e80f9042a05ec2a4813a803b007c00380e9020d004e00f80130022001c073804d01d21bc400e802f045e041a00ec06d0a9204ca009c01f000e1bc407480d701ba04fc13181330a92042c0168106800f007c07e811d0de203ec00880070276171409b80790aa2154c2a4840700224c4400d817b003e004401181630111001e00880130a6615542a885530a924c440e2801b0212007404b801104aa09841418031000e04d40578089009a421c0ac401d803e101c0808175020d004e00f800b003a05dc2558011002613440068025115e02240118507006a101c36b810700ea334c0af4025803e002c009800d0022134407e81b9007a009402f803520c61db47a98b62804b4f84028401d8de203c42e5852b01f600640ce829900a1004600f80fd0de2047400e80110a92042c09d85c90406007c05b80e9008e2ff200ec16b003e00442bb80fd07ce00741388036803b007c00880fd023a1bc400e80f10b9603ec00180db027a099411b81528023007c01286cb0cba05b44278f8d0021007600f802501fa007408e405381a2032c06980530136380a009c01302b607e2009c013006706b40fc4013803e03f40f1811d003e00f40c386f109de00cc01284ed01f603cc00e810d0026137418480191e121a648ae80348067007c27780250d4e091c7c985ef003e03f401980050239012e0b8801e806f027401b88308093039c6d940278292021401340379f1a05c2013c027008603da016c01f01ce0f9c29383a9008e073c09d8173031500ae0a481d88053027c7ab8088804b05ac0058089004a05740a04025816e134407e808909e61ff47a9800d004a1bcc36a81570031009604486670cba0064005802505de00f2012c01b2892048c01781c4804301640aa8158800f37fc6a88ddf011a001a008c17102d5) (ReplayFast.packedGroup 2 0x802700060014a2d4001800204040014005800201340014001801600240008007001a02ac34e8021106e1fb40b48041000a4d02006c003004e02249ae8018800f009c00180070112008c03e80fe800f02ac00780070069002e0148002800f00040018027000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28945 : (runProg 6 (evenMask 217) (s28945,get4 s28945 0) p28945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h30 h64 h72 h78 h86 h87 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u22 := (R u86 Z1095 86)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,(R (R Z4976 u23 23) u87 87),Z991,Z991⟩,⟨Z2081,(R (R Z5570 u23 23) u87 87),Z2081,Z2081⟩,⟨Z2819,(R (R Z7642 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z185 72),(R Z4090 u102 102),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u86 Z1238 86),(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u107 Z2271 107),(R Z5705 u27 27),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2987⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4375 u23 23) u27 27) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1556 86),(R (R Z5235 u26 26) u27 27),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R Z2482 u128 128),Z6790,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u45 Z633 45),(R Z4592 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1860,(R Z5374 u102 102),Z1860,Z1860⟩,⟨Z2646,Z7274,Z2646,Z2646⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1007,(R (R Z4994 u27 27) u102 102),Z1007,Z1007⟩,⟨Z2155,(R (R Z5588 u26 26) u27 27),Z2155,Z2155⟩,⟨Z2850,(R (R Z7686 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4154 u78 78),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u93 Z1287 93),(R (R Z5122 u26 26) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2311 45),Z5773,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z500,(R (R Z4414 u23 23) u87 87),Z500,Z500⟩,⟨Z1625,Z5268,Z1625,Z1625⟩,⟨(R u113 Z2512 113),(R Z6850 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3321⟩,⟨⟨Z756,Z4688,Z756,Z756⟩,⟨Z1889,Z5410,Z1889,Z1889⟩,⟨Z2668,(R (R Z7363 u16 16) u30 30),Z2668,Z2668⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1041 u92 92),(R Z5035 u102 102),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z2218 43),(R Z5616 u26 26),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2879,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z352 u87 87),(R Z4205 u27 27),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1397,(R Z5161 u78 78),Z1397,Z1397⟩,⟨Z2329,Z5854,Z2329,Z2329⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z547 107),(R Z4478 u27 27),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5299,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z6955,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4912 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1967,(R (R (R Z5523 u23 23) u27 27) u87 87),Z1967,Z1967⟩,⟨(R u49 Z2688 49),Z7399,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3654⟩⟩,⟨⟨⟨Z156,Z3910,Z156,Z156⟩,⟨(R u86 Z1137 86),(R Z5063 u78 78),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u107 Z2239 107),(R Z5663 u27 27),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,Z7833,Z2949,Z2949⟩⟩,⟨⟨(R u72 Z395 72),Z4280,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u93 Z1498 93),Z5202,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6713,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z592,Z4554,Z592,Z592⟩,⟨(R u43 Z1792 43),(R (R Z5340 u26 26) u27 27),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2576 49),Z7079,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3451⟩,⟨⟨(R u86 Z926 86),Z4933,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z2046,(R (R Z5549 u23 23) u87 87),Z2046,Z2046⟩,⟨(R u86 Z2764 86),Z7476,(R u86 Z2764 86),(R u86 Z2764 86)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R Z4981 u26 26),Z995,Z995⟩,⟨(R u72 Z2085 72),(R (R Z5575 u23 23) u87 87),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2834,(R Z7654 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z194,Z4105,Z194,Z194⟩,⟨(R u86 Z1242 86),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u107 Z2275 107),Z5755,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z2991⟩,⟨⟨Z459,(R (R Z4388 u23 23) u87 87),Z459,Z459⟩,⟨Z1572,(R Z5241 u26 26),Z1572,Z1572⟩,⟨(R Z2486 u128 128),(R Z6797 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4616,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1866,Z5381,Z1866,Z1866⟩,⟨Z2651,(R (R Z7291 u64 64) u128 128),Z2651,Z2651⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,(R Z5000 u27 27),Z1018,Z1018⟩,⟨Z2178,(R (R Z5592 u26 26) u27 27),Z2178,Z2178⟩,⟨Z2859,(R (R Z7735 u30 30) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z4168 u78 78),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1304,(R (R (R Z5130 u27 27) u78 78) u102 102),Z1304,Z1304⟩,⟨(R u109 Z2316 109),Z5779,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z507 u78 78),(R (R Z4422 u26 26) u27 27),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5272,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6863,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩,⟨⟨Z774,Z4699,Z774,Z774⟩,⟨(R u109 Z1930 109),(R (R (R (R Z5509 u23 23) u26 26) u27 27) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2672,(R Z7377 u16 16),Z2672,Z2672⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5043,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u43 Z2224 43),(R Z5624 u26 26),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2890 u128 128),Z7797,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4222 u102 102),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1409 u92 92),(R (R Z5166 u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2333 45),Z5866,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u107 Z556 107),(R Z4492 u27 27),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,Z5308,Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4918 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2015,(R (R (R Z5527 u23 23) u27 27) u87 87),Z2015,Z2015⟩,⟨(R u113 Z2713 113),(R Z7424 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3665⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4055,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u86 Z1144 86),(R Z5067 u78 78),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u43 Z2243 43),(R Z5667 u27 27),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,(R (R Z7845 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u72 Z399 72),Z4289,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u93 Z1513 93),(R (R (R Z5222 u23 23) u26 26) u87 87),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6734,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z609,Z4565,Z609,Z609⟩,⟨(R u107 Z1827 107),(R Z5346 u26 26),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3458⟩,⟨⟨(R Z960 u27 27),Z4943,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2050,(R (R Z5555 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u86 Z2775 86),Z7506,(R u86 Z2775 86),(R u86 Z2775 86)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R Z4985 u26 26),Z999,Z999⟩,⟨(R u72 Z2095 72),(R (R Z5579 u23 23) u87 87),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2838 u87 87),(R (R Z7672 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4116,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u72 Z1247 72),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u45 Z2299 45),(R Z5761 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2995⟩,⟨⟨Z472,(R (R Z4400 u23 23) u87 87),Z472,Z472⟩,⟨(R u93 Z1602 93),(R Z5245 u26 26),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2496 49),(R Z6820 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4644 u102 102),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1877,Z5389,Z1877,Z1877⟩,⟨Z2660,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2660,Z2660⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,Z5014,Z1025,Z1025⟩,⟨Z2203,(R (R Z5596 u26 26) u27 27),Z2203,Z2203⟩,⟨(R Z2866 u64 64),(R (R (R Z7762 u64 64) u92 92) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z315,(R Z4178 u78 78),Z315,Z315⟩,⟨Z1352,(R Z5148 u78 78),Z1352,Z1352⟩,⟨(R u109 Z2321 109),Z5803,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z512,(R Z4449 u26 26),Z512,Z512⟩,⟨(R (R Z1674 u92 92) u128 128),Z5276,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),Z6886,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3339⟩,⟨⟨Z810,Z4720,Z810,Z810⟩,⟨Z1950,(R (R (R Z5514 u23 23) u26 26) u87 87),Z1950,Z1950⟩,⟨Z2676,(R Z7383 u16 16),Z2676,Z2676⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1122 86),Z5048,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u107 Z2229 107),(R Z5639 u26 26),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z387 72),(R (R Z4258 u23 23) u87 87),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1430,(R (R Z5171 u78 78) u102 102),Z1430,Z1430⟩,⟨(R u45 Z2337 45),(R Z6248 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z565,(R Z4500 u27 27),Z565,Z565⟩,⟨Z1772,(R (R (R Z5328 u23 23) u27 27) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z7022,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3415⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4924 u26 26),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z2021,(R (R (R Z5531 u23 23) u27 27) u87 87),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4067 u23 23) u87 87),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1201,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2247 43),(R Z5673 u27 27),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2976,(R (R Z7852 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z403 72),Z4300,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u93 Z1517 93),(R (R (R Z5227 u23 23) u87 87) u102 102),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2456 u64 64),(R (R Z6769 u16 16) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3158⟩,⟨⟨(R Z615 u92 92),Z4572,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1841,(R Z5353 u27 27),Z1841,Z1841⟩,⟨(R u113 Z2614 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩,⟨⟨Z982,(R (R (R Z4967 u23 23) u27 27) u87 87),Z982,Z982⟩,⟨Z2055,(R (R (R Z5561 u23 23) u87 87) u102 102),Z2055,Z2055⟩,⟨Z2792,(R Z7526 u92 92),Z2792,Z2792⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,(R Z4989 u26 26),Z1003,Z1003⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5583 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2843,(R (R Z7677 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),(R (R Z5117 u26 26) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2307 45),(R Z5766 u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2999⟩,⟨⟨Z488,(R (R Z4409 u23 23) u87 87),Z488,Z488⟩,⟨(R u93 Z1611 93),(R Z5252 u27 27),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2508 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z746 u16 16),Z4676,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1885,Z5404,Z1885,Z1885⟩,⟨Z2664,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2664,Z2664⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u92 92),Z5020,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u43 Z2212 43),(R Z5610 u26 26),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,(R Z7777 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z330 72),Z4189,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1356 u92 92),(R Z5155 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2325 109),(R Z5830 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3052⟩,⟨⟨(R u43 Z525 43),(R Z4464 u26 26),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1678,(R Z5288 u102 102),Z1678,Z1678⟩,⟨(R u49 Z2525 49),Z6939,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩,⟨⟨(R u72 Z821 72),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1959,(R (R (R Z5518 u23 23) u26 26) u87 87),Z1959,Z1959⟩,⟨Z2680,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2680,Z2680⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1128 86),Z5054,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u107 Z2234 107),(R Z5645 u26 26),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u72 Z391 72),(R Z4263 u26 26),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R Z1434 u26 26) u27 27),(R (R Z5194 u23 23) u87 87),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u109 Z2358 109),(R Z6580 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z587 u16 16),(R Z4509 u27 27),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1781,(R (R Z5335 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩,⟨⟨(R u86 Z921 86),(R Z4929 u102 102),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z2038,(R (R Z5545 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2748,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2748,Z2748⟩,Z3684⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4076 u27 27),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z5080 u78 78) u102 102),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2251 43),(R (R Z5686 u27 27) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2983⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4371 u23 23) u26 26) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1549 93),(R (R Z5231 u23 23) u87 87),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6781,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z622 45),Z4582,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1853,(R Z5359 u27 27),Z1853,Z1853⟩,⟨Z2636,(R Z7186 u16 16),Z2636,Z2636⟩,Z3489⟩,⟨⟨Z986,(R (R Z4972 u23 23) u87 87),Z986,Z986⟩,⟨Z2063,(R (R (R Z5565 u23 23) u87 87) u102 102),Z2063,Z2063⟩,⟨(R Z2810 u23 23),(R (R Z7545 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,(R (R Z4977 u23 23) u87 87),Z992,Z992⟩,⟨(R u72 Z2082 72),(R (R Z5572 u23 23) u87 87),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2821,(R Z7646 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u72 Z186 72),(R Z4092 u102 102),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u86 (R u72 Z1239 72) 86),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u86 (R u72 Z1239 72) 86),(R u86 (R u72 Z1239 72) 86)⟩,⟨(R u107 Z2272 107),(R Z5706 u27 27),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2988⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4376 u23 23) u27 27) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1558,(R Z5238 u26 26),Z1558,Z1558⟩,⟨Z2483,(R (R Z6792 u64 64) u128 128),Z2483,Z2483⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 Z657 109),Z4596,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1861,Z5375,Z1861,Z1861⟩,⟨Z2647,Z7279,Z2647,Z2647⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,(R Z4996 u27 27),Z1008,Z1008⟩,⟨Z2175,(R (R Z5589 u26 26) u27 27),Z2175,Z2175⟩,⟨Z2852,(R (R Z7687 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z269 u8 8),(R Z4156 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z5124 u26 26) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2312 45),Z5775,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u43 Z3016 43)⟩,⟨⟨Z501,(R (R Z4416 u23 23) u87 87),Z501,Z501⟩,⟨Z1630,(R Z5269 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2513 113),(R Z6851 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3322⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R u45 Z1892 45),Z5411,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2669,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2669,Z2669⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5040,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u43 Z2221 43),(R Z5619 u26 26),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2885,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u72 Z380 72),(R Z4206 u27 27),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1403,(R Z5162 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2330 45),Z5855,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u107 Z548 107),(R Z4480 u27 27),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5304,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z6978,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4913 u78 78) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1996,(R (R (R (R Z5524 u23 23) u27 27) u87 87) u102 102),Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z7401 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3656⟩⟩,⟨⟨⟨Z161,(R (R Z3918 u23 23) u87 87),Z161,Z161⟩,⟨(R u86 Z1140 86),(R Z5064 u78 78),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u107 Z2240 107),(R (R Z5664 u27 27) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,(R (R Z7836 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z396 72),(R Z4281 u102 102),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u93 Z1503 93),Z5203,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6716,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z596,Z4556,Z596,Z596⟩,⟨(R u107 Z1815 107),(R Z5342 u26 26),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3452⟩,⟨⟨(R u86 Z927 86),Z4935,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z2047,(R (R Z5550 u23 23) u87 87),Z2047,Z2047⟩,⟨(R u86 Z2769 86),(R (R Z7478 u64 64) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,(R Z4982 u26 26),Z996,Z996⟩,⟨Z2092,(R (R Z5576 u23 23) u87 87),Z2092,Z2092⟩,⟨(R Z2835 u87 87),(R Z7655 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z195 1),Z4107,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 (R u72 Z1243 72) 86),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u86 (R u72 Z1243 72) 86),(R u86 (R u72 Z1243 72) 86)⟩,⟨(R u107 Z2276 107),Z5757,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2992⟩,⟨⟨Z460,(R (R (R Z4392 u23 23) u87 87) u102 102),Z460,Z460⟩,⟨Z1582,(R Z5242 u26 26),Z1582,Z1582⟩,⟨(R u49 Z2490 49),Z6801,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3211⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4620,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1867,(R Z5382 u102 102),Z1867,Z1867⟩,⟨Z2653,(R Z7293 u16 16),Z2653,Z2653⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,(R Z5001 u27 27),Z1019,Z1019⟩,⟨Z2195,(R (R Z5593 u26 26) u27 27),Z2195,Z2195⟩,⟨(R Z2861 u64 64),(R (R Z7736 u30 30) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),(R Z4172 u78 78),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1342,(R (R Z5132 u27 27) u78 78),Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z5786,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z508 u78 78),(R (R Z4424 u26 26) u27 27),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5273,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩,⟨⟨Z776,Z4704,Z776,Z776⟩,⟨(R u109 Z1931 109),(R (R (R Z5511 u23 23) u26 26) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,(R Z7379 u16 16),Z2673,Z2673⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z5044,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R u43 Z2225 43),(R (R Z5631 u26 26) u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2891 u128 128),(R (R Z7802 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u72 Z384 72),Z4226,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1410 u92 92),(R (R Z5168 u78 78) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2334 45),Z5868,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u107 Z557 107),(R Z4493 u27 27),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1743,Z5309,Z1743,Z1743⟩,⟨(R u113 Z2550 113),Z7010,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4919 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2017,(R (R (R Z5528 u23 23) u27 27) u87 87),Z2017,Z2017⟩,⟨(R u113 Z2714 113),Z7429,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3670⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4056,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 Z1145 86),(R Z5068 u78 78),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u43 Z2244 43),(R Z5668 u27 27),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2968 u26 26),(R (R Z7847 u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u72 Z400 72),Z4291,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u93 Z1514 93),(R (R (R Z5223 u23 23) u27 27) u87 87),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6745,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z612 u92 92),Z4566,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u107 Z1828 107),(R Z5347 u26 26),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z7164,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3460⟩,⟨⟨Z970,(R Z4944 u102 102),Z970,Z970⟩,⟨Z2051,(R (R Z5556 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u86 Z2778 86),Z7507,(R u86 Z2778 86),(R u86 Z2778 86)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,(R Z4986 u26 26),Z1000,Z1000⟩,⟨(R Z2096 u102 102),(R (R Z5580 u23 23) u87 87),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2839 u87 87),Z7673,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z5113 u23 23) u78 78) u87 87),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u45 Z2300 45),(R Z5762 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2996⟩,⟨⟨Z477,(R (R Z4402 u23 23) u87 87),Z477,Z477⟩,⟨Z1605,(R Z5246 u26 26),Z1605,Z1605⟩,⟨(R u49 Z2505 49),Z6823,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4648 u102 102),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1879,(R Z5393 u102 102),Z1879,Z1879⟩,⟨Z2661,(R Z7308 u16 16),Z2661,Z2661⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,Z5015,Z1027,Z1027⟩,⟨Z2204,(R (R Z5597 u26 26) u27 27),Z2204,Z2204⟩,⟨Z2867,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z318,(R Z4182 u78 78),Z318,Z318⟩,⟨Z1353,(R (R Z5149 u78 78) u102 102),Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z5805,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z516 43),(R Z4451 u26 26),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1675 u128 128),Z5280,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2522,Z6887,Z2522,Z2522⟩,Z3351⟩,⟨⟨(R u72 Z811 72),Z4732,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1953,(R (R (R Z5515 u23 23) u26 26) u87 87),Z1953,Z1953⟩,⟨Z2677,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2677,Z2677⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1124 86),Z5050,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u107 Z2230 107),(R Z5641 u26 26),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4260 u23 23) u87 87),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1431,(R Z5174 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2338 45),(R Z6281 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z573,(R Z4505 u27 27),Z573,Z573⟩,⟨(R Z1778 u102 102),(R (R Z5330 u23 23) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2554 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3418⟩,⟨⟨(R Z906 u22 22),(R Z4925 u27 27),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2025,(R (R Z5542 u23 23) u87 87),Z2025,Z2025⟩,⟨(R u113 Z2726 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3680⟩⟩,⟨⟨⟨Z175,(R (R Z4068 u23 23) u87 87),Z175,Z175⟩,⟨Z1219,(R (R Z5075 u26 26) u78 78),Z1219,Z1219⟩,⟨(R u43 Z2248 43),(R Z5676 u27 27),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2978⟩,⟨⟨(R u72 Z404 72),Z4312,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u93 Z1518 93),(R (R Z5228 u23 23) u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2457 u16 16),(R (R Z6770 u16 16) u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z616 u92 92),Z4574,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1847,(R (R Z5355 u27 27) u102 102),Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z7181 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩,⟨⟨(R Z983 u87 87),(R (R Z4969 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2057,(R (R (R Z5562 u23 23) u87 87) u102 102),Z2057,Z2057⟩,⟨Z2795,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2795,Z2795⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R Z4990 u26 26),Z1004,Z1004⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5584 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2844,(R (R Z7681 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,(R (R Z5118 u26 26) u78 78),Z1283,Z1283⟩,⟨(R u45 Z2308 45),(R Z5767 u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u43 Z3002 43)⟩,⟨⟨Z489,(R (R Z4410 u23 23) u87 87),Z489,Z489⟩,⟨(R u93 Z1614 93),(R Z5253 u27 27),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2509 113),(R Z6843 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z747 u16 16),Z4677,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1886,Z5406,Z1886,Z1886⟩,⟨Z2665,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2665,Z2665⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u92 92),Z5027,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u43 Z2213 43),(R Z5611 u26 26),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u72 Z331 72),Z4190,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1357 u92 92),(R Z5156 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2326 109),(R Z5834 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3056⟩,⟨⟨(R u43 Z530 43),(R Z4468 u26 26),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5290 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),Z6941,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩,⟨⟨Z822,(R (R Z4908 u26 26) u78 78),Z822,Z822⟩,⟨Z1962,(R (R (R Z5519 u23 23) u26 26) u87 87),Z1962,Z1962⟩,⟨Z2681,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2681,Z2681⟩,Z3639⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u86 Z1131 86),(R Z5057 u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R u107 Z2236 107),(R Z5646 u26 26),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R (R Z7829 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z392 72),(R Z4264 u26 26),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z5195 u26 26),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 Z2361 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z588 u16 16),(R Z4510 u27 27),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1782 u102 102),(R (R Z5336 u23 23) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2558 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3436⟩,⟨⟨(R u86 Z922 86),Z4930,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z2041,(R (R Z5546 u23 23) u87 87),Z2041,Z2041⟩,⟨(R Z2756 u22 22),(R (R Z7467 u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3686⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4084,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z5084 u78 78),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2252 43),(R Z5692 u27 27),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2984⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4372 u23 23) u26 26) u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 (R u86 Z1550 86) 93),(R (R Z5232 u23 23) u87 87),(R u93 (R u86 Z1550 86) 93),(R u93 (R u86 Z1550 86) 93)⟩,⟨Z2474,(R Z6783 u92 92),Z2474,Z2474⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u45 Z625 45),Z4584,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1856,(R Z5361 u27 27),Z1856,Z1856⟩,⟨Z2637,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2637,Z2637⟩,Z3491⟩,⟨⟨(R Z988 u87 87),(R (R Z4973 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2066,(R (R Z5566 u23 23) u87 87),Z2066,Z2066⟩,⟨Z2815,(R (R Z7556 u64 64) u128 128),Z2815,Z2815⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z993,(R (R Z4978 u23 23) u87 87),Z993,Z993⟩,⟨Z2083,(R (R Z5573 u23 23) u87 87),Z2083,Z2083⟩,⟨Z2827,(R Z7647 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z187,Z4094,Z187,Z187⟩,⟨(R u86 Z1240 86),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u107 Z2273 107),(R Z5707 u27 27),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2989⟩,⟨⟨(R u65 Z440 65),(R (R Z4382 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u86 Z1560 86),(R (R Z5239 u26 26) u102 102),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R Z2484 u128 128),Z6794,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u109 Z659 109),Z4600,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1862,Z5376,Z1862,Z1862⟩,⟨Z2648,(R (R Z7282 u64 64) u128 128),Z2648,Z2648⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,(R Z4997 u27 27),Z1009,Z1009⟩,⟨Z2176,(R (R (R Z5590 u26 26) u27 27) u102 102),Z2176,Z2176⟩,⟨Z2853,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4158 u78 78) u102 102),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u93 Z1293 93),(R (R Z5126 u26 26) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2314 109),Z5777,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z505,(R (R Z4418 u23 23) u87 87),Z505,Z505⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5270,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3324⟩,⟨⟨Z772,Z4696,Z772,Z772⟩,⟨(R u45 Z1899 45),Z5413,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2670,(R Z7372 u16 16),Z2670,Z2670⟩,Z3586⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5041,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u43 Z2222 43),(R Z5620 u26 26),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u72 Z381 72),(R Z4207 u27 27),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1407 u92 92),(R Z5164 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2331 45),Z5856,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z4482 u27 27) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5305,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z6979,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2006,(R (R (R Z5525 u23 23) u27 27) u87 87),Z2006,Z2006⟩,⟨(R u113 Z2708 113),Z7406,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3660⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4050 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u86 Z1142 86),(R (R Z5065 u78 78) u102 102),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R u107 Z2241 107),(R Z5665 u27 27),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2957,(R (R Z7839 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u72 Z397 72),(R Z4283 u102 102),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u93 Z1506 93),Z5206,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6724,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z602,(R Z4558 u102 102),Z602,Z602⟩,⟨(R u107 Z1818 107),(R Z5343 u26 26),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z7155,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3454⟩,⟨⟨Z933,Z4936,Z933,Z933⟩,⟨Z2048,(R (R Z5553 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2771,(R (R Z7482 u64 64) u128 128),Z2771,Z2771⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R (R Z4983 u26 26) u102 102),Z997,Z997⟩,⟨(R u72 Z2093 72),(R (R Z5577 u23 23) u87 87),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2836 u87 87),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z200 1),Z4108,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u72 Z1244 72),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2277 107),Z5759,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2993⟩,⟨⟨Z466,(R (R Z4396 u23 23) u87 87),Z466,Z466⟩,⟨(R u93 Z1599 93),(R Z5243 u26 26),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2491 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4624 u102 102),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1875,Z5383,Z1875,Z1875⟩,⟨Z2654,(R Z7295 u16 16),Z2654,Z2654⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1021,Z5012,Z1021,Z1021⟩,⟨Z2201,(R (R Z5594 u26 26) u27 27),Z2201,Z2201⟩,⟨(R Z2864 u64 64),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),(R Z4174 u78 78),(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1343,(R (R Z5133 u27 27) u78 78),Z1343,Z1343⟩,⟨(R u109 Z2319 109),Z5788,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z510 u78 78),(R Z4445 u26 26),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1672 u92 92),Z5274,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2518 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩,⟨⟨(R u72 Z808 72),Z4708,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u109 Z1936 109),(R (R (R Z5512 u23 23) u26 26) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2674,(R Z7381 u16 16),Z2674,Z2674⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z5045,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨(R u107 Z2226 107),(R Z5632 u26 26),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2892 u128 128),Z7804,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u72 Z385 72),Z4230,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1411 u92 92),(R (R Z5169 u78 78) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2335 45),Z5871,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u107 Z558 107),(R Z4495 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1754,Z5311,Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3403⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4920 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2018,(R (R (R Z5529 u23 23) u27 27) u87 87),Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z7430,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4065 u23 23) u87 87),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u86 Z1146 86),(R Z5071 u78 78),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u43 Z2245 43),(R Z5669 u27 27),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2973,(R (R Z7848 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z401 72),Z4298,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u93 Z1515 93),(R (R Z5225 u23 23) u87 87),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z613,Z4567,Z613,Z613⟩,⟨Z1833,(R Z5348 u26 26),Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3462⟩,⟨⟨Z971,Z4946,Z971,Z971⟩,⟨Z2052,(R (R (R Z5559 u23 23) u87 87) u102 102),Z2052,Z2052⟩,⟨(R Z2781 u102 102),Z7508,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,(R Z4987 u26 26),Z1001,Z1001⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5581 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,Z7674,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z5114 u23 23) u78 78) u87 87),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u45 Z2301 45),(R Z5763 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2997⟩,⟨⟨(R Z483 u26 26),(R (R Z4404 u23 23) u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1608,(R Z5249 u27 27),Z1608,Z1608⟩,⟨(R u113 Z2506 113),Z6824,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4673,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1882,(R Z5396 u102 102),Z1882,Z1882⟩,⟨Z2662,(R (R Z7310 u16 16) u92 92),Z2662,Z2662⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,Z5017,Z1028,Z1028⟩,⟨Z2205,(R Z5608 u26 26),Z2205,Z2205⟩,⟨Z2869,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4186 u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1354 u92 92),(R Z5151 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2323 109),Z5813,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z519 43),(R Z4452 u26 26),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5283,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2523 49),Z6898,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩,⟨⟨(R u72 Z812 72),(R Z4904 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1955,(R (R (R Z5516 u23 23) u26 26) u87 87),Z1955,Z1955⟩,⟨Z2678,(R Z7388 u16 16),Z2678,Z2678⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1125 86),Z5052,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u107 Z2232 107),(R Z5642 u26 26),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2930 113),Z7819,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4261 u26 26),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1432,(R Z5180 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2339 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3105⟩,⟨⟨Z579,(R Z4507 u27 27),Z579,Z579⟩,⟨(R Z1779 u102 102),(R (R Z5331 u23 23) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2555 113),Z7031,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3432⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4927,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2032,(R (R (R Z5543 u23 23) u87 87) u102 102),Z2032,Z2032⟩,⟨Z2731,(R Z7448 u92 92),Z2731,Z2731⟩,Z3682⟩⟩,⟨⟨⟨Z176,(R Z4072 u26 26),Z176,Z176⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z5078 u78 78),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2249 43),(R Z5678 u27 27),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2979⟩,⟨⟨(R u72 Z405 72),(R (R (R Z4369 u23 23) u26 26) u87 87),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u93 Z1546 93),(R (R Z5229 u23 23) u87 87),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z617 u92 92),Z4576,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1849,(R Z5357 u27 27),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z7182 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩,⟨⟨(R Z984 u87 87),(R (R Z4970 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2060,(R (R (R Z5563 u23 23) u87 87) u102 102),Z2060,Z2060⟩,⟨Z2801,(R Z7534 u30 30),Z2801,Z2801⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R Z4992 u27 27),Z1005,Z1005⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5585 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,Z7682,Z2846,Z2846⟩⟩,⟨⟨Z247,(R (R Z4144 u27 27) u78 78),Z247,Z247⟩,⟨Z1284,(R (R (R Z5119 u26 26) u78 78) u102 102),Z1284,Z1284⟩,⟨(R u45 Z2309 45),Z5768,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z495,(R (R Z4411 u23 23) u87 87),Z495,Z495⟩,⟨Z1617,(R Z5256 u27 27),Z1617,Z1617⟩,⟨(R u113 Z2510 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3263⟩,⟨⟨(R Z748 u16 16),Z4679,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1887,Z5407,Z1887,Z1887⟩,⟨Z2666,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2666,Z2666⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5028,Z1038,Z1038⟩,⟨(R u43 Z2214 43),(R Z5613 u26 26),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2876,(R Z7782 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4198 u23 23) u87 87),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1358,(R (R Z5157 u78 78) u102 102),Z1358,Z1358⟩,⟨(R u109 Z2327 109),(R Z5837 u102 102),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3067⟩,⟨⟨(R u107 Z542 107),(R Z4474 u27 27),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5291 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),Z6942,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3372⟩,⟨⟨(R u72 Z823 72),(R (R Z4909 u27 27) u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1964,(R (R (R Z5520 u23 23) u26 26) u87 87),Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u86 Z1133 86),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u107 Z2237 107),(R Z5648 u26 26),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R (R Z7831 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z393 72),Z4274,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u93 Z1493 93),(R Z5196 u27 27),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z590 u16 16),(R Z4511 u27 27),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1784,(R (R Z5338 u23 23) u87 87),Z1784,Z1784⟩,⟨Z2574,Z7068,Z2574,Z2574⟩,Z3437⟩,⟨⟨Z923,Z4931,Z923,Z923⟩,⟨Z2043,(R (R Z5547 u23 23) u87 87),Z2043,Z2043⟩,⟨(R Z2757 u22 22),Z7471,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3690⟩⟩,⟨⟨⟨Z181,Z4086,Z181,Z181⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5085 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2269 107),(R Z5700 u27 27),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2985⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4373 u23 23) u27 27) u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 Z1552 93),(R (R Z5233 u23 23) u87 87),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨Z2476,Z6786,Z2476,Z2476⟩,Z3189⟩,⟨⟨(R u45 Z627 45),Z4586,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1858,(R Z5362 u27 27),Z1858,Z1858⟩,⟨Z2642,(R (R Z7237 u64 64) u128 128),Z2642,Z2642⟩,Z3495⟩,⟨⟨Z989,(R (R Z4974 u23 23) u87 87),Z989,Z989⟩,⟨(R Z2075 u8 8),(R (R Z5567 u23 23) u87 87),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2816,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2816,Z2816⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z994,(R (R Z4979 u26 26) u27 27),Z994,Z994⟩,⟨(R u72 Z2084 72),(R (R Z5574 u23 23) u87 87),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2830,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z191,Z4100,Z191,Z191⟩,⟨(R u86 (R u72 Z1241 72) 86),(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨(R u107 Z2274 107),(R Z5753 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2990⟩,⟨⟨Z455,(R (R Z4384 u23 23) u87 87),Z455,Z455⟩,⟨(R u86 Z1563 86),(R Z5240 u26 26),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R Z2485 u128 128),(R Z6796 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3209⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4608,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1863,Z5378,Z1863,Z1863⟩,⟨Z2650,(R (R Z7286 u64 64) u128 128),Z2650,Z2650⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,(R Z4999 u27 27),Z1016,Z1016⟩,⟨Z2177,(R (R Z5591 u26 26) u27 27),Z2177,Z2177⟩,⟨Z2856,(R (R Z7734 u30 30) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R (R Z4160 u78 78) u102 102),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u93 Z1299 93),(R (R Z5128 u27 27) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2315 109),Z5778,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z506 u78 78),(R (R Z4420 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5271,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩,⟨⟨Z773,Z4697,Z773,Z773⟩,⟨Z1913,Z5417,Z1913,Z1913⟩,⟨Z2671,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2671,Z2671⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R (R Z1065 u22 22) u23 23),Z5042,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u43 Z2223 43),(R Z5621 u26 26),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u72 Z382 72),Z4218,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1408 u92 92),(R (R Z5165 u78 78) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2332 45),Z5859,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z4484 u27 27) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1731,Z5306,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2012,(R (R (R Z5526 u23 23) u27 27) u87 87),Z2012,Z2012⟩,⟨(R u113 Z2712 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3661⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4053,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u86 Z1143 86),(R Z5066 u78 78),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2242,(R Z5666 u27 27),Z2242,Z2242⟩,⟨Z2958,(R (R Z7841 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u72 Z398 72),(R Z4284 u102 102),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u93 Z1507 93),Z5207,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6733,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z604,(R Z4560 u102 102),Z604,Z604⟩,⟨(R u107 Z1819 107),(R (R Z5344 u26 26) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3455⟩,⟨⟨(R Z959 u23 23),(R (R Z4938 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2049,(R (R Z5554 u23 23) u87 87),Z2049,Z2049⟩,⟨(R u86 Z2773 86),(R Z7502 u92 92),(R u86 Z2773 86),(R u86 Z2773 86)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R Z4984 u26 26),Z998,Z998⟩,⟨(R u72 Z2094 72),(R (R Z5578 u23 23) u87 87),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2837 u87 87),(R (R Z7666 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z201 1),Z4114,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u72 Z1246 72),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2278 107),Z5760,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z2994⟩,⟨⟨Z470,(R (R Z4398 u23 23) u87 87),Z470,Z470⟩,⟨(R u93 Z1601 93),(R Z5244 u26 26),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2495 49),(R Z6819 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z693 u16 16),(R Z4628 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1876,Z5386,Z1876,Z1876⟩,⟨Z2659,(R Z7304 u16 16),Z2659,Z2659⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1022,(R Z5013 u102 102),Z1022,Z1022⟩,⟨Z2202,(R (R Z5595 u26 26) u27 27),Z2202,Z2202⟩,⟨(R Z2865 u64 64),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z300,(R Z4176 u78 78),Z300,Z300⟩,⟨Z1350,(R (R Z5137 u27 27) u78 78),Z1350,Z1350⟩,⟨(R u109 Z2320 109),(R Z5792 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z511 u78 78),(R Z4448 u26 26),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5275,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩,⟨⟨Z809,Z4716,Z809,Z809⟩,⟨(R Z1939 u102 102),(R (R (R (R Z5513 u23 23) u26 26) u87 87) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2675,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2675,Z2675⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),Z5046,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u107 Z2228 107),(R Z5638 u26 26),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),(R (R Z7807 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z386 72),Z4232,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1412,(R (R Z5170 u78 78) u102 102),Z1412,Z1412⟩,⟨(R u45 Z2336 45),(R Z5994 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3102 u92 92)⟩,⟨⟨Z559,(R Z4496 u27 27),Z559,Z559⟩,⟨Z1755,(R (R (R Z5327 u23 23) u26 26) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3412⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4923 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2020,(R (R (R Z5530 u23 23) u27 27) u87 87),Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z7431,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4066 u23 23) u87 87),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u86 Z1147 86),(R Z5072 u78 78),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u43 Z2246 43),(R Z5671 u27 27),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2975,(R (R Z7850 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u72 Z402 72),Z4299,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u93 Z1516 93),(R (R Z5226 u23 23) u87 87),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2435,(R Z6767 u16 16),Z2435,Z2435⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z614 u92 92),Z4568,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1837,(R Z5351 u26 26),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z7176 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3463⟩,⟨⟨Z972,(R (R (R Z4966 u23 23) u26 26) u87 87),Z972,Z972⟩,⟨Z2054,(R (R (R Z5560 u23 23) u87 87) u102 102),Z2054,Z2054⟩,⟨Z2787,(R (R Z7522 u30 30) u92 92),Z2787,Z2787⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,(R Z4988 u26 26),Z1002,Z1002⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5582 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2841,Z7675,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z232 65),(R Z4124 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z5115 u26 26) u27 27) u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u45 Z2306 45),(R Z5764 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2998⟩,⟨⟨(R Z484 u26 26),(R (R Z4408 u23 23) u87 87),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 Z1610 93),(R (R Z5250 u27 27) u102 102),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2507 113),Z6826,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z724,Z4675,Z724,Z724⟩,⟨Z1884,Z5399,Z1884,Z1884⟩,⟨Z2663,(R (R Z7334 u16 16) u30 30),Z2663,Z2663⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5019,Z1031,Z1031⟩,⟨Z2206,(R (R Z5609 u26 26) u102 102),Z2206,Z2206⟩,⟨Z2870,(R Z7776 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u72 Z328 72),(R Z4188 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1355 u92 92),(R Z5153 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2324 109),Z5816,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3047⟩,⟨⟨(R u43 Z521 43),(R Z4460 u26 26),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5284,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2524 49),Z6932,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3353⟩,⟨⟨(R u72 Z820 72),(R Z4905 u78 78),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1956,(R (R (R Z5517 u23 23) u26 26) u87 87),Z1956,Z1956⟩,⟨Z2679,(R Z7390 u16 16),Z2679,Z2679⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1127 86),Z5053,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u107 Z2233 107),(R Z5644 u26 26),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4262 u26 26),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1433,(R Z5192 u78 78),Z1433,Z1433⟩,⟨(R u109 Z2356 109),(R Z6578 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z586 u16 16),(R Z4508 u27 27),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1780 u102 102),(R (R Z5334 u23 23) u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2556 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3433⟩,⟨⟨(R u86 Z920 86),Z4928,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z2035,(R (R Z5544 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2734,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2734,Z2734⟩,Z3683⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4074 u27 27),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5079 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2250 43),(R Z5679 u27 27),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2982⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4370 u23 23) u26 26) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R u86 Z1547 86) 93),(R (R Z5230 u23 23) u87 87),(R u93 (R u86 Z1547 86) 93),(R u93 (R u86 Z1547 86) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6779,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z618,Z4578,Z618,Z618⟩,⟨Z1850,(R Z5358 u27 27),Z1850,Z1850⟩,⟨Z2628,(R Z7185 u16 16),Z2628,Z2628⟩,Z3488⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4971 u23 23) u87 87) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2061,(R (R (R Z5564 u23 23) u87 87) u102 102),Z2061,Z2061⟩,⟨Z2804,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2804,Z2804⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1006,(R Z4993 u27 27),Z1006,Z1006⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5586 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2847,(R (R Z7684 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z256,(R Z4152 u78 78),Z256,Z256⟩,⟨(R u93 Z1286 93),(R (R Z5121 u26 26) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2310 45),Z5770,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u43 Z3007 43)⟩,⟨⟨Z499,(R (R Z4412 u23 23) u87 87),Z499,Z499⟩,⟨(R Z1623 u87 87),(R Z5257 u27 27),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2511 113),(R Z6849 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩,⟨⟨(R Z749 u16 16),Z4680,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1888,Z5408,Z1888,Z1888⟩,⟨Z2667,(R (R Z7362 u16 16) u30 30),Z2667,Z2667⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u92 92),(R Z5034 u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u43 Z2217 43),(R Z5615 u26 26),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4200 u23 23) u87 87),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1359 u92 92),(R Z5158 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2328 109),Z5839,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z545 107),(R Z4476 u27 27),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5298,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),Z6943,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3373⟩,⟨⟨(R Z826 u78 78),(R Z4911 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1965,(R (R (R Z5522 u23 23) u27 27) u87 87),Z1965,Z1965⟩,⟨(R u49 Z2687 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3653⟩⟩,⟨⟨⟨Z149,Z3886,Z149,Z149⟩,⟨(R u86 Z1134 86),(R (R Z5060 u26 26) u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u107 Z2238 107),(R Z5649 u26 26),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2947,(R (R Z7832 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u72 Z394 72),Z4276,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u93 Z1495 93),(R Z5200 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6672 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z591 u16 16),(R Z4512 u27 27),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5339 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z7075,Z2575,Z2575⟩,Z3439⟩,⟨⟨Z924,Z4932,Z924,Z924⟩,⟨Z2044,(R (R Z5548 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2762,Z7474,Z2762,Z2762⟩,Z3707⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4088,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u107 Z2270 107),(R Z5701 u27 27),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2986⟩,⟨⟨Z429,(R (R (R Z4374 u23 23) u27 27) u87 87),Z429,Z429⟩,⟨(R u93 (R u86 Z1554 86) 93),(R (R Z5234 u23 23) u87 87),(R u93 (R u86 Z1554 86) 93),(R u93 (R u86 Z1554 86) 93)⟩,⟨Z2479,Z6788,Z2479,Z2479⟩,(R Z3205 u128 128)⟩,⟨⟨(R u45 Z631 45),Z4588,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1859,Z5373,Z1859,Z1859⟩,⟨Z2645,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2645,Z2645⟩,Z3496⟩,⟨⟨Z990,(R (R Z4975 u23 23) u87 87),Z990,Z990⟩,⟨Z2080,(R (R Z5569 u23 23) u87 87),Z2080,Z2080⟩,⟨Z2818,Z7618,Z2818,Z2818⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28945 ok28945)

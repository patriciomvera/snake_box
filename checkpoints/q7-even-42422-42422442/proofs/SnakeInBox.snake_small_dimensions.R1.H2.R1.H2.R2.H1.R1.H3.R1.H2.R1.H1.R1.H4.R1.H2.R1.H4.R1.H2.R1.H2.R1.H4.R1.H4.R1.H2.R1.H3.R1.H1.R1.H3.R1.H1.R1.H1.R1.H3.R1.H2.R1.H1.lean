import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s12667 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 614411) (lf 1121531563521933528) (lf 855765302456598548)) (node (lf 483355) (lf 1777863) (lf 3424585) (lf 9002812830075578630164)) (node (lf 1071961176731336846) (lf 7047258181) (lf 139650057355316) (lf 134151828045866)) (node (lf 139101174472891) (lf 16175194319) (lf 116559507521576) (lf 139101174472891))) (node (node (lf 13221798021) (lf 8781650092016033906830) (lf 17114816699) (lf 11007000612)) (node (lf 105014166282391) (lf 15101272277) (lf 3375457) (lf 11141382182)) (node (lf 133052988022930) (lf 1908841) (lf 131953878499386) (lf 8781713126461723738162)) (node (lf 17114341567) (lf 1085498367919587504) (lf 113263120072776) (lf 17114341567))) (node (node (lf 13624500363) (lf 123709085573321) (lf 14093884496544902398014) (lf 1062947377990434866)) (node (lf 1324114368224616454) (lf 2056395) (lf 3416479) (lf 13154648132)) (node (lf 103915996995749) (lf 9150634525732254580904) (lf 123159530176596) (lf 103915996995749)) (node (lf 106115691389089) (lf 136905641320629) (lf 8265069188806141919290) (lf 106115691389089))) (node (node (lf 12013756563) (lf 134704738771141) (lf 3408159) (lf 16375709812)) (node (lf 15772115115) (lf 1843297) (lf 131951999451166) (lf 9002812838871671652388)) (node (lf 136901614280873) (lf 139104396091627) (lf 139648580960286) (lf 136901614280873)) (node (lf 13893181639) (lf 2023543) (lf 14966620196) (lf 13893181639)))) (node (node (node (lf 1138823) (lf 182524299526212) (lf 1121531562716496056) (lf 96767761809456)) (node (lf 12550660251) (lf 1728663) (lf 3490125) (lf 104463537258516)) (node (lf 532529) (lf 15638241477) (lf 1687630) (lf 97868346441776)) (node (lf 1135012671898730676) (lf 9372026984762366017742) (lf 8855446054063609479208) (lf 1135012671898730676))) (node (node (lf 9597689991) (lf 53331750412361) (lf 139105067245757) (lf 828755799320231978)) (node (lf 8191210140627843072142) (lf 16711950553) (lf 3514795) (lf 103365905481776)) (node (lf 31339638579221) (lf 136905372803303) (lf 113262583201856) (lf 104465953177656)) (node (lf 140200551866527) (lf 16577880243) (lf 138552290541646) (lf 140200551866527))) (node (node (lf 9463480452) (lf 123159329751240) (lf 1148553160883421374) (lf 1098979473544347704)) (node (lf 26940786663461) (lf 15101305045) (lf 3539325) (lf 15570567272)) (node (lf 103916265447573) (lf 15906726059) (lf 138553498501216) (lf 103916265447573)) (node (lf 869299194036617376) (lf 139104933028021) (lf 9298276008120105762874) (lf 869299194036617376))) (node (node (lf 5704687637) (lf 9002984002601856041108) (lf 3326247) (lf 6567779561946705330196)) (node (lf 7315218469) (lf 123709622460577) (lf 1376296) (lf 936852087592583204)) (node (lf 136351858458792) (lf 138554573168874) (lf 7379562407478526738462) (lf 136351858458792)) (node (lf 57729259970569) (lf 16712130791) (lf 1062972119552196658) (lf 57729259970569)))) (node (node (node (lf 10000343173) (lf 100948774286038799349235726) (lf 8389615675) (lf 1310860)) (node (lf 2326554) (lf 2023575) (lf 3424597) (lf 8781713109969049321492)) (node (lf 62126769446953) (lf 15906676901) (lf 2031736) (lf 101166881374256)) (node (lf 1564735) (lf 62129856946225) (lf 123157382692916) (lf 1564735))) (node (node (lf 109962438189190) (lf 7583965263) (lf 139104127525053) (lf 11409653802)) (node (lf 123158188531870) (lf 1007643) (lf 3457393) (lf 1098975076840013872)) (node (lf 64324987412501) (lf 132506789388489) (lf 116561655005256) (lf 129754720993336)) (node (lf 35738356228145) (lf 66528306159701) (lf 138553498501216) (lf 35738356228145))) (node (node (lf 10671480971) (lf 1745107) (lf 3522833) (lf 936853185493598270)) (node (lf 128104447402149) (lf 794719) (lf 3506559) (lf 15973220462)) (node (lf 134702859460773) (lf 16846250155) (lf 138555109113976) (lf 134702859460773)) (node (lf 125908377215173) (lf 139104664461525) (lf 9371954912317672259668) (lf 125908377215173))) (node (node (lf 116560313360530) (lf 974937) (lf 3350935) (lf 7674593213570546450452)) (node (lf 11879669903) (lf 1013431976446263456) (lf 1474612) (lf 936852087726800934)) (node (lf 103916399648939) (lf 69826438324303) (lf 8855337962174994251806) (lf 103916399648939)) (node (lf 128107132035269) (lf 2039929) (lf 14161576004) (lf 128107132035269)))) (node (node (node (lf 11074117765) (lf 8781650092566125297862) (lf 16980599019) (lf 828752500785348644)) (node (lf 10551960982613777399830) (lf 8120901717) (lf 3359067) (lf 792723705108496420)) (node (lf 16174817457) (lf 7047274535) (lf 109963645616186) (lf 9002839868166017318962)) (node (lf 69823216705567) (lf 13577312605488242360368) (lf 113262583201856) (lf 69823216705567))) (node (node (lf 13624254603) (lf 794705) (lf 1139548160517701820) (lf 882802293383659568)) (node (lf 10773348927599102173188) (lf 2056413) (lf 3449251) (lf 114361827065936)) (node (lf 64324987297813) (lf 136905372803241) (lf 116562057658446) (lf 129755123646526)) (node (lf 175926222979120) (lf 66528305913909) (lf 139654889193596) (lf 175926222979120))) (node (node (lf 149538950479880) (lf 12544308436063486623812) (lf 3473693) (lf 13959790672)) (node (lf 8560081976655523119240) (lf 1843423) (lf 105563719991326) (lf 6567833613938326896676)) (node (lf 66524279119913) (lf 8389533805) (lf 109961766567966) (lf 66524279119913)) (node (lf 125358554259588) (lf 9298276040563618382004) (lf 1062965520469164052) (lf 125358554259588))) (node (node (lf 10671546503) (lf 581655) (lf 3506497) (lf 8707655917696434176020)) (node (lf 16040419495) (lf 1990885) (lf 123157382692916) (lf 8707664936990316838954)) (node (lf 9224227824150619963546) (lf 140203907735783) (lf 9150512888952648220702) (lf 9224227824150619963546)) (node (lf 8560262142083443769480) (lf 136905775554745) (lf 87970863480852) (lf 8560262142083443769480))))) (node (node (node (node (lf 1106053) (lf 15772278987) (lf 1121531563521933496) (lf 1062930885316018196)) (node (lf 3959676955) (lf 2023641) (lf 3375437) (lf 97866467393556)) (node (lf 1450033) (lf 7315693637) (lf 1523770) (lf 8560090987698906873904)) (node (lf 139100906021045) (lf 17114718443) (lf 8855301938875533361192) (lf 139100906021045))) (node (node (lf 7231862348606289805445) (lf 1712209) (lf 208915598884980) (lf 11141218342)) (node (lf 87421577519247) (lf 14564368585) (lf 3408225) (lf 11409817642)) (node (lf 1089973376486105234) (lf 66528037642313) (lf 136351925076026) (lf 129754318340146)) (node (lf 140200686117023) (lf 1085498367919390896) (lf 138551887888456) (lf 140200686117023))) (node (node (lf 9463480452) (lf 132505178595529) (lf 1148555360443678942) (lf 1098976175009464370)) (node (lf 15503532199) (lf 1663131) (lf 3441021) (lf 13959954512)) (node (lf 134702859460787) (lf 16040960235) (lf 138552693194836) (lf 134702859460787)) (node (lf 106115557171377) (lf 139104664576213) (lf 8855364999165921312826) (lf 106115557171377))) (node (node (lf 1220629) (lf 9003002018649834406084) (lf 3473695) (lf 792721505279934484)) (node (lf 128655344099466) (lf 1585320401457315920) (lf 136350046027806) (lf 97867541135396)) (node (lf 136902151184553) (lf 139104396091621) (lf 7084387480700872769566) (lf 136902151184553)) (node (lf 13490512007) (lf 8523817079) (lf 1004400585250062384) (lf 13490512007)))) (node (node (node (lf 1204359) (lf 182526178623562) (lf 1121530463204868280) (lf 107762878087236)) (node (lf 837756402512576650) (lf 2023647) (lf 3359055) (lf 8560226080294565445652)) (node (lf 7583834161) (lf 15638241445) (lf 1736788) (lf 8560118009296671146032)) (node (lf 138551351550138) (lf 1974385) (lf 9150666016837537234984) (lf 138551351550138))) (node (node (lf 4899282953) (lf 62127843434569) (lf 139105067180221) (lf 103365502664746)) (node (lf 8191210140077751713934) (lf 16711885001) (lf 3539297) (lf 1044931881311469616)) (node (lf 64325255864371) (lf 136904835915977) (lf 116561118134336) (lf 8707908139066776682552)) (node (lf 17114325151) (lf 16846315699) (lf 123159530176596) (lf 17114325151))) (node (node (lf 1155204) (lf 131956429430990) (lf 9408965512754617893054) (lf 12349177912)) (node (lf 57727112241189) (lf 16980386013) (lf 3359103) (lf 1071986464424575084)) (node (lf 134702859493557) (lf 16846282987) (lf 136355548954736) (lf 134702859493557)) (node (lf 1613893) (lf 136905641205973) (lf 9372062984415078187066) (lf 1613893))) (node (node (lf 117110136283283) (lf 9003002017000365523092) (lf 3162411) (lf 6789140490831622602772)) (node (lf 7315267621) (lf 1013431976714764496) (lf 131952670539816) (lf 104464611000356)) (node (lf 34638576115755) (lf 138554371817700) (lf 7600923336363444011038) (lf 34638576115755)) (node (lf 99135754527527676485877828) (lf 17114783987) (lf 14161428530) (lf 99135754527527676485877828)))) (node (node (node (lf 11074084997) (lf 100949364644900102929465358) (lf 8523833403) (lf 765702106002047012)) (node (lf 2326548) (lf 9076798002143725928598) (lf 3473749) (lf 9003074038853966594068)) (node (lf 7583834161) (lf 16443547845) (lf 2064508) (lf 104465416306736)) (node (lf 35738356244511) (lf 62129856913457) (lf 116560715481146) (lf 35738356244511))) (node (node (lf 109962438189188) (lf 7583965257) (lf 1139548161054703836) (lf 801737500090843184)) (node (lf 123158188531870) (lf 12765696389844098957338) (lf 3482023) (lf 11812470832)) (node (lf 31339638464533) (lf 136904835899593) (lf 136352864600136) (lf 134152767569976)) (node (lf 1441187619047669808) (lf 68727597867093) (lf 139653010145376) (lf 1441187619047669808))) (node (node (lf 10671480967) (lf 1990867) (lf 3375389) (lf 1062953975060201534)) (node (lf 101716168335497) (lf 778319) (lf 98966650126366) (lf 16375873652)) (node (lf 134702322458773) (lf 15772246187) (lf 139654889193596) (lf 134702322458773)) (node (lf 117111478853765) (lf 139104664330421) (lf 9372081028500401651824) (lf 117111478853765))) (node (node (lf 954862087049461892) (lf 729111) (lf 3375425) (lf 6494019607249497178132)) (node (lf 16040468651) (lf 1594336947366314084) (lf 105565196386356) (lf 6567833617236861780010)) (node (lf 103916399648923) (lf 140203907735787) (lf 9150485867354883948574) (lf 103916399648923)) (node (lf 128107668971721) (lf 66528306077753) (lf 16376291444) (lf 128107668971721)))) (node (node (node (lf 13221601413) (lf 8191291231262545068174) (lf 16980598971) (lf 855774098549620772)) (node (lf 10551960982613777399822) (lf 6510288969) (lf 3391835) (lf 855774099891798052)) (node (lf 133603213615283) (lf 16040927463) (lf 113262180548666) (lf 101167015591986)) (node (lf 12953575611) (lf 132507192107241) (lf 123158187999296) (lf 12953575611))) (node (node (lf 11476787339) (lf 925777) (lf 9335178535360133824700) (lf 1062946278478807088)) (node (lf 98967322140804) (lf 1810587) (lf 3187075) (lf 1540256)) (node (lf 103916265447603) (lf 9150666052579048063176) (lf 136353267253326) (lf 134156257230956)) (node (lf 106115691421881) (lf 68727329169461) (lf 7600959380553625829434) (lf 106115691421881))) (node (node (lf 10134659219) (lf 12544182333624451366932) (lf 3490077) (lf 15570403432)) (node (lf 8560118009301034123400) (lf 1827023) (lf 109961766567966) (lf 96768029491236)) (node (lf 66524816023593) (lf 8389533805) (lf 116558836432926) (lf 66524816023593)) (node (lf 5302198343) (lf 9150688575524852891828) (lf 1062972117538930708) (lf 5302198343))) (node (node (lf 1269787) (lf 974871) (lf 3522881) (lf 8781442893991406600212)) (node (lf 12819193999) (lf 1925351) (lf 131953475846196) (lf 101166478721066)) (node (lf 9224218816401005428890) (lf 16175194343) (lf 9298275992726942973982) (lf 9224218816401005428890)) (node (lf 8560262142083443753096) (lf 136905775456441) (lf 738671712144752660) (lf 8560262142083443753096))))) (node (node (node (node (lf 1138821) (lf 128656686538890) (lf 1121531563521802424) (lf 9933258772)) (node (lf 10671579283) (lf 1777815) (lf 3391821) (lf 9002839851673342902292)) (node (lf 401449) (lf 15906709733) (lf 1572928) (lf 8707664940288851722288)) (node (lf 139101174472885) (lf 17114718439) (lf 8855364989270316662824) (lf 139101174472885))) (node (node (lf 2617319431) (lf 5436465225) (lf 208915598884972) (lf 792727002301202474)) (node (lf 8191210140627843104918) (lf 16711885013) (lf 3473761) (lf 801737501433020464)) (node (lf 1482805) (lf 108807751488355205487820840) (lf 138550948364346) (lf 134152364916786)) (node (lf 12819325087) (lf 1085497268139327664) (lf 116562057658446) (lf 12819325087))) (node (node (lf 9463480452) (lf 132506252353743) (lf 1148555360443547838) (lf 11946524722)) (node (lf 126455112851590) (lf 2056347) (lf 3473789) (lf 1062977066146562152)) (node (lf 134702322573477) (lf 16846266603) (lf 139652204838996) (lf 134702322573477)) (node (lf 106115557171361) (lf 139104933028069) (lf 9371900854828492554298) (lf 106115557171361))) (node (node (lf 5704425491) (lf 8117540287063797563540) (lf 3490079) (lf 10738630676)) (node (lf 3288686629) (lf 193520556818520) (lf 138549069316126) (lf 9002839860469435924516)) (node (lf 105565532881064) (lf 1135039063399416036) (lf 9150422816960100646942) (lf 105565532881064)) (node (lf 1035941177416278150) (lf 16712130803) (lf 1004403883784994864) (lf 1035941177416278150)))) (node (node (node (lf 1204363) (lf 182526178574404) (lf 2056315) (lf 114359947853904)) (node (lf 19059130388) (lf 2023623) (lf 3457359) (lf 8707908119275567382548)) (node (lf 925745) (lf 16443613413) (lf 1835104) (lf 8707691961886615994416)) (node (lf 138551150198964) (lf 62129856946281) (lf 102266661453876) (lf 138551150198964))) (node (node (lf 92368171745412) (lf 62128917192783) (lf 139104664527037) (lf 855777397084504106)) (node (lf 123708011454623) (lf 1007691) (lf 3309923) (lf 1062946279820984368)) (node (lf 29140480991253) (lf 136904835915945) (lf 131954281152576) (lf 8781695115361749106744)) (node (lf 1144019871287689374) (lf 9224480056519836713138) (lf 138552693194836) (lf 1144019871287689374))) (node (node (lf 1171471) (lf 131956429430984) (lf 3293443) (lf 1540236)) (node (lf 57727112241161) (lf 16980353237) (lf 3383707) (lf 1099008062188847212)) (node (lf 134702591025317) (lf 16040943819) (lf 138554572243056) (lf 134702591025317)) (node (lf 5704851525) (lf 136905641205941) (lf 8855365006862502707272) (lf 5704851525))) (node (node (lf 117110136283269) (lf 729171) (lf 3457325) (lf 9002749779680795328532)) (node (lf 164933992316970) (lf 1013431976714764448) (lf 138549740404776) (lf 129753378816036)) (node (lf 11585104749883086422042) (lf 138554573168868) (lf 8855301933377975222302) (lf 11585104749883086422042)) (node (lf 99135164195684672269221896) (lf 17114783975) (lf 14966734898) (lf 99135164195684672269221896)))) (node (node (node (lf 13221568645) (lf 100949364644900102929432590) (lf 17114833147) (lf 792723703766319140)) (node (lf 1302559) (lf 6510288981) (lf 3490133) (lf 129752305074196)) (node (lf 12953460905) (lf 16443547813) (lf 2080894) (lf 129754184122416)) (node (lf 69823350956091) (lf 62129722695729) (lf 123157785346106) (lf 69823350956091))) (node (node (lf 10403029131) (lf 663625) (lf 1139548161054703804) (lf 828759097855115312)) (node (lf 15033958561) (lf 1810643) (lf 3506545) (lf 855781796473192498)) (node (lf 64325255864357) (lf 136904835899561) (lf 138551887888456) (lf 12752224318)) (node (lf 175926223028280) (lf 68727597867061) (lf 139654083887216) (lf 175926223028280))) (node (node (lf 13892837519) (lf 1744981) (lf 3391773) (lf 12751831102)) (node (lf 101716168319113) (lf 1040479) (lf 1294366) (lf 6567806592340562624548)) (node (lf 1515577) (lf 1941613) (lf 92369580261406) (lf 1515577)) (node (lf 125358554284229) (lf 9298276040563618513108) (lf 9372081032898448162936) (lf 125358554284229))) (node (node (lf 116560313360516) (lf 680007) (lf 3408193) (lf 8707628896098669903892)) (node (lf 16040583345) (lf 1892581) (lf 109963242962996) (lf 6789194546121779052586)) (node (lf 103916399583387) (lf 132507192090831) (lf 9298059819944828796958) (lf 103916399583387)) (node (lf 8560262142083443769540) (lf 13872496543863466164312) (lf 9396355080) (lf 8560262142083443769540)))) (node (node (node (lf 11074183301) (lf 8781650092566125297806) (lf 17114816755) (lf 1062939681409040420)) (node (lf 10551960982613777367054) (lf 8120967257) (lf 3490139) (lf 1098968479770247204)) (node (lf 102266662445202) (lf 16577781927) (lf 116560715481146) (lf 8707908135768241799218)) (node (lf 106115691405471) (lf 132507057660081) (lf 136352327729216) (lf 106115691405471))) (node (node (lf 13624270987) (lf 62128917192777) (lf 1139544861982818492) (lf 11812306992)) (node (lf 125356406538405) (lf 2056403) (lf 3375485) (lf 1098982773421408318)) (node (lf 101716973740181) (lf 9150666052579048063144) (lf 138552290541646) (lf 101716973740181)) (node (lf 106115691421873) (lf 139104933028083) (lf 8265042167208377647162) (lf 106115691421873))) (node (node (lf 10403094675) (lf 12544308436063486623764) (lf 3522845) (lf 1099008060846669932)) (node (lf 1400875) (lf 2089183) (lf 113260301500446) (lf 6789203550022498926628)) (node (lf 106115288703145) (lf 925805) (lf 123155906297886) (lf 106115288703145)) (node (lf 6912811079) (lf 9298262528114529304756) (lf 14161182740) (lf 6912811079))) (node (node (lf 253979) (lf 1777875) (lf 3547567) (lf 96766955749396)) (node (lf 16040419471) (lf 1990891) (lf 136351522422836) (lf 104465013653546)) (node (lf 9224227823600260169882) (lf 140203907735759) (lf 8855247895680004816936) (lf 9224227823600260169882)) (node (lf 1663051) (lf 136905641238713) (lf 765693309909024788) (lf 1663051))))) (node (node (node (node (lf 1204357) (lf 5436432453) (lf 9187586568371679461560) (lf 93469226926122)) (node (lf 10671579275) (lf 2023635) (lf 3457357) (lf 101165002326036)) (node (lf 7583703081) (lf 16443580645) (lf 1638472) (lf 8781451916583824146480)) (node (lf 105565801365684) (lf 17114718415) (lf 8855392010868080934952) (lf 105565801365684))) (node (node (lf 2617368583) (lf 663631) (lf 208915598835820) (lf 801734201555959850)) (node (lf 8191210140627843104910) (lf 15101272265) (lf 3490145) (lf 828759099197292592)) (node (lf 31339638579237) (lf 108807456308923179341512744) (lf 109964048269376) (lf 12617973816)) (node (lf 17114325179) (lf 16443662515) (lf 131955220676686) (lf 17114325179))) (node (node (lf 1155210) (lf 132506252353737) (lf 1148555359906676926) (lf 1062950676525318200)) (node (lf 1384489) (lf 9224371956932425629850) (lf 3506557) (lf 1071984265401319528)) (node (lf 103916265447589) (lf 15906726091) (lf 136354475212896) (lf 103916265447589)) (node (lf 106115557105825) (lf 139104933028053) (lf 8855446063959214129210) (lf 106115557105825))) (node (node (lf 5704425477) (lf 9003002018649834406036) (lf 3178789) (lf 6272631656766815633428)) (node (lf 7315267627) (lf 193520556818512) (lf 139648580960286) (lf 101166076067876)) (node (lf 136352328261812) (lf 131957302051044) (lf 9371783745845017919518) (lf 136352328261812)) (node (lf 1646665) (lf 17114800375) (lf 1062965522482430002) (lf 1646665)))) (node (node (node (lf 80273610948740) (lf 182526178623556) (lf 8523849851) (lf 129753110642796)) (node (lf 19059130388) (lf 1630359) (lf 3391829) (lf 8781695095570539806740)) (node (lf 4362477609) (lf 15906676933) (lf 1966192) (lf 8781478938181588418608)) (node (lf 138551351550132) (lf 62129856946257) (lf 105565196386356) (lf 138551351550132))) (node (node (lf 109960357789828) (lf 6510223439) (lf 139104664395965) (lf 1062942979943923754)) (node (lf 12886220958) (lf 614427) (lf 3342697) (lf 1071953479075741744)) (node (lf 64324987412517) (lf 136905372803301) (lf 113263120072776) (lf 8781713129760258621496)) (node (lf 1581121) (lf 2007157) (lf 139652204838996) (lf 1581121))) (node (node (lf 5301854223) (lf 696403) (lf 3408145) (lf 882809989965054014)) (node (lf 101716168335525) (lf 138553499295956) (lf 3408255) (lf 15839002732)) (node (lf 103915996881045) (lf 16040943787) (lf 139654083887216) (lf 103915996881045)) (node (lf 6778691653) (lf 136905641074869) (lf 9371873840927309676616) (lf 6778691653))) (node (node (lf 98966046916740) (lf 729159) (lf 3359035) (lf 90169885884436)) (node (lf 164933992316964) (lf 1013431976714698912) (lf 139649252048936) (lf 134151425392676)) (node (lf 105016045559987) (lf 1957999) (lf 9298023791147809767454) (lf 105016045559987)) (node (lf 128107132035271) (lf 1144050661371822310) (lf 1062972119954849848) (lf 128107132035271)))) (node (node (node (lf 10000375941) (lf 131405532717199) (lf 16980599027) (lf 801730903021076516)) (node (lf 10551960965571011592206) (lf 5973385289) (lf 3539285) (lf 134150351650836)) (node (lf 16174686377) (lf 15369543845) (lf 105565599039546) (lf 134152230699056)) (node (lf 69823350956063) (lf 13577312605488510795824) (lf 139650460008506) (lf 69823350956063))) (node (node (lf 11476770955) (lf 7584096337) (lf 1139548161054572732) (lf 855780695619387440)) (node (lf 3557105701) (lf 1810635) (lf 3408249) (lf 11946688562)) (node (lf 64325255864341) (lf 136905372803273) (lf 139651399532616) (lf 1044949475376562256)) (node (lf 175926223028272) (lf 66528306045013) (lf 138555109113976) (lf 175926223028272))) (node (node (lf 149538950479886) (lf 64327135043605) (lf 3440925) (lf 13154484292)) (node (lf 128105521160357) (lf 778271) (lf 102265185058846) (lf 93469494558756)) (node (lf 66524816023605) (lf 7584194667) (lf 102265185058846) (lf 66524816023605)) (node (lf 125357748953220) (lf 9298276040563618513076) (lf 1728652) (lf 125357748953220))) (node (node (lf 10671546515) (lf 679959) (lf 3473729) (lf 8560081965106489327636)) (node (lf 16040468623) (lf 1925349) (lf 113261777895476) (lf 96768432144426)) (node (lf 9224227824150620029082) (lf 16175194347) (lf 9371846796239801221150) (lf 9224227824150620029082)) (node (lf 8560226109437932765320) (lf 13872496543863466033208) (lf 114358336749576) (lf 8560226109437932765320)))) (node (node (node (lf 13221666949) (lf 8781650092566125265038) (lf 17114816747) (lf 1098968478428069924)) (node (lf 105014166282395) (lf 8120901705) (lf 3318163) (lf 11007164452)) (node (lf 133053390684339) (lf 15503777959) (lf 123157785346106) (lf 8781695112063214223410)) (node (lf 12953575583) (lf 1085498367919587536) (lf 138551351017536) (lf 12953575583))) (node (node (lf 11476885643) (lf 7584096337) (lf 14093884496544902529118) (lf 828760197366743090)) (node (lf 125356406513796) (lf 1728667) (lf 3391869) (lf 12751994942)) (node (lf 134702591025331) (lf 8855486620552901755048) (lf 139651802185806) (lf 134702591025331)) (node (lf 106115691421857) (lf 136905641320661) (lf 8855337977568157040698) (lf 106115691421857))) (node (node (lf 12013707411) (lf 12544308434414017740820) (lf 3359007) (lf 15838838892)) (node (lf 1342130966965346314) (lf 1826975) (lf 123155906297886) (lf 8707664933691781955620)) (node (lf 136902151184565) (lf 1024109) (lf 138549069316126) (lf 136902151184565)) (node (lf 4899528711) (lf 9298276040562678857908) (lf 14161313828) (lf 4899528711))) (node (node (lf 221195) (lf 1827033) (lf 3408201) (lf 6789203541226405904404)) (node (lf 16040386703) (lf 133056612319460) (lf 138550545711156) (lf 129753781469226)) (node (lf 106115557187765) (lf 17114734831) (lf 102265856147496) (lf 106115557187765)) (node (lf 647243) (lf 136904835801273) (lf 792714907673296916) (lf 647243))))))
set_option maxRecDepth 524288 in
private def p12667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11023fdc1ab0fa10f7e18981d687b30f7c17c83d88ff307fc10847f7855e0842179c415088d000600082f28f6f0c240eb47b580420c5c05f47778f561eb403681d68ed7007c0eb44cd86120752260c1e103e912ce008801504c912be16482ea877f0efc3bb426384a2098a256c2d10f6d117e168845e8953090c3da449d85a21daa018c2df00610096066802481370b5c04d421185a6084212ec24f04b90966127825884bf093c12f42e785a20b9a220c2d50881025e16b8096813b0b5c04e443f85aa10fa10ac2d30429084e1698212856712a4159445b8952116a243c4b3090d11b6259846c8937130424d44858982121224cc4cd093111be266846e88e311c425742f3895a0bca159c49d0565126624c82b28937126c159409985ae0262171c2d105c51df616e877c8ee310543eb475d85ba1dc21b6c14506d913460a2875c875b0b74268425384a60eb2177c2d905dd0bb616c82ec85d70b64175426b84a209aa132c25104c909a6128826884370b6c10d42f185b20bc210ec2db0439086616d8218843f0b6c10f422185b60882225c2dd0895110e16e8442888f0b7422340a985be02a2052c2df0149029e16f80a6888b0b74222444985ba11223e8c4150fa11ebe1f587ae8e8b0b7c3a240ab85be02aa3fac2ab066e10023bec3ed0ef912e61dd84b88fe70b64155824705e11e061dd844c8987131c244c4a9091112e612784b888ff125426341ed83b61d240f6847f090912fe1f384b68973108c03484c28783101420483c10ef112de16e84210f010b9616882e487ef0f8c207829907660fdc25b84c1097e108a1fac4b707e912060a48164882f106420b82fe88fb12e4240445d88fa11723f8c2cb0f7d1fbe20a879a8fdb10543f247eb8292061a3f4c2d90ee11f9616e837f0fc91e6e16e879a8fcf10543ccc2dd07ce1e6a232c79904e609c423247e58356111a12dc24f04b5098e13181d106cd1f8e16c80af05d91f863b9847484cf0a94133475187ce10120f5c1cd03d5127e034808e889b01a43a840018002127c22644558946130422a80908fbf060c35d47b583c21ed2227c773089d1256254849488a311f4228448b899a122a3eec41b03060f2421b47d785ba1f5a3edc2b1011d099e12882668fb3093c14c8069077209723ebc37f088d12c625984b08fab0fa419484008fa70a4c200833703c91f4616e83e70889099e1e382668f9f11e40dc446585aa11923e3c7c707ed1e3e16a878e8ef70ed43bd43c387860bfa3e6c06907721d423e5c45b0952131a3e4c411076a108a232c46501311eee16e87ba8edf1dbc0db47c7891e12da3c3c3e30f0d1dee168829d0ef51f1612781cd04b11f0e1c187c187d60fb417f47bf85b2091c15382ea88f711f423d448d8966123201cc0390f7b0abc04847bb882a11123d0c3d3059a10da3c1c11303711dae14e82e486c30d8420c84328997023c3b58782894f1dac2654267859a099a22fc47308f21334254845f094e1e8404c446b84a211aa3dcc3e907ca0bfa3dbc4790952129c172476f8ede132a3a0c2df034a1d023dac37d04311ece16e81a3014a0b1422247b1883e107417f4049802e01bc00680488f5f094c20e83ac8f5b094413347ab84a2098a3d4c4a9094d1d961a1839b0ec91e9e02f811c83c70204047403385ba06ac1bf8448806301e40f18292800700c400180328f4b0b740d584448ef30cbc3bc47a388be133423981b68f4309cc172479f87060e1417f479d87820f3417f479b86fe110a3a8c24f0ea10de6208842286e70dcc1bc82fe8f330b543cc478385aa1e0a3ccc2e5094213343c1c45f09961e0a3c8c2d90f2106d639f81b5094e12a423c479785560cdc204479589421e4e26684ca8f0b065c3c24791854a0b24176478f8882132c266847303691dfe16c877e8f1b07840fc478b898212fa3c4c2d70326020c04c44c38986124412e447f898211fa248c4b909211e1e16a840f0eda110425f84c1099d1e1616a840f0eda12fc2608461099e1e0e04c827b08811e060d384448eff0aa43b847518ea209723bec31b08851dee21182e50e971d2c25f477987ce0b7419482ff083e0dcc221477784a20f2c1a582fe8eeb0ef41e282fe8ee7130422a477185960bb23b7c4cd08e51db620784228ed71334229476987ce1d9e1e7831f854a101218ec31f063a0a4a3b2c30506cd012e216830d06d500fe01f82c6808f011c002804a85d30c4c1eb428185020a0c174446b8592099a233c46b08cd1d8e09f83a70241102e216818e867f0c1c19f440388060a0c2054761868a0daa21ec01d029e02fa21ac435057210f23afc31b067d0d1e00c80ba868b0d141a382c68ebb0e9c18a80bf000e048225dc021062e075a235c4bb08d51d6e1d381228eb30d4c02080e286db0c541d38123000e02fa1b4c36905ee0db23abc4cd08bd1d5618784328b9b08d411d82270b9907ee0ad84e8804b00940fd42e985b20ba422182c104311d4e26d84e10646138a1a6c2d905520bb2043c087001d07ee18c80c083ef07ec14081f686970d341a582c6891f13042474751811a1d3e24884b908ad1d3622a874b8982128a3a4c1ff04111346210844688cb110423284a909a11d1e0ba803f01c51d1603b808501551d0e183833a8e830224052473f85a20a5417240398472082201ac03500720b1a39ec0170089) (ReplayFast.packedGroup 6 0xd74105427586fa091442c828105d5025e16b81ff009e089c231809704ea126c230480183960ebc342433b860a0cea3e3c1970b6512362468492863b0c7406247b7839a14721efc2a108d60f7c36e47b386ba1e36086863a8f0b0be443547718eb20b1a3aac34901c51cbe0f887b6805b0bdc17e83d6805300a401645458a8a073429b43d585ee0bf41ea472b8e1a1cac1c9872e84ff09fc163474b861a0c3c13546ff8e960de210bc217109912c60d0884c88ef0ecc3b6424d86be082a10ec21d0442078412642638546098a1ccc399096211da365c1930b2d159e36586ff0acd1cf615382410f19118e0ff804f012e118c108473990661092391c48909691c6607182f7017d0e5e1ae83968e270bdc17d83408bf7180c2fd80eb0bfd1bfe0c986fe8873069421c4709814e02a415d88608e030ecc0e6837908fe096237fc1950ac11bf601d88648df701f43c244a985ba12a236ec2a10db9150605687b282a7054c2a046f98596201a25cc413032a2032232c41b03061e821f6c11b0f5d0fae14c84b886e7103c0cb8464842f0fb41f587b106e6111a01ec2c7007a085a25cc781056212e237bc1a1016d1a1615082c90f5519b63348685024e19b2379c0e501d21c32370c6350c8e039c31444c1854a0992121c24309811b761648264866b0cb419a46d985520f9c420437b86b60e5a0ecc30f03b10dde1bd837705fd1b5617d83668d97065c0ca85568b0b08bc11f858485c70a54171447188aa0b9a193c32708d311c423446c7854a0b341e387aa8d6f0a5c40246af8d961abc1ca86c6894b12c42524435861e0c4c21a458d88a212aa161c315017902de02380b70c9900d601a873c816f06140c082c3016e07140e381590b1a1a8e3848711025604a409387170cfa150436d43d1859a0f443aa87aa8b1b04343b8850e868f1dcc4014159830a13c205bc6d9030a1f4405b8169039102de36c86d50d6e06040c28415088e070c079858d016e0d1c30840b78d4615fc05b81590dcd1a8e36f816b0dc116362c686bf02d61a8a36cc6dd022a1b62370c729024e1baa36fc6fb024e1b5a36cc6b70f7606040c28287082a111c16e81c902ba0b3436c834f0dbe140a1a7c759069e1d1c16346df8dbe05ac37b86d7025e03ac380842d0dfd1b661668283004202fc17b86d88dbf1bf438980e501ce1bac39c883d0ca91b76438811503911b6616684150f820f443e384328dab1f4428846818e121b8c07587228cff19fc340870501ca1b7a340c0e701d21b62039c00d00e519fe37c86f301d61b52334c67f0d021b8409b86688d0304d409986808cff1c6433f81390db91f1e14187ab061e1f0235bc181030a0b0c35b47c3859a0d8c1e884328f7b0fb43d84039894612143b98038895f011c3264021803a008413243ab82ba0bb615082c905d9087e3d5821f0f590ea60e282ec8587047c1d583a90889017e3d687ab00be087e00f806e810f0dfc224844705060fb415c82650f5a0c4c3d8401b843e087414782c30155005e00b801b04c901e603b80a9014e01e4043448f888a1f0c223415d82ba21c221cc089014d07ce07e80aa80ef021403b80a4833b0674053415d83e6057428641f382ba10e40f982e50946123c3ec850a8873058c28841c18f7a082a0aec16302ba05543e381c5038202b443884d50a2212bc21c807d0a160ed414c844c895f144442e850b053212ba3e6c2990f9910e616587bb082a0fac21b882508711fa603c88008f8f058c288815510e2142c3e3881f0fd20a0c41f481f90e205740b1850b077201a4433881e8f8f01a41dc829910ba1f1a298c299053e14c240fc3d90d2d1ece40f82ed05060a143d9481f85760ae40d1881f10e7068c222487182ba13c2437c35908221092436c2a7048e0bc2435c2fd06cd21a60d08448900b0734402486782ba01c2159c2b3098d219607180fd083e112a431c35f0849218614282ec8a830074149c315017d07ce14e82990a8107be0f981ef0525096e0e6825a90bf11fc3b6485d87c6145242dc1cd0e91216612282ee8a870a9c17643b587720ed42a14857847e0b9a42ac84f03e901d6040809080e301d4003807090a7057c20148518ef2100a427c01503b121361bf844890970dfc1d6484986920daa423c3bb06f121160d0838708910c6e18d87b090870a440554841888a11243a88409083e107418d830705fd20fe0d087ba907b0c4400cc019017d209618683da8427013c412821290770ce420141d7861e075a41cc07d013107960f282929017013c405480584b2201410747498e92201412c482988a61d5c2458829012d20de18981d4906b10842254833855a082a418c7a905cd20be055805180a2014c007443b8836060c21d43c187ce0f02416c41510570f9c2214335866a0bfa414c2790421209e10a821304f22096157809690470d0c1b347c78f8e0972410c01b03ad207e14880a4903b072c03182649037082c40cc48708b11e9620a87a4805f00bc005806e902f06ac40ac4210889118e2468462811b1dcc242808d10270abc10444af8fb20ee43e34375854212ba101c2ff04060dd410c443f881e0f8c21f4811811202aa407c00d00dd20361f18440842f0d2c10b82049017076c108480985520bc2403c2a905d51e563ca82e4900b121c249480389460b8a400c077001d1ffe1f187fd881e)) (q (ReplayFast.packedGroup 6 0xffc1fd83fd04f102a61a083ef03dd029e0cf82df014e02a415d82bf058a14e41a78101022a046438480470eb20a3c110824b071e16242c2860c825b198c34c812d027204cc35286b10ec61a9a1c7c6d10d860e3c36742c1870e0b0225bc1a9011212dc1488814845f08bc02b46dd890e131443142d3816a10e20cdc11903350676044819c8567104416981ff056519ae36e81530d090fd6211878b07e919a601585f68c8f191c334812b025e19aa372c3e710d118b6316861a8cdb0b2c15487e280670f9c01946478cd219b4094812d0dc918b631b80e50c5918a630c862901d2191a360c2cd0f55113e0c0836880b3113c02c46bf803a053c05d460b8552100204dc315013518260a081710e310e6e16981ff09320e6a241c6350c320394314428385960a0c3f14463835a159c35f428385061fba19dc4150675115622a876e88a31dbc1f4c74d012509ce17282730f110e6e241820a85670acc437437d832a0df20e0c359047607020dbc195036d0d9607b81c88667011c30543138586100a149c2a90f7e091c19b87970592100c146831280430084149431383ea07e4189884e84070a341f282028653114402c42c386ea11ac342828b803e1cba0cdc19b039107a61f48329081101760a882c2805f0b3412886c7078e099c201831f0612007c14583e907ca017417f841703d10046008802e864f0f4c36642ab87ce0aac199840886370f9c3fb831b08890c6605480a705220b14439430588c60e92181c0af05d907a61a28432819b1e840a4875c81830c141cd8364804b033418c81e9060600941ae8326804f0c6401380c08c0f095c36043dd885a00b41b543d785fa0daa130c43d02a211cc1ee83d704c20082239c151052511c6304860f01ce181a220c08108e109ee1af820e849b07fc126409980fa02640db827b08e611d43c987730fb61102261c2cd04ce0f1c3638433003e075a225c2c905420f3c342844b0eed109e2618424841b116422e84870992109421382ad041920a604882b110c51f7616587dc80a301b40358050904f0f9c40b437380fa0dca3e5c7cb0ed909c622987730f26128c220827105c9209620980810b75015e084805690430424267480580fa065c04884530eae1e4c41c827b0ff91ade1af86b68e030a7c1d9885a88d301f4113880486970d2c19a444b861210020fcc2ab03f10c961f3870106990306060846906490b060d5805508960b041628221051e02aa3c3c3b30f0d00fe3ac8349007e038a2c1c3c9072f058441d4105821204140868582846308c41cb419d815a06720e0c09d098e116c24481c0895b12b40db481f875e1db23cac29d0f2a12e240dc1a502ed205605a80a48fef0f9c224474b8e9609ac3d682a310411f8616280aa8faf11ac34280630396206c049458d8b1a04cc096871a8b1b1a1c093868285cf1dcc25182e680af1dbc2c6805683e706a40448815075a0a440f947c3833e07221d3c3a7023d0d1e1a3807487870b343e183c30865125e3ec8069092e117404947d3807a210a011c2a300450d461a880e28e731dcc3c587388f47114c25e873983c60de403187388dff1bfc39f43d787ba13041eb4123828205c43658123001a1c62335c66b02621b923c7c7ff0a210dde1bb83a08edf08e417344b5906212d2366c2cd082a10ca037c6970e6604cc377405d80ba01ba365c007000a05c407182fd02451a8e023860e86670ccc19587b0872f122c3ab83968acf1b2c2b345a783421f5a250c29504b9096e14b825a84f31f543e941ed824a1a8a0a2c22503d903fe1f384b0813705141d383dc809f013c117809b05ce0644250844b0eae122c1b780fe813708bc173809b0941069e0d3883484270c541ee40c38186036a04ec40f0849026e2458757009e027404d82790fed080611f822f0b4d0006100800081ff03fc1178212872f013c4134215821a0e5a07fc2790429036607f80d88d3b1a7407586cc8e871eb413582a309750cee3be833b0e8610ca365c1970d951d761e9846a8e8f069c3ae82830f751ce61d7846a8e030ae422245c3861e0c343d545bf85721e6a2ddc35f047b02443e58424845316ec11e82290b8516ee2dd822d0b7d14e61a487468a63065c084807d099f06dc259c7e101210df63b784b88107020c286807d053a1154172427782aa1e3a13ac113036d025e02386108107020c04b84cf0f16103c4314083810614520e9c4750f05008e0e984b3002e008401140998f460262041c2ed0e7221b44018083043309d41be8245056e0ae410c828d0885020e13b80830a7109de298851d0a320ecc13b45398a6214e4380852e8e7301f428783590476024422c845d090e132439c481b83fe2064104480d831e1aea174c1af1019099613282e90f5920360c486ba90171f2c048473d83961cf2402c04f03fe20a4048444d85320ee4226480190360242226c07d08991ffe0ab84f08937073424d445188a2125a108c1ff0421126e14c8258891b07fc1404461848a0dd20f5c23303d50b5e153824105d508161a9820484ef147428d81cd100a123412c4097832e1ffa041c04f03fe0b5c04181930822026c04b846104ee126a108c22704210836400820c900b08d40ff880a9007069c425446b854211aa39ec0630db90f7e150801707bd078612081e1054e215439e4463861e0c140fa42818476) (ReplayFast.packedGroup 6 0x79604482df0352205c16e83ac81531b7405441e3810210442dd417b85960bba0b6c12b0c3d05ae0b5871b0dc604d4392416b85ce1b9c097873282870d8c36387b9003e1fd40eb4139883605ea099c51d024a1462074c7b70a310036124800d000a0b3410f80e90546075a024c0490e9504760388417078503ae11981cd041d00de0a18036816f04342a74021859a1ed401086c0806b02dc01a851481d30b3413540738bfe039c301403580e606042818159030a00d43da808103321354056850d01221dcc251849d0a221b1c0b6850a81bb011c30240738302056428180810826061401a81bf01ba01cc28640dd8f6a19ac038850b00d2011c300407384e2024201ac03502b1010e0728630806f0bd430a80e90c4900d601a8181030a1e9c01b4035806a03740e381c5037e01cc075867f0bd617b43228431008503ae0b586eb02d6049c0f24035830a06040e2811d006a01ce2c682790cdd00d60c08185038a0474099842d085210bc0e3807104a203ac01a8181030a071408e8133085a01cc31040eb823a178409c80eb0bd2049c2f741398bca049c2f141338c8e01c412482cd0eaa0d4421940dd8302140a039c1c70302061409c83a7024e1a02037c31b0c6d014e0028072808710ac01a4037838a071c037842d006e17ec3108133068218d201bc185030201bc2168139038e07140298127026603740f680370086001c3ad868281bb0374072833c80a70604037842f085210b409c81c7038a177c0f1866f0dda178409480e70d021b5c02987708273071c0e283410e2101be0e2806f027204d409b866e82731a1c09c86e6868f0ef41e2833906ed0d0639880eb0dcd006618a801885fb004c05d411d823e047417e800d01c50cf619e81330ce603a433c433d8de61bd20f6c6750ce603ac33341e38cfa07b409981370db60db438b416d84aa06140388413038e07140df806901021a24343867d03c606642298457067a11bc248816d0942143219ec0ad09a905b609a812b0cde05b40738605107a1a5218dc65301d6186a18cc62101d6197a184c6cf038e1c52005c3e700161112129c11b04a50c1e183855480c3018443743078afe104403e85ba85f70b8c03483e885ef128c3b742f5828618ea174c45b0912204c048420b841602420d9c4b303650b9e093812b0ddd02de0df80b685bb0a1c3e9403d807a02aa167c163066a100a15fc6850ed611aa144c245101109fe034849f04fb1d3c12d426585ea1b52118c3bd04a50886188843c843b0b9c049420b855e0ac4213820a83df002c1108288801707640d083e7108a1fdc005822109e207bc10e80810a160994286422183b20684118822107ce1fdc422800b0a15088627881ef043a02041108063011e117426487c90a21088620e84150572088413e423183b213c413f821d04aa09f40d0808107ce1fdc422836f093e114c28482bf0462143a102c41d083e1f0410242bf8a8213520b5c16b0dbd0af6040880b06f10ab6150821e84ff076407f821d04fe107410e81ef082a0ae414482190442018c0f18459090e02a4284428983de103427885110ef6143213fc4f104fb144404087cd0a1509e637381290dc507660ec850484cb0a543c0424d80d214aa124c005101d08561528214847b11a428d421580b60f2c200406180c2131a005c2a5070a0f9c20e82c505720b743cf83bf00161eb20f2c729038a1cd20e8c5c30742016e18483070f55002e17a82bd0572087c3d5800b00b607440f241d989e2105421081af0312085439a81af03b206ac05742218542099210ac215082a10840d7818902ce1e3c393421583de087410a822108ba1324423850a8443020424f850a842b064410a82b9054a08f411082b90f5a06bc162821f09aa016c40a423d8796064420e879f0fed08863d580c906120c6a10ec4210a05085621081930a0508163cf844883e311a42d441ef882a144a0ecc421082a0ba20dec1a5105d068e00a81d882d309f413f414781ce18ac21e85fc828704b430e80e50c5d04b607380eb0c25049614b87c482330ecc24d411584720d1a07ec1a3063103ce05e860881930f9c30540c18686030205ec1410d95029e0208204814b08ec10a407985920f7a03bc077055e0ab411e40778416200424382b1098a1092030c7a910ad014e0a1817300c21d6a011c02300ee031c029804700f1014e0a3805280f301dc01186a103861a7c064863c80ef1f0c3ac81bd01e601dc071811901e20d24384821d00f1028e1a4804a80f3092c1c7850e80ef001401d807880a702f405d82f7000a038a011c19f00ee029c07e803b00aa014c07880e3001e0d240518023014a04940c640a5833e029c07880a310e20722011c0a5039205741668023022a09241d141158046092c2e680470cb102961d581c88147029c01d80e30692067c07880fd01460bec17b8077039204540af812d067a0294287411585ee02f408a877f0319045617682fd05f60bdc1ed8115025b21b438983a0822b0cf4052858b0b0e15f41dc869d025902a6113824c814b1abc052839107261b12052c6ad071a1aaa051c0a70076038c1a482fd05f60bdc0cf805506a203c407e8759014613ac125838e8147169c02a805303920e8c1d082df014a0a1414480a3058e02a41a0816903e206140a58269059d02a619b8248814b0b7c05282bf0152))) (q (q (ReplayFast.packedGroup 6 0x10416487bf0a2a103c281819500ae0ebc15e40418066004428a8503032a1ce423a826a806706ac00583cf05860322013c0150b5a005400782cf002206bc0198027031212ba013c5af0b2602040ca82bd099e0ebc08783970b0100462898041004e0044027405785920aa415f805b042a100c1f0827680230b24403822300ae06bc0d28011075e1db4263845b05d21cf4049401185921efc154846b0d0a0ab415f801109761d1402d85c30806059408b80d90741015e16487bf01120f3c225846b052201b403581bc809f013c0134041804e015c2d682a900b2169412282eb056e010202cc40f0151015e013804f0b5901060d280550466086a013c8270a29003e00a800f0a1a0284285400f820a003c0208105001e009c2ca8081104100e63b7803908a2128c0e580630f16207c134400f802a003c02c808500ae028636381cb0071015e0d7808500ae16ca042c7fb0ba209e42e24059810a09e400780590b2d00e601c876e810b003c2d9805980b206bc05a83e700660b04100824b03161ae202cc0330109003e00a805901421b1c133801f001e06bc12487e903b5028600a8059104e028411c82a50ede114425180630ee612143c58091055e0ac410481cb04d20ebc21185b88143209c2d940858a1e01dc2d84059904e16ba020c5030a26103c0ca827100e900c613383c7059a094416f80890836016421983450286098a007c2df059a0224128841b058e099c363801f078e0a940c1811b087601ac0eb83450b861ee417f80310656003c2038041027a04e202bc415054a0b341e382670ea210dc0a4805680b3106c261405783de0f9c40b87a708860a9412882df063e100410f87af02ca02141a54015802a1442027c1c10a1d00ae03e80810ac9005600a804f005606bc33681b6809f00540d7802b0cda02c43ef823f0a1900ae02780150a2a1354402851280530dcc2894027832a165200ac057045e005401387f10052140c040827e80531fc42c181090a0e140c274802b00b1009e3f887dd0a0e0bc4069401580ae08bc02780150a2a009c14981550052140c2748081032a043c0d9402982c203d2013c2a9004e144c01483af018e055420283e10a06065403a84a70ff9009e05080f4802b015c1178027002a03d628984f100d20eec3e5809281a709f4049401581120aa412a80d30526091c3df81610572005409f814b1035034e05080d3075e00a429a84ed046a0494087802b0651034e0508255018e0554201832f03aa032c0e685068197011c32b40c78a0e13a40e68235021e0ba43e740a185520ce41cb8161075e0f3420481e9005214d414b81cd046a1d2407a853c80531db428384c7092a0492013c057045e0aa41c5804f04aa06bc2a9802900e20acc28080930776114c22b848b0922097412d825f04de14dc0e581cf0526091c19b824303ee059429f80d3018e089c1088671004e1a2a014c08905520b7c12a8029075e0f340a282930fe6091c3df833703c204fc1fc8161029a052c15a82b90a7e13bc0bb8031044e028418e87370dd2032c37841458552095429b8545028a0a5c11a833902c21d2420481e90a7e03d6122820280530aa412a8397028a091c00ac33708020a4414681f903ea00540d18029074a0e7c07a8810828b13bc12a85370a8a000c14b82350056051429f82450bed08fe17883e90e7d08be08281b78a1a1cfc251877302f301d42814105835e0b4c02680550a1a08bc28440f1845e14fa02bc50f05ea013c02b80f104aa01c417880dc81e314543ee80e18a06020419240578226013c070805701e208fc14a8113095a14540cb82fb09a503c602784df0a2a0c6c27c4057809e06dc0d780b508720134286823f00ad038602780e1022614542868295095a065c26a40e185ea06bc05a80e1009e06da070c41b030610e43a08089034a05e4142829101e20384082411b88360f9408d8230836f143439f84ab08f6140c0db851481c3106c0c183c904a605840bc840701c20cd2192c19510410c6e0cb806901310bd6289850f0382013c28a41b7822606da159c0690a0109ce202833f081108ae42f825c83b702240d288148283076c112848b0ff1037e0a08036809f013c28840b981be119c05c4105835e041435441a983520eb20ecc449088e0a443f041b9902e06a41488810836b06a4044817c809f013c0da82a907ce06bc01985bf0fc506d602781af03b2013c1f381b902aa21340c881b483730f9c027879b083a06e442841d983b21e620dcc3af097e0f2428685130dfe140a0dac1b50a19013e027850f037206bc057834d057220ac19280f502261aca0dcc1ab00160f9c08982a9088a0ae4175822308920e0c1c2836f0db21e740aa80c903720c841cc404f8456013c28684d504e6140a027c3e70842069c1c3850d09aa013c284422b87ce205c287850301020f9c16087fb049e14241598512845308a42e382290b7a08a411585c085e301a4278427f89e209fc283405980ea08d402c419380fa064c26742ef815e150a173c41b05960792052c0a50e460a02041c095015e020a120c24105e10b3e03b850e85470a3c251407786b208ec03b428f8f161dcc414427984721102139c0810122114c3b98757094609ca0e4c035039109d603e845f04d709d428741ed87ce1fdc2228385070610740f64233851e20420f6c79d059d) (ReplayFast.packedGroup 6 0x12e1af86610cbe0f540254083889a13ca03fc00f0add01e61f382a90192052c204406d801e15a2031c5250332139202cc3590139002e429800a80af0934279405586161d7a026c2a7048100e60a8814f0e8500be17c83d6803f143428a801b003e01340ac84ae803f007c03e802f09fe103c2dd402f8072011c326818d005e175c15482d9059201643c883a90c42071c32581270c7a191418c81730b861d8201cc4f100f2011c02c82ed0c9a18840e281c70c9618f409a8319009e198200fc01f00aa134c0ac803880ab007c026c057005f142c038806901b9007e02a850b00e2007c0268369005e1b3c030c35d06be1532026c0470c9a18140c6806909fe134c20780ad033a218c4368289009a12f427a814109ed007e285807107b201840368369003e13fc27e84fb06ba0ecc023865c803f0da40348063003e0d74349406d87b201c4285886d00da13fc27e84f508ee11fc08c40798a160f64038806d80d21a5c031c3bb076a154200fc54d003e152a030c0ad09a613941f584e2805f02b401784e480ab0bb41ba80ad044613941af80550415017e01a877e80af0bb401a84ae80ab0d7c1064045801e1672020c4690b3100f620784110b9500e605686ba8053003c2cf401b801e141200bc2df007900561d0850e801f003c00a806309461dcc00b801a801f005403184a30ee6003c00dc09100fa1352007c039002a1e54281800f0209005e00a806309461dcc0bc800f035e02d421c804d00aa12dc07840158a1a003e00785310052005c0898515001e005420a801b00fa0e1c2678191088d006e08980950326017a00bc00f012a00540d785150506143a007c00f01c2006c00b84f08037006c00a400f8a2a010400a800f00ae0b2c0d780af05de0cec0224057802a10540d5844706de0e1c287850903fe0292022c7530d91010600a8415035e1f941414029802a06bc28a874705ce02ba00dc183095d005600d8531002a144a00fc299076608aa00ac4d50072006c1f1840f002a142c14c83b307ea1db4263849504b20c0425e8793087e1314236845b064208ac033808d0f0e06c40ca815b002e07ec014801f0a1d00a60e0801a803f140c1b78061022e14241d0837106aa024407780ed00fe02e200dc513003606bc04180388037144c28a801b09aa007c1678039076600543f282b9081a1efc21184c708b6125403a8132803f200c167401b802a142a00bc039002a125c2854015802e0054020810b010e140a00bc045003d005600d8029035e005c00a8514802f006c00b802900ae1452022c01b002e00a416482a107a61eac3ae806d04a20b64044843b068a098c0eb402989e2010401c815705420b2401440418a1e005e15082c900360bac11184610072005c3ff850907a61f5a00bc1af001e006c02082a105921efc00b83d30eba1eac3bb8435008e1fac325401785921efc00b800f035e059c325401785420b2400b8045049201e2020c2a105920bac230830304a20b64044841b08ca0b1c0b380470042029c020408d87ee00e2043c37d0071021607d86fc80d710840da4063893a00e2007c3f1001d016e18a8260809f0c341ee4033844a1c02017c07709c1006e289801b005e140c0198038805f013c28a401b80b6013c00d8515005e135200dc515081e069400d80a90a1101860d2801a80bf08f42ab404f80be016c0d7804f0605017e01c81ef05920fc40d7830303ca06240b387ff0e4d00ce01984b880b70b3c289402786be009a02cc7b50cd5015e176805185920a8412882d9082a0c9c1e8836710460d1404f8446802306ac008404f83560dfc043805103b10106241839d0c5100e6007851080671e4c3d140318292052c235401b80aa0e04122801a805308ec3c1847508f21dcc014402f80fa065c37d840f075e11ac03184ca80530ba440e8092804f0834048401587a61a143ae806d05960c9c17781d680230814247400f802a003c00881af0606142a00fc1af06050046007801f004e00443638267054a0f1c3ea82cd06c206bc058802f0062017c0a183c3023a106c18b81ad0ace00a4278402f835e11943f3846280531af434d812f0d69009e007801f002a009c014802f0a1e099c0318237043900be017803184ce0f1c16682a507ce1f4441684150d9a0854200843706861df4018823105fd00c60b787a6804f009c01884d504ea065c28a403187ce105428582670ece05243d04027804e16ac017c55d0f8e099c031850f0b66042c04c4027882a16ac13387a102921da200fc01f001e06bc059880c803f003c00a8027003d00a6018855a804f009c01780290a1900be013855f0ab60a9401c855c804f00bc018802700fa1152013c0270b6500c603e84550b5500be2ad8561004f0f3c15283e7005e1f54013402f854a0f2c1978400804f1ec43cd401f8a1a003c00f84d50a260dcc28a401f8a1a004400f85130a1e0184281401f8a26143c1f381a7070e0dbc00f850909d208b425a811106f5007e0b082a507ce0f3c20381a707060fb419a4011802a142a007c015035e003c00882cb0a160f1c3638031004e1efc15f8435003e061a013c2670d8e072c03186f9044600cc01781550a1e02340e9401f84ce1b1c00f80268067099c363801f035e009e1e386f905521cbc2008403019a05842408419086a1ee2008c513001e009c00a80110066)) (q (ReplayFast.packedGroup 6 0xc2278785023e0da40ac842d007900361b48431085a00e4001844f0f0a047c0ac800d00921d5401ec16b0386002a01cc2210e8500de0cd802880670cb406140278be617c412b85dc801f003c2828027006606042574027804e144a019c2790a0500c6001840a8057000c02740298006063200fc003031d006e0018186802f051c0964003801e000c0c285048007144c00b80030002009c2d94017804e007c013817f000220942ca400b8c7a010c3104003801e141400180ff00561414001815f0ed2142c0bf801b0016005c372836f07ce06842228845000200c429280290a4100c6155822880530c1c0838028805700ac000850c80571414001815f0ed2144c28582950055002e282800307ce068422282c50dca0e0c1c2815f02fe006c01882ab04e60a1405580850f3a000c0e381a10dca002c0608055008e00da018c1a106ca03f2014c2e3094a0dea00dc01b0052000a015c2e509461e2c437850e805306840f6401b831612fc007801b0006167a013c28f05ed006e00780030b3a006c013401f801e007a013c00f0006007e000859a802f00042ca400382fe000400f85230a8e154408a808108220b4411c835f000609b414d8091073614cc22980170a75007e0bf8001003e1524292829d0229007e00d800103c6147a00dc2a30939000e1b4804706be183c001850e802f01640fe84a880070d6c0e3878c800300040018011806a025a001c04700360da403140018052000c000877f0ff602ba000c001001e004405782ed0a16007c0418044802300040148003002e0a840f783d10021005e000850b000600a40d5803903de003c16582d90f760bcc16e807b011e115c248858f0fb21672000c0290002000c20a82cb004d000602280170a160bb40268000802f000404a801b015e005c16581830a86012a000c0010a160c0c176801b00060144014c01b002f0b3c01440018036003c00b856d047600ac16581830ac601d422b845908fa12442438001050201b40ff8060805701dc03f401f801e136200bc02b0006007c015800300361054165800f0f4a06ac148828705e6005c03d809108b2121c296848d0a5100ae00d80030316011c1b481b9035207cc07b80df00d5006e001805f003600ac03e803300620104285824f030a05fc0018219007a148c29d855100ca14ca015c01b006600c4020850b049e06140bf80030a8208642b2802b0af600f42bc857300cb10441af8225073500ce01880410a160614001803d0066086428983b308d214bc11a86b68067142c2a0821909ba139401984da80830194018403d807a21b2018c0310316000c10c800f0082003c3f684d880cb000c17682a10592071c1bf85a7096207443de401b80060aa400d807880c30b5c2b5405f83de00c42d3818680af043438a404d812a02ba01ec7bf0572000c12382a7038e06fc2228217051a0cc418240319006000a013c079105a0f243b28432803f06ac1c382f280370f043bc814b02761eba001c2e1003e000c176850b003607340f3806e8037000c01e80271012017c033806506d21a8c1af835d0ba5000e170801f009a079c00d81c7038a00f403380270062011c2858057039a18e4273846900fa000c05b404d8036071c0e2803d00be009c023804d06d21ecc2da404d852614da01ec2e1003e013403e809108b2121c01e823500d2017c01380310a160734030820e809b00f402682e1011a0bb428581cd003e009c043801a811b01a400d81c700be019c02383690f66138201ec069009a017c033808d007a168a046c57100ee15d2043c15f00ae032a037c2ed004e006c0af8057066501a6037804d004e006c034807d08d2000c2858375048a1422001c09108ae124411a8255024a0ebc0468509000613a4122866880d3006c037805f00ce009c17084e5010e08d406981cd00d2134c0bf84d700ea206413d406f804e0134033806f0512156423485a0811b057441d406f85c2007c00d81bf038a013416a805f00ce009c0bf8031008e142c02b824f09b614d428c846900ea066429784530c9e091402c82070ca1017e00d805f004d0136026806f00ce01dc01e84e0809b009c046877f009a07c4033808d004e1dfc272408d80de006c01a81c70a9a011c1b487b2810f142c018801e80df006c013886d038a0a4a02cc41100b1019e00d80ad012d018e030865e80b3020424c4057906e1334201404b801e14b4293851706ba01d440c80ea807b01f4048845d09920164287403180620f3c189403984aa003c02b402785c2007c025801b007a0bb40df8035038e02b4164817f007200ac023802705920a842bd85d50b920664033404b85c2007c00d803d05da0b2401c81c7038a011c32586210c7a012c072831900c6028c31840678c5a01bc2e1884880970dd41d783f30d0a11ac145865a807b0b8400f80470c22019c00d804b02fe00f4056802b0b7501c633286070da5019e00d804b0a16019c03885b7006a011c0ac80690bf1019e00d81850aa1019643682450aee11a42e74063808e1982025c01b00960604165803502f6142c2a1822302b21f643e68493055e020424380e90411012e285804700c6012c2a94063808e142c025801b05c2007c023817f0c2202b40df80630ca9012e1d9804a80030c8c14f81cd01a607ac09280eb0412019c03281dd03be0edc1d883570001) (ReplayFast.packedGroup 5 0x12bc02380970002071c00380028003000404b4003800618f2000c0010169000e0818319007a197c3268003001e00143da86610016002432b80bf05f20c2c091865b0c8a04ac325803f019e00942fa4009801e0074004400b801e000c05d86bf001302f40164007812e011c25781c50c96002400584af000602fc0038097006a00bc110800f008e048401b400b8622002600480470016025c02381c70c99002604b804706920024008836b0622193400781c5005205c401d80230c31002605184ae800b054c00180050036002404d8213001e008400c802f002d002600d801f0012009c00187b502a6130415d8031000a00840aa84730026006402e800f0672036c268800d02aa005200dc027000a00840aa84730026000c00c805d001e054c216801b09a200341a980328037006c2178429085a001401080030032054c2688155001e00340158175058e17a409485da803710b4013805d00360d1c004402b8bce04a42ec4027800a00840a9802b001e00e434a4017804e180a00ac0d10029001600283550042000c00c800f02a60c542688016800b11cc00280f30042000c00c8153001e00de32281290c090086001801908e6004c02e8021006e033c06b85f500061ed432f865b0cae00960128622807b18c4073865e806f000c00c864a806700cc3ba401581f200f400a4031806e01740228030804310b401080430082011621682b9003e00a40df80a309a205f2021c0370062017201bc42d06d100c6216802b0062058c01b4021857600842168041805e016a010c04108e6001c002804302ea022c014819f006a00840e440438006006437081c508e1010600180190082000400d80b102ea11c2020c089003500fe06a82fc8077008c01d403d807a00fc3868705025219e201fc03f008204a433d838d0ced0106385838d0e1d00fe383838d0e0500f601e8391072a1a3c38f81290e5900f6395803d02521a341c98690807b1c741c98720807705b430b400f801e000c0008590805b191430281310cc1004600884ae8047008c324812f0c7d008e09381350c85005e01186270252005c339402380e6039c094863280430174067815d02c611cc003800502a6000c3ac80e306a2008c016842f0042022c0b4400d8dc21904094800c8073000c09b873b0032197a013c1290c81003603986748013143c1ae8009001a143c1ae800900ad0036081830880130da4001800d0a16002411087b5006a10b40384009801a142c001844f0f0a047c1b48159085a10c4215826500720d243aa83670dee002401d8053061e191c0e181bb02ba03140808389004e0b6c01f4039808e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12667 : (runProg 6 (evenMask 217) (s12667,get4 s12667 0) p12667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h27 h30 h64 h72 h76 h78 h87 h91 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4073 u12 12) u27 27) u76 76) u91 91)
  have u81 := (R (R (R (R Z4074 u12 12) u27 27) u76 76) u91 91)
  have u33 := (R (R (R (R Z4075 u12 12) u27 27) u76 76) u91 91)
  have u97 := (R (R (R (R Z4076 u12 12) u27 27) u76 76) u91 91)
  have u14 := (R (R (R (R (R Z4909 u12 12) u27 27) u76 76) u78 78) u91 91)
  have u38 := (R (R (R (R (R Z4994 u12 12) u27 27) u76 76) u91 91) u102 102)
  have u6 := (R u22 (R u14 (R u8 Z261 8) 14) 22)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s12667 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u45 (R u38 Z1899 38) 45),(R Z3099 u128 128),(R Z6909 u6 6)⟩,⟨(R u45 (R u14 Z628 14) 45),(R u107 Z2228 107),Z3654,Z7246⟩,⟨(R u87 Z1199 87),(R u49 Z2525 49),(R (R Z4990 u12 12) u76 76),(R (R Z7632 u64 64) u128 128)⟩,⟨Z1549,(R u87 Z2823 87),(R (R Z5357 u27 27) u91 91),Z1549⟩⟩,⟨⟨(R u65 Z71 65),Z2048,(R u109 Z3147 109),(R (R (R Z6945 u6 6) u64 64) u128 128)⟩,⟨Z756,(R u107 Z2269 107),Z3758,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1304 u81 81) u91 91),Z2628,(R (R Z5008 u12 12) u76 76),Z7727⟩,⟨(R u87 Z1607 87),(R Z2888 u128 128),(R (R Z5673 u27 27) u91 91),(R u87 Z1607 87)⟩⟩,⟨⟨(R u65 Z239 65),Z2080,(R Z3234 u64 64),(R Z6988 u6 6)⟩,⟨(R (R Z960 u17 17) u27 27),(R u109 Z2325 109),Z3875,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩,⟨Z1338,Z2678,(R (R Z5042 u12 12) u76 76),Z1338⟩,⟨Z1657,Z2976,Z5733,Z1657⟩⟩,⟨⟨(R u65 Z449 65),Z2195,Z3462,(R (R (R Z7036 u6 6) u64 64) u128 128)⟩,⟨(R u87 Z1083 87),Z2435,(R (R Z4933 u12 12) u76 76),Z7442⟩,⟨Z1454,Z2762,(R (R Z5257 u27 27) u91 91),Z1454⟩,⟨(R u107 Z1815 107),Z2999,(R (R Z6348 u64 64) u128 128),(R u107 Z1815 107)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R u38 (R Z1965 u6 6) 38) u46 46),(R Z3103 u128 128),(R (R Z6920 u6 6) u16 16)⟩,⟨(R u109 Z660 109),(R u107 Z2234 107),Z3677,(R (R Z7271 u64 64) u128 128)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R u113 Z2551 113),(R (R (R (R Z4995 u12 12) u27 27) u76 76) u91 91),(R (R Z7642 u64 64) u128 128)⟩,⟨(R Z1568 u78 78),Z2834,Z5408,(R Z1568 u78 78)⟩⟩,⟨⟨(R u65 Z115 65),Z2054,Z3191,(R Z6961 u6 6)⟩,⟨Z775,(R u107 Z2274 107),Z3763,(R (R Z7334 u16 16) u30 30)⟩,⟨Z1310,Z2659,(R (R Z5014 u12 12) u76 76),(R (R Z7747 u64 64) u128 128)⟩,⟨Z1614,(R u113 Z2934 113),(R (R Z5691 u27 27) u91 91),Z1614⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z2097 u72 72) u102 102),(R Z3262 u128 128),(R Z6999 u6 6)⟩,⟨Z990,(R u109 Z2356 109),Z3879,(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨Z1345,(R u113 Z2714 113),(R (R Z5049 u12 12) u76 76),Z1345⟩,⟨(R Z1676 u128 128),Z2985,Z5750,(R Z1676 u128 128)⟩⟩,⟨⟨(R u14 Z478 14),Z2205,Z3506,Z7191⟩,⟨(R u22 Z1102 22),Z2479,(R (R (R (R Z4940 u12 12) u27 27) u76 76) u91 91),(R Z7455 u30 30)⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R Z2784 u86 86) u102 102),Z5268,(R (R Z1463 u76 76) u91 91)⟩,⟨Z1853,(R u107 Z3033 107),Z6520,Z1853⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2018,(R u45 Z3115 45),(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128)⟩,⟨(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46),(R u107 Z2240 107),Z3710,Z7287⟩,⟨Z1219,(R u113 Z2555 113),(R (R (R (R Z4999 u12 12) u27 27) u76 76) u91 91),(R (R Z7651 u64 64) u128 128)⟩,⟨Z1572,Z2844,(R (R Z5593 u27 27) u91 91),Z1572⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R u8 Z2059 8),Z3204,(R (R (R Z6970 u6 6) u64 64) u128 128)⟩,⟨(R (R Z826 u76 76) u78 78),(R u45 Z2311 45),Z3829,(R Z7341 u16 16)⟩,⟨Z1317,Z2666,(R (R Z5023 u12 12) u76 76),(R (R Z7765 u64 64) u128 128)⟩,⟨Z1630,Z2949,(R (R Z5700 u27 27) u91 91),Z1630⟩⟩,⟨⟨(R u87 Z340 87),(R u109 (R u107 Z2129 107) 109),Z3399,(R Z7010 u6 6)⟩,⟨Z1019,(R u45 (R u43 Z2383 43) 45),Z3885,(R (R (R Z7396 u16 16) u64 64) u128 128)⟩,⟨Z1351,(R u113 Z2725 113),(R (R Z5054 u12 12) u76 76),Z1351⟩,⟨Z1771,Z2989,Z5856,Z1771⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R u43 Z2213 43),Z3613,Z7209⟩,⟨(R u87 Z1177 87),(R Z2486 u128 128),(R (R (R (R Z4979 u12 12) u27 27) u76 76) u91 91),(R Z7533 u30 30)⟩,⟨Z1497,Z2801,Z5281,Z1497⟩,⟨Z1875,Z3052,(R (R Z6650 u64 64) u128 128),Z1875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2043,(R u109 Z3139 109),(R Z6936 u6 6)⟩,⟨(R Z747 u16 16),(R u43 Z2245 43),Z3733,(R Z7295 u16 16)⟩,⟨(R u87 Z1236 87),(R u49 Z2579 49),(R (R Z5003 u12 12) u76 76),Z7695⟩,⟨Z1588,(R Z2865 u64 64),(R (R Z5665 u27 27) u91 91),Z1588⟩⟩,⟨⟨(R u65 Z227 65),(R u38 (R u8 Z2064 8) 38),(R Z3208 u128 128),(R Z6975 u6 6)⟩,⟨(R Z907 u17 17),(R u109 Z2316 109),Z3861,(R (R Z7364 u16 16) u30 30)⟩,⟨Z1327,Z2672,(R (R Z5036 u12 12) u76 76),(R (R Z7814 u64 64) u128 128)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z2962,(R (R Z5707 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R Z2176 u46 46),Z3455,(R (R (R Z7026 u6 6) u64 64) u128 128)⟩,⟨Z1038,(R u109 (R u107 Z2409 107) 109),(R (R Z4927 u12 12) u76 76),Z7423⟩,⟨Z1428,(R u38 Z2748 38),(R (R Z5249 u27 27) u91 91),Z1428⟩,⟨(R (R Z1782 u97 97) u102 102),Z2995,Z6218,(R (R Z1782 u97 97) u102 102)⟩⟩,⟨⟨(R u107 Z556 107),(R u43 Z2223 43),Z3618,Z7234⟩,⟨(R u87 Z1187 87),(R u113 Z2508 113),(R (R Z4986 u12 12) u76 76),Z7584⟩,⟨Z1516,Z2818,Z5295,Z1516⟩,⟨Z1888,Z3082,(R (R Z6901 u6 6) u16 16),Z1888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z1930 109),(R Z3100 u128 128),(R Z6913 u6 6)⟩,⟨(R u45 Z634 45),(R u107 Z2229 107),Z3671,(R (R Z7247 u64 64) u128 128)⟩,⟨Z1201,(R u49 Z2528 49),(R (R (R (R Z4991 u12 12) u27 27) u76 76) u91 91),Z7638⟩,⟨Z1552,(R u87 Z2828 87),Z5378,Z1552⟩⟩,⟨⟨Z87,Z2049,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z6958 u6 6) u64 64) u128 128)⟩,⟨Z761,(R u107 Z2270 107),Z3759,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨(R Z1305 u81 81),Z2645,(R (R Z5009 u12 12) u76 76),(R (R Z7729 u64 64) u128 128)⟩,⟨Z1608,(R Z2890 u128 128),(R (R Z5678 u27 27) u91 91),Z1608⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z2081,(R Z3258 u128 128),(R Z6990 u6 6)⟩,⟨(R u87 Z969 87),(R u109 Z2326 109),Z3876,(R (R (R Z7387 u16 16) u64 64) u128 128)⟩,⟨Z1340,(R u113 Z2708 113),(R (R Z5045 u12 12) u76 76),Z1340⟩,⟨Z1662,Z2978,Z5734,Z1662⟩⟩,⟨⟨Z459,Z2202,Z3464,(R Z7176 u16 16)⟩,⟨(R (R Z1093 u81 81) u86 86),(R (R Z2457 u16 16) u46 46),(R (R Z4934 u12 12) u76 76),(R (R Z7443 u64 64) u128 128)⟩,⟨Z1457,Z2771,Z5258,Z1457⟩,⟨(R u107 Z1819 107),(R u43 Z3005 43),Z6452,(R u107 Z1819 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u38 (R Z1967 u6 6) 38) u46 46),(R Z3104 u128 128),(R (R Z6925 u6 6) u16 16)⟩,⟨(R Z665 u78 78),(R u107 Z2236 107),Z3680,Z7278⟩,⟨(R u22 Z1216 22),(R u113 Z2552 113),(R (R (R (R Z4996 u12 12) u27 27) u76 76) u91 91),Z7647⟩,⟨(R (R Z1569 u78 78) u86 86),Z2840,Z5412,(R (R Z1569 u78 78) u86 86)⟩⟩,⟨⟨(R u8 Z160 8),Z2055,Z3193,(R (R Z6962 u6 6) u30 30)⟩,⟨Z776,(R u107 Z2276 107),Z3764,(R Z7338 u16 16)⟩,⟨Z1311,Z2662,(R (R Z5015 u12 12) u76 76),Z7759⟩,⟨(R u87 Z1618 87),(R u113 Z2937 113),(R (R Z5693 u27 27) u91 91),(R u87 Z1618 87)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R Z2099 u72 72) u102 102),Z3263,(R (R (R Z7000 u6 6) u64 64) u128 128)⟩,⟨Z993,(R u109 Z2358 109),Z3880,(R Z7392 u16 16)⟩,⟨Z1346,(R u113 Z2718 113),(R (R Z5051 u12 12) u76 76),Z1346⟩,⟨Z1731,Z2986,Z5751,Z1731⟩⟩,⟨⟨Z495,Z2206,Z3517,Z7192⟩,⟨(R u22 Z1108 22),(R Z2482 u128 128),(R (R Z4948 u12 12) u76 76),(R (R Z7467 u64 64) u128 128)⟩,⟨Z1477,(R (R Z2785 u86 86) u102 102),Z5270,Z1477⟩,⟨Z1858,(R u107 Z3037 107),(R (R Z6530 u64 64) u128 128),Z1858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2020,(R u45 Z3121 45),(R Z6933 u6 6)⟩,⟨(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46),(R u107 Z2241 107),Z3712,Z7288⟩,⟨(R u8 Z1221 8),(R u113 Z2556 113),(R (R (R (R Z5000 u12 12) u27 27) u76 76) u91 91),(R (R Z7666 u64 64) u128 128)⟩,⟨Z1575,Z2847,(R (R Z5657 u27 27) u91 91),Z1575⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R u38 Z2061 38),(R Z3205 u128 128),(R Z6971 u6 6)⟩,⟨(R (R Z827 u72 72) u78 78),(R (R u45 Z2312 45) u46 46),Z3830,(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨Z1321,Z2668,(R (R Z5026 u12 12) u76 76),(R (R Z7768 u64 64) u128 128)⟩,⟨(R (R Z1646 u16 16) u30 30),Z2958,(R (R Z5701 u27 27) u91 91),(R (R Z1646 u16 16) u30 30)⟩⟩,⟨⟨(R u87 Z343 87),(R u109 (R u107 Z2140 107) 109),Z3451,(R Z7012 u6 6)⟩,⟨Z1023,(R u45 (R u43 Z2393 43) 45),(R (R Z4924 u12 12) u76 76),(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨Z1353,(R u113 Z2726 113),(R (R Z5056 u12 12) u76 76),Z1353⟩,⟨Z1772,Z2991,Z5871,Z1772⟩⟩,⟨⟨(R Z510 u78 78),(R u43 Z2214 43),Z3614,Z7215⟩,⟨(R u87 Z1178 87),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4981 u12 12) u76 76),Z7567⟩,⟨Z1498,Z2815,Z5282,Z1498⟩,⟨Z1880,Z3067,(R (R Z6710 u64 64) u128 128),Z1880⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2044,(R u109 Z3141 109),(R Z6938 u6 6)⟩,⟨(R Z748 u16 16),(R u43 Z2247 43),Z3735,(R Z7299 u16 16)⟩,⟨Z1287,(R u113 Z2602 113),(R (R Z5005 u12 12) u76 76),(R (R Z7696 u64 64) u128 128)⟩,⟨(R u87 Z1600 87),Z2867,(R (R Z5667 u27 27) u91 91),(R u87 Z1600 87)⟩⟩,⟨⟨(R u65 Z232 65),(R u38 (R u8 Z2065 8) 38),Z3209,(R Z6978 u6 6)⟩,⟨(R (R Z930 u81 81) u86 86),(R u109 Z2317 109),Z3866,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨Z1334,Z2675,(R (R Z5039 u12 12) u76 76),(R (R Z7851 u64 64) u128 128)⟩,⟨Z1652,Z2965,Z5718,Z1652⟩⟩,⟨⟨(R u65 Z434 65),(R Z2177 u46 46),Z3456,(R (R (R Z7030 u6 6) u64 64) u128 128)⟩,⟨Z1040,(R u109 (R u107 Z2419 107) 109),(R (R Z4928 u12 12) u76 76),(R (R Z7433 u64 64) u128 128)⟩,⟨Z1431,(R u22 Z2749 22),(R (R Z5252 u27 27) u91 91),Z1431⟩,⟨(R u43 Z1789 43),Z2996,Z6220,(R u43 Z1789 43)⟩⟩,⟨⟨Z618,(R u43 Z2224 43),Z3619,Z7235⟩,⟨(R u87 Z1188 87),(R u113 Z2511 113),(R (R Z4987 u12 12) u76 76),(R (R Z7596 u64 64) u128 128)⟩,⟨Z1517,(R u87 Z2820 87),Z5310,Z1517⟩,⟨Z1889,Z3087,(R Z6902 u6 6),Z1889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z1939 u97 97) u102 102),(R Z3101 u128 128),(R (R (R Z6916 u6 6) u64 64) u128 128)⟩,⟨(R u109 Z657 109),(R u107 Z2230 107),Z3672,Z7255⟩,⟨(R u22 (R u8 Z1213 8) 22),(R u113 Z2549 113),(R (R (R (R Z4992 u12 12) u27 27) u76 76) u91 91),Z7639⟩,⟨Z1558,(R u87 Z2831 87),Z5399,Z1558⟩⟩,⟨⟨(R u1 Z91 1),(R u38 Z2050 38),(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6959 u6 6)⟩,⟨Z773,(R u107 Z2271 107),Z3761,(R Z7332 u16 16)⟩,⟨Z1307,Z2650,(R (R Z5010 u12 12) u76 76),(R (R Z7732 u64 64) u128 128)⟩,⟨(R u87 Z1612 87),(R Z2892 u128 128),(R (R Z5687 u27 27) u91 91),(R u87 Z1612 87)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z2083,(R Z3260 u128 128),(R (R (R Z6991 u6 6) u64 64) u128 128)⟩,⟨(R (R Z986 u81 81) u91 91),(R u109 Z2327 109),Z3877,(R Z7388 u16 16)⟩,⟨Z1342,(R u113 Z2712 113),(R (R Z5046 u12 12) u76 76),Z1342⟩,⟨Z1663,Z2983,Z5742,Z1663⟩⟩,⟨⟨(R u14 Z466 14),Z2203,Z3465,(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨(R u22 Z1096 22),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z4935 u12 12) u76 76),Z7451⟩,⟨(R (R Z1460 u76 76) u91 91),(R Z2782 u86 86),Z5265,(R (R Z1460 u76 76) u91 91)⟩,⟨(R Z1833 u97 97),(R u107 Z3028 107),Z6456,(R Z1833 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u38 (R Z1968 u6 6) 38) u46 46),Z3105,(R (R Z6926 u6 6) u16 16)⟩,⟨(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R u107 Z2238 107),Z3684,Z7283⟩,⟨(R u22 (R u8 Z1217 8) 22),(R u113 Z2553 113),(R (R (R (R Z4997 u12 12) u27 27) u76 76) u91 91),Z7648⟩,⟨(R (R Z1570 u78 78) u86 86),Z2841,(R (R Z5587 u27 27) u91 91),(R (R Z1570 u78 78) u86 86)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z2057,Z3202,(R Z6963 u6 6)⟩,⟨Z813,(R u45 Z2309 45),Z3773,(R Z7339 u16 16)⟩,⟨Z1315,Z2663,(R (R Z5017 u12 12) u76 76),Z7760⟩,⟨(R Z1621 u91 91),Z2942,(R (R Z5696 u27 27) u91 91),(R Z1621 u91 91)⟩⟩,⟨⟨Z300,(R (R Z2101 u72 72) u102 102),Z3325,(R (R (R (R Z7008 u6 6) u30 30) u64 64) u128 128)⟩,⟨Z999,(R u109 Z2361 109),Z3881,(R Z7393 u16 16)⟩,⟨Z1348,(R u113 Z2719 113),(R (R Z5052 u12 12) u76 76),Z1348⟩,⟨(R u38 Z1742 38),Z2987,Z5798,(R u38 Z1742 38)⟩⟩,⟨⟨Z505,(R u43 Z2210 43),Z3531,Z7200⟩,⟨(R (R u22 (R Z1119 u6 6) 22) u30 30),(R Z2484 u128 128),(R (R Z4950 u12 12) u76 76),(R (R Z7485 u64 64) u128 128)⟩,⟨(R Z1491 u30 30),(R (R Z2786 u86 86) u102 102),Z5273,(R Z1491 u30 30)⟩,⟨Z1859,(R u107 Z3042 107),(R (R Z6532 u64 64) u128 128),Z1859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2021,(R u109 Z3134 109),(R Z6934 u6 6)⟩,⟨Z724,(R u43 Z2243 43),Z3713,(R (R Z7289 u64 64) u128 128)⟩,⟨(R u87 Z1232 87),(R u113 Z2557 113),(R (R (R (R Z5001 u12 12) u27 27) u76 76) u91 91),(R (R Z7684 u64 64) u128 128)⟩,⟨Z1576,Z2853,(R (R Z5658 u27 27) u91 91),Z1576⟩⟩,⟨⟨(R u65 Z225 65),(R u38 (R u8 Z2062 8) 38),(R Z3206 u128 128),(R Z6972 u6 6)⟩,⟨(R (R (R Z829 u72 72) u76 76) u78 78),(R u109 Z2314 109),Z3831,(R Z7345 u16 16)⟩,⟨Z1322,Z2669,(R (R Z5027 u12 12) u76 76),(R (R (R Z7775 u30 30) u64 64) u128 128)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z2959,(R (R Z5704 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z2155,Z3452,(R (R (R Z7015 u6 6) u64 64) u128 128)⟩,⟨Z1029,(R u45 (R u43 Z2394 43) 45),(R (R (R (R Z4925 u12 12) u27 27) u76 76) u91 91),Z7412⟩,⟨Z1413,Z2734,(R (R Z5196 u27 27) u91 91),Z1413⟩,⟨(R (R Z1778 u97 97) u102 102),Z2993,Z5872,(R (R Z1778 u97 97) u102 102)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R u43 Z2216 43),Z3615,Z7223⟩,⟨(R u87 Z1183 87),(R u113 Z2506 113),(R (R Z4982 u12 12) u76 76),Z7568⟩,⟨Z1500,Z2816,Z5283,Z1500⟩,⟨Z1884,(R Z3073 u64 64),(R (R (R Z6730 u6 6) u64 64) u128 128),Z1884⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2046,(R u109 Z3143 109),(R Z6942 u6 6)⟩,⟨(R Z749 u16 16),(R u43 Z2248 43),Z3739,(R Z7305 u16 16)⟩,⟨(R (R Z1301 u81 81) u91 91),(R u113 Z2616 113),(R (R Z5006 u12 12) u76 76),Z7723⟩,⟨Z1601,Z2882,(R (R Z5669 u27 27) u91 91),Z1601⟩⟩,⟨⟨(R u65 Z233 65),Z2066,(R Z3210 u128 128),(R (R (R Z6981 u6 6) u64 64) u128 128)⟩,⟨(R (R Z931 u81 81) u86 86),(R u109 Z2323 109),Z3873,(R Z7375 u16 16)⟩,⟨Z1336,Z2676,(R (R Z5040 u12 12) u76 76),Z1336⟩,⟨Z1653,Z2973,Z5720,Z1653⟩⟩,⟨⟨(R u65 Z437 65),(R Z2178 u46 46),Z3458,(R Z7032 u6 6)⟩,⟨Z1042,(R u109 (R u107 Z2420 107) 109),(R (R Z4930 u12 12) u76 76),Z7434⟩,⟨Z1450,(R u38 (R u22 Z2750 22) 38),(R (R Z5253 u27 27) u91 91),Z1450⟩,⟨(R u43 Z1792 43),Z2997,(R (R Z6230 u64 64) u128 128),(R u43 Z1792 43)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R u107 Z2226 107),Z3620,(R (R Z7237 u64 64) u128 128)⟩,⟨(R u87 Z1190 87),(R u113 Z2515 113),(R (R Z4988 u12 12) u76 76),(R (R Z7611 u64 64) u128 128)⟩,⟨Z1518,Z2821,Z5348,Z1518⟩,⟨Z1890,Z3093,(R Z6904 u6 6),Z1890⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u38 Z1944 38),Z3102,(R (R Z6919 u6 6) u16 16)⟩,⟨(R u109 Z659 109),(R u107 Z2233 107),Z3675,(R (R Z7256 u64 64) u128 128)⟩,⟨(R u22 Z1214 22),(R u113 Z2550 113),(R (R (R (R Z4993 u12 12) u27 27) u76 76) u91 91),Z7640⟩,⟨(R (R Z1566 u78 78) u86 86),(R u87 Z2833 87),Z5404,(R (R Z1566 u78 78) u86 86)⟩⟩,⟨⟨(R u1 Z100 1),(R u38 (R u8 Z2053 8) 38),(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6960 u6 6)⟩,⟨Z774,(R u107 Z2273 107),Z3762,(R Z7333 u16 16)⟩,⟨Z1309,Z2651,(R (R Z5012 u12 12) u76 76),(R (R (R Z7740 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1613 87),(R u113 Z2928 113),(R (R Z5689 u27 27) u91 91),(R u87 Z1613 87)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z2092,(R Z3261 u128 128),(R Z6997 u6 6)⟩,⟨Z989,(R u109 Z2328 109),Z3878,(R Z7389 u16 16)⟩,⟨Z1344,(R u113 Z2713 113),(R (R Z5048 u12 12) u76 76),Z1344⟩,⟨Z1665,Z2984,Z5743,Z1665⟩⟩,⟨⟨(R u14 Z477 14),Z2204,Z3488,Z7189⟩,⟨(R u22 Z1099 22),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z4936 u12 12) u76 76),(R (R Z7452 u64 64) u128 128)⟩,⟨(R (R Z1462 u76 76) u91 91),(R (R Z2783 u86 86) u102 102),Z5267,(R (R Z1462 u76 76) u91 91)⟩,⟨Z1837,(R u107 Z3031 107),Z6518,Z1837⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R u38 (R Z1969 u6 6) 38) u46 46),(R u45 Z3108 45),(R (R Z6928 u6 6) u16 16)⟩,⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R u107 Z2239 107),Z3708,Z7284⟩,⟨(R u8 Z1218 8),(R u113 Z2554 113),(R (R (R (R Z4998 u12 12) u27 27) u76 76) u91 91),Z7649⟩,⟨(R (R Z1571 u78 78) u86 86),Z2843,(R (R Z5588 u27 27) u91 91),(R (R Z1571 u78 78) u86 86)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u8 Z2058 8),Z3203,(R Z6967 u6 6)⟩,⟨(R (R (R Z824 u72 72) u76 76) u78 78),(R u45 Z2310 45),Z3800,(R Z7340 u16 16)⟩,⟨Z1316,Z2665,(R (R Z5022 u12 12) u76 76),Z7763⟩,⟨Z1625,Z2946,(R (R Z5697 u27 27) u91 91),Z1625⟩⟩,⟨⟨(R u8 Z309 8),(R u45 (R u43 Z2103 43) 45),Z3393,(R Z7009 u6 6)⟩,⟨Z1017,(R (R Z2381 u78 78) u102 102),Z3882,(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨Z1350,(R u113 Z2720 113),(R (R Z5053 u12 12) u76 76),Z1350⟩,⟨(R u38 Z1748 38),Z2988,Z5801,(R u38 Z1748 38)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u43 Z2212 43),Z3589,(R (R Z7201 u64 64) u128 128)⟩,⟨(R (R u22 (R Z1121 u6 6) 22) u30 30),(R Z2485 u128 128),(R (R Z4951 u12 12) u76 76),(R (R Z7488 u64 64) u128 128)⟩,⟨Z1493,Z2787,Z5275,Z1493⟩,⟨Z1869,(R Z3047 u91 91),Z6556,Z1869⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2038,(R u109 Z3137 109),(R Z6935 u6 6)⟩,⟨(R Z746 u16 16),(R u43 Z2244 43),Z3715,(R (R Z7292 u64 64) u128 128)⟩,⟨(R u87 Z1234 87),(R u113 Z2558 113),(R (R Z5002 u12 12) u76 76),(R (R Z7687 u64 64) u128 128)⟩,⟨Z1582,(R Z2864 u64 64),(R (R Z5662 u27 27) u91 91),Z1582⟩⟩,⟨⟨(R u65 Z226 65),(R u38 Z2063 38),(R Z3207 u128 128),(R Z6974 u6 6)⟩,⟨(R u22 Z894 22),(R u109 Z2315 109),Z3859,(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨Z1323,Z2671,(R (R Z5028 u12 12) u76 76),(R Z7782 u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z2960,(R (R Z5705 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z2175,Z3454,(R (R (R Z7021 u6 6) u64 64) u128 128)⟩,⟨Z1030,(R u45 (R u43 Z2395 43) 45),(R (R Z4926 u12 12) u76 76),(R (R Z7422 u64 64) u128 128)⟩,⟨Z1426,(R u38 Z2737 38),(R (R Z5247 u27 27) u91 91),Z1426⟩,⟨(R (R Z1780 u97 97) u102 102),Z2994,(R (R (R Z6098 u6 6) u64 64) u128 128),(R (R Z1780 u97 97) u102 102)⟩⟩,⟨⟨(R u107 Z551 107),(R u43 Z2218 43),Z3617,Z7233⟩,⟨(R u87 Z1184 87),(R u113 Z2507 113),(R (R Z4984 u12 12) u76 76),(R (R Z7577 u64 64) u128 128)⟩,⟨Z1515,(R u87 Z2817 87),Z5284,Z1515⟩,⟨Z1886,(R Z3075 u64 64),(R (R Z6873 u64 64) u128 128),Z1886⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2047,(R u109 Z3145 109),(R Z6944 u6 6)⟩,⟨Z753,(R u43 Z2250 43),Z3756,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1302 u81 81) u91 91),(R u113 Z2617 113),(R (R Z5007 u12 12) u76 76),Z7724⟩,⟨(R u87 Z1606 87),(R Z2887 u128 128),(R (R Z5670 u27 27) u91 91),(R u87 Z1606 87)⟩⟩,⟨⟨(R u65 Z237 65),(R u8 Z2069 8),(R Z3232 u64 64),(R Z6982 u6 6)⟩,⟨(R (R Z934 u81 81) u86 86),(R u109 Z2324 109),Z3874,(R (R (R Z7376 u16 16) u64 64) u128 128)⟩,⟨Z1337,Z2677,(R (R Z5041 u12 12) u76 76),Z1337⟩,⟨Z1654,Z2975,Z5721,Z1654⟩⟩,⟨⟨(R u65 Z440 65),(R Z2180 u46 46),Z3460,(R (R (R Z7033 u6 6) u64 64) u128 128)⟩,⟨(R (R Z1068 u17 17) u23 23),(R u109 (R u107 Z2421 107) 109),(R (R Z4932 u12 12) u76 76),Z7440⟩,⟨Z1452,(R u38 (R u22 Z2754 22) 38),(R (R Z5256 u27 27) u91 91),Z1452⟩,⟨(R u43 Z1793 43),Z2998,(R (R Z6346 u64 64) u128 128),(R u43 Z1793 43)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R u107 Z2227 107),Z3653,Z7238⟩,⟨(R u87 Z1193 87),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4989 u12 12) u76 76),(R (R Z7629 u64 64) u128 128)⟩,⟨Z1546,(R u87 Z2822 87),(R (R Z5352 u27 27) u91 91),Z1546⟩,⟨(R u45 (R u38 Z1892 38) 45),Z3098,(R Z6905 u6 6),(R u45 (R u38 Z1892 38) 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12667 ok12667)

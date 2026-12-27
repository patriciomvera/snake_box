import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s31505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 33538124898317) (lf 8264979101420431556638) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 116009483075620) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 747687702123823140) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476885643) (lf 900814494413422636) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607913) (lf 8265060171711282511912) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573325) (lf 8560036922513145774088) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057856721) (lf 1044928579018129450) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080595979) (lf 927853686511222860) (lf 2080595979) (lf 2080595979)) (node (lf 106115288719529) (lf 8265006136212335362102) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368585) (lf 855777391849848844) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 8707800055974254477374) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15503515783) (lf 954865381221548056) (lf 15503515783) (lf 15503515783)) (node (lf 106115691389089) (lf 8265096213702441074752) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 10738630676) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 1597587) (lf 102265520603160) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 7822338308443889827870) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 14161428530) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 6789203550022498926628) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892837519) (lf 864791194952532022) (lf 13892837519) (lf 13892837519)) (node (lf 7852236851) (lf 7084387488397454164012) (lf 7852236851) (lf 7852236851)) (node (lf 1728707) (lf 936823494652952584) (lf 1728707) (lf 1728707)) (node (lf 2007283) (lf 1062946276330930224) (lf 2007283) (lf 2007283))) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078634) (lf 9371873831031705026614) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056415) (lf 11811553292) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 130857722298476) (lf 3547567) (lf 3547567))) (node (node (lf 31338833158153) (lf 1144024264971190296) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734143692805) (lf 8855392028460266979400) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547813) (lf 101165002326036) (lf 16443547813) (lf 16443547813)) (lf 3424585))) (node (node (node (lf 882795696851320965) (lf 774708756708950046) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 16040468623) (lf 7822194198753371848744) (lf 16040468623) (lf 16040468623)) (node (lf 114912858300615) (lf 87970057125896) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735783) (lf 104464611000356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023082331209736) (lf 918841538850160698) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1499191) (lf 7600959372857044434988) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 78069352218636) (lf 729159) (lf 729159)) (node (lf 17114783975) (lf 828760191998033970) (lf 17114783975) (lf 17114783975))) (node (node (lf 15101075617) (lf 837761893560287256) (lf 15101075617) (lf 15101075617)) (node (lf 69823216705591) (lf 8855337977568157040698) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 1071971067906097164) (lf 1843423) (lf 1843423)) (lf 3522841)) (node (node (lf 101716168319113) (lf 6346436652957855711262) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 8855392031758801862734) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040712) (lf 1044926383753330726) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490135))) (node (node (node (lf 4899151881) (lf 1144021518340046878) (lf 4899151881) (lf 4899151881)) (node (lf 3288703017) (lf 8264979106917989695528) (lf 3288703017) (lf 3288703017)) (node (lf 62127843434569) (lf 1044923083607834632) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 114360350015526) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 1080969474624847936) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 9371900847131911159852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 129753110380556) (lf 1728663) (lf 1728663)) (node (lf 2056435) (lf 12348522552) (lf 2056435) (lf 2056435))) (node (node (lf 1026915284316102818) (lf 1008900880973791256) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819325087) (lf 9372026955618059157562) (lf 12819325087) (lf 12819325087)) (node (lf 876647) (lf 96766553096206) (lf 876647) (lf 876647)) (lf 3457321)) (node (node (lf 10994736881380117200906) (lf 7822194193255813709854) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595147973) (lf 122606552645644) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145129) (lf 855785095008075832) (lf 16175145129) (lf 16175145129)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 7527136360068471586846) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 14966620196) (lf 13758980235) (lf 13758980235)) (node (lf 16175177963) (lf 6494019616045590200356) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887797121270128132100) (lf 954857689941966892) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 133603213631667) (lf 8855446054063609479208) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353743) (lf 792708305234821128) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 11408998442) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269899) (lf 1008918479804039244) (lf 1269899) (lf 1269899)) (node (lf 105565532897448) (lf 7822320307239519846454) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777865) (lf 1062942977795899404) (lf 1777865) (lf 1777865)) (node (lf 140204310388927) (lf 130854635290686) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31338833174565) (lf 900825483422728216) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115624272048) (lf 9371954901322555981888) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693637) (lf 9002749779680795328532) (lf 7315693637) (lf 7315693637)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 109962102112280) (lf 4630585349) (lf 4630585349)) (node (lf 129754184655018) (lf 8265069173412979130398) (lf 129754184655018) (lf 129754184655018)) (node (lf 130306155323589) (lf 950373883335802942) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 97867541135396) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5435940877) (lf 918841538581725238) (lf 5435940877) (lf 5435940877)) (node (lf 4094107685) (lf 7822257251347178405932) (lf 4094107685) (lf 4094107685)) (node (lf 64327135043605) (lf 7674701293364533772296) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007253) (lf 104465416306736) (lf 2007253) (lf 2007253))) (node (node (lf 10551960982613777367054) (lf 819741997224149016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575931) (lf 9371954895824997842998) (lf 4362575931) (lf 4362575931)) (node (lf 1728667) (lf 12348489740) (lf 1728667) (lf 1728667)) (lf 3326221)) (node (node (lf 57728186064937) (lf 1080976068271767576) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 9372026963314640552008) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 7674701299961603538964) (lf 7449927719) (lf 7449927719)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 878304192522305566) (lf 10134560903) (lf 10134560903)) (node (lf 12819193999) (lf 6863008542915004121128) (lf 12819193999) (lf 12819193999)) (node (lf 131405532717199) (lf 9126903816) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114734831) (lf 127554355527716) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 1008913531397734458) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9371846803936382615596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778263) (lf 9529573388) (lf 778263) (lf 778263)) (node (lf 16443580633) (lf 882803388063383602) (lf 16443580633) (lf 16443580633))) (node (node (lf 352291) (lf 927833887449874456) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 8265060181606887161914) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 666610814203101198) (lf 1843297) (lf 1843297)) (lf 3473695)) (node (node (lf 128105521225897) (lf 7379454321087469649950) (lf 128105521225897) (lf 128105521225897)) (node (lf 13490512007) (lf 9372026966613175435342) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960348811304) (lf 1062942981286101034) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3408225))) (node (node (node (lf 110512261111941) (lf 837761900606865448) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477609) (lf 7527136365566029725736) (lf 4362477609) (lf 4362477609)) (node (lf 7583965263) (lf 6272631650169745866760) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 7010555475006696325162) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282224791) (lf 918844288233209928) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 7084387493895012302902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023623) (lf 828752495148040204) (lf 2023623) (lf 2023623)) (node (lf 17114816747) (lf 882809985133166652) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368103) (lf 864791188308672536) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 8265042170506912530496) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 7674701296663068655630) (lf 1990885) (lf 1990885)) (lf 3244331)) (node (node (lf 129205167038635) (lf 6863008537417445982238) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 14965768204) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 114359947362364) (lf 7449976939) (lf 7449976939)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 107212987195422) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 8855301933377975222302) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 116010288382000) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 8707628904894762926116) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301854223) (lf 1008900880973979692) (lf 5301854223) (lf 5301854223)) (node (lf 1089973376418857106) (lf 7084369473998944649260) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353737) (lf 801715504489578504) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085497268139327664) (lf 97868346441776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12550660251) (lf 1008919579315667022) (lf 12550660251) (lf 12550660251)) (node (lf 33539064487979) (lf 7600977392753112088630) (lf 33539064487979) (lf 33539064487979)) (node (lf 680011) (lf 801737494051029004) (lf 680011) (lf 680011)) (node (lf 1148553160883421374) (lf 8781695128555888640080) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 26940786663433) (lf 1008911876090232856) (lf 26940786663433) (lf 26940786663433)) (node (lf 1597507) (lf 8265060189303468556360) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 7010528441314304147476) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 116561319460888) (lf 4630683653) (lf 4630683653)) (node (lf 12819243179) (lf 8855446048566051340318) (lf 12819243179) (lf 12819243179)) (node (lf 129756131049668) (lf 1071972722542493758) (lf 129756131049668) (lf 129756131049668)) (node (lf 69826572574799) (lf 9002839860469435924516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288440841) (lf 1008913531129298998) (lf 3288440841) (lf 3288440841)) (node (lf 7852204069) (lf 7379562415175108132908) (lf 7852204069) (lf 7852204069)) (node (lf 102762974708232082422267924) (lf 8560226073697495678984) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800691) (lf 8781587024572645507120) (lf 8523800691) (lf 8523800691))) (node (node (lf 105014166282383) (lf 918821190502694936) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 7600923351756606799930) (lf 1564735) (lf 1564735)) (node (lf 1126021966727823514) (lf 127550328635404) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3457297)) (node (node (lf 97318121824421) (lf 1080977167783411736) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 9371873843126332932172) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 828752502127525924) (lf 15638257831) (lf 15638257831)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 918823944785068062) (lf 13355835527) (lf 13355835527)) (node (lf 16040583335) (lf 7600878305864728363048) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125265038) (lf 7010402333927667777544) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 8560081975002093977638) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704425491) (lf 900825489529700416) (lf 5704425491) (lf 5704425491)) (node (lf 101717107957911) (lf 8855355984270085161004) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038938879508502) (lf 90170691190796) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 135256306679992) (lf 114361155321906) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1400995) (lf 1144006672784883736) (lf 1400995) (lf 1400995)) (node (lf 106115691372703) (lf 8265069188806141919290) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 936836692953399310) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941)) (node (node (lf 8560081976655523119240) (lf 8264898036627138740254) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 9372026976508780085344) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 936845490254381104) (lf 15638257865) (lf 15638257865)) (lf 3514795))) (node (node (node (lf 900812293645844612) (lf 918841537642201128) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11216124835161333661736) (lf 8855301938875533361192) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192781) (lf 738665109706276872) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 96768432144426) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330428896601853558792) (lf 954873085252239432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655833) (lf 7822257256844736544822) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 1062939679260966924) (lf 1777753) (lf 1777753)) (node (lf 16846332141) (lf 12751192124) (lf 16846332141) (lf 16846332141))) (node (node (lf 10847144912192639614982) (lf 954863182198259736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581121) (lf 7822338327135587500096) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8781587005880947834894) (lf 1990887) (lf 1990887)) (lf 3244337)) (node (node (lf 1417261) (lf 7822239229252087496734) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 14966439950) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 1310780) (lf 16846266603) (lf 16846266603)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 107213658325016) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 7822320294045380313118) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 1044957720908464176) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 792723698397610020) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706443) (lf 1144008874291871788) (lf 13892706443) (lf 13892706443)) (node (lf 3825623061) (lf 7822239236948668891180) (lf 3825623061) (lf 3825623061)) (node (lf 1080987069898670280) (lf 8560117987306438590472) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16846315699) (lf 101166881374256) (lf 16846315699) (lf 16846315699))) (node (node (lf 10738679956) (lf 1144030864524427348) (lf 10738679956) (lf 10738679956)) (node (lf 105015911211163) (lf 9371864823832450269238) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 882802288551657484) (lf 614427) (lf 614427)) (node (lf 3227907) (lf 130855843250256) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 927851479636181016) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 8265069196502723313736) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 7010564470111323176980) (lf 16443613413) (lf 16443613413)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 139648916504600) (lf 13221568645) (lf 13221568645)) (node (lf 11879637135) (lf 6862963506918730334248) (lf 11879637135) (lf 11879637135)) (node (lf 100948774286038799349235726) (lf 14966882372) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 1062939679261163556) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1225005487863463944) (lf 864793393975787578) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 7852236821) (lf 8265006130714777223212) (lf 7852236821) (lf 7852236821)) (node (lf 972894631594852500) (lf 134149546344456) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089207) (lf 127555160834096) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843072142) (lf 1080950779503951896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356211743) (lf 9371810782835944980538) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 491532) (lf 794719) (lf 794719)) (lf 3375385)) (node (node (lf 128104447402121) (lf 1144030862041055256) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 8855446073854818779212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1044925284241702948) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424597))) (node (node (node (lf 1122313) (lf 1008895937332641822) (lf 1122313) (lf 1122313)) (node (lf 1071961176731336846) (lf 9371765736944066543656) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412365) (lf 747685508200841224) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 855775192826740774) (lf 1974385) (lf 1974385))) (node (node (lf 116558232961156) (lf 927848738507571264) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 8855364991469339918380) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023641) (lf 10737909772) (lf 2023641) (lf 2023641)) (node (lf 134155989614776) (lf 855785088431390776) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 88255274378863047984037892) (lf 900814488306286616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117023) (lf 8855392020763685584954) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976446263456) (lf 7674593210272011567118) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211559)) (node (node (lf 32438613270539) (lf 7084324430306089467934) (lf 32438613270539) (lf 32438613270539)) (node (lf 99135164195684672269221896) (lf 1004403881100640264) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 855781796473192498) (lf 132506789388489) (lf 132506789388489)) (lf 3228003))) (node (node (node (lf 2885787659) (lf 837764099630121004) (lf 2885787659) (lf 2885787659)) (node (lf 12953460905) (lf 7822320299542938452008) (lf 12953460905) (lf 12953460905)) (node (lf 6510223433) (lf 6272640657369000624136) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107185) (lf 7010591503803715354666) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028832560988168) (lf 1144024264971190307) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543145) (lf 7379562420672666271798) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 792726996127137804) (lf 6510288969) (lf 6510288969)) (node (lf 16779215084) (lf 15838576700) (lf 16779215084) (lf 16779215084))) (node (node (lf 100616656707719) (lf 864793387331960856) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702584) (lf 7822347334334842257472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 801728704534691860) (lf 1925283) (lf 1925283)) (lf 3408183)) (node (node (lf 59926672416811) (lf 7084387480700872769566) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 950356289404665892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 16375873652) (lf 16040943819) (lf 16040943819)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 59927477723179) (lf 8855274911780210950174) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 122606552842276) (lf 5302231115) (lf 5302231115)) (node (lf 13429734148749317144652) (lf 7674593222366639472676) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624500363) (lf 900827139401121836) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564863656) (lf 9371864816135868874792) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132505178595533) (lf 91268592222216) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856689) (lf 1062942977796046890) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3959676955) (lf 954875282128011340) (lf 3959676955) (lf 3959676955)) (node (lf 12953526455) (lf 8855301946572114755638) (lf 12953526455) (lf 12953526455)) (node (lf 1777877) (lf 882798990016725004) (lf 1777877) (lf 1777877)) (node (lf 14093884496544365527102) (lf 114361960628286) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486322021408760414342) (lf 1008908577555300376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691323553) (lf 8855392024062220468288) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315726437) (lf 6789140490831622602772) (lf 7315726437) (lf 7315726437)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 107214866432024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96768634470564) (lf 8265060166213724373022) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912724082885) (lf 116012436029500) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 801730897652367396) (lf 15906676909) (lf 15906676909))) (node (node (lf 927828394254614662) (lf 878307492667850806) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3422855189) (lf 7379535393577343860780) (lf 3422855189) (lf 3422855189)) (node (lf 1990867) (lf 1044909887320457224) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 1098975073886765104) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960965571011592206) (lf 1144046259834699888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998078618) (lf 8265096208204882935862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826971) (lf 11945787404) (lf 1826971) (lf 1826971)) (lf 3178765)) (node (node (lf 57728185999397) (lf 927853678659469336) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 9371900862525073948744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 855765297222090772) (lf 15369543845) (lf 15369543845)) (lf 3539273))) (node (node (node (lf 2617319431) (lf 878296495940796446) (lf 2617319431) (lf 2617319431)) (node (lf 12819194023) (lf 8264916056523206393896) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967755) (lf 792708304429219848) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 8560226089090658467876) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 927848738104918074) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 7822320301741961707564) (lf 31339772796967) (lf 31339772796967)) (node (lf 974937) (lf 855761998686830604) (lf 974937) (lf 974937)) (node (lf 17114783927) (lf 9002839868166017318962) (lf 17114783927) (lf 17114783927))) (node (node (lf 123158188531870) (lf 864783491727163416) (lf 123158188531870) (lf 123158188531870)) (node (lf 69823216705567) (lf 9371846811632964010042) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 13959299084) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 128105521160357) (lf 6715371534432717832222) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912811079) (lf 9371900865823608832078) (lf 6912811079) (lf 6912811079)) (node (lf 13282160193960349040680) (lf 801734202898137130) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391835))) (node (node (node (lf 4899282953) (lf 774711505823563816) (lf 4899282953) (lf 4899282953)) (node (lf 4362477613) (lf 8855274917277769089064) (lf 4362477613) (lf 4362477613)) (node (lf 5436465225) (lf 1062937482117349384) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 127554489745446) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 1080971125838446656) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 8855446056262632734764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827015) (lf 1310732) (lf 1827015) (lf 1827015)) (node (lf 2056427) (lf 104465953177656) (lf 2056427) (lf 2056427))) (node (node (lf 8412490009117514285188) (lf 1080958476085461016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 7527172407557188288576) (lf 17114325179) (lf 17114325179)) (node (lf 106994141370981130044981282) (lf 97866064740366) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522857)) (node (node (lf 12550774955) (lf 8264916051025648255006) (lf 12550774955) (lf 12550774955)) (node (lf 110514274869385) (lf 116010288283660) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 1098979474886524984) (lf 132506789159081) (lf 132506789159081)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 7600923336363444011038) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 14161362986) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873101) (lf 765702100633337892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 954870334929666092) (lf 1171471) (lf 1171471)) (node (lf 837769598262853778) (lf 9371954888128416448552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556937) (lf 7010555456314998652936) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587504) (lf 8707718980185845383210) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1532059) (lf 1080976073842098252) (lf 1532059) (lf 1532059)) (node (lf 1531963) (lf 8265042165009354391606) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 1071950177184858124) (lf 761931) (lf 761931)) (node (lf 1148555360443678942) (lf 114362363281476) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 22542605918217) (lf 918839882200645656) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624272032) (lf 9372026958916594040896) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315693605) (lf 90169885884436) (lf 7315693605) (lf 7315693605)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 109964249595928) (lf 1409392645) (lf 1409392645)) (node (lf 129753983303844) (lf 8265096195010743402526) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062963875027697860) (lf 1004417078864248894) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 828752495416639524) (lf 1957999) (lf 1957999))) (node (node (lf 3288457225) (lf 927848737836482614) (lf 3288457225) (lf 3288457225)) (node (lf 4094107669) (lf 8264979109117012951084) (lf 4094107669) (lf 4094107669)) (node (lf 102762974726248130400632900) (lf 104462731952136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 107763951239216) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 837756396002066456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222026797) (lf 9372026953419035902006) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056395) (lf 104457765879820) (lf 2056395) (lf 2056395)) (lf 3293455)) (node (node (lf 57727649128457) (lf 1144026463994478616) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840344261) (lf 7822347340931912024140) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 104463537258516) (lf 16040927463) (lf 16040927463)) (lf 3539277))) (node (node (node (lf 11208302727) (lf 864780749256523806) (lf 11208302727) (lf 11208302727)) (node (lf 16040583339) (lf 7084369471799921393704) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297862) (lf 720654014831771656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 129753378816036) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 1080966176089964602) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7600977387255553949740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974919) (lf 765693303332175884) (lf 974919) (lf 974919)) (node (lf 16443580601) (lf 1098976173398392882) (lf 16443580601) (lf 16443580601))) (node (node (lf 417827) (lf 954855485616750616) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 8855355991966666555450) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 738678309348737038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)) (node (node (lf 128104984289417) (lf 7527028273677414498334) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 8855446078252865290324) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960214593576) (lf 11409817642) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3440993))) (node (node (node (lf 92368171745412) (lf 878304193193394216) (lf 92368171745412) (lf 92368171745412)) (node (lf 62126769446953) (lf 7600923341861002149928) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 6493992579054663139336) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 7231916403891613597738) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159239) (lf 927851485340483656) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 7379535399074901999670) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 90163980304396) (lf 1630359) (lf 1630359)) (node (lf 17114816699) (lf 936853181466918972) (lf 17114816699) (lf 17114816699))) (node (node (lf 10846928731713944436742) (lf 900819985864507416) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140200551833759) (lf 8855337980866691924032) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 104463134605326) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 12550758539) (lf 7084369466302363254814) (lf 12550758539) (lf 12550758539)) (node (lf 114912455598217) (lf 1826828) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 127554087092284) (lf 7315742763) (lf 7315742763)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 107214597963811) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 9371810767442782191646) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 122607358148656) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 8781415881189735350308) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961593097067773902854) (lf 1008913530458210348) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8929061901273685835922) (lf 7379517379178834346028) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229322191048) (lf 9002812823478508863496) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443662515) (lf 828759092486406192) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 1144027568137027662) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 7822338321638029361206) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 828759092217905164) (lf 1007699) (lf 1007699)) (node (lf 9408965512754617893054) (lf 127557308317776) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727649128487) (lf 1080969471201902616) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 8855355999663247949896) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 792714902304587796) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 123158389325848) (lf 4630814725) (lf 4630814725)) (node (lf 11879669903) (lf 9371954882630858309662) (lf 11879669903) (lf 11879669903)) (node (lf 129756332400836) (lf 14161526846) (lf 129756332400836) (lf 129756332400836)) (node (lf 69826438324303) (lf 101166076067876) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435924489) (lf 1080963977066709046) (lf 5435924489) (lf 5435924489)) (node (lf 7852204053) (lf 7527136367765052981292) (lf 7852204053) (lf 7852204053)) (node (lf 119311307415701) (lf 8781587002582412951560) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 114361021104176) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191075032088930599054) (lf 927828389891653656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356244535) (lf 7822284280641524072506) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 129749620326412) (lf 6510321749) (lf 6510321749)) (lf 3490065)) (node (node (lf 101716168335525) (lf 1144027563506122776) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907571875973) (lf 8265096220299510841420) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911047) (lf 90170691387428) (lf 16040911047) (lf 16040911047)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 918841536971112478) (lf 11208417415) (lf 11208417415)) (node (lf 16040386703) (lf 7822239234749645635624) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 78074452492296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 96768163708966) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704458261) (lf 900827140743299136) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669491) (lf 9371864818334892130348) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777875) (lf 91270202834956) (lf 1777875) (lf 1777875)) (node (lf 135256306548920) (lf 127555295051826) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1466531) (lf 819749693805658136) (lf 1466531) (lf 1466531)) (node (lf 140200686117047) (lf 8855364999165921312826) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 10738581518) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309861)) (node (node (lf 8560118005452542083208) (lf 9371702681051725103134) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 1004392885984198664) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 11812470832) (lf 15638257833) (lf 15638257833)) (lf 3539297))) (node (node (node (lf 109962438189190) (lf 1008913530189774888) (lf 109962438189190) (lf 109962438189190)) (node (lf 11879686313) (lf 9371810772940340330536) (lf 11879686313) (lf 11879686313)) (node (lf 6510223437) (lf 8560027915313891016712) (lf 6510223437) (lf 6510223437)) (node (lf 13577312604388730732592) (lf 7010564482205951082538) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573011789929414664) (lf 1008916278633300040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558569) (lf 8264979114614571089974) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 1071946878649925644) (lf 6510288981) (lf 6510288981)) (node (lf 16779215084) (lf 13153894460) (lf 16779215084) (lf 16779215084))) (node (node (lf 12282306727) (lf 1008906378532012056) (lf 12282306727) (lf 12282306727)) (node (lf 35738356228145) (lf 8265060184905422045248) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 114358739402766) (lf 1892547) (lf 1892547)) (lf 3326257)) (node (node (lf 26941055131685) (lf 8264961087021922041886) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 116012436684880) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 12751994942) (lf 15906726091) (lf 15906726091)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 94568939094040) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 8265042151815214858270) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 14161412144) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177933) (lf 8560081973902582349860) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671480967) (lf 1144021519279570988) (lf 10671480967) (lf 10671480967)) (node (lf 7852204083) (lf 8264961094718503436332) (lf 7852204083) (lf 7852204083)) (node (lf 1080987069898653896) (lf 101164197019656) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224480056519836713138) (lf 855780690384879664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1310874) (lf 1144030866671910996) (lf 1310874) (lf 1310874)) (node (lf 138001528610987) (lf 7822347328837284118582) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 936845484885409804) (lf 1007643) (lf 1007643)) (node (lf 3252619) (lf 8781713156148537688168) (lf 3252619) (lf 3252619))) (node (node (lf 31339370061861) (lf 954873077803057176) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 8855365006862502707272) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 97866467393556) (lf 15906676933) (lf 15906676933)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 139651063988248) (lf 11074183301) (lf 11074183301)) (node (lf 16040468647) (lf 7084324435803647606824) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465358) (lf 14966980688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 1071946878650122276) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023080049508360) (lf 878307492936286266) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7852040213) (lf 8855301941074556616748) (lf 7852040213) (lf 7852040213)) (node (lf 1098997070630109332) (lf 87970459795468) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023655) (lf 8781713125362212110384) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140077751713934) (lf 1144001175226662936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956087) (lf 7600959380553625829434) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 936853181466918924) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 101716705222821) (lf 1080987063388209176) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 9371954907919625748556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1062939682751217700) (lf 1908841) (lf 1908841)) (lf 3473749))) (node (node (node (lf 1677795335) (lf 1008913529518686238) (lf 1677795335) (lf 1677795335)) (node (lf 1071961176328683662) (lf 7084387486198430908456) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434573) (lf 792721504474628104) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 1044926379994873894) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 9371873825534146887724) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777815) (lf 104464342564876) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 882806686598266936) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 918828887084204056) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325111) (lf 9371900854828492554298) (lf 12819325111) (lf 12819325111)) (node (lf 123709958062240) (lf 7674611224670521081870) (lf 123709958062240) (lf 123709958062240)) (lf 3227943)) (node (node (lf 10994520700901422022666) (lf 7379472335485979164702) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527527676485877768) (lf 1044957718224109576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 1098976176351641650) (lf 15638241481) (lf 15638241481)) (lf 3178857))) (node (node (node (lf 2885804043) (lf 878304193461829676) (lf 2885804043) (lf 2885804043)) (node (lf 16174686377) (lf 8265042157312772997160) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 6494001586253917896712) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 8707691958588081111082) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028832560971784) (lf 1144024267454660680) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 7527136373262611120182) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 801734195516096524) (lf 6510288921) (lf 6510288921)) (node (lf 1999084) (lf 15972810812) (lf 1999084) (lf 1999084))) (node (node (lf 127005875314855) (lf 900822184887795736) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702576) (lf 8265069192104676802624) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 828750302298963988) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 33538124898341) (lf 7379535385880762466334) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 1004399484933111844) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 6272640672762163413028) (lf 15772246187) (lf 15772246187)) (lf 3187075))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 9371783745845017919518) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 1044957720103157796) (lf 13893214411) (lf 13893214411)) (node (lf 110016382146554406048989228) (lf 8560036937906308562980) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 909820593553129611) (lf 918828892922937388) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1466419) (lf 8265069178910537269288) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 8560054936911655288840) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 1071950177185005610) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302683) (lf 954875284275494988) (lf 1302683) (lf 1302683)) (node (lf 12416639145) (lf 9371810780636921724982) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 936842186350477324) (lf 15101272265) (lf 15101272265)) (node (lf 14093884494345342271550) (lf 127556100358206) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1384489) (lf 1080966172666970136) (lf 1384489) (lf 1384489)) (node (lf 106115288670369) (lf 9371900858127027437632) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258181) (lf 738671706776043540) (lf 7047258181) (lf 7047258181)) (lf 3350935))) (node (node (node (lf 872488965) (lf 105564055535640) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 8855355976573503766558) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323595) (lf 1728572) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 7010564478907416199204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739465) (lf 900827140072210486) (lf 1006739465) (lf 1006739465)) (node (lf 7852154917) (lf 7527109346167288709164) (lf 7852154917) (lf 7852154917)) (node (lf 1728659) (lf 1098953083654209544) (lf 1728659) (lf 1728659)) (node (lf 16443662549) (lf 11811651632) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399830) (lf 756691601501437976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372998013082) (lf 8855392018564662329398) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728715) (lf 101159096745996) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 57727112224777) (lf 954875276826345496) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 8855446071655795523656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1098959680723976212) (lf 7449944167) (lf 7449944167)) (lf 3375437))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 2617368583) (lf 2617368583)) (node (lf 11476983951) (lf 8855211866882985787432) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300559) (lf 74770817318920) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 8707800041680603316260) (lf 16175194343) (lf 16175194343))) (node (node (lf 82814444134824463330082835) (lf 954870335869190202) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 8265042159511796252716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729111) (lf 936826793187459084) (lf 729111) (lf 729111)) (node (lf 16577781943) (lf 101167015591986) (lf 16577781943) (lf 16577781943))) (node (node (lf 303139) (lf 900812289282998296) (lf 303139) (lf 303139)) (node (lf 69823216672799) (lf 7600977394952135344186) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 15838576652) (lf 2089183) (lf 2089183)) (lf 3408159)) (node (node (lf 128104447385737) (lf 6862945487022662680606) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 8855446074954330406990) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 93469226270762) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 878296496611885096) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446957) (lf 9371783751342576058408) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 10738532360) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 6567833617236861780010) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159251) (lf 1144019869408149568) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 9371954890327439704108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 765702099425329164) (lf 2023647) (lf 2023647)) (node (lf 2056379) (lf 107764488110136) (lf 2056379) (lf 2056379))) (node (node (lf 1026913085091496068) (lf 1144008871808172056) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200551866527) (lf 7600959383852160712768) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 936826793187835918) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 11611234443) (lf 8855211861385427648542) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 122607358050316) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638012073) (lf 12349341752) (lf 15638012073) (lf 15638012073)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 7822284265248361283614) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 950360688256548912) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 7010528450110397169700) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080497675) (lf 1008900880973791267) (lf 2080497675) (lf 2080497675)) (node (lf 1089973376620322978) (lf 9372026945722454507560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178579145) (lf 8560081958509419560968) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 104465013653546) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579283) (lf 1144026468625399884) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399027) (lf 8855337975369133785142) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007709) (lf 1098971775351734284) (lf 1007709) (lf 1007709)) (node (lf 1148555360443547838) (lf 127556503011396) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727112241189) (lf 927847081589604376) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624206496) (lf 7600977402648716738632) (lf 106115624206496) (lf 106115624206496)) (node (lf 7852564549) (lf 6494019607249497178132) (lf 7852564549) (lf 7852564549)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 112163272884248) (lf 2483134469) (lf 2483134469)) (node (lf 129754184655012) (lf 8855392005370522796062) (lf 129754184655012) (lf 129754184655012)) (node (lf 114362968260804) (lf 1044951124778221630) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826572574827) (lf 8560118002699601379364) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435940873) (lf 954863187500105782) (lf 5435940873) (lf 5435940873)) (node (lf 7852236857) (lf 8855274919476792344620) (lf 7852236857) (lf 7852236857)) (node (lf 102762089264516544363790356) (lf 7674728314962298044424) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547861) (lf 8560226095687728234544) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357582479) (lf 864777994168942616) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094124077) (lf 7379562422871689527354) (lf 4094124077) (lf 4094124077)) (node (lf 1663131) (lf 107756703416332) (lf 1663131) (lf 1663131)) (lf 3375377)) (node (node (lf 57728185999369) (lf 954876376337989656) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 8265069198701746569292) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 747687708834709540) (lf 16577798375) (lf 16577798375)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 878307491057238046) (lf 13355786375) (lf 13355786375)) (node (lf 16040419471) (lf 7379517376979811090472) (lf 16040419471) (lf 16040419471)) (node (lf 8191291231262545068174) (lf 6493893499862860808200) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 134151425392676) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013756563) (lf 1080971125435793466) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 7822338316140471222316) (lf 105015777091763) (lf 105015777091763)) (node (lf 581655) (lf 792714901499052044) (lf 581655) (lf 581655)) (node (lf 16443449529) (lf 11945869362) (lf 16443449529) (lf 16443449529))) (node (node (lf 1351843) (lf 1008898681950502936) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 9371864826031473524794) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 792721504877281294) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522847)) (node (node (lf 6789194545579406164104) (lf 7600815249972386922526) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893165191) (lf 9371954912317672259668) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 96767761154096) (lf 16175145191) (lf 16175145191)) (lf 3473761))) (node (node (node (lf 109960357789828) (lf 900812295390167080) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583703081) (lf 7822284270745919422504) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 6567779555349635563528) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 8707655929791062081578) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819742003734659206) (lf 927851487487967304) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543159) (lf 7527109351664846848054) (lf 4362543159) (lf 4362543159)) (node (lf 2023575) (lf 855774093314916364) (lf 2023575) (lf 2023575)) (node (lf 16846315707) (lf 1044939574134423612) (lf 16846315707) (lf 16846315707))) (node (node (lf 10847144912192706764834) (lf 918834384642424856) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114325151) (lf 9371846814931498893376) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 7674728318260832927758) (lf 1876131) (lf 1876131)) (lf 3326251)) (node (node (lf 15772115115) (lf 7379517371482252951582) (lf 15772115115) (lf 15772115115)) (node (lf 128107668906181) (lf 122606285078542) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 129753110380604) (lf 7449960491) (lf 7449960491)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 89620801110040) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 7527172388865490616350) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 950373882396278832) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177957) (lf 93469494558756) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671480971) (lf 1080958479508570156) (lf 10671480971) (lf 10671480971)) (node (lf 4094107699) (lf 7527091331768779194412) (lf 4094107699) (lf 4094107699)) (node (lf 1080978823360118984) (lf 97865662087176) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16846348531) (lf 7674674293757002055728) (lf 16846348531) (lf 16846348531))) (node (node (lf 12550627467) (lf 1008922877850550356) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 8265060179407863906358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 679963) (lf 96761050169356) (lf 679963) (lf 679963)) (node (lf 3162371) (lf 8781713142954398154832) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174537) (lf 1144019866924613656) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 9371864833728054919240) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 96766955749396) (lf 15638241477) (lf 15638241477)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 131952334995480) (lf 10000343173) (lf 10000343173)) (node (lf 16040468651) (lf 9372026940224896368670) (lf 16040468651) (lf 16040468651)) (node (lf 1695823) (lf 1004417079266902084) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 855774093315112996) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219405) (lf 1080971125167358006) (lf 5436219405) (lf 5436219405)) (node (lf 4093943829) (lf 7600923344060025405484) (lf 4093943829) (lf 4093943829)) (node (lf 134704470204565) (lf 114358336749576) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 8707908134668730171440) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843104918) (lf 954849988058529816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244511) (lf 8265006138411358617658) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 130849266171916) (lf 6510321741) (lf 6510321741)) (lf 3522833)) (node (node (lf 92919941079177) (lf 1008922871206674456) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 8855392030659290234956) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 855774099891798052) (lf 16040911015) (lf 16040911015)) (lf 3375445))) (node (node (node (lf 13356032135) (lf 927848736225869854) (lf 13356032135) (lf 13356032135)) (node (lf 16040583311) (lf 8264961092519480180776) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 81372987424776) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 8560118003799113007142) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295408787) (lf 918839888039215168) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 7822347323339725979692) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827033) (lf 93469226123276) (lf 1827033) (lf 1827033)) (node (lf 1108019664322756792) (lf 130853829984306) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1351717) (lf 837764092583575576) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 9371873833230728282170) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 7010501416418004992014) (lf 123709622460577) (lf 123709622460577)) (lf 3326245)) (node (node (lf 8560118009301034123400) (lf 6715389548831227346974) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 950356287525617672) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 828760198708920370) (lf 128108608430249) (lf 128108608430249)) (lf 3162467))) (node (node (node (lf 109962438189188) (lf 1144021519011135528) (lf 109962438189188) (lf 109962438189188)) (node (lf 12953460909) (lf 7527172394363048755240) (lf 12953460909) (lf 12953460909)) (node (lf 7583965261) (lf 9002749773083725561864) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107241) (lf 97867943788586) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988180) (lf 1008916280780783688) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 8855274924974350483510) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 11006148620) (lf 5973385289) (lf 5973385289)) (node (lf 2048244) (lf 13959299132) (lf 2048244) (lf 2048244))) (node (node (lf 11342766215) (lf 1080963973643681816) (lf 11342766215) (lf 11342766215)) (node (lf 11806208975238779568176) (lf 8855355995265201438784) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 130851414065166) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 33538393350187) (lf 8855256897381701435422) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769540) (lf 122609506451536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 13154648132) (lf 15906726059) (lf 15906726059)) (lf 3506545)))) (node (node (node (node (lf 1597579) (lf 107213926793240) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 8855337962174994251806) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827885064449117683724) (lf 14966718512) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177901) (lf 8707655926492527198244) (lf 16175177901) (lf 16175177901))) (node (node (lf 113810124955783) (lf 837769597188259894) (lf 113810124955783) (lf 113810124955783)) (node (lf 4094058533) (lf 8855256905078282829868) (lf 4094058533) (lf 4094058533)) (node (lf 696403) (lf 855758700152324104) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 882802288551755824) (lf 2007157) (lf 2007157))) (node (node (lf 1261716) (lf 1080987066810892384) (lf 1261716) (lf 1261716)) (node (lf 138001260109995) (lf 8265069186607118663734) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 1062946276330831884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326211) (lf 129757942218856) (lf 3326211) (lf 3326211))) (node (node (lf 26940786647049) (lf 1008916274136809496) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 9371873840927309676616) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 828743699323617300) (lf 15906676901) (lf 15906676901)) (lf 3375433))) (node (node (node (lf 13221666949) (lf 756694358199435294) (lf 13221666949) (lf 13221666949)) (node (lf 12819243151) (lf 7379472340983537303592) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929432590) (lf 15973736558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090831) (lf 1098968476816998436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023082331226124) (lf 900822190994817082) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 11363716799950966112276) (lf 9371810775139363586092) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9002984002601856041108) (lf 765690004797243404) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023607) (lf 129754184122416) (lf 2023607) (lf 2023607))) (node (node (lf 12953329823) (lf 774711497837576216) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956063) (lf 7822320309438543102010) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 1062953972912341004) (lf 1040479) (lf 1040479)) (lf 3424537)) (node (node (lf 97318121808009) (lf 1144037459110920216) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 9372026965513663807564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227529) (lf 1098968479770247204) (lf 62129454227529) (lf 62129454227529)) (lf 3539285))) (node (node (node (lf 1677795333) (lf 1080953531370700830) (lf 1677795333) (lf 1677795333)) (node (lf 1450033) (lf 7379535391378320605224) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 855771899257929736) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 11140562982) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080579607) (lf 1008911880586788928) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841239) (lf 8265096202707324796972) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 114359947362316) (lf 1728711) (lf 1728711)) (node (lf 8523833403) (lf 1062950674377441336) (lf 8523833403) (lf 8523833403))) (node (node (lf 125905692598437) (lf 927836086473162776) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911309471) (lf 8855446063959214129210) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709957996704) (lf 7010555459613533536270) (lf 123709957996704) (lf 123709957996704)) (lf 3309863)) (node (node (lf 10994736881380184383522) (lf 7527046288075924013086) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527527676485861384) (lf 9127583752) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241449) (lf 11946688562) (lf 15638241449) (lf 15638241449)) (lf 3211625))) (node (node (node (lf 11476787339) (lf 864785697394393132) (lf 11476787339) (lf 11476787339)) (node (lf 16174817457) (lf 9371846801737359360040) (lf 16174817457) (lf 16174817457)) (node (lf 7584096337) (lf 6789149491433807593480) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074417) (lf 855777391849996330) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 1144024264971190339) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 7600923349557583544374) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 828755793682972684) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 16375513148) (lf 2089087) (lf 2089087))) (node (node (lf 12282290311) (lf 918836583665713176) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047669808) (lf 8855365002464456196160) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1597603) (lf 87970862825492) (lf 1597603) (lf 1597603)) (lf 3506487)) (node (node (lf 24741897609229) (lf 7527109338470707314718) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 1004400584444756004) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 6494001601647080685604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 7379562407478526738462) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772262603) (lf 1099000915631702052) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 91270471270436) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5167751181) (lf 918841537910636588) (lf 5167751181) (lf 5167751181)) (node (lf 3959873587) (lf 8855392010868080934952) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595529) (lf 6789194527430081380360) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 1098971775351881770) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269907) (lf 1008918477656555596) (lf 1269907) (lf 1269907)) (node (lf 12953526441) (lf 7600959378354602573878) (lf 12953526441) (lf 12953526441)) (node (lf 1843417) (lf 1044928579017981964) (lf 1843417) (lf 1843417)) (node (lf 115457101795695841518534718) (lf 129755123646526) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786663461) (lf 1144016568389681176) (lf 26940786663461) (lf 26940786663461)) (node (lf 869299194036617376) (lf 8855446067257749012544) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7047258149) (lf 7010501419716539875348) (lf 7047258149) (lf 7047258149)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 107215269134360) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 9371864810638310735902) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871749) (lf 1826876) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 9002812838871671652388) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288457229) (lf 918834390481076278) (lf 3288457229) (lf 3288457229)) (node (lf 7852154901) (lf 7600896322462261133356) (lf 7852154901) (lf 7852154901)) (node (lf 1744981) (lf 9127297032) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 7674701315354766327856) (lf 2007269) (lf 2007269))) (node (node (lf 10551960982613777399822) (lf 774706000279355416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126002723126591642) (lf 8855446061760190873654) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 1062950674377408524) (lf 2056403) (lf 2056403)) (lf 3293453)) (node (node (lf 31339370061833) (lf 1008918473160097816) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 9371954905720602493000) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 9932603412) (lf 7047274535) (lf 7047274535)) (lf 3391821))) (node (node (node (lf 9597689991) (lf 878301993499017246) (lf 9597689991) (lf 9597689991)) (node (lf 16040419495) (lf 9371720700947792756776) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967695) (lf 855758700151930888) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 114360215797796) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 1008908582051905594) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 8855337969871575646252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680007) (lf 1071934784021839884) (lf 680007) (lf 680007)) (node (lf 16577896633) (lf 855781789896507442) (lf 16577896633) (lf 16577896633))) (node (node (lf 319523) (lf 918826688060915736) (lf 319523) (lf 319523)) (node (lf 106115691405495) (lf 7822338323837052616762) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826975) (lf 6567707501054132387854) (lf 1826975) (lf 1826975)) (lf 3440927)) (node (node (lf 101716705222793) (lf 7084306415907579953182) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794375) (lf 9371954909019137376334) (lf 15503794375) (lf 15503794375)) (node (lf 13282128667113555558440) (lf 855777398426681386) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 819747502097350696) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703085) (lf 7379562412976084877352) (lf 7583703085) (lf 7583703085)) (node (lf 6510223439) (lf 6125057697579801018376) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 792726996932493354) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546503) (lf 1144021520621748288) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 9372026947921477763116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 792723697592205324) (lf 1826967) (lf 1826967)) (node (lf 17114816755) (lf 127555697705016) (lf 17114816755) (lf 17114816755))) (node (node (lf 1026915284114751620) (lf 837769590141796376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 7822320312737077985344) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 9529950222) (lf 1925349) (lf 1925349)) (lf 3195179)) (node (node (lf 15772000427) (lf 9371720695450234617886) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013061) (lf 14160461836) (lf 119311039013061) (lf 119311039013061)) (node (lf 8855486620552901755048) (lf 104464342564924) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 13086515224) (lf 1597573) (lf 1597573)) (node (lf 59927477755949) (lf 8265006123018195828766) (lf 59927477755949) (lf 59927477755949)) (node (lf 8634004080183119200394) (lf 1004403883784994864) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 8560054952304818077732) (lf 15906726093) (lf 15906726093))) (node (node (lf 2080497671) (lf 1008900885470511148) (lf 2080497671) (lf 2080497671)) (node (lf 1089971177395601554) (lf 6863008545114027376684) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353741) (lf 96766150443016) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 114360618450986) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671579275) (lf 954876383787122766) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399019) (lf 9371846809433940754486) (lf 34638710399019) (lf 34638710399019)) (node (lf 761883) (lf 11408850956) (lf 761883) (lf 761883)) (node (lf 1148555359906676926) (lf 8707908152260916215888) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 31339370061863) (lf 954868679756480536) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115221553312) (lf 7822338331533634011208) (lf 106115221553312) (lf 106115221553312)) (node (lf 6778560549) (lf 765693304540315668) (lf 6778560549) (lf 6778560549)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 113262784528408) (lf 4630618117) (lf 4630618117)) (node (lf 11879669927) (lf 9371900839435329765406) (lf 11879669927) (lf 11879669927)) (node (lf 129756332400842) (lf 1062965523287736382) (lf 129756332400842) (lf 129756332400842)) (node (lf 69826572574823) (lf 8707691955289546227748) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219407) (lf 954870335600754742) (lf 5436219407) (lf 5436219407)) (node (lf 3825508373) (lf 9371783753541599313964) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632852) (lf 107761266884616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8707800048277673082928) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282391) (lf 900806791724777496) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362575917) (lf 7527136375461634375738) (lf 4362575917) (lf 4362575917)) (node (lf 2056347) (lf 114354578489356) (lf 2056347) (lf 2056347)) (lf 3440913)) (node (node (lf 89464347826477860678565896) (lf 1008919572671741976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125908377215173) (lf 8855365009061525962828) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 801730904363253796) (lf 15638257863) (lf 15638257863)) (lf 3440975))) (node (node (node (lf 10134610055) (lf 900827138461597726) (lf 10134610055) (lf 10134610055)) (node (lf 12819161231) (lf 7527091329569755938856) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297806) (lf 639585917903945736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 8560054953404329705510) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 1144021520219095098) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 8265060173910305767468) (lf 101717107957927) (lf 101717107957927)) (node (lf 974871) (lf 81367887151116) (lf 974871) (lf 974871)) (node (lf 135256306680024) (lf 104465550524466) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1368227) (lf 1080956277062172696) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 7822347331036307374138) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 855771899660582926) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178789)) (node (node (lf 8560118009301034123428) (lf 7822176178857304195102) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503777927) (lf 9372026969911710318676) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404873) (lf 855780696961564720) (lf 132506789404873) (lf 132506789404873)) (lf 3490145))) (node (node (node (lf 900812293645844612) (lf 900827139132686376) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583834161) (lf 8265006128515753967656) (lf 7583834161) (lf 7583834161)) (node (lf 5436448841) (lf 6789140484234552836104) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510795824) (lf 9002803834970951778346) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 31337759285257) (lf 954873083104755784) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655849) (lf 7600896327959819272246) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002143725928598) (lf 1044925280483049484) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846250171) (lf 1062953972912341052) (lf 16846250171) (lf 16846250171))) (node (node (lf 10847144904496058220550) (lf 927841584031383576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9371810785588751548574) (lf 7600977398250670227520) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925351) (lf 107761669537806) (lf 1925351) (lf 1925351)) (lf 3178801)) (node (node (lf 8633913990596238000266) (lf 7527091324072197799966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502109321) (lf 1004417075643023374) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 134151156957244) (lf 16040960235) (lf 16040960235)) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 107212987154456) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 7600959365160463040542) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1044951123838697520) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 6789194542823244169252) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955787) (lf 1080971124496269356) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825623077) (lf 7600878308063751618604) (lf 3825623077) (lf 3825623077)) (node (lf 1080987069898670284) (lf 7010591485112017682440) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16577880243) (lf 8560118009296671146032) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805797013) (lf 1080980471888609364) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550600218) (lf 8855355989767643299894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007691) (lf 855780690384781324) (lf 1007691) (lf 1007691)) (node (lf 3195139) (lf 9003074071839315427408) (lf 3195139) (lf 3195139))) (node (node (lf 57728185999399) (lf 918844280247222296) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 7822347338732888768584) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 801722101559345172) (lf 15638241445) (lf 15638241445)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 131954482479128) (lf 11074084997) (lf 11074084997)) (node (lf 12819243175) (lf 6715389554328785485864) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465414) (lf 14161576004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573222) (lf 1044925280483246116) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5436219401) (lf 1144021519950659638) (lf 5436219401) (lf 5436219401)) (node (lf 7852236837) (lf 7822284272944942678060) (lf 7852236837) (lf 7852236837)) (node (lf 1098997070630109380) (lf 127552476479496) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023667) (lf 8781695110963702595632) (lf 2023667) (lf 2023667))) (node (node (lf 8191210140627843104910) (lf 1008893184392282136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956091) (lf 8855301948771138011194) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 134148203708428) (lf 6241820749) (lf 6241820749)) (lf 3358995)) (node (node (lf 101716705222823) (lf 1080980466318344216) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172896167502018) (lf 9371900864724097204300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 936838893184614436) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 954870333990141982) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731369638) (lf 8855256902879259574312) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523156041) (lf 738678308946083848) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 101166210285606) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295408773) (lf 918841539252813888) (lf 14295408773) (lf 14295408773)) (node (lf 135802505339063) (lf 8265069181109560524844) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777863) (lf 96767761055756) (lf 1777863) (lf 1777863)) (node (lf 135255501242552) (lf 134152364916786) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 3020234789) (lf 864785690750451736) (lf 3020234789) (lf 3020234789)) (node (lf 17114341567) (lf 8265096210403906191418) (lf 17114341567) (lf 17114341567)) (node (lf 123709958062288) (lf 90169483231246) (lf 123709958062288) (lf 123709958062288)) (lf 3162407)) (node (node (lf 8560118009301034107016) (lf 6862963501421172195358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 1004399483054063624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145189) (lf 97867272781874) (lf 16175145189) (lf 16175145189)) (lf 3195235))) (node (node (node (lf 1006739467) (lf 819749701120606252) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 7600959370658021179432) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 90169080578056) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 828755793951522858) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84628054252196339615170568) (lf 1080973874818842696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 9371783759039157452854) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385241) (lf 936839987327189004) (lf 5973385241) (lf 5973385241)) (node (lf 2048236) (lf 15570108476) (lf 2048236) (lf 2048236))) (node (node (lf 15503532199) (lf 1144014369366392856) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779568176) (lf 9371864829330008408128) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 738678309751390228) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 26941055131661) (lf 9371765731446508404766) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 130856850292846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 13959954512) (lf 16846282987) (lf 16846282987)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 107214597963800) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 9371846796239801221150) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 1099000916571226162) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 96768029491236) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892706439) (lf 878304194132918326) (lf 13892706439) (lf 13892706439)) (node (lf 4094058517) (lf 9371765739143089799212) (lf 4094058517) (lf 4094058517)) (node (lf 1745107) (lf 882780298319200264) (lf 1745107) (lf 1745107)) (node (lf 7852679253) (lf 936845484885508144) (lf 7852679253) (lf 7852679253))) (node (node (lf 1310868) (lf 1080987068958376032) (lf 1310868) (lf 1310868)) (node (lf 855786745484361882) (lf 8855364996966898057270) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827019) (lf 1098975073886666764) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 130857453863016) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128485) (lf 1080973869248479256) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547845) (lf 9002839851673342902292) (lf 16443547845) (lf 16443547845)) (lf 3408201))) (node (node (node (lf 13221798021) (lf 878294296917508126) (lf 13221798021) (lf 13221798021)) (node (lf 16040583345) (lf 7527046293573482151976) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644899552838074382) (lf 639585914816921608) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194347) (lf 11006345252) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023082331226120) (lf 900827140340645946) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11363716797751540088852) (lf 7527172396562072010796) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1098995421161226388) (lf 792711602964119564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783987) (lf 130853695766576) (lf 17114783987) (lf 17114783987))) (node (node (lf 15100813471) (lf 819747494782369816) (lf 15100813471) (lf 15100813471)) (node (lf 34638576148511) (lf 8265042167208377647162) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 12751192076) (lf 778271) (lf 778271)) (lf 3473689)) (node (node (lf 128104984289445) (lf 1144046255204073496) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 8265096221399022469198) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 11007164452) (lf 62129453998121) (lf 62129453998121)) (lf 3424599))) (node (node (node (lf 2751668233) (lf 1080971123556745246) (lf 2751668233) (lf 2751668233)) (node (lf 35737416605737) (lf 7600896320263237877800) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 882793497022201864) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 8560226090190170095654) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691192343) (lf 1008913531800387648) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 8855392013067104190508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023635) (lf 127554087092236) (lf 2023635) (lf 2023635)) (node (lf 2089211) (lf 1098979471933276216) (lf 2089211) (lf 2089211))) (node (node (lf 774711505958748292) (lf 954857684640038936) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200551866551) (lf 9371954898024021098554) (lf 140200551866551) (lf 140200551866551)) (node (lf 843877) (lf 7674638246268285353998) (lf 843877) (lf 843877)) (lf 3326247)) (node (node (lf 10994736873683535806474) (lf 7600833264370896437278) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614661) (lf 116009482878988) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 101165807665208) (lf 16175145161) (lf 16175145161)) (lf 3228009))) (node (node (node (lf 13624270987) (lf 878307491996762156) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 7822338313941447966760) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858317001) (lf 747672308961034248) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 882798990016872490) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080595987) (lf 1144024269602144328) (lf 2080595987) (lf 2080595987)) (node (lf 35737953443865) (lf 7822284278442500816950) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272277) (lf 93462515236876) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529118) (lf 107764890763326) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15503646887) (lf 927843783054671896) (lf 15503646887) (lf 15503646887)) (node (lf 1441187618913452080) (lf 9371873836529263165504) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 1098966279941685268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 59926403964965) (lf 7822257243650597011486) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 1004403882979688484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 6789149506826970382372) (lf 1941613) (lf 1941613)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p31505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c225506b819e034c835504ba0961d0a838c4fb0a72040c7a18124a0df1ba4373857ea0db1ae42a2835710c940fe3a5903f06f541ae8348a40a01f033c8075069893e12ea833c3a9096d419629c854f09f624f2831c0e12015418624f84b6a0bf1f443e7505d8d72405e2a286df202d416e064828a9e873d0c07a4f6f81ba402a03ac5451edd01ce039800700e9416636f854506da1c3282bc5030a0e142449e8a41148628f429c853308f23ca27fbc5d71fed3d7e2d585911ebd415643190538dbe1bd2828c4c50a9d413e2dd904d85d61b5a817c64d0ca215fa816c49d2053034c25750178c921c2a320c6b90a8a1a8435386df0c810d6635c854506b2219636f870c8c831c2c31dc63b0c8215fa431d017148e1ae42a2886310ca1b7c37b870b0bde19447f850178d3a40bc51c86dd0d5229048149017205a27041a181031ee241345214ff989e6127406e80d3024a3fe4257502d8d52290434e902f147240a480b8547020a40b2824c2f1059140a682489c1027e40a452150498dba14f41a181032092290c299904d89e6411e29e9046a097200c3e35049828228ec3db893c9ffb14f47fe43518a8e0d440748134a08f153c3e388031ffb1d0c4008ffca05f40bc49e503d819e04723dbc2fb0f6d40be81e8a3b05f61aa4520903d147640bc4e0833d0a7a1a743db500189ee127480050459e66410e1bc90418f9e40fe3e8878e8f6f127427b80dd01a603d439c873b10061ffc3a187b7024a143c257503d927a1aa4520901f14861a74806503b8a12177c36b501f8a82141c80f50398f8e40de4018800a06b1b94819c61b0ded40be8179033027e290a819c6a914821a7481450318a7a1ad419d8700a05314cc814893ca05f04442a386a914821a7480b902d9ede290c803902b819e0462814c0d3200d409e3e38f32a04b03e415580f2a04714f435a83450e0140860f6857e9e6f0d740748f36a03f05042ad501d89f6153a80dc70120332004401878706f1405e2999012a02b15042ad50139ee2290a808c3c507f9403e17d80f4a01b13dc802c49d0a664012805c53f066a040c092500581a64012804c3dd0f3f1edc3ff879e8f731fe43dc5007893a13cc802c4af2007172c7995001895e03d47ffc7b70ffe1cea7fec125099e1c027fdc3630e190d3637586b90a8a0d343864ff98f6e1ffc3a24ff78d7215142e6857f0dd218ec3854ff5812202fa7f9c49f0d5617e42bf4ff18d421a9c2bf4fef8fa21d2a7f6c3791fd71d0c7f4c8030f0d056601981589fcf0ea425c4fe58dd616de361870c80ab053c2db8054819b15d42bc80cd05213f8e2c886289fc3020429847eb82a61faa7efc5ed1fb53f7602784ee9eef135c26c8f769fb701ec0ef4fd98d7a14242f286d49faf1d943a74fd582a61a6414747998f8a1e627e9c7570e9d3f461e383fc8c0f17ac3034fcf8792008a7e6c07901113f2e28084ee9ecf3d9c2f34f5f8cea179a02ac05503051f7e01e8f5e8da31b4426c86d8822b1fdc3ef4113822a044c0114fc986920c7a7e3c7690e363e2a38ac71500091c5e38b80049f8b1fdc3f3458d8726163425483a69e4f05347934fc3884e14c23a0c0f90e431c843a04165829a165c0b24fc18b3a3efe0a68164877b0e541de4fbd8b4205860a681609f2705347c94f8d829a3e323f5c0c91f391c7e38f87ea8eaf1fec3ab475b829a00fc2d181648e371c6c3ad41dd8bd607727ddc5f11f7317cc2984fb78d321be23b7c7570ff61dba7dac0eb05cd059e0a685a10d26059c005828e9f671d643b3c7fd0ecd3ec608583229f5f05340b347238eca1c8a7d6c395007e168c1dc4fab872a00fc2d183ba82db051c0b64fa9829a165c0b047658ff61d927d3cf5902393e9604487e90e4f1f143934fa38a0212ea7d0c7251f3f1fdc3cb4f9d8d260a427cdc079040a02220afc14d02bd3e660a6803f0b46058a7cbc7e70ea31fdc3a84f958bf6020c0f74f938b421a4c148800b02cd3e4639180888fb31c6c3ec85629f1f1d943fd87e49f1b0a2c146800b0ad2059a7c5c149008a05ba7c4c39d19593e1e3968f8590061d0a7c1c59b0de53dfe26887470ff21efa5c6cf7f171a2e4c22e8b9a971b11d42348b8c9f03054c083810b05213dfe23d846f08c62eba7bec0430b4e05ba7bdc57f0c8618a27bcc07f0a613dde2a085550e1614ac2254f758a82127c27f84ee9ee7064c0c38c729ee315047b7c5070ab53db62a08481080a11327b5c10502653da62a18f4c9ecf0fb41f084ee9ecb17e432b4f63864e3d8637786ed0afd0ffe086813b021e008a1fcc3ff09ae0fe27afc395096a167c1de4f5d829a168c0b345f98bf217dc2984f5b881614c42fb84529eb3041c08480228b971f242e4c7ff0f6d157e2e5855f0b913d5e201841a9eab103422944c9899e13243804f538a860f14202847f08993d463728f4f83c60c927a6c3c508a13d2e2a0848b0aad3d2637286f89e8f10142154f4581f23d0e3a188030e713d0629f81030dba049c79fc70106431d2c3e8880a863f0c84297831e821b038c086813a9e7b0ca41bc4f3b8c1e18842bf4f398c22188c2bf4f37822204d207bc0df01a603da79ac3391e5d3cce29c84f30a66153a798c10502693cbe07081249e5b14e423e84fb0aa53cae29a853908e63ca627d854a9e4f00ec0b34f2581920a3a791c14502b1) (ReplayFast.packedGroup 6 0x3f1407a513581ba034c07a5133878e13ba898c39d07b10b861708ab8a25f048c28c8438a257004c06c5121952242ee06f8f2989f614e407c90651e5112ee27d87411e6512de24f86a9097612dc36790b901ae16542a7d10121760ee2170d12b12ae0c848908ab100ca0bac87784fb0a7203c439e87f90f96153c2a9853508aa11dc22f8ab315760b8455a512d880a10ba895c503156e255c19082eb22451d063a087d2a0e3037483850ef819e034c87751298a12449e2ef86cea24b13ec34e86a9156e40a624e85332051448628482eb12ae13ec29c832122462adc35484bb20ce033c55985352242153a891cf3301a644863e587f90e7a447e02f80f0a16f127c35690b6a23b1ab4352863aa237182435f51198a860f1427751178d3a1b5288ac2b3057638aa7fdc5450d723fea7e2c0df15211e5e7e28796a22716ec36b51118d3a1b42848c5412121443e2cb85e6a21b15147fdc6eb1ff5442e29c854ea21314fc06e8124a20f117c871510587ca01ca7f4cfe906f9440e3c3837aa2031b8c370857ea1ff14bc37c47a18ff21e8233ac6750da143f683280f0a1f70c2477050f78c2a43da87cc73d0ff21e2c1bc50f78c1215fa22bc457159d42fe36f836d217d2006401853d10021c0287ac6dd0a7a0d0435a8700a1e70d0c823d04721e313142618f3ea1df12ec55b50ed894a13ba2dbc54706d616da7a6c54701423d32256c49d095943ae25b9067075e18a2874c063191d428629f90a0a1cf149427750e58bde1afa871c3c107b5438606790df8a0612ea86ec6d70b5e13ba86dc6b90da5435e37290d6a03b14fc80e50d981ba03d286bc363217d19d633a86faa1ab017c07c4f2f8a7e0d14797435f8a8a0d7a869c1ad18ed434624e80cf095d41ce1e29072a19f030439ac7930e694336190807301f6323a397d0630e5d432e40187aca1930c840398c8701f7017c031895881e303ec26280f0a17f151485f50c7a12e1e1a862c0f52187418c3c544bb893e12ea833c49f20cd3f9e24f8fe6a1831f4c3c8837ea17f192438747f18fe61fc285ec4db09da1b4a85dc61b0de542e635d85cd0d9d42de1d784b6a16b151435c870c89771aa425d47778eee200c859c78706f942c630a860920253fb629f8feca15f0cd406e90ad86f23fac80550ab86863cfe29e8f3ea03714f480d4fe586a63f92854c0cf01e5429e2a380e9022204ea852c27d0711428e202853085c3101430d842e85bf0b7c27682e09e7f3cfc0924fe58d8621962a288649e6f151c79b435f86be3f92850c125213f3fac1be509d9fd20dea7d1c49f1f45426e16483150ef21e063ff8780a13312741ce84aaa12f200c3bb50958c9a1afe35f86c10afd421e820837ca0af146c81150558a8212442828556a0430a746d847918f261e4265cc8090f631fcc3d84a4780c203e2522c0611935218e2a0813f10c5290e0308a4181a603ca51fc2b301e50d4608283508a9713e423b854a94731b9451c4a3d894614c251cc35b06460c941449020946f11e40308cb4938303f408d493d9eb2046a431c0e906ce3cc23a5c09500450c8651c88630da216ec190901f1486421c09e89c1127a13ec06e874b146e1af436985030a12415c5208a3d00e61f2c03084790ff232e43d0873d07ba12a4079474b8642421c09e89c1203e290c82a874b148d28ee37086f4864328e44318a3b147e290c2a085070da6156c35e813f146e0c844e04a3f9476218c5229055148e0cdc36e886314721b442dd853d127a13ec51f8a370d7a1b4c2849057147a1f1c3e5806108f2200c3fc88010f421c0426583da947f0bd451f50938d7a1b4a848c48f0aad423e26680f2a11b0184079508b8c121b8c379505189f211e42a647cf9006200481847438f0e1e3c40187d10e861f3c8288124a03b407406e87d3024a1d363c9874ca113377c6f782b11b6528e651c901f14860c0c51b9055148e421c09e89c10e970d143a5508790c6421608d852f0de941f615b8e28a0ef1d1c164877b8ff21dea835c0f520cb1f2c831c7f90e79404e35d86b70afd1d2e82a8a470a7a41f481188011016200c3e887c70e9641942878f2e947328ec80989c105d64154523833d10c6420c83b8a3906f21b7408187871ffb200c7fe4321a0aa291c4318a450dba418c1909022a027404c51d82eb027e290c49e84fb20aa291c4319077210628e436e833706f21e1c3c5878f10061fe43e888010e7a1f3c26480f520ae41aa83bc329148b1bd43728a38947f4154523833b20ee0df41378a4520aa291c43186fb0dea186c36d8a3f206240e47954fed9fda0492841c6e50de941d61648361050a0c8a809ca3b20ea27048099055148e0cf4175853d127a037427d907f06f20ca451c90818216046a83fc7870f1e200c3e887430f9e0494287854ea0fb4154523853d0a361434797904b20c941ee4018777059141d651d907b20e941e6400826f100641e283dc54705d64154523853d09b613c428185071e62290452183310a66153c3e787d10f1e0d841bc83291471406619d901920613fa67f48800a0f31e1c1bb5077a0aa291c3c3878f10061f4440087cf2062143483250758a8e41d42ad8a42a0eb041451d82eb20aa291c49e907506c228e436e907706ce28da83bc4fb20aa291c06f90311002200c39c902b01e941d62a38f311be603a419d8a36a0e7)) (q (ReplayFast.packedGroup 6 0x461c09d480395720b8443e887f0bca200c88b8ab71eae11cc2338ab3156a186c20286890856190c1d591012065445e28490b70d52432685c8ff9a2021bd27abc95709f614cc8ad854d0da21f242e491249007142417085e512ae2ae427d8143157611f44018ab30a6a15343e387c90f96432c3d390631eae44847fc8ab70d523f648c98a909ff30b8455987c7219614242f287c90f4e3d5c65a8069020a129c8c8913d0276022c8c5919490072ae423e850905c217940a1895709f621f443f90c9156e14cc8ad854d0f8e1f2486585c9230a445c55e806900ce200c0458ff901420e6c55a83f522ea0efc21e48038f8e40dc865850905c217947a98ab522ea200c28b8437077e46561fa839b1ff1464e06f82f101f13d5e1708059222a0ff41cd83bf078a2ad42018f57014a10e28c5c3bf078a462a8c8c50909d613b41fa86d50b3e0ef28c7c40908594486170895705d60c14890513d8f8e40dc8c350c98a060ea489e8fe700d2019c864518d878210e27fcc7c90b923fe44ab47378b861cdc3ee51178a1244541fe839b09d2445c255518ba2c62ad28c4c0db01d203e41788a90a30f0db41b38361157a2a4487a8aa0a30b142435c86d523071a7481647ff81d61ffa8c0c5070aad45fe325844ea2fb172c255517ba072442a8bcc4ad22ef17243e4910aa2eb18c48b78abca2e712b42e487c90a9945c60718022a2df0db47a5516d89f6154a8b5c0fd0216041455089d9067e04928b4c59f0771459e202844aa2cb1b7419f8f3ea2c7100c21c51618a3210e28afc10b023145762a685cb095d456e4ab84fb0a66034c2a690651f89456636f870ea2af16541dc51559ffe03ca8a9c17305cd3ed60bc8fb4a2a305cc0ea514fa29e03e27aec03f1eb9453e831914d8f96154a8a5cf8522931f1c2a951478dbe1c2a88ed11d0e1545162018436a28713a436a51418a061b4483090690bba44fa7e2c2e112ae0bac1828fc4a27f00f41dc513d8752445289dc17305bd44de2128530a25f18c421b51158bca0fe2877c39b1ff143ae2ca83b6a19b0cc47a550c9885a03542048022a17743bc0794f7b87362ac47bd83d9085e0f042028ab4a0ff418c52050738d7a1b52828c6df0de5401e1ce8ff981a612b27f9c0d312ad3f6e1e283f49efb0bdc85d4f7b95620e6c01c859b07b20ee41df83c1084e113455a4f73806a00e425c4f5b81d63d0602684ee900721f443f87030dfe0cc435a83ff01d22a423ffc0e500451ff63518ff28ff714ec89747f9893e43aa3fbc5331ff11fce2f78f7a8fdb14e483f47438a721d0a1ffc54707fd1f8e29990068f6f14fc3db47d78a863d6a07bc4f701ed1f561a18f408fa30ae488a47c5890e41ca3e1c53920a105662c781588f83051c7ed479383223dca0eec1991ef905260a481dc824f14fc093416b828e05aa2a9c5390aa505be0a3816e82e3051c0b841df8292077a0edc14903b507860a481e087470e4c1d143a587260e921d3c393074d12c624e84b0887314ec21c44af893a12ba255c49d0955154629c85508e0314f4380412b8a7e04aa091c53f024504a629f81288e0714f438146ff8a7a1bfa383c53d0e0d10fe29d843e887b14ec21e44378a7610da21dc53b08751d8e3c987628e3b1f4438e47338fa21cca38cc7f70e311cde3fe87368e2f1ff438b47958ffa1e523d4c7f30f511cc63f987308ec31fcc3b044d18ff2134228ec7ff0a391e9e3ff87a68eeb1ffc3ba40c5900603123bfc8030efd1e163c287e28f371e143cd472b8f8a1caa2b1c7fb0ac51c563fd87148f7f1fec3f645638faa158a39bc7d70ac514763e1851c89a31efc268471d8f821342062c7370189001638e80048e331c6400250ab8dba040c855454b8a72152a85ac0e1024b14fc09250a789f6153629c854ca0cf1a4c06582d1051d416e28090668e0b14f43824f358a7e3cd22c6c15320b500c6018858c9fbf05247ef4fd9860a3f627b5c5471ed53e760a98f9c9eab150c7aa43b7872a0eda1ddc39507751a6e251869a82c705340b14183829e060a2aec5410ab915662a085588aaf15042ab44bf893e12fa25cc49f097112f624f84bc881f0e6420743b9872a0ee2226c543089907be0a881ee889f150c227444b8a86112a228c54308a1114e2a184528e271514389470b8a8a1c2a387c5450e1d0a460a982908527054c149428f82a60a3a145c15305150a360a9828c9e4b054c79241398a8e04e2798c5471e6104ce2a38132826b151c09a41378a8e04da386c5450e191c462a287109f2b0d748534351827a0d427a5c6df21692f760a88f948f5b14147a5410d8a8e04322adc3ad08590b862ad82e08db304fc89b80f88ab715044ab83210a0e156c8488f7120aa155c559813f156201cc22a848913b2017c27e8bdd156a03741e08403012210e43d688030f3a1cb439c83db017e06a407c455b9576141c2a0895706420a0c02f826d0ab643342ab8c8f027e12144ec8ab501223584023806b0012028a170c2e10db112de28184b68db3255c19082fd0db13a560828c0d81d21cf61b3813b8a8e04ea36cc9570642017c55c873d193601cc28485df0dae1b6435e8a9101be12ec3548ab68e7b255c190805f09f62aec1418f2d04da11f43e58c0f21923a546438c0d0ff214241f2873d01f2036c06f84ef0d7a2a4289cc6a90da544de06e89d89f8b) (ReplayFast.packedGroup 6 0xc0c4a951f78f9247d62e4902ca1e743cc4af8ae1027a420c79689e115521f1c7c29154a1e714cc8fa8965027a420c49386f512aa1b6c87951f5860614cc175847d23d747ac8f9c307064147c61c08f4aa3df09042254f9180123e9a38ac7151f21255e0488957087547b62f286d6a3d7017c7948f7d01ba47a609e89d4a3cf04f44f340bb812202ea8f2c0910245478e13c8388a2ab040c8aa51e1869e0e228efc19d1d3147768ee895f09f62b728eec4f709e6258225dc05f0975476e02f8f7ca3b31e6c3aa51d78bc21b42099c59b0771043e0878097026547560709164a31b02448c651d38d6a13444034ab99572048a8e8c59f076d473e82f910aa39b1bac38951cb89d20ff28e4c17303a5471e1e2844aa38b417c2a8511b8c2a446a8e1c52d085d462e0488126a30f14cc279846b073a45ca8bbd177095d45fe09d916b812a026c011515b81164536241840522fd1fee1e087faa24b470437c4f4789063d1a879c10321e542ee0ba8056a1631b7c83dc6b90e1540262ee857e9fe710142294fc58b460ef255ec7b10f992ae62668438956f11648a24ab3824603f408e4ab1867e040c85a4aa1820a046a328c5ff0ca12a4631889d9887a10ec26689578a32048a39ec3c5092d19462dd85e50ce609b4190464d8ca219347f845558bde18a225bc4e908a50b8625b8f710e7a255c4ec855505c2178486f86a90a06420c36886cf019e2a8417583051f8a1abc35c8a910e722af406f8341050e41ea39ecab9156e27642aa8ab108aa11cc39e8ab295633fcc29989d90a9a2ac43e54abb8a561be2558c9d90aaa0b842f090ba93b312dc4ab84fb1ee22ae236cc7b110121c122aac4b71ee215522acc39d0a6e4024256455595762ae42aa89570ab2437c35480cf0db22ac4030914d0f42418c8ba46d992ae0b8482d8fd915662a4429a80df05e241ac2a64555956e2ae44ab8abb0ab214cc2a687c71f0a155407e810502162764550910906620d0c7a58abc8aab255c36c85091562018426d8ab915761564299854d0f96418c3e39037096e3fcc07980dd0aaa276236ccab912ae2aec2ac85330a9a1f2c83187a10f9217248588ab100c244948ad8ff30db145561a191088db312bc07986d901be16ec8398a90a1632aec55c85590a6615343e38f850f9217244ab84b705c244947ec8a9101be45ac08d508f8d323c9238ec53d01be1ad438e880b0dfd156622a84b708fa11ec55c855915613dee21b8cb90dfd075e7b981d69eaf037404880f30f5f418c3d7487f880210622acc5050ab104d607483670269200e1e0809110061eba43ed155095d200e3d083da8db30f741ed84a9211d15568c38134896f3d5c36c887d10fe155455b9007216212da2aac6d9100611547bd8ab9091e155429b8ab285c703a4361836b05c53fe61cd80cf09712ad626680f88aab1b6417085e1093a255c7ab8ab109fa200c22a8555091204fc7fc8ab513b21abc29d83c1012203748c551c18a5610c28dfc17b0d8a16e27abc6d9100612447ab51b58d7a1b5a8d8c6c306d61c4a8c2c655222f1b0c8a346d9a22e04fc36c51118bca17741dc50bb92ae13dc83187b91f8a44442574ff985c2255c8d886d701be461236cd0bb1006445c2aa86d9156e1aa48308ff90de91b664ab89d901ba42ec55991170a8214dc8da8ab1073a1b6426f86af0d7a1ae45488abd237a459455051bd82161b948d551658206459236cc95700c213dc4ec80dd1006155422a91b10b760f743cf87a30d3a1c8436982eb0db146d685d8ab30a6e255c06e8803222e155455d845505c212142f28ab52362100c04886bd0d722a4455e83450c6246d285dd117027e200c88b848b1562120455a83c112ae13f4030855508aa276406e80910f5e418c85d51bb808e01b28dcc0dd0ff702443fd51b78e1a1c2c198862b236b04a421d91b38f621d228d8c9570dae1b3c175869d235f034c8005117900611544ab8ab9028613ec2a381051eae126424d8405235e136c2818ab70a6615343e390370142445a8d7c803235e2adc354906108521bea8d7c95709f6200c22a82e110fa21fc299915b0a9a1f242e491250da21b4c2e985dd09be46b688085309eaf14247ab51ab8dee1bd429885990be618a27abcf5715713fe637186fb0b3618a27abc80308aa0b8443e887f0bca3d5c36886cf22b61aec55b90b71ff13d5e40184550d523d5c55b50d18d3a43428d4c4e90dad469e7ff80f0a34b101c2bf515386ce454a8d1c5170dfd468628d8700a33f07ac192519d9f0a40dc82bd0571e5d200e8c08802a3371b7c36183690e19466627f8556a32f044409d5195806a01b28c8c655089d1e7e1ee879f0955462e26887af8e8e1ebc3fd518989ee29028c2c3051521401e35486fa9ef70b842f08f5690072ae44018ab108f2255c03084fb1ef62acc29a87c30f921f2c2e487a120c6401c55b91758a06437c35480cf20c203cc1cd9121899a0f627bdd121156e255c4018ab100c22ae423c8cb50286041427d85530a061aa43e590610f4244f47bd51218286041440189571562018455c8479196a14cc3e1913d0f96418c27d9189224144f6023806d006a0472890cab90a66200c55887c30f8e40dc0a18105222d43be2ff866e8e7b14cc30d895709f6119c55a84050856442c3e485c921dd17e6045873c889317e4224840ea22f))) (q (q (ReplayFast.packedGroup 6 0x164e2c992009daf11fc2164e4d9c9a3b5c83e8ecc9daf0a841528e3e9c9b393476b8efca45b1ad490cd2190a9948ae8358f2aa453037c07a488b8216222a913c6e5064548961ce84ac983f1a4c7924c07891215725fecc07183e0adc5fe4c0785420a746034ed7853a3b5a764c1e3064d365e6cb84a91d91353665d8c4b01623532911c47d0aa1488622884d70aad487e38f8604a43b186c7a3521b86061af481d521990021f1a90bd04b0961485630d842aa427017c190521181423d4a907d0630f963cca906c5090bbe0fd2905c30123c5424e1819092a41309e48a840058f360012903c05f017d48161a38388a403164437d51fd8c5610148fbc0a108a547761908fd91545023617081410119415e244864b0d1d18ee8d9843c818b034c1789000811b023406282e08a73481c37d40c58c763f9409e91dd06061af429c8ae312c22b744f18ae5207619d406e8ac51556018406245398c760c0c29c905712c514e631d86bd06063f9409e91dd0a7227845708adf01ba40ec33a8ac3155201848aa810306861b743a287470f02418c3fbc0f3204a03e414c83148a7304f483f85388ceb0c0c44645398a6614e435e83031fca279457380dd0cea2ab48aa810306863e143e387c3158e1424369869d0fed19d635e830302161b941a390830dee0c9434e85f501a647f443e8061158d18ee09e91dd0c7619d44b089e301ba2b9454d8add23ba47dc55591550e8e418c8fac0d323d30bc407a4675827a19d44af892712a6479c4b24675827a19d44f08ae115320d1435a80dd23ee2aa48aa82f1050e41da8f3cf33214b46743e34675827a47dc33a91e923ce275c06f86b50682034c178828701ea401616487f3a12e1ce233ad1f7240219d419883810fe61bec368861b0bc2177c340832100e603ec9018cb48fe71a743f9910902062a3c7978aae8fe714cc8fa87448ceb47dc9008533240a1b8433a86f1214a0e1480286cb08aa1a4233ac6fb0c3619d43f98389240f1a0c36847f3870a401422a847308f21a3c2ef8abe8ceb1bec30a861b0cea40142398467110a221c3f98acaa40b037437a869d214a14cc17591aea40711cc23c8abea4030374299849d0a722b9c54e8aad0d6a1b741a2915502061d143a38f851fde147426887c7101610041df84b10e0e1154233862b08962b628fbd0830d421b94085888911170d2419148899e4a0472328c3990a6118ee82986df0dee166434e91dd0d723d2c350870b070217bc8fe88891116194440d881d0c76258a445c89315c6223c3204889911622243208ade8ca314cc32891f6a3fb142481d86d7112a225c8fe51f986020a041c451658c921c42872c063017d43461cd842ca0ff0c0c82bc27d23c122463e98735017d223613e871586920e22328c47908ce2b1c3238ac0896314cc2a643a1a0963cca046c2e102820b848ee865120ae258456e8ac5027a278c86882e115363f9457280dd08f6018432c808d155603168aa907f0e8d023618180dd00c21274448888d02161b941a3908306460c9437b83890d3a1a9c14285f504ba034c314887d01e6104428787390e761cfc0628f850b921cc409184b10182023404783a10e2917762ee85d32201434609e89e301ba41b48b28ae4a0af19448ee82e120ae3f94872895912be2594299813d0f86249c3e485c9208e43444aa50e585c204f432890571fca477487289e115862b8423e80dd00c2154c3e387cb1f0a418c8aa80f3155247ce0679182a1cb14cc170865120ae0c0c09e91dd1e664394030834f071209e4190807305fa326a868d08321a2460e085811ca1cb1f242e487c71f0a3f944ed91f92306420a82bd1dd23e6206c40e895912be254c23b8533027a153449387c71f0a40dc55889550692439482b8964a3ef47dc2a651f3827a41b479687cb20c647cc8f489db00c2464a8f9c13d1e5a1f1c7c2903723e61f2c83180dd14862a4c82b8ac8a3ff16ec33851f99592455455151eb86ae195438850db8e1a1c4486d86d70dd21b9c2d585930afd43ce837870aa00b0bac8f54ee3867e040c3e38f852169194628491dd05c243cc802865112c22b74572813d13c603748fc8a9b23fe2aac08183430dba3cfc35786d7069e3b8c2f282fd064147fe447889302161b941a383250d7a1bd437b86d70bea47f62e88ff0a3f304f44f180dd22cb1ad48b28aab0dca1bd434e8f2f81ba034c17880f520021ce42878f851e5d47c63be877b1fde40a640390568ca30b8480290f323ba0b8409e902912be259449385330ca22554823c10306861b74823465192be3ccc09e89270f8e40dc7c2905712a61f343f8847d0ca140a6170813d23f247c423e8f2d0f8e1f347c287f120522b844f09155155219463728650a0533cb43e485c9205147ee0b981ce8ca31af437b86510dad47e609e8f2d0f8e1f247c290370b9247cc29991f1205947ce5708a9920ae27828f8c47d1e5a1f343f8869d0da2194437d5005a3ba4014449888f23e54016802881b103a47ca802d1f1200a222c44491f386ae439682986df0dee166443290e50e1d47c634e9052a1e747741c0838523e243cc572813d13c647e41a28ea904da47ca8fcc303153543ce17590f30d3a47e44af8ae1027a3cb44f087c70f9603747c2903720c603e482b805f15320c0419051f99e661f1c7c29037200a259409e892720ae) (ReplayFast.packedGroup 6 0xdc94947c58a8a1f120acc14502b14c6e06984fb0a6612bc3da8f85221145ce279853322e549ae27f84b8a16f140485b48058c6249ac3814783862a1e0c3c08fef100a4c6a991d03f024d4c862a584770f9a1fc43394fcb893e3f2a224c53100fe1122985c1110a8e4c2a897c6dd225d4c7e27d84f712293c4627f90609e1f0e541cc84309ca3150c9874e059e1e3ab432f8f10990306f40b14c7b8a5e1bda3c9cc7b1ca21e4c702819d19014c7636384eea637040c98cc343262f1c0498ac4cf02493ca602f8f2885030a041c7531382aa382c10a8eee86330c6429853118dca1bda987c39909424c36085930b8dca14c28c5c34323152406241921491db115490692151202116423588ec9203240422f88e8a42b0e541cc9214a6131b7c2a29307873212840828530a60b0e541cc861b0861394663d8c8d1c36062c728520d872a0e5c90653038a0612e26cbc2ad0536365a90bd21702494c0610e8628a5ff03b427752fd91ae0e7446d490d921a23fc1ce891a9fb7121c7ed52fb82e60d6c17352f9896a0eea97bc6a9210540262e990088bef16ac2fb857ea07340e487a52f5a29604a280ec50d0a36407285dca73138e0d145254c1988de2da2609c6450c7e15fa601c17305c92fae5f592f5184d2fee0a98151064d07760a381dc97d3138c27390ba97b32f6460c4be5a1823cca5f0cbfb17ca2fa41038be097f7304c5fd820d1805304e104821318254bd61098c08a5d33f4c0b552e582064422607c597038a00dc0b14c0583724ba25ffc33d066e27f25edc56f0c512f665ec8bdb033a30125ecc19f25c92f5e2da818297a72f645e98bfb03422f5a5e9c1a703362f4a5eccc0f17fe06745ec4c1997f62f5c0d28c18a5e728341ce8a0697db02445f652f1a5ae284a977c34315d14bb63b485a9008a4bae38d8170a5d316c40258182a5cf17ac0ef52e583562f4a971c5e90c094b862909260a3ab1ad48ea52df867a0cec19b89e8a5bb0d0c53952db866e274a96cc345068227e2021c04325954b5e19f8b38a5ab01ec0ef52d38bda077a968c6630b4a1712967c04525954b3619e8a64a59716a40b752c98c2615fa963cf8b1f663f7a962c0450b4e05ba961d04712814b062a885530a16130421c44b189e612c295fc16f0b8a4af63c2875e9faf3f5c0ef42c785560abc71e42c5858e133c1624c87833e069464352bb8a1201c295cc0271e453e5e2c592b71f2e181293ac5a50b0e49d495bc02d1e454ad603c81dea56702847ca42dd81960b7414752b18a064abe35490608c87190c1e5844aa55b10142418617076a10aa955c3f10b2a00e41dd40bb88ba02ea954c5910b321b3a953c4f90aa54a9626084cd0a9a412c092512f88ca18c440486ff0986132c2a68abd086d2026404880b0f62417c21b84c10a991b66318912f0d6a1b62821d0432215386668a8e19042e3a82951c0390b2a0fc41dc52a18bea167410f86289cab39547168e05032a31ca72ace55031206846404e559932062c72a529f8fe21f326fec59b0b3e1bea63dcc7b033e064c0d58c6698f737f40d2818d18f537066e0929f1d4937f66fe8c6aa53f387c1098d209b83370471f82091a713706103820d19e931866308dc1031636e294ec03500e1385694e8e151a1e084c744529da53a08040fd8cf4a53b4a5471f4e0ba53a382c67f81ff19d5382e1028e0aa53b34cc71c81fd1d053bbe777820104263842777cd0903f633c2745c6df0ded34f6777929d1d16080469e529d840608646804eef9dde39f41028d2aa537045c298529986223a328aec4f322b94a5e39a87d2a42f13cc90b52959a7207f47444e0b842e382a7c1c6ad1f0641826fec1991bf937866f082971b694a4e0de815ea52316740b0528f88e611f44d4528d827a2a82945c43b0e1f142c2a646c18e1e1c44360906e812f13ac07180e7012e1132944c5350a994a1e29a84710a99027604e8097812e008a002c00507494a1634884470d154a0e01d803f09714296852910aa23b1bdc88e86f4a503123430d8690a4d7145c21b4139827214b427584528e973ce437b4137a4d6491c7988105026e035c073874aa4ff05dc2dc527d88a2113c275852d02753f9e2808fe6a4f7035c08f511d8dbe446c88e508f864a423c18f52798d7e1c4284ac70d212a1c3a93bc4fb221549d62e292738f0a1d521d0c3a1216949c612381d0a2ef14cc8bb526f8d6a0b228ecd1d9074549b609e9246a4d7038c79852698c4e1bda933c447092d499622c9263880610ea930c61d0ded497e9258ab0a4bb078c18f525b850a489a92cc52b0e1d495e3188704a2e3039c8b8525580c203c2897c46d08060f048974d99853a3662929c69d200149460508136a49f15d4314524d820e103c298524b9fde1df231dc63b025549261ab87108233041c08c5247820a04627a1c0e11e8642d27abc3c11ead49160f7824d0dd21c4a921c7510e4948fe91f92452486399c1098cf8a48b07cc104820719fd490e0fd81fd1a2948fe91f8e1919ce0804704523fa47e33941068e0aa48307ec0ff8ea0a47f07dc0fa8cea9cdf3a8c68f82011cdd44ae003912aa47b00ec91dc5a11f5d48e6004923780320362907d20f01e948d606e8f43221148ce01e83bc9eaf01847ab52318a1a442a917c537095d41f683e844ca40314cc257455988da156283ec2550895)) (q (ReplayFast.packedGroup 6 0x50de20293df08a54ab613782631539456e23e8467163d428e19593e29e8f1014241842e8c87127c2a184050906190c9564a3d8a86428a30bd15b0245182e2a184050906190c7a386170c1628f28a6c1031562048c0458091229a2c82a1ac62b077e3fcaa0ec40508fe50728a7c47900c2453a548c09115214dbe04c936ea5874b0c4a854338c4e50c687f811ca1a314b421844ad819e4344256542f812227629cac267272950b63ff82e6a65f099c99750ef880a11fca13842f0c5643ba9abd35701e550ae1338672a853018c1ed5427880a11fc8e35245a48a095a905c34f2415503e20286270dee1bec217847f281d40ce03080be8e1f186c20284831e8e190c8198dfd220110e63a48f850f621f1c3878438a84b150c3218a3ca2bb034c8ae541f8a5610bc246940f8a5e14aca07811c957b1c2c386862b06624a2c093850f0a32153455e843aa78f119c29a854d0f8e3e14865941ea55b4ab49e34a3d8afe3d8451e54238a1e1532925d24b0251508636183530e21507e2018ab981222ae2a0ec3a90859255e09189570a1e432c3e390a6a5171d247c287b10f8e4a2a3e2c4050f89397e9d4842c9c8718ac88b4cb19962390c0c58e5ea8370f2c2775419807a0fda8cfc113233e008aa0bc6df206507360b981cca82b033c08f54138b360ef2a08c10b17f54b5e97792d71609503e21892f9807a4be2a06c78f20be4a9a9a9d23521b2143c9a952cd866a4b32a05c4b922d241a255bc3c1254e1f1c8658ab6a39f473c3c754098076057a9cfd39f12f9412e82592e4a80f038419c8128a80b4104799540382a6053c1745401865e2b229ffc3291be14c9e19e9326a53f4a7c33853fd82a6054418f53fb9bfa0ef29fcc03b1f454fde35293aca323022c8c853f58b36166483047b38f661d3409153f3a7e611dc22f8bc0a7e72e842328b96a7e314b408d53ef8eb610c27eec0511fb94fb619c80e121414ce60b99338a7d711e406053e98f220dea9f3c26f06f54f96081918aa7c7098c1bd503fa07e04929d6d02f27594f860b986c306d20b9a895d12b23294f7e26e8530a64709bc0489322a7bb042c29853db8c3e10ba3dec7910f794f6632a93ac84d709ac1bf53d784d20df28b1c45922c54f561e093c4a5df0d1497753d3819e457a9e8c26315c935866908c8f014a3582899c6c522654f16048840327894f3e2cd83b6a79b0d6c99a47ab88ea021c3d58c06a79714142428556a78b04a48d993c4a2cb1b0c1b491648bf717ec20753c984de0dfa9e3cf610a614f1622e8438a31b11bc201918ca7870b4427753c189fe41a29dfc505078a12141fb4fcf872e3f3a9dec265065e0dfa3d5c0bd0e6a1eaa9ddc6e5064a3d440f68628a7731cb405f53b78e5a02f29dac3c123714ece2cd859107e94ec67ad9324a75f1e2c1be53ad8d860da43894f778e6202fa603c475010e180420f451d8c8e12246038f770aad131e29f8403012211749a48123098e14743a253ab88064caa9d4c52d023942d63569068a0ef1ab431186f89e8703747a190b5053e41da88dc6df2236405a9d3c6a5205d4e969d28b35067a2d7a9d2c33506862e229d1c52f0239089e30c85a1044d38c676f82b51c614e8629284529f8b00fc7e2539f873a26029cec06118c94e6e6fe83b68e5f1cbc05f539980763efa9cbc59926014e563008672a72747c41a282c8a72300ec9bd457981920a422b6c56d0af218a29c7c6e303dd4e3608481eea49f15a4927538b8bea07ba9c4c14d02a2088a210c29d1c61107620e850b08414e1e9c38343067e2ca29c3cb5f068a2bca9c2c29f1d89455e1f49156a7070c1c13c8386a70305d40e8537f812210e216fc04700d5039616f82e701ca0a429bec0dd23c94dee2ce8faea6f30d148114fa38b423efa25fcfa3097d40a63a39028a6ef0f34229537580be29821c0c3811be14dce0f18256a6e301f412c536f813e008a9b6c061161d4dae0308aeaa6d32bac8aa8b0e8c1b18342bf536780be03029b2c27d0719446e88d86f6a6c7037c9155361916622d4011473d87f61cf41fc535f8b3648ca9aec39d1e15433e3e98473219d45f6235839d22fa15329adc44f08a60f1424d44bf9f5a12fa9acc473251148260818af486030c04904535781ba033c55953558df21fe628087f8a6a7419493b535187aa03029a7c7f10f194d3606e90aaa64f0ce419a8af6a5bf4b7c9938a04a13f427c094534b84d2098c19053498806024409191b30871431e1be90c705914d1e19490aea68b0cbc131837e9d93042c3728ec8a6870cf47f6851b2035408e06f80f51e861ce428d903720454d06081833521414cfe06a80d700454cf6085835b1ea14cee4f3809115b54ce6324836904b1490670e92411cd94cde1b186eb266b042c7a753338212046a998c397094213ba926c019094a4932997c6010cdd4cb611d82370e253a8e118822f05cd347e68f84a919991036084840d01093a7626f84a305220b926c9ce9d1d4612a46c95327866a4c9a747ce8f1da20c4477a532b893a14dc28e532981323d52423c845108e008a1bbc26306560dda912c53724494c9e199833713ed3e5e10b8f96a48b01f4922455989ea1562980c5f526014b6619d92d8a56b07dc95a5325806a01aa643c1a3190d4576299915c858f0acc163524183e6490207bc2f101ed4be62cf92f8a527) (q (ReplayFast.packedGroup 6 0x3ccc31587c70e0a0cc404c825305ce156c3ff470f9e7e13ec06e914d024215240a182bd0aa61f1c7c290370e1e3d4ca13808b0c56048c28d86ff0d5e1f1c7c280dd1ea6022c094833108fe0f14a1384fb0a124d5c9ef805907ee0ff41ca83ad0bca292443483030132094ca16470f857a3cfc27d85530f8e1c3c3e5906321963e1406e928115222d3c520805900be23ba940c4fb16a60244a29935714c60164180514d87524ac258dc47d08ce2d4a477c30114bd22b630b82bd163650943e5906311de22b44c38b5b1686037427d8a42915b23bc15e8617163650943e687f10fa61cd43e390cb1f0a04842a4814306e24674456897b130a259c548897f281e0234133920b00e6250403185bf0182329c10c942a915b0af430b8b1b284a1f1c8ce88ef0f96418c09085490286037427d88ad229a503c9408061229e03cc51f9025055e0a647668efd1f2638fa98cc219194d4a0627d8aeb167a45749058a3f23f3017c52e514d89f6037458d94250f96418c5a78a43167523be15e8617163650943e590630f4223bc4c38b4309f601848ba48ef8a060af458d94250f8e04842a48143233a23bc83f896691df0af458d94250f8e467428181210a92050c477907f8d52424a58dc47d08f22d02477c4fb0f96418c3d08af515d64dac23e9174915b432c7c28a910ff62d02387d0cb1f0a2bd45488aee8c2f04842a481430c2e1f1c799907f11de1234906948d24361c3c26284c309f642ac4dc470f9e66154c23388ad23aa24643878bc2915b22b43878b1a91df41fc30b87c728fa3ccca3d8ba311de23c41a1937f0e1e2e5a86ac2fd21a941fe30b87c71e6604842a48143057a41fca46921b16b6260479f8af0a0ff51ec9da4617824215240a18f8528f647e498a8ab10c2e486c4bb80dd2299185e30b8f3328fa2e8a30bc1030f96418c83f80dd0c2e4a0283fcab120fe25da940c10301ba13ec0918091173a290c5e151f9a3f2177c0908549028609f494051f9a8f604842a48143057a47e42028483276a240498c88210e1d4ed6799947d16794c6627d80dd291611e4030914f26ae32d4175808b00e611342f091a989ae46a28fcd319276a50948ce861b0df61a748fc907f12cd47e698c91f922ba2d3aa46c503091a177c1d48fe707f20fd4274804d0dae0c1c992548b96864674a4551e186064782a45d07f15d551ee30d9006a84b51f42a984fb12f54ed68658f85130e2d0c9da8b54a633119c23c8b3aa3f303748658f8529021feca29833115d647e452e5315820640dc7c286dd26312fee19e8631262918f608586e517f6137c27286bb0d6e14c49878f3b080e51ea305c4050dca2fec30d84830c7a182c37c859f284951ee7f886f8a8b30384a2c537f8122119ca3d85530a1e142c260812723664dfaa44c4c50f65521e28785508f6702443d9843aa39b1ae432a91cc957b1c34198809108ce2af426284c1236e146431d517789e60aac1569176a7d34fa43e94d29a33a34a2a42c3c10871520e30f84309ffb0cf47fe548188ce4582a3fc1270252146c264547d88f24a9aa3dc4670aa245843e3547985da4d0aa3bc50309dd41ae8358552a39b0d8c8e654758bc21b5a15ec54902420af41b88142a8e720043c353159e661f1c382cf85206e1c0c382851b2629480619e87870f1e1fb481b905f222748c42644ea385da4062445c3050da90af62a4812102860af481a918325ee480415f8c091116444c751808ca2270d1c9fe86bd06063ccc23e86e50aa64a9c37b908309e2266c307946b1fe13a8e3e687f1021611f413386bd06060d1c37286f7064a48142ff8ea30ce6136c8895201a40226da445c6e521061a84792888aa8e30f2c9944ceb842233aaa37c6bb0dad4fce2df8cb69a531f1c2a84c098042003c06c4775a0d63cb215ed183206a4bdc15e82bf8dca49a215ec1210a92050c06784fb01ba042c04686e521061a7435085cb181203d49a9873b06621dd419182851e4a0afc15e8303042634a2604c6e50dee420c350946902162fec17582fd18124c3c79d86bb1116032479280d9068e48141928233046a50dc13c8ea309b6138436b85310ba2109401a93f3196a018453c546d82ee0752a35c5d10dad419683280f29813309c1548c08a8d348f49c886f8a8cf034c835536d964250749b643018bca0c0251fca3f01f1357e66280b11abd519625284a3051d201638284cb1009518e34e87e2a2a317848a8545b8e72418c7c287cb28b5518639c80f8a8bf10149bb545580be5152a2ed05f1fde516e93b850f22113cfe27d80dd068a1ad4852901d0a1e3cfa900c4f30b973ccc2e59200a8b31ad479f54578a0641a28e2d1c510153df60328f7ca1df09b4877545585ee03e29abc0dd0f96418c3e38f8526ad514e04893df89f603743e590630f8e3e1402f93568c7b1bbc31e93de8baf175c3685161a1963e140488129024e13348b0545181ba04a29efc543080a120c9ef9166a80711f4a27504ba0963caa9d6c6c306d2500c9d6544fa082154a2ecc32f267a2b322e7c5d90b9d51360528caa8b9f173c2bf544b88120212a24c6270455194625086509ce30804738544784c602f2a22c47d0aa548068c19083019e1a74900544388ce2d92a20c47908fa2daaa1fc4310866101424c543d880a113aa1dc6270df150e6219842f096a2aea255c5330955) (ReplayFast.packedGroup 6 0x432c81b914509961bfaa45c4710aa14d961aa93648f071b7408183430f05103e050840ea8a70444a295489866e0de2a43c6df20f61934829548589124602a3fc0e11d920a149ab547b86b63bc2a29c3611ea13cde09f8f36a89f141ca17c13f20293fde7fb86e720f542b619490aca403478c3e347438f0e48043a190372343130c8d0536d86ce4db22d6c6f50da21b4c2d69100a0330bd480c542d82163d427c0cf81262a1f1aa15c2fb09f6513c1bc5425818e0362a11c0d305e2469a9efc5910da14f6e1a481ee9f8f3f1c3e04d7f9afe35f46f782b31bbd35fe9ed8d7b055a35fa9edc2ab0572378a96ac5eb25a94ede1f483b6a76b07c4314405389b60b6402953939b8e379c18683131b89371e18683111b8d01562d8805380aa060c02984ee9ddf2da42318b7a9c17382c7778219040633929bfc65f25c54dc632e92e28edb1d7c3b6816f82de000c0ef522985ea48a2523c4fd148d49461aa9250a6db03a4050936b820a04ea9b4c09117824eda8d3d1a713354d5e35a93928c0f07fc3034ec5a6ae0abc1518ec4a6af368414b8d9aa68f062c0ce8e52a64f4c6439e849aa6434c849938d8b053e38a2993c2b5053a366a990ce3f1b4e0a8c76653198a12141c24d53078816114a790c6630cd23c8297dc4171f2d4b7e31891e2a5871d6c7df859707f54a9623980870fea4a2e94b80bca503076c7d9816c9e273c4c75c86611d653c4e33286631e253b7e349828c9d97040c070833f0255120e202848327b516de36f85b69d8716140ee83a30f2a1d6271ec1c700d5386670c82490445386601d8fc1049208a2675ce1919d5389e9b881ee884310847138ecb05523b0a210c4211c7a0a5c76f4421852a1082456c467115949ee2a39306a44b133ca3951eb8d7a0c1497d51e3a19640dc21d45d78d761adc2bf8ff10bad191e32390b0a34717d42f883249c7300dc0b24e1d833e4ada0dac04b036a01c270cce1d1c32081c1048d329c33387468e82131c31387610a821704163452675ce1d19d6339c10c8e1899d7083c6754e1d9c3a33c41068e3885971ad4165518b84ee304c3455033a7461bda55cd0cb1f0a2ae23fac53508e6154221bc7ef0fea432c82f85510aa6142c26084369eff11e4819443b887a10ec26591a2997332e43808807101613447f78515025532e628d85131efe04aa58dc46717821f1ca438b1a887f04a409384cd099e146428d843f19721c1a8a5c46729022c845e1c7c717853cc609f8f30a27300942c1841721e30f541d14d9f843e4dea140c30705013676a208b6908f62e1a6c1cd9d1b3e0adc6c150ef84de43049114f2f867a3cba872c6df0caa41ea83fc6b923d53f9e17683749f03040c36e90f10aa53cbe81b8f8528fd2f2659c8631166d2f0e0948127098a508a5e0d0cb1f0a50ba5a7c26921c92c863a4928b0f62130421e4b1b8aa2154c285948893b302447c290cb22c20cc4388862b13b12ace23391610f8e4dfa091c5490242050c83681229523452c9724a4385f64d1a520d32725bd12ae27984aa933713d491248899f02222249ed27b12791fee23187fa8f3f13d43cf48ef89ee3cba43ec4f710f9232e373823b01c922b623e847917351c3e03087f6896f12dc388461785fa3ca22fec073196910e61a181030122119c21c44ad8ba21b3a21cd18b254a10e2129c4f904a5101e265870684a711e40489484824704842a48143057a185c12984ad0a121c3c091883b107245344dc8f330f8e3e145588977069e0c0c35e90930dae0e2435386a10ba203942bf8f3b220208ec11784070bf9048e30b8253095a1c3c2848103024215240a180dd229a22b4796847d0f8e3e145588123011602447a98b211786424c34e915c915b2f3c79987c71f0a048c04580911ea62f22387c1210a92050c1b890470dba0d0c98a85330f8e4dfc387914d136e26b423e847f281e3bd4196808c8e1f5174796880b0e0618aca13914d178112b61298617024215240a18371057a12b4456870f137e2684a3e87c70fa63e1439a8ab112ee0d3c181855b137214cc905838900e64b0c12e827500c616fc060932126320232387c617024215240a18253095a22b408182bd01ba13ec2a9870f0f8e1f2c3e68f8520c61fc455892e502460cc404588cb11de03e407982eb019e0e2412e811d274614b408481070dee1bd42ff860f0c4e3e74337867303de18ac2dd8e8f093246a422948ef80c2017c9b4920b14f9232e06e84fb095a22b42a987cb20c62f3c5218ba8915b11f423c8ba88e1f140c27d80dd0206154c3e387cb1f0a418c55881230122437c35480cf21264db407944ada3aa411c98a85330f8e51f4256899b12d6156e281907e895b4c543e3947d208e14cc8ea80dd1e5a42ac5868ba10d5e0c0c281913884a7185c090854902860af44568253130e2d8406e84fb1e5a11f43e387c91f0a17242ad8b5b0a661c3c5aa84051ea611fc256808b15651c3e3e39481066202449ef8a65060e478a2adc7cb20c61f1c8658f8509f6037428482bd283a0ea47f38b55019e46e4a2980f3077e299402c85e507f5094e15e914d04a6208c4108981130a13cc2998f3308fa42943e387cd12ce3e1486587f1152225fc87794271282193c3298ff11fb1094e8a681210a92050c15e8f3f0e1e115423e8b1b119a232c57a8b59080a3d4ca1383030d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4c95c54b58d524ac436883e92281454e07486bd22a5515617d9454a26b0bec89a508d89fa4232a59c4fd1ead1ebe0488463078203743d78a46a9034a0c91d480389fa01844014bc393ca41544ed41cf829e05340e742538122094ca408bc2a9631aec2e686d68ebb0bc43ae50219baa40846ef54af806a0b7a3e0c0290f81524600b802101da4cc2a44c5290235519e01a80d8a8c30c849a580fb28ce25645608ac301ba458427b9460a8cf519c4ae809122c21cb45a7546781ba1cbc0488acb15aa515606991a68a9f140c95886a921be42e436785952252035c2a7475d868a1ad406f86dd050e1d72a06c0cf01a6437c4f0540589f64fae06f94548c87190c56d50c9a5621aa46fe90c8826f04f41aa8136a4bf038492f82c8a75f254c0708926a57f018c95f53a788e6476a95fc53729214ab69488fbd0df54a2e0488bc1277149164b28ae1155e2cae27b8b2aa00f4ac4803859b24891d76081875c8e5f01843978a46a23b1b7c88e4457a516117c22b528b958a116455f509b95a212245654f43a1064bdc34e88ef15bd372606780d321be2b823aecf4321351cae395875c8cf317bc33c86288fb716942e28dc90fb518e63df863899ab17fc66a525983e23d72900c1f1006e057a8d5c1f1252537160c685a7008a4afa3cbc7970c0533566e28cd919aa080c6704df5895237d27f1c6831fc5320601b8c80a2b700e4099505989d21b3a793c1bb252137263ab81dc9b8b37146e482011bd9371610c82051b8912fe2ce8f27097d3fae1e8806c9f731a641484f8f89ee037c17a94671e65181e2c58f8f0c0d12f67cc84bc96570cd408193a68e0b0cf4382443b8e9a20343a487b1012218c421d4b278a121af418291ec964b0cf438290b2963f130c07c4b17a67e437a586d17109dd2c0e36e870295eb48042584a9da52e2d3a52bd40d06f927d6088853092eb430c07848b587360f6225bd259096d22ce0368cb490cb120421647d584d202fa385c62b0e05154694585508c9b1934858463d86ea3fac7b745dd82163ee498845cb8b961ae4272cb2b0bba27d452b8b03067a1394385897489cb295c581833d164e13947b8811721be219459244e589ca022c2e584e901222c7c26f87d70d5e22cc45a86bb12ea3fc406e908321562bd2272ca5716060cf42e586af09ca137c45988b512ea0374094874d101a18f438086db0d761adc37b8f39235518f62e586af0faa18f457a45dd8bba513c59345dd9656172c3578a57160641642ee863d15ea0cdc36e87011016417c79992a7164a453458645dd8b96041458b85350aa21f1c81b85dd0d5e13b4050813b06620d8438086dd15e9177658b8a57160604142e586af09da456c3808331066e04ec57a808b0bba514c9528a9ca2b704142e584e509be13b436d86dd0a622bd41b0813b064a02542fd505988f211cc8ad8b0d24222c5a7c1c06127d5177652b8b0328a64ab22e5ca571606177459389750b9627d417d8f83164a034c9d78af520e241645955071a80a41c29d7c5dd164e4826a319082a0e30ca4a444f8394ae172c4fa81050a8e22cc45a90df256200f43548503093e1b4c36783090b2a174c88891011f861bca2e5c5dd164e295c58185cb164a25d47c18b2b0dbe1c3419882fb25ee437c57a80cf20e1172e2ee8b2709e6172c90453a785f64d9e0699234a413295c5818af5148625d27c1cf8312e9449617c837c9f07295c581833d0bba2c9c385c4fb28b6295c58182fb21b2033c06990df16491776a2789f514ae2c0c3858b2b067a219459284ff116622d435486d30dea1b3c2ee830890cb295c581897505f63e0a385ca57160625d4a2789f505f62194198870b164a3e0e3db80d309ee1a7491a908324111c2e36f870b116622d427f86f51f064e9a7c5d063275d3d4e06e82ff1b051cce399878e94af44947c58b2b14ae0cc494689f512ea03749b38af5020645543a38f850f42418c3e38f2b162e52bc586914d1ea62c948ad9216a95f13ec23c8061096245d45924f53a84e09547a953678692295a7c5c35714af295c7a58b2a94af4a344fa897501ba0dc4a578141164e048c58b85351e5611cc3e98f8b0e6a0e2412e827904ea2a7452b808726cd3e2e1758f291f1552be94689f51be60d0c8408af4a95b165436754ab8a124462892d01f164d43c631391249f173e2c581830714ad3e2e181830514e1380e28483fc99634fc421847c18b0a43c20b7c5a90bda05ba2b0c7570eca3e2c2b087c082ab05547018199196105560aa81a5196152a619e80dd2789529e30e931086cb0d947a5442b875210aaa1bc543286d52961b680a10e2614ac297845309d604eaa51c0e10d6a0bb499cd357053e4d0a792d4651e4a1a642985245a1be4ac406b83b88c9305cc99c8649248943f687e910a9fc32f742fa8fe103dd416e24b905b09315286016949f8bd601e4044949d8e46077aa4dc4a30521335e11e845287af106432d83d684c34d2c170826104ce29c262dccd7014a316a7d0cfa1011138261028e08a9331a743db4f458a060eea718c5030b59360e02f84f71e8a4b923e8cd830fa238c2710c2b71c41525e15084209c47525c14d82b11c45525e71582a51d8152560df8fa8a9270324792834705215246237839d0f3d18ee1e08463012218eaa47c46917813fde33d8ff6a56f162c10b92b6a91b) (ReplayFast.packedGroup 6 0x1c0435887030c6618d4264909321ea1f2c3d083c10722204c0308737a19203e41ec858505fe1cda417c00f002e0d9c03680611955127643a84e5072a4ac426a944f263e0cdc29d800f002e215447a849d078220bc458887306ce01b46554873a89e01948a98872905f037c8e990f489cb1c841ca92b1289e4c7c19b8509221a139444b88b089cb0e5495883370dba13544178b4f09ca202c82f8f330aa6119448b44e5a1ea424c2724b4f8a120e541cb88ed0bbe154c1fd87c700b240dc38084c90d5e03e4175903a90eb290c4178395072e218446184f7289e248479987cb0fa6418c3c88735217a248c4768875169e177c28483fb221a016445b80df05ea03e25a7c3990a8e1284082853111fe003c00b90a300c201b444d8cb50c3a124ca0f86fa90eb04141988333116e03a4886813b0a12022c47f8b4f10ea454e1829152a17b20bca278921020a42f41988333116e03a4886813b0a1209bc0458f7f11fd42f6417826f06fa0bac17a82ff116e454c43a50938dba18c438148d991da245a461c3952562246a42ac39525622452417d3090d7215140108017233603b4a4893310a0620bc42a43a182060e82417c33305ea20bc5218329208a215a42ac00f0042007400b8a43108d20be521885a84d70bfc13546518216194226ac8c30a8242f441784d511b2424c5218854a127513c4614d978d7a4cc2489c6e51b2d2446030890f873a32ba461d215122620bc26a88d91222424c4618af5121e491617d9070a1274854489882f09aa236448884fb072a1b946cb8855067a0bec9a980d3212548562a290bd242a4c2442a5215905e135452188d8891f123c90a520f82160dba85ed30f1185424e958890e9b2f151c08886509157150498744d595ea243c90788ab06063f94489933b10aa135485e882f0d3a365c461810306864c6c9224d9789aa139c98744d5a50213548c188c289ab483c4558d9709aa424c34e8af5121e1af49988911267621547f2891302060d0c98d882e9b2f2bd4487920f11561af4998891109e64cec42a92811fca244c1ca857b004220bc069930f11860a440818343246a365c98d53318a82141c998533ba41e0d44455528195ea302271cc1c51c71483e9079245a03e2442907caf5105e243c8f4c4f32227034c06f82f1241d443635e854701d24cc2883c5270a4213ba864c4f9220d42460b9828290070cd45b0461981ba200a306c6190c19408e10d8c80a02f07047d150078bd64ad27c5c0a71acd3d0e2008e538c564d6a6e4c0df23d131060538c40958f2b1c57ac39525612b1e28190c8954f066c7294a458c6252324efc4650c622bd207ac4fb06f21e1c3c5878f206e418c82f911301e9256e87a88070ef60d0444a4897a1ea201c3bd88958d6a4122441c0df1f150d8ea2783629103169c94043639ee205044ef8a4505c20d8c553833901c222044b1905512b2220c4ad918109124f544ae488385c2424481a84d909fe255480b91d5248922061708dc9158e220444b8895290e2b9c8ea8f431559220617a833920aa401c44188811586521c27b8ac92946408a563c7ad158e426e24791809b93038417a83391f1640043d78a470e721cec7c287a71562501c79a80a7015e143c28c8dc90bfe107c84d861b112e2254a438ae6a137426c8c04dc98dee4c4436f8aae954f172c4a99055152646042479007152a515454c436385c209bc5538953230203741b18a9f1b9210fc54b84851526430e17d837d2186291a1b1cf4b14860d8c5474aa781c20ce4a0682f51f164d041be87871f0a4674a03809123024cec85886b90caa4434553533b9592121499d540d85da206c40e833901c24d041be89550f0e420c8ce864d12c93e2e03084fd05ea2f0e7c580f893bf3dc452289d513be0504170892700c2037c27e82f501f2418c3c58bc313ca09bc1be833106764ec67a589e69787249c1e89181091e2774803945513c1277e52289d51ee22f0c4ed9181090a050449389df1086210417082f5226e521c4f3513784de0cec40290b2a00303748ce82f52979372619c833d153d2916522919b203e0b8443189e7230211544b280dd05f637245218aaf25ee420c570869d09ee400486c850f0a1614dc39c8ab915a6120456d51039eb63dcc0354a45948a407c1704a45a762206c40e8a45067a460428386bd08aa5184881905528ea12242a7940d0641440e9d89181148a0cf44b1913704de255498a832922055186848848112c610fc4ae53b19ee229140a082e1067a4ec482a814105c24604a3a8455091e12241909007281b0be4a3053b1948a0504170833d230244dc521833d01ba2ab421f826f05f62a9c1be84850f1652fc55151378a821b94085835b262230cc89b91bc948b3dc40a0813f124e530c17089e504de150428386bd281a0bec9d88305164e3a6436b89db039629129d8c3210506017c60d8c8f27623652a2ac06128a9530e7b8813f10862104493814105c219645e1806123021af4247854f13ba51544f0519fa822467aa3ac6bd060a51d2a60c6bd0bc20c1436b54bfa0c6291a824c0df050e4122813c705204d52f639c8a46a97703848f882caa9730cec8ce82f5216551d62839474a96f4c54881443f88d210fa7e9cfd30085201681b90cb0c6211a44024de19bc2376221fc33d087718c421d8091087d427684e87029fa7)) (q (ReplayFast.packedGroup 6 0x22fa3d8c39510a62124263884f073a30d498743d789aa119c2a48065072a0e5c24b87b110220244429884910be21342638ffb04de0f5c2588861109e1f34318850907ea1fc48ff48118a92125c00b801d0146204426a47b18a92125c00b801d0146135423380650f62204c42447b18a92125c00b801d01461354233834d1022024442f87b110c120462338d7287ef17e448983f7217e01941ca92b1001e008440888bb01b249b2408c065118214d426a84671046429c3e39037119e0e5495888c50a92204444f910d0a1222fc249935c902340c436d927a87ef15240328395001e0e5c00b8497102222fc28483f707ea179403546518a120fea2fcc6510bf213541cc84a1003a005c985930f0146205c15e8bec8ca317e41cc84a1261617e44599081001e005c03685f90ca213542338549057a213c030903510c213542bb85730cae126442f8631196522ce2fc865109aa15dc2b98d510cae22cc15e886110be18c461e930e916715dc2fc86510ae6354432b8017003a028c26a8abd10c2217c3188bf7261d21ae17d80f08bf3152403284d508ce17e44668811117e35243e387cb1f0a418c411886b1092255c06e8d4723ca050c4e0486b89f614241ca8397221a227ca02886b0bca0fec02c91929023152403284d507a2126441183d108ce003c00b8061116517e603284d5001e15dc00e80171aa222fc408887b03de17e445d882300da01845a7813d19aa186c6314b4f80ca135400e8017014621240488123189517e6408887b1aa222fc13185f9169e208a2fccd8310461f1c8658f850782119c8dc85f9020a21226c1c4671a930e546a445f989f2119c7ab88490f961f4c8318735211a48a47bf80db0bf2227a5a7c395169d3546246920c9a9312c495888c49a8f18ac3188635119d2d3e067930301a62312375c5bf21c5194637585450ca11f5602f87d496430bec9a24abd97da4c3a4abc0dd0122119c5908956956f0cfc0709216824f0d0c09349218dba0d0490c48ed81ba360a46cc61d0d15230e09e9364912f425c8244875a6122482439c26f06f921be137832906fd211e40b93091075206636e83370c62427207ac33701e90f5e23284b10f961e843e487a70a6613e41e08403073a0f5c55b439187222062417c0e926d5204e0488d728c930da4361827b0c9120461ca8399290518ee08180dd26910e46030805f10dd094e284830723d9019612986b90a8a0e4403284d51e9642c4198862b1022237c4198fe506b222c442d949101be040c284863b11e92046129806509aa42c431586df0d7241b455e916f1099203e279917c8f6313542bb85730cb218c432b84971e311cde6f38dc71bb11c3e04886dd08d210f221cc4fd0e1d094e010830b0af60a4426a83910f62003c1298855094e03641c8883301a613dc03288df09aa007400b926d0146216c081834301224d9c6a382951a91094e26a83910f6213540328395001e008495880d904a6209c41884f30a6610e4936881684a713ec010800f072a4ac406c84d508ce1b74032873711b649b442b810306864f9406e8091278e458421e87c704a51cde233873722b91ece34e86f48f630e5400780211076248423388c32562457406c87378d3a1ace9d186f48d63040c9be46358d724922319d3131c15158e21085631c42388a2b1c421055a388a272d1c521e9131e1ca92b110ad0e460328391203e513c426439180ca13541c8918108aa407c41383952562236c29b80dd0806040c24787b30db61b74315907b11cd123e06e84c68723048403284d5003a005c0518391203e235a1c8c00f002e1eb403683910122407c469806118a510f63a6880d0e921ec43188343080e10f21c8d01f104d019626a839500ca158c272833502060e44319881f2562460435e8d971062115406d900b06521d140488635105a123c99188368c6b040c29d840326561b6c36e91b7107518ce1c8856309ca019416085070a82524435c91d51075180e39192e687230e4403288328ac70e44032944f106513960328816873f18c4784439180ca0e4440b8103066a0e5427292b11f0220c441d92171e9603841b4881e872345bc03284d5072a0e44958880f107620c436e833709e614cc27284b1245a48643e3881f0d661ac481b910d21261c0c28488370c6620ac1b38eff073a0e7c41685630c361f943018f0689cb135423288ed106d12761ca92b1122d117e248920c84a70e5495882531216117c4824253872a4ac4129445f91da485a129c4d5003a005c233809104a6048c05184b11aa223c4246891680cb21d419b86dd148613541ca8391001e008400e80172562117c408885709ee127442d8f330f8e1f2c81b87a120c61c0c38090f52126132431a86330d62211c42f8b4f109e1cdc02c8065107e0c1413d9150893b0cdc0078021003a005c24e8897108d12761ca92b110ae003c0108d9701b20bec0698dab05aa368222fc395256221d419b84d5289e4c7c24e880d0fa643d4849845f09ca22c447a8509221913961ca92b11e6623642a9445f872a4ac4a27931f09aa139422f855289cb0f44a27882f1161127639084d5289e0e549588875066e139424e881311e23ccc3e3903721ea424c45288f706ce23b478193050925204e26a8337105e204a39bc3c108be1cda409c3370dba0e54958944f263e117c2a987c7206e) (ReplayFast.packedGroup 6 0xbc44a14d9b89f643f2127c24f0b710a566cd82951b55366e76682ab1b3537666df8ddd1dbe16346fc82bb1b01185630a861b2562404c01e91290265375e9bd923b0df50e3e183838e9a1f1b941934ce599ca3a947388d2099cb3394744820d1a1d375660982569b5f061c72b4aa783122a9a6cbcd971c66387c0d38c769b2f365c64d819b191d365e0d091de9b170e5c1cc844b00c934369c786f69a13135c82c45638a6e158a565c15118252b06609868a8d4b1b8435286f488af115c56b8acb08d62b02609c64b00ca304a29dc53b275533fe7378cff1a6e07dc7434cff841a07d46864ce583ee33560fa8d3883f333540fc8cff03ee339267fc1f91d06083468441f9841e08440fc8cfe99cf00dc9bd41f383e6339a607c037181e48ec3684d7f9eba52048304ce79cce339c10b8e0899cf339c0ff8cf89afb3b146cb8d8a9af717347f84d7984ba02dc0558d5e98b3042c1924c5798ae063462c49c980c22722448c47d11223cb2339c47d0ce50aa66d8811a85370a6c1548dbd0fd60aba154cd7f053735ec14d8dd71af20aa41568daf27f2376a14dc29705360a5414c8def1b664fe46be4d7b9bbe3754810829f054235ec9fc8de29af337546eb82ab1af1370e29a84e49b6314bc9344d778fde19ba440c31f1faa0c92000c00111010abe6bb8ddf1b660abc6be4d779aee36c415a8d7a9aef0aa41558d769b7b42246de82b7055a36c26decde3055236f26bfcdc31afe3e740058fa29b8700ec2bc85691f7d1cde39b93931bb20c3c6e1494b928e0e744a54e2d8c4e50fa70dce2d0342069c70d4e2d9d2e067471646418c823942736c33b2459399e0f992408893112409d4e518a121ae48934e2981d20d9c8bf4e239e2244fc9e04ab589fa1e848318ab507b1388632d92e29c3b162401783a29c232e740488a1e9c17161c0d28f2297b715945ed4e0180f2062c0fe80428dd31a8434d42d585aa13ba2cbc597037e179a373c6e70dd240bc93c4dff856215e42104dd9a726375a189cef106263b326e3c14f02a2095a189c3131d11365e71982991c5131fe6cb8c7e82f705ec1734d8385e2360a6d5c2991b4d365e6cb8e5a9b4b0a5c71f4d97834a38026c4c4a52935361672880649b070a1c7604d758b2a4eda6b7c65f0bd2105c3024d6d83264b12161c18f058635462d4816c9a9300dc0e0806a82cb070c0b24d47a7f20472699c037093e129406c4d1f8072504a68ec587031a169c2e24d1987a201ca014c3d5005133c6294811c99cb07d46994cd599aa339467c82031a29339610c82051ccd335668e8e6d04023a820f9c1f3041208440fb8e1083e7335467881f31a1133560fc820b19c932ce9fc9060972711e423e8b928fa3127c298456389ea426218dcf2f0f8d0b1e23a847d17210ac63e8831b058e36141588da48843158c71184208ac7525c2b1431b8fa20b1c15482ad1b11077e1e88132808717b40218fb303bd0c6618d831898d7347c68c4c63876e4744a564c4b80c232ba61ac08b26d5055e0ab8a8897ef19fc9334743867a1d0a029c4ed00a500a60148ec297e30cd47c04bef89fa453a430c03310c12fb629a93a697c3082470e4bc18122452a407c535101d230625288c08037007400d48ab8b1e22aa5a7c1f925a906d601b81b48bf700dc80b4083810617ea480c4fd22e9182e480860a8f57099c3d54abd89f648aa54ec4fb26c5270623a932e92af11d49ca491389f64d4a46cc0e126ad23062708e9c8037006c7c848b789f64362459c33d25dd22ae01983a68f872a743e148a984de40fc1bd84c52805229613793ed06fa143c3c7905f2445227e0e18fa2897b3ef425e48618b1e47640ac4001800600049748f2290a7162c79148499c5a06646ff48119936062c719476fa51e26ec23a89a682bf05840af8567001207ba32bc58b257113562708530896f10bc24c83ad0861117e138876f02d90e7e32a94a481770db432a80a1096d019640880650176214c42440bb873e218405d889f1ff6239a05dc89f0176141c2ab8455114a13541cf8091002e204400e80a301760e5432b909b08be234c97e8d6e914b0e7c05d881109aa0e5400e801724d6033c41380a30122195c22f94b311a5195e37e84d50aee15cc47186570c6235d244fd01f017521861cf80bb00ca407c45d439f80ca0e7c43088532336233a430c0bb0a820194430930f072a208c46692b12136117c46288c128aa22fa430c43f09a90e7e05d806509aa003c010801d002e0e7c44f886126c23fec21f88b6887711a421d486190c2435c45b4861a13622a422f88a5078252a440f439f86e202ec408806509aa038419c885310c20dbc1cf909b08be23049ea88be873f019446784d50aee15cc4668657073d218628385410d725242429c8ab017702ec03288c910aa129c604918290270bd489b4811a89e02ec032891311911ec629a8d288bf306a40d18c6a87ef4a9c38287c6817717e41fb80ba87af14d42018809291a1bfc3e384c30a9902ee1eb8017003a028c2a4806509aa0e5400783970ad61ec424985090bbe0fec02c80bb01222124987931125c23ebc3428be1108502ee05d8811109102ee1ca92b1017620465f8930e8177119c46088c509621f1c3e98bc10e6a18ac05d80bf010e097446c887a8f630e549588467241a1ec40488d6d17de4c3c46088c5073a))) (q (q (ReplayFast.packedGroup 6 0x38ec69a81fd1d092d565a193cb16a943f6770838187023bc2153c2a705660b2287cc34528b143769888c2521ba3ce274bc6311d2d438e030805f14cd436e02f8a7297932f24598442b880a10aa863cac524222b5a862d1212119144623084fd0d6a1442860d15314cd144631883c10a2104e61aa9251014204e2362ce39194d05ee362817a8893151c22449058c62241285ec33b24ad42562cc9094a16b0cc44025089880a42248d6495180c2018c4a8445980c2018c4a043d788b20f5a3e1c4790f853f6e1a294ba9c43160c71044bda81212f2029c4e100a5382e1cb8fda804f009c7054e1d882e3872374c6b70dd13c9e1108f2697c3161c5f0401b8022006a718c6a91c613d4e35c90da997314f465c443d8dba10f23edc1990fb5371627b93668c77117431d4d4d8b0e37122eec6ef0bb9316e19a8f528c33118c30c4c419a9a316c0558c40a157261c19a893aa133029c629509586da1b9a0aac15519690e7e361839ea1273aa40538d6aa117033ca0550898a861b14a0d4fdb8ad615ec7ed507b84de3fb24d2c3970732269283ac6df216a4fdc83446e78dce4252379c335207d185635490df21161b9430a86f285cb09a47f6417981d605e4172501785f622da452c3391149399e06e8e6685e7405c1794c7d86de2904778472b867631f20b8c79127cd024e02280930e5605c282cc49f2205413602f806114fa51d4587504180be0bfc07c46d986761b6280dd01b06f2133c26190c4a0731e1c817d09720e940862268064a02f0bd417f8a54a017173434741ff83fe3be27fbc28511b13fb619e94b69fd30cec19b8af29fb7304c1cc91f700c9336610b8cd89fab136c27686ce9ecb177c2848fda8b6716cc7b247cf8db61f3a2ecc2f50bb13f26219842f075646927d9c0a128793d3e08883611e9d3e461198e889f0301649dc4f7da0723cca7bbc5bf07b93d5e7bb878c8c4b189496443739de20dcc7704f43a28e184435f4ee385da25ca179c97305e62532762c0cf28c53b0e35090089d830bd487c92289d43529c1b147338676220a05cc2ff00be0dfc39980b89d3b1b7484e4e9788b6498a743c08b1e85394e0458e529ce346348d993e49ca311bc65a4bc185fa447a5dbd35b092d2ed683193ea976714ac2968322975714ac37a4b8f8b561b5a1c1cea507063bc25b8cee11b4e0a541598f9d1df92d1e771944496270bfc1bf4acda62a1f1ca2284c5098642aa48dcbab2445246648d8919004529fe13a91e0944311e47be455184ce15424d2c45300c9241623291e28c27184c0f382289207114c27591968bb30cec27d8379159a406228ec4fb20620bd463e80df100e202c831905f01f202dc2a943018a3a2dc418089028a3b1474510813d0bb214761808b4717822edc1a181030dba14745d989a509f6455406e87450e8e1e04831877b120a2c4c3fb805f00c229fc5938b8e920b0c045a38bc1112a2eda2eccaa114410c06840890516e2269418082fd14fe482c2ec43018a3a2ecc4828b71027a28844d284fb01ba176433a8bb51e5a2fbc3e58b8f20c603e402c805f060229fa482c5d9178224145db4acd8a1a473a2eccbc1176e2c4c35a8e71159a39445b885d90676288408883610dca0c8c4d2828504c6037c17a90c69ca339445894e838d422222738cb1317822edc28e8bb31d062dc409e8e7114413a0e2ec9453144139467288bc1176e14745d98e719e7e2692728c13d14412f067288a21178241b45b84e6fa88a41044394e519ca20d645b84e5186ca240e5a383291205379e09f855c8a3b513c510851d203e2dc25d5c26f27d1240e4818bb70bb245bc5104b2184de4302481c5d91442240c5a38b2116260cec5d58bb3027e0d846f34bab96422c4c75186db0676240c5a385d914422eac3e9879106f6098c1b0933515992eae5908b131d46143488584fb13492c864818b47120b1764510890525662eaa482ce511766269427d84670aa61f4c3c8933d16422b32481c3370dba240c5d58ea3162639445d9846728562692481c6dd0bb22884751936d1625176628e8bb317822edc19e8905176a17644818b47020622a2481c51d17662f045db8905176a17644818b13067a4cf4566826506f639bc3c745d986522d1c48185d9162539bea2e89a4920b24145a38a43134924165e08bb7067a240c58994a7159a0cbca3d490392062f045db91d5168e1ad407082ed26860cbca538acc92072f045db919d0f0e47545a38bb505da23649de82851d922b3228ec905120639bc5da85071ce22edc35c91811fee413428e4e71934a39bc5da8e51230241545898489171e0bd43d78baa9cdf39bc5db8bc19782466c5894e6f9ca22c4c19e919d0f0e269417a88729783269417a83391cde2ed428e8bc1176514764d2851d17561ebc82a8b8e9cdf269417a80e104de4d047fd8b46978342c4323862b17822eaa728c86314423944134826f14fe51d45da4e51867a460422a8e51176a4154a3a8489171e29fc5d58063012245849dc4e51867a10fc5d593cb171e39444d24e6785f63fb2728c0dd218531f681882f51fd1252e4a589448e3b063463e431981060c620ebd28303ad14467bd85110e39382604185309bdf05440a98fc893eb151c147828b28ca1a644fa446b88d64a9a6f1cca71c7e069477b4ddb9fe21bea6d5cdab05f60bb449f4dab9496) (ReplayFast.packedGroup 6 0x2d745e886dd170e3a8c2e5417182e23bd418b936d05c90c5e18b8b9085cb02ec0d381711dea0b9420e8ef11e9a08fc1378ea4862f11b416342e588ea2dca0b8c0bb034e309424d936d05ca4c646f88317083a3bc4097911902e22d7c57982f520323b8436d86c70de905c6357862d0dba1c040b8880c8c5b1abc59493e7112e1e1a20ecfe9083a2d7a18bc98312e60ccc7718316883b0ccc5944317930625cc4de907921e90b969b681d7966a2c044c8895b171106a624b8ef503522ee422e8bc48353125c77a84751bd9069e09e8df08127024c0d3910320aa075c1608317083a06a48c09475091201cc65382e500c2017c8268a7514ee18b452e42e580e6329c172895100c611644a48e71128d0b964d0897b05ca2512316d34d099652a20d4d05528ea01cc0d48ca70c0326240318942883b4154a3a838380e6329c0f0c1e1125e018c4924381926211bc4974317a2ca075a0f0c05f1391075e82e8c7d12ae464a0d4c07321c6329a0d3d06d0126078413e91e11d4a407c9c390fd0702069c2f091d70d3a06a48be9151262a475439c87b5162a2c2c4b9856309fa018406e8b2301e6140c0eb908a835340ec357917d22a247549a68972834f069c81d85df0d5e3bdc0d48a61129a4d3454542d19dee0b0e0cf8e3e83c3407c5008a3304fa24dc0f08389069e452a0f0c30307020d044f941918326061c0c88ef70d8a38fa0d3c073194e069c4a6816b80c229ea072c0631339024e1c19103012603940b5918103c2200c22a82c3100631f435e89bf130a1e0c98a8fed050a1e1c134826306f2253c1b182eb052e0a54a5a8c031c7e056ca1241e188aa31f4160826f1d4a0b4406e86f3062e3bc41bd903f047a1e242878519020208fc1188237224e359c3d38c071df63a2472e808f169a18b4317912103c10c5e13780dd0de60cf417d8ee106fe0c143c58f5720c6291c5aa42d184de0b444be8987067a10fc778837b12fe1e243c693cb0f4e1cc43f8841d12f50b461378103066a3fb49918ef106f626ac4d987890f1a4f2c3d387310fe210744d0416b82d63d2c198918108aa0764161ca4316a5076641b8835290d05ae8588e8b0c5644147a540e581260764072880316ea264c5c58b3725ca03749a693150dba040c3a284c309961ce43c0863b0fee2df403093cb16d503968c08455012607643d289570a0e03940b593cb164e2cc45e48a5b00be09b4945416b8d7a30946138b2d00c2329c0398f5b232a01b4182800b16e10396049918108aa07643d280dd12ae141c08180e506864d348aa8783262a1b7421d8ef109861d143a687390f02203418b87030bda05ac752826d05a20c140b98ee11cba0b0c3ac8767256a34e2168ca6b2796438c3fb416b92ae1af489381f105060c1477086d7037e3692072c9570d7a11545bb816b05a20c140b986d30d420392168cc25184e29cc86d82fd194e0b44770416b91ca239c4ab86bd06624b943a287490f4e1cc43f88a2f04da099c0b5860114e528be752841d224e2db40f88b270505255e1b792d71de11e962838995104e20944c5897923aa0d0c98a843b12d23bc439687a50fde263435e93cb13121074136826702d6250c300c2e11df20c1430886d71d861b4a20ecea5224e1804043895726a210720ecd19b20a61ae42838c271dbe5244a438ecd11720a1c45040938a0e46045a591a5235a024c4018a3514061b7417d901b019e034c86f8a2c812731f435e8c2704de28bc04982fb1dc20dfc182878b138a418c02f8ca701e2416406989fe81273a9463e82c1066e1b7484e8ef10c5e18c4118823d046e449c7448d671cba07640494a2f8d7a309c17d8ee106fe0c143c589d320c6017c65380f120b2034c51751ad98fa1154498892b127624e419b86dd04de3bc4752837b213a449c3c4863103e2180404387a712660a0c20e93cb060a52d45c651a596963d2c8588e8b0c5644148c6c85d10be521a882c33123192d2e2839181125a46948c986bd220a3b8436b86d305fa1aa44e38d75164e2d2a882c6bd125a30946138305138e017c65382d1a20a3d6c27793251a920b4499051a590962134a4346f382061bca8c9ca1306de27ac96c8ef0a31b4f9c9a785ff04de3a94337823d1ace02a469c517581a613dc9174383a23e0e0a8a7c1fd1a710e0e836914f07062f445ae8a3123aa172a8a7c34f24160c0c7788ee1229e45d41a1898305fa29828bac9bd05fa2a2a8a7c93705fa27421c1cdf1229e4e1c1c190fd22a245d48bec98305e22bca8bad1d5162a25cc9a6847504da1abc77a8a5504a6126a8a8c9bd05e22ca28a7c937140228cc8a5c95b13e50e2e1a78303071542ae11d8e5c819b03342984ded892e2eb42348ef49723126c5c8847b1de92e364988935073a24ba5a9c2fb01ba0de43c3878b22c2418c5a98a4727962d025a7cb8d092a3bd25a5cded1de509465218b4a82d70dbc160865f1df60954128824b1ace39747448045169e1da438d826d02d53d5e966833d215609ac048805f1ead200e8a7914b10062e2a8a7ca11146a0cdc501514b867a0d0c59b512786de08c411f823d046e0b047448efb1ace39749768fdea2434bac3b4511f828237c2881c1431be143161248ef08e471c8c9694deda5e628226d9c06109fa1e8483190c499b337b466c8db29c57349471582171db93a160c88e069a6b)) (q (ReplayFast.packedGroup 6 0x1be16881ff1d4a34e420a806e886b07c49bd4415806e0f4e05383c3a376359a037c3d30cb201bc69c82d103fe3a9471f8dc10b1e0e3c3aa8785016a3bd434086771dee3bec0cf85a50b850e3e71f815917c2066c0c38ef71dc2397460282cf0d963932037cd3905a207fc1c78ef507a60f0c75280010a92124c7c58037008e4a140e2806e87870f4c1c78d3903fe0b4402c8001045a3be420b8ea504222afc27c86591dea16242a48493014e51f421a8d670f96111c94287a11df616ec2f48d6f07b61f941e1863887a70e3c77a80010a92126a179c5ab05e50e3e69c81ff063302d475242f3838a443a16ec0b11d490b460ff82619d4a34e40588ca683ff098416e915b1de6098469c82d105ba1a1477a81ff0d063bdc0eb802f07a6161405483a31ace1e6c11983190e523a2471f81fd01110b76168865904c234e477c82dd1dea19fc77d85e9063238fc1798ef3007245a403981c723ad0c660de807285e734e497d818500e50b7622a82dd0d1202a41208d6685bb072c03942d184c234e4000854909363bd40ff8b9284c334e413082d11df2329c342822685a3196465380010a9202cc77a86870cfe3bec168843509250b462f48ef70b4a329c1688ef31f5a38fc6f182170cae18e43a742d18bd2160c20b879722710b0e08f8221247a42120ebc07900ee075a147c0b3194d09866538d390002152424d822781663bd20ffc41508263be48ad8ef283af3e446b3419d882a105c77a817187d63bca0b6c2391cb9039611c8efb1c02397205cc18d1ded024e1268d6680030004049810b0172039482a8073194e05b40ff8ea5033a05c40398ca71d4a0674190811d272237020cec19d03ae38fa0b8cef91d4a05c419041ffa6221a148c041d7a81204720b6d05500e6329c13b81499d4a02c469c40e581ca447c14182611d4903960f180e50216420c6a3822281cb078c74481f102160c2c13a80e5044234e408e8e3f00f2076c3b487510292329c03993250a0a012c2ab8e5d07e60fac77b8ef3031a05620a4cd39014a359c11e8f5081cb3a240f88ef902921da43b587511f3e1c9c07283d1045634e470e875b1de503960f88073194e039471f86571bc6062c0d08e5d1dc21b2c18482cf1c9903960f88fad1a723bcc03c8025082e022205cc001012602e4a53816d04f60394170810b023a370491e908282e3084469c416d8126000405c94a704f6042c0b6817103871b94192417184f63a940b683730216309461381710386415c3728e0882e309ec6e0836282db042c6128c2706b605b40b8908302ce343a0b8d23f06c505b6124824b0632122491040b98002024c6128c2701720d6c0b640b981723094613816da85a46f205cc16d184a309c05c83d127960c642f28ef7237a3a24752818502160c2c6128c2703e205c477c8fbb0dca420c76481a98d4249341474171829219a43b481150abd02e66128c27169e141c8c091bd0216309461381710dca420c76486a10a621b1c16e80b882e3309461386e51b0a420c98885dd1d921a84311941120260b7486e416d984a309c13991bc81cb05041c740b9888213ba000c1710172024c08581a906ba03a47ca835127fa4acc04d8e0b058605b407281d700024d2c7524001a7fa0b041858c25184e08e41198e5d1d121af42ef85090d9e3bdc8998fbd147238fc2c08599031a07fc00041d786ba4ff47058f4f04ee078c37686ef1d4a0c7c2e7837305a6142416786cf044e37520b6d2b306ba0b0432c818504f605cc7528e5d03ae0b441e885e31dee169c0b6875f0f0a34742e28e3f0b0a3d7477942d189263bd4131845683af09ec9fe8e0b1e9e078c9b986ed0c8a304c306862c835305c405c8093118606a416888c305e606a64618659030a09ec75285e11dee06a45b986d316e607c40eb827116f61dc422e81151dea157c236c3d1092506a613d8ea506c23bc486b94a727a20cec1318a9a82e302e40498171256606a20b8c093017205c40d481d782160d8405081e3021a220205cc0930172075a22fc2fb1dc50bde27b913485a32c044c88a6f05ee43ea05cc0b92205064607086b528f102e686b82d11d4a0d244468ef1017219d418380e50bbe3bdc0c88d6708da0d144b9845f14a911b64de8a8b08bf017c0cf8ca71c7e00dc16f4191812202bc77a8487178e0d1458e40b98cea24dc44682d11d4a0c1c4e880e50322017c2ef8e5d194e012c5eb80b90d1d0b4613e910283af024c8818171034f0d24a164171984a309c8de40b980be329c1f98d4905a1024e04981a7012605c423681d706ce3bc4461936d01d2041409d809b0586117c04580b91d4a09a48a98a8b066e298205cc25d04f609dc317833716922aac05c8a608c5f2eec5458ae50173021c05c445f93060cdc4de42c3858219645b98b7b08ba3bd4249862f1d4a0b0c0c281730bc6397477b85a70c76117a161c99114de017c65383f300d63bdc01b82c28c5f09dc39841d788da024c0b881d7083a3bc43178d670e923a940538d3883af37c409e81d68e9309dc13d827d0e620bce17990fa81cb03940398ca702d7017c0b5473196e61b4e170863b810e34e2317c1311be118b60ae822488db024c85f8170862f093434540e580e625340728ca685cb07c41414171812605c40d3c13f1be105c60d48093034e02ec0b88b8716ba2f4419b8ef106ce) (q (ReplayFast.packedGroup 6 0xb7c6b34031837a408c10d85a10b463bf477980312812369a0dccefb0002104471087e90e4e1f943ab81b903ba39720dcc003000210441178e891a7201e4012808882df3bec00084111c421f943b28757000638fc0dc8e891fbe359c11c8e5d031a05ba0ffc02d1f9906e600084111c421f9c3a88e3f032639740c692b71a71067677c819d0d8a000c69c8001082200940dc81bf04363ea20cecef90002104471f8d39005a06740dcd49f1d1106d63018088833b000c77c819d194e34e40e582331ace02a477a819f87e601ca0cece3f0b163bec0018001033e3a240ce84110472359c3038fde833f162c0c9819d9cba062c7e94193845e000a0b6c1f119ce3702001c0030925024e0ce8ea4800709840018093006e10d4049800304c200dc0008d3908523bcc0178ea5082205b477d81151dee16140c98e8900f20224223872507a21c6c0da8e5d1ada0f0a0c9c16d1df634e41388ea482db024c001859d04c200dc0008d3908523bcc0178ea50822064c744821f02c607040b682491f15064e03c87230111000e04980011a7210a477982611d4a370400187250ea20e3a001c0031df6024c0008dc11a7210a4779802f1d4a104405380891ace01e40c94003812600046e08e3f1a7210a4779802f04c23a94208838f0e9e1d4c3ab8727014e02246b3800300f23a241228e5d030e4b2a049cea50126121a0c9c24d1d11024e77c81b91dee160c75286690126098400084111a7208440ff820b1df606d472e81930b4e067c7448271849a3e2a105cef90002098404981b91a7207fc75282111dee19a420885e90b4a38843f2871f0eae1d943df8773036a39740c98d6d02de354431b82711ace3a2419d90c483ff098475283d302e106e60498e3904c104561f98114833f17ac90f876c81273a940498486833b02d469c40939df23a9471f8001082234e411680931cba067477b8669033e3e5c2f485eb1df6091c7444093805a3a94105858b000210440c388530e9e1d543b2871f200e024a0cec26107e638fc752820b009630140dc832103363b84167929d2641024e053937f012505b6752837307120b8208ac67b05e501be16d84ee804f11cc5c940019a7201bc08a8ef302da166c01383eb1dea0004220831880030454779802725463bdc03783eb1dea05b42cd83d11a7238fc00081f11b8207f433c8e891df608cc3308d67045e353472e4001822a3bcc01392a31dee34e403783eb1dea00e400083190b0e34e401681d7033a1c943a88f23034606347708e5d009638f20cec4730111009e69c8ca705ba0454779802702da08847ae40279a72329c0b682dd1c7e34e4653819d0166009c77a419d9c7e1054653416d822a3bcc03783d11a723be40b683eb2546067477a81ff06320a3e0de875a805701e42f58da70c0a00ac7d241ff9dee3be477a86671a7238fc10b828f1cba07fc116869115a107fe05481fe851f063468e9273256d05b677c8d39194e0b7408a8ef31a7201bc0b68ca707a200042a4828f1dea0fa477b85830586359c5fb8efb0cb61f6c72e81b10eb50b0e0528d38851f0a3c69c416d994e0b7471f8217194e0f440008549051e3bd41f48ef71bc602946b38bf71df6196c93a411580de34e4161816d006e0f9475283d31df210d403782c307a205b41f28d391d4a0f4c77c849307e63bdc2c280010a9213e47448079014e359c1d28efb0cc616949698769022a170227cc0371b3d124e75284879a7202d477a43d387a206742c48e1d04221e6405a8447014e1fa477a80791ace0f4c74443e582da0b0c1f28ef908af1674220c22119010f960b682c300de0f4469c819d07ca3bd41f98ef7235638743cc87e90b1200042a484471c4201dc77d8bf71acd0f961f282051d1208cc209c0a91acd0f9670e87990fd21624223937100f201dc049cefb01263a220b6c2c31a7201bc1e880010a9238fc2c784411df205b475280b51dea0fcc77b8be1033e1d543c280a725a2359c77d83a58cee499a0b6cd3900de0b0c2208ef91c7e00042a48c25184e05b40fe8e890466359c0548ef50d0a0f9422b849682db34e403782c308823be40eb8e3f0b1e0f440008549184a309c22384131dea1a141f283f3092e3bdc22b8e89090e3bec2d283a5092606340b644938bda3f5c0ac43a59df617b42c781451a7200bc1c98d6708a63f7c2968769023a3e7c3ec80cf074a1a7c3f1448797ee08ec6b38e5d031a15843a7815888af08748de823526524e2a223c02f1f420e8a220ce3f005e0f440ce8e1d042e1e643cd87e90e52022403c80771d12359c1e98ef5016a08cc75243d387e6093477b8e211df50b0e69c8ca705ba01bc6128c2707a61104110859d088e1a1431482c3237a17c47dd86f5022e3c9c7c982951dc1111e110844688830f4c6538d39005e01bc1e88ef90b12105c70e87990f361f84394844103e20814744822f1cba525477b81990b4e02942e28d670cb6093477d4447873652541fc4441814a02246b380791f210f4e6538d3900de0f4471f83d31df202cc77a8027082b07f4744823301cb02946b3402783ae00042a480e51dee009c3a78765014a359c5fb82331df64b4c74440e58d0a00042a4859126023a2405284971ace111c07243d39c7e329c20b821710c2062c72e82d1814a07fe11c8d6680df34e40ff8ea505a201bc779803907a5) (ReplayFast.packedGroup 6 0x49a4a07874d0a5612da3acc9c50eb224aa3afc987169a037c3944759940227a45f689fc8eaf25cc4948977159a259a3a0c4fb00be1d0479644bb92ce292457889e901ba12ea08cc58d02320a2a3aac6b5050e497a3a9c22915961a2a3a8d2991d9d1d0e87a8bb5100d061e0c38743268e3a123a7c3c7079612523a6c6fb1f4608b23a4cea9195602c469f41878e8631dc0c38c828e87323c9a38e1e8e6310a411644af89ee12ba394c53508e63ca2393cbed144d1c8e64794af1b290a8e71a82a31d8d1c7e15e90808e3713ec06e906524ed1c5e6d987ca8ddf46742e546eda53e442a362c26d0d891bae18192048aa311f42a846e980c61baa369c0631eed1b1e2338b7c8d8b152c23b85bf253d1ac632d8eb08d3f31946e980b119c51a6e02f826d11211a4602c88908d13127c51e445b88b6291230cc45b0c31180e22e86028a3b0cec28e464986be1922029c4e700a51a1e2be8e0a8d031b84374467f9e1e3f221abc3571ea519f6050806522d519ee91f938b19d519e655a87ca8c730cf431c4637867a18da33ad17b21e9195e1a0834313e518f64aa8a8f06422884551463b88ce2dba2dac5b50d1d18e61bd86378f0e1d0c7c290370a1e143498b462f9e6626da1b4c369230a0192316c36b105d186613380870122100c05e87ab0e5a143c55c460d89ee40b2303c1c70dad181619a863c8c0702448b0872d010e511a2fbc7f320910a9e15385628be30dbc77f45ed84d243a22f5d099189117a60c68c828bc71b7480d45dd9b0237d46fc45cf89fa018423791308b8b4af468e45c381be46ba2e0c1031b8916ae17d8b2486d30da437345a98f5e413c30c45a597422cac5a0443d948210f22cbcd3f1e0602d47544591866e3a722c7c6b11f0e16022c5c1e50819161e329927e8b0311a47fa42d785ae11a49dc448f8206123a2b0c9950abf0bc458244f992f243d44b44493816202dc69d44879b9e336c0588c5c8883271c96e8a5a887b11049788b048257040c21e812a88af28341a18b32888322cc220444592f20d0c4964441a5b227aa21ac46922c106460c885ca85af11a496f42d585ae0b5220ac0af016a30fa1f2c0b3197d0f4e4a88a7c87870f0c66380b31ae10f0e05680a51a810b6616c8d05015a32f216cc0a50166356a037c2d900dd0e96163901320750e8e22e847316f5032e065828a871f4f747f04373a2021a6c79c4037806e3efa18ec105241d0c661cb839920410bce222808285bb046c840938c84133004608820917cd0b6e00483ba84e309c408f42d1999e34b42548d3680631afc018401f801a007c06c4029805216e2167c6a114750b1e2cc93de83fb38dc69881fd1d010b0e71a8e7d03fa34aa149c6231e8509c608e81050285089e36f926884370f4424d420b80923d020ffd1c10ded075e858823f1e9506d637d923d2065067e23d82c6833b0c2c76f419398fe064c0c6819918e1064e71b8ca30316396a0b8c49f28ed05be37085930bed05662a38b0c828b45c47b54115a2e204ea072c31d0d320a4a068c3052369030e01f8430808b1af418440338df64fe481940318b7243ca016c0dd00c228fa015c10701b100a626b86ce804b16942d48e5a80070f441dc4001800600940158457194e000469c8145000210440018031004a00ac1108457194e525477b823b00523972015c0310006009400084111c7e00ac0c2802d194e08ec72e818d1dee3d7c1e883f11de6030c019858f07463a243cd87291a7207f40ff402d9c7e062c855402b9c7e00940188003000210440158ca701863a2469c802d03fa07fc39287511e4605642c38ef31dee072c1f88f5e805700ac77a80b31a7100ae71f8025000210442148ef31a72163c0618e8903fa07fc92192b8804b000c00084111df2009477b85831a7203440728185008a329c08a8ef50866199c2d18f9920464e640f8802b1d1104560188003008a329c072818500023be469c8411048208d46b38e8900ee0814973876b0e4e3e6c017817100e5039600180311df2009477b8d39047639742d3823b1cba09046b382351d1217ac1028fc6808b34e40728003048200c2014c0291de5009677c80310006000433e85ab1a7203442cb8045000600c411a8e89040a01e40008411004a06d2068c0011a723be42088e3f042e030ca508e888187000c11a8030808b329c08a83f1086500c60018001082200c40228457194e030c77b80d11cba34e40148ef3028b10a411340d1800600c40228457194e0b4469c40c3800600c40228221292901160018e3f01a201146b382332529011671f816f1dee064c72e818d028a00c477d80030002104402292cf0eb21e5469c81d7005a06740548ef508523bcc1c988ab01861c5a0c9ce3f01a2064c94a419d814a329a0b7c0d11c7e4a5400182331ace34e405280a9194e3bd40e5819e81a338fc77d8003000210440ce8003006238fc00084110466359c0b7822f1cba011469c81d7005a022439280d11de610a40548ef481a33e7c0a2839311561c64061c4a701860344a338da6833b34e474481d70bda52740ff4031800600c410581f125263be40ce8e3e841700c477c816f1d12081469c416f994e34e40b780e483733be40cec2171a7105be119800280633bec77c8003000210440ce8ef71c421f943f387651f3e05bc0dc8ca7037a00dc0188e891fbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c555832912c2014422f8a9b06f21e1c84b9049098612f476041ed8dba0ca47514051870e0b840f6805113c50e1e0e98aab0c2a04f44f1906d15ca47541c38a9a8c2b18541a88fe513c60e1c57246159536074c5558287023237720e9c9610c2a074c1a68ae483a74a344f180dd070e2a6c1a282f1233a23647ed90fd0e7205a414f82a1148e4de40788bc111de2b14278805906420d6418385e51afe074a30ac2e103da278c30a836515c9185617081ed13c6014454d80df08be223c44986e50e462b3c3998ae30c2a0d6484180d30a6e494a399c33b0d6a042c137903906f91c8e17081ed13c6014454d903515c609bc4098733218d0146028872306b101464b0877100a23e54555472386a2258417082fb06a2258417081050eae2aac1ae8f950dca0c94069915306a2258417083212696017c119872280a325840748547111e224c3b88aab0d7a05c40288773893e4c3403f8b168ee30d4417082fb0ead1dbe99f91828eaf16dc57289610a9f0cdc36e8329203612f606780d30843437c1ac41ed92c207b4521876f155507b60f68ae50ee21d5a0f6cae50ee62aac372810b08420cf44b080dd111e224c54d82f50d6a3f6c46c919d268605a414287871a1e0df412e81ed0ee21a041ac9009093e140c30a8d7f0d524ac45fe81d11e924d547e1915a884325841b8832105fe1dc41ac85030a9e12f4354830915363fdc2104773948625823b8c961067a290c3db8aab0d3a420a3b7cf4b21064bdc198869d0f6e0d623abc54f06b10e1e2a78371011a0c0c3ab834f070e09e414d47578a9e0dc43ab454f92c2153c2ad82e08a9f140c24f86bd111e224c19e8a431556042c2a792b10d523d243728ae327ea0d6c9dd914d0d1210a47e18ac515ae1184615476d872a37f4718476b85ea4de218ac50f0a1a0c523b2c2f7202e43841ac470b88ce13ec8f191488cf30184a3e84790cf10e2e40e881b026d0d661ac836315b90d661c589e106b21d9454c8f950116257c27d870b05c24acc56a876788ce154c3e9873522a61d7a3b2c38b13c2257c27d870b05c20d6408280df05ea1d9457086b50676147428686db221640bc3e34765871627841b283588e170e2c94689e086b32aa44af838b13c21c2c170835115320d644ad8ae086b30e2c4f0870b06b20b82385c95f09f60e2c4f0870b06620ccc19b8a9915c203a49b6936b15aa022c23387550aa61f4c39a875f0c920bec4378ade8ebf0c849a592068e17257c27d875f0f0e1e3c81b905f1e563cb4a3e855322160c0456f8ac308ce143456a87c5284e1c2c570475f92be0ca41c589e106f20dec17a934b22a62a623aac7870f1e432c82f92c087171d54570838b15323cfc4af438b8eaa2b841c5895f0eae0cf4a2d91f3202d1d6606790168eaf0234840438b9552257c52182e1011a0e2a3aac75505c21d5c54c94210c562c6c83f8ad48eaf1d54170834d15520b04143808d1bba3e346ec4755a3362a6419c80e105da42b47fd8aa88ea709743a9866a88c711a42318b6a8d6332dc0c58e628cdb50e48e1811c8ccf3c4c75f8f1f0cda3c6232ec6671d5a3ad432e8eb68ccf1ac433386611d751ac63588eae8cd73814332866b1e351d4e331866d1e291d363a68215042633823a6ccd1043236ea3a5c1f5199612a46814743841a08046c684a91cd51c1e1578ec51b791b2610c8ebc8caf080473444b7846a08cc4d24221a1ce114a019c221006509d62e9946c84ab3b7c51d828c849f1aec5c741a78e1e4b9207bc0f704ea0e2419881a714fe195c76f84b70d4e1aa43508c09271217f435d83b922561c1c26b86c9098e0954127470789763864263465781ee09d41c48331034e29fc37d86f50c4e1844370828d0da2108425b814d00763f0480485e5228230222fed1010e9510ae28690f8833f11fc2154027804e067a2fbc18500be17f22f5c34718b1067e0cf8ba508de2ee229fc5c9095d131e6b085eb015602c466441a19cae320c0d08e06856310842c682b08977174ca3744b7852a43f49c28da087ff0e5c1ca83f4879b12dc27583cd07fd12de7aa84530a5a04521dcc6bb0a1251aa0c4c18918ed09fe7248ee7034232da07bd28d01ee09fc30e92610df61b8436586a70ea5050629a8533060103de0d382eb20da0c0c183901f028212dc07b84a70a061aa495890df0d4a131c37d8dfd007a0ee42568859102a20f44288bed108903de3ac84bb146624dc4e889f31456195c02f86b50bee03da25dc759097614fc38389c313de27c402f85350e4f034c6cd470789f619d43a18533139d14fe49589310ede24e449a87570a6a13cc35a8920897727dc49d872713a512de1838141203e0c0c83681a705d612dc35492b121be1d6c2c68e4c895b184479c9013095912de25b93870976040c3a6853f22aa1d1c3bd8dc5112a2c8a29fc6dd02064e1c29f89bb134e26d43ab80e10d6a0a1c16487790efa1dec29d932b1fde201c4d784011d96394c383474d937a2a2c4768bcc89774e1c5ab8b5f14c2260c57990fd11de017c06e84f70d6a0a8480280f8896f12dc25d8acd06861d542e544bb896e12ec06e874d14b21ca458c474d89f62ac43a38f8520c61f1ca029359150512ee081876f137e26e455b8756896f12dc3a68f3f09751d36532875f15ed12de3b7896712fa1ec44c341418552050431382a9070a) (ReplayFast.packedGroup 6 0x4334557414b866200b49d8833100a20234074936b011613ec016814b26da1d9c56d42afa2a602320a5c5b70119048e09189d6828f00b4557934b04de19245564123811a00b42db8aae811b0234170814b028e0abc09183390666275a091c08d0246052c0a382e105ea014427d82c51082210c88d8e6f13c90b1617a80df00a213eca2d87ed01f20df405580b725e90abe7fd81228297052c547812306ca01440a58a8f011a15240a19080829702341708147148627520a3d16f024504e60a3814b0589048e046802d153e00b417082f501be01440918ad3097a2af2091c2e105ea00b402880df17de2b2427d914d055d023609c808d251a2752046c08d026e048c02884fb055f444c1ac42538f96418c09ec0df23e904e60468137027204f41ac81238a06048c6f8413d80a23ccc3e38f85156200b48368aae8273023409b802d00a22a7c5478df102720d6479987c71f0a4b94198830f0c6a0e3411a8dca8273140c091cd7f1b7e0a746ec408d826e014427d802d0272023454f8a8f0206048c54a93c720fe2a5a046c371011a014427d802d024604f490185530f8e1f2c7c2906315624fac557887b10f20c842818252827b01440168501027a3cac5f687c706423e145588aaf10f621e4129c30706ad04f602884fb005a2a944438ad3110a2d1c3208ad0827304f4016805113ce275406f86b905e22fbc4ed825306421ca43a089dd282e279209bd08106e24bdc046402d827200b41ac855b069604e401683590a0635fc09b834f055e0bac4a991d5068a23644aa90fd053a0d246da42af827200b41ac85031afe04dc1a782af1b7a307c4a991d5068a25541a48de0869704dc0288f3f01ba00b41ac834b06aa0c8417e872917de2a548a68a9286ab04dc0288f3f10ee04e40168359060e1db4958434b827200b42ad8358827304dc02882e1067a04e4a2d876482730b8409c869d103604dc19e80510c6e00b41ac85031afe0d3c5638dbd12c60bac4394139805a0d641a786a91bf104de09b8927026e00b41ac80510272276c030847928fa1f2c3d09063120104e609b802d06b204e48a689dc827304dc0288f2b0f96418c1a580cf17820c841aa89d502723f621aac2f115390d3e09b802d06b201442a4850321be1aa46bf80d50286156c97b828b1c990d2e0168420827300b43548358826f04e41708137069e0d2c01692f706b10d3e09b854701d20d9c40e881b26d6026c1a78955005a1dcc1ac434f80a203a41b3936b011604dc09c936d12ba119c3aa835505c10d2e4a981ed12a904e609b802d07160d6209bc02d06b20d3c09c834b27fa04da09cc34f06a200b41ac8139026d067e30d819e826f04f4082925100ca04da1a7c34f05c200b41ac805125621aa486f839b019e4bdc1b182fb070e2a8c19083a900be2a9429a8d9a870f014455182fb1fb20ea45478a9d15490d3e1a782e086c711e438b947c869f0bec2a7413990f2256c43b402d870e117c1a7802d05c201441b1805109e614cc88587c7206e43d401682e102724914082813512a5117e1a789d702722a821a7c051005a0b84279853322161f1c22f8ffd01fa0d3a22fc051005a0b842999047070e0cf480e8954870f042c1a7c1390235074e279853322161f4c3c8826f069e246a09cc05109e614cc88587c7206e00b4170813903a60e1c4a989552062429408586db124e0d841918e8321050e1e0e9813900a200b41708f8f151e034c90441d382720144279853322161f1c81b90f5005a0b84922895282730144299802d05c2074c09c904706c74914493413980a200b40e9813909e614cc88587cb20c60b844eb82f712a9074e09c805109e614cc88587d30f2200b417081d312aa0d5619b915306424d2c89241d380a213cc299910b0f96418c01682e105f6034c83887e301e21a740308bc123b904e609c936d03a50d3e8bb837c83a73e5404580510a6600b417081d3069e25643e1915306410d3e02884f30a66442c3e59063005a0b8417d80d301e2454c909428185f6034c92a41d380a213cc299910b0f96418c14080d303a61f8a140cf95011601444ae89df12c6014435e91831d8a44a209cc051005a15240a140fb89e614cc88587cb20c60bda016c4a706e2023409c802d00a214cc82380fa827300b4028853324ee1f2c83180d3116e45dc6f840fba1022552016c0fb06a200b402889db0272279423e892700a214cc279854d0f96418c069915d03a72f0434e8fd9064104e607d8351005a486c4ed40fba10203ec09c805123ce2a844eb413981f63df402840fb951e0144299904715422752016c1390642420401680510a6603ec2a587c7206e13cc0e990f527060d5485289d683a701445478acd13aa0d549c14139a10200b4028853301f6152c3e587a108ee13cc0e98a8f0d8a1ba4566862b152e04e44ea41d3830a0144299854b0f8e40dc1e890f50c7900b6840835101f600b41a781d327060c820e9c0510a66152c3e687f10f961e8423b865907a213cc2a4826d0b7e1b4c339839b073a17fca1f89dc805b03ec0288533208e0144299854b0f96418c23b805109e62554016915c81f70f440e98281064201cc07d8c6483a70d8c02881d3019e14cc4b180610e35074e028853303a60d8e94689e483a7457c556904700a30d8c22f838705c2074c555833300a22a6a22fc38705c2)) (q (ReplayFast.packedGroup 6 0x304030839d18be1a1c0a140c1817a008400e8229248a0302114c065072a3d92060cd85117d02f603a801d05e21a1c4264075804213ec00e82f100ea4c1446b93590f8e3e148aa8d85117501d627d833d28ba407440587030c56362c4d2845501160c6c2a94021803a01941ca94851066008440b92b11b0a191c98281411046411c41d40218d0e00761788065072a00744138837004204849588d85289e211c418882310661b74279853308fa39b49b6881e804300741148021105a189c7874021803a0bc44138817106e019403a93cb004101d66c28823066a0e54958883103a620ca010c01d072a4ac4418822905e2209c41b826f001e005c036882b073a32bc755806304e60e4200ec0650042005c00e8075003a513c060839500ca007405e93bf05e20c54469806108f632d4240884d01ba0e5403293bf11a613f447392b11b0a4bf445d8c9f22aa1d1c8319024862b030400e80bd045246041ca8065277e115413785730ad60c544278061191e09cc2f393f3107d0c5613780dd062a269404582fb0e5e23fc19e909e862b09bc31583150b5623fa18ac62b05f6037413780650a860e642508b25148e1ce47c28f6f261a233a03ac6b900ea4cc409f918501d9030600e80bd05e2238c8c0849d00ca12044858395277e515447b40bd8a0e0194007801700d601b424285e507fd007600e891f018202f2077c0d310d50306239847912160c8447b40bd803a127400e891f05e2238c077853309621f1c7c28d85119a3dbc42f910d2612172c2728922803b08a418a801d0c4e02f200ec34b003a11f425380c0862b0d2c00e847d094e3c3c05e80c184de0bc40328d8521ca0c5205ec34b003a13dca2287d30e6a14cc23e822903e20d3c1a9862b0dda160c05e80c1017e022c03b831909360f441aa844706a10d5620b835181a645ca05ec34b08fa007427b853306a618ac37685bb069e51143e9873501de0bc41ca805900c21cf499388e90632022c1a880bc86a70d3c1a5801d09ee51143e9873508fa03bc17883951b16269424d808b11221a6c05e80590e7a17944388351882e45cc0678270869f0d2c00e84f7288a1f343f8847d072a19cc33785bb0c56362c4d2932701161a421a5c2f111be09bc0328543073212841a588b1069e4c34464434f81be0bd49a0833310b60df43c3903721ea21d21a5c2f111be03bc886885b1b0a290c464401d90aa03bc17884fb288a1f1c81b8f85072a003c010801d002e4ac46c288db118a3dbc42b910d24f64c2445786db20622462190c065072a0e6476b42af81a6266a077c50904520bc41ca80ef1b3a234c0308e2d0a120bc4469800f002e01b4281839526324bf465640ef801e005c284806d0a060e54077891f122e23dc23c8061055e4c647c4890a855f1424190822881df142428182f100ca0e5c13780ef02860abc1a588f508fa3ccc3e687f1069e3c3c2ff91fd0cdd0d3e00780210afa4c6433e831886971424007801700da08a4030847b06424c6465a4321872a38b2157c06507320e5c478891500c211ec79688910f9a022c3f88453063218ac24d866f0bfe3c3a077c00f002e1424036850301de4e7447840ef801e005c284806d055e1a74366939d18ca379447a80ef0fc50abe2818c09072a1772114c5770ad608a43148af505e20abc6048270862b019446d88bb11be239c2999047109a13949b688a2845315ac0078228860709340fc42299f5e08a2178cd85072a4ac407b802d001e15ec010801d0ad60bc460482911f5e19ec1c28d7c85e30e549588c09023d0b8699b802c845300b40e684b719d507e60fc822900590abe032839507322192115c36f087a373a0e6c22b0c6600b20cfc333050e0de43c3878f0efe417c18a910a82972c84796408d81160dfc233875480a30c140e6402d82960144016808d1d16206c98490948297414c016413785da2292091c3291151014609b8123005a0234028892712a64ebc19c82ed215a22944aa90d712c504de046802d02460b841a68051124e25544a9833f07420bc2091c02d011a048c7f282e106be0ca44aa4123805a1ae409182e1069a0d4c8ac83030e1a232c1c4412380a20dc42a49102805b02340168964811b0d2c3e5906306961f4c39a808d0246052c09b819f06b20b8401688991136042c028834f1f2a0abc04583210ebe1a6c239846715ce190c569434f85c200b4028854913ce050c81590168697052c091810b00a213ec01685531e5a1fd42338ae715a6182c56d419f85c200b402885331e661f2c83182fb01a6366c3f18bc100c21a741908fd9159104de09b8122829702341af8123811a048c1708fe502460b84016805109f6052c7998f2b033d052e016808d06a2279c06e805109f61f2c83190d524160c82091c02d0296048c1a5834f1486279a1a7c329011a03a4016805106ce4db4157936b15b64d2c04584670eaa0dea0cfcad306b2154c796947d08ce2b9c564819f15b50d2e091814b148602341a5834f0fa61e4417d8f3c869f023402884fb1e66154c79687f506b2119c36f834f13ca2b6456881050d110d3e2db884122390d2e032839f10850bc61ac81478d52414a091c12301ba052c02884fb0fda516c0469041028e0c841be82eb005a2abc9f0802d155e014443d887909b60bdc80b8359019e41d2162c5d5237d052e0a58335005a) (ReplayFast.packedGroup 6 0xb2149c29300591cf6934802c8e6707c46eb46138c2600b2397c1f117b50aa6154802c8e5307c4607472383e23f8238bc1f127151c360f890908e1707c4a0446f383e24ab225fc1f1097d1bb60f88fe28aab07c42aa46eba94e00b2374d0f100590afe15f802c8dcf07c4a4a46c583e23ef2360c1f127b51afe0f8938e8a97152c0164483890600b235cd37300591ab60f894688d4b50cc016469183e25002343d261005919ce0f893908adb07c42b6464d9d9200b2324c1f12521191e0f8923c8c8707c48de462783e21fe2311c1f11f31187e0f88bdc8c2307c47c9416783e2059a2fecf5100590e2e1c5802c8bcf1844016415b82b600b210fc21f0059087610e802c83cf079c01641e983d200b20f2c1e5005905860f8816082c707c40b1427784ee00b22f1c61f005907be0f881ee845b08b401644ad8c4600b20aec15d0059088e111802c86db50ec01643598c4e00b21a6c6e10de20db2099d19909fe437c35492b10d4a06d437a86fb007a1b8c2148133095a1fe2196c5e7005906d66fe86ad1e21055e35492b11bfa388a0aad01f025304a40ab80f7005a0cb40da8dc1065a04a40ab928d14620d345e880f7005a05549cb931116ba2f7411a8233068608c42fe4155825203dc0ab832d036a420c37a8bab0df61acc11a938b045e08cc371827926b62edc0088fe315124c941a98154836b4a840da432d82520cb407b802d19ca0d642e2c27909510c8e07b832300590cb609481570b8a2d7407b802d065a3a222e2c0f70dca042c98891831a1e31649279492869b41b409443459c4e095a0abc12901ee00b40ab8b5d06470cb4000415782520d24094834d17a24a3451881570b960d1407086b50dca042c1918c59050a519451e8bc5012217142f182c905d60e222f1c34501c2492a0abc129251a28c4372810b01ee00b41a38c590bc609e411982350952055ca1b8bc50122355a2f1c6eb0251171609480f7005a09e411984a902ae3552094c12917a21b7c37a812917a22474223436d8c4612b20e4c67d028904a64dd812916ba2e1c194895b0b96290c51883370dba0bec80d80d30bc62f2a094cb8713760bec094802d06da28c40e4947f0b950dde9e6802c86db04a4141d45300590776176919d2165072609481c7a67a00b2094cb87038e098c197812903e226ec0a182fb1bbe37341828282838f04a45c389bb05f64d143c5906304e2033c5e09153151104a65c3832f025106de3bb833b24dd04a65c38129146206dc5ae83611376098c2e580df05ea04141bf8787212e45bc5c38bd106761ad492d82c8836f172c5c3832b13760bd41998129146207c4131888306ee1e1c81b90f517a20db476c8e9b050607240e381b703763bb464e8e591c6a17140ee412982522f142e580e1170e0ce4131864316ba191c1bd8787233a47345e84647865e2e1a321c26306561bca094c5cb01c22e1c19c8263012204a47c287870c830cbc7f345e38b6e437c5e880cf0bc518f6a24802c8c6b15fc36a46298c3a0a7c6c682011999189614f8cca8c3b187468881f519f5187610682011cc918564a0806312f5182e9c58d0c895303dc95642d199fe182c6c982d103ee363c2548e7e8c171d0c3a58c6a8bfb4d6c5db83531a763bac10c8f00801f003c3b745e7801e17f2256c00f09591776007936e879b003c1e6409d801e02721b9c00f06e505be007816e8063003c01843a5801e0e922ebc00f0d8105660078158828b003c0a24115801e04522eac00f211116b600786248527003c14945ab801e376a2c1c00f1af515fe00790128afb003c714457b801e45fa2bbc00f0dcd15ce00790f68ad7003c8b8454f801e2c5a2a6c00f233d152e007918a89cf003c2eb44bd801e4eb225bc00f22351286007933e893b003c3ff445f801e4022089c00f0225025e007809688bb003c49e4447801e1932210c00f2201105e0078ff087ff003c3fe43a1801e1afa1cfc00f20dd0e660078fa6872f003c7ac4395801e3d821c8c00f1ec50e360078f3a8717003c79c4387801e15fa011c00f004509fe13f83870346069464d4387a1a638ca0f1c1e30059085610a821919d10bbe6d582ef05f20bf44b441a187a2179a0cac00f09ce138402781131ef2008a066cd89019906260d08811032a06221b1ce130426342a1acc35903f6453a1acce3f040233d20dcc1b91c7e33d410c8e4a837306e410a82131a890d5e3a68cd882bf03dc13c815e86a70d541a9845d08ce2ee21aac46908ea11f45d64353978a11cc5d74351806a50621a7c61d00590d2e19883431e962392190c4fb05f6410a18dc6310e150c665909444862b36c401642f18d0a073200fc14d02a64c8472686a9003d0a0617d83290c0909ce1948fec845309cc016422582a205349c4923f005907ce11281f3005903063729410817b4cd40164075827e491a036c78b20c61e1c81b8f852212468486c4065a52207e2010c7eb1f6e15e200ec2131c1d005e00786fb058e141c2d6400f803a4c1400e8229001e005c47a890900420bc446f945510a9005e00e948500c9003e03a801d260a003c00b822900da008403283952562191c4868c4b11fd01d600e8065072a48741ca92b1017a008427d814122161f2c831801d045201d44748281060101d603a801d01821a1c42b40c1804215240078017003a08a403682f1072a))) (q (q (ReplayFast.packedGroup 6 0xa9c609900a81f31bd407c86fa8b070cec1be87870f1e40dc82f92312061152e1a786fb0dee1a9c35086e30b06152a2f6c2f5210d038e36f80e28bab0efc228458b8d6a42f22abc535291514f64ba837c8a37437c5ab4515a1be2e7a289c0dd067a0df485087870f16146c81b9063163e1c02014c6bb005113c600f863486970cd41a544d188f61b4a09ec4f7027913063358728813302642c543838d8203da111d23f04450e061cb811a86e7054c349838686e3150c2ea412b868604aa12fc4ad06e5055e28386f50df642e407cc6e10ae5038682a944f2136038407c892f142a055c50c825f1d42420c34e82fb268a1ef48ba425f81c24154a2780f9125e055c50c89fb03c30cdc36e82fb01a60ca480d4157a0aa426c0ab40f9a0aa426c0ab80e12136513c82a80f907024e6c5c68ef31e16078437283291255078634386f704c61a1475540f981c2078407c825e86573e7499042a78ae6108437b425fa0aa513c84d85072982055c4f7945513e103e603084fd0676037c17a888301f2098c39c87cf0d0d0386070833d03c2415412f9485054e141ca60827b06561bac575876715dd0cae131832f1d490a9e521825f81c2078482a82a7290a097a153d47512d5097e070833d03c24154a2786fd06e2426c28394c102ae25bc4b6939b12e2180c1ce86eb0be1038612f84f10aae122482a909b02ae1304070833d054e0cac27a8301278a26b2195c997278a2662153d1d5200252e427b82630dd62cf212fd0290f7247c48ea80e10d6a0cf482a909b04be52140ab832b01c2426c153899712f626643018ea0854f0f044d189ad054e266a195c2f526721daa12fc25f0a2a144c87c425f8a7a1ad4268902883c3078419e825f20aa01cc84d832b128e2514a4281571292252c9cd86031de632bc19486eb08b10cae13481e1067a097c82a832b00c652148c0899908aa458417c90b2865709a40f0833d04be4154039909b194e32ac647823d18a6024439789a3133202dc13b868506564c444bf41e184be4154039944f213624941c0892f03c20e0c2f68cb50d0a4c443b6892a84bf4154a27825f070619fc19783290dd6271233fd44f20aa097c039867f07060cbc13b476d865609da17bc34f0d15097e19e948504be0244a288f850f0e0bdc17f93d685ef0cf4a42825f012251443a3906320aa141c3b3886d158e0bdc53c425fa0aa513c3b6876f067a037412f8a7704c6430a12fc0dd067a0bfc12f837d21421e1c3c5851b206e418c38084c320811dbe19783828edb09dc82a944f00e619fc4e686eb1486297a3b3c4fd01ba16a41e080910d5e32e23a9c2770d0a06e2116cceb04591cbe244864b244119fe134805f191d15be0a8856f0aea17d433f472d83f219cc91f46c780ae008a319c5e308651806217861f0c6516d62d885b4882b438c30042bd82b608b205bc0631ca102be05b8cb5015e105462640b7857a02da13ac275082d10566bc84148cd70704900419f8652067a32ecde919ba084c6db43e58b021cb47c290cb0ff501c61e88070873f0e7c389419b83363232057c0af0152310a15ec0ad057902de6af80b707c906ae70d81ab034a385a129c253214d010602083968c831b0c17441ab8356386a143c2871da118be2398c188ab711cc23a812889571b1c1ffc47d08d22dea1c8c50307fe41a21a6c4fb15210d1e1e088b486471b9462c42bd9af2357c0528d1a822304441b09226852f19743a986690cd50a562bf817083b33a6c69581f71cf902160f280848323400c255408d811a07644df40e3888e1bd2046c0e3052a023449c832313261d9c0c840e3852a4c442ff90830d3a038c4cf829713524bdc4db93cf0a6e0e742b18c3718721eec98687a908de21fa14bc2950dca0c8c1a6899281c70a54071808d12720a5c15e87ad02510a5e1918993065e038c046829521064c442f386e50646050c2a093cb0353071c0d4864c852b26141918993011a24e419e883523aa4c542e587870ab61af425390a306523fb43c1837904d20a141758297052a253c71f92391806056c24e40e3811a24e47b881292102261482391d50a66156c2e5408d87220d1c4c2810506c2023407180e90c5e078c440462f8646264c04680e90b960cec19783231326098c1a3898506f61e3c97b905f0c5d02361a3898506c2465c04580a11362119c3aa86410e5e0c8c4c9832f01191cbe1a38283130919061a3898506c204142e586412306078c84746418646264c19d82630c810d1e1a38391a89e04a21a3c32313260ca40f6808d0b950c8e1a3832313090d1e07b883502161db48419311059e1a9c9da872f0bea468c1c8834711111db694689390e3e05523b3c33d28f502364c980e922a60d9c9b6894f26d626c417c82690119156e4db855b025220d4099455b8ece156c49c4767820a20d43b2d0df01aa035c2be455b8ab626148239315068614d43e38ab3135251f44d8941d133d156e37283770ab6264c31b833d065e4f8a3afd1f312251d5e35b86bb0e9b10841c586f8869b0cbc39e4345983e343a12dc25904b61c8c10e402d869a00b20f8c1f10689182e0f8860a80cb07c4032458b8b1600b23a5d077005919ee0f8867a806700cc0164743a4ba00b2398c731005903de07b802c86e70dcc016438f83e20e3a16ec1f105b9089e113802c8b5b16b401647419e9e) (ReplayFast.packedGroup 6 0x1042fa80cd23023dc40ab801f0266058435393b5084a1bc42a081670d5a045c91c8f250a621c5c1d2820682c301040ab801f026615040b040cd8082055c00f81330a82033437d81618dea084c91c8166819b007c0208507203e058437b82030dc6002406687330ace08b20b0c6a7003e055c02091810a0e407c2a085f50de24ed421280cd05ca0584103838e819b0c142da404180821b948c18c590216420c1ad83448083513c672901f0ace061416784bf008210f414681fd06de07ec92c84c10ce61b9c0dd81b1019a34fc1008298819b34ac7748c9d1dda0f5472c40419ee2339480f856702ae0b3c00f81330a0e150435e8305164e1c340e582ad002e12ec2da88c1039a1bc41c685f3019a3eec6318179022e01020abc507097e407c00f815723021a8435382a72962122417886f30c8e53040dd9183063a513c21e81d88913007c0ab86a70d420a9c2e68507230240542bd86f10a82059c35684892136020c2a0868502ce1bc4103929a8057047c015811a8b6b12ec20b42db839a1bdc10982db2381083e10785b48c8308d4116461f8c3e19aa0facbb30c3d07660ec81f50d8d18be35194568c53140c445458583ca12821eac58507a9189627d906a87470354a2b41a387462dca0cbce550346065a255c4fb0ee90ffe25583ff0251188e137808c8c2b32646438c6e8be31af4958850311161d6a2f5cb3712b62e2a2e3d2db138910ae694850f0855051604e81448b4f16547b3421186d603a4320420f842235141078d38842308441068ef887ab0f542d385eb0b8d15f6124824d0e2115ee0eb8ac0836706cc9fc456783ae0b92231c64d183e460a016c6fb005a1bd21e7c73d06b24702161c5070976005c350832c854b007c35186ab052a0f3c1c341fb83f60b0a14ec29d18e231d41508c6c853b0a7464982b719210a7614e82a51949113e6168c310cb630ba209c46316fa11ec5b2427d8c56026413dc5dd26ee008a13bc0db0af5031606f80c483af09ec13b81d70c9209f20f7c56703dd0f4e1e9895100be268213ec27b04ee09f40eb4357820a15f213ec6c50e1650c2109c6e50d7d075e0eb8753230108165b780911411075e13b8e1503ae104c13b827d0cb208d4119822f06ae1a0c342844f028637c432e86930be20f441028cbb19a63534668420584260812309cd530152338a308c5391de9075e13b81050c22075a209c27706ae1844342832f1a72104c77a461184663852227c44f02864fc21abc277039a08cc13e8357020a075e60681d68a73391c1098d4289cf1af428386d686af050c1ab431d863a04720fec36f03f906660cc8dfa874b489c1188d0e831b0634727818b190906360d2818d18f10d060cc8dac83af09f413d830903ad07f621e8d3c83af007c13b827b0c261bcc0eb81fc84074c4430541d78a721a843538c1304f609dc309820303ae09f434186850c1215cc8d4918109ce0e9477085b9065e08bc11b83230681105619d833913a5080e30d82030c290d06308862f082a2bec5bb8341165d10560398415192d18767a48647230518560fe86230865080e342820303fa1bdc37d85a102c61b9400486be8c2709f413d82ee8c2301cc20a8cb48c0f14cc39345fb9c92381c0cc8c76808b1b3c02286d08be33bbc23c9442840b02a46a541ad81a62f020cbc197035a319a101c5f10406081410c8e76840733f410186c08be339ec69382011db917ae3ee8795010e1f02269c23503990ab60dd82ac8397072c30344098e9e16e2104c4090c29081e1038209041a084c5fc44bfa0a6111e00f8446881311648fc43898a52082c1cb42d1846618d213ac38905a2127c7e2852504ea10241ac842e8813191c67842758712127c1688fc507d610240a692590eb608a4309827488130b4401f849f1f8a149c26e84d30bf6227c1fe84290ded0e261689259093e3f14293836c870708a43ad4307860e09a41368b82860f29b41378a8685a314a408e84dd09a600ec69983fb0bca4b0a156c1bf0dad07de032860f01ee07dc0f786c883ef01940fb86f10212102400d92390fa22fac07b41fb8da6383410981fa83ef28ec6ff406581ee01942fa81f70dda0ab49cb82dd070a1b42156c27d03ef019415681f707120e0c0048d9e840f081c10442ad860e12a40fbcdc101ed059e9d19183023a14a439140658cae088c03280f70c8e4e8c0b382ad0c3a07dc31280f7055a195c03282230c8e4e8c0b3820d0c510ab674481f781ee07dc66a81f70cae088c03280f70c8e4e8c0b386291a29059e07b86110bd6059a0fbc0f70cae08040fb8ea480cb03dc32b872d0cae03dc67f8223097e3f141688301010e03dc03283070be20ab41598cce8da70b0c10081fa8d93385407b465781ee09e432b42999b2239e414c8e728caf12a470a41f583ea195a363c1d903ea345a0fdc2c31a0207ec676420797c6081c5ef43639a6a0d8c10081fb19e507d610681f51a0117e60d685f88d833b741028d248d2736e466f82131bd51a1e105806a8cff00ec08f466b8d7e14c231ac4e109ba129436342158b3a00ec0b141fd842a38aa00ec1fd003a08040fd8cee8c0717cc5d5859927690bc617882228be333f468981f51a49085610a8d27042638ba00ec01d1a0d0e0e2fa83828b6b3a943648d2080cb019411140298be203e42e686450b6a00a22f8c6a10d4e)) (q (ReplayFast.packedGroup 6 0x5ac5b187f50f921e9c29a849b16d6099c5038619010e301c173855108024642209c065025605ac204871f140d099e0328409140e04ac0b5871f00ca281c5b6812b02d600a4a20842b15f22dac2048b630a6a1fd43e487cd038e1e9c3f8861904ce301c4e082e71d0e4a92204c065140e04ac0b58b2d08122db4566904706862dac29a8ab316c60b9c30d8f468813019446880e2825700a4204812b092a4602204c065097e2db44c4944f140e03744688409165a040c36e915506861d143a3878120c652140998b6709ee104c35a8af900821fdc06690e288270194a278a0708122cb44c484bf269a2db2204c04100ca420c34e86e50dee04ac5b18989289e281c06e88d11d42179c283813316ce14dc8d782eb05fa16d453342198bde166432593b4825704ac10bc481230104ae032944f140e426c5b588d105ce104c0958b6d042e099c74585ff0c42183c1d0914713b218ac6bb421780ca04ac1138b6c82570194a278a0705ce024484d841313122dac06e812b165a042c10b843b066217f210bc065289e281c84d8b6b13120b9c20980dd012204ac59686e50c62099c9b4810b291e1fbc21d866f066217fc10c82170646102475282351c7506d60da919909fe418437d84291c4512a619e81d2801f042c37285470fa23e5403f80c10136003a244c065065e3a6c76c83050acd05ae0328b6909522cfc24484b714362e9c0858361133a0a0c088832304c60a140db8b0b01d230348f5913d046605ac1978c88836f0cec17a80df036d12a647984a900ca2da44ce83370982286c4ad84bb161513060328a4316d112ee032899d16d2454c1b3807302d60ca464e44b7933a2e9c06e84b716160bd435a88d926860a14197864c896f2e9c0e3833d05f60cbc1bc806d019e034c28a44a981c62e9a244c8f301c50b96032915305c90b9e03282e7173226645b2944f097e460450b8b9d01c212542548b3b00820afa173c99900ca12dc5cb8b650912285c1738b3b09762c1c2db81e1173912ee25b91e9172d0b9e03284b7172e2d9479987cb20c6122450b86e505ce3e3c58342e79f2a0d7407486bd08c609140d682e7060a29da25bc06511d62d940a38ac713322e745cd84fb05f609bc18c858306520cbc58381c7167512260328b6509122cec5218998891301945b2899909122e7419e945b01f6405c8708b96891312244cc44a980ca290c5b24489a19a019406e84fb21ae2e6c5b287ed05f64ef4170446386ba316222fc5bf08f650a2195c2f50b050c2600f8ac685ef1a7487f42c787a210441ce939b1de50a9e0eb85e3045900a60eb8029054e0b1c324820e858f0a9c0eb8dc0854f007c2a5420180160caa0f8c1e5044503e60328105181a0c22022c065008900a60f8801f01f219dc0eb802883e303e431f8645003e16aa0d8c105022903e62f081d7003e1a2c07c91a923ae0b1c2f086090d4206c207cc1d70bc21a2c10081f10d9a135c93f801f01f1080600f86b70d7615ca0f8c06503ae178434592a90d9e0c1482e801f05ee080430486a1054e05dc8c1831d03e10bde0eb85e105ed0ee692692fe834701940d184730c750e160eb8ea486930cf41c242ef80ca0d2452a8a4b10ce0bbc52483b914b20cdc22f8ac714a63ccc3e987912146152a22fc5cb00ca0d2452a82ef14920ee452c847d14960cdc194942b127d0ee6032834914aa292c4338f4b096e051c198845f0b950bbe1a48a5505de29647a583650662270c8728ab314a10bbe03283b90ace292c131832f05dd0ee603283b914960bec49f445f83a6294a1dcc06514961bac2e5826f0692295408582830bfa270c19883858c6e0df21a4c349289e270a1a4c0650692293c49f8a4b10ce12fc52c80e10b9604cc21f8a5314a24f2c5268073273624421a4c0651496426c2e5944f138612fc8c08a59090210fc52842ef80ca0b3c1778e92859f0194184427981ba291a0e1c1050239057e0a6815105b503de21086f4810308f4226406580ca02040af80f6810342040404065a03e019207bc0f7070a37020aac20123050196040871504f203dc0af80810692042c0e18235046637bc37282cf08be01941c69437077212640008539115a0554234847b1731117e988808084f3223404041f79df23bdc32d8efa82bf020407b810b0c3a03dc339811c810303dc22f84630c16057c040811b070a07dc13c44638d92171422fc0f719ca03dc30580090e663702220cf2b010e433a13cc0f704f212a40dc44098df2191c08e43d59d4a3e2c69c43cb8a120e3e2e88fd0868b110496685c685b7385431e42c38082050a15ac3cb0b0d0ab6084944a85470ab41518da2855b0ab46c3829f1c490ab615a8d9885331b2c37d4253a1a2047205cc0b91c7d081e1e892f8822f3eb47e281171f9508063238dc0838325ac57c89ed01f62c220cbc197038106ae0d58614838339540e0871d18dd07060d28848806f070401b417982f23c7c78e865f1d7107f66d78e328397151c08281ca83b314cc27982528397135409d41b1982615fc93f838682f33c8475e865b0cd23afa0b3c5710ad210841b64161978648941be40cd860a03342c982c282af071c231411789b2472a066c30509cd01060ab901f003e04cc16791810082033437b82030df61b8c00486a7082e1ccc2bf822d0c82159c117845f0b7210241e382da819b) (q (ReplayFast.packedGroup 6 0xf4e03289c687470194539438b80ca262a1c2c06513210dee032896886f301944ca437580ca250a1b7c06514b50d760328ae886af0194597434980ca25e21a0c06516690c6603288b885f3019447242e780ca283a172c06514210b0e03289ea857f0194506428980ca27e213ac0651425099e032892c84cb01941b7426380ca2e0a10cc065171508260328b8883d3019459c41db80ca2cda0e0c065160105ee63081a5068105ae2848f448297127c13a8faa826f041c0858f9c824f0fe400741238206049a05fc52b0ded021e20b86f481030d64896406da0a63a2c2cc8576804f471c007c4bf004e003c0148ba880b717b48b64027897e016c0679183001e021c13789a10102009c58780df05ea4d045a1405b810e003c4d08081004e2c3c19c80df05ea01b447e88f904de0df429e934121421e1c02e805b07a62d0c07f81011f0a1c6411481e3280e1da405281db19f10206007808102d6513c50f4081801e2684007808704de01b40138b0f05ea3cb445287d3143e1e441be833305062d0a036c00f010e02040368a1f004e2c3c09b816a8103021c0078691001e021c0368a1f1342009c58782f506720994302837516861e1c3c4810b0dca3e143d394071e6a022c28785191c22301c5ca8f6d09ba28f2036c06d289e05aa036c00f010e1a440078027161e021c4d082f50295009e007919b00da2d0c04380bf143e02040b589a101ba0bec0134081801e466c0368b43017e287c37288fb0cb204cc02086f5057e020205fc087001e466c0368b430dca23ec0748f3708c63e541ae816b1342022c27d869b05f629f418c832f03d21b947d88289060a05ec20b838480db466c32c800f00da05ac05f8a1f08fa4db48a989a1093217dc53e40bf810e01b40b583350206048a036c08704de01b4007919b13420a04043406d801e466c4318a1e804f0194255814327a5003e00780271ee205aa013c0bf00da3cb40368659004e070413380bf010e009c0e082fb001e0d2455089fa83831f2c83187c7206e021c36e8337099202fc27d8087001e403c08f406d810e02fc013806d1682078417d83291742438407a406d810e02fc0078df10652009c45e8ac7167a3ccc3e5906305f604f40778de500da0c1410440bf810e009c00793ff12f5009e840800f801e009c05f865905f102fe3118086804f01940438027043205ac00784fb005202fc25381e101a63ccc13387cb0dca418c914826304ca0a0c0e381c084c7021c50e85cb08c6098c0f140bf8052009c10c800f017e099c16192f717410b0e032808704ca0a0c0a14267810e09bc5a040bf8052021c17d8027043205ac0078337065203d4a158379019e1e1c86f903717421994581406d810e2bac0f08b08804f099c013806d010e0cf400f80bf01c204cc2d240bf810e0bec0b5891301f6290c05f4267810e01b417d833d04ce009c0368087067a007c07086e502661bd4a4c8ba084cf1d7c0b540bf819e437c59e406d85f2009e007826f010d003e043802704ce0d6c007833d05ca01b41bd835b05863bc2036c087001e0cf401380bf06fa47cc03642e580ca003c0908142801f08641338027001e05ac32c8087038e0b9c497832f25660d5c17284991d3d0b9e0e386e50216021c17d84fb010e0cbc9de8be50f1e417c8b6928708ca0b9c9598a190d1228521c2c38b1e910cae17f805f0a25099e043800f04ce25ac35a833b05da0df43c3878f206e467482f870104321434911816a84cf021c17d801f001e009c133821902d613ec19589ed05060cbc18c4267810e0bec0078659067a0d24a5c837d02d601b409980d31611003e043800f01c204fc1338a1d070a52e42e54385810e003c070813f143a0cf4133802706b60bec1bdc489038d003e043802702d60be427d82fb0692160c0148a1d0b96071c007832f17ca2e8217cc02901190b0e4148087065e0be40668944817f0bec0434027804e021c1948087058604fc0b5810512f613ec05f832b15d502fe4bd816b26da30348a982e70116082423380bf252e45b2013c087058604fc0b58105004e25ec2ec8aeb12f6021c0b5936d181a454c173808b14ba119c3aa8b12804f021c161813f02d61b7419b859106f618ac3c3878f206e417c38084c30aa611541c2802708ce3ecc173435782d6119c9b682e685870b0c4fd892f010e0cdc36e832905f6078480d90e114310b0e161808706ae0e8c4bd840902d6104e17d83488813021c4bd94b915d60cf44bd88bd010e04cc0668b3d0412100606982fb0a790e8e1398086802f007c00b4357810e03840b5863906920ca404382fb12f50b0e03282c284cf03840464219810e038409f892f143a09bc13389fb00820862133c087003e07840998a188433021c0e3864d13da0a140db40818d3a021c0408ba3172a14dc4d080dd02af0bec8d74081810e09bc19e843f05ce04ac0ab810b0dca020432c826709ba14949888c331836086466b42678a82190a095c4552301020651e84050902137461480811829021e032826716ce1aa4032812b080205ac04388d104ce2d9c4c484fb16d651143e5906328ae0e8c06780d71b920d5c57c440180ca23441338ac716cd099e032812b02d63ccc3e590631312099c09e8af884cf0194043812b02d63ccc4c487cb20c606b486040878812099c86b82670812104c17080650256) (ReplayFast.packedGroup 6 0x4c442f381a882af03743db8157067a14dc5de41a980362d6437281a884274634109801b051e09c2109c08d05ca0bec51a885d0036280c2f9832903c2089c0998212851f023417282fb146a256c19d86b51406420c34e86a9145a04f42e187390a1a2002138c1c70b95097e00d82931d1509461288a24844f2d648578a2c84270bec094832128564114287853508aa399c5168a2506b219b2101c1e3064d07ee2fd86b1034a17a20fac4dd274107be2f2800e819b007c06641bf8922003a0dec01b06b241420ddc01b044d06e6245800e821334fca268d6a8153042462380a918a1042605680b3198502c627684db003602c40848dfd0d9e1a8400f832c82cb35a469d80a5195104262ca81091aea48cc8c0827082131654276803700361aa486f803d227e455c8c0814301d20e3c065801f04bd02c62b280b10ba243ac89f90de81630424058414d80de0b3a084cfd500fe1f7c83382a2816313b426d86d680ff00dc00d814d007e168c7e28fad02121d6c0b283090d52437c09987570be201fc2c68681032a06e41e540ab83de06ec05580b1198506ee62380a718a106e615a905a832b006c3a6407f9f8a00fc0848165061205340998fad006e01fc2718543092e380a03fc01b007e168c7e286a91e92087c372810902ca05343ab875b061204cc86f81bb1f5a00dc03f83df1f96031c0ca81b9210105b600d81e28213042401f91110eb504260a685a31f8a3eb4280816c80ff006c280814d1fa20ff412f83c90192008c08487d100fe02ba0dcd05b028610342b5416d80361aa43ab86d480e7006c11440418a46047201bc03927f6010401b801b045a08a402080390d521be49d184b30dc6148424f801f00e61a1c85b857e82ab0b4c9e14041a2b6347c3548501003e006c0164037a546006c2d18fc51f5a140402085e7006e1aa427840678a8e15040a14041851e07e47d68fc50072053400d875b00ce16141cc401b8082006c10740418082006c0b6407d8a6204140a140418082006c263807d0406055438b418b848a131a00dc01b00833854020818b04e106d60a1811e8317191c33986fa8277187462e40d98852504a00dc0d90a5614b408e86ad01b214ac37b80d903ae006c30184250c21036600d818b0c2204ec0dc86f10426006400493a303ae1b8c11a82330dc205440de80d90c4e06d20dec0190012075c5db838d28e2416c06c41b98372062e09d93a30c8e1bec09d8673274504ee37b85f505ba08cc02082310257072c0a141178286046a034ce470316398200dc12b0036003c23d847903ae04a200ed2f90239006e22a801b24b20fe200dc01d08aa0b6c0a8856f05ba08cc118801b231e10b472f852d00d2045c0d887ad0285045e1a884db0a0a04ec0a1406988aa007400d8e5f05b6159c118842d03ea03248c781511f9e01a488a401b88aa00742b3811705b608cc1d68427037a1c5c1d49237003506f6117823102a2042c372918303d60e94064854d00ce18d45f4930c822f0b6c2b78601238610cc7a491830b3e08d41d28c1f06e60f1c162401d88aa075c1fd8455003a045c22a81bd037d045e0de811703ae15b41e2823d01420c8c0fd806d0be5007622a81bd022e075c31b83c50482471c1b1840b0cc21bb400e43c5878a3da42aa8509276518de22a81bf822e07320dec233046a3da208bc3c50a86159c1fc81bd037e045c26d901087f3159c0de81bf07f11216242800e8c47079c1114621a0c62ad47fc80f08bf30cc421e913b06890f4e1048341070a256c0e041ab992a3a440588d2282ab055484141a786ea13241e981a70745066e0d585f91c36066c639459d8ca2003a299c53322f10cfe199833f07a515f62ce9398891b123462280a9189d123605680b31981121e65084871ac90e3e00f85010d521be41c78420890f02b40528d2e87f746041a942e987f6003a10ac48d001d07be6458d17014a35720b1d1751ffe03ba026c71305d210f2024c11f009219fc08d852f27f23f0437c4049844a088c08d8163210208b42fa84ad00923104026821503de2a842438187068901361d0857c8093046c0b1822d095a088c2fa82250236047c01a8397009a01242918295005508561248c4083df091462041638216042408f867b0cfe08540b181ef03f1015626d849d00a918766a780a519b5186e6058c29061e308a30cc35904591856033800e8c1f421c8b6460b878a003a304d4ab001d1816282800e8593037c3e387cb212e418c164829f1b9117ae1a091730911067e176819e8607075c181868c80cb01942f545f780ca42ea183c065060d0c76032831c840b019410243ff80ca0ffa1a5c065069508ae032822a887b019421e444580ca11121a2c0650689157e032855e8ac301942b044f980ca13e222bc06508ad09c603282708be7019440145ed80ca2f222f0c0652749171e03288e08b8b019453745b980ca212a2dac06511b9159e0328566828701940a145a580ca20922ccc0651609164603288a08b0f01945bb458380ca29a22bdc06516dd15ce0328a088ad3019457d455380ca2dd22a8c06516e5152e03288d48a7301945bc451580ca2df226cc06516fd1356032898c8993019453544c180ca2cc225dc065141512de0328afc893701945bd449580ca2e12244c0651665119e032898e88c7019457f442b80ca2e02204c06514e1))))) (q (q (q (ReplayFast.packedGroup 6 0x14d44c0939f230e0644067869d023a03f487f85ff0832145c7fe90e5130d025e1a4816126da259a032c349037a101404b82ed00ba058423b896707660c1c218892b073604140748065023a2604259849f076a055a04bc1bd03660bb41c68405130e0d2402e816112ce057c35e842d071a182c8b3862b080a11342a1882106920d441968981204e24ac04b90ed013906f60d9898712fe06f417182ed042226040ff92ae85c706cc4c3897f0c620d2423082ed00ba05841fb8967125609bc21b867122a616fc4a041bd92fe06cc4c381bd13020bb4108c631069201740b0846513be409c2588967011624ac3e380e9216a4daa032c2ed060e0174495806522e506f632c835105da437c1d68314836706cc183892a836706cc176805c83670d242a4816112ce18b408286df037a04748d887eb049a0b8c10881b305b50c1e18381bb130d0c1e09083b305da0d24183843f028625fc08d811f19620e3410390fe860f0ecc176805d06920f8c896898117f625fa176c349097e261c176897d042e25fca27843f12550bb61a484bf130e208409989812302513c495843f12fe1214163839d0a6e09bc22a82ed03ba259c066894108b216fc3cf82b90ab10bb61a4833d289e24aa16bc26f02d10b2e5ff8b4c8593461c1ce880f05720acc76d4263a1c212220f0c3bf2262182a0cfc2ed114a05a6014801c82c300a402e808d003a05844c381471e96260419881d282c3017417688a5125604142a3882104de11f400d833b226e295c0e9897f1302182c04c80a12562127c2a787d705a6039c14a41398fc60f8434e839b079504a6132870904bd04060eb801c81ff1e2c831903d01e103460b0837d098651ca056c269065501764c1834100520174137801c811f007413781b680bb00a41a082fb011e0df4056878700b2018402f815f14c207bc07f8b5f00ba034457940ff83de057c84b834105f600a400e801b100a2d4430582e9001e0e3403f80ff15e60c148e440ff81be0b2c0b4822903a1023e014801d06820cc47a58b5f083a1784500808f22a64dd2047c341020a02b47f4808f181a2d4404582d6815b0d0417d853d0802033c28d408f867a4db4500405d811a231c0714005867209bc17a837d0f0e3e14a28808f212e04e43c590630f121e9c9f6810101fe146428780fd110652e409082c1207a436429e84f700ba02b40528005025206e469d84bf04c9001620f841b0b120e4c0024129897e2d3204ac60b08a1023606f801d05ea12ac0678549036a007417a80df0956019606781c2803b01941f6812904c6023427d801d0b960fac04a819f16c1025600e85cb011a0fb409482c900c9007600e8283012903d60af860b001d02561f881e1003a0414606809b012a0fcc046806505f6007c1f68129019e128407a8a6322462d6207ac263011a019417d83ed02520ca407a8be5179d0786131808d003a0414032826907e6007c606809b012a0fc42508a63151a078418343f3838600721f8d15300390b2619d86b505da13ec2ec851d059248c21f7c0a11819098e8b7801c80cb0fbc1f6812907d6007404680650b960fc41318f330f96418c0d6915308110fc61f583ef011a01942e5801d020a171c3b243ef87de051c13143ef87da04a404686df0f6640321f6d44f00390fae141801c87d3182c22643e789c616ca1c4c523071105ee02c817a858f129c16343e3876619b21f0c4f30a650f7e35e86288527006c1494315876650e20e3c315038d0f4600d861882cf006c0b340cd803603321e7c01b079d04ce56381328797006c37443c980361a921e3c01b0c990f1600d85fc8507006c141431580360c521b6c01b06d90eee00d874a876f006c2f343b380360d621d8c01b069d0ebe00d84ac875b0f4424c43ab87a20eda1d4c3d10775003e1fe800e874b0fd4007438f8762003a1c6c47f001d0dc61f4800e86c70fac00743518752003a196c3ad001d0c9e1f6800e86430f8c007430987c2003a172c3df001d0b762ef800e85a70ebc00742c58756003a154c3b3001d0a3e2e8800e84e3176c007425187e2003a113c3f3001d08661f3800e84270fbc00741ff8a02003a0edc3c9001d06a61e3800e82bf1424007415782be0dc20a0c01b0ead020600d832c80671bcc019401d897e084c04680dd028200742e381570f8e02040d486db0a5e1b940ed85f302064b943a287810266098c0e385530a7614549e58439001d071e00d835903fe1eb408e92f90df506a600e8213011a055c3da87c70102171c00d81330dea1cf4131869d22ea154a0abc219011a006c7c2915503b6071c3774081803604a4795916d0aa6115404083fe82831ce47c281410b9612fc00e8213233a08620a0c08d003a084c01681db25ca0cc47a585f2805b006c0e3401d803a05040948157278200b20abc01d028204a401686f50dc2420c00d86fb06b213fc830857900fe3932016c01d028204a4046908300361bec1ac8213003e290c1288b5928aa003c283802c8283084c00e86f50dbe023484185f328b61d64359401d8426023400e854902ae05043e387cb1f0a418c7b786a90426023434e900d202e47cc5ac4141a4ee1aa40a041578036050c154401d888e084c00d812902ae1eb41ac8315003a07fa0abc08d14861a7400d81570352003c3548bcf16b2400413841a98a824f2c354801b16b2) (ReplayFast.packedGroup 6 0xbbc03b826f1122022c74a806500ba3cb43e5906309f6025c0178143138a047c06e90a8812f019403b82ff012e01740b48f2d08fa1f2c047906302865054078409780ca01dc17f8269289e027425f801f00ca04cc0698096813b019403b82ff04d2007ca278507097e03c429e873f20c610f43b0878b0d7a0dfc09981c7012e0b2c0b1869d056e1b3c2dd81ae812f01945ad851313fd023e27d826905fe45b430787cb0fa60cc4831873520821f5406d8c3480ef01dc04e848880ef025c03b835700ca023c02e84fb26b21f2c83184730a6a00bc1b7805f000a0d7435e85030c2e2f0417e80db01ba033c31082892606151c1728170813b01dc1ab8065011e017427d93590f96418c01781ad06dd025e03b835700ca023c02e8473005e0dbc02f8cb500ee0d5c047805d08e600141ae86bd005e34640af809717e62fd4105806b006a047a04bc02f00ca34640af807706ae023c02e84fb26b21f1c865836f000a0d7435e81430a8e041407480970982303404582df0d36458c01c801d077e0b741d240979a3202743058035012d023e0479180813b346430582df00d61134292820a811f0194017800506ba0dbc0478485290a0074431828901ba13f404e839b09a21e8c39090d4813b023c242807706ae0c6404e839d0266122204ec065005e0dbc02f808f090a3464657408f88aa12fc032802f06de017c260808f037e00742f6826d2516513c144408f8982141c002835d0d7a0194a2785a9051101de032802f06de017c03b805d21360074136944f0512037404781b909020f94260408f80ee460402e407780360194017836f00ee022c044c69b02d101de03b8065005e346451b854928fa1f343f887cb0f4211e427d836f00be00141ae8089011e007424185e309820d1c218408f8cb209b42df845f075a50d433840778a920194017836f00be00141ae86bd00ee0074136869b1e5a11f404587d30f9a1cd43f88089011e0e3426085811d2a0a22047c02f06de0074136815f00ca017c002835d196a10bc21685ff065a0c84337806b089a02742f640898a5a4fc4606814280ef057c16e85e3042a075c1818633085e02bc19685250a3e1a1a017c13922a600bc18c8065005200740ab805d1e5a1f2c83187c71f0a11f409c83050d7a050c14493330236047c06e80fd019e423409281ef03b60cc47da84a0805f00a400e815700ba11f409c8305030a09bc01780770286047c03282fb0c1e06ec1d980210bf101de8a98138805f055c09c801b039e023c014801d04de01940ab805d1e5a1f343f887d30e6a1f2c83187a108fa13ec00d80611efe3e0c10d808b00ee05842de80f307b200bc04487251f3e03bc1d340f380ca0efc26683c101e62d1406793a90899058603284fb0ce243241ed862b0baa2d120abc0cd027300a400e808f000a0d745768139097e513c57b89e9087e085c5774139800a023c5768029003a019402e8f2d0fa61e443e59063000a0d7413782fb06fa06ec198843d0386033c09c80f115e201843548156811f006c0f48161011e073e18281ef22a605cc11491fb028607540e7815b0c2a0e02047c065011e058402e84fb26b21f1c2398005113a0bec014801d04de183c19880e315ee10f40e180cf0c4a036c9b5808b014224145774161811e001425f821100ca058404741e9811e01940f490630f9611ac02e826302c351d400e826f02c1098e04781e920c61f2c235805d097e0014108caf701c20074137821083d305a4047826f03d20846a2784bf019a10f413282291d5107a6047826f0cb211bc03284fd0822017410d93590f961e840f4839d00ca0184002890115e2454c11481431ba107a6032808f05f619e20b0c30504520bec74c408f811e16ec0f7846f00ca018427e800506ba033402e87f50f961e84831890107ba0e74244408f800a0d74032808f00c211bc066805d0fea1f243e585c90f42418c48082af0911023e002835d060a1af40af86d6800b00a400f81e902c212fc00282c100ca0844502843d04ca023c0998ef1038e27fc15089fd0a6e0312108c1e9289e05820f4c005003a0a240f4944f00b907a603284fb08fa45b43e5906303b2098c6e441db82be12242a4806522da1f2c83184fb0bd603cc3f1839b00b21a748a182e8800b0194002805d02c23cfc25f81e8800b00740328121058212fc21e800503d210ec26081db03ff12148c041db80ca001409082c1097e10f40f4919d0e72099406f8279211a0aac77841bd85f6144a0d9c3a5006e003a0c8c75b196612e20abc10500ca07fc8309069003e00f406780d504ee12aa04ec2c50d86151407581db220e13bc25184bc81330d44958409799e213ba032c16905da025c4bf834902c2259c02e8065125610fc04c8b1a80cb025c4bf806512fa017429a834924461f1c865816112ce0414606808b1d2e499404cce43130d025e1a4816112ce027404b83491256017404c84a91301026604c8097125502661a4816112ce026404ed185130d0266032897d00ba0d242ab87c7013a182c00d854302c2259c4108f2f0e0a022c315809908a64c1c295852d0776047406b849d0529027600d806512fa017423888210692025c495809d21be035c0ab80d50a561b7c4c3827d07ed055e04e90df01ae01941dd8003256102761a4809712560174032897d08d61f243d387c708e2)) (q (ReplayFast.packedGroup 6 0x48cc6784109821a27d2083c52d020e09ea03ac10900ea052c236807f045a166c0018039007a131c08f80a1028504260eb810882b300ec0a1414b821201fc0eb8730821301d403f83ad043610a439881cd02a208c4119823528be3fcc275936b022e0e5c01e84eb26d606d203ac0750b3610a4001803d230601fc00183ab09fe00f4100906880eb01fc0a4814b0b3e081c03a81cd02a2460c114822f046208cc11a8d190bae04241a281fb0d9606220a5c4bf029208a40eb814b00fe513c0e6823103c608cc0ac40ef81de047a0acc5071a3201142ca81a1075215c4005803d052204241a2806318aa329c14f8c948297007c099414980fe08b20a0c03f000504c6333801c825b30ec60e86651879004e00980d50731039621780e50a610006096800081cb1a542d6400182620002070c6d5061213ba03fc03f00fd032600f8080817f012c0354083806a0e2201dc093000a020c0a8800109da13ac27084db007607ac0ac403b8106029c01a84c70126001401d8235120614ac00d80bc814f028401d40938076028400080e9014e0c2c2c68092814f020c11a830b0076000427580a7017e114a053c00109d600ec04180a1014e05440708dc1098e079401a856a814f087411a8f550e2d024e1ea80a7061a0322041c00101d2041484780cb00e7020c002403b8076075c039408380ba0c4a039c03f289e125c1a9803b0106000407380e9020a01cc04980e5090e02a416c830f211e0012072c10501c900ee041803f0002039c27584db020a513c111803b0282125c0728223015e01ac7f581c5036505060b280838002041404180e5825a046a041d44f007e020c00080e701d2031c27684eb09c2136c08285470a6203940a081d702820d4c24b8d431ae602940398cb4828305440a083d480e700d4039806a8283131c05380c9006a0c340ac81eb000903268498d3e814f358c74880a71a450176064805c822332d424380a901fb0c3c16c40b588d211f44d7409386a6125c65a401982ba0502000c10526d60064004800b006a02d4000816d016a04149b580190012002c01a83230003151c0888001012603f429882910aea103a088c0051f7203f465383130466052207ec005029608cc064c1710ea102d600c803d079d024e0028d890221006600c936b012600140a980b501920c7a05ac1e30466083c3398dc08127054c05a8167049a032477d809b046605247528093194e03f47f58227042a065477b416782a6032418940b582a602d40b38e8d062203247674167849a3c2404d82330e92165c7548feb044e08540ca8f04816b054c1868167049a03246918ed5013608cc0d58e911fd602d407e8227042a3b4c0cac6630039059e186830f02a639d4064c0c90cf9054e0a9815127fa0014189816702e30c3c1868e7482cf054c0a893fd000a1d441894019a6d6028400c411198420c346194099803a156c23e890680334dac04c80190221058e69f8e411e1249d4782414b8e920c340d5411183ae089433e40199e624dac08285470032129406481d7029603f42368111000a058c0b387491d9e3bc411383111d1a0d3c18b41679e624dac0eb8111000a052c07e846d02ca09340b381ab061a09820b3c22707621a2a0b2c3b103f1058e30f8ce481fb03f42cb414b8346024c1978329018503f66a18ef51d663b44106830d018703f400240999e62125c1a98ef51e06026406180c91da20c3408880048133054c0a893fd0131030e33e936a81333a3c002403f807e0ecc05f842e807f030c04c85a102960f3c211803f02c606e410c835102b6151c082811d02e214c20b1c099079e00fc06185a1040e437c1d44099879e0f441d990330036030c04c801f096a081c01e81b903ca08cc11881618362056e0a1802a81870ecc37d40998766006c16d809902c2056c55d80c302c605741d4843082c70ecc16d815b15764fba0adc2db0766056c9fc875b04a5056e16d85a102c2026400d815b07520f3a0b0c50305b60ecc00d86a902c2418204cc09902be059416d816727f20ecc00d816282e3007c21081a90d7605c20b3c2db0766007c0b3836d15764fbc01d801b003e05740ca8141035205c6a12910682cb0f2416d83b302ca00fc129416585b60ecc00d8fa302c708a40fc414b876614940a5843082c30e0c0fc4157878a080c1ad8c1e82730b84002410189b243d425b40fd86c21d0a042c4a50a4a14a4042802281e70a0c00240ef807a00aa054c0a902c9003e0d4800e81c3006c10f40b382f21a2c00e40479bee011c6e980b519c5011e0808df708f611d423e855d08d2011c5d6860b27e247bc30940479be237dc8408aa119c64fc43098005266610b4059823318ca372c0238321061e028c83e8df2813b0c3c0024097841601c2043c185009101de14b868d0039019639b805d863e0012017c421010d00160028065005e01dc04b805f05de027402e80e101d200a400e8f2d08fa09bc3e382fb0c1e0cc42db936b14ca022c482936d14bd03860b4802f00ca025c02f89c510d203840718a6481c3019404e805d00ee09bc209409d80ca025c030802f00be01dc25f8a6501c2007404e89c5087e07fc52f409d805e019404b805f000a218c1774097805e001404b82ef013a218c03b809d005e025c25f8a6501c200741378065037a271204ec16900ca01740178005012e) (ReplayFast.packedGroup 6 0xe6951800700fe061a011c007001201fc01c8075030d004e0049180800f0024003868f0261001e042805700fa095c0f282591b8e002402e807f0c46021c0208309000e0e3c00980230afe013c24f8f751fba148c08b4007861201fc116800707a24d7a003c00900ba01fc11693a90896028c00383590779010603f822d010a015c03e86b904ae079412c800900ba01041d592ab0752026c2f1803d09d216bc00e81a127461c4c23d8051196a10f42498ea68083002402e805700fa096412b81e5010a021c03f86b90c46027402093a320d20474296809f0146112c27584e90b5e0dcc02682a2813f013c152409d807a0502043c4d7064e026c2598087023d026e1d583a922ce001c051408789fe050a042c05700fa096405381c280fb01f401b807f07a101f6004807f04460924057405780fe002403a80570486088a007c5b1001d01d601c807384460914057405780ae053c004807f044609140398399009602ba039c07f04460914116800900ba07c40a7807302ee05d42508023072e02141d4935f01de031c21380a900ce0c8410980e509dd01ce03f8223048a002405f80a880af0cc402b8065820a00ec08e405780ca05fc0bb82ef067e015c00240658662053c004805d00fe188c032807302e610f40f1822280e70cc41a2806f872a02f2032c3a1073d01762cd859500ed015e17081648017044c1e24009801201d401481bf003a0dc41728363043201fc005805700ca01bc0fd8237045e07dc2a0827f00ba012437d406f80ca08ec0fd4065803a05e40f982470f25015e004807f045a08a40148075043250bc00481bf003a0dc403f8057039a078c11884bf068a062202bc00900fe134a006c31f00e5002e0068075043200a4004807f285e08b40048075005206fc00e83710452002c29384df265a08dc117823b089e31641a2400d8012149c03a8029037e00741b8836300fe09b40ac800d046e08bc11d844f18b2302c04e81f6801b01d403f836306e207ea005c00900ea0d8c03f8cf1039a00f40a881e505a100262cd8075005206e42a082e50432015ca27806526be03648c18007001a002c004857706d203b409484ee8013019406c80090052513c03a8485000e028c0dc935f023e00348c193a300ae166c2a0837105ca0d8c10c807f00fa088c114809b059e0b54037825b0bde021a04dc6d7076e15fa043c0050afe13bc36b83b900de0b540588345029a0c3c0c9407d843a131a032c02900ca0544099406580fe01d410c8371044608a4354804480af166c0864049a0ce4c72018c1050236000408e402980ea0dc41b1807f00ca00a4018873100ae091417980870b364d7c086804900824e8c03e40878062052202bc07500620d8c26340318052019403a82e503ae08cc11a803105520cb40bd8086806301941198231005207940a88160805301940f181e502a200a403a837105ca0d8c03f838f06a2027c018849700ae08c411981710136114a02bc07506a200c424b807f04320d8c1b8802900ca07940f1838f013e054417280ab03a2041c009811d0bba1f7c02b40ab80ea0d44018849700fe0d8c1b8802900ca07940f1838f013e054417282450486114c1e6809b8a5a045a018c07506a20e3c169806500520dc4172836300fe075c32c81e703ca078c04f81510026008c0a58031098e4e0404d8249068a058a04fc151046a091c125824d03a206c404f86770459027e24b8655068a02aa032c06500fe057404f807506e20b9410c80e705a603ac11f8222813f075c04f40eb892e007c2a1864f0ca60e1c24f84170c5e1a04278832302aa1632073c07f00ca05b411181d7047e073403f815d092e110c073807506c64d7c9d1812b0275039e9338bf7013f19dc0f9406580fe01942cd81cc80cb027c03f816703ae019407c815d246606d204fc07f02ba059c0eb849700ca027c07c8075071e007c1cb811680cb007c03a82e500fe05740b381d7092e114c296932904520d8c10c8065031605ec02b87df0239015e83484a100ae039c0758143059e36f20c5c07505ca01fc0ae816703ae125c0c5845280cb01d4172807f02ba059c0eb849708a601940c5c59b0b3e2aea0c4cf051e12196c783406580ea0b9403f815d02ce075c24b84530a5614b411b832502f60e3c0b8814300ca11740be811882f714b4919811c82db01fc111816d066201fc0ae80290452075c120849708861954191834500764e8c0e5416d82ce007c03f815d02da07320b8c1d701f20f320b6c07505ca075c24b9329066205b401e803b020e045a0b6c229066200a49d180bd0526070c1a2416780fe088a0b2c4150bed05360c68c690332383a014c07f00ea0dc41b1802903f503e611980a102ba125a043c453092d00a6014807505ca08bc11d823903ae021c0b284972752114a014c02901f1052e0c582f081f301fc03a836306e20b9410c801d04da05645ec819b00de06141674087810e052c07c807505ca053411c823b045e059424b93f108a5059603f815d885207320a6c14b01f2061403a837105ca0d8c10c807f03362f64a44814c810f03e40eb808682b3305c5fc81a517a9052e07c807506e201fc1b1814a81f3061403a837106c601fc0ac80f9032d05660c2807506e20d8c03f8159033603e60a1800101f1056611b8158829731840bd8c5680930744024410d893e))) (q (q (ReplayFast.packedGroup 6 0xc630284850061011e05180090c161672018c60b035500a60828093023900060148001008e00c41998054806300040148047003a00c41988055804e0b5c02d819f01b1011e8b780f3011a07b407040298052000416b8027008e053c02a814901621caa02ac2c121ca015482980a3033a0a1a023c10d0256011c0718148808f0ce416b81dc805312fc0148047289e055a023c02900020b5c0f680850266513c098804101b21a74062850d0e5500a625f800105ae00a425f800106720b5c17a888329720df43c39181031a12140a64029867207740704001811e000408c814f0052218c06c40298052466c070402985ae09cc0164001811e04640478549004e000436f8029007e050c6fb93d9014500fe36f80e9020a445c316836b0306093401f861a8053011c000c02d01c2152400d802717e2036407381312562437c55080370052000419480aa81cf0cdc0cc40a782060cd40bb408f811e029c05280a305ae006c00492b1026203bc07382810059039e35e92b10262057c07580e7060a07bc36b40eb85fe017c9b686070255039e07580e700ca0cc40cc40ef822643940ac80ef0276491407940ef81f6044a053c08f05ae12fc053812902b2513c099813b02620cf40ba80ef090a018420040a7805a006c0668009256204c45218329014e06b4831878b02fd029ea2780e6807f00fc0538168814b00fc0528168814705a401f80a2811b02340b441b1807e0eaa0d5c03f036500de01f8036834f0c6c0b441a5834e05a20d1c45f02d1068601f8204813b02740b4419b8b1605a20ccc1d302d1065e2688168832b163c0b44193903205a20c7c45b02d1063621a816883174f240b44189a5be05a20c3d07b02d1060e01f8448830314440b4417f84d605a20bec6d902d105ee48d816882f32b340b44177915205a20bac43f02d105ce387816882e310ec0b4416f900a05a20b6d0ef02d105ae01f924c82cf44bc0b441658ab205a20b1c03f22210586136816882bb3cb40b4415b8c6205a20acc03f1631055e01f8a2682ab00fc2c34151807e160a0a7c03f134d053601f8bb0829700fc2bd4149807e2eea09dc03f13dd04c601f8300825b00fc2b9412b807e288a094c03f114d046601f896c822b00fc2b44113807e2c52088c03f0aa1043601f8906821700fc2a5410788e205a207ec47502d103e623e816881df00fc58840ed8b7e05a2075c03f1501039e01f89ca81cb00fc1c540e1807e26aa06cc03f126102663388168811f02640138df72302050c0b4803f230209bc8b780d91776023c541409982d2009c6fb826f2302050c04c80d9803603cc065c229017f0ca474f4099807e460404c80bf1629026601f8367005a00ec19b90df1b52034c180402788aa46040b4803f08f611541aa80990c16032c0d980270103164c350828f0101032e0b4847b02bd009e5d586f502de009a063c09f01e5030668c8cb4817f023c17740bd80764e8a05ac01d006102c636e80f2815f00fc0ef40ad815a07f474c40ad954e387c0c78e068157123424340a9802200ea053c65924cd029632c821a8147196424b408d8cb2023204cc659013100160ab8004813f0c2c1e9409d8cb20f9a04dc7410009025e1bb800480430c2c0104087861608aa042c0c1000901f6185825480f70c2c15840798616046203bc30b087901d6185844480e70c2c1a24071861613e2037c30b08ad01ae18580ca80bb0c2c14d40578616362202ac3650009014e988800480a30f1c002402d805a0012027c0bd000901368408004808f0d7c00240439f2a0012020d083000900c61e2800480471b94002401d8216001200ac30b0515004e185828c80230d84002400f86160992005c20b1fd5000e00480470006001e01881428007002400980070072001c009800303ae0074114800908f611d4234847d012a126c5148bad150a0d445df800b05c2001462d80b48017075c00e847d08d2126c5e380ad0169001e0018229000e002c0358003000e002c0088015036208c4011807f0399002e03f800b039a00240078013000e000c0a881e5046206c401cc1431bed003e00580130006075c00e800900fe11ec23a846908fa02545d6842f238607349d48117046200ea005c0130006075c00e800900fe087401c800b00060874004807f196a0f0c16c800f00d2010c03d8079198900e623d847508d211f404a82db1759003e6ac80a519ed002e0078039000608e400481d7003a002c23d8095045e08dc0a78007045201040be801306a60d441cb82ad022a056a020c0bf029e060c00884bf001206c421e80a8801f000c00481d7003a002c23d8007045202fc0af800e8073000c11782370645002e03f8003045e07342cd82370472053c0038229001200e40058005017e044201cc22f046e08e40a7804b030202a401c806f000900f68c18004807332d407e8486800f00f408f80130386050a001c009000601dc01180090006001c03f80730f25008e1d98036800701fc00380230072061c004805d000e008c001807f0c4608942bf816b030a0944955849f00820e1c2e68097025a0072020c571054e068201cc07f044606140048245015e012c03882508007008c004805d02d6001c0c2807f0c464a8c1de8003093e0a3c16e8039029e15fc1c386a300820074029812d0b4d01060a7818500fe2f4c07081f100a9) (ReplayFast.packedGroup 6 0x1dc2e040378002001c001849500420824116807f003201bc16440038036008415e800705f204cc958807f006e000c0b1927103e50086000801b000e0be401f83a300e21254099850321be1aa49588191041200840048037000607cc083829d048e01a2038c001000e01d4283815f041201c417b880e80eb1bdc00383a300ea0be429786e300f616ac040824f016501ee000801b000e0e74038820923020de400482fd1dc901d600080070746006c14c86f700ea00c4104839d01da46040048f0c8063000429b803f000e1b6c03a8209289e00c41bc8275091e136203ac001000e0e8c08384b10f96418c0d6837880e3000481e918680330004003810703de006424a90df0d52033c1bc83df0abe189406f859880330004083800705f212c43e485c900de006434e917506f101be0008107000e0c142cc81d906f100660f7815f003600fc83986d5003201ea032c0a503de011a01fc01b007e008c09c805d8002007c00382090a0e513c09991810dea0de413a849500121a7406e853701a6011443e403f807a02a42a4801d022d001e0028007007e017409f8267020601d436e817121f24c5426a837b0f3a1af4037880b1fde048c092808b01b613142668065090a182429283e880df001c01f805d000a04fc03a826702e2135436e870103fe132c2618005007e001c02e813f04ce4c543ce81030dba43e41bd8065834603341ba405d800200140038027070a14d4015904709ca1354133936d06f500fe0008005000e03f401f84671ee20e140bc84b104ce1f1c0829037026a01c201fc007007e3dc41c2403f807e047c06a80d7000e169400281790056099c26a80e9021e051201fc00706f600fc003811f01aa035c2d29333039100fe002800723aa099a015c0010a6a100c0b34017875e1a9c37c4005803a008c00d80048017029430480a2800f005c01581430016001c0308001014a03f465a91531a31002e0008017000e029403084fd0056019c0a180fd00de1b7404e809300ba14d494486750f961e8451b80a1007e18ac0fa845109ae13a40f0800b1ee6118a01fc001002e00ac0a1800709fa01bc36e809d0126017429a8675014203f494487cb0f421f1c81b859100c2029403282ef020a019c38186ff0662132c01d927d0b9e00fc1c88462813b000400b815b07ae06040e040938002005c24d84b70a6a19d2037c017009e00aa032c00101fa0614060404f81e6050a003c001002e00ac0a180fd000e013c04e853500ca0bbc27280f280cb000400b80fd013a13ec94487c7206e013c015806702861bf40b0805f01121104045815f01261b740c781010c160194198812f00dd0276027805d802e00ac0a186fd018d013e0008007002e00ac0a1810501fa3a541f7808b009e171424d816100be06249dc404f8112069c264400783de057c00380170056050c08286fd0036011c09381ab01ea137404e8002800f000400b802b0286019c07e86fd009e001c0328331025e004436e805d0c16057c037880b20be45b404f406f8e021c0c357862b04410176051803702be07bc02a83a4800f005c003802a809f005c01591530285005e00d8017003a008c002c041000a0472022c05900c2023200bc001003e006c8c080092562141c015813f0dfa013c29b801701a601bc242808100ba01dc0668073008a06b434e853f0e7501be00080d300c2469c0b2942305d616ec27382c280bb0004015813f002e460400d80092562013c36e80fd0dfa12ec0ad805d0e72432c81b8407228901760d6813d034a03341614017a302006c00492b1009e007c28380dd22aa1d143a385c920c6005c04680592311005e00082790ac60bac34e8016809f1b74015813f057e01bc06e915502061d143a381730f02418c29c8439090900fe35d85d3056900ae000803f1ee22a84026802b068601bc173853709ee034c08392890f921724257869d210900ae7b8804f007e10ac550804d05ce034c081801b023e00ac01a80ab0d3e08a402e40ab89ee0bac91a404f80023dc4550803f009a013ca4486dd266614d408384fb25120d3490c87c7057e1abc26786b501a6063c8c382c30976182c0af854309de127433f862505d61c1a027c0010b6a16e41a5904a807f000400d80fd01610006057944f015e0004072811102ba1f1c81b803f02aa013c08a90f501e5013e000803f02aa039408880af020a0fbc606814b0116069a01fc001022203e4057801b0dbe02ac1b5803f009d02ae00080e5022203e408a81d9015502be00080e5003604b401380bd026203140888143015e45b46fb81550f8e028c36f8f8502724f645588114818b000407280bd026204b406e80c502aa03240a8805f23120004072815500361ce47c29155003a008c020802d009e001418e40c989ee000406681150eba23bc34e8040818b0004085825f0caa0004085806d04be1c24829869d06621b7c07280bd026204b401380dd0342052c8b091b70f6a142c30640bd8002042c09980270036050c058cdf700124ac2057c0010222006c0bc91e70046025c08a40ab828e04c2049c09b002202f2047c0af0282168c77c8f17056e3912023c0a5008d00be1db802e80c703b403184f5073a4afc0b2819705761e8c3b181ae811b0234040c08104e20a3c07b408d80aa0ba202dc2d705fe017c06840559a1206a435386a10191)) (q (ReplayFast.packedGroup 5 0x1c00492b1126a12c43e3903721ea00a6027804c8047006c03180f9002e003c034802b02b6008c4048097013624a200bd44f002e00ec00d80f300520cc400380092562025401b403b802e02ec079802f12e6024c4de4017820a028c08e803b066201040798063002d01064d780f3005e25cc01f80690096009c8b789bd00fe1b740ad816f0d6a057c7bd87ef077e02642dd81aa805f03cc1b38028802f004403d400f801e04840a18017009a00440504017801e04840a1804d001e012c25f80a71379003e25f804b001e010c0168051004602143028541002e5194029804101020154017804928dd010e08180a70036009c30288392302121400489b3011a01a40488ab91f01003e002801b003e003c0089181026603340048d19011226e44a8806f193d003e0218121001e02ae0088ef08153012c02dc0111d49000e02d8002814f09cc00140a1814e000a04fc0d1000500061638000813b06dc001409b8336000a04ac1990005024e0f68002811f064c001408b8316000a044c187000501fe000817d000501ee0bd800280ef1cac00140759106000a038c16d000501be1ce800080d3100c00040638a6a000202ec2ff0005012e16b800280870cd4001403f8666000a01cc2fb000500d619b800280630df400140078006000407e803505ae3acc0038031012a0fa49d4823f007500c60508034804300840004007806a379c0008003006a006c07e82d701764db400380cb006100de00180bb26da001c4dc81ed12e100d600080fd230200e2018c00101fa346465a80b700c22544177894d1b86000200cc00300020b5c07e80be80230ca40014007813602842958043002204240614003800203f400180070032006c11484bf04120de41d1853500be476c044859901163a5413a8143282a1c6a010c0fd0071006600d8001000e12fc1bc82f90006097401f82290746017c7b8813f04ea065426c91810266002424284951a32243a001c4bf0002001c17c801b00060ebc00c83a3006a0bac010854902660174017849502c2018c14780308043000401a82eb0042033c00380190746082429a837900be366a01ac003003200842be800707460be41d783b70afe02b46cb802f0b6200d402592bb0dad0086000800700320e8c00d90df092a4e8c08e805d020a041c25882750f96418c1bc80d305fa22da00cc003075e17fc000800700420824083801900d212548c3880f056600da034c01b21be1aa495880d70012023a01bc001094e01bc1ce9187101e06c415c8eda8043001c17c803f289e04cc06683790ac209d403b85c10929000e003803f0042000c24a8037289e03341bc856104ea) (q (ReplayFast.packedGroup 4 0xcc4025803101fe01843028009230100160548007000a000400d8229047e08f41188237006600e40088e4d1dc23a2472e8efb1ace1b2c05c8025258d0016000800700fa0b3401c8004800f012c05a805b016a02ac00d800102a601b405a8007019e08a4039805d00be03c4831878b0022022a003c03d0096016c00d8001000e0bac0138153001a31ec37d801101163bd436680ff00130024022400d80360874006811d026e1aca003c03d001600160088ee0800700040028029000e000c0098011001e0b3c6c1400f8002006c014800300260044025803f00ea002c01880270452003c08280ff03de01640238e9e8027002c00284bf1652018c0088070801f012c00284bf0286021a001c01b000200a40258005001e00d436e800305de08a400c806500b200e404f4007800a01e402b8013002a01ac03385750d2e1a64003816a801f00040258077013a1b741428050801700e40004005805e0012003c00b000d001600d8021014a00240a186bd02be007c08d811f01060232000c00f002e008c0028933000207fa002c00f002e12fc49d8005009600440474001801e005c0028815004604cc49a80110001008e00d8017001e24dc25f893b004624cc0038009256224d40158929005a00d404a402b8036005c007893701f212fc49d80231266) (ReplayFast.packedGroup 0 0x3289e002c001800100360014042801d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31505 : (runProg 6 (evenMask 217) (s31505,get4 s31505 0) p31505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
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
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h76 h78 h87 h90 h94 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1103,Z5263,Z1103,Z1103⟩,⟨Z1890,(R Z6314 u94 94),Z1890,Z1890⟩,⟨Z2750,(R Z7402 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z4334,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1245,Z5392,Z1245,Z1245⟩,⟨Z2077,Z6801,Z2077,Z2077⟩,⟨Z2878,(R Z7600 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z633 45),Z4624,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1444,Z5667,Z1444,Z1444⟩,⟨(R u107 Z2270 107),(R Z6963 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3234 u64 64),Z7804,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u87 Z981 87),(R Z5006 u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1657,Z5774,Z1657,Z1657⟩,⟨Z2522,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2522,Z2522⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4078 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,Z5286,Z1134,Z1134⟩,⟨Z1969,(R (R Z6530 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u126 Z2777 126),Z7434,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u87 Z346 87),Z4474,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1314 26),Z5454,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6850 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7656 u94 94),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z724,Z4708,Z724,Z724⟩,⟨(R Z1514 u94 94),Z5692,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2320 109),(R (R (R Z6981 u64 64) u70 70) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R (R Z7850 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1003,(R Z5028 u76 76),Z1003,Z1003⟩,⟨Z1746,Z5803,Z1746,Z1746⟩,⟨(R u113 Z2557 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3654⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4194,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1184 87),Z5321,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2023,(R (R Z6715 u16 16) u70 70),Z2023,Z2023⟩,⟨Z2818,(R (R Z7467 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4524,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1360,Z5474,Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R (R Z6892 u70 70) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3042 107),(R Z7688 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4941 u76 76),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1585,Z5721,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7024 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3439⟩,⟨⟨Z1029,Z5193,Z1029,Z1029⟩,⟨(R u43 Z1789 43),Z5839,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2649 u60 60),(R Z7315 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4252,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1213 8),Z5368,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2055,(R Z6774 u16 16),Z2055,Z2055⟩,⟨Z2846,(R (R Z7556 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z531 43),Z4574,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1408,Z5498,Z1408,Z1408⟩,⟨(R u107 Z2234 107),(R (R Z6928 u16 16) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4961 u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u87 Z1612 87),Z5749,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2495 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3512⟩,⟨⟨(R Z1068 u23 23),Z5216,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1866,(R Z6044 u70 70),Z1866,Z1866⟩,⟨(R u124 Z2672 124),(R Z7354 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,Z5269,Z1107,Z1107⟩,⟨(R u109 Z1925 109),(R (R Z6348 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u126 Z2762 126),Z7411,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z272 u14 14),Z4346,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1293,Z5408,Z1293,Z1293⟩,⟨Z2083,(R Z6820 u94 94),Z2083,Z2083⟩,⟨(R Z2887 u128 128),(R (R (R Z7604 u64 64) u94 94) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4632,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5674,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6967 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3255,(R (R Z7816 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z991,(R Z5012 u76 76),Z991,Z991⟩,⟨(R (R Z1673 u94 94) u128 128),Z5782,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2528 49),Z7200,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4086 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5293,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1981,Z6606,Z1981,Z1981⟩,⟨Z2783,(R (R Z7443 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z357 8),Z4484,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u26 Z1318 26),Z5458,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2175,Z6857,Z2175,Z2175⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7666 u64 64) u128 128),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4925 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1520 26),Z5701,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2324 109),(R (R (R Z7000 u64 64) u70 70) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3380⟩,⟨⟨Z1007,(R Z5032 u76 76),Z1007,Z1007⟩,⟨Z1768,Z5813,Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z7266,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4212,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1188 87),Z5352,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2038,(R (R (R Z6730 u64 64) u70 70) u128 128),Z2038,Z2038⟩,⟨(R u87 Z2822 87),(R (R Z7482 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5480,Z1383,Z1383⟩,⟨(R u43 Z2221 43),(R (R (R Z6900 u64 64) u70 70) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3092 124),(R Z7698 u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4945 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1600 87),Z5727,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2435,(R Z7044 u94 94),Z2435,Z2435⟩,Z3464⟩,⟨⟨Z1033,Z5199,Z1033,Z1033⟩,⟨(R u107 Z1819 107),Z5849,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2653 u60 60),(R Z7328 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3759⟩⟩,⟨⟨⟨Z183,Z4270,Z183,Z183⟩,⟨(R u8 Z1218 8),Z5374,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2059 8),Z6780,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2853,Z7570,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z557 107),Z4592,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,Z5653,Z1412,Z1412⟩,⟨(R u107 Z2238 107),(R Z6936 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3145 109),(R Z7769 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z936,(R Z4992 u76 76),Z936,Z936⟩,⟨(R u87 Z1616 87),Z5756,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2508 113),Z7146,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3521⟩,⟨⟨Z1077,Z5247,Z1077,Z1077⟩,⟨Z1875,(R (R Z6068 u70 70) u94 94),Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3906,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,Z5273,Z1111,Z1111⟩,⟨Z1943,(R Z6458 u94 94),Z1943,Z1943⟩,⟨(R u126 Z2769 126),Z7419,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u8 Z309 8),Z4351,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1305 u90 90),Z5444,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2092,(R Z6830 u94 94),Z2092,Z2092⟩,⟨(R Z2892 u128 128),(R (R Z7642 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4656,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1471,Z5680,Z1471,Z1471⟩,⟨(R u45 Z2306 45),(R Z6971 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3262 u128 128),Z7834,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z995,(R Z5016 u76 76),Z995,Z995⟩,⟨Z1678,Z5791,Z1678,Z1678⟩,⟨(R u113 Z2549 113),Z7219,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4100 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1176 87),Z5303,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z1994 u70 70) u110 110),Z6618,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2795,Z7451,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z365 8),Z4496,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1322 26),Z5464,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2179,Z6869,Z2179,Z2179⟩,⟨(R u43 Z3011 43),Z7675,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z758,(R Z4929 u76 76),Z758,Z758⟩,⟨Z1572,Z5710,Z1572,Z1572⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7004 u70 70) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3395⟩,⟨⟨Z1016,(R Z5038 u76 76),Z1016,Z1016⟩,⟨Z1772,Z5822,Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R Z7297 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4222,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1192 87),Z5356,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2047,Z6740,Z2047,Z2047⟩,⟨(R u87 Z2831 87),Z7507,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u26 Z469 26),Z4554,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1389,Z5484,Z1389,Z1389⟩,⟨(R u43 Z2225 43),(R (R Z6917 u16 16) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7722 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4951 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,Z5733,Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7062 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3491⟩,⟨⟨Z1038,Z5203,Z1038,Z1038⟩,⟨Z1837,Z5865,Z1837,Z1837⟩,⟨(R u124 Z2662 124),(R Z7337 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3763⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4284,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1223 u23 23),Z5378,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2063,(R Z6784 u94 94),Z2063,Z2063⟩,⟨(R Z2865 u64 64),(R (R Z7577 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4600,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1416 26),Z5657,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2242,(R Z6942 u70 70),Z2242,Z2242⟩,⟨(R u126 Z3189 126),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4996 u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1625,Z5762,Z1625,Z1625⟩,⟨(R u113 Z2512 113),Z7160,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3547⟩,⟨⟨Z1095,Z5252,Z1095,Z1095⟩,⟨Z1879,(R (R Z6168 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4060 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,Z5279,Z1115,Z1115⟩,⟨Z1964,Z6476,Z1964,Z1964⟩,⟨Z2773,(R Z7425 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z342 87),Z4366,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1310 26),Z5448,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2100 u72 72),Z6843,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u113 Z2937 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4690,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1506,Z5686,Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R Z6975 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3321,(R (R Z7841 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z999,(R Z5022 u76 76),Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5797,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z7240,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4118 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1180 87),Z5316,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2018,(R (R Z6652 u64 64) u128 128),Z2018,Z2018⟩,⟨(R Z2810 u23 23),(R Z7457 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4514,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u26 Z1326 26),Z5468,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2203 u110 110),(R (R Z6883 u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7681 u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z775,(R Z4933 u76 76),Z775,Z775⟩,⟨Z1578,Z5716,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R (R Z7008 u64 64) u70 70) u94 94) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3432⟩,⟨⟨Z1025,(R Z5046 u76 76),Z1025,Z1025⟩,⟨Z1780,Z5828,Z1780,Z1780⟩,⟨Z2626,(R Z7302 u16 16),Z2626,Z2626⟩,Z3710⟩⟩,⟨⟨⟨Z141,Z4234,Z141,Z141⟩,⟨(R u87 Z1199 87),Z5362,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2051,(R Z6765 u16 16),Z2051,Z2051⟩,⟨Z2840,(R Z7531 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4564,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1394,Z5490,Z1394,Z1394⟩,⟨(R u107 Z2229 107),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7733 u94 94),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z906,(R Z4957 u76 76),Z906,Z906⟩,⟨Z1608,Z5739,Z1608,Z1608⟩,⟨(R Z2483 u110 110),Z7089,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3500⟩,⟨⟨Z1050,Z5212,Z1050,Z1050⟩,⟨Z1859,Z5992,Z1859,Z1859⟩,⟨Z2666,(R Z7345 u16 16),Z2666,Z2666⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4326,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1232 87),Z5384,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u8 Z2067 8),Z6793,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2870,Z7589,Z2870,Z2870⟩⟩,⟨⟨(R Z590 u16 16),Z4617,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1424 26),Z5663,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2247 43),(R Z6959 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R (R Z7793 u64 64) u94 94) u128 128),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z970,(R Z5002 u76 76),Z970,Z970⟩,⟨(R (R Z1648 u16 16) u64 64),Z5768,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7177 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3574⟩,⟨⟨Z1099,Z5258,Z1099,Z1099⟩,⟨Z1886,Z6302,Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1104,Z5264,Z1104,Z1104⟩,⟨(R u45 Z1892 45),(R Z6316 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2755 u62 62),Z7405,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u65 Z239 65),Z4336,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1253 u72 72),Z5396,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2078,(R (R Z6805 u64 64) u128 128),Z2078,Z2078⟩,⟨Z2879,(R Z7601 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u45 Z634 45),Z4626,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u124 Z1446 124),Z5668,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6964 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3235 u64 64),(R (R Z7807 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z986,(R Z5007 u76 76),Z986,Z986⟩,⟨Z1659,Z5775,Z1659,Z1659⟩,⟨(R u49 Z2523 49),Z7192,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4080 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z5287,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1970,(R Z6578 u94 94),Z1970,Z1970⟩,⟨(R u126 Z2778 126),(R Z7435 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z348 u72 72),Z4476,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1315 26),Z5455,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2975 124),(R Z7658 u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4720,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1515 u94 94),Z5693,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2321 109),(R (R (R Z6991 u64 64) u70 70) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3372⟩,⟨⟨Z1004,(R Z5029 u76 76),Z1004,Z1004⟩,⟨Z1754,Z5806,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R Z7257 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4196,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1185 87),Z5322,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2025,(R Z6719 u70 70),Z2025,Z2025⟩,⟨Z2819,Z7474,Z2819,Z2819⟩⟩,⟨⟨Z406,Z4528,Z406,Z406⟩,⟨Z1362,Z5475,Z1362,Z1362⟩,⟨(R u43 Z2213 43),(R Z6893 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3044 107),Z7695,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z4942 u76 76),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1588,Z5724,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7026 u64 64) u70 70) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3460⟩,⟨⟨Z1030,Z5196,Z1030,Z1030⟩,⟨(R u43 Z1792 43),Z5842,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2650 u60 60),(R Z7321 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4254,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1215 8),Z5369,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2056 8),(R Z6775 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2847,(R (R Z7560 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z551 107),Z4576,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1409,Z5499,Z1409,Z1409⟩,⟨(R u107 Z2235 107),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7747 u64 64) u128 128),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z932,(R Z4962 u76 76),Z932,Z932⟩,⟨(R u87 Z1613 87),Z5753,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2505 49),(R (R Z7127 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3515⟩,⟨⟨(R u87 Z1070 87),Z5217,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1867,(R Z6054 u70 70),Z1867,Z1867⟩,⟨Z2673,(R Z7360 u16 16),Z2673,Z2673⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨(R u109 Z1930 109),(R (R Z6446 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2763,(R Z7414 u94 94),Z2763,Z2763⟩⟩,⟨⟨Z300,Z4348,Z300,Z300⟩,⟨(R Z1301 u90 90),Z5411,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2086,Z6821,Z2086,Z2086⟩,⟨(R Z2888 u128 128),Z7608,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4636,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,Z5675,Z1466,Z1466⟩,⟨(R u45 Z2299 45),(R Z6968 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3258 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z992,(R Z5013 u76 76),Z992,Z992⟩,⟨(R (R Z1674 u94 94) u128 128),Z5785,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2529 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4088 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5298,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1990 u110 110),Z6608,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2787,(R Z7444 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z359 8),Z4488,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1319 26),Z5459,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2176,(R (R Z6862 u64 64) u128 128),Z2176,Z2176⟩,⟨(R u124 Z2986 124),(R (R Z7672 u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z750,(R Z4926 u76 76),Z750,Z750⟩,⟨Z1521,Z5704,Z1521,Z1521⟩,⟨(R u109 Z2325 109),(R (R Z7001 u70 70) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3388⟩,⟨⟨Z1008,(R Z5035 u76 76),Z1008,Z1008⟩,⟨Z1769,Z5817,Z1769,Z1769⟩,⟨(R u113 Z2602 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4214,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1189 87),Z5353,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2043,(R Z6732 u16 16),Z2043,Z2043⟩,⟨(R u87 Z2823 87),(R (R Z7485 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4538,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,Z5481,Z1385,Z1385⟩,⟨(R u43 Z2222 43),(R Z6904 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3093 124),(R Z7703 u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4946 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,Z5728,Z1601,Z1601⟩,⟨(R Z2456 u64 64),(R Z7053 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3465⟩,⟨⟨Z1034,Z5200,Z1034,Z1034⟩,⟨(R u107 Z1827 107),Z5853,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2654 u60 60),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4272,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1219,Z5375,Z1219,Z1219⟩,⟨Z2060,Z6781,Z2060,Z2060⟩,⟨Z2856,Z7571,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z558 107),Z4594,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1413,Z5654,Z1413,Z1413⟩,⟨(R u107 Z2239 107),(R (R Z6937 u70 70) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3147 109),(R Z7770 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4993 u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1617,Z5757,Z1617,Z1617⟩,⟨(R u113 Z2509 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3524⟩,⟨⟨(R u87 Z1082 87),Z5248,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1876,(R (R (R Z6100 u64 64) u70 70) u128 128),Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R (R Z7365 u16 16) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z5276,Z1112,Z1112⟩,⟨Z1956,(R Z6460 u94 94),Z1956,Z1956⟩,⟨Z2770,Z7420,Z2770,Z2770⟩⟩,⟨⟨(R Z326 u23 23),Z4352,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1306,Z5445,Z1306,Z1306⟩,⟨(R Z2097 u72 72),Z6837,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u113 Z2928 113),(R Z7643 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4672,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,Z5681,Z1477,Z1477⟩,⟨(R u45 Z2307 45),(R Z6972 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3263,(R (R Z7836 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z996,(R Z5017 u76 76),Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5792,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7229 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4104 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1177 87),Z5306,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z6626 u64 64) u128 128),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2801,(R (R Z7452 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z366 8),Z4498,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1323 26),Z5465,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2196,Z6871,Z2196,Z2196⟩,⟨(R u43 Z3016 43),(R (R Z7677 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z772,(R Z4930 u76 76),Z772,Z772⟩,⟨Z1573,Z5711,Z1573,Z1573⟩,⟨(R u45 Z2330 45),(R (R Z7005 u70 70) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3397⟩,⟨⟨Z1017,(R Z5041 u76 76),Z1017,Z1017⟩,⟨Z1773,Z5823,Z1773,Z1773⟩,⟨(R u113 Z2613 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4224,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1193 87),Z5357,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,(R (R Z6747 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u87 Z2832 87),(R (R Z7511 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u26 Z475 26),Z4556,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1390,Z5487,Z1390,Z1390⟩,⟨(R u107 Z2226 107),(R (R Z6918 u16 16) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7726 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4954 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1605,Z5734,Z1605,Z1605⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3495⟩,⟨⟨Z1039,Z5207,Z1039,Z1039⟩,⟨Z1849,Z5972,Z1849,Z1849⟩,⟨(R u124 Z2663 124),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4296,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u87 Z1228 87),Z5381,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u8 Z2064 8),Z6788,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2866 u64 64),Z7580,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4602,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1418,Z5658,Z1418,Z1418⟩,⟨(R u43 Z2243 43),(R Z6943 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R (R Z7781 u64 64) u94 94) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u87 Z967 87),(R Z4997 u76 76),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1630,Z5763,Z1630,Z1630⟩,⟨(R u113 Z2513 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3551⟩,⟨⟨Z1096,Z5253,Z1096,Z1096⟩,⟨Z1882,(R Z6270 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2713 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4062 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1122,Z5280,Z1122,Z1122⟩,⟨Z1965,(R (R Z6490 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u126 Z2774 126),Z7429,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u87 Z343 87),Z4368,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1311 26),Z5449,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2101 u72 72),(R (R Z6847 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2942,(R Z7652 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4692,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1507,Z5687,Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R Z6976 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3322,Z7843,Z3322,Z3322⟩⟩,⟨⟨Z1000,(R Z5023 u76 76),Z1000,Z1000⟩,⟨Z1731,Z5798,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4120 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1181 87),Z5317,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2020,(R (R Z6672 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2815,(R Z7458 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4516,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u26 Z1327 26),Z5469,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2204 u110 110),(R (R Z6885 u16 16) u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7682,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z776,(R Z4936 u76 76),Z776,Z776⟩,⟨Z1579,Z5718,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7010 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3433⟩,⟨⟨Z1026,(R Z5047 u76 76),Z1026,Z1026⟩,⟨Z1781,Z5831,Z1781,Z1781⟩,⟨Z2628,(R Z7303 u16 16),Z2628,Z2628⟩,Z3712⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4236,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1200 87),Z5363,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2052,(R Z6767 u16 16),Z2052,Z2052⟩,⟨Z2841,(R Z7534 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨Z1395,Z5493,Z1395,Z1395⟩,⟨(R u107 Z2230 107),(R (R Z6924 u16 16) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,(R Z7734 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z921,(R Z4958 u76 76),Z921,Z921⟩,⟨(R u87 Z1609 87),Z5742,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R (R Z2484 u110 110) u128 128),Z7101,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3501⟩,⟨⟨(R Z1063 u23 23),Z5213,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1862,Z6012,Z1862,Z1862⟩,⟨(R u124 Z2668 124),(R Z7351 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4328,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1234 87),Z5385,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u8 Z2068 8),Z6794,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2872,Z7593,Z2872,Z2872⟩⟩,⟨⟨(R Z591 u16 16),Z4618,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1425 26),Z5664,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2249 43),(R Z6960 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R (R Z7795 u64 64) u94 94) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z971,(R Z5003 u76 76),Z971,Z971⟩,⟨(R (R Z1649 u16 16) u64 64),Z5769,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7178 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩,⟨⟨Z1100,Z5259,Z1100,Z1100⟩,⟨Z1887,Z6304,Z1887,Z1887⟩,⟨(R u113 Z2726 113),Z7398,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,Z5267,Z1105,Z1105⟩,⟨(R u109 Z1918 109),Z6332,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2757,Z7406,Z2757,Z2757⟩⟩,⟨⟨(R Z244 u70 70),Z4338,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1254,Z5398,Z1254,Z1254⟩,⟨Z2080,Z6813,Z2080,Z2080⟩,⟨Z2882,(R Z7602 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4628,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u124 Z1448 124),Z5671,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2273 107),(R Z6965 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3236 u64 64),(R (R Z7811 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z989,(R Z5008 u76 76),Z989,Z989⟩,⟨Z1668,Z5778,Z1668,Z1668⟩,⟨(R u49 Z2525 49),(R Z7193 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4082 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u94 94),Z5288,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1972,(R (R (R Z6598 u64 64) u94 94) u128 128),Z1972,Z1972⟩,⟨Z2779,Z7436,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z354 8),Z4480,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1316 26),Z5456,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6854 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2978 126),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4921 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1516 u94 94),Z5694,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z6992 u70 70) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨Z1005,(R Z5030 u76 76),Z1005,Z1005⟩,⟨Z1755,Z5807,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z7263 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1186 87),Z5323,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2026,(R (R Z6722 u70 70) u94 94),Z2026,Z2026⟩,⟨(R u87 Z2820 87),Z7475,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z429,Z4532,Z429,Z429⟩,⟨Z1381,Z5476,Z1381,Z1381⟩,⟨(R u43 Z2214 43),(R Z6895 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3045 107),(R (R Z7696 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4943 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,Z5725,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7033 u64 64) u70 70) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3462⟩,⟨⟨Z1031,Z5197,Z1031,Z1031⟩,⟨(R u107 Z1815 107),Z5843,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,(R (R Z7323 u16 16) u94 94),Z2651,Z2651⟩,Z3756⟩⟩,⟨⟨⟨Z161,Z4256,Z161,Z161⟩,⟨Z1216,Z5372,Z1216,Z1216⟩,⟨Z2057,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2057,Z2057⟩,⟨Z2850,Z7567,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z554 107),Z4586,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1410,Z5502,Z1410,Z1410⟩,⟨(R u107 Z2236 107),(R Z6933 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7753 u64 64) u128 128),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4965 u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1614,Z5754,Z1614,Z1614⟩,⟨(R u113 Z2506 113),(R Z7139 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3517⟩,⟨⟨(R u87 Z1071 87),Z5218,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1870,(R Z6056 u70 70),Z1870,Z1870⟩,⟨(R u124 Z2674 124),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,Z5271,Z1109,Z1109⟩,⟨(R u109 Z1931 109),Z6454,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2764,Z7415,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z302 8),Z4349,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1302 u90 90),Z5414,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2087,Z6824,Z2087,Z2087⟩,⟨Z2889,(R (R Z7611 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u109 Z657 109),Z4648,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1467,Z5676,Z1467,Z1467⟩,⟨(R u45 Z2300 45),(R Z6969 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3260 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z993,(R Z5014 u76 76),Z993,Z993⟩,⟨(R (R Z1675 u94 94) u128 128),Z5789,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2530 49),Z7215,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5299,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R (R Z1991 u70 70) u110 110),Z6610,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2789,Z7448,Z2789,Z2789⟩⟩,⟨⟨(R u8 Z360 8),Z4490,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1320 26),Z5460,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2177,Z6863,Z2177,Z2177⟩,⟨(R u126 Z2989 126),Z7673,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z755,(R Z4927 u76 76),Z755,Z755⟩,⟨(R u26 Z1524 26),Z5708,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2326 109),(R (R Z7002 u70 70) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3392⟩,⟨⟨Z1009,(R Z5036 u76 76),Z1009,Z1009⟩,⟨Z1770,Z5818,Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z7293 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4216,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1190 87),Z5354,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2044,Z6736,Z2044,Z2044⟩,⟨(R u87 Z2828 87),(R (R Z7488 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4540,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,Z5482,Z1387,Z1387⟩,⟨(R u43 Z2223 43),(R Z6905 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3094 124),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4947 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,Z5731,Z1602,Z1602⟩,⟨(R Z2457 u16 16),(R Z7056 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3467⟩,⟨⟨Z1036,Z5201,Z1036,Z1036⟩,⟨(R u107 Z1828 107),Z5856,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2659 124),(R (R Z7334 u16 16) u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4278,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1220 8),Z5376,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2061,Z6782,Z2061,Z2061⟩,⟨Z2859,Z7574,Z2859,Z2859⟩⟩,⟨⟨(R Z559 u76 76),Z4596,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u26 Z1414 26),Z5655,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2240 107),(R Z6938 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3150 109),(R Z7771 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4994 u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1618 87),Z5760,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),Z7152,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3525⟩,⟨⟨(R u87 Z1083 87),Z5249,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1877,(R Z6108 u16 16),Z1877,Z1877⟩,⟨(R u49 Z2694 49),(R (R Z7366 u16 16) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4054 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z5277,Z1113,Z1113⟩,⟨Z1959,Z6470,Z1959,Z1959⟩,⟨(R u126 Z2771 126),(R (R Z7422 u64 64) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u87 Z340 87),Z4354,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1308 26),Z5446,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2098 u72 72),(R (R Z6838 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u113 Z2930 113),Z7646,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4676,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1489,Z5682,Z1489,Z1489⟩,⟨(R u45 Z2308 45),(R (R Z6973 u70 70) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3317,Z7837,Z3317,Z3317⟩⟩,⟨⟨Z997,(R Z5020 u76 76),Z997,Z997⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5795,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4106 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1178 87),Z5309,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1996,Z6632,Z1996,Z1996⟩,⟨Z2804,(R Z7453 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z369 8),Z4500,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u26 Z1324 26),Z5466,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2201,(R (R Z6873 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u43 Z3018 43),Z7678,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z773,(R Z4931 u76 76),Z773,Z773⟩,⟨Z1575,Z5712,Z1575,Z1575⟩,⟨(R u45 Z2331 45),(R (R Z7006 u70 70) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3399⟩,⟨⟨Z1018,(R Z5042 u76 76),Z1018,Z1018⟩,⟨Z1774,Z5824,Z1774,Z1774⟩,⟨(R u113 Z2614 113),(R Z7299 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4228,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1194 87),Z5358,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2049,(R (R Z6763 u64 64) u128 128),Z2049,Z2049⟩,⟨(R u87 Z2833 87),Z7526,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z492 78),Z4558,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1392,Z5488,Z1392,Z1392⟩,⟨(R u107 Z2227 107),(R (R Z6919 u16 16) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3102 124),(R (R Z7731 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z883,(R Z4955 u76 76),Z883,Z883⟩,⟨(R u87 Z1606 87),Z5737,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2479,Z7074,Z2479,Z2479⟩,Z3496⟩,⟨⟨Z1040,Z5210,Z1040,Z1040⟩,⟨Z1853,Z5982,Z1853,Z1853⟩,⟨Z2664,(R Z7343 u16 16),Z2664,Z2664⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4312,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u87 Z1229 87),Z5382,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u8 Z2065 8),Z6791,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2867,(R (R Z7587 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z588 u16 16),Z4604,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1419,Z5659,Z1419,Z1419⟩,⟨(R u43 Z2244 43),(R (R (R Z6945 u64 64) u70 70) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R (R Z7786 u64 64) u94 94) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4998 u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1646 u16 16),Z5764,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2515 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨Z1097,Z5254,Z1097,Z1097⟩,⟨Z1884,(R Z6272 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2714 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4064 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,Z5281,Z1125,Z1125⟩,⟨Z1966,(R (R Z6492 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u126 Z2775 126),Z7430,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z344,Z4470,Z344,Z344⟩,⟨(R u26 Z1312 26),Z5450,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6848 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R Z7653 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4694,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1510,Z5688,Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R Z6978 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3327,(R (R Z7845 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z1001,(R Z5024 u76 76),Z1001,Z1001⟩,⟨Z1742,Z5801,Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R Z7248 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4190,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1182 87),Z5318,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2021,(R (R Z6708 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2816,(R Z7459 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4518,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1330 26),Z5472,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2205,(R Z6888 u70 70),Z2205,Z2205⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7684 u64 64) u128 128),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4937 u76 76),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1582,Z5719,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7012 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3434⟩,⟨⟨Z1027,(R Z5050 u76 76),Z1027,Z1027⟩,⟨Z1782,Z5834,Z1782,Z1782⟩,⟨Z2640,(R Z7305 u16 16),Z2640,Z2640⟩,Z3715⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4238,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1201,Z5364,Z1201,Z1201⟩,⟨(R u8 Z2053 8),(R Z6771 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2843,(R (R (R Z7538 u64 64) u94 94) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z519 43),Z4570,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1398,Z5494,Z1398,Z1398⟩,⟨(R u107 Z2232 107),(R (R Z6926 u16 16) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3121 45),(R Z7737 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z922,(R Z4959 u76 76),Z922,Z922⟩,⟨Z1610,Z5743,Z1610,Z1610⟩,⟨(R (R Z2485 u110 110) u128 128),Z7110,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3505⟩,⟨⟨(R Z1064 u23 23),Z5214,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1863,(R (R Z6027 u64 64) u128 128),Z1863,Z1863⟩,⟨(R u124 Z2669 124),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4330,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1236 87),Z5389,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2069 8),Z6796,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2873,(R Z7597 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z618,Z4619,Z618,Z618⟩,⟨(R u26 Z1427 26),Z5665,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2251 43),(R Z6961 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3211,(R (R (R Z7796 u64 64) u94 94) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u87 Z979 87),(R Z5004 u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5770,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3578⟩,⟨⟨Z1101,Z5260,Z1101,Z1101⟩,⟨Z1888,Z6308,Z1888,Z1888⟩,⟨Z2731,Z7399,Z2731,Z2731⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1106,Z5268,Z1106,Z1106⟩,⟨(R u109 Z1924 109),Z6344,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2759 u62 62),(R (R Z7410 u64 64) u128 128),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u8 Z263 8),Z4340,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1255 26),Z5404,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2081,Z6819,Z2081,Z2081⟩,⟨Z2885,(R Z7603 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4630,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u124 Z1457 124),Z5673,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6966 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3237,(R (R Z7814 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z990,(R Z5011 u76 76),Z990,Z990⟩,⟨(R Z1672 u94 94),Z5779,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2526 49),Z7194,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1144 u70 70),Z5291,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1975,(R (R (R Z6600 u64 64) u94 94) u128 128),Z1975,Z1975⟩,⟨(R u126 Z2780 126),Z7442,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u8 Z356 8),Z4482,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1317 26),Z5457,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2155,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2155,Z2155⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7661,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4922 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1517 u94 94),Z5698,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6997 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩,⟨⟨Z1006,(R Z5031 u76 76),Z1006,Z1006⟩,⟨Z1756,Z5810,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4208,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),Z5326,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2032,(R Z6723 u70 70),Z2032,Z2032⟩,⟨Z2821,(R (R Z7478 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z4534,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z5477,Z1382,Z1382⟩,⟨(R u43 Z2216 43),(R Z6898 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3082 124),(R Z7697 u94 94),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4944 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,Z5726,Z1599,Z1599⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7042,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3463⟩,⟨⟨Z1032,Z5198,Z1032,Z1032⟩,⟨(R u107 Z1818 107),Z5846,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2652 u60 60),(R Z7324 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3758⟩⟩,⟨⟨⟨Z177,Z4266,Z177,Z177⟩,⟨(R u8 Z1217 8),Z5373,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2058 8),Z6779,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2852,(R Z7569 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z556 107),Z4588,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1411,Z5505,Z1411,Z1411⟩,⟨(R u107 Z2237 107),(R Z6934 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3143 109),(R (R Z7762 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4991 u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1615 87),Z5755,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2507 113),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3519⟩,⟨⟨(R u87 Z1072 87),Z5221,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1874,(R (R Z6066 u70 70) u94 94),Z1874,Z1874⟩,⟨Z2677,(R (R Z7362 u16 16) u94 94),Z2677,Z2677⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3898 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,Z5272,Z1110,Z1110⟩,⟨Z1939,Z6456,Z1939,Z1939⟩,⟨(R u126 Z2768 126),Z7418,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u8 Z305 8),Z4350,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1304 u90 90),Z5443,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2089,(R (R Z6828 u64 64) u128 128),Z2089,Z2089⟩,⟨(R Z2891 u128 128),(R (R Z7622 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4652,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1468,Z5679,Z1468,Z1468⟩,⟨(R u45 Z2301 45),(R (R (R Z6970 u64 64) u70 70) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3261 u128 128),Z7833,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z994,(R Z5015 u76 76),Z994,Z994⟩,⟨(R (R Z1677 u94 94) u128 128),Z5790,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2532 49),(R Z7218 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4096 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1175 87),Z5302,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R (R Z1993 u70 70) u110 110),Z6614,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2792,Z7449,Z2792,Z2792⟩⟩,⟨⟨(R u8 Z363 8),Z4492,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1321 26),Z5463,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2178,(R (R Z6868 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2999,Z7674,Z2999,Z2999⟩⟩,⟨⟨Z756,(R Z4928 u76 76),Z756,Z756⟩,⟨(R u26 Z1530 26),Z5709,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2327 109),(R (R Z7003 u70 70) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3394⟩,⟨⟨Z1015,(R Z5037 u76 76),Z1015,Z1015⟩,⟨Z1771,Z5819,Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z7296 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4220,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1191 87),Z5355,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2046,(R Z6739 u94 94),Z2046,Z2046⟩,⟨(R u87 Z2829 87),Z7496,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨Z1388,Z5483,Z1388,Z1388⟩,⟨(R u43 Z2224 43),(R (R Z6908 u70 70) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7711 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4948 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1603 87),Z5732,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7060 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3488⟩,⟨⟨Z1037,Z5202,Z1037,Z1037⟩,⟨(R u107 Z1830 107),Z5859,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2660,(R Z7335 u16 16),Z2660,Z2660⟩,Z3762⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4280,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1221 8),Z5377,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2062 8),Z6783,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2864 u64 64),Z7576,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z579,Z4598,Z579,Z579⟩,⟨(R u26 Z1415 26),Z5656,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2241 107),(R Z6941 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3151 109),(R Z7772 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4995 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1621,Z5761,Z1621,Z1621⟩,⟨(R u113 Z2511 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩,⟨⟨Z1093,Z5250,Z1093,Z1093⟩,⟨Z1878,Z6148,Z1878,Z1878⟩,⟨(R u113 Z2708 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4056 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5278,Z1114,Z1114⟩,⟨Z1962,Z6474,Z1962,Z1962⟩,⟨Z2772,Z7424,Z2772,Z2772⟩⟩,⟨⟨Z341,Z4356,Z341,Z341⟩,⟨(R u26 Z1309 26),Z5447,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2099 u72 72),Z6840,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u113 Z2934 113),Z7647,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z698 78),Z4680,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1490,Z5683,Z1490,Z1490⟩,⟨(R u45 Z2309 45),(R Z6974 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3319,Z7838,Z3319,Z3319⟩⟩,⟨⟨Z998,(R Z5021 u76 76),Z998,Z998⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5796,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7239 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4108 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1179 87),Z5315,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2017,(R (R Z6650 u64 64) u128 128),Z2017,Z2017⟩,⟨(R Z2809 u23 23),(R Z7456 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z372 8),Z4512,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1325 26),Z5467,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2202 u110 110),(R (R Z6877 u64 64) u128 128),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7679,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z774,(R Z4932 u76 76),Z774,Z774⟩,⟨Z1576,Z5713,Z1576,Z1576⟩,⟨(R u45 Z2334 45),(R (R Z7007 u70 70) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3401⟩,⟨⟨Z1020,(R Z5043 u76 76),Z1020,Z1020⟩,⟨Z1778,Z5827,Z1778,Z1778⟩,⟨(R u113 Z2617 113),(R Z7301 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩,⟨⟨⟨Z139,Z4232,Z139,Z139⟩,⟨(R u87 Z1196 87),Z5359,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,(R Z6764 u16 16),Z2050,Z2050⟩,⟨Z2834,(R (R Z7530 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z503 78),Z4560,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1393,Z5489,Z1393,Z1393⟩,⟨(R u107 Z2228 107),(R (R Z6920 u16 16) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7732 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4956 u76 76),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1607 87),Z5738,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z7081 u64 64) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3498⟩,⟨⟨Z1041,Z5211,Z1041,Z1041⟩,⟨Z1858,Z5984,Z1858,Z1858⟩,⟨(R u124 Z2665 124),(R (R Z7344 u16 16) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4322,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1231 87),Z5383,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2066,(R (R Z6792 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2869,(R Z7588 u94 94),Z2869,Z2869⟩⟩,⟨⟨Z589,Z4608,Z589,Z589⟩,⟨Z1421,Z5662,Z1421,Z1421⟩,⟨(R u43 Z2246 43),(R Z6953 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R (R Z7790 u64 64) u94 94) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u87 Z969 87),(R Z5001 u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1647 u64 64),Z5767,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2516 113),(R Z7173 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3572⟩,⟨⟨Z1098,Z5257,Z1098,Z1098⟩,⟨Z1885,(R Z6284 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4076 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,Z5284,Z1128,Z1128⟩,⟨Z1967,Z6528,Z1967,Z1967⟩,⟨Z2776,(R (R Z7433 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u87 Z345 87),Z4472,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1313 26),Z5453,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6849 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u26 Z2956 26),(R Z7654 u94 94),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4696,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R Z1513 u94 94),Z5689,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2319 109),(R Z6980 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,(R (R Z7847 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z1002,(R Z5025 u76 76),Z1002,Z1002⟩,⟨Z1745,Z5802,Z1745,Z1745⟩,⟨(R u113 Z2556 113),Z7255,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4192,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1183 87),Z5319,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2022,(R Z6713 u70 70),Z2022,Z2022⟩,⟨(R u87 Z2817 87),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4520,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1331 26),Z5473,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R Z2206 u110 110),(R Z6889 u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3037 107),(R (R Z7686 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4940 u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1584,Z5720,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7015 u64 64) u70 70) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3436⟩,⟨⟨Z1028,(R Z5053 u76 76),Z1028,Z1028⟩,⟨Z1784,Z5838,Z1784,Z1784⟩,⟨Z2647,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2647,Z2647⟩,Z3719⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4240,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1212,Z5366,Z1212,Z1212⟩,⟨Z2054,(R Z6772 u16 16),Z2054,Z2054⟩,⟨Z2844,Z7552,Z2844,Z2844⟩⟩,⟨⟨(R u43 Z522 43),Z4572,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1407,Z5495,Z1407,Z1407⟩,⟨(R u107 Z2233 107),(R (R Z6927 u16 16) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7739 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4960 u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1611,Z5746,Z1611,Z1611⟩,⟨(R u49 Z2490 49),Z7112,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩,⟨⟨(R Z1065 u23 23),Z5215,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1864,(R Z6042 u70 70),Z1864,Z1864⟩,⟨(R u124 Z2671 124),(R (R Z7353 u16 16) u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4332,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1242,Z5391,Z1242,Z1242⟩,⟨Z2076,(R Z6797 u94 94),Z2076,Z2076⟩,⟨Z2876,(R Z7598 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z631 45),Z4620,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1430,Z5666,Z1430,Z1430⟩,⟨(R u107 Z2269 107),(R (R Z6962 u70 70) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3232 u64 64),(R (R Z7802 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z980 87),(R Z5005 u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5773,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7186 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩,⟨⟨Z1102,Z5262,Z1102,Z1102⟩,⟨Z1889,Z6312,Z1889,Z1889⟩,⟨Z2734,Z7401,Z2734,Z2734⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31505 ok31505)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s34703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 130854501531686) (lf 57349)) (node (lf 1288063580369010710) (lf 756688302966538264) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1135011022429913260) (lf 123159530176596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1827027) (lf 6567806579146423091212) (lf 1827027) (lf 1827027))) (node (node (lf 79791760605869320014209030) (lf 3440975) (lf 1099009162774216752) (lf 79791760605869320014209030)) (node (lf 31339370061833) (lf 837756396002066460) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 14161182740) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 9932570644) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140973575) (lf 878307490117713936) (lf 1140973575) (lf 1140973575)) (node (lf 130304812884133) (lf 1135023662652096540) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 130856850423856) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 96768163708966) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46731190509573) (lf 918839888039215168) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 9298167911833444024360) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 6494001586253917896712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007675) (lf 129757942218856) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1062942977796014122) (lf 1597587)) (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 105565935583390) (lf 7600977398250670227520) (lf 105565935583390) (lf 105565935583390)) (node (lf 6241820749) (lf 846774595876175884) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261177481) (lf 3375457) (lf 1071986465632518194) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 810742494416699420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 14966718512) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 6494019607249497178132) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394321764486) (lf 116559171977244) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228210703) (lf 6862999530218191224862) (lf 4228210703) (lf 4228210703)) (node (lf 8191291231262545068174) (lf 122608701374532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 202317388120144) (lf 127554758180906) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1237015) (lf 810727101253779472) (lf 1237015) (lf 1237015)) (node (lf 846776247694688404) (lf 7600959372857044434988) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 974919) (lf 103363220275208) (lf 974919) (lf 974919)) (node (lf 139105067245757) (lf 8707628904894762926116) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 1099009162371563562) (lf 13221568645)) (node (lf 99517413499013) (lf 7379508360984463310872) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 9298167931624653324364) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 8707800028486463782924) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3342701) (lf 130855843004472) (lf 11476787339)) (node (lf 1053944578863022218) (lf 1135006070465789980) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772246155) (lf 1949907) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 8707664924895688933396) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605734408) (lf 1135014319085289502) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 7527136360068471586846) (lf 3288702993) (lf 3288702993)) (node (lf 44535388905489) (lf 130857723125868) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434676543674628493180980) (lf 107764085456946) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330573011789929414664) (lf 7084324422609508073488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105016045559979) (lf 7379562419573154644020) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630359) (lf 6272559594774731063308) (lf 1630359) (lf 1630359)) (node (lf 2072801) (lf 1044925280483213348) (lf 2072801) (lf 2072801)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 1044938479454978096) (lf 10134610055)) (node (lf 26940786663461) (lf 8264979098121896673304) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 130856044789768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 765690005736996878) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 1062977068025610344) (lf 81000834017453136398098436)) (node (lf 103915728511147) (lf 954868679756480540) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323595) (lf 130856045019172) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501035) (lf 1071986463619252244) (lf 8389501035) (lf 8389501035))) (node (node (lf 936845489248239752) (lf 13691805772) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11289920815357093109794) (lf 102265856147496) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 123709085556881) (lf 97865662087176) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 15570796648) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 8264979093723850162192) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 112163071557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272217) (lf 114358605185036) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 765703199876530214) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 792726996664057898) (lf 1138821)) (node (lf 87421577519247) (lf 864774695634042904) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356244511) (lf 7600923351756606799930) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 7231889365801174908940) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499207) (lf 3375445) (lf 1098976173398360114) (lf 110510650499207)) (node (lf 97318121824421) (lf 954849988058529820) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 950356288330924052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 127553281785876) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794823) (lf 864774695634100248) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707655931444491223180) (lf 6862945487022662680606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 950367285460631602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 114360350015526) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235091) (lf 954870336271843392) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 8560036922513145774088) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 134156257230956) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 936852087995236394) (lf 1409359877)) (node (lf 1351717) (lf 92369177608216) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8265069192104676802624) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 882782497342423052) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 114361826410552) (lf 7379454313395251101828)) (node (lf 1400875) (lf 927836086473162780) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1826872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 8560054943508725055508) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 138549404860444) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 102265185058846) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 127558315638888) (lf 1712209) (lf 1712209)) (node (lf 1657384043480219696) (lf 97868346441776) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 2080563219) (lf 918813493921284112) (lf 2080563219) (lf 2080563219)) (node (lf 35737953542185) (lf 9298077842039919706156) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777875) (lf 882808890184990728) (lf 1777875) (lf 1777875)) (node (lf 16980484317) (lf 846773497975144484) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 8707664940288851722288) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 9297969744653746339864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 14161084424) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556802128) (lf 91268994875406) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 1099005860212703288) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 13690830876) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 1004393987374891044) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 936830091722686484) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 11544059948) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766697) (lf 9298023791147809767454) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223433) (lf 6493884492663606050824) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 134152364916786) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122774184073) (lf 9297933711458680799248) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393267) (lf 8265006135112823734324) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288981) (lf 846758103201513484) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 855787294299766820) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 7231979457584931782704) (lf 13356032135)) (node (lf 31339370061863) (lf 7600923333064909127704) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 14966423564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1071953477867274254) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3473789) (lf 1071971073274806334) (lf 95117487743109)) (node (lf 95119232770189) (lf 927851479636181020) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 122606687027238) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501005) (lf 96768029491236) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 14228414548) (lf 10403094675) (lf 10403094675)) (node (lf 133602810945683) (lf 113260972589096) (lf 133602810945683) (lf 133602810945683)) (node (lf 1008921229322190992) (lf 107761266884616) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 114361960628286) (lf 2023655) (lf 2023655))) (node (node (lf 12550660251) (lf 7600923328666862616592) (lf 12550660251) (lf 12550660251)) (node (lf 106115557187765) (lf 138551351017536) (lf 106115557187765) (lf 106115557187765)) (node (lf 761931) (lf 134149814779916) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 7674638259462424887334) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 8707655929791062081578) (lf 1138823)) (node (lf 999903581552459926) (lf 954846689523630104) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 9298059835337991585850) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 792710503989641228) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3490133) (lf 1098981675117740082) (lf 84122371432581)) (node (lf 128104984289447) (lf 11274616860) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 1044951121959649300) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 6272631656766815633428) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 107213658325020) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288686631) (lf 94568603549726) (lf 3288686631) (lf 3288686631)) (node (lf 1504246261309030414) (lf 14161510456) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 131407344877774) (lf 134151559610406) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117110136316053) (lf 5829855753602429288464) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460787) (lf 113261241024556) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406036) (lf 7010528434717234380808) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088513050675347548) (lf 7674593222366639472676) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 1098981674580869162) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 9298167925027583557696) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 855787292689154060) (lf 16980386013) (lf 16980386013))) (node (node (lf 1006739467) (lf 3195235) (lf 134153036005432) (lf 1006739467)) (node (lf 102815948431499) (lf 12080021532) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443753096) (lf 14966833214) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 792714902036152340) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398543) (lf 10603487262) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288670225) (lf 113260301500446) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412361) (lf 15973736636) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 107763951239216) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 6346391609265000529936) (lf 10268893319) (lf 10268893319)) (node (lf 11511056563710483300376) (lf 109963242962996) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777815) (lf 130854501285896) (lf 1777815) (lf 1777815)) (node (lf 139104664395965) (lf 8707655926492527198244) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3350935) (lf 855780690384846896) (lf 1105927)) (node (lf 10847144904496058220550) (lf 112160387203096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747322053) (lf 1004399483054063624) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 12617629710) (lf 942183) (lf 942183))) (node (node (lf 15944059559941) (lf 3178869) (lf 130854635929662) (lf 15944059559941)) (node (lf 26941055082509) (lf 16912449564) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 1004400584444756004) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 936852086518841364) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 12080930868) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446778294416) (lf 8265060166213724373022) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858317001) (lf 6493893499862860808200) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443547861) (lf 13959299128) (lf 16443547861) (lf 16443547861))) (node (node (lf 118757524684948) (lf 102264245534736) (lf 118757524684948) (lf 118757524684948)) (node (lf 105015911276699) (lf 9298167918430513791028) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288921) (lf 91268860657676) (lf 6510288921) (lf 6510288921)) (node (lf 3285391) (lf 130854501515300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 9002866888664269963312) (lf 22541666230281)) (node (lf 57728185999399) (lf 7527172385566955733016) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512007) (lf 116011094343692) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 1044938477173276686) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774698310208405636) (lf 3383707) (lf 1099009163713740862) (lf 774698310208405636)) (node (lf 130303739125901) (lf 927853678659469340) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960662733) (lf 116011094638640) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824868412175078228012) (lf 104464611000356) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089970077883973778) (lf 7084387486198430908456) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1745107) (lf 15973023752) (lf 1745107) (lf 1745107)) (node (lf 2007257) (lf 127556503011396) (lf 2007257) (lf 2007257))) (node (node (lf 1279038238836817932) (lf 8265042144118633463824) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139100906021045) (lf 138551887888456) (lf 139100906021045) (lf 139100906021045)) (node (lf 614427) (lf 738667308461096972) (lf 614427) (lf 614427)) (node (lf 3375377) (lf 9002812839971183280166) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 9002812842170206535722) (lf 1204363)) (node (lf 303139) (lf 6346391613663047041048) (lf 303139) (lf 303139)) (node (lf 516127) (lf 7527172407557188288576) (lf 516127) (lf 516127)) (node (lf 6510321749) (lf 7674638245168773726220) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 3391835) (lf 9002893911361545863218) (lf 110511187370117)) (node (lf 128104447385737) (lf 927833887449874460) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 14161330214) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 846766899831537684) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955783) (lf 1597468) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288653839) (lf 7527046288075924013086) (lf 3288653839) (lf 3288653839)) (node (lf 131405666967751) (lf 127558314950712) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315726417) (lf 12617859114) (lf 7315726417) (lf 7315726417))) (node (node (lf 954862087250813074) (lf 8264825971336519286800) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996881045) (lf 7084387488397454164012) (lf 103915996881045) (lf 103915996881045)) (node (lf 974937) (lf 8560081958509419560968) (lf 974937) (lf 974937)) (node (lf 1711436585663037532) (lf 6567806592340562624548) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 8707746001783609655338) (lf 4630814725)) (node (lf 95119098552453) (lf 7822194189957278826520) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575601) (lf 9298077857433082495048) (lf 12953575601) (lf 12953575601)) (node (lf 1135030266232471756) (lf 1062952875548573708) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 10403029131) (lf 3211625) (lf 1062957271447273528) (lf 10403029131)) (node (lf 837764100167843978) (lf 918833285130780700) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772262603) (lf 14966980688) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 9002803822876323872788) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398537) (lf 878307491057238046) (lf 44533509398537) (lf 44533509398537)) (node (lf 401425) (lf 7084387480700872769566) (lf 401425) (lf 401425)) (node (lf 53331750412305) (lf 950373883738456132) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329300565) (lf 15973351472) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1253401) (lf 8264852992934283558928) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 123157382692916) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 846754804666581004) (lf 1827015) (lf 1827015)) (node (lf 210014909153342) (lf 8707664933691781955620) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 130853695324208) (lf 9597689991)) (node (lf 1035920284480454790) (lf 138548666662936) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 122608164077576) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 15973072910) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3252619) (lf 130855038582852) (lf 42334217805837)) (node (lf 11068532859376786292772) (lf 1135009369000722460) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947084) (lf 122608164306980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 1071971070456234004) (lf 16846250155) (lf 16846250155))) (node (node (lf 936828446616682632) (lf 12885450816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105564995911824) (lf 9298167906335885885470) (lf 105564995911824) (lf 105564995911824)) (node (lf 114912858284177) (lf 90169080578056) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664461493) (lf 16375513144) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269787) (lf 116557896908816) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 116560715481146) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777877) (lf 9395699724) (lf 1777877) (lf 1777877)) (node (lf 3350935) (lf 1071961175925178404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 1071984266475012144) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 9298113859841822457880) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 1062965519932293132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 91269397528596) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3539327) (lf 1071986467645784144) (lf 918828891447050372)) (node (lf 103915728511117) (lf 954876376337989660) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 950373882396278832) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 129753378816036) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801122323) (lf 16913031292) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638579237) (lf 7527172394363048755240) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 738665109437841416) (lf 1744981) (lf 1744981)) (node (lf 1024123) (lf 127557308317776) (lf 1024123) (lf 1024123))) (node (node (lf 10478164980977407000588) (lf 8265096187314162008080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100905971885) (lf 138552156323916) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810643) (lf 9002749775282748817420) (lf 1810643) (lf 1810643)) (node (lf 3178773) (lf 1062940778772758566) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3408153) (lf 8560226090190170095654) (lf 155655)) (node (lf 1288063580369010702) (lf 810731499300290584) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1135012671898681516) (lf 138552693194836) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827019) (lf 765688906225369100) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869320014209028) (lf 3457359) (lf 882803388063350834) (lf 79791760605869320014209028)) (node (lf 57728186064937) (lf 864777994168942620) (lf 57728186064937) (lf 57728186064937)) (node (lf 57730333745221) (lf 14966489108) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 12617678868) (lf 7852564549) (lf 7852564549))) (node (node (lf 2080514063) (lf 10200834072) (lf 2080514063) (lf 2080514063)) (node (lf 130303739076749) (lf 1135030259721961500) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1098994319367241776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598572) (lf 97867675353126) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801187861) (lf 918841539252813888) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 98967589650476) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 747672308692598792) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980599027) (lf 15973810280) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 1098971775351849002) (lf 7158066364012550996100)) (node (lf 1368227) (lf 7822131139562495524888) (lf 1368227) (lf 1368227)) (node (lf 105565935583390) (lf 8265060184905422045248) (lf 105565935583390) (lf 105565935583390)) (node (lf 8389369941) (lf 8707664920497642422284) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261243017) (lf 3408225) (lf 9003074055346641010738) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 11543085084) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 14161428530) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 6567806583544469602324) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394254614662) (lf 116561319460892) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228177935) (lf 7084360459103108497438) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297806) (lf 116012436914256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 202317388120112) (lf 129753781469226) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 1677910035) (lf 9663905808) (lf 1677910035) (lf 1677910035)) (node (lf 1098981675319574692) (lf 9298059827641410191404) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 581655) (lf 1044909887320424456) (lf 581655) (lf 581655)) (node (lf 16980549869) (lf 9002776810074652622884) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 801737494453698608) (lf 10000375941)) (node (lf 125906229502117) (lf 7527082313574408159256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 9298167936022699835476) (lf 1630403) (lf 1630403)) (node (lf 1585320401323098192) (lf 9003074034455920082956) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 13624270987) (lf 3285391) (lf 1098992666072973368) (lf 13624270987)) (node (lf 1417261) (lf 12482723868) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 1949919) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 9002812830075578630164) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724190736521) (lf 11275624488) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477609) (lf 7600923336363444011038) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 1099008065611399276) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101521842143284) (lf 114361155321906) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10330573028832560988180) (lf 7379472327789397770256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001528627387) (lf 7527136372163099492404) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023575) (lf 6493920523659648335884) (lf 2023575) (lf 2023575)) (node (lf 2072769) (lf 1062939679261130788) (lf 2072769) (lf 2072769)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1062952877964492848) (lf 11208351879)) (node (lf 31338833174565) (lf 9297996766251510611992) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 1098994316682887176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 846770197963816974) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3391869) (lf 130857454501992) (lf 95117487743115)) (node (lf 97318390292621) (lf 1008911876090232860) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1098994318561935396) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742797) (lf 9003074038853966594068) (lf 7315742797) (lf 7315742797))) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (node (lf 11289920812058490978322) (lf 105564391079976) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085524113) (lf 9127264264) (lf 123709085524113) (lf 123709085524113)) (node (lf 974963) (lf 15839232108) (lf 974963) (lf 974963))) (node (node (lf 3959676955) (lf 9297996761853464100880) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150619963546) (lf 113262583201856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777865) (lf 127552744914956) (lf 1777865) (lf 1777865)) (node (lf 3293449) (lf 846770199574429734) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 846773498377797674) (lf 1204357)) (node (lf 105014032031887) (lf 900803493189877784) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592315) (lf 7822284280641524072506) (lf 4362592315) (lf 4362592315)) (node (lf 2056403) (lf 8707628891700623392780) (lf 2056403) (lf 2056403))) (node (node (lf 92919001325703) (lf 3391829) (lf 936852088532107314) (lf 92919001325703)) (node (lf 92919941079177) (lf 1008893184392282140) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 116008409301012) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 129752305074196) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301854223) (lf 864774695835664408) (lf 5301854223) (lf 5301854223)) (node (lf 8707709976289488486540) (lf 7822176178857304195102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1504246261309063238) (lf 1062965522482430002) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 1135037413527748780) (lf 127554489745446) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136283283) (lf 1008913531800387648) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 102266124582956) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 6494019600652427411464) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 6494001601647080685604) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1044938479052324906) (lf 2483101701)) (node (lf 29140078370853) (lf 6862945483724127797272) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047669808) (lf 9298086860234290741312) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 1044912086343680012) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 127555966140472) (lf 7379454317793297612932)) (node (lf 3959791659) (lf 954857684640038940) (lf 3959791659) (lf 3959791659)) (node (lf 8560226109437932765320) (lf 1728700) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 8707628896098669903892) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 138551552344092) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477613) (lf 105563719991326) (lf 4362477613) (lf 4362477613)) (node (lf 44535523156041) (lf 129754989428819) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 11811618864) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563207) (lf 927820693310242832) (lf 2080563207) (lf 2080563207)) (node (lf 35737953542169) (lf 9298086849239174463532) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827033) (lf 936852085713534984) (lf 1827033) (lf 1827033)) (node (lf 16980484285) (lf 7010555471708161441828) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 1071954579660619824) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 102264782405656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 950349690455752712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556769360) (lf 93468018163726) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1155085) (lf 3457393) (lf 130857722282040) (lf 1155085)) (node (lf 24741897609229) (lf 13825064988) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 950356289404665892) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1062930883168108564) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 13087637548) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318390276241) (lf 7527172388865490616350) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750363153) (lf 630578718380752904) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549861) (lf 1540152) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307280490633) (lf 98965710602256) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916399583387) (lf 9298023803242437673012) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 8707529812508821061644) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 936852087592583204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 7674701315354766327856) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 7822284261949826400280) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 950349690724188172) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 103363622928398) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 3506557) (lf 9002947961154144174142) (lf 112709673787525)) (node (lf 130303739125925) (lf 954873077803057180) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301381) (lf 122608164356138) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389500973) (lf 97867541135396) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 14227767363) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 116559507521576) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322158224) (lf 114358336749576) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 129755123646526) (lf 2023669) (lf 2023669))) (node (node (lf 12550627475) (lf 8265006115321614434320) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187757) (lf 112163608428616) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007709) (lf 6272631652368769122316) (lf 1007709) (lf 1007709)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 9002803834970951778346) (lf 1204359)) (node (lf 999903581552459918) (lf 1008889885857382424) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341791) (lf 9298077849736501100602) (lf 4228341791) (lf 4228341791)) (node (lf 2056347) (lf 846773496364531724) (lf 2056347) (lf 2056347))) (node (node (lf 92918464454789) (lf 3539285) (lf 7674701316454277955634) (lf 92918464454789)) (node (lf 128104447402121) (lf 837761893560287260) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 1062965520469164052) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 6493992585651732906004) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431687) (lf 286748) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228259883) (lf 6862963501421172195358) (lf 4228259883) (lf 4228259883)) (node (lf 1504245711217672206) (lf 116011630624824) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16040935630) (lf 96768432144426) (lf 16040935630) (lf 16040935630))) (node (node (lf 117110136283269) (lf 83572547584016) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 116559775957036) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 792708304966385672) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065756268) (lf 8560036937906308562980) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 1071961176327831594) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 7084324427007554584600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926222979120) (lf 7600977402648716738632) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 882808890453426188) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885787659) (lf 3260771) (lf 1044939574134423608) (lf 2885787659)) (node (lf 129205167038635) (lf 837768490630152220) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 14161576004) (lf 1663051) (lf 1663051)) (node (lf 7047274537) (lf 846773496901402644) (lf 7047274537) (lf 7047274537))) (node (node (lf 26939175837705) (lf 10940039198) (lf 26939175837705) (lf 26939175837705)) (node (lf 401449) (lf 116558836432926) (lf 401449) (lf 401449)) (node (lf 5436465225) (lf 134154580099188) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 114361021104176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 86871082516496) (lf 10671546515) (lf 10671546515)) (node (lf 1405158271937314856) (lf 112162266251316) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1728711) (lf 1071961174046130184) (lf 1728711) (lf 1728711)) (node (lf 139104127525053) (lf 9002803831672416895012) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 936845484885475376) (lf 1006706695)) (node (lf 127004935774343) (lf 113259898847256) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907840344261) (lf 116007603994632) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 104463134605326) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3277173) (lf 1098982775300456510) (lf 24740957921293)) (node (lf 59926672416805) (lf 864793387331960860) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 116009483042852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 1062952876085444628) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559501) (lf 13087752250) (lf 114910844559501) (lf 114910844559501)) (node (lf 105564995944616) (lf 9298077834343338311710) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709085573325) (lf 81372987424776) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443547829) (lf 15570108472) (lf 16443547829) (lf 16443547829))) (node (node (lf 972861642219094152) (lf 105562780467216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001528610995) (lf 105565599039546) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973286937) (lf 93467883945996) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 1098981674178215972) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3490121) (lf 8707746005082144538672) (lf 40133852274697)) (node (lf 57727112241161) (lf 8265042148516679974936) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843527) (lf 122608164110348) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 130854501335054) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3408255) (lf 8707800059272789360708) (lf 918813498284261508)) (node (lf 103915728511141) (lf 954875276826345500) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 122608164405296) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 107763145932836) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 16912449571) (lf 1220629) (lf 1220629)) (node (lf 8929061900174174208146) (lf 8264979106917989695528) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728707) (lf 134149546344456) (lf 1728707) (lf 1728707)) (node (lf 1908953) (lf 129755526299716) (lf 1908953) (lf 1908953))) (node (node (lf 10478164980977407000588) (lf 7600977371862391160848) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100906021037) (lf 113263388508236) (lf 139100906021037) (lf 139100906021037)) (node (lf 1007643) (lf 846766899294666764) (lf 1007643) (lf 1007643)) (node (lf 3457297) (lf 103365233541158) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 103365501976618) (lf 1335435)) (node (lf 319523) (lf 6641539518842936737816) (lf 319523) (lf 319523)) (node (lf 106115691405471) (lf 7600959383852160712768) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 8707655913298387664908) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111941) (lf 3490139) (lf 9002947954557074407474) (lf 110512261111941)) (node (lf 128104984289417) (lf 954855485616750620) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 14161362986) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 9002749779680795328532) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 107215269134364) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259855) (lf 7600833264370896437278) (lf 4228259855) (lf 4228259855)) (node (lf 131405666967695) (lf 129756532932664) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315726385) (lf 104465013653546) (lf 7315726385) (lf 7315726385))) (node (node (lf 7822230218758660702340) (lf 9297843639466133225488) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 7379562415175108132908) (lf 134702859460773) (lf 134702859460773)) (node (lf 729111) (lf 1071953477464621064) (lf 729111) (lf 729111)) (node (lf 16980599029) (lf 765702100364902436) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 8707908131370195288106) (lf 9463472261)) (node (lf 125905692598437) (lf 8264916047727113371672) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559217) (lf 7822347338732888768584) (lf 12953559217) (lf 12953559217)) (node (lf 1843423) (lf 130854501318668) (lf 1843423) (lf 1843423))) (node (node (lf 11476770955) (lf 3309929) (lf 1098986069003108408) (lf 11476770955)) (node (lf 1053944578930204834) (lf 927840484519739420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13758980235) (lf 15570985064) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 801722101290909716) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389073414974177288) (lf 918841536971112478) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288703017) (lf 8264979101420431556638) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 1062965523690389572) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 134152230699056) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301653) (lf 92368640737296) (lf 31337759301653) (lf 31337759301653)) (node (lf 11585104751532957909018) (lf 138550545711156) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023647) (lf 7674485122781442850828) (lf 2023647) (lf 2023647)) (node (lf 25636585534) (lf 9002812838871671652388) (lf 25636585534) (lf 25636585534)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 1098975073886732336) (lf 10134560903)) (node (lf 1035920284480454790) (lf 7084387477402337886232) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377247941) (lf 950373879711924232) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 134149948997646) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 1044949475376562256) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 900825483422728220) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939107644646129676) (lf 950373881590972452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15772246187) (lf 9002947938064399990804) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638247921714299016) (lf 13087801408) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 864788446778294416) (lf 94569274638376) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573265) (lf 91268592222216) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104664330421) (lf 12752224318) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080612379) (lf 123154966773776) (lf 2080612379) (lf 2080612379)) (node (lf 138001260109995) (lf 123157785346106) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 12617613324) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 7674728330355460833316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 9003056039848619868208) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 9298167903037351002136) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 1098994316951322636) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 93468420816916) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891648401540) (lf 9663963152) (lf 1071986469256396904) (lf 918828891648401540)) (node (lf 130304812916909) (lf 1008919572671741980) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 1044951123838697520) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 15973253156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004497941) (lf 878307492936286266) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 7822320299542938452008) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 846766899026231304) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 129756331606096) (lf 8389615675) (lf 8389615675))) (node (node (lf 1279072873654419468) (lf 9298113855443775946768) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 864795044787683500) (lf 116562057658446) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1810635) (lf 747674507715854348) (lf 1810635) (lf 1810635)) (node (lf 3277077) (lf 130853024235558) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 8707800042780114944038) (lf 77978150488493595035746308)) (node (lf 1288063580368977934) (lf 10200776728) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 846770197829599244) (lf 2056415) (lf 2056415))) (node (node (lf 84122371432583) (lf 3490127) (lf 1044932977064607794) (lf 84122371432583)) (node (lf 57727649128457) (lf 918821190502694940) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 950349691261059092) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 107762072190996) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789811215) (lf 10939990040) (lf 43432789811215) (lf 43432789811215)) (node (lf 6936768500368374268044) (lf 6641584558137745408030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 116010422566962) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 11140530214) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840614172431630340) (lf 927847087293972544) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 7527082324569524437036) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 846767998537875464) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980599019) (lf 134155988795496) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3309861) (lf 855787294702420010) (lf 1089541)) (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 12886466718) (lf 9298077853035035983936) (lf 12886466718) (lf 12886466718)) (node (lf 6241820701) (lf 9002812825677532119052) (lf 6241820701) (lf 6241820701))) (node (node (lf 6198790635083801870468) (lf 3440993) (lf 1099009162908434482) (lf 6198790635083801870468)) (node (lf 1044931881915957384) (lf 900814488306286620) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 14966734898) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 765693304271880212) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 123156241842204) (lf 1187857) (lf 1187857)) (node (lf 1360121175547920398) (lf 8264952079822667284510) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 8781650092566125265038) (lf 122609506680912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 202317387923504) (lf 15973302314) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 2080579607) (lf 837748699420655632) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319574676) (lf 7600977387255553949740) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 974871) (lf 1062924286098341896) (lf 974871) (lf 974871)) (node (lf 16980549853) (lf 6567833613938326896676) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 846774598292095024) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 7822230218754297856024) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 950340894362599432) (lf 1663171) (lf 1663171)) (node (lf 1585320401323098192) (lf 81373390077966) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476885643) (lf 3375473) (lf 1062977062656868408) (lf 11476885643)) (node (lf 26941055131685) (lf 12885426204) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 16376291444) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 103364025581588) (lf 15638012073) (lf 15638012073))) (node (node (lf 97316511015053) (lf 954855490918711336) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288670225) (lf 7822284265248361283614) (lf 3288670225) (lf 3288670225)) (node (lf 53331750395921) (lf 5239505895649074839560) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549875) (lf 127555295051826) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573028832560988168) (lf 7527046280379342618640) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399648939) (lf 7600923348458071916596) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002143725928598) (lf 6567707499954620760076) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1843393) (lf 130852890017828) (lf 1843393) (lf 1843393)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 130854501613616) (lf 13355835527)) (node (lf 22542605918217) (lf 7379562404179991855128) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 950340894631034892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 7010555459613533536270) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3416479) (lf 130857722937452) (lf 112709673787531)) (node (lf 130304007577771) (lf 1135012667535654940) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 1099000915631702052) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501029) (lf 91270471270436) (lf 8389501029) (lf 8389501029))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 102816485367955) (lf 109962437656616) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229322191048) (lf 12617580552) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974951) (lf 1949884) (lf 974951) (lf 974951))) (node (node (lf 10671579283) (lf 7379562399781945344016) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 116561118134336) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 129751768203276) (lf 14564270233) (lf 14564270233)) (node (lf 3326217) (lf 792724797640802342) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 7010555475006696325162) (lf 1335429)) (node (lf 105014031999119) (lf 918817891967795224) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 8265006138411358617658) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 9002776796880513089548) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3424597) (lf 1044938479589195826) (lf 110511187370119)) (node (lf 128104447402149) (lf 1134993975837704220) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 116011094409236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 15973122068) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 878307490654584856) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 8264898036627138740254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322785372643846045710) (lf 1098994319501459506) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 131407344877774) (lf 129753513033766) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 99516071190661) (lf 918844286085726280) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996995749) (lf 105564659515436) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 765686707202113544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135045111048913082) (lf 747687701855387684) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 1062952877561839658) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 7379454317788934766616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028280) (lf 8265096213702441074752) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 1062926485121597452) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793767399558) (lf 3539297) (lf 129754989428792) (lf 7379454317793767399558)) (node (lf 3020251147) (lf 1008900880973791260) (lf 3020251147) (lf 3020251147)) (node (lf 8560262138234951729288) (lf 1827004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 9002776801278559600660) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 774708756708950046) (lf 26939175854089) (lf 26939175854089)) (node (lf 401453) (lf 109961766567966) (lf 401453) (lf 401453)) (node (lf 53331750412365) (lf 129756533588076) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846332147) (lf 12617908272) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 1008885487810871312) (lf 10268893331) (lf 10268893331)) (node (lf 31339638497305) (lf 102266661453876) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777863) (lf 1044938476770623496) (lf 1777863) (lf 1777863)) (node (lf 16980353213) (lf 7674638258362913259556) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 9002812845468741419056) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 105563317338136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 1004392885984198664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 96766553096206) (lf 15101305041) (lf 15101305041))) (node (node (lf 15944059559947) (lf 3482023) (lf 1099008059235991608) (lf 15944059559947)) (node (lf 59926403964965) (lf 14227767324) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1004399484933111844) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 1098959680723943444) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559503) (lf 900814494413422636) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766673) (lf 8265042151815214858270) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436416017) (lf 846753704886501384) (lf 5436416017) (lf 5436416017)) (node (lf 16980549845) (lf 12751192120) (lf 16980549845) (lf 16980549845))) (node (node (lf 84122707067016) (lf 6862999522521609830416) (lf 84122707067016) (lf 84122707067016)) (node (lf 138001394393259) (lf 9298077846437966217268) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385241) (lf 9002677717688710758412) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 1044938478649671716) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3375433) (lf 8560145030894435418160) (lf 1122313)) (node (lf 57727649128487) (lf 8265006119719660945432) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 1004392886252634124) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 1062927584633225230) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3539325) (lf 9003056047545201262654) (lf 112711552868493)) (node (lf 103915460059277) (lf 1008916274136809500) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 116010288349232) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 11006312484) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 14228676692) (lf 12013723795) (lf 12013723795)) (node (lf 837768498751226002) (lf 123156577386536) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008921229187940496) (lf 127552476479496) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023657) (lf 15973466174) (lf 2023657) (lf 2023657))) (node (node (lf 12550627467) (lf 9298023783451228373008) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 116561655005256) (lf 139101174472891) (lf 139101174472891)) (node (lf 761883) (lf 6493992581253686394892) (lf 761883) (lf 761883)) (node (lf 3293453) (lf 1071953479477887014) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 801734195918815274) (lf 1335431)) (node (lf 999903581552427150) (lf 1134990677302804504) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516155) (lf 9298113878533520130106) (lf 516155) (lf 516155)) (node (lf 9224371956932425629850) (lf 7010555458514021908492) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499205) (lf 3359063) (lf 8707718984583891894322) (lf 110510650499205)) (node (lf 97318121808009) (lf 900812289282998300) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 14161313828) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 6567779561946705330196) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 1335324) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288686607) (lf 7084324430306089467934) (lf 3288686607) (lf 3288686607)) (node (lf 114912858300615) (lf 116012436029496) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040902862) (lf 97867943788586) (lf 16040902862) (lf 16040902862))) (node (node (lf 810731505810817156) (lf 7084234350616960499728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573477) (lf 123156845821996) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 846773496096096264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436586065756252) (lf 9002758795676143108132) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 7674728333653995716650) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 7379472332187444281368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 7822338331533634011208) (lf 106115691421873) (lf 106115691421873)) (node (lf 16980353237) (lf 936852085981970444) (lf 16980353237) (lf 16980353237))) (node (node (lf 2885804043) (lf 3309923) (lf 1062953972912341048) (lf 2885804043)) (node (lf 129204227498123) (lf 864790088797028380) (lf 129204227498123) (lf 129204227498123)) (node (lf 5302231115) (lf 14966882372) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 8707655917696434176020) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 123155906297886) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 1004417078864248894) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 127555160834096) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 6862900443329807499280) (lf 10671546503) (lf 10671546503)) (node (lf 1405154423310975000) (lf 113261777895476) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2023635) (lf 78074720927756) (lf 2023635) (lf 2023635)) (node (lf 9335178535360133824700) (lf 801730897383931940) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 1044931877552980016) (lf 2617319431)) (node (lf 92370185240710) (lf 116558433779736) (lf 92370185240710) (lf 92370185240710)) (node (lf 112713432342661) (lf 122604673761288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 114358739402766) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3309941) (lf 936856487249707076) (lf 42333143965709)) (node (lf 59926672416781) (lf 954865381221548060) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 122606552809508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1098981673104474132) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559497) (lf 12885426211) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318323159184) (lf 9298086841542593069086) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858316945) (lf 666607515399782408) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443416757) (lf 15838576696) (lf 16443416757) (lf 16443416757))) (node (node (lf 118757524684936) (lf 109960827043856) (lf 118757524684936) (lf 118757524684936)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 96766418878476) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 7674701308757696561188) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 3375437) (lf 8560226095687728234544) (lf 40134926016521)) (node (lf 31339370061861) (lf 7822347312344609701912) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893165191) (lf 950367282910494732) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 1071961174448783374) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 8707908152260916215888) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1008918473160097820) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 950363986791481392) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 114360215797796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15944596496403) (lf 16912769148) (lf 15944596496403) (lf 15944596496403)) (node (lf 1089973376418857106) (lf 7600923341861002149928) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990867) (lf 6125057697579801018376) (lf 1990867) (lf 1990867)) (node (lf 135256306680024) (lf 15973515332) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1279072873654468628) (lf 8265060158517142978576) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115557138605) (lf 116561923440716) (lf 106115557138605) (lf 106115557138605)) (node (lf 12765696388744587329562) (lf 7010501415318493364236) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3490065) (lf 936839987327336486) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597579) (lf 3522847) (lf 882798990016839722) (lf 1597579)) (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 105565935583390) (lf 7822320312737077985344) (lf 105565935583390) (lf 105565935583390)) (node (lf 8389402717) (lf 9002803818478277361676) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001391241) (lf 3539291) (lf 1071984266609229874) (lf 92919001391241)) (node (lf 792726454291169416) (lf 1008898681950502940) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912455598217) (lf 14966669354) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 6567788569145960087572) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 927820697673220230) (lf 112161125400604) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228210727) (lf 9297933719155262193694) (lf 4228210727) (lf 4228210727)) (node (lf 113813078204559) (lf 134154579509304) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315529777) (lf 107763548586026) (lf 7315529777) (lf 7315529777))) (node (node (lf 954862087049461892) (lf 711647907975233552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859460757) (lf 8265006130714777223212) (lf 134702859460757) (lf 134702859460757)) (node (lf 680007) (lf 846774595607740424) (lf 680007) (lf 680007)) (node (lf 16980599021) (lf 846770199440212004) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 9003056036550084984874) (lf 10000343173)) (node (lf 99517145063557) (lf 98966247473176) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624304816) (lf 8265069196502723313736) (lf 106115624304816) (lf 106115624304816)) (node (lf 1827023) (lf 1098981672567603212) (lf 1827023) (lf 1827023))) (node (node (lf 13624254603) (lf 3178861) (lf 1044949469739221048) (lf 13624254603)) (node (lf 1053936882281627786) (lf 954862082686615580) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 15839420524) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 846774596413046804) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035389090457605750796) (lf 954870333990141982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 9297996769550045495326) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 1062965524495695952) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936101522781798452) (lf 11945836594) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31337759285257) (lf 94567664025616) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957843482) (lf 7084387492795500675124) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826967) (lf 81373255860236) (lf 1826967) (lf 1826967)) (node (lf 25636552766) (lf 103365099323428) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 882808892869345328) (lf 11208302727)) (node (lf 126455045701766) (lf 7379535382582227583000) (lf 126455045701766) (lf 126455045701766)) (node (lf 117111747289221) (lf 1044951121154342920) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 846766899428884494) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 1062963873886077008) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 918839882200645660) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114897932) (lf 1044957720103157796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1071984264595963924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936845489248256140) (lf 13422362659) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 98967321215016) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 93467615510536) (lf 123709085556937) (lf 123709085556937)) (node (lf 134705544077493) (lf 13154877508) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1946378259) (lf 138548129792016) (lf 1946378259) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 138550948364346) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 104463000387596) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 8560172045895129923620) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 1071986465498300464) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 774706000279355420) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 14161133582) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 96766955749396) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 1135020364117164060) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 1044957720908464176) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 134151425392676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190542357) (lf 1008913531397734458) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 8265042157312772997160) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 8560027915313891016712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007731) (lf 15973613648) (lf 1007731) (lf 1007731))) (node (node (lf 1302559) (lf 9298167898639304491024) (lf 1302559) (lf 1302559)) (node (lf 1135012671898730676) (lf 123159127523406) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 2056413) (lf 846767998806310924) (lf 2056413) (lf 2056413)) (node (lf 3293461) (lf 1098969576328593446) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 1106053) (lf 3375389) (lf 6567833617236861780010) (lf 1106053)) (node (lf 10551816850382935736334) (lf 837753097467166744) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592315) (lf 7527136375461634375738) (lf 4362592315) (lf 4362592315)) (node (lf 1826971) (lf 7010528436916257636364) (lf 1826971) (lf 1826971))) (node (node (lf 92918464454791) (lf 3539279) (lf 1062947375842525234) (lf 92918464454791)) (node (lf 57728185999369) (lf 927828389891653660) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 950350790772703252) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 114359142055956) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301739535) (lf 13087473688) (lf 5301739535) (lf 5301739535)) (node (lf 8707709976289488486564) (lf 92369580261406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 116011094655026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930401964) (lf 12617826342) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190675) (lf 954868685058244672) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 7822230229749414133804) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 7010510420318724866056) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598971) (lf 15973843052) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 872488965) (lf 3326245) (lf 882808892466692138) (lf 872488965)) (node (lf 1466531) (lf 6641584554839210524696) (lf 1466531) (lf 1466531)) (node (lf 12819316894) (lf 7822347334334842257472) (lf 12819316894) (lf 12819316894)) (node (lf 8389369933) (lf 103363488710668) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379382255801213173892) (lf 3473761) (lf 107764756545592) (lf 7379382255801213173892)) (node (lf 1044931881915941000) (lf 918828887084204060) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262142083443769540) (lf 1728568) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 846770198366470164) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 123158389325852) (lf 9346855575561) (lf 9346855575561)) (node (lf 1360121175547887630) (lf 9297969747952281223198) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 8781650092016033906830) (lf 127557510332520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 202317119488048) (lf 134151828045866) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1677910023) (lf 864770297587531792) (lf 1677910023) (lf 1677910023)) (node (lf 1098981675319459988) (lf 8265060173910305767468) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12618104419557378146326) (lf 1098953083654176776) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16980549821) (lf 792723698129174564) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 7010564485504485965872) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 8264952076524132401176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 9127485448) (lf 1613893) (lf 1613893)) (node (lf 193520556802136) (lf 90169483231246) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 13624500363) (lf 3408241) (lf 130857453813816) (lf 13624500363)) (node (lf 26941055131661) (lf 13422362652) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 16376389748) (lf 44535388921869) (lf 44535388921869)) (node (lf 1049465172316979368) (lf 882786895388934164) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697059469) (lf 1008898686447255592) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477585) (lf 8265006123018195828766) (lf 4362477585) (lf 4362477585)) (node (lf 5436448785) (lf 76974940848136) (lf 5436448785) (lf 5436448785)) (node (lf 16443662549) (lf 129754318340146) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560971784) (lf 7600833256674315042832) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 103916399648923) (lf 7822284277342989189172) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 666609714423037964) (lf 1777753) (lf 1777753)) (node (lf 16913268928) (lf 1098968476816965668) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 1098981674983522352) (lf 11208417415)) (node (lf 57727112241189) (lf 7527136356769936703512) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 14161117196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 7674638246268285353998) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3441021) (lf 8707800055974254477374) (lf 112711552835723)) (node (lf 103915460059301) (lf 918844280247222300) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1004399485067329574) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 93469494558756) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 112161460944936) (lf 133603213615283) (lf 133603213615283)) (node (lf 941365585509941392) (lf 104462731952136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023667) (lf 16376103028) (lf 2023667) (lf 2023667))) (node (node (lf 10671579275) (lf 7527136352371890192400) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 123158187999296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777817) (lf 15973056524) (lf 1777817) (lf 1777817)) (node (lf 3178765) (lf 7010555472807673069606) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7231916403891613597738) (lf 1597573)) (node (lf 999886538786652302) (lf 927825091356753944) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 532543) (lf 9298023806540972556346) (lf 532543) (lf 532543)) (node (lf 2056395) (lf 6567833600744187363340) (lf 2056395) (lf 2056395))) (node (node (lf 110512261111943) (lf 3473749) (lf 130854501630002) (lf 110512261111943)) (node (lf 97318121824393) (lf 810740295393411100) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 950367283447365652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 134150351650836) (lf 15638241445) (lf 15638241445))) (node (node (lf 113809185431691) (lf 92369915805724) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709976289488437388) (lf 6641602572536254922782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504246261309063182) (lf 1099000916571226162) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 16040935654) (lf 15973269542) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108257235077) (lf 684626310076760080) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996995733) (lf 112161729380396) (lf 103915996995733) (lf 103915996995733)) (node (lf 8117540287063797563540) (lf 846770197561163784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072701) (lf 846768000416923684) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 130854501564458) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 9297915701458217795608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223028272) (lf 9298113881832055013440) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 1098955282677432332) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454317793767399556) (lf 3162467) (lf 15973449784) (lf 7379454317793767399556)) (node (lf 90068884532266470469812234) (lf 1135001672419213340) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 14161526846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 6567833605142233874452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898505) (lf 878296495940796446) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477609) (lf 112160789856286) (lf 4362477609) (lf 4362477609)) (node (lf 5436465229) (lf 15973638332) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 104465416306736) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 1134986279256293392) (lf 10671562903) (lf 10671562903)) (node (lf 35737953443865) (lf 105565196386356) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 1062952875280138248) (lf 2023641) (lf 2023641)) (node (lf 139104664527037) (lf 8560081973902582349860) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 103365904629808) (lf 7231862348606289805445)) (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 950350789967396872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 9529917454) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42332338626571) (lf 3506545) (lf 882809993186279486) (lf 42332338626571)) (node (lf 59926403964941) (lf 15033171996) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 950357388916310052) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 855787293226024980) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 900827139401121836) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751733905) (lf 9298059819944828796958) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223377) (lf 78074452492296) (lf 6510223377) (lf 6510223377)) (node (lf 16980549813) (lf 13153894456) (lf 16980549813) (lf 16980549813))) (node (node (lf 972861642219094152) (lf 7084360451406527102992) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276715) (lf 8265096207105371308084) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 90169349013516) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 1062952877159186468) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666164741) (lf 3408201) (lf 1071961176730484784) (lf 22541666164741)) (node (lf 31338833174537) (lf 9298023787849274884120) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503794375) (lf 116007872430092) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 882808890587643918) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3359103) (lf 9003074061943710777406) (lf 112711552835717)) (node (lf 130304812884139) (lf 1135017065582231580) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724033677) (lf 122607358115888) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 12617809956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376486105250) (lf 138549740404776) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 696403) (lf 129751499767816) (lf 696403) (lf 696403)) (node (lf 2007273) (lf 114362363281476) (lf 2007273) (lf 2007273))) (node (node (lf 837756402512576650) (lf 7527172381168909221904) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399665325) (lf 123158724870216) (lf 103916399665325) (lf 103916399665325)) (node (lf 1007691) (lf 6567779557548658819084) (lf 1007691) (lf 1007691)) (node (lf 3326221) (lf 801731996895559718) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 8707664936990316838954) (lf 1597575)) (node (lf 8191210140077751713934) (lf 6198817661073102192664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 9298167921729048674362) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 7231916387398939181068) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325701) (lf 3359067) (lf 1071961176864702514) (lf 92919001325701)) (node (lf 128104984289445) (lf 918826688060915740) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 14966620196) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 738671706507608084) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124955787) (lf 548892) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228259879) (lf 7379472335485979164702) (lf 4228259879) (lf 4228259879)) (node (lf 114912858300559) (lf 127557509644344) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407344877774) (lf 11408965674) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 954846693886673028) (lf 7526956208386795044880) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573461) (lf 138550008840236) (lf 134702322573461) (lf 134702322573461)) (node (lf 729159) (lf 7010555456314998652936) (lf 729159) (lf 729159)) (node (lf 1711436586065690716) (lf 6494019616045590200356) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 8560172049193664806954) (lf 4630683653)) (node (lf 99517413531813) (lf 7527046284777389129752) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575613) (lf 8265060189303468556360) (lf 12953575613) (lf 12953575613)) (node (lf 16980353229) (lf 1044938477039058956) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3178857) (lf 130854634897464) (lf 9597722763)) (node (lf 129205167022219) (lf 900818886352863260) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893214411) (lf 14161674320) (lf 13893214411) (lf 13893214411)) (node (lf 13282128667113555558440) (lf 1071953478269927444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398541) (lf 837756396002107422) (lf 44533509398541) (lf 44533509398541)) (node (lf 532529) (lf 138549069316126) (lf 532529) (lf 532529)) (node (lf 6510223439) (lf 130856850538558) (lf 6510223439) (lf 6510223439)) (node (lf 68727329415253) (lf 129754184122416) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 711652314142883974) (lf 7084261372214724771856) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1531963) (lf 116560312827956) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 6493893502061884063756) (lf 1728663) (lf 1728663)) (node (lf 25636585590) (lf 846774597486788644) (lf 25636585590) (lf 25636585590)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 1062946276330897456) (lf 2617368583)) (node (lf 126455112851618) (lf 123155503644696) (lf 126455112851618) (lf 126455112851618)) (node (lf 125908377215173) (lf 116011094310920) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 129751902421006) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3342709) (lf 1044942878306795588) (lf 42334217707533)) (node (lf 59926403915789) (lf 1008908577555300380) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 116011094540324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 9002893894868871446548) (lf 16040943787) (lf 16040943787))) (node (node (lf 792713258540826760) (lf 12886237248) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105564995944592) (lf 8265096195010743402526) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573321) (lf 9002677715489687502856) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104664461525) (lf 1949752) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118757524668552) (lf 112159850332176) (lf 118757524668552) (lf 118757524668552)) (node (lf 138001528610987) (lf 112162668904506) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 97865930522636) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 8560145024297365651492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926082057) (lf 3391821) (lf 1071971072335282224) (lf 40134926082057)) (node (lf 26940786647049) (lf 8265096191712208519192) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777927) (lf 950373879980359692) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 90169885884436) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401546) (lf 3506559) (lf 1071984268622495824) (lf 918828891648401546)) (node (lf 130304007577765) (lf 1135019264605519900) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 950367285326413872) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 127554355527716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509587) (lf 16912449603) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 8265006128515753967656) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 6493992579054663139336) (lf 1728659) (lf 1728659)) (node (lf 2056315) (lf 134153572876356) (lf 2056315) (lf 2056315))) (node (node (lf 1279072873654468620) (lf 8265069165716397735952) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 139101174472885) (lf 123158993305676) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827037) (lf 8707601870102859120652) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 1044926379994841126) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1044928579018096682) (lf 1335443)) (node (lf 417827) (lf 6862900447727854010392) (lf 417827) (lf 417827)) (node (lf 12886466746) (lf 8265042170506912530496) (lf 12886466746) (lf 12886466746)) (node (lf 6510321693) (lf 801717703244398604) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187435657) (lf 3318163) (lf 9003056040948131495986) (lf 110511187435657)) (node (lf 1044931881915957412) (lf 1134999473395925020) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668906181) (lf 14161412144) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 747678905762365460) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394321764490) (lf 112163272884252) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2886000655) (lf 98966650126366) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125297862) (lf 116011631607876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7047094321) (lf 114360618450986) (lf 7047094321) (lf 7047094321))) (node (node (lf 954862087250813060) (lf 774698303697944592) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322458773) (lf 7527172396562072010796) (lf 134702322458773) (lf 134702322458773)) (node (lf 974931) (lf 9002812823478508863496) (lf 974931) (lf 974931)) (node (lf 16980598973) (lf 7010528450110397169700) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11074084997) (lf 3522863) (lf 9003074050948594499626) (lf 11074084997)) (node (lf 125906229469349) (lf 7084360455804573614104) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 8265069198701746569292) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 8707718963693170966540) (lf 1826975) (lf 1826975))) (node (node (lf 10403045515) (lf 3309933) (lf 1062963868517138488) (lf 10403045515)) (node (lf 8633913990596238000266) (lf 1008905279020367900) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 15839518828) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 7231925398996240449556) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605750792) (lf 1134996726899245086) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 7379562407478526738462) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 130857454690408) (lf 5436448841) (lf 5436448841)) (node (lf 13724904574675183108148) (lf 12617924658) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330428896601853558792) (lf 6862963493724590800912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105016045559987) (lf 9297996781644673400884) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023623) (lf 6051198665889813790732) (lf 2023623) (lf 2023623)) (node (lf 210014909153342) (lf 936838887815708708) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 936852088397889584) (lf 13355786375)) (node (lf 1384489) (lf 7822257240352062128152) (lf 1384489) (lf 1384489)) (node (lf 125908377182341) (lf 1044957718224109576) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 846767998940528654) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 130855843889232) (lf 81000834017453136196747268)) (node (lf 97318390292645) (lf 927847081589604380) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1062965521542905892) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 9003056024455457079316) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248256136) (lf 13423370312) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11289668610479358230546) (lf 8264952085320225423400) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 114912724066449) (lf 96766150443016) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298262528114529304756) (lf 13960183888) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1946378251) (lf 7084387473004291375120) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 109964048269376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843417) (lf 107761535320076) (lf 1843417) (lf 1843417)) (node (lf 3211529) (lf 9003074047650059616292) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869319544422404) (lf 3408207) (lf 9003074054247129382960) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 10603446300) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 116011094360078) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 97866467393556) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973579) (lf 13087408144) (lf 1140973579) (lf 1140973579)) (node (lf 103915460010125) (lf 1008922871206674460) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 130856045117488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 93469628776486) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801155093) (lf 900825489529700416) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 9298077839840896450600) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 6272640657369000624136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1007723) (lf 134154378182736) (lf 1007723) (lf 1007723))) (node (node (lf 1288046537603203086) (lf 711652306021744664) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1135012671898730668) (lf 138552290541646) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1810587) (lf 6494019602851450667020) (lf 1810587) (lf 1810587)) (node (lf 3326229) (lf 1044938478783889446) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p34703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1631a85909037206c45588f70f79498693088a0a5070694100881b115623dc3dd52818c3e486293fc1db24fd48ee429885b11e222ac40988a92476080293fc411066e10bc42988f1102623bc93ec2010b4a1ef293dc8a91156233c39352798bbe47162b891c4a4ef102c9385275a43206944568201103b217c40e5273a43249c6450926f91e223bc3dd526d9e963d9c1c38eeea4d718bc2b0864ea4d3187c2e892190386499e452880591b62012932c7690ece19c2471c8e511c61e5a931c85310b623c44558813115208042f68646a3e347c4477526191e223bc3de5231a462204a92fc043032a006407c51698ae245a2912c81b244a10ba92ec1150a41496e2b886330b21496685483851f95495e2b88590a4ab11442c652538aaa12dc28052518c3a214c45088e1085e192438e8796a49f216c8fa8202a49b1a24381524b8966141a924c5710b19491e45588a8a48b05ac1b65229a452191a921c1e103e9200e4048802a3db076c0d291ed0401448689081c2815f101c92040ad815a001c0575241868e10ba91fc6890d8d48f60818204a477166c323523991721ada91bc7490ea619c28fec17d0ade47f291ac77b0f2948ce2f381d0a46323c4450522f8c8e2284478922d902623bc8ff522b83ce04341075229885a489e45492259156216a90fc619243d488e450922191e223ba90fc17f24054876450910ca4371ae435752198ba2191a90bc7b911de23c4429842ca42b0cdc217521388da12ba908c8e511c5483e20481e304014836473888d0b01482e451910ca413224445588eb0f29481e06a86e91bc9222e247888b11ca21ba902c88b11ca228c32351fb8bce47ea446c8db1119480e2b785c90b0244dc886520191c6239447951ffa25a08028fec581111a236c40581f4a3f706bc0e851f98f2a191c898d13111c547de3a2874b0ce147d6455881aa3e744cc0fa480991ca20228f8c8f110a547be3bc8794a3db07d48f5c81323d323c440351e7835e443a260c1ed09821852385c63b0e1547960f38210846300e411851e38c6611442c75127897e449a8f0c6d70e1d01a611186ad00d144fe3b4913ea3bf199c335816f06e5477602180f8a3b702ec07851d99082207a8ebc6890e09475611280bb05da0afa8e9c14501e1474636880bb05e20afa8d2c6a7234903ee062861481ef03dc00480faa39f1b4415d51cd8f1e0ff28e3c227238d472e365830ca3931a9c1489184a38f05ac1cb915ea38b18b42c851c38bc61b143ba51c181820af28dfc43f09a2113a8dec6152206139c07c4869913e21a28ddc829103d46e607c91b789d213f430a51b582d646ce0218194a363139c30a51af8d921bc28d6c471004546ae21f857b0899096e025858b033901a6034825aa27f1ab42e248d7809644fa3ecc7d911ad46a63658702a34f07b40f58022a34b018c12e51a382d606523f4c8df0fd14686333870e8f931f2400247cb8f9600128cfc6950e05467636c861488d3110427d8468a33710fc341857b089d46661108049073209328cbc5d70b21465627b84e50c29210646e8840a327183c28247d58faa235245ec653117a23744575191888211a28c7c0690b89463635086c6a317219c469c8c311a5462639587d190ce1f44469873ea30f088402282ff048946160318258a3071e9c3af48c18fb22302414c8dd10514606110804d0d36092a8bfc67d087e00cc268844f0e761bc28bec70122f71b343678614a2f31b2c387517780320ac41b9517584421a64397824d00160dc28b9c76f05491426144822122e6092432a86570a1145ce003800904b2197c15e51718da20af21afc16506bd45be42088dd108945b6220804d0d3611928b5c441009a1a6c23351698bb2164a3fec1850fab1f543fe482f91ba20ba8b3c6d10e09459631a84028a13096400882bc8a0714242fd8502917f1bc406f88bf0fdb227c3f651638af21d0a8b0c7eb10cb2364432515f8e5e0dca8aec221009a1a6c124482191b220828adc6db018e0afa8acc7e710c2037c0c1844e9b231b5c15e4d8b905e237445e470b8c5a175432747078e0e195c3854d878fe204864788812823f047c00881209aff361c6bf8d8b062e36426c3d1591b0e0c4c6c05159863a0c446cb5157818e18528aac0c10da20b028a9c63b0bba158c32751518c7615c42ea85c49afb09b41308d7ca29f18ec2a984b70a4144a631e9128a29b02ec17180f0893f127c24985c4a2971b5c38851498db20af28a3d13d0e1945161f291438f161e24338514183ce008a258c46f08e20972255c4b10b5a12aa89fc4410b161a5c234513d8daa1b4c30a513b8bca074a89cc5e503a944de451913591ca222a899c809226323944514885897e149a3edc7db110944be0c881d2a25b16943dc512b8c7a11b425b85510a4144a62368524a24f11b431d85570a4144963c387b4a24736046c982711b311c5636b82c08e271c5432f8712a243204c4788800a23f179c0ea511d8f72446e40d88ab11ed44660f083ba83af1b6c30a41cd83ae16c40e643df8796031415f43dd87be184c1ee51178366079410b51158de61be43385113868e151c06a813ca2231bd437d8670a21f07a4108510d8b921864323510b8a9e44262e8864aa20f186c2a291058ba2190a881c0b9017a1852880c66b0cae012412650ff82d60dc287ec2190461) (ReplayFast.packedGroup 6 0x17d244bc8970be91f5e44c85f4800b1f5c00247cf8f9e00123e6c7cd00094b1e3c081e3258d4cae34f825184360942994c01906e549562eb863324a94c9e0d782108b1b18d42c6526b8c7649aa8f2c63f23c949161139244a33700dc8cd51a5844646928e0c225238146161119184a2ab08948aa515f844e457a8bac39522e912c611184b0a64b1aac8a55149844a4522442c63d11091c561128714849b0884126424b8442092a230c44108c1119e22084668e6715d439943df844a0f7a0b8c57702e1091e11082468493088412442458442091212ec22304b90ae611282b88c9f18ec32742598446096212bc22304ad095611182548b2b15c42ca458f8ae2163a2c9c5710b25130e22284c288c71104231446588821192290c63d0a4111e622184788583089416042bb844a0aea15fc225057d0af611282bc8a4718f4291451f8c7a147a292c63d0a49149e31e852686e7089c1b94375844e0dd21b8c22706e10db6113836c86df089c1b750ff844e43fa10ac63f0429083e31f820ea21f18fc88742118c7e0842109c63f04254c3e2ee930ea3a308948e851c9844647228adc22522b5142616f8508a22f18fc88b53238082029210bc63f042d4c8623785c4a63f17c4286526788da156425751058ba207149339104a63b12dc282531ba456008a98cc55f095116362b887570b194c5e39a8774a62b0e241c58fbca62707440ea8189255148ae31f922a892f125c2e253118af6340a906c73b24194c3e31d862f0aba193a986c1db03e921c6315924290271c9c4098870a61723ac43dc8ab10f548362b7862b24194c2644888eaa60f1de43158794a41b1e540c1920ca60b04340888022a3cf18ec8f35303834a0802980c62502fa490a916c221245949be203842e8b8f171c3e08b94946710ac9378852938318c48a945c79382171c5ad8a3317154bfe429842e94670d0c3c0840b146610bc2cc885d90ba1ee442f88f8a5fb1e143c18670a5f7155427f52778bfe184c3da48db91b621c25ccd267037d204642f8810962b174451948ef91e223bc3dc4a338c3e1e0493b864693832c542e38b99138228cc97cd28125d722845cec8f111de2e6e3c08b9a9383270458ac7c1173927062e38b990f022d6c30f8b151382153c32488a111e223bc5cdc4150f752c5697a8b15035e187c3c085e7082a4bac5cd809f03a94bd630f878125e7078420b922fa45e44762cd859922394bae2e785490d6a190c45088a511e2236c47788710f721684246806d223d492e06a8de08e431c8428586df2495497631f846d0ab24972968c449091d4aee2ed92eaa53721f4436528581d6008a2bfc56f0afd28ee06a81f68b8f1f042e3494988d61232464c87d0fe1204e46d88c88b8f25245ad8b8d2536171c51d83af034a4a1440988f110a61044968528583b61044100527d82e628e62ec92848b8f4a6c4a48b8d16b6187c979927d0b8e166c2cc85c90ba2173c97a8a39146a18d492a8a3708224aec2a188f125ef2284324529b972a49f42e48b5b12922e3497992f50bce2e0c94d8b92a5eb1d3c3a68b86a4fb25245c6861f0c8e228447888ef1026076c208927c8913112424452f38c3e076c208923b25d14bc60c181f4a5c30e8c97083a4a5df0e0c0fa47d3800a227c3e952ed8c3e076c93a52eb8eb64a6a974c3a9085936461128d908b2315c431a8590a5cf07b425d8614a5cb26f406a8b8ea5c715bc0b98580a5c3012412452df8bca027c0b0815f016e03e40238043095217040e749498f822522448c8ab11211fde42f87f690fb23c443e52dd8d421c328b8c03b01e1071e1129170837f071c2cd81bea5b717cc2f581f48387070c40288569153214c42d88f1115623bc45486470b324b6620787bca50b15c494252558ae249528f1c57123c54a9e45692a50865232e46688ca8b1b115c2c651978ae218d43ad919692932e344a48b10a50b1d34942494992922e5431f8b5b254e0ebc8f38a30a54f2d6c96b8a31065e103c953494992922e524a5c8530861252620281e916b64b641d783a91292252c5188b830bce0cbc3a792d5137a4a6c5c9910d114222a447888ab11de233c3de87610eea1ac42a78726a53715c431a929aa5ab06bc31f820f03aa074408692d4a54f4a9c94052d98c3e10145ad832f0862214c42d88f1115623bc45487bd0b32191a891cfeb050e448a96bc63f23cd4b560c392a8907f217c41f52d3865e10ca968c32f086120f6466883ca59f05f40fa52cd8ae24a6a965c3350206493e927842ea593484442a52c7882e4472962c17303814b0e0c9818b00454b060f09290a57f18d43da52bd896e185294ec61d0ef24a7295dc81311de080495cc5f30f714ade40788ab11d5447688e8200a56b176c0e852b38bfa17fc1f052b1a3e210ba957c33508654ab62ed925aa557027c89c52a981220214011484b91ca212a44ac56f089215f22d3c8f1112a169a953d227086116462ed8590a54b217c42e52a391ea220e4668882a54301cc6b1529f81aa379294ec7b92446191a94dc1910b214a6620c87ba8c87173c2a48642a52f15d430a52958d4e1b1a949d1030045330e3898cc2a52305ec0fa48b3908e194c46188b2a51f168c0e0528d80e60702916c68f048d47a60ed8779082e07d48f4922ca50f18fc943528b8b9e152c32252898b76170c943c41b221d)) (q (ReplayFast.packedGroup 6 0x22ba902c6192409529e413844aa69b07949a654a583664a1a066c0d10199528e0f28614a94300ec079549f896a143aa4ec73106e14d8e0da9362a7d314fc9f4549b88d6142aa4cc53f2679525e0ed9302a92b1ba43bd8796a927199c38253a382164e8c1035209a4121602a48c1230ab6046aa47ce1d0596404aa46c8210fd5522e2e686230e764ecc44688e7246952263778796a90f0c148aa830ea9035204a4494872015522616282d11c09521e1658e12a9033ea4a408f9ca90b0b14169902ca9070b348315481858e37caa3fc2c505a23832a3ec04928f71a641265479883210545945121834a4484981547780964642a3ac5eb0c8d1a9635286a30b8951ce30c858094e717242e685cb14e5518ea318f66a8e31a54181824ca8df18fc213546d889215faa35d2470c8951a639790fea8cf0f848a483dca8cb002415e54639e7e0e04777546185e2071aa2fc349061d51760f0862b03ed516e6da8d4f02663932a2cc54f0c91515e0bd9268a8ab203c426520b80e206fa0cfc809241506660cf800b0331514e9e78510a8a31a9c12e534988324d22a27c009014d51363e28b8c911f172c44740cd81aa0334225800590a20012a25c04501e1512606080228fa71b843e954478ef248328cfc6d1233d511620c922ea88747cc9405441a2664a029d1d3a30a2150fe05d82bca87b111430a543b915a50e63fb813ea47b106491e54378c321912a1ac73b246950ce25b8506a8631b6c06382bca85f078c20b8781245d50b634a942b808a0932361c6bd0d8619c2a14c6cb0ce1509e44e886908954eee8e7911b2775509691091cea78f04149e3850ea84717c426c5421820a07fa9ddc1e32775507e3748aa6904f2144413541d8d261192a0dc1e7022e083aa0cc77924424f0c3dd80fd080a0852a0bc1db0401505623c85c4a8273a0c77783851e95504602c811ca81f440c078484f8776213c476540d8976141aa05d30d2266191aa04d2470c8d501e0d880a8a80b014c0025403816e03c2a00c46d0a3d4ffe91588d8a7fb228c9adc80924224d6a9fdc5ef09b14fe604581b127ad4fde25a886aa7eb1d9c39953f3808e118a9f8c5c303a14fbe3088504a7db1a5c23353eb820a080a9f4c46b26794da630c85c90a7a11249b453e78226008a902d2050b014f9623386930a094f8e9d887b4a7c31e1c1f887b4917b02740e646f1917a1bc29efc09d03a94f7632a86570e1d4f6e3608670a7b312dc29353d78bce074a9eac69b23214f4e7bc8f0904ce3bd29e8c5c303a94f3e44188a6a79b06bc0ea53cb8a5a4cf29e4c76706dd4f1e2f881fea78b11b42b453c3a44221f43bc87b70b4214429e0c05d053d4efe06a939aa75f06940ed93aea77b183c3da488b88921884445857ea777105c98153b9808e11929dbc73121fd4c269848790a51f142c95187b6891b123c246857b251d4ed63898f86a767188c0bf873b0b0107162d181c4a763183c28344578bae1d4422b9248a75f040c0ff53ad90f220329d5c6c50d8211929d4c059014d4e9e05393a5802606529d1c88310314e8697e8614a5c71cd4971539f86721c9a9cec7790f6d4e6e314880910ee07cc2f884d4a733010c07853978bde1eda9cac3db0c294e4e202939183d2085a9c7c03d014d4e3600c8194a71703046c853898b46122a9c3c46d0a414e1625d8500a70701042315381867204fa9bfc6910e054df625c8614a6f717042905127821e449a9bcc5df24d54dde8fa8204a6eb23dc8e7537388324bb29b8c1a503b607fa89bd1370af9499e05085e30d8a499a9b7d2050afd223e224857f09a621e4447536d8a224dae95187baa6d315fc89a88a30c894d9e3ed88cea6cb05a410753638366008a9b0c7790f714d7e10a935d841e07a420f535ba5b61e529acc6e90e494d5e3b086b10ee94d5634b8464a6a712dc28f535188d614429a7c645226e16029a6c1b302e14d2e355825c8fa71f4c44e534990364c0a9a3c68d08c94d162eb9256a68718ac91a5341817603e299fc04d0d36093299ec4b50a154cee35882a6a673028436291fd095d4cde32087c6a66b492492b819308c94cce26993318bde1e5a997d249265b012c23253138e9a1dd23e6c7cd01b94a4625b8520a407178c36284ad23fb16fc3ba51e98d8a12aa8e7c77925311f363e687eaa37f11b4253518980b2017c290517782e6496a8acc03d0082163a6bec05f0b8923c622d924891cb1b7c3cb48df8a5e1ba4269850b10fa21d246ec43f22b123662ed9312919b1b2c38248c38c5647a245ac62523f922c61be9188915f186490148ab8c564a42118c6870461227e11291ce913719fc8df485f84d635f21afc01b22ed087e10f835e86c7087c1b14361843e0d82157c21d055d112e21f844a889b10fc226444f887e113a117c219045d08d610c82348b0315bc2c0457d8ade15f2119c219046508b610c822c909f217c4274899915622623fac8ab0fe9203e455880e90e722ac43947cd91b21f323f0c8d90fc1225e46f889a8f97237c3e5486391be218a43cc8cd10f120e646688388fe723343f947d791ca1f5a43bc8e510ed20de472883690d723c444b484991e2212241dc8f110752146428886a8fc7227c3f148479186211a3fdc8c30ff5194e46e86528f9323743e44653915e194a44ec8b50ca5226e45886528beb22742fa48999136) (q (ReplayFast.packedGroup 6 0x51ac47555d78baa18b492455c9888a19a422186630ab6575a85ec441088a18bc2b084fea0eb157cae45003a17a41d41349002abb307242e255d78e1e147a74dce951d9a0de474d55c58e1e149a6bbc2950491217e6bb95c510be3e4c13b8d88a95f52bc89c5507aa0e40a2aeac1e32ba7105c8ff55d18b4a0802ae7c3d50c295736ae5902105a64022ae5c2c5059a415aa8ed51d060d4fae20b93eaab931104221809f0bca12a2ae3ce111c5a0b2470155c59aee36647d782651fd54b8614b92e0ab870a5cac548b583c222d2ae0c5d90b1d56fe1728704ab7b08dc1a482a6a12f42dc7ec8379212d56ee84790af06f23f42adcc10f097e1482a4cc46b0c52174c224817d0afe222443e9498a613188c9848580a6b3151c9ac55b78c5a163aadac0d301aa2c62ad9c58b08cd4f6e35d93da916b173445a46d38d421b4c3384799868256c23c9c7930bd61e62ad8c6eb0e4956be05186c5054d56b60ed922eab57187cad4c1db2ac548c632492310405569e2f585f324e9569623384feab2b33ccaca8cea88d3011c3498468ab4701b40a055a1800e0024091559f87260f82acec2b905760024ac8559b844e08941f2546181765182accc65f0579565e1958b5aab2b0b1466c5593801a03e2ab3c5bb0b56559aa7dc04529f5564632b8248ab1b563464b558f81760ae2ac6cca1058a327291bd2370ee9562e3479589808a0922ac3cc97197e0b4c65055858f561f1aac1cc7319b20b4467951d9a3b208caabdc68f2af5559eab38774aaf70a6468cc03f0491317e149957a98ab317c66a8c5504fe3462677c07d0fc62092666c65f0e09314625a87792a4931366778c4d199a09ec6284c4d850209d46264cef99de335413b8c5499d32d142248b3e99cf105c5e94cc9999233bc666826319cd3326ac18cc904ea33a2ac1c26904c23352ac0c6ab04ad3376031825498bf317c143827b19b9317e62f827d1899420684095852b0633bc131827b2b015616840825f199a33541348281199255ec626558384be098413a827719d255ec62a558184be4204673957b18a155fe02e8258aafb017412a557b80ba55e63538258aaef014c03e5575869210f2ab9c419160d55c623d8564998718f4661556f8b9e3072ab6c61d285d55ae342872b0e7955a6208840b16510d8640f884106c1559e31d95658f461f1aaafd55f1959558e3bc922eaac31864a1752f38c561dec979555f87f20fd4aaec63b0f8d556e32b82c0aab30ee41b0555780aa0942aaac125023d554e31e863f00b2048aaa8c63f28f1553e37b8670a5bb1b5c96e554d81821c52aa5c54f0c9550de2e49436aa93132c5bc55478c7a1c4aaa2c6ab230908b6018822ca1e303040318122a103420468c8cef04f23352876c3851fa542068408cfd04fa3332840c27505063372820d04121013f5e7eb838721d9410687883132081036e019844b22c2036aaa1c6d105ca4702aa0c49d22d954fe03e88510fc954f60bd83ad24d154ee2f0926aaa731cbc1b854d18076050ca685537870a0dec7d25535aa6a0e141bd8fb8aa6b3f0c1bf90869867150c61955338a5e14cc61b4c338a6e1524619553180b60724a84552f8bb218d43a69248a1e7112429f90f2a74318dc9d0552d89461a340208466aa57173c2988644aa5305a405f8022aa4f173c32555258a6e54843db85990b421914a91d3cf0a15548647a88f71106491c28585970c89547e7098fa905ae418aa8ec2bb058202ec187551b8d821dd2a8cc0410d1a128c23255178da21a5417587049f0f3e1c79c871b1f055456174804501f1544e1608304aa23232c45354e58c6a18dc8c84d81801a006c0784d779aee09e413682851ae935de6bb827f04ce36026bbd4e51aed543e00580f2aa1b40ac7e682c520c1542e6b68f0b04ca3bdaa84c03d0155541e7e582cb1c6954161d3816b06e953c6a8294f11c0a0b346f954f1859e53c2a82ce391f9e0b2c816422f84ce08baa81c14502a61482a80c0090032065aa7fc0070026065aa7ec01d001e03e2a7dc69504914d3e2e4934ea5cb4b9455154f98fee22b2a7bc0d5028153d634c8246a9e7036406989d6a9e30b5c7ce54ef808a091274fc3831d3d53b616282c9058e3ed484394711c3d53ae88193989fbf37e47ef82d51f6553a636b82baa9cf0b3474554e584e63e2aa71d4412581422614a82449f7700640ce4ec3a20652e40784ebba492067274acebb1d863eec1c48e949d870e1c1c28ec29d77422475d838b1f695386a708def058a383aa70c2cb058e3e927ccce01200e0b447cc54df8d2a091aa6ec043033907ee31480d903f107c60f885ed03f5536e0258022a9b3143c2f48644a9af186c32254d58c36150c32254d38232045c01154d1816e03caa67c0bb01e553360248594979b0124026858e9713195c3884b8597121bac3748b8497132f343768b88a997440c07954c98bde142aa63c8f511064fa2a61d2492986495aa62d257249205aca61c04b032953062fe85ff07c552fe89f825c827703542a0813aa97b12fc01151e38bae478aa5dc3191e1d52e602180470b1d4c16a559304a76f0f8c9db83dca60b4c148a0d4ab042a084c0da9140810f024c0438022a8e30114a3854b7816e0472a5ac65906dd52ce30784fea96307a410954af8b62170425654ad88ea044c29054ab83ca06cc10854a98e76) (ReplayFast.packedGroup 6 0x5f42c05715819607c2b89c17d178d5c46006801f03295c3e88180f8ae1b02841a5969eae17495c2ca85d722d95c262a4854318315c1e3499190ae0b0b3478c570380561a04119570190aa10b2b7fc04903395bf631b93e0adf717a428556f9abf2055aad9c04b2b655bde19f842eadeb4a94b3856f385ae3cdaa93c5492a4d5bc62a4864aaddf1a6c23355279142549ab76c46b2a4e228443e93caa813502442d56eb8c6e03b437f96a4abef061cafb404f8bca063c02751b18c6a15c43c387a7078e46c4924485590aa202496d56e98e6a49e2b73c227044a0f72b4fc55f2d3d5b9631a9344a57f1d6c95f56e382fe2adab70c17310e15b7ea5691a6adbb106410156cdad9a4aaab6dc46b0a56122ab6cc0cb03f15b5e349869124915b56299846b26cf042c9b356d38086065a9d6c6930e051b9eb6896af275a1b9ab68c62b0dde5abc95b8796a523155494856cf8cbe1c0a61dc5490a6e30eab66c5c12be55b2e36883dead9319ac38156c78dbe571c16782d5201159ae311966aad8b157c2288500ad8723ac9238642a4eb187493a56c180b2008ab5fc1a514b15af60158232ad772c04577844915ed57de0f595f6a7cb05541ac51bba7ca1402117c22f23764caab5cc09d06960754b5bc2a7053a06c4a2856b5812e06340e656b38ac21c2ab58c65311a15abe31480d903ed564602280bb05d2564415e56ad8a9604fa6c3cd8704055aae04295f902b90eee0f183ba8ffb05943fe56a98cb6008ab53c45b0b295a9625b85550a09210e33d82348ffb1ff442153eb83c64faab51c0d303ed59c619f84328f271bac3c95225a97203ca3c8c4d32ce21e42027c45922b252e45e6804e912f489410048798dd218ac06a854703ee2036406881110f223b444b56a188a2175c8d6808909515a7e0768160a5931dec9648794abd318bc2a995e926a55a762a9864ead37158c38556998bc2193ab4bc0b702c15a5630e8646aa4711ac2989522a6cf1c9c9b385108a3314642e25693881a10bab48c40d04054cce3139332ad1f232c47452cb83b64b2a3edc7db10b55a36b2c84ac91271fdc449561b85d2586ab45c69308c15a2623685592be55a1e051913aad0b189ca4444898a7e1222b41c6db09855a064639358acff231c39444dba616136ab3ec6e90dda2722b3dc5a1267917762ee846d0aae12a28d6c443235959e62a08140acef1fc409f567586ae3cda3f4c7e90fbd59ce35882a29b0f361c09e5671888e1cd4aeb566f888e134ab36c55b0e1559ae0bf9208acd310941f156678eae1bec3da51298ab244a2b32c59d2679598e0229616909f213c91a566184ba11cc3558526ac6744fc12c55c58caa58ca8d2c29d234a0a9a859c663088619a422295c49faf3f5c859565f816e596ab2ec2952c59596e02c811aacb301349ea56578092092ab2ac0492c39594e11b83a6aa0b54141d15651816e046ab27c6570cb21e32b26c16b06e5592e32e866b0e09592612a825700ce44fa8e2c5d5238a4d54a645647893a45642325645818e0b02a49c6592925590e8ad861489bb0884112830489af135c2f484dcac83105c5ed545f846e517ab1fc3391cc94d1e24d9346ac7b556c125563b879e0c1228bc5170c2958e634986cf0e0158de34a824aac6b1b4438056338cbe1c02238c471011e12b2b18c059014958beb148f54ac5b1a6417a9588ac5743147e1827f1b4958a674581bd1add582614f9609054d589e1bc8ec0ac4b16ac30a56238cb2199c38056218a8e3deaa90c4b50a5a54843de561f88e212bab0ec6950499586e05d80f4a7cf043c9f3561985620f8ab0bc6990495585623a8526ac2716b40355611854e4f0401d945ea7830a9c9e080a6ac1f195412e53c5895a4f14255560d8d2651da89bc46d2b7114f629e8449226e1912b05c5230a4e11b42b6560980ba0972b03c2ab077958162f98202ac0745640e75601834a4b1a964d2c9085d565e2ee855724254fee1a19596912f1e5c373c5eb27f51b8e37386e3112d57fe15f8657049957f622185730b8957ee3768724abf3038c0748022abef0d949f855f58b5216dc0e750399c3a15ec6e1500fa01e0b541639038a01f41cc167900ea7e306b40b850d38b5216dc0e850cf8b5e4fc282ed05d20ce15ec7594ecf9d9e433c2bd90d2abe712bc25495f18d1a46424fbc059007602a2491c5470a8614bc4fb49219242248c01155ef923224540114083a93e02069b38726800302040008082926b0e9c1d0872f06e924ce4998935004524fe49f8941004557b62ac9386abd717742ab864eabd316b432755e78ab6193c2d685b10a421844107546d8c4251b2a4ac627292928ee3148a3a9117172c44552cb881a4b2aadfc6d12b7d54ce29b9532a69f18649a755d58366083a117c67b045d43b61c490eca9070b14a41530d8c3e4c32ad9c6972b65545605d9514a11300fc84453b381820ae2118c5cd2765086610c8230913700cc44d55b7835e4a1aa64c5d52b6d51f61cf947c8b1b175c2c6540ba9921eea426c18328150eee1dd884d109647d447995d4a97b14942918475297957963218549114e232c394549b8a62526a24ac05f092a11e246fc4b50c4e237aaf1c1e90c7e1e1c31b8614abc307a4107538180e64e02aefc1af03aa48ac954540b8c321724a0555dd8f025492aedc09d0d8d482639d9208a8d7)))) (q (q (ReplayFast.packedGroup 6 0xcdc20789f8a4df2e6c47c92a524dd54a6a948210a4df0cdc937484f8ef6213ac05c53725735ee4450512d90a644b491d92210b324ae288ec1b1011a44e2734d11d2ba622824fdc10b1cd127e6217885310b6488492387bd0f7616642f587790c8e27ec3e089f8a38b1044a3a92fea2b318b48ac91c4b013039c0778022a84f10fca1358079d063d9c1c48f4aa3171a0c8c558058d1a119ac01c4cb0902112ac00c2c30e09462e2bd91ab23161d0a3e8c57b0fa246aabffce471de20c8477357fd82a603da657ccb1195e17121dccf5b07723c62bfdc6c9055d5fe635380688fb31f6439f406980d2096403385c4a6bb4d7421254bb9e7252ec72c50919b7a1d046eb4fd381e202e41074fb7802200240544ebd9d7a3a647e983831f6d3af68488ebd07023b52848c38b06fe4242bfbc01100120292bfac16503090d8e3958362afe71a141c5803504655fc633d8232afdf098c11957ed8bca46b4011808d09515fae1a68160afd30164a5b57e7835e0754aef97e58296079410748e38dd218ac3bc93e911c621fa3dfc55b0f7d5f8e0d88111041d4e1604f85e50c6611448f1855f009e12a40c491ad01ca4e12a03c1d1280e0732b23c1cd2c8e1c2a8d7c2ff2b151f5616691ae8e8305942bd872b030a1f543a0573b830a5cec2274397872e43fabf0c01300320472bedc0092fb55f7e0b481eeafbb186430d861f15e55f6e0609776afb30884111829cafaf0c1c3da91250f0a0b02beac6290c563102be9d18104961a3c256523183b648c2b92c1db08325c92be8c09f03995ebebd2813da9f204f2bd6d7ad2f5d5f3e41488412aae19441b157cda26621c2be5c8eb248e50dabe4c5e72a5307540e88059007a54a2b54c2212d52092abe3c03f2f8b1a3c12557c3917a02748cc829caf8315dc2b8819cac07176c0c79602af7f0e7cb2b57bd80a6009c093807caf77521c024963704960c2c32b977581820b02a8fd51f2ee9567e1cc959ea59b176c9664cb98db20afa44bccb71972185242ec7790822076c44b842f0b4a2172bdcc87d244220b2bdbc41125071de494156e9900e2384438934302e65ba2b3dd22110fa59ec3db57b58da21b341f144758a3e148c23a811aaf6757043af57b19f4e3f041368f8caf5f3ba477682831ded3a5e74b83831f8d547ebd7951f05a238e2bd7c2d705a6384abbacfcf2eea547abd6d7ad04f209d47a957ad9e6a09f479557ab9dfa39dc2bd8ef2af531b6415d57a782f647b28dfc551237d5e9630d85450c915c9e0b48194abcf15c42ba875eab2f06bc9ae87caa70315349c053978d8a028cacb52a38a965c9a416c5110a1e16849cb47bf822a579c2fd85ff0a4217041074513840a080c2d185a50be217cc28992a30f7d1f2e0d78214819f10fc415882d10c61f2c3f1844b019e01f2bd1c00b00120f1417382bf0cce0dca46ec67f09a22372bd0c0270cea1344bcfc48508955e76175961caf373cac21d8f4aae8f0494ba3854d183d5e66933835327f63cda96ad2d503ca577a890c17d22415e5e30f8646af2b05f48f6579383c61024101511d83c61e0488e864aae470814101859b2e455c8643e8121278d165e40c97211106165c28857918c3a1922bc7c61d2e6923c63a885d911e15e36297949ea8e71724a3957398b925ce2b1cc4e52c7151b62e5946c93ef050c4fb55d583ca5752b22c6db2c8912362e9848c9d8715c476148dd806623729d6d3ad0a015e2e25c86dcaf131d3492a57878d8a12b2bc2c3950e5e1d7abc1c8a1247b106491e57818b421edabbfc61d2e79574e0f1922102421e04ae955d188325742bbec41128e9581635591e0a47b048491e81032c095dee35c977988de129aae8c8a128eb048491087bb0f7a17ccae852638d321d7a896c41110a6216c9319221248e51d489655e58d6a5792bbbc30b2c6e0c1291ed22102421064896923caeeb0b546f957738e761e4a904c61d0b924822bb8c68f2edf0124126576d8da21c0abb5c6910ebd5a9ea3d96a704995da63c4878b27b6450c3b48774aecf11142208506a6a71de43cb4e6788e64d4a6ddcdbb0266399a9bbc41926ed5d962bb857506e15ac6b58873caec71ef42d0940aa6ef1de43dd937711ee166c9239694a6ef1eec47b810b26ed5d863bc87baaebf4f3c2865615896e5852baed12b17895d6e0858b74ae3f1524b8f57598bc61dd2babd3db06960a9abaac4192ea7569c3dd88f72607491c8fa92190bda4c0aba8c5d924b5227639b873911394c7e43e8121020a081410185a3263d5d3e0d28204acf714b4b3d566f8dbe59ba913d2270c9544de2ac9136ac370114b0d574d846e0e82ba5c4bb019150f62b9943cab47032cad1574993ca14e460d57478a92153c4f257458a0e140c25b856a8a63152c29889e8ae8718748f7513b811a44eaba0c4b70a455cfe37f87b4a77b140c282858b27795cf68988796ae771fec43357398c3215f2b9bc5770aea0dd2b9ac77b2e671bac3cb52bd8c7a4af2b98c45d0b1d5cbe2df806aae5b218c45c572b86724d629e3c103278e168c2885729896e1544a00572780e604fab92c203064a20f440c52978ce2450c94b57238bda1912b90c8190242220c45094d8a6cf11ac299833326cd5c7e29b8c1aa52716dc0d89292ae3b11cc2e2571b809612a2a90c61b2a414f462d793d0ae3306b40c381ceae2f) (ReplayFast.packedGroup 6 0x11c015806d05a63c4c34086df0586636c73d98d931be08cc41287e3319201e2c6fc3772272634c1c38f16a273011c2c595b3033a06640d69138b1b70b3416b8dd305a63c4c34098db06ee458ac6dc04700560b0cc6d8232b1bb09ec78b58db904a1f8cc64807931b3049402380f7280613bc725812f1e3d63260298e4b23a702dc8e951638452555c13d83852e0620943f1886902e601b40e681bd006a0b3416b8dd305a63c4c34086df05866324c6998d9319e011c8b193f380fe000402981252806392a8b1c2cd05ae374c36f82c30d020b4c7898035070a06f413d97031046209443498d331b2633c0238a270fc6234c0b9847b22c613bc78f84871e420a44c028eff24f20154523854b00f1458e16682d71ba61a0452193f30dde458ac6cd80323363c7c26297fcb193555c0de838502e601b40e686df2e0a1bac3d38a48b177633c77955579dda0b3478b47df858653d4a3e869928f650ac12f8025009a00fc3ef98ab319260e414498d931763e04b178f0d0d3e015403f87dd1052555ac6cc2cf1cf63c747908f171dfe1214bd081bd00aa635e42887e500fd1f7e12f82c31b7a62a46f28ddf1a8e60e4144867f1bc637446ec848500aa06f403f87df10c66356376844ab17362e46ed58d39e4e0b347c458d199360b3465e58cf9ee60b3478e54e7a9ce39eac66cf21059a3e02b82d7051ec5632e2bc873e913739ec78a8f170af622c444d58c99ade0b3c6ae4d77807e35dac63c0412839631634f9556b1873c641658eee8ebf199c3af58c1858646641cc86730d2a6302579d8c315e5265e4cb80d701b2263a4cbc99701a62832c61c0d713b163061619839004e0124122825f051262fc1678f811ee662ec786869f00aa1adc45c88bb10c61f8c22580d700f962fe7918f211e3a3bfcbd084850d3e5cb2c5ec43b080562ee7c084851ee562e67b182cf1e3162dec5b8dd3058a373ac5bc2d1058e3b9a9a2c2c71e311ece16187068b0762d4c5882c31e263cb42c187b30e0d160e6ea82cb1dd21a5479682c3268a1ebc2c186670e114d161618695233239f4c5c961d071a3ca479598b723224d148b658b79e7639f47988595316d62e679d94cd009a3cc42bd89d901a6035c5794583a3320e6cc56875f2f66160c5e658b78af61a0c45889d901ae466ac5ac2c301ed62ce23d80a6b1630b0cc5580f7315162be3988372b15b0e6ca3d58abb1560b541678f12b1573c8c1638f36b15337546f282c91ba54ffe04e911e9b1706bc9ff42af855e1a046c587d4b14f45742c9482da56e21c240cc81d11f2206444181051059446eb6e8827a2364a6210cc8270431252e208947512955c560b99714a99b0134a6658a588763d6ac51d3630b894bfe20895d325fd62861a7809d02ad627e23585350a2162763c087baa5734ae4a1b589b907e221a69fc71b1a7d52263159488b13305f42bf58978bc612a2b03c4152c0d4c2e9858796b12b0d3421e5893ad5e17ccb42589183d218529cac3d927295c5e3129716b11f1764924588d8eaa5d42079c03b014e004407953af82424eba0f9c62502fa07cac32c6c530c9622e309820eb1134b0c92b58878c6a1852c42c4290f8d620e3a7916eb103179c96a587f83b610440fb880702424884a0b85a526c123be3b088ee83a7025c0e956dd82065b72c3ec7552599577e2f395deb0f30f74c3c83e2b0f700fc0e6587983d654e2c3bc8f31096581ac3ac6a50d8d5f960d7922b2fca4aa2c39c06d27ad61c622387352e7161be19587ccb0db103ca90586b8bbe193a93ac1e324e961a606b8de4ad8b06b491956a1b0d218442ff855f23c65b149c281692e4e0394b5092c2b0d318442ff855f08aa03ac28058679012490a9f1c6370dfe4f8ac32c5e3095d618e28d8712af7f1a64bdf83dd29820e5439791812f655c960819724b01b06bcc0658618d325efabcfc6792f3d617e319845109fd0ed61be83b4b0bb106494c911b282d616e0519138b0b30ccc1935857835a061c9194b999732191ac2ac17324f1614e1bc90a2b0a3005400d811cb09f12ec08e584d8aea0dca061c0c30239612e6ea81271abd612642887e500f5611e8b080de81b7121406d5845836235f2949d2931dd15b3e1678f96ad7b1954b6752939e260b2c6ea46858d0a5af228bc1ad2525082e1058516b0870ffc79646a38d461a9424f98418bb2119ac1fc69309da1c1c2b2941d08c2012c3d19278a90b437c87194838e3243927e7c145041d3e767ce94852906402a7cecfa91f9e0b247ce5365835e0754aef814926c960f60f3820eb07703dc31b9102a62b09ec1378f8ea1633b1498a90b0b0730a5c91656198046469cb0c52f18c4a4bc28b7c6370dfe4f823a4c67122861d241b393f4876b0ed48b78362b06f00a433b84850af61134b96d72d0d6d60d61799088b06706bcaf054238c5603549a988eb101e21eca1181f6b06314ec3bc9359118a60be43e92212f024cf2b4ec62f2d3960b63159732b057509445058298a861922c13c6550d4e60963af8774b0472e6cc10d20129294e8e23593a2b03723cc425981ab03f44c4a6b581daf920852a21c17b2885581e0f09606b0371decb0358198ef64462c0bc43708764142454c8a9085d6056a04842ea4e7103c3bc861d24e5604e39a9306b0234df4338580f86160e64184580d8bc254a6a9487ca93f3)) (q (ReplayFast.packedGroup 6 0x3c9c7908d5d1dfe1a7cc5f86b7306e374c45c8e7b008a1f623ffc02b1dce129478e867f00ae11ec40f86df058662ac78998a90ffe50aa44dc0372355207e44d8399006e39ea252c02b1dce0b0c34d84a51aba55ec6bb881e894b3c5c0158ee7058645742528eff05120a3440fc81f1e2512960158ee7009a0b0c34d824d06ee457412f805708f601542528e7b005206f403f87dd14823c541c68f1894830594be744a580563b9c161869b22c5015e0158ee70586015c6ae84a5193a097c1448eff1e2e290478e869b2272458e8cc8f18a2730134161869b049a44e4233975122d944e61bb804d0d36119c2bc95b3072a39ec78a8029037a0594bfa97cf0ff12906252802b1dce327414b8f2105123bfc34f80570cea097c36f8f191aba121401684470586226c3ef8f2714820124c6086b71ba622e43ecc8630fb1226e1cc839b1cf63c9c44d91aa993b12940158ee70dbe0b0c8ae8f1d0cfe3274790868f3072562c12498b91ba601241cd84d11cf63c9c44d919a993b00ac77382c3193a012412283991e31327602b8d5d00563b9c161915d1e3a1214016867f094a1b7c73d8c9d3172374cbd0889b29ea2904793425180aa1a7c13982509c9718cca664a419cf6357478b81cd037a0e24520489b87363c9c2bd889a993b457478e867f008a58b41228f270af646ac78c889b871a3c544588f16894b015c6ae802b1dce1b7c16198ab1e2662a40228f19094a46bc8ae82451e423c741cc8485050a39ec78b81cd037a28b2252c2c300563b9c7898f19094a46643ffc68f103d1f660168485089a5e7c2bc84c5033a00648ee44a5858600ac77386df315662a40228f19315a3c9c33e80571aba39ec01484a51e3a45b4b7784f90af25a9c1bb838d1e2a3c5c0b2872b037a06143ec87fe894b00a412f82c300563b9c36f98ab3152011478c98ad1e4e19f42bd84a510a21f9478b81bd11624fcc78a8485071a3c84347942a903f1c6c79044a580520b0c0158ee70dbe62acc5480451e3262b4793867d2356466c24286ef1e421a3c1268f1706ee0e340de87411e29015e0158ee70dbe0b0c01f957b1e4219d402b98ab1e2662a478c84a505163bfc18c8e4b0fa3050ca0144a5858600fcc568f27315662a4abd8f2122ba091478e8377071a0e6478a8e7b1e2e1cac01b857b11621f448cd847f098a3c7c0a898b080af00ac77382c32af63c8433a803f0dbe42246bb82950d321a6c7938f1d006a62e46e9838d0732226a01ac14f227100ae16982cd1e260b5c6e9802b1aba053c01d86df058600d401c98cf01ee03c42778f1f00ae1c64c6640578536128c7db4035806a0ddc114955705a60b3478982d71ba600ac6ae814f00761a0416180f100ae3c8414d8fb7094a21a441297ef18be3bfa2c4c43b07fd015e36f9705006a0b3402b8e7b073a634c1c78f1506ee08a4aab868104fa08cc41188d30dd655aa02bc03506ee08a4aab82cd0056357416b8dd305a63c4c34086df058605cc2c4881f104a20a44348c9d319a09f402b847b059a00ac6ae86810dbe1bb438c844b1e3e1274c67405780ae458a8ecc01101e1015e1478eff029e00ec07880b71c96015c9955163829e00ec89ccfb701e1327634082cd05a63c4c16b8dd3005635741149557006a0ddc2c4882510d2053c01d86df0536327425285e7280d1296166802b1aba1a0411486df08f6128c25298bb1e3e132c2254c9d80760b0c05697f708f6128c07a98bb0f631314225458984665fbc13e8eff18be3c8210fc7a10f62503a01ac2292aae1b7c34082cd05a63c4c16b8dd3005635742c48035029e00ec64e98d12e0a0b0c07b80f1043e13e4881879f3179087e16682d71ba60b0c1698f13005635740a780f7007603c425d86df2e0a13fc31b98bc806b539c0a7803b193a6344b828229058600d4c6980f701e2131427784f30032440cc5d857b233622c478a83c9315d00d60a7803b29ce0e1401a8c9d31a25c1416180f701e213bc27991030e5a1e8420097b3076e0f243458f15319a09f48ec821e8b130b4c1668f1305ae374c0158d5d029e00ec64e86df31a25c1416180f701e2500c00c80b9033a065431985db0392440c107858909de49243d098bc8b130b3416b8dd30056357401d82c305a63c4c0a786df2e0a03c4c688c9d01ee18cc88194031c9612ecc2f8fb7051e3bfc1918f1b078610d4211402b859a0b5c6e982d31e261a0436f8229058600ac89c98bb2aae09ecb8191631cf6010cc6c8f1f30061204434953f104a03dc0788233003212ec1c3819d09fe162479358d98086054c07b80f1098a13cc00c819d032a15e42ed844f249221a4412953904660de478a57038452555c13d86df227262ec01582cd05ae374c1698f130d025c1416183772e06207c4118825108e234c43498031e3e054cc6e844b2f3e11ec79098df1cf6010c1ce98d331b20ec61d8842906ad638621d835ab1bf0ddc8cd8f270d160e4478a81652f9e3bfc94ac2912529637616198c9898a03daa9fc125028a054c7258f1f00a654fcc0151398dbe0b34c6e98c92272539c0de8f16b1b7054c1ab51398dbe5c1416682d71ba66374c648047005601b434098df0466207c41188d331b23c9c1ce9138b1b321040dc98db071e3c54c6c8579032e058c1b158db837206640ca857902d63c54c6cc72b0e7d632616682d71ba6) (q (ReplayFast.packedGroup 6 0x3e147a9802d00da111c74481cd037a0e242bd829b1e8a0e3452285950876459214dc57b0cfe0a6a147c063005a1cf433f8057059e0b2436f82c30d1e466415698a91bb236f4c1c81bd06ee0e6c1c68de91bae15ec8488165051d0ab6161868f233200b433f80452b1650acc56829706ee0e347958e7d1e763ca40de857b053705943a0828f8dde5cea031c0350e7a015c16782c90586018c1478d5f1a8e570c6b6428f858655ec01f8f351bc63d4cc569835029e3e141cc838d1d120d447a240638056356401580351dee0b0c02b873d05923ba41678dcf0536053cc7040358e7a111c02b82cf059200ac161806308f6121423f803509063ba46e78d59055a010c07894031f6e391c18f828e89070124a3e8399090637546af8f3302a203dc07884f300220064053819d03964922241c39928fa0124c1a8d471ad60ab423ec0f701e213cc00c81bb833a065407ac5db249100d6031848508f6015c16782c9005600d473b8d531b7a39f414a803f029e129201ac02b00ae00d4031873d08fe12141678dcf05860b2477482ad1a9d00d6031847d090611fc242873d0cfe111c02b82cf05921b7c16180350fbe03d42bd81bb1baa357c7998f2b02a20e24c5884c52336219c46986eb0e8506ee07a98351a8e07346b18c47230e0ab4a1583890a3606ec3e889d90ca20504a8d87f10ec2169a3e8c5950c6603da328c5d90bbe27645e7814129f2552a28dd169148903d679d98351ae500d6031848508f61cf402b82cf05920b0c1cd80f51e7635cc01a8de881eb018c242847b00ae0b3c16482c301ea358c7958dd9006b0a5401f803481eb15ec39e838d06ee00dc031847f090a11ec33f8057059e03d428d8d471bc2375c14a8155116202b422781b90dde424228dc045055a0d446b08295094b02a405681b124650d462bd80370cfe0b0c45898c9089d0ab60a781531ad503d62bd803700c611fc242867f00ae0b3c16486df1baa357c7998f2902a222c4c5884c5089d018e39e8057059e0b2401582c300c603d47748dd5008a461cc56837707323cec40f8e7c81eb018c39e805701ea0b3c1618351008a461cb16824906ee0e641c6865531c20ab4358867f088e10fc10e814f028a054c25581cd0a360c7c328825900a212946b18f511d023cf4016980302ca0012252c4a51d1e35cc0de82871459129640f8d531cfe1cac25246519cf2207c788451b9cb6207c722435186a2377421a835286a30c741908dd11bce55146da40f580c61ac439e844700ae0b3c01582c31b9e03d428d97ff086a0d440a781532aae356477a84ab050e552228dc4c500ae00ac161873d00c60b3c6e780f51c8e146c092814f1ab200b4029979f10a21f9403e82871dd9146e161873d00c6638207ac14531c1018e02b82cf00560b0c0318025005a03d4147851b1b9e35640a79403063e391a28dc0f5051e0b3c1648295063e327207ac2cf05923ba46af828b0fa20c7c78040638e7a015c16782c900560b0c07a86510d3e018c7748dd51e02011414598ad1e56357c79d84a506ee0e241be942b1cfa146c794406381ea1a7c328873d00ae0b3c01582c3051e018c1448f051ba20114c568f11094a0ddc1c4837d285639e4781851b8cb243fa031c02b00ae0b24167873d01ea018c34f828f00a602d4328825f0cfe08741618dcf2aae146c22598030f631314bfe8ef48a3710fc43088510f921f940b1807f037206f473b8043032a0ddc1ce84a51df9018e34f87b10fb2373c7238ee51df6051403194b70a361c6477a47d98d3e0b0c1448dd111a239223d8c69f0ca20b0c7748dd51c9a1f447808221008a02dc0318c9d315a3cac79d84a506ee0e241be942b1cfa3ca432d816b004503d612f873d0cfe015c16782c900560b0c3ff80f51dd237543e88045193a62b479d98370d6e39f445c83990fb103d63ff884104be19fc02b82cf058635741448dd11c921adc02280b7028a22e407a88630f61357601587ff0e7a015c16782c31b9e391c0a28d4e8fff097c33f8057059e00ac161831f0ffe22e445d88630fc6112c2628d5d051e014c03e81251ba60a2407b8dce9ba703dc6e84d5d84be015c164802b1dd23c042c1828b024a55dc6af47ff84be1ffa6a7c43b06ad0a3e1478d5b05123562147c28f052a3b923e8c2c31dd23754726803f0fa1210612f873d00ae0b3c164802b05860c7c18e8841193a1c646a782951b9e3bc40a7843506ad353e7268f3930c63cca64ec2c31ab2357c6a38d4f11a301148e948418ffe22e443186ed2f3d1ffe33f86b68e7b19fc02b82c900561b7c1618eef31723cb4022873d04be0a5414b82891aca3d84783802d090a1a7c18f8e51016e051407a84c52e5a5e7a39ec6df00563bbcc5c804500ae0b2479682c3048a562cb168f610e7a3a0c7b3837705861ffc40fc0370dd6462a39ec2c91e5a58b47b382c3008a562c7b0824506ee0e4c79f873d0fff11ec24280351ac91cf639582c91e5a19fc16184a51aca053c375835b0e7a10e44688f5b10825562252c67f005a635443388d30dd61cf202bcf17094a3c7433f805708f600ac77386df05861ffc64e8f271e32207c1228247009200fc3478e7b1aba52bc7908389050e06f45134c9d85861f7c34c881f04920114c5c47ff9e32097c2528f1d0cfe015c23d802b1dce1b7c161881f0ffe1f7cc1c98350512) (ReplayFast.packedGroup 6 0x226425a84c7138e155c86e47f9835e107c10847df9032041428947d1a89a2a943e08ba30fbe270c1a38429006a17843f98b9f0c5e1f423f9c6e90a8e508a3efcaa50f822e8c214862b129a253c01a953b173e1c1c3748f63080662049a98b172efa238201ac7c5171a00d43f989c3068e1f7c5cf862f0bbe1f4632785530fa11fce01a87df26f22e7a3efc0350f8a2e343e08ba30dd21f7c3f98b170f7e2e8429783370e4a231443e9221267a16849ce47f3806a1f045d18a350f8a2e34bdb81db15491f7e01a87c117461ba426287070f8a2e344e183472ce900d601a8a308fb30d1c3e8c71306ae3ce23e4d2b10f7500d698787c5006a454c07b87c10e0e1f443e489bd240e2e3a3e8c707171a2a9c4cf8347155e1ba4b3a47c981ee2e345d48aaf139203541a383571ba900d63e28631006a2e5a3d8c547249500d601a8b8d261e18c4383862d0c2e19343d880f7171e1ba494f8f7b1bca27e426685cd3132223447393528f634c3c5c7864d261e18c438386e91ef614bc5c6930f0e0e5e645c84035a61e18c43838b8d155e2a9c374864d2c42267c01a8a7d1ef614bc554926716b60cdc1d7894a806b4c3c3188707154e2abc374864d2c42267c3df803515511e861ad93fb1ba900d62978f7a805700d401547438ba64a323a0cbcd28f51cfe1118221053d1cf631292ce8cfb224ca7b439183b6040c1c8420183b64c348f5820087cf15dca5141d783ae0f9a328cffd1f1a0e047f7429b8c460a6a1cbc72f072d169e785827d1dc916261cd94f48b07160c8298ff504c23efa2c1c5831f5a09a47c8458384c609d47f4451b9006070227ccd931b0609846bc44a587563a02241d2e1074511f601e93a6876b027c955911d039a06b4a6d43b1805a5e7a1c8c33901aa361a1a8c07308d6041c29a813f11921442156cff704f23f9214dc5cb0b010a4698a8d84851f157c282421f83b61734890402b80562a8201ac17b0069058e08297212ced01fea7a94cd0489018e2e88071066214e4083813f0fe21fcc43e88a729b1015e3129794806b05f45c3402b82fe05ec555400588ea047a001c047237900060158057059e00046e780031de60b247748eef0586001477a8035028a391c21d831f1dca018c38c8ef680c70a441a940358056015c16780011b9e000c779804705923ba47778c97192a0b0c8e980f701e213e488180350f3e162201ac3c32ffd00060018057059e0b24161803500023cc46ef8f4f008a62b47bb80631ede054c03f8e8502c60e347a0843b02ca0d6c12f8295076a06f46b441639e9e0b0c02298ad1eee054c03f8e85071232d465998351ad207340de86ed0dd6290c52484f30f3e503a03fc045315a0e6423e406385860b2479882cf1bbe570c38c8f70800300d402b82cf05920b0c34d804d22ba466412698ad04be0ddc1c680631baa3cac79d8e7d1e5219f4395816500023ccc38c8f3505320a346af8f01037a00a452080550fba1fe403f818508f615e4b774001809a0b0c34d824d06ee457412f84ef22da4f54aa0858308f615e46af81250e7e06f400087e311a9018e02682c30d3609341c6915d04be62b48cc82cf1aee058c10f80051a8e37646f48dbd00c6375a10fcf511e863dfc6b580631d0d058e161915d052e1a6c6bb804d049a0e3412f98ad23321c647448f851e8a35b47a98063837a05941da40358006015c16486df058662e47ae8f2d22ba0a5c7b080050e323d7a002c15309de03da001c06300da00d439e8057059e0b2401582c3051e3ba46e795571dee001473b81cd037a000c77282912392391c0b18ef502a663820b1c053005a19fc2409803025e6122001c0031cee06f41678dcf05923ba4016867f088e10fc02a826f02c63bd424098d73005058e73b81bd192e3254161815302c63bac10f8efd2f561f441c48a44843f1a2c07b872f09c613ccbd987a1043e185400583c722bd058e13781bd02ca0dec0b188450535000e73b81bd059e373c1648ee9005a19fc21f82c306ee000c1c8868b1dd605940b1884510c2600c77a815301ee1314225847b252a3b94137829b85860ec20b1c1631c8e4724772826f2f9d000e1678dcf05923ba422382c32f560ab422397ab06ee39dc0de82cf1b9e0b24774802d0586219c42887fb0fca0614001829b09061f4214dc29b0dd629e214dc3f10556297a002c03500560a3c77b8057059e373c1648ee900c61cf4161829b071e0e7477e837705860b2477482cf1b9e010c8e98e4700a60014775872b06a26384148831f1dc90d46021802d0cfe04940a98ef50902600c433885111a61f9403d81b93196065a14dc04323a6391c0298005192e00b433f8447053606e40ce85790bb60ab442887e506a218d492487a11d86120e092815300f6120477a4351880610d4bff42ad805a19fcc0187b1089d058e10e80b500a61f22002c02d0cfe10fc10e801902c603c40a281531c8e3bd405a8053000a600a14dc043005a10fc10e819924be06542bc84c50032058c22780f110a2051472380b528090a3e031802d006a1cf433f8057059e0b24161828f1e6a378c7a98045315a3e1414d9199073219648c3825f05123c2c87f8f4506fa0ab40cc925f032a15e42628163089e5f3c43042ad9ea63d147c2837d00da111ca578bb109023de40a980f701e213cc00c80f503390a6e1618045315a))))) (q (q (q (ReplayFast.packedGroup 6 0x6162079760815f2c540c289d90c3e02bc0d4c85b248e51620c2ca5503c2187c4b3896b065e2ccc204923b085a101c45088a3024220249079793248607dc0d081a9035602c40b9802f0f9e1fec0c283a916d602749eb44078c3e1f34324432f8c3e06bc20392ab17da173c32388ad254a10bc19a832f13b225345b547cd83c2153c29b85430a9227645fd8bf517da12dc895925d01fa0cdc203924f1665042605881090f99254e2f393cc927317249064933833a008c0d888d89243042cb48491b8c3e2c72486d249073e163a483c393072a1652480c17d24091ffe31a8d52802f005c49987ff12b61f1449c47ff927225943e08979123218ac3ff47df8a761f7a3ffc4110ef21eec479921126a61ec43ff86df11fe42f44b0420383b6080a40cc7790e2f0694c2e452d8a76206200bc52d002e25c2053c0011e6d005e48087171242254c47f87c112ca19a43318e850e1a25e41a3800f002e60c44b0930f014e35c4483807312bd240638b897d0f8a24844bd8e85121a24040078021003a005c48d8d691312065c0be8e4492fb14b44c5852d124225f420d81e90e2e007400b811d04251c5e29689650e2e24e43e089791d2f189c3ff49398a5a25c238bc9710bbe49ac4b0452d9242254c38b893912c22594296861b1282548420294b101fa3a1ebdc92f6928314b430d85990b4219149e7933c927703f4bdc49398e2e24e44b285138a6e144a49cc9651276250449c852d18a23a1c49e494192ca31444a04e958392055a742c1af003a005c7424e898bc612b2289c10b0832165c2894c518c363142743d437114221f49e585a130d93a1608e95e09c8b04744b281071c891c5e490871712a539eeae886489bbf1064a3a49498d6a252238bc7171cf611044bc8ddf2a5e256c3ec896c9cf71c5c9bb89648e2f1c5c4994d618882003c01085d90c6649246b087c98c66570238bc9650cd2198c38b87c91ada256cadb841b120e52c494080fd3015396e29b97b88f9311142b995e312f2005c331825d0ef2103c7b68f0f1eca1f2418883c11e4939363bc973c9c93187c9674e4782e61cd44164e15a4021e5a416c82d2685381ea2093009beb1e0420587c89bcf14dcb764de38eb606526f0d4c928fa575a6efc7c312f125063e189409b7b186c6de453d8b9214f26e9d3eb103a23e46da4dd19d5e3a8c1888e9c9a8f351c74a837d07023a5a6dac4173139248649089071b6a10543c0800f0042007400b89710f7623dc92392812bdd2eae5d58fab1f3e0b1c6fa492192422594334801d0cc6005c47f870d023a041c72c493f870a3cf249ec441001e008400e8017127a54bc49f4921973a22846da896512e214dca1b89210c86577425a895f20ea2582490c61d124136f625a95dc9b6b36d43e2895a9b6b102c33486630e1a0edc214841f1ed935ce205989c9243187c4904933801e008400e8017126535b60078021003a005caf749218882003c010801d002e2484a97892a9ad3110400780212992575c6b0c7550329354e3c38d529abf1734b354d5d8eaa21026a9c63f03d250f26a7c3f528bd21062ed88409a8f3a5474d837b06fe3f1a65ac2992f8d3276b828eee988f076ca224bcf883256a22fbc5f70bf21a925d8c0eb012a05825d5cbab05a20b2c8064bab9c2a0b147034ba99be2380c1668e2c827b04f43224ba3a9f24a8a5d0c2f30b112e1e31a9248913701241cc82448d0b0e1c34246778cee121444d4b1da50205ec9fe4b1b8d325e1258cc2e7071a0f14aff4b1785be35da557c04904912aa630e97cb286904a60948d46954b38446f882c51c0514362358449096a5b6c94d850c9543491cbc84a7d83224ad252fc73b28e52916b4a8a358b324d82516c4372f7527e6a5a824a939354d476549c79d0606f46b249c5a8ce0af4333837093871a943ba49bf853a514415349b1869e10f24a7c637257925360d793fe929705347be492f8a6e4ae2496c3370f910e462a3839091ab12bc25584552359234e131905487771e041dd48d18f822e5a464d71731321a0cb5848b18f021f2244cc7131ef9224e004824c90cf5e0c886485d8c3e5162422c0d52f4a44cc0f848418322164a401c17324651f66bbe921c8fa30644c4647b18a7621023d0c75524f1131e910887d0a765d8a01ac7c50fa200d45c684c70f421f643e0930f0bc21ec431592e530fd1ec698780f713921ec4af5864f175614a442047b1a61e19343d847d98f42131c5c6930f22a6158c96f8631065221745cb47a1898e2e349878aa70f42454c2b18631155e1c1c3748f7b2f3214bc55447a1933e4c3c5538b8d0822151c3ef8aa90aae0d5c42244c79546200c98787d903b21e844e289b10c5207a43e084c68f431f64401930f0f4206bc58c87f30f822c723d0cb8d0f42616c9fd47a181ee2e34c2d85c70f420d6cada81e930851f66987880310ce14a42ab88930fb22e32449c9c51362271c0d7820f042203f4202949f110623d43e087bb0ef22722433d30f100603dc2f0864f0c621ec44de8779171a1fcc58c81af04220d1c20287c88f6327243d88ba89007207c4014845868e3cca420c4110fbd207e0d792aa9007454c318809f261e24bc4968b1910062c6c89383b50bb9200e58e8a7d0c521ffe29786e90ef24d4cc1788e0898f26fc4e280f707fe2724383967d292a1dec6958e3911d6) (ReplayFast.packedGroup 6 0x48c426685c5029200ac018804b03aa3f92018c571029a05240a286090bf21414018868185ee45ac8ae8297095d00c62fc8145029a18242829543193613140a481250d0247243ea8031016632ec64a82cb230619ec13f90fc8fab00c40598c4b188a317416580dd0fd6208442183770716315c7a88c628d03052462480310bf205140a686090a0a550c64d80b3098a049466087e71f2611ec64c8055029a049465b8c950faa099434047e78062550c64d80b3098a00347d08c9900aa32dc64a87d519760994243868181ba1fa478b402b899a17140a6814502921a04006802b196e133c65e8ff71f42330211ac543142500ae2e284cd0ae2596401582350fab325416582d71936550c65e4235846a32ac66082e127151a062b895f31f2508d609281490ae2596464d814d195628dc0598c49192a32f4013868101ba1fac3f387ef104220bc46082352ff61f541bb83b7239928de05985712cb25c1cb458ff7001a009423d91c91f4203743f587e119323184670805504ca01f2015c5712cb205343068609069a00acaa197070d26326c0038009119a147c0918211086a2e3c4c6c2cb19ad00ae1a6834f029a05242b89659131a28dc0158c48946f15c4b2c8cbd05ae3252015c34d069e15c4b2c85f9029a193c0a48609174e2d6c29b8549174a2e7c28f9689095e55140259233190a1dbc21d8a37074e00aa4c6cc5b19b634f416b8b5b04f63452266c14d0b8a133465b47d98caa3332266c5c5246205140a686090bf214040a484a90c9e26342b88c49196612042668c35183230dc61981150fb22d2a4c6c5c5246205140a686090bf214040a484a90c9e0d3c1a68c4919661204266898d16f22e7c61b8c33021e147c6c895450002326465e82731f4232ea918c14518cd1d163a28732a43b18dc282520f828a52da1b4c3690e6548360008de51e460b2c77c52078c664af2902c5d90b8947ae319931ca3a71a3c14b86c6a39718dc28043018d2a0c048cc44d98be217cc98584d8a37b078443c51af8eba495a8d5c30920150c7618e8f06a33f3b54b26946287730ee479f518f800e4e928c5c0ed0a09460ea4680dca0eb150cc0f94949b0b41d46c25169830605ec535516580124e328b1d7e3263545663158a3b0dd203544064aa98a922aa289cd73d0c8944b635186c6a24f03f49c0512382fe2b82890c68d0d164922876c0ed26fd430e30f94e29747153c4ee47fd9746187c94543638c3e06a60d4924082cb059401787fd06c542f64389455303141d683a8ffea1674aa40e750b182fe284a84dc6a908f142469d68706a0eb09fc7c74f458aee6132643c40b259132166428265190d34e67a28d391a7941562688d1ea0a71ebc9bf5039893a4e0a69dcc931a8615ec69d500d8c1215c42fc965922d6126c2824573844a15d42b986d10d2a19c2805c29f055a2d6a7fec6cb0d221e8c3814031806200bc6424ff78ae216cc2d497072d1601042574f45899a3d127fac47b0d8d3fae2da87749fd315d42b886990736460a7f2c5710aee065a7e3c26916c53f062b885772dfd3efe34c87749f5f0104b834869904a21a48cd4fad88f602b27d0c6a11f412276434889c9f4315d42b9868928513e7e02197c09ea31ebc7a84f938c1215c42fc91bb08c53e4601d85730aee02dcb604f8d991a06f462b4c4f989e06f46434f8b8b5258927c2c2c3059238148cc8dc09c27418c70982cf20153dfeb6395c7058e4082705d6c720ad37de6fb82d105aa0b1c7d04df79bd637dc1628e0a9bd70b241698dea99bf0b4416a8cde9eef0b0c1ab4f71870e614a7b7c1db0ef2446a69cc4d11a713d4634895e69e8b133c69d48958b9622527a1cf430a8e150c4f84f4393de153c61b451d8c7a16cc28e86149e83182428f4ed5a16243b474c83871da93c9e009801902353c9638791e123953c8623d941c9e3b0f5cae74f17804e04d403e4f158f8e1dbc3da4f1182d6065a70bd0391c2d3c3ebbf864a954b2a947878fa7058e3e6a787c2d105964022785d8b725251136242844c9e0710448964eff8c4a5e9a734c0b72fb510262048e689de70ce4c1849018b9224025d8c55f17613b9e2e698989dcb17548ac47d58d021f5229ec61b0a79113e343844e9db70bac8cf468584f61a1258cc38d16313a76365924c9d37050cb2f438d871a5e8a742c61f2fa9391685980169be3572400b4dcd85ea570a177c2ef2d95371e18194fa9b8b031cb4148f18c6623c2066c43f0199369e31a93bc9b4714ec9e340838a5e020a447c621111d366631194349b27173cb784d89873201240ca444f8072113a6abd46f04ba019c8c74293852655fa5f6c5452f5d2c760ed96a2962b00eca01498b9f8209cc7c644f985a60b546e7426b84d609a427c49898c665cc24becfc305aa37c2136c26d12fa448c14182811b1125f61368d831fca0a147fb426d92fa2624135826d1b4526264be8d9304e641524bec26904e209bc6cc48d38ede0ab615688d32f6209a41388fae855b25f4156827504fa3faa4becf8d1f160a0c7c948d384c2099c469497b8c7e18542db82108ebf195c3af4965844a002400e80c122811f3e9d987ce92c3426c76d837b2185257e6d38d5706f6367a49fcdc71b9a0df46e247fb8b2618e23e7c21303ce0ae23e6c37f127d101eb59862f261e5692197c61f246106ae20d81152961)) (q (ReplayFast.packedGroup 6 0x1b943e953fdad4617ccc1653f389de0c3a0d1cacd14aa06640ef861f2502228c404921118062edc5ec81a3115605ec2f9973317262e661f58e8283bf2fd43e181df159a29545ec9281115a4a941f88be50e9e44ec5c9840f2ded077e56687c314aa068e94088ad254a228c404861f0ba225ac5f28967176e0eac0bd945708662e640f881f50346069c013813303be61ba9f5d37316654f5606981f0a7974bac8855223a446190a1b1c9d9081e0d8a9e3c5eb28114ef61a392a6a5df0cdc8e2416583c26064315934310e251749778164a76f1de4496c40f12592dfe3768b7ea75b43847e682d71c6d360e1338d82a74f0c3c18296d72c694e969a0951e9b8b371478e538dab1e547a9bbc3f52a392e760c78e1a90eb2e7447047918ef2189c37484b5305e21d447087909293174c03b8948a6db371430a41cf8bc206bc0e7535b8c5e4af2032c0650b66185428e80c2889f18bcaf4984f0c29086610c844ea67b18fc1b8836d2eca1cc4c484b5ba9020c145ad5169ae2628fa891d169224628227f7cdc91da60b3c7534e6ba0360c7c7354da5859e369274fce9f1fdd43265b183ab1451427ea5684b726153b7e758905b0706410a5d4d0c9213e0dec76f4843908640845d482cb1f854cae00b863d28794bde95c94dca0cf419c16290309fbf15c4a5c970e9f734bdc7e54fa59f723e941698f709f730de41be8fde9f4b37bc7d282d51f71402e61a900a9f3353847cc531b954a4c6c3f5532999ba55f40ab531b86f20df47d14e439c860e0c711530b800e004407c53018f0e0f9297dc5fb0bfe032297bd029058a417a979ceef25cb3c641628f2ca5c3110c222851f002d4b7e545810b15f54b4620c8faaa59f1e1cbd452b581764ad215fc0bb057d2256a3282488c43188444a52c98036564a94ac415252941168338e3d058e40c2816d04f1d660dec8224cf399e633ac1638c729c27384c964902d058e38e2816d02d25930b541648e04a573006400580f8a56b00ec07c52b187123bf27cdc571310d0036006801f03393d4e7cd8f52a54706b40ce41cb83965f04aec529f8026001c0ce529b80023d5294ac41916753e9e00b93049ea73d4c7d35249808601146a351058bb6401a877cfbb2fbd408e122889b1c353f4e0008f231fa63cda791c0011e453f4e1628ef889f33f4c27c8ef905a237927e9cee92de637526fbc03b162a3f4a61acdf71869405615c93b32027031410750078c6a4cfc3a08b868b2b18d42ca4f7f858e3abc75c837d1d613a8e16a90069c1b3834752902307064052706ce0d1d5a0dec80c4e0d87120df47514dcb9d420b546e04dc3a026383416a903e9127224c16382cf1d69224e6e182c91b950aee15d82b90cae224a1c6d105071a0932705cf7f1c1542d63a09248a12b425485a837d21dd4a4e20b80569bff05bc0f74c35986a37b66f682d72d9d37b66f682cd1bfd3e6eae68f9a9f4737e41638fa2a373002c0b791b89f373e6c1648fc293930b4ca9a962713914a361698e2306f238b2945d28b251a3ac41bf9042a51b0e141bc8eaea5173e9ca9b8e92a49f006400580f09f7700247dd523b81764772667c37d199d48c616a8cec92fb25f47d351cd87163ac41628ea4a20b195c32c9329057d41c63479198a013402482850478d3250aa804d07106fa411a7b9c03f04893d4eae590089e0b0ca409c812d1b7522ce7c08f7308fe3dea423c70d1f0d169e21d8f36863b0c742d38f04863b0c747a982631ded0c7613382711dd9096e35a92d0845b096c1fa8349087247341168f192ae62d84a588cdd0639208e2a7943b22150ece30e939d0e4a16943b287630dca1b8488288b3076508b6161825b06ee0b8c1fa8ddb05be3bbc1168823108e3d2c21483b2a40718bcb4c51cd84b60fd421c8f5aa39306440e651a183d20f8a8afc5432446535a7fbcf3f22be3fdcc03800b2a71460e00c950ea2bf3cfc87f83970cb2595c93647e79e7e1f9c93691c728251f9e3f38f3f9e963cfc1bc837d06f63d9c77798611d05096e21c825a9fef601cb0b94129f6319848d0425b8692096c5ae4b67918a1c921f0c3dd293a0f8a12dcfb108760d247fb94ab04b60b7c1ee953922bd096e7d88ff708760d240f494ab069a49b4a099539276e4acc1f082e505c6183c6ed825b1522141c4dd80d516cd457ec03926d02d60b7c8c08049298206ea89dc78721fb18dcb9f501191d6203c0f84ff788760d24ab98f5a8fcf3fdcc03915f00161f9a7fbc0492c9a3f9632c824a9f630d245b098a49f43153ca35484f83c2213a78bcc6316dd2d8620a8b609c3702440e64d3d836244ea68ac3670e65339e319988e99c3157c37f850299b71bfc31b9744999b041c9b64cbba3f605cc0cf8870993306bcc0e932698c7318c5834c85ab722a62631ca9116da4bcc5b04c61813a0d3cbe1829d0d1e0a9262dc5470dd21362625c007069e08f44df4c49896e4bea61bc0a1240530d66fb8fb120220b2c70d4ba583323c441d14b9f857a50c415d81ed0c290f7e1ef964296f362acc544b4baad228de6738b2a90872ea416782d71f35208637c85068fd71fac410904d06f23eca410c38706fa3e923f5d05b1f4e0e0482147e98c564d6a0e2c5d311b620140e2848a8fcf0e54b0b47d58cfe00cc225468181820472266c0411f2500c634a82f71aee13b4340402b8b8a) (q (ReplayFast.packedGroup 6 0x5d60ba88c9276e25d493789e3259621544b98b3c92eb49bc4a58a6292e705cc8fd47b1a88a61121c8d83d004505d69db817529322eea0bac8c9310a4d249db89dd068e177c214897502ea0d6459b84110f62076c31d8b6f084a2ffc8288cf50722040c88d96492e4a2fe473287771fce0aa49ad826f03da596c6bf417593ba25d459b87b103b625cc4bb8bff2dba0e4491e9397103a214c4628bf111f215340ba44c78a76131c5b34975abee0d1c2ef842923ce60cc0d791fb080a4f340c6806d12ea4c3cc2d94d106b2375406a8bf892eb03f461c87f1098e2ffc4ba89791f7d30e61a39113027e14a42a6986b0c5e30e2971d2e30741528e2cc88f3273952660c18854a8eb154c3895349a76e252c52c52e9a4ca1dd28d5c62f061a141c282855d22d54046069901130593bfe20f930493ef49bc53147db8bce49ac6f884290f7e565c8f3894d01fa337420289f717f22ffc5dd8b6f2f1a1f6c97449f7929a179cc40881f279a19743328221044a19ac0a489f70e021b1c61a91aa929705f442ac337081e24b442a842e91934edcc42842911920cdc4a592ef166d252ea9d8bf90f7e565c3898bff1e7214bc4a548c9b10a4edc2ef862512e625dc52c85cd081e526459b81db2d7e3bfc9a4947530ba1d943b18889119152663df871317fe49ac5fc94990a5e2fc42b18f7c91931dfc464549f8b92527619b840f3029523607e8202a4171784905448f8d6a123aa37c6fd2a9d517e2e4981483a706340e940ff8a6603faa2cc62f28af154c98e4fa7822a3e9a7b3ce831eba15ec7b350138e2a553480944e389c613cc30a5415802606b4a0a4a258b9a2892a2ac17330e55146083853b064e04fc393824f00da59caa22c60d041d51062ff820ea87b0fcc1a9543b82aa140aa1acc63170150a60c194a8a523045494854258d6a1c9aa11c3ab086525262998948a82f150c39253318dd21c8a7dfd41b0232008a5dbc4b50a5e18a40f08b9b0f022eda61dc107313d2f66088806a815f2f640578c008a1f1c9446288c710fa4844998850e96670fbcba644bd897a1b720efcacd0f86077a4b5c5e5013e5a220efcc3b03be56dc599896b1f7d503ea678306a81306c40ea5405ad2e057a9d7c6ed172d4cee0c68e1a987730ec5ec480d901a07e261dc7c318762fd4c118c02a41708dcb5c4e158f0218a470a51598f2e3c3ea1288e09c2b473c3748e1498874ebc4034bed9e663dec38d8f78872310641c84bb791e623d43eb88832cc92e4e01f830483bf1f143e181df15fe30ec5fa8a110ba22c0437485430ef23c3a53cc3ad241529de06a8bec94eb582c2b441df8f8630ec99d81df172629dc53c8bf50c52150c53a89d901aa316c8ac4a7597ea06ac6288a7497272e4c99d81df18762fd46009281114221f4a0289d918862edaa02c41b296206ac07e978d17f52e4e52a8c03267630ec5fa8c012502228ca0288a711960fa40ef841b17266254b9589d8a80f2fd49f5c0d506722fb2621c17b1089077e9f581df18854fae9f58c42a80b48444049892988729dc5ab81a518854cee99d8aff1422174456a8aff18762fd497594d4a6772f6452a92f918014b1e0f096ae9887310c3bc985ca56f0e9418581732db130ee3e28c3aa50b60b4b4787989877131461d8c00a4e72384c16522f9eb6485621c8f2ca27718acc1692b72d4544e695b982c9f7f1f146004df583c6446a623c61d0ef644e261dc02115992c2eae988a12a96166c2cc92c69543027cb4f4a45971a05963c0841530ee2e6a053c0a71012212c908841502c9029e45188f3082a2912010c0a7004202ba378c33f1be900865fa80a700421bc2516c66b0045008601089d912db187c2a7832ba5d61922010c7c30656254c8fd894d03fa179c1db802086574bd45994021aafa25b419581af202a00f440f8401048a067400f80212baa4d94bf38115028630ec4d8c58316b525b64a991fb007a25341db834d01da0cac0ce94ab145a57524b4c09f2bb525160998f2a91530784b5146f1814e4be452a40af815e2f92053cacd014e2f620bac337081e1ef40c296f70f761c9c39287630eca1dfc33a86f081ff042c9a840a781fe2fd44d88175014d171e30f8337081e22a21b1c3f32275029e99b80a707e22a845f2832b13b20d5c5c9833d1e590cae4b6896931022cca053d337014e0d8c5f240a797ca251458583530b8e0cac59981af221e3cb41e087ab014d25161f9913b0ede0d8c31b86ff0bce03b4b7597670e262edc4a28b0b929a2cca4a2c945075242ba4a2cb0b128a5f9ca424bcf81da1bf41844b6b8d1e3efa550c74f227526c607f95b713622cca511c55f013e03b4bf549b18f8625ae0ed861f083248bc3bc8c0292cf2a84475481b87563b123e9c40f24290ece451979683bf29e451181a38c3e2f3a0bac41928ea2284bcb859b0b32206ca0b40ff83be068c52a80ff180649cc5f2410181ca4a1207fcbd914aa300c2e89695114e232c45192111142488430e8acd12ce25ac1f4842906ee1de46238b33083603fc12f89b113b260b419c854f07662e4c9cf806d069208dc99d40ff959a18743bc8c471666106c2e8969511464844450922112ce25ac1f48b6b305a1edc5c985a50ec61d9407f989513b103fe19985d12d2a229c46588ad0fee229440280710a9e208c0a081c10e4a040407f802f02ea) (ReplayFast.packedGroup 6 0x8b611683ad1e95532e1f5841b31294e269c487429ad34dac3e38d6900ca2caa6b4cd69298f01945d74d699ad201945f487791abe52f60328be49ad3490431680651ad252e44f2915313a5279603294bd13ca30643df8c1b0f2314bc3c854bd80ca52f43df89d2a97b01945f1806511c62f82a5cc0652d66274a6b4c62b00ca35a4746c45f17c135a60328d6907fa3a347238bd29d1b01945ef8125037201cc746873524f211f46b24e8d82f601944168bd29ad306e42ef863b03d235a4b4e806517be05ec039812503721c4c746847d1ae152d62e69446a6d74dac3e1936b29471f0462dc06517cd20362a38c5b1019527e39d9306a48301945f447e983061ceca2387e929453666a238d990b324904470536ba6d6527c52b8b35180a2f6c31591fb02e62e6cc3388f2a93b23cc404949ca93f527c9b58a57295356dc59a549fa6d61f1aa4ed6e123f54dae9b587c500ca526459585e107fa107c03287cb264e17fc327986321a210545e9536b8f8a01945958065293252745f485e124d61efcc1980fd23ce1014032877917c62f849b5978ca93b479c20285e100ca274c5f4862b0ef2117c3dd8be111ea4c3cb4e888317be30ec5f1549980ca2932a44c017022a3912a2dc2ab17b550b616182c5058e3bbca168ddaa0a3034c8284ec381ee18cc761532fa83a0c3a8f4c00923d14c3692d916ca4ff1de4c16523b81b21bb416d5225949e112452852178c4a18a45fa51f1ad56057a3e9d2d923e21f4a8f4c4bb237545de97094bca2a31d4ca8d48218c6e2082670c0ed19c137b66f68deb85aa37aa226c679089929061bd8a40a25b0bb491d47d589a21f5268ac7891a291d163b38744962b050c58a4ee78c4a3b9a570c1df15c108062ed8200819f009c0674b1d8cc2609a351c6550d45101e2b08406876b11041da45178b7a145a520c26f148104b63158b1c8253516cc25812d02513b9677281cca16746b42574d87820a361a743d103244937868f1839d24a906fe03681be98074cfc6f04bfb86ca4d325dfc1931311020604093e896af0eac0df45398a723a1a592d4b9179a0c2252ac1af245642ca4fbc3111e0d21569e88774909f0d2cb7c47958ede0c720bac62b109d01960ba806524fe1e523edd1a728bd1e569db87c1166d1bbe1be8f288b8f02848f44175b10a01940ba85c68dbb127c89645c797f6171c93f8b5689b720249088795261a1cd48bb44578bce1d540c887d11aba0734867949887671b74bc585fb265e495a105c6ef01b25b44a4485f109b508060c78988815f4c3410088090b360eca032cb250f822c9405781750852019422b820b26920ff420f840f1eb5115e0ba80af164a019422b93b713ee49bc42a817302f649e43aa8bbe88af05d40578b2504171f6c032cc0314aa4d24316870b3066618c8f381af0ae207a431f842900ca52a410540658c5a580c2b8801730a2019423d845730b652748be835904963714c588035060e0c241e194ca80cb614400b870b0c5a15c42b388f126ba01948a84a5598064edc52a8a59242e2eea6b4cd69293d445ebf09116a29f11cc8a74a558eaa295493c406580ca52a61e18f64a93f478cb88949d8bbe157422892550e8e1dbcbbc945e980317643aa9888964b02bc0ba988517f627646008021164a5e92a4cd5190ee9517e2b888f10c66450cc08537d8c52276c22f8c04a6bb1da4932914326f921e695e878b22864994b8e445988b2164a22fc0d518b621e2057c175015e1f049bc845f28be5a6c3df935ca8bf05d4057845f0f821f6aa0bc7131ec94d769db8bdd17fe2fe45f8840b298e627260ac75530a91f6e9db926f1829117e3e0845f276e1f6c52c445f8f8210a4601845f10aa24b40bd87791775117e31f85df0f8218b40f49379282e1c2cb4d87bf0e2637c43aa93352bae1974890845f1f0e4c140a6935d272f170c3ba4c03a76e300a057c175015e62145fdca5514711ffe3ff83f117f5485e0bd83ab081e5c040e14bfb8eaa07a42b8863f0f0e4e5c31a952f232a449252ac17310a902be2148a55015d10b61d581c3a42e10b42d2859903852956a2f8bf52932300452a88b117f625064a0986ca933517c5fa862918021744a4e545f898a008460054178ae25b5c8be4a2d835e48ac31f81e90f0e22c4bf18615145a130a9cbc78703d20fc4acd863f0c6a07a42b88a392a5e012c3a685d906ce4f84a0e917b2dae499433886b90ee94d6e011818927e14d260d78a7ca62f148400b52e38dd2505a723d1e31c8e4952969c6f72a254b2e2af977aa4a74954363516fa2f61c0a295c44722dd14362e5852b0a1949069109360a23706bc91587bf002e446a8b7c4b309fd446e9548023031a073a889d2e30745414606c89f49d9f0b5c6ed4b25915a4a944ba47b1835e18fca0d8fbf0f62008a4bac40f2481252e1d792d290074c5c480417582ea1f0440148b1822a60ca401c6251162200c19b840f28be52649778b24916322c42e48625293922c60ba880312964a5419b88b125de2cea4a5c429084a103c1f8874f0af221540b983a712ea45bcb2c8ece9007252c0d7880310a9399607693e2929718944a5949f14ad35fe04989be99eb1aa48a34c39836202140ea4b67889213524f1cb5128da2d324bbc5432bf50d9e3c3876706ce1d124bacb35172a0cfc8e249738c6e494a464c6df2df9)))) (q (q (ReplayFast.packedGroup 6 0x27926e7c2c324e6528a4f2c17b00ca279406981f1102223b493f8be893cb01944f694b513b11d063e2862d02f61d049208779202252e495c915313c91d060328b2b03b63fec4558779227109a603282690e8235a63e18d689b1318cca614741843209a45dc82c30f8a100a16cd6d722dd09a613487c303f609a416c81df0b9a1f14a238c0485b309a43e1821903f609a43e2817b05b2301459a862b0ef2076c0fa881111da5cca1ddc2d51bb10b6610c82c3080207ec13487c502f60b64a668c050ef230144b8896f083617640dc82c3294a52c437583bb021a373c98280871b1226243839628877740444ed42d984320b0c200826903f605ec0dc94a52f363a046c481951dda010c1688dd884d3086462d82c30f82100a0fdcdf30e823b4c90b8e21077607ec10c82d9129a09a216ccb6d04561f0c602862b17b65cd419d86eb11d220e4a2d82d89f1f3dcc12280490399388676983bb0432215616187c308010eee3a08ed303f6086490b95b7077609a62f382c304d222f404e834f27be4f440d889bf00922dac12642698bce0b0c13494f51ee648b442a42698bce2cd420c8e2116da08ac66b822b21023ef47d4964904d23e3a710c4391f9208ac5b643bb9da6485c3a081fb0432179c1618e21117a02749e883bb16d646621ddce210bce0eea710d5b70586408c59a843b16da0cec115843725a138163bc86eb22b1373e1a7841b29624c1404991a493d30b0c8b347419da61f0c0fd82190e82373c82889e913b5373e0fd82190e82414416180f71b9e485a6f9c1fb1771373e0fd8b351da607ec10c82c3035e56dc200901528b638123a0c1fb180a086460181fb13b6485c76981fb04322ee4069862b0e82077c0c1949f288e238447585992442203c9b081f9080a07649938b348e83034c16182010c661d04a548401166a179c0d78dcf23f637cc713924506f238824f4ce8503b627a23a0c5db267e1d0407a521783f6295a7a7c555096e5b7c95e4ed383f6316a6e7c63f1d86500cc4541fb8f8a07ea61dc3791c1d1fa643e8c3a83f708643f487c103f534ae6e78de9241a0e041e28dd693d33d3c0fb41fb858601944f4870724e634ac5d782c3080601940fd8c2f184a060c06c8ed325ee38e20fdd21703b61de43cb88eb101e01945f28be1030607ea695c0650586100c95c92730e0e34acb368be903b6019431587790f2e23845f193f717c14ae61618065284127a603289e92a7635fe5378c038ef260b46ef88e094cb05aca6e49e980ca35fc4e947e9843229943e08c0300ca27a45918b490fd22d124f4c2c30806177c03289e92a7637c43839273299e036495c8e38a99f01945f049e98586100c03289e9284303dc9be87071c7249ce37586ed184927a62ef862f2d3a193c29489e898071f040328b2b0586100c601862d035e580c38592732a762534915870701f20d4ca8f52738a520b0c20189e90aa61c1c07b83572a3d27a60d789e9250a49024f4c06513da27a43bc941924e529961618065147e5084535819922461f045378403288e172c532930f0dd6528e3838ed2a84301943e08a6f0e1614a4942899526f2156c533879114d14a163bc9284a6fb01949be52b9a5924ae497b8a54a6fb034c06c89e6a6d73f4471d82cb205d459ea8f94812dae459a9a5c0e511b206b40d8810087774f7c04e834f2d6d08669b5934b04320eec3e28419292e207447c87c3239e2f429a5c21926960eea5eac74317a94dae10c83bb26d601949a58bc8a6d701949a588190f822f2a9a5c17b212f069420c985d0bd647b27fdc0651b471f045f443bb9b462e547fd90971b4608643e18c052c822ee41dd8bda9ff7368c5dc90971b4608649a587c326d6077c7fd8c04a6d74dac1f5834d0f86179c4b78971180a18ac3bc91cf11e6484498387970e6a1b7c3748bf7040203b492d830b03120ac4499484f9c8a213a9b5c7c313b63dbc602534b9b46295a88cc5510951425e6d18c5a8777230cae983bb11c20e0c9834da38f82368a6e9cc0b1ba6309a743c5711d0d368e10c87c500ca368c5d7504f83b614b27fdc73b1e1e4c1a7a7d23d100d3b961da84a89d8b574cb744da380ca52645f48d7f03b60194315877913a654ec5f086e90f2e23ac407953b00ca4bc40fa8be502e65a6c772452d8a5a50846d18d9d8b4a220c47a939c9aff01947b78be888fb145c0ea421984321f0c23e4d698f822f2223ed4a3043335a43e2821917710c5e0b9817d2ea2077a10ccd690f8a30149b58d690f8a2cd45ca821908fa276c18b834d02f606e4c4a84051afe3b148279165231e42bc9a587151fe60c4480d4d7f8ef236745ed431793b60d344b787791abe077c21b831729124c1400382391afd0c5ea55836d0bb215c431f817b037253347a78d89032a010c01e816102ae618cb249059212e0c5c7fd4f4f9d620ccc5b64d9d973623cc425921122320df4983447d88360facc4a89da845b1c04a8e4219a99e086411694cf0ef2357c0ef8f4f024a17640bd81b917b620b439a837d26fa2fdc3198e472ea2531423e8bef00e636727a7c339209d08663bc8d5f02f606e4a6b825f04322f6c416837d070e42f420294ab06da39fc6c48eea843318ac0dc8e81086e52ac22f8d89032a3bb402582191e9d535ea66979b068a2db2116c43b0459533e1f5822d083610f2a66c3ad16d9) (ReplayFast.packedGroup 6 0x1f146db94d70c563a3674689d2a9af1f1456254cd97362b4aa27c455312d47169b68065238a29fa9b6c065067e0d1c4cf52ff80ca4bfc1a389a2a5ff019453f92ff158543563bc806513462a8c37590d5159523b603288ed254a5a4c53f53338e0e03dcc34531f830a39760328ac89b6f4edc6db41859cba23cc0c2531790ee484499952f7879a4db28cbc53b0f31436e3749216a1ab14ec3cc88c5118e21f491092110f6e4d4c2d096fa9cbb1ba490892169c8314ec98f4db78f8236360328ad091cb14ecbdc48118dda39020e2c1c510ad14ae0be862b03b607d44058811111a23b4472852a9a8b076c3bc96d117c125d65468975135d04de09881371a8904d609a8db69a9736346a54da5969258046074d8f8bc24f326c6cda51b1925d691e885312e90bf627a82fc890312046c74d81a2223602175c6d105d61a5444a418b8316465a6a6ce6305963972222c4451a991136016844ca057050cbf44dab82da0db26c7d0db1b56121486a4733a5fa1ccc8884d7b98664bda222cd8f059635ea221c443088a4c5a7e4c6d11f92227a812c011289d3e4e005836c8947128c02086c71f2654c43514fcd99ae33c41688c709f931e1c5cf4e339b9238cc2bd8e3c931b326c4c68c709b03360488a80f69c6f3f3471b82cb205538c67e49025059638c26cad8c31bb509de13b8fa91b2a09fc8304e519ca235929fcd29f27f1476600391d8a9930b0c15e54c58b865cbaa5cc0bb05d2512aa54c0731ac9519617a944aa7df11ec2b64e519bb6049c7284d7d80b635f29e0c03f2c2d4ec616180f0a70f017ca2d407d80aa01f298acdfd1c4e09bc6a64f43a8621c4c8f0938b1e85481612382450cae51928c9c5d90bc645aa8c6c5fd232543862fe93b0a1af448c51f4ff38bfe4fba7dec68f231936be6c78daf059e35327c6cf8d1a211a8635087130e1e4f7436a938723193d0e35485209b5b15347a14291aa0a0dba132c26505223fca132cdad04ca4c547de4dad9af6098c6d04da9800e4f02240c48121ae121c6d4448188fe12046d64e6b9cd63fca86ed20521c1036e06d90dca15742ac7e68d7b050e3ef2855d0ab04f609f46d650aba15609fc6d04fff84ae095432a8007049136167ff8d84a947095412b80112b3148167e682cd20553ffe7ff826704e635ea7ffcfcd1b5a09947ff50298ae248127e5d0dd1f960b5c71a40dba0520b347e540b18162049c06d514b8dae452c89b82c0a93f004400480aaa8b718fcc515421a6c6085a355c29f0d5658226e7c3db0e620dd2646cdcf054d318e6318a9e850b0114026850680fb009c03e42799a66347c2bd8c8c84ef09dc6bd82851f9909de13c82771b59159e23d8566a83f11ec23242e58d960b9444f8b9f0f0e4f7438154038dae4fde171943e85271a8414940a980b202a217ec15305fa03da9efc49b22d927be2a789eea783195412c51618d2a0bdc6bb444b8066611c22540e180660b5426887d522c20382054c14b015127be2a189eea77305542b640db8cea134406d49ef8a9227ba9d7c69327714e2619b833316ed0d6e161835aa5f7041c56f5241881e490297bd533187a14fc61f52d18a7e27d28efd1df0c294ae62089241882a2b4a88dd11b1861485e3139352a33b2d043748b48a333105c2088c0ea2cf104420b8c06a2b3456446886ed15ed4566375941e988359148ce4ba7974e4ebc620513996061ba457a511b8dd2308a5d3c6eb0dd22e9a840c2d51cf90e6e1cd83992e15413e2f0904f2d3a005a827c5e1301a1f2cb4e98509ff7196433387029da71b643c6462980ca18a43158c249d9f1efc9da4ce9813e158cb66450d88ae57dcc4081e90a1a2602613cce91681261e0008e8a90ff1efc9bc8c2b184a12d4297887e85c317eca5693e7004657e48f882e125f514362f0881f0f7e06bc9e697e3041e01b488d80fd130e25fc2868984976f1efc0328bf5176e309a604cc0910d714bcc17480da49e5b4a2fac0730ba6236c40293888a5715bc773852b0be9132631586e901aa20320fcc17d0ade0784315949511c223ac435880f112207e42648ee690ff1f5c43f88f32f02142a6b4c0651672277c607904f18112796a6485d50c5a591a0fdc1fb0e8201946b44219858644943da8cb91f3907ee769821903f609a44f287409c7300047b149e58372066431a82c32a5e1d342ec933f13c938861688eee9be73d8c7678eee93fb4f748d44741843207ec134874113fa2ee26e7c03b278127f613481fb02f627f40dc8df293fb3b4c6e789fd043207ec134874103720b0c710870724be3d8c6ed86eb1c71388647882c32ede3bbc7fd8f2d1c420b141698f1928c23d8a7fdc329069e5334bcd4ed383f605ec1348e829c73036462049fd83f605ec13481b91be607ec0bd821904d21d040dc82c31d0645949cc8ddb01a641444fe88f10dd65dbc7b1976d31853886161976f2a3e5db4a404dcf83f6086413487c70e831f143a081b900ca388471c8199178e05f49bc8dce9c7338840328741179606e416186eb1da64de45e187071b9e497c06c8e389da701945e587790c5605cca64844726f2082c5e14e2180ca1d045e58779139e38845e3817d202138863a08065139e2f2c3bc863b058615c431692b911e21bac89d81d922de3d8a6f9c1991d052796a6294628e831f140dc8741033205ec0328dcf26f2)) (q (ReplayFast.packedGroup 6 0x78c29692ff17c516769e188c489a717843168191235e279225ac8752e690e76313946d111e22342f788e70f2d0d8652d836114dd0e3e9a9862317e90d864038a208303465c46288e5020a2caa096cdb703021f1409687c115ca4de456e84d310d507de08085028327076c47088eb0242203ca4b81f502e605f43d08db4830319343e2812d030236dc32087c10bbe07ec9358193076e0fbc5c6870724e658a41cc838f073a177c9358b8d24e61c1c32081fb06ee3d1c77c8d6f1f121cac1b08684832704b42ef926b0f8219343e28db707fe07dc3df8193181e3094615887f0f0212d4297859c832704b43e2864d0f820ffc0fb8db70bbe49ac6f8864103f620e431687a10eaa5a6c0c993350cba3bfa41ccbb717c107de3e085df24d618a432081fb1b6e07e40fb82fb981e37d4949890b23d907de0ed87c10bbe49ac3148db70ef221ec374879711c223ac090880f26e207dc0fa80fd019605cc0ab82fb2c5d07e632081fb169207e459c464d8f8a04b46db87c10c9a363c9bc883914dd042652d8109100f574c53388e121b5193632081fb0f821f146db890907de2e343268d7f144119366db87c50f822fa49e885df0c8207ec0e6839d0eea1ac4096926b1b6e1f143e088070c99082e3148b41184e1de41054807865219040fd83ef171a49cc40388c70e45201e908927e8c9b04b432081fb2392177c93581cd031a33a49e8839d0eea07540d885b707325c643e08db70f8a0fbc5c687071be218ec4038023234e5014326855b25ee3f4a484c12d0bbe49ac32081fb0f821f146db83ff121228845378a6721b623849108e6c9213177c9358df10c8207ec3e08db7039a4f440ea91c92e320e641ce818d034206c43ba8ce912120be41a58be91b6e28dc21087c10bbe49ac31481810ef22cac0ed8b3f02b203f4103881524221e5c603c6e917c12cfe2ad814d0e2636cc7ec8e7504f65d6a484c1cd031a201c90595f90046055c06083092b8a48fa403c65d0cca5f64363412d825a36dca6b412d9b6e1f144e98db70f8a1f045f48db70f8a19040fd880707de2e347678db70f8a485c09648078f8a04b46db92170c8207ec3e08db712121e843aa8173100d202e405854d17bd201e5e988070e1614a4987880babae111c5f4887117be17d440549098f8236dc2ef89090a52151c327862f100e301a484cbd30e86201e5f491bd17c11d0e2ef930f2d3a2f940f0862502fa07d4403880b100a2fa45ef8be30e860684a0c481982ca296a0dcc7c115c904b66db87c5158a368c3e28db7025a269c54187c10bbe2b943ef83ef171a206446288e1232e06e240cd23d134d1f7e56992b92ba61f7c47081b995be436cb4e8adc825b1f146db812d1bb204b43e28dd51b6e1f042ef8b490b3e0fbc5c681b91211167e0ed9199181e1f7cae98c2b100e5a742cf41b9837215e40be8357101904b63e28dd51b6e04b440c89b688bf3b1494989d8825b18ac3e28dd51b6e04b422f85df16824c3cb4e8b3f00e61c4c6b848138d6a204c4a4412d9baa1f146db8dd307de2e34621812c9ba737543e28db71ad3177c3c787f310f64c3cb4e8d6903b646740d28ddd1d8a374a6eec5cd02fa146c4384dd98f8227b26eac2030f8a36dc2ef862b1baa28844ca845f03b6299c296969d14d137560e681730ef237541f78b8d2022274a6eacb2b11862f4a406c34101a639f44068dd49acf3cbc6ee81331acd358e6b18dd9024e393a4a2cd63128a376216cc57105b137d68cc8b489b6b2d1420b8c0a830336dc3e28ac50302368e32082689477105c561459f947630922cec59d0b3e4a3a43fd3790c5207843c0887e830306041014c158f8a368a485cc15185d2426617839b8f4205cc84b42038f821f146db8be883031f141cd93791be90426a9d81250c5618bc262878f07fe296c07695d31d8a2384535935302121b7ca2b8a6882ef0fbc6018b8c8213242c484878f07fe296c16188c3082e574c6da818102ee201c47b945d23ea04241014df58bbe37d41cd862f1b6e3c3cc35969d0a52485c4e98f4d07de4a145c64f4d88421e3c6b48f4d082e2caa90bcd8f14994676039852d18353c3e787839aa2cf2e3476789d29e1f36dc4e9930f25422f7a767c779202205cc0be87a117c937d61cd93791be938169dd8ad29beb36dc3bc89a71d9e28246c787d115062b843118df507de38145c64df59bea2b4a767cdb7134e4c3c9508ada87370e6c6db87c517c22dd40ed877921b623849108e6d2da22e32736c3ef18132f4c3bc84170f752dd62698adc90f7459c60380571d8a2fd2269cf0f21b50e6e1cd8db70f8a177c269883914422d0486d8457039a23ac5a28173031a2244a368ce9167d20e66c787bf14ce3a5c53444d38f8a36dca6b862b09a62d0422f89b689a718ac6c78a6708be26521cdc78f1b6e1f14a6c886b07362d048ce877921b623844749221107207e459c83ef171a1c1c06c8e2d065a1eec82b923b028a0c8473641f99682436c475880f0ef207e45a296e10f410e6e3c7839b07de2e3437583ef0e0e3b3a1cdc78f07fe2f843bc87bf0c5637c43748bb70f2e18b43d0875507361c2caeb969b11d6064c2948447265a50749a3887b09a6195c32c865d2c5612d4bab8b74976f1de43df862b0dd21e5c4708c0903f22eda435ca8315ba1efc37492170ef22b7c43588e0a9b3) (q (ReplayFast.packedGroup 6 0x49bc61843f5806a0f0c16d8b0307ea05945cb47df968e019454542db8b3e0fa416d83c3006a2f6c01a8acf07ea00d45ca927f11c2574c59a4799966a525c52b42db806a1f1c16d83e9078600d45ed91fb02e64d240ef862307ea00d45cd88f310124844b9a887115590b6e16d83c30f3200d49db8ae28f3300d41e18c5b05b70f0c16d803507d22f6a16dc2db07ea0f0c3cc42db878600d43ef87e905b626b23f4c779006a49fc0f088eb22765b44407899913ea21c432683168f3300d45ca42db86821bac5cd82ab082a23cc47a8837107a232c16d832502561e623efc165086e0f0c01a8925124e4c140038009173623cc90897350c2e188c60081de8f97214c7818121244217b42f591fe8f43574488643c38b3e0f0c1f48bdd07ea2e5c0b28ad08e8705f42f046e7a45652249544629a5d6190a2c0d2eb22190f0e1e1859f07d22b0c3bc83f507d2160422b81df09a62e2a2c0cb8b0a5a292a295c43719310f0e2cf83c307ea14ac2c043c387ea0f0c22b81df0b9218a448a891915460e6ec40839b13450f0e1fa861d0dce281455185d12f1e41d41e1839b11d62b2456589a3248e0454895839c8dcf05941fa8a310ba219342f09075062e2e3a326c7350eaa22d40ef46299976077a2f0d7cd2d29167e01a87c68b032a8c97a8b108a5b4a04898927e8a5721d4bc74235846a283228dc9b505c22cf2287ceb520e615ec83f450d8b9255ba269c6190dd65cf488644c98c3a47e2246c0770a921ad424644bf8dd603642a186e688bf50dca8895b088b300840f08e48889f30c40328b0287ff15bc31187d687df152c2a28c1887871874bc7853728d50b8631582e0873b190c563439b8c3a3e84bc743998bae11621c7c1152522170410a43618a6e143a17dc32d0b4d0b8642e88a3101248449fe425b83f22812105c1731472448a0fcc3ab156107163bc878115b106e62bc806502fa435a0c9c0732cf104b6436886f10fa44d4096850a830b0714957417786720d420b1c48b0fd221b2096c5e90b0104263dd87790f022f72082c781077900d63e0803500ca4edc5684035982a535c3208269020a1f1408483ef006a2e34375878f16561efc9bc8707276900d608480350f8a0fbc8b34109821200d4082878f0f8a04b42ef937903f220e43df862d0eaa5a6c385933502aa195432b96d72242211a084c0350f8a18ac74687c5020a0424595411d8b9a05f40e041098c5e177c3c7930f0c9e14a45e989d30e861e843aa8173101500d601a87c51499041697787c10f8a04140c28ac4820b04143e2812d07de04240dc8b7500da2e3437585df24d62e344d38341023a4ccc56e411d8c5e5a74c358adf0a52058a084c105006a1f140ed812d00da042453781a502ee30bc2e6811c82ef0e6c537411d8e7a05f428d41098f8a05da082c0350f8a04145048e05037104163e28035020a1f1401a811d07fa04240c98a6f14ce385452d41938c5207f417d81fd10f6064c86d41098f8a0ff40fe8035025a01b40848a6f181e06946d292932ba616646178801258a1e82084c5610c5e00d43e281090ef214ac5f28ec517a5047643f89ed08be2652082c1050372177c3ef410583b604940fe85df0b3e14b46b48a692d3a0d8201ac7c1041600d46c6953b263d00d61058035263e363201ac7c50c5e00d41fe820b00ca1784096806d2d3a193c294811d276e2a344d7810515f904762f0969d025a18ec0d781e923ce60cc38983c300b2047422780092f8248ca082c347020a04fc3f8840d1c81082e3e280350c8209a456241858c8207ea01ac035025a01b4105806504b637c404e8091013e54ec0c287c130ae24a45808a9f15de2bdc95483430d6a14fc445808102e62bf4919855b097e4f9c9bd425b806a082c03287c5025a096c0d787c123f6615c494892b135e603401e8399068e101420f83ef30660f044688df706ae3efc6f684c715f9096e1058065006a1f044ba420b806a30520c2d53b09a500d63e28181006a37c4a9d82e107de082cc40850d030a201a105d53b025a027c04e878f0f8a01b41059159158a103c1c7986b0c2e4d4c47088eb244221cc9b08a91158e2b3456485990a7e096a1c7c12d013a1f14a9d809f04162b149fd878f22b21c1c0aa8f3684171e3c0328b8d1a8a082a170c7c530ae0b84a9d8df13102201c0c2895685c31f143c783ff025a54ec048809d1be210841c79241158a0e74c3584c9122a0b82264cac91d2e2b2a1cec1550ab62a44389834320dd0e3e3e2953b00ca2cac1c788e121b62f821c7c065244230220c0c62d30f900d626483ef0f8a1e3c2f0812d0302479c8fd983306ae0f040b98399162a0e3c3838c35171a00d40329159154e267c555854707390e3e3e2862f2d3a61ac294838f21aa2b121c7c7c50c9906063c785e1030203dc3e59159158a4db447690db154e1de4b42838e8f971e3c3838065171a49cc9be8de4830318bcb4e986b0a5219348e289a7171a060456f464d80ca2e3494289d289931f1420f87c530ae1784096864d23f61f2c0d78173007a01648f2904f10d657bc03284c913a521ae403980d1306019448f48079302019448e4685968a0194544464d900e193434292ff17c21fcc562464d90d65a74326487f93be01944d2486ba5fe2f4a403cb2b00ca29fa395c9b700ca2672326c64d0d0b268c03289d28c9b) (ReplayFast.packedGroup 6 0x257440c8323006e07cc3ff874f06c601944e98be517c205f442241f3901a0c8c4ae8819006e1d3c1b1874f0ffe4a0445388cb114644d440488a100ca2f945f0817d1dce150c9b4844717be30dc5b183330e4a1b7c26893e103e617ec2f9925d2cf62f8a406c03710324be4288477fa2da4cba36ec68d0db914460328bd288b31d3c3c18785126a4f6c11f92e886af0cb44bb8be0864711644ae87ff064600dca4c9281114e232c45191350e9e01945c6832d17ca05f477384470a222f7c61b8357101914462a493690e4a23245f0445980ca00dc5c680650a210c8e01b806516c6019401b8b8d0676206494088a5100a236c45191351142488422c895d0ffe0d4c3c3878f05b60ddc4aa895917ca24040be8ee7091a1a0c5ef8975064610143de87bb0ec61d943bf96b086470d4c0f4881107c60c8ca18925c92eb01945c6880d901a274a191c71317c641bc7f683231cb5206601b949888b300dc0328b8d10320d4c4ae82db08b22dc41998f2c9033019440c495d806e4cda0d3d10729f2069a39ed15d120d077611b861f2e864d4c39a86df074e5c546a741a78a8a53da066c8a5100a228c89a880902fa1cf477381c103e207740d380cc80df2024425921100dd172e39a8173074d12262e584888a5b0b54296493585b65412499c2db126924ae01a8f4a84b7019412d41f980ca07e2494c1251b59215616d885484d30b6c134492785b6594a48fc5e32595247684f91d884d70ca4135468583be1a12485d2bb2209242616d92be874b0b6c1d243a785b60e9a1d1c2db07450e8616d83a088030b6c200440385b6100a1fdc2db07f50ff616d83fc920713ec9d747458f061d1247dc2db1ea123b616d8f9e91cf0b6cc1a48e585b6461a45ac2db195921e631e8878913b24cc0ca488f9aa628b2446c5b526b90ece32b83b291170ca47d2487b86ee3fda43ac0192371120e16d848290e30b6cb3440818a5e0202437c2db222521ae01a91aa8ffb15dca0a41cb807a072a3c5c2db204513662f684d883af1e2c0eb47e7870e4732296cf851bd510fe3b48b1c87f300d47964031806259621fbd47f1f450fa61bb87e684d7093c135413d9a2a4f6c3ba40378f8604f41f48b97006e0fdc19c89dc87ef0b6cc4a84050836296494088a1244204221f4c3e925022284910803706520fdc202841b02110fa601b83e90672264a1f4c037065204f41fb8333080a106c518861f021223cc47b880910964844923864300de28ac52e80a110dd01be3bc82db03c201bcc0c43bd85b605cc0be83a70eaa077a037d1ef26a60ef41ae87350dbe0aa495b4037827a00dc5cb806f14b227742a79281114e232c45687f705b60fa45b783f1869208dc42343e9a502229c465854f273e22b43fb807100c61ad441194f717fe2fc407e83e880df2e5c16d83f8806f0fc409e803710d6106c94088a7119622b43fb88a3226a2284910852d0ef21edc3b085a50ec61d94971806f0a9e4e7c39286b10dc21dd42d885d90bc64e440ef80fd1dce240409f87fd087e0ec44ae889c80df4a0445388cb25c6229440288a3226a14b42e889bd11f6275c18b81c124d201b443689bb00de01dc14389d50e46495437286e103be509c773486d883608dc1a4886c90df1b14ade486d937e4694405486b8a5a4a0445388cb114a201445092210ef22e6c3db89d10ec216942a7939f26b21ac45eb8775062e178c5ea4037827a0fc401b48478e4e1c9435886df054e568c187403794621de416d89930a9e217445088a3114e488489a88cb0f6e4e7c9ac87250ec21d8c3b286b10dbe1b94370803708f61ad451482370692584201bc903149e178c3ba87350eaa077cb9c88af006e509a408ccdd04aa202e0da939087e3522409e82db10164a044509221102206ac20d81e92dce4a1ca529289296262541fb93050b6206d407e814d07e22e446288b8e90230b6c90a82db312a2e6c5c5480b85b628c41fcc34d1e5904f6196813c87ef0b6c21e43e9a2562fe209ec3e907ee106c1fc8a590ba2277409e80fd296114b639a87551202077a1fcc52d07f11bc6900927e827b187c069854f02790fe6170899287ef05944e882e117b90fa6a4482c305b605941f49287294a06ac944841b03d216c40da87132dce52c4982843d01fa05341f8920f0e0e0fdc06c854310210fde5f9853721bd0fc616d96e702022efc0ef83f1250224044518735226a1dd477384470a065ed492643f1925e294a1f4c2c317ba292c1f486eb113e53a487242db85b6211c01a880b07ee2b8c1fc8aad07e21bc456b4105882a0412423c03505b60fdc40583f100ca30341fc8a44907b17242e88a1090170b6c40583f100ca49bc561480b85b6202c42392bb107a2b82423c80b05b60fdc4238add07e2186c50485d10a86191445092212999211e16d83f107ee202c569884715c2378456d92eb1b25211e16d880b107b0fdc1f8858115a520e60008f6a901f4bd45104459a50244cc0f0861f258e07d493e845890170b6c1fb83f9171a0fc4288c16517a50c96192989b0a21201e25b85552d4a52b408047cb88221f2a400c7812c0d0e460d7985707211fc60d795288fd32f9c3a1c065159d024e0498c4a889f10ec78543f5835e37dc9cc81cc87d3187494080011c990f0e2e4874285b700d41e182db07ea305c1f4844e87eb0b6c01a83c307ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc53e81df221a228c89a91fb02e622bc39a85c930ae179cadb863f10de24d426182270eda19842ba866d0b8a1ec423c44c38bce29f40ef88af0e6a1dd43b38934886b254c00f43e9807e5aa21f0c01f035e179c0ec81b312a601b401b843906c3007cadb81af10ba153c19c88ad06c250e209fc95300da56dc0d7854f067204fc21c836181fa3c04a5d831f20263c4a0ecc01f23f605cc01b932703b2187c8f9885c86af001c009889c863742a4141905e836718fc66e94452c91050ec30918100923aea01bc7c3003e47ec0d995b7006e05cc0a181df0312272c47e95b711fe47ec4a9803d0bce06bc3f8843707d2022c0118f6528361c4a0d9c037003e47ec0b995b7035e29f40ef81438b9227742f089d0806f007c0d7861f006e050c53e81b303bd00de00f91fb2b6e0ddc9228953007a179c0d7863f27fe48ac61c8361006e085410781e50dce5aa432e8665044a19ac4b4870f06ae10d418d4357a11e3f441bc8e6a806f18fc00f85e7035e4ffc1b08c39291248ac8fd8953007a052401b818911b25aa432e866512d20c6e15689428287254c0d78143041e07944a886e6828718fc0d785e7187247ec4a9803d2f8252fca44922b006e254446c403792a6050c0a4814b022a52240d7922b103e4ffc8fd803d0bce56dc31f8641001a067498297c907c20d5c31c80370a06119c8b598050cae0ab4bba843716b500de2f3976b2c6e455401b87690bee1dd201bd46f0636100432b8969006d0f862f386610ece1ff21abc00d028605240a5803d2f820d5c1f08c3309863b4c264d6450c29130e01e84c3086e5dda261c4011ee626c21f0d1bb0a065914233916b300a2f3c8054357aed658dc8aa917b0f1a1854261831b0ed2270a18dc67128de1a242008036836b1da499041b38b9206bc53e985705b647ec4a9803d0bce56dc32093ff103e1b9c3e18c3904aa089c32e866504420894335866f08ce25a443789350e1e44d445194370a5200dc10785ff0c22148c6bd850121da13fa01bc14902860ab45ad401f836606d40bd810500ca007c94090c3114620244e98bd30a9e4f545c6803706362fa43c383f30e9a54bc87e8447277e2f8218dd281114a05ec032891b0fe61cd45f08ce724aa111c18d8bde806f019400f81b3036a4a0445188090c8204140bd89d327aa2e3401b90c317a606645f289010f8e1cd41f99806836b019400f8a4c836700dca63801f8f86007a053c071068a208a00fc0a7250222944028357006e06d400f8bbb02f629e4451880927aa2e5c1f5841b114e232c45687f7020a0f842ec8ba312f22dbc19c8349108e08e426481b3272203f49c08a7710462fc45fc806d08a211b488c41b3adce07a40d9823126c513263899117032a3ada1f0c0a725022294402817b14f2228c40493d5172e0fac89a803703be06644808ee70e6a111c5b78339069241721abc01f020a2772118c2b107c1007e118801f03690c6e2a585f4803f029c94088a711962284910801f123652d439a81df0bb2153c18d401f8836029c94088a71196228c9088105006e0d5c19c93591766604c00f4357814e4a044519211006e077c0cc817d24fe2e645c14231836a029c11894b503be00dc082841b12361cd400f92811146484486d89d6846300dc08289ca836b06d4053823121862f72118c1b5014e52d40ef85d912361cd494082310a9e229c46588a124420c6e9cf9357273906d60538037036908c605392811142488408280370462430c4e84231973627320f9c571240d029e3e18a5903e608c4a1480a703bd007e2ec86330636007ca6140a790ba228c90887f305c2029c20d8105006e4c1c39a8a3107d65b9c528831b8bb215c40f4863311e23584a6181b310f2445a118c1051325067e4b390da814f292c3e1896d033e15e408280a71335067e0f981df0b92067ca2387c314c5067e0f981830c3e067c92141f3806e28f2082c1f3020a00dc03292f90a222ebc0bd823117d21e1c03281e92502229c46588a3226a21dc31f861f06362f8c08a84c90be62f841ab8b8d07e6200c5f286351f361d34a979125096659ba401c0651dce51b42238bdf0ab244a4933846d0bc61a8425345f38c6e4a442d992bc899315242a18bdf22562f8218dd281114e232c450922110fa019429b8e5b2ec603f418d84050e4e4e4435885b10b86200c9898be484634a040bd88a3242244d4404861f00ca22ac118877921b617c45f281f126a62f84a9280cb0dbe18ccb528be283e75264082c7c3020906d694088a1244207ca082c037020a13240f4841b03564a1c10981a1036a03f494088a5100a228c90888a10ba217cc0bd953d038201b400b8e5b17fe258c5b4927f260a0d3c4df8239172117ce72d8bb48993041494088a1244200dc26494ab080a0422264d2811146484489a8809114248842e8861f03e64b045ee82310ef2132486d81df0e6a2f5c2ec8d8883e72e6c5d6410583e6532c0824361ac92095c2b8843e820b00dc08284050c3e29645258a3d1736366447988f703be484492394952686190c528873524aa293a082d489006e07cc1a6861f14b2292c4828a3d0ef607849828b9b127223cc0ef884b24221764082949526a60aa452886df0c662c920f9c61f03e607a420d81ab042603f452c8a3114a61bac1968360864727141f041f3946205945254037901a) (ReplayFast.packedGroup 6 0x4604c3096170b1e002ca9c92b28a23176c8c080f50b264acc0c78fe521fd123616f97be888357dc0c885db05b64b3442083a7074a17f42208241065634f4246450d8322176c3aa85f503e25a1c2e191c283e30e9c0f883a4891b5b9cb0c44439d36054422195f887e30c1418782b30e010cae1c9930d0b25086e8ca830e83e30e4cc5341d389fe5184280419f803e074c0cf8b3d03e2304c30f85431cf5067e0e981f117ae150c0cf41d3a5ea074c00f81f116a6187c2a1832a83a74bd40f8801f03a6608459741f183e2086a1e1ceeb06f63bb2170c2d520bd086e00f8b29003e2cdc0ee8e47003e187c3148b2c83e3077497a801f043607c48f1817328f202ba10dc61f2ba2190a0f8c1a3182107763e180cc81a349ec32340cd83be033442681df019a50a400f8b36819b077c2e4861f0c8e57440f881df0b920fbc066801f0c3e077459b40cd81a203342f3861f003e077c1f7821b165a0ce42a785c90c8e229c46588a3226a228491087790a724e7c59886b10f6e4d643b08b2f0eea61c48df421b8c3e007c0ef85c907de191c45188a7119622b43fb92110a960b6c93f939f06722c4435a83f1160d07c600f8b1e83bb5e0c32341d38ef251e43dd40cd83be0fbc43380cc81a3077c43383ee819b034400f83ef03be172430f8647114620240668199143605f49ea8b99161d033600f81d3166e077c00f85c907de28740be861f0c8e228c404890125b61ce416d92111d0607c43cb94ff01961b7c6a782551e0e086c58388a5100a236c2e48071091a03320e9c01f166e077c2e4861f07de191c4518809003e074c0be93d51621074e00f82e1143103460ef801f01a22c9c50d83c31641034628681df07de172430f86471146202428888a11092074c1f781df115e187c2e48647114644d42bf8683114e232c9088809003e21140fa81f103c2034459e89370e6e4d4c0ee854f273e1b8458486b50d66509a0e9c01f03a62c4a288c125003e187c454851a8a1b077c2e4861f0c8e2284910801f02fa2e6c50f43ef83be1e841f744d58c862d3a1f7c7c30382077c00f8b37003e50a458f43e1807e00f41d341c18382077c3d0801f136507060e087a103bd07060ef801f03820f8416d85c9003e1de41f787bb080a10f41a684d316210fbe00f861f11e623dc908924724fe53543218b11165e288c59641c18382007c1f0c7c3166d0cc678883a68383077c2e4861f0c8e228c89a801f143a3b9c404817d25b62294402921111424884498927f16221eec9ce85a50eca070401689010e6e1ce42e4861f0c8e228c89a8ee7114a201446d92111012007c9a981dd21b61b84ab9848d284d0766c3093c10399074e00f8e071002286209dc3871ced045e23691371dc90266b94891f0e1d013e2f381af03a6447cc2b87b0803f026409d809700ca013c0ec801f2f122f8200fc01f2f4a151406a85e11145013e04c801f02760f8404b806503b218d40278117098a18d42b887fd1471045e0328635009e15c451c97890312223c4f340998cca0cc408b83ef0a8a443445388cb115a1fdc45191350b920264092801f0276179404b861f0c8201949cf83390d6253dc03693c5175e111c0c1857e8663045c1f78545221a229c46588ad0fee2284910851107c207643c3801f027617940f4809700ca0b6c3a7959b035e4e7c19886b127221dd420287610f790fbe04b94cf013304ec1f081e9012e007c03281d90f0e18dc6a9851112ae026209dc3e103d2007c04b863f0c3e01943f985310276176c28683ef0c92228c43b81d90f0e18d47cd84b30bde035426a84470b1e05cc42245ef82760f84298850d00ca025c5f045e18e9a1fc2286c571096e578c0ec413b8fe60f8400f85e100ca187c04b813b17be1904ba381af272210142868647114621dc450922117c203543dd85ef16ce2f9209dc0970fe6007c2f080fd1006187c032850d0c8e22b43fb81af280e2f849b494550275203633186690e1e4b82401c06527d630622f0c065012e1fcc29883e103b218dc3c381e9257a200c2da84b71f161314010861f0a1a191c45388cb273e1ac43ba87350e9e17849a748038c825d1a298c7f3012e049403285310c8215ac44c47f387c2025c00f80650fe622c44e947f387c2007c04b861f00ca5c7c3f9898512fe54acc19893b11411fce08b81d90c6a0f8400f8571012e0194a978a390fe6012c3fec189111e274a3f9c117003e08040ec801707c207a404b80651472062437389d28fe3176c2c88b8702e6111c9cd411787c21fc4288409988da18dc2a8912b257a046408b857700460264a2747f1803e22c4032809713a514461f0801f012e0194c1980fd0cca24bc5f143e187c2025c28846e7835e458a337c4052961199604b94bc8663256cafb85e7035e03f408c8117004606340e993d716c601b404c83312d5a2f7a29cc1070a7117de2f3948925a917d60c887551aba1f448b683a68be74794a0882148a6314c4ba445e183062eba261c22704420e8a24bc76d092d10d6a07830e87c3007c04b8065076e107c2f3895712b61fc21b0c6430a921ad493d41d9812e4cda09fc1af042a4cec7d3409783b210e400f83e1086a025c045806d035e00dc31f85e723f604fcbe094bf06c104fe00f83e1086a025c04581d9035e616c01b861f14fa077c88688ad0fee130c145813e8987)) (q (ReplayFast.packedGroup 6 0x433c61c81a1043603f40a5880d2552469c9f382b123d20c142fe83e5072a1dd435883e90afb2b440e08c0487d30fa41a48b3487d30fa42be81db040e207447c97608afb2bec576936715390fa60ef81c1125e2b2a10dc0ed1c8a4aa48d382b12e9506de3e2821b036e0d260668a7e8437013c1a687c5013210f42028171019a5d4c50241b783f62a2a0b8c1fb159d0266027834d01da137421e85e7117a386c0e681d118725ddc0d682b107ae0f541f492a926560c3c278880c812b013c1a680ed09ba10f40ef84050f8a178c04a970d2d3e157c9948089013e20340ae91a701fa02640db93e706ca05c41d281a10e6a1dbc8df8447043608143cb86230ef21eec47991352e7228942be421b902a086c89a973916063b9c53d421b8c46205440e913511f228d42be41b78692557c26e81230e26006415884bb036e0c2c37b9265036617e42d9921b252d06ce93285e30366046491b40998abe203407684dd0112469cbbb8e6905660f5c0119553024615dc04c91810435172e5028a7f24ea2b0a298c1a31775144649489ef25a227c2083c6bb0549040e0818107150d114e30586050d4a4bf2027c7c3009d10fe2ed9181179a585c07a43e19346007c4ed43498ea6090c22986fd0d7e1a72064c2b1019106fe0b981be812f197411082250cd65b9c3808439060d018e31085cb26d1013e3e2843f009e018c04b8c0480c7018c1a4853107c20b6c027843d080a1442298c06306921f14027843f07c208dcad785f5019a301221fc04f15a10f863e2804f087e104c02783e1080a106c288cc05009e2b44220cb3725da29621f0c3eb07c110fe0278413009e56dc60287f315a1104e209819f15a1104e0fd8b0287c355d403143bd853e10fcb04439d958203345e8439198820b021aec0a330b64a8c0e64231a8c6491476a404f8f8a013a109c08f2c3d022e045940882eb469c8a282b126b5034606681fa809f018c0688231033e0e740ba804f046e0b6c1a4835d04261aac7b242138d8a1aec3b9876f0eda130c1d383a3126a5cdc3368d57053a40949c783e1270d013e1a482372abe254c08e85e7035e615c22b96b50116084c39f9609053e195432f86630ed244fc9bb87010046013c2fc98090ad647a2109d857035e179caaf82db0ede1db426195fd0f620e44a5b948682eb018c1ce823701a208c40cf8349252a109c5ed817502e6084a1cec0d104621aca1aec349100508c6031835d046e08c41f580d106920e74adb841b10da5b9c3bc841308821cd43b78755191a077c6a78a730dbe4c241de8a5688830e9c1f0938f2752202a209d5b70bc61b1404d86ab2c120a7c32f86630ed21ab409e875513b6295c19c83bd19fe3adca80945a873b08c42f980d086bb08c40fd80d084630344031823107d60d241ae83391e590d7600f862b0ef256b44d9423187d6018c1a484050879084e85e882d06ba1cd41d14175a52a08dc49383a112661cd41ae8f2702ea084c220963e842726e44f0841302e906d61d3816b0745034656789a30a22018c30e80d115864f2c5cd8a0511ee0474923839c81a30ce42a78913122e246448a861d0692097c1f5841b03d256dc502910b0ba2228445688a701a248843fb88cb273a1c9442387650ec61b8437282370472194c11888b72842449c35b41a7a5d650da08ec0a312a504662f181b4814f0d845634071834a205c402811c80c71f140318b6d00c60464038801f2ae6029c9768b06814f007c50b81a3145d01c654880638232018c52b89db00e225bc6028971159e0d1413481a717b607ec8de864d1e5a35945fb831707c210e4abe80a71186450459a41a7980a276c1a28a5700e225bc4b88f6f166a07a420d8811294a084cbcd83ad1772029c6b88d5b0e26098ca6982411ab1029eb1882410f2a0f82031c819003e0ccc298880100e2069c30f801f2502228491e80a701fa2cbc0318b3106c244ac596480190022772298c01f0a62287240cca0513462b442e89695114248843bc80a701fa19bc5cd8ac28cdf4a643dd866f14fd200e134843c900326cc0d189da82331f1408c880107d6200c295cf17121e24442954803833e2db2400c11916da21ec54881dd08ae2d7208cc7c502311ff6bc6989b30b111064f08103167504662208119180a025c3f9cb3713ba2e8c08187f188320cba220c11908820fac0cf82688883110408c87f113b62f6c7b78b9b293a2cd23f8d5b70be72cd47b789da888304640ee8457033e025c2f9843d0882068c58f8f3f282651a493645f3812e1014ad5887b163d046608c8ad08367125cc3a41198fe2144408c840508721444567895323f600f40d785e703660ccc4d181090a9e23d447b88cb248e4d64393943715921ac40ef88f10fa2092c156411992a647ec01e81af295608548f285f3023257ba3f8d5b70a23268c53f84190206473c47b924723ea2b3c2a79722891b50d40cf8c628883123422085108f6f16b42e081d48f2f2d640ee8a8c8e731c7c7b047379f2627e2359c19f03f51a0eab68a7e882f105c53f46659fce560483746498a42148c23991e0812b02540ab81610ab25682314ca0b0bdf0ccc1b045e196be289c54793731609169627693f2846307b400c82308b1f2e4cbbb451b94fe2b4420c8a0526064dd2288c5db0a3614422a2c5370a9e26aa29cca57140a14c60d18a588a37) (q (ReplayFast.packedGroup 6 0xcaa084d38d1f3903268ae890c814f4cfc85a4099889e365204bc5d10b9e282a038c8f124a5013e20a8ac2801b1f0c00640378f460e8a006c09700e2013c092803715a200340278071024a00dc16d8ab10c3a00340278071024a00dc1f58099014e2814a4585d103be41d45648415021223cc47b9211248e48d4321873524aa2b1a053c00d009e01c4092803707d62b0a04cc61d001a00d40278071024a00dc1f5881f129a14ac19980a680e301c404bc00d006a09a45674071801a0fac0cf8ad1001a0fac0cf8099001a0fac213804f001a0fac0cf8ac30bce01c49ff81a1001a013c20b877b2d720bfcc5080fd14fe078c413820680e300341f5819f006a2b0c246861d009e0d3420a8333302e199413783611b2e027c563406f8c6603d2006c7c5001a013c0378c05024a00dc568406f809e0034c4a841b080a0d340388121012e03240ae976111e605d4742806e82eb013cc4a840502ba5d84479921100e2436c57a415d809e0034c4a841b080a0d340388121012e049401b8a050ba22b248af810881931acc0648413140a174456190751591025e027948912a6025caef94d12ba9048632e82210cd608b2038c00d00e22b4400f8c0480e30034027834d312a101420d807101922b3c315976111e601be0378bda81931acc5674097809e0d3426e98952912106c8fd95df31022534bdd95d480e3013c1a680ed09ba0034c4a94890836049401b80711b16025cc4687550192495411b81d0812f013c0069895069a18740928037080a106c0e28ac724460422038c61d009e0034c4a8125006e0d3407684dd2912101420d863f03be172404b807102ea08dc12182410ef207442f1969f0abe0224090815d022a043410680230aee04640d986f70a06111c24a857f0b8a23bc44441d18c3a2b1c2f78a90824305cc120804f01da5224202863f069a178cb4f855f01120574086820d004615dc9a68497072a1dd43b0929c80e31de40e28121156205fc03841c581da157c5d8970d02ba5ddc086963d290d025e027800d312a049401b9489083647ecc408173012d06de19994248133026434181b682eb05d400c9501126507066ef9526836f28ec54040cd88a2247a064c0ed290e05d40ae95010b4a1d54673400d8192013c1a6843d001a10143e280cd038105d6969830e819b0324027834d087a003420281d081931f14567800d0a3502563898b4d16fa30f419989fa801b003404a4097838a2b44038d20915610036038800d032203240fd818f031206442bc804f069a10f42f38c39080a06dc04b80cd002e203472285290ab203f41978175127906de30f80ed1542137410d80fd02ea06dc2948555065e2d54c0584d4836f1374406816100460274158858e82eb1de40a1861f0f7623dc92386431659050e30f95ac819301c4006804f0bce30e43e2814301922b3a0a1c04f069a025c48c80cd831e06240c880232bf20ac41829777061608ecae2962321fe05d2064cad114fe1874027834d15422b1c91191ce801b1f1400680cd180a013c1a687c50bce30e421e800d019a06dcc2b933b03be01c40b984052ec223cc89a821f012e18e40a189e32ec223dc8fa88f30ef218942b781db0fae12cca468e45004657e48d380c8843f23d444180ed1542137410d8b3512e22fbc9f380ff17f9086e076821b02ad06de068800d8f8a2b3c568804f069a01c42f38c39087a0034c2b933b0f8a0f5404b86390286087c2948c33101a4f9c8f84143aabe4aac4b585b7002e3714afc91a7060a603c121917c801b1f145678ad1009e0d3403887c507aa18e41de800d1f76179c04f83b5036e4aaca5781ad0d7e050ca6e83f087ab013c1a68aa1077b087c0ecc549158d02662e58ad080e30254038804f069a10f420287c501320ef40388099009e0d3421e840507aa074622081a30ef2287493892808133013c1a685d908ae22f470d81cd03a230e404c809f035a025c221877f0b261d440ec83f087ab146c027834d00e2176422b88bd1c3607340e88c390132027cabe81ad012e110cbbb877f15220ac42c996a911a50d265308717167501c603880948243281c5018aa914150256027834d084e10f2038c04f069a10f420287c500e202541a48121077b2b3c0e0cc052ec223dc8fa87988243013c09281c12fba048453f8a05305648621a4c095009e0d343e280710c72025c21e81df0bce615cbe8933b117a48cc0e690d3187206842e0844302e22b3c60284050ef25d8447a88cb06922d445a68b0d0d6a0ccc998434983b6557c20288f311ee0ffc8fa84b3040e3c7407e83050616391412191a722f905c603681df024a07042e48171286e229446d821f153e2bbcb5d848e843f077ca1b88a12442473c1a441718a5230cc40695b9255102563e280710c72025c04a8171019a146a0dbc5e301421b1415283bd09625a3204ac04f069a10f42f388bd1c3607340e88c39035a110cbbb82b107ae0f5499592a880e3013c1a6843d080a1f1409280ed012a06dc1f485f300e215f2090c1c115a101c602780ed069a4ca40ef87c502422b3c59a80710a72087c0be8b6d04de39e2038cacf0a7201c4a4b412183be188c027812503822a4431492191142048491083492b4e5d3c07e866e8be708dcb1d8b3287d306dc04a804f069a03b426e843d080a1f1409285e730ae4cec45e9233039a) (ReplayFast.packedGroup 6 0x49fa14dc25f04eb095c15640998c6617640538098807b00e421d800d01ee0b6c76d86d126fe1c0c4788401078a19b40ba8d470fd605cc0cc85e70eea4f4401e81df001a0fa419d834104ea26bc25f8a9e84eb0b6c01a873b2ee623ac4488a5f05362a741ae8aec82eb077c336800d07d20b6c01a839d02ea2afa068c0d11c5e0e0470f40d186f20e1c7124039a8c20b6ca3880f709f613d421d800d01a24dfc92687030ce60a7407b84c5001a0fa401c8f311dd23ccc79582751d7241ec1c2866884eb1f9c3348f34807303dc262800d07d20d5c1e482c51e3e00e438f901e80730b1413a80391d523ab43f38668807300e41c28669046621a481e43c99dea1c7c77b435786ae3f7438f8fda86af0b1481b871f20690a7600680d10e0649349bf82db28e203dc27d84e909ea13f421b843b098a5af41f488ed08020a743028613079223c4a6e929f0332493c0b394a527fe179c12c877503aa0ab42df8b150a42451cab983571fb20b1481943578fd63eac835906d20d219a4c0b429d801e003420088ed00860b6ca3880f709fa10ec29a866f0539034616d80f709f613f421d800d2d7a3fec32b86cb0d9a105c20080d111f65dacbd98d0106ad034600786cd01ee13f4006843b05b651c420b84010a6a19bc068804311da0a76a7591b7053a469a068c2db28e213ec3e481df0d0646dc1e38d4701a21a1e16d8ab08d0733dc9888c888cdf0034ac683e88cdb077413446698d0e00e413e847f294e5fc21abc00f008618cc29a87db29d6440c1ab4209a96225ec104910e8be70e241c185f28ccb3dfc49f46639e8a477a32dd0ff06e23a94756800b070e5874748465385ea0a24ac44639858e36fa314c00d1be60fa21ddc3bb1e55164e1c18f5885770aec6e185930af6372a15dc2c9059e385a07bc2d1001a0b6c31482bb001a0fa400080f68a5b18e4329837b0a5a3a82329cea31c0118e644982c9059e0dec707462981ee00341f483ed0885169e705862906f6169a26cc4d90c72421c1c190cc871b0b6c1c6463989b20e241bd90a28c53412471182c7202d03de31180f71ea912fe00691c1314103de00683e90f86100421d84bf05a2188c16d80f7208e51f45bc8e8b078a0dec7a340f7801a0fa43e18401087612fc3118f8907120df47458f4701ee0f145bc40f785a2003444d82db01ee4c2c92f822318c1169e4498eaa89b33b8c760837d1d9512fe00683e90c460cb400682db0f862e142d34417801a0cb41f442d18c46105c31182d10c52194c00683e90c72032c00682db07d21f0c5c2925f097e58a495a8fd2897f0b6c01a8a471406290c524854309b212fa329c2d1001a0b6c3e18b850c460ca42d3462985a2188c00682db0f862e147aa42d185a210ec311800d07d218a431ccfd3225a4ad40e644438dda1bac5fc42d18876188c00683e909f200341f48623088610ec32982d1078a18e416d925f1cee0dec77546538c4610ec326c00d1fa60fa231cc43b0886188c00683e91ea63bb4168c3c505a118a6311841685a318a489682d10c720b5c61d8e108c7341241bc905685a30b44946462993924a2a312cccb19be31aa221c00d0885188e00687c30e0d17d616d830130f658722f9d4ed2085173698d8f988b97248c2e585370a7627d22e5c92313e6153c61f45af8b5e16fc25684ed095d164e8078e088b1f003c08c91f687ef0fdca478fb28aff00f4b8d45358a6a15f629589568adf17441d592288a734ef4aa5453580ca245226ec22504421374a4083e8860f0c1c7ce83e88a5714ac21d800d07d208941108fd30cd6197400687c30e0514ae00683e90cd60894110865d0f861c0c64e436386c60fa228dc6551711135689e83b289a717f4a5942ab801e0894a2442238446076412a4015802a021414e81cc83b300341a788bd013a0a740ec82ab137d12c68e3964d0e621ed224bc7c30f820e6e5e48065157d0aaeb07976e853b003c008835683b30a94bb8829c823b047422b87c303be172400795b7001a0fa448a8ac307362b4208ec1af2b6e00341f481d9023a207c7c78ac315622a44115833b055640541aa8f9683b356dc00683e90f862b0c56381d915a2173c3758c46892b117c56844438f86100220bc43b002d007620d91a0801f105c006801d0cd2196c007870529fa12542214017801a13e41f4400f801e005c2aa880c892b2034007814d1c89123e0bf8b56801f003c20b40f18c3217341d592a70c8d003e3e1865b001a19a4381848f0cb60034334801d057a003c078824d05b662e41f4448f8cd2003400e82bd0cb61f0c381800d001e0074078920d07d1110e15e800d07d2003c32d830b186a0b6c126444183ba07ea20bcd6d00ca256a185ce1306160fa2178c2f12681104e0008f631e3250b4796430d861a53c41f443ff8832103c59c43eb88360c8a1f4c3eb07d22e521f5caa300ca2e343e18b97003e0faa1f8c7c3033d0fae0d18b1087d351349db88d087ab14d4235840f0ef2333210dc21b043d0ef6376834d9846019457a432f80ca2bc2195c6350eae448422d869c85db18d4b33424381ca12ec90e424185da50fa116d07920ee1c6483e421fa1ee1c7487d421b8e3e43e2106c01f03f5078e20c8a82827704ec74041d187023bb20e2c001116506ce20c922e83435af4344896882eb1de4269415daa3e476c7ce4121872a)))) (q (q (ReplayFast.packedGroup 6 0x197600788068c57003c3994629801e36022dfc00f1e9d14ae007945a8a2f003ca10450d801e2952246c00f28dd11f60078c0088bf003c4464457801e517a220c00f10f104060078100886f003c9324087801e021a213c00f27cd0fde007980c87df003cb5043c9801e4d8a1e1c00f0a2d0ed600793648637003c3a442d9801e5fb2168c00f0da50af600793da853b003c9d04275801e469a115c00f2609088e00791408403003c36141f1801e23620ecc00f25f9064600791f6830f003c961413f801e450a08ec00f2229024e0079110810b003c3384023801e008a00ac015069e00341f4808510aa10f44a68426810b003c00a809d223e06b42f3808b27a20d3cbec88bd001a076404989bf05b608fc8d38023072651f4bb4813d056e0f9200ac7c3002a2a4408e808508ae1d02042c015023a14ac5ce85db187202145b7813f001a03dc3838187087904fe00a852b001a0fa49c28b650c560a7208ec085023a1f140ee8015001a0fa45c0894724fe1104470813f244255ccbb0411d802a2a42042c7c5080a005400683e9152202140ee8b810de25d82042c00d010a14ac08e81910e0d04765ce852b0bb630e408e4191801e18cc10085db187200348d3811d19860b6208ec437032102160078015001a02140d087072a7612346c581f1023a2a720f8c00d07d207740b28b72810b1f14007800d0802005424681af202a0f241108f8f1ffe4cec96a81910b5a02145ec4191830e00545488015001a0fa43e281f1044607745c086eb0321088e007800d07d2176c9a586332a3e03247c741f1801a0fa409281f107de14347c793a51f3907c63e2800d07d22e9c0c8c32d20c5061e0078015001a0fa41a782230322053c0e68187004602e405d86e7087255cc41c4191801e064411181f1030e008c11587b70f8a0d3c194801504ea077c00a800d07d22a7c54e845f0a5214dc642422b869e005400683e9013e0554115953b012a45ac7e58275152a152454e427583ba2db2115c155013e077c1a78015270608ac0ee800d1ec61f145d3422b953e2a5c54a86e921e507c61a7800d039a433c31482492af61a641ab4191801e088c1a78015001a0fa43e291c92692176c0c88a7d013e05540a7848d03e217040d691a70eba008c68c95b907423f2c1868dcf1af618cc1e14223801e0d3c0068f8f0446053c0e6822b0312008c05d83c88457053c0e6819d035a447a111c00d07d20d3c7c78df2802b003412f8223002a179c61c93d1039a09540b8826483431974b64417196d62aba048c5a90b6e075200ac015012205c48b0825f001a1f0c1154171812200343e181a081231f1400683e9044600540a78df3001e005421c81490122027c0aa825f001a08848ae8d77211255ec98280950caa1a64420957f0bce1f0c5b5985727ba16fc8bb8d7b04ea05c41fb4275a1ea401413890be84575af4abf831c844710ec00a4175801e053c075847c8153141c0a984fe812b053ca1d4015801e05d412f800d1f1e4cec124868f044609b404f915d0d32210434a86570442005421e840507d21f149ee822b0a525f940a880a906160af42f38b6b0b7e1d84442833b04ea025435a907884eb077c93094368457003c00a825f001a05d47c7933b04921f14347822304da027c042915d0d2a08842f3985716d64aa42df95b903ee35ec11541f7801e07da115c31b2005088e0ba825f001a3ffa0bac015001a0fa40ba83072a3e02ec15e86570cbe02ec112825f0bce30e412c82ad0d8e25a495583b5039a17d48ee417584be00343e196bd04ea003c38396bd249a068434486c70bce19ac0ea855f223a2ec40d694050045005612f800d0f1605d415682db002a088a0bac00f05b6097c006878b05a214d43e18039002a10041f4876f0cda48ccba881ad02ea040411586648cdb003c3b7825f001a1e2c16d82d10a6a1f0c01c80152af233241f4866d0ae2339c038934b040206243518c3505563a52336c7c3001a100401c825f0f160b6c1f4817504561994532833b0fd5199661a83c50fd6222c4be4109801a04241f4465b832a06640258b868c7300d4ac2403d8f5600f22fac5c10b624c622f9c37703f517366c8830c897f301c5f443ada1920ea41d68a4c889f2d040328a8487ef2e9c89c800d00ca446a1e4c00d193a0fa21e1c00f0b7a16dc30a8517018e0c321c2d71f183e14cc614413b82760f0c1c292b087873d641c58eec86bb0d743e683c286bb39fc74083791ced04ee09d8e8e86032b141d48a90853702646698d1d0702341204cc099199e338a04cc379070e343201ec0350f8e00e616d800d07d23fec21d8039007a49343b786d101320a6c180835c85370264006803d249a1b447fd876f007210dc21d800d1d3a0fa416d835d2c3a002c1b8829b20810266006803d249a1b4401c80f705b6026499f83010f9205d204cc00d01310d5e2f38774853738342f986648133113c1f4403d801a00f401c80f707d20b6c14d809902e90a6e006803d007210ec7fd80f707d20b6c1ab829b267e587418085f500161f24bb581df06e23834332817f14090a6e0068401001e00341f4843b007210dc01e8bab2d7a3fec07b82db0a6a0d7434890532ed6450c36786332c12082414d957286bb2a941fb85cd07120e1c87f865b0c723a4a1abc00d007a00e407b83e905b60264336429dad86) (ReplayFast.packedGroup 6 0x41401180870222056c14e82892c2604f2082c2210e7e1a5412486f3086e08b410f85f706d20af4082845288b32b8400f8c2c853b107c28b421f8c6e18fc10f861503ce0794011422d8b5215d425a421f8bee1bcc31b863f29fe0e9410f86151f1604f4b9b421f83d2048620f822a820b1cfc2d8922b044208ac308820f0222008c3ab81051e224c0420f410597f6107a007c2210c7e45ac2b896b30c661f1c3a691932ea2003c00880190976039408681e72e96578c33686150eee1e74121865d0a5208b416f865b0e2608dca4f8255083e048410f9389020a025c325924124e1087e6cd906f1fda09bc5b041218e26416420f9389020a490485b400fa2d65acc8c987c70d36088431f83c9043e003c14e87950dc21ffc09084590e8a242408e86f308fb11dc45b429da3261d34319866f01da0a748c689092301003e3a691930c661a6c11084ed045a0a748c082db12121d9c0078774853b004c11b894d298508b62b884df2bc613b48c982210f2a1b8422c8908843f08841e4916b2d661f1c3a697510c6615c434d863f08fa008c3ca824b03ca05ac337834b10221d1414e88b7057a426c45e84df043708b410d871b043d22f6b5987c70e9a0d8c076866f0c7e3e6c3cf82c106150a7632f84b9053922de21b9028916703940f3974a91631abc04248af8f2a13fa1cfc39f16364d321f3c63f07ce1da6110802302021da2455c60f0bfa01143b4c04d0a011d9e3b3876903b2024c3da42c3a7920d5a15fc2c3057d173616185cc91530b0c967489f8586636a1c6c2c30719227616191a883430b0c0d0489b858653ba0b8c2c302e10fa6c4183e880ff0b0c03f42ed85da0fa244ad18b07d1032616180c8814f0b0c053415d85860572335c66b07d110d621a83e88e7b0b0c39e45a58b4a0fa2006c00d07d10c8e161832287eb0b0c1fa489185865af2447c2c322e122361618f4291170b0c902462b8c560fa2444c2c323b122161618fc890f70b0c68c48798586562243ac2c3294521be1618ffa90db0b0cbb7486b8586242a434c2c32731219e1618fde90bb0b0c7614855924e0fa2427c84f07d1213643583e8891b12341f4484b9cca0fa2424c2c322dd071e16181c6908f0b0c44a484585864b22420c2c3123920b6161930a8fb30b0c3ec4827858660ea411c2c329d5207e1619070903b0b0c82348198586512a40bc2c3173d20561618b1490235bac1f4480d99c20fa2405ccdb07d120261619006900f0b0c9274803858621d21efc2c307bd1f3e16187ce90030b0c92647f38586563a3f3c2c320a51f6e79283e88faf0b0c7fe47cd858642423dbc2c311351ec6161922c8f330b0cc564589858616223cbc2c323ad000e16180028f2b0b0c99f44838586120a3c9d3e307d11e2e161983e8eff0b0cc1c477b858650aa3b1c2c319711d8616197a88ebb5f5c1f44757858650c23a9c2c328f51d46161937e8e930b0ca33473f8586587239dc2c32ca91cce161889e8e630b0ca4947178586592a384c2c32af51c1e161958a8e0b0b0cace470385864e2a37fc2c31b211bf616190888df70b0ca6f46f785864eca37ac2c328f91bc6161925e8dcf0b0c8e046e585864772370c2c322b90d7e1af83e88da70b0c8ad46cb85862332361c2c322e91ace16191488127024c1f446ad8dee0fa2355c6f507d11a96161910086070c0c1f442f785ee0fa211cc23907d10936161824c85e70bcc1f442ff85fe0fa21f9c3f307d10ba617483e885eb0bd41f442f985f20fa2077c0ef07d10b9e17383e885bf0b7c1f442e385c60fa2159c2b307d10ad615a83e881cf039c1f44237846e0fa2123c2c3048d09261618248848b0b0c122435385860d4a1aac2c306a90ae616182b88d3b0b0c38440f9858603e2187c30f07d10c2618483e88d231bec1f4423b84760fa2182c30507d119ce161870288030b0c20044038586100a1fdc2c307f50d2e1a583e881c7038c1f440e981d20fa2158c2b107d119c687e83e88cdf1bfc1f4461793d24e9c1f440ed81da0fa22f6d83d004512d615e8453886e1dd2220cc9b19e20b1466b441b8c621ed220ad0b1157d0fae0e68d651d063d2c78381bd04de28a21a4d04520ba38cc1638ea70af6409a00ec7870039059600683e914260594530431786fa3bf2119c00d03ea0fa2103ccef046507d67b18eef05a63cb20d9c00d03d20faa0d2d18f2a11015e1c787c5002a10640d281b314f6015c2f5871680af00543e28a7b292e205440481db00ae07d4bd381df062e1d545e841b3801a300c1f441a5871e10641a487c5002a2c0c3bc929911e623dc90891f5034a0b6c0d941a594260694492800d07d22afc6af87932e66077c39a86170bda15c42ec88f119ce496ca61820708ba059cb93810b08822bea0d9c00d07d20cb40d94349871e1f1400a800d07d20d2420a8b028693106c006834907d1106e3bc8781182d0d260fe816506910e3e0d5838e882b2b5c25a8415173617b4c0d438f8f8a2b3a0d5c1ab001a0fa413487c5069e3014375832d20c627f483241ab8f8a2db400683e904d21f141c78c05166a49fc375833b02ca23a45ed88cb083606ac40887230e2609c4800438f8f8a301400683e904d21f1459a927f11c24884bb08405071e1c4c857400f801e114a336c00f0dcd19ae00798088ccb003ca694459801e116209ec00f0279)) (q (ReplayFast.packedGroup 6 0x45cc3cc800916321b7c2c482fb0dea0a3437f81d08a2f33ec67e861488530b6c40e842907763d52287cc6f2462346a09bcf05026d10a637a82db0f2a1ebc16d87b307df21bc3e4976a819b033421483ef08ad128e3a783a685df2f9c00f8ac481a30b4c1be80d11df9051e1e5814685a7034477542c58d1a128a068c379070e3d2204cc379070e0264a3180d12492143c3f582d3058a428c80c82f105de47441e691b68a1f0e1c1bc80d10a1e3dc4166901928064292068c379070e034416b850f214504e609c838706f2343a09ccce506fa3342068c0d10271143e01e946289b7187426d450d83b6187ca2182fa872f54e41cb96c48a17325c654837919490ff600683f30f8d096e6538ca306f632020e8c1d1209641641bd8eb683a3074438d8edd213a0dec86341d1a19642841bd8ee0815711ec05541399bde0df46fc4131801a0ff2095c13102563522097c12f04b504d66dd81390269037e7ac81d11e790086019800d233615ec42887ef01be01940108c2c89c318f428c44b385b60f1c0b7836c892b43ac7ea83812125123e2a1854713d5105e2a18537065e105a1c2c38500ca087a214c74724a9105e2a1853718410dfe64a8c8106fe328a120c2db0ef6195c120441185f20b6c00093f70cae1dec17c82fb00020d741e287f28813407c86282cf1c550f9e1c48986873700fc5b5824c86d345ec349869c86cf0194561433b8312008a08bc09f0bce156408b42fb85b600d419d82fb07350d0e29d859d232d0bee19d82db006a00343e18bd10dd600e417d433b85b60d9c1a18369003e0cec1f387a1178d0f9e16d836706860da400f833b03b6187c1f39563015e49f45e543e786d2007c20c833a86d30da41a1c34306761f0c16d853115610e3e3ca850686d30d9c16d8ab486cf0d0c16d806508520cec1b38ab307fa0194204942f0a86152430c8ab9156e5e2455e436785b6019419d87cb082210bc19f83f315821de4bbe92508687007c343433b85b62c7a14ecab300ca2ef212dcf051b76049c70c420f981a019456b41d78d2a19ca0d5c25b158905f6c46916a828f075c40b412d8d2a227208cd5392601003e28185010d2a12e4339400b8016105c0078555022a12dc94894ad0c92575445987690b825102007c00b001a046437087c3001e0b6c2c4843b007223943db888b19ce083c0ef400f8016003408c86e10f8a1f0c110800f03fa0e3c096822b00921f240ef803f0e26051c94385f5043e12520a3c04f21a104b6389843920c90466005834f020b1c4c79c400f801607f400f87c30355002e08287c102320414007804d2a5e01144b98049001618dc110848f025a0b6c3d5820d0a06141c29484b3028e0cdc0be8afb15da284c55f829d08d60eac11c850b2dea221a0bec20d06d222b495285172a46282ca118ab6828f11645718adf15b6548ca1b412d8442003c0058049091e0464082804d2a5e01144b9814700ca007c1c2845914da307c6148a7302fa11ac1a18b771292204c096833b0e6a212a1a1c065047a17cc5e44147958a0d0c3588105001e013402289732a5e046402484e1043e0884005848f066e143c0a383670e9e0f9c450887d244214342d893968a1b2b1c35a8a9908d64d446b9940b01fa4e4c549448f8bce14321b3c58f12e6087c1b3848f1421163e55b86b5151d0d9e1b388ad254a087c1d5967110961cd490f8af915d6204c54d4147809a01144b9821f129a08f42c78abd1422051ca11458f843e123a28bca0f28462aea247d437114a20144519135114221f431b87250dbe141c87084b30f6a1cd4a399739091e5b8c505448fa9361214507848f1575143e082800f009a54bc024834302322bfc57686b5153a253411e8a13082a206c55f4343820a003c026804512e654bc08c84e1043e1c9c2878ae3067e0d0c11c8a9c8a1f013402289730a1e138410f8637066e116456d943708d64f3c390450f95be0cfc1a182391531138610f87e9093f233c92388c510fa50dc57c8aeb0c8617a4a4d43e7843e088411e85f706ce2844a1b8a1286cf087c1b4829d843e2bec57688131539087e10f8afb0a662bb210fc5490a6e2ba20fbc7292a22192a08cc105001e0134a97804512e600fc0058009000e18dc110855f22a6203445581f707ce12ac36f869509661ac435c86c5023a091c1b3814b09c2490419f81188297007c3f4411989c210bc42c88cb0e45041e29b8af8801f0414007855f0bc6041c08c874f02964ce4370414b8abe04643a78221053a30dc34a824882331e542e38244820f157c31b82210c7e19bc40680ed10222254121869b231a182425c83c9086e163c08c849f0ce21c34179821a820b4de43e3400f801e088431f8637020a19bc076829d0a0e140c8708609097212ec1e4821f0f6a585c3b88191069644fc08380870296575210fc3f3043d138622c8ad315c62b7c30c95dc86d3025c325421f844204820a3c097244d0416007863704420414624829d049a1d4c32a86570d1e1c340a384bb01ca141a0a3c21f0c6e0f240a385070a06184409e814d29922de215dcdc320fe0b3c70e420f8576143a0a3c3fb03d23f3c10d8147041d087e31b821e853b18dc16d874f043f1ed493b84d321c2051c072813d8792083a082c00f2a5e088434a86390de61e8c3ce873f049210dc116821f0c2213a425d84e10792) (q (ReplayFast.packedGroup 6 0x340a780bb28064fdc32b865f01f61b1c3b780b700e204bc0758ba51daa0e9c343816583ba2ac2097c82d04b20992038c07101f21b941cc40fb801a02dc43a8d84816f55cc7b64095896e082200ec5210a4611cc3874005833e18f43e28095006210e421d8329001a62d444484b7003a02eca0187f3229a1acc44788692e521c8c0029651025e4f64a09852909e616b42d983550c2a26241ec81df074229ccb3082a30d621f0c343839d0dd607da002c7f301f652c42798004803b003404a8889100e00c421d825d016e594443481d305fa0074a098f5f02ca007c2a7893313410596006843b012a097405b8869003a2224b2883f5102a1f1419487cb02c9007604a800d316a074c27e835511120974b28819f096e201c31e8439087600741ee9287251207a499e85b10b6e4544424425d887600340188095033e62d464e84b705fa082629097410d5245e20e9c00d006210ec64e419f8876505a04ac7c5012a074c0cf800d006210ec1048d952a860974895871284bb365431b8d3119822212104c095033e00341aa80311122082488e80a304ba1b141514209833e02540e98031087600346ca86d1038e19cc3a880090d2649540ef8ba51ecd02560068031087636540cf86d1001a08243d488011122074c31984f709e210ecaa18757098a1b7c018832923c2192413182b7012a3d8477d8f571eea17cc33442b788763d7a131c1dd012a127c3924209833e550c00686d10eae074c3e188010ea21f342b5863d0412182c17293d90b5a47f2104c19f0da200343ab87c30f9a15ac3398751038e03140e983551f164af42da951a83a7067c00687b30f3a1ea4018843b001a36543ec8757038e550c8f080c50eed067e0068031087637ca07dc7570f9e25943598208800b1d5c11286f70182001408f910f000e170428f8680814f42b41678e268063029c006843b006238e2053c43b001a1f0c0968f64812b1fe42a2853b15f501fe2bb81692329015e000962e801f00341aa80150f861b84018843908760ca4053805700fe03ec50a8a010dd61874af28a0b0abe003c04a85031b9a12aa07dc43b087200c402b807f014e00341aa800b2eaa29fa007c3550abe1b846e3812d22c21a5400797290bea056412485ff0422568202bc0a7001a0d543e18056814f00c421c843b014d01fe3e1800d03ba067ca60807f07b9029e3e1800d0f660d5400088391e4662e419081451cad00c621c843b001a1d5c01880fb069e1b843e187050e52029c0e986c307b6098c88782090b621fea131c00d01f60d3c21c87c30062545c28482632ae61d1c7b542638886098a0e9c43b087203ec1a780a7001a222c28483a50d3221ec1f540a7801a0054382804903a609249598657299254042ec80a683a701241c991a281f700c4b0d951708763d8c6ed800d0dda53cc5644031801a1d5c284843900620d3c370959105d61c14445850721c217fcacf8095069e10ec1f54031801a52e401885710c6608fc45a81d301f508fe3ab8721071d074e0068355052e08fc15b86ff03a50ade15b87550bb2114a0e9c43b1ec9047e8878965079100c6006843b08720d5411081d3023e00c4a55910f12ca07a41e4823d0645047e14a8297023d0ae645a888483a7003421c8355052a0a5c3e78031023f07349e886f506ad00c600694b906aa0a5401882b90dee54040e9403183be003421d843929721d5c018872103321e54283863725662c6c7b34031801a0d541108439087608f401883932a0253fc13a8748806300341aa823f047a077c018843b29720a5414b875704421f0c76d811f0a622c6c1ed87e709d63d9a3f3cf8b08be1dd2298c4390876003429881d2823f00343ab85ff0a0e119c2a8811f03a710ec1948e510f96264a018c00d087652e41aa8297006218dc4468edb290900c63ab81d30a0a1e543688edb038e22d43ce80c5102e3e6c7c585b30061098e7aa8f0d0fce1fbc13187091df11fe62a289ac8fcf1f9c7aa47ef9eaa3c341378d6e8fcf3c341388f808f97271cbcd406b8b5a16c403547a19a9a36e23bbd60b14ea172e2e588968ec362d49d884fd0172440c3aec79d10911d1e3758b7e81f71d5c3b080fb05711d063368ab48e7b077c5e347298f8a0d4a391c03b00860732390c1c700125e722f0c31d0bc11a760fd8ab48d0f07ec55f466d80ca2ac232ec61b3051196e5768aff2dca2c0a321caff14722c0a116c5350459114e29a84528c730ddc8cf41e3881e078a118c3770461032600a87f8814f0324053432b8df20caa03fc73d00fd18ae2999350883700d420d438d871a0b9a2fbcc35061117a6a64800c860b520418245c7867251422d3cd2b05f5086610c875c8b3b14cc409458f8d2218aa22fc5bb08bd130e2bb88028907130c24141c388161e041d5817f03850c3ea8f830e8b13326c67882c91a5904d6077813484cf0ddc3a0422f84ce08ba23acc9b1a5a0b3466b413780b20aaa097c7570dfe11d2095c12f1ad604dc0958d50826b08e4187412f825e04d22bdcf2d1c42376a298c0c10e921bda28cc66f0a050f9613a83e488531bd416d84290f4e14c458d92630cce1e64004881d05f61f9c28c45318f4e0b6c3ca86f50f9203dc2014137826e3c146b5452d9a160dec6494519a992169a214c5190d321b7c21486f505f60b6c40e86c30a5914663cc803f0b12) (ReplayFast.packedGroup 6 0x45846298571001e45ac68980d9090a30740328aea84cb09948b080d90ae2003c8b5830304f20a1c1a781bd191e12142268b7b10c20a2441498c5189d0d3e8b095f501b215c4131427984f2458462b4303a2c20bdc1818c5d06470a5c1a9430384ca4584afa80d90ae2098c0de8c8081b332ac06c827985b60bdc2da85a90efe23ec3ba4265a2c203862b88577009202440cb40d98ae215dc06c80e101b215c4007916b04ca0c0c1ca8278860715dc2ba837101b1099606c85750aee0b6c1b84171903a0bd2070c0490726067206cc0d91a36342c07082fb05e614b41be86f51a85038669680d98ae215dc06c804901c20b6c0ce40e181c20c0c0b882df0ae2003c8b58c9b0c1217e4283826518ae347c00784851a4e34bc12ec2971f7905c607080d90c1217e42b8800f22d60c0c2838d071a221bd46388d1f1a66315c268837d17d62ecc242825d1a4d038606c85b50c1217e42b8800f22d60c0c28385a9052a05c447380e10ae2003c8b5800d05be326c1328449064503862b8800f22d6347a06cc6090bf215c4007916b0606141c06c88e7052a038434c887b1a3e003463884d10647533c56440d98c1217e42b8800f22d60c0c28380d905e631c418186090bf215c4007916b0a0e03641798f8d0bf20034afa86090ae2003c8b585071a3e1344506806514cd0366afa8571001e45ac06c82db05f61dfc1918d1318de314c6458d1709a212140bf8a70864715c4007916b06460d3c0bf837b244a34221a7c571001e45ac6478c91188a13442428bea864715c4007916b18ea31940bf922481b357d47c68571001e45ac5028a51244a036463a430385ea37342da85a906061bd43ba43158b6a16a46e6877486070bd40228571001e45ac18a8d3b0f320c0a18ac411060737342b8800f22d609e468f8d272cba57d462b8f8d090a293a070c5f90ae2003c8b586090a0e038212dc2db0f2a0bca007c00f009a15c42ba857719560b6c17d879506060fcc1b9819d04b50c0e007857119560b6c3ca82ff007a403434d85750b6a16a4c1242e5800a3dda15bc06515ed09960068d1f18e219fc05984d1299e112a12ec68f0905003e12e800e83ef2c040328c2e81c334b42b880e104f22fd2070d05518e1003e2da85a901c20e6c00740218a1e0adc1328c65071231ea007c00f19560b9c64d803d1fd200d47e0802081c30b940068303007a0bec7e095f50b5216cc25681f7001e11ec36283ad2bea251407043038b5216cc256876f1f8257d418142e58b5216cc17284ac860715c413c8f8d04c503862b88c8b18de346c6768d132246019407042e58d8a1ec215bc50f19260e246a142658dbe0b542878c890712340a0fbc5b30b5207dc256877f05e632aa0fbc2950dfa16cc2d48cb5094e05540cdc00d06b100866338cbd19661344010400f8b6616a40078dcd05ea1bf4256400f808a16cc2d4800f095a1b14be9400f8b6616a465a84a702a2003cc5a82ff2c36326c1108f9119e20bfc18a8c7e801f08842b885770b6616a4132855f056e003c172804528e2207444d877b0d1e12b423886fd0146008c0cd80bb19360c0c0ef81f6860734ec164868285cb003c15b86090b6617e42d485070e7e1bec01f9786801f0adc13285510abe18242d985b50bf216a416d83030a0e1a5400784ad22c221ec172828b193615cc190c7130d5d003e16d8321052e003a190c69505ca326c2b986d10d7a211a181c2db056e09942af84f506061c1c14b94b90b110c0e13284f5008a0b6c15b855f044215dc2d985a9095a0c5c2c480bb0606008a18bc295001f003c1ad430388e25642175cc9b05cb31c41638cf0804315c46338cb3198a32040598020856f18242fc82e50a0e08842ba848d001a09942af85b30b521ae415b84ac85cb0bfc65542b7844200fc15b82e529720bd47c88c9b193e0c5463e42e58c1217e4283803d19550ade30485f903ee141c65582db0e7d099630485b30bf216a427f85010952129c384830284c7077c5358065142108263368a3e83ef08240fb947104bb0b6c6554209992a32ac17d88ed07f6100c1bf8c81078a0e2c0008cc50f5e32f20fbd4b9000232f20eecea705963a620e9c5430a9e26a20d9d05115ea035c4d6419f85a63ed204cc50b01320c5c16941658692077a097c16f02d20e9207dc849113a33fa05bc73f115d00c60188071016e001418287a3001a1ecc27a8fb90fae1dbca86871f20c902de002800d00e200c4182812f016e1104aca843d01f6208c309879d023e593c1e983a30825047e097917b109260043ce91b681f70e9c20940b7812a0e9c0028071060a00540218ba50f860034018800500e20c1407d87b2812b005400280710062003408f8031012a02da097c7a909fa1eca08fc3050de2066407dc4fb19cd02de3e2800d0f861ecc343975102c9025600a800500e20c141bb9463236a3b52038c7c3007200c63268005801a10ec0188071193a1f0c00680050f6610ec01880711b2a054c0a28095282d01c6002834f006210e421d800d044a01c4a5589650f9e4a1c08f81b3038e532437f94b10b62170432b865f029a05147e59483275a1dbc363857f074d01c63e180050f8a0d3c00a80310876003403887b31122071c3688011100219cc3a8825911e2540476a83a70bc101c6018843b001a37cc00287c5069e005401884390876))))) (q (q (q (ReplayFast.packedGroup 6 0x13641738e0d01661b2401981e102661b148b54033806605e20f0c2fb007a13641738e0d0d920bfc0bd80b305b64604be28025026605e633f84d1117d04ce85d8ec70706420a06ec535006a1b1415e978b097a1592013c09905b603741068069005e04c43d38027006a28e422c858115c50376034802f02621e9c01382db013200d451c8179019e2a0cab08ae0819f0bec0f092f5168a443489992f0805f01a41db876f004f0bcc17f803d05ce0b6c65a82fb02f6136470680b30d925fec4188833106a20bc43287e10fda230401780cf1aaa3b347588027026645fc06e8ec7098a133c9ef8ec8819f0bec01e84d905ce383436482ff02f602cc17982db196a0b24067837d22fe3afc8c0828d1ba1033e4af80270266037426284cf09a225849ef8ed6805f0bec1738e0d05fe05ec059803d09b20bcc16d8cb511ba00bc06782c907120dec6cf9099050204cc0de918100f20a3402a8ff0819f0bec17f817b005e00f426c82e71c1a02cc17982db196a033c4af905b217604cc06e84c5099e4f7c4b040cf85e60b6c17d83832086420c8c0828d06223a7a034c09900d20bec16d877f08060fec40f824d0ef610a43d58009019e2c6426c817b05aa04e61648ede819f10a406782fa813301a417d82db001a1f0c0028131027202641e281cb103e1dec21480cf9c16033c15d41cb8f8604c41e2807081331dbc09c8005001a01a417d82db0132207c3bd84d902f60b54164979a82f70b1c49f409981320bea09cc7c30071037e17d80d181a2037a04ac13b05f501a6345868f0cb20b6c17d809521fe01a404cc00d0132037c17d406985f61a2c34782db0cb2025487f817b0fd61a2432a87730eda1b0435f813900d2067c14d87eb04c2194462f8c4d2ff101a617d87eb02720a6c16d8cd51f8601a4328819f04d654c46be81a5039611e438e8fc509c2160a0cfcb6300ca2a4209cc29b033e04e4169830100d20de40328fc71f29025632c868f0d160b6c17d8d4706de0dc419f817b0d1205b4360923305f6351c1e280950f860fcc1d68f52812b0bec6a383c505b60dcc04a840286e700d400687c6867f05ec347868905f61a2c6a383c50bee00d440383fc82f70dfc19f868d0d161a3c32c87730d7e0ddc098800507f60be417d82db006a0dbc1b9880b0ada144424a817b16950dce17d8d4702e614d41da8b4b06e509a61348ae286ff001420f8377800a00d43e386c128790dce01a834f17ce2b14057c0af16550d3e03292ef14fd0cfe16d8035000a0bec345868f02760664346952f0f8d0c4e5e2853b139d067e1c3837d033d0b26164838906f64132164ceb906fa3aba15dc2bb0712224c75042c7858e38941bd8e2e858f0e241c18e1e819f10a417d80cf058e224c1648e43077e0c4c71f42c78852033c17d8dc31b820e2470540cf85f60b1c16a8377207e0cfc755886d0cb2207c81d80cf06fa43fc80b433f8712408218ac429103a0c2a181c0c522ad051e1e083c5028d0a1e032820b22d109e681882cb1c7909961a0833f13a5098e89284b084bb0884112830684b7274c29d8be284b314ec2a68c1a84a3190434e4131880204c206bd37d01ad091e3c38762848b1e6c3c640d7934e035c56e417b841a49020bcc1fb15c502c63708502814f198c1ef407b84e20a1c6ba402d9086102470580cf005a352c4738e27059e406a016c0cf014e382c421802d090a05e412282cf0faa3f84428901b05121f9416d82fb0f6e091c7528655230a39840938053016205ec03d42459bf60a2471382db048e36a41224179819e029c0bc8250843b049417240a79c16210c05382cf203a096c80d40a79c16210c7148e0304b6029a0bcc82b10c61bb41d840cf9c16210c8108e2d043a42b417d88e704b6352c85c84850cf209648668ba10dea097c1448ecb1ff20154128882b019e218c0bc844c84b342b412d90b90cf20b6c12e87b7048e09147658655000e19dc430882904a209647fc425d890a097c1448ff90d3e1adc24288b91176218c3f183b101ae01f20a1c8a10cb9036606c81430f8a26620a1c26313361de412e89910832050c4c74263931e01943e1899484bb007c4c740d9932a01944c7409181b2024401a89a307c226cc286899281b303844e980d904ba0fb44ee425d81c2274c17d89a30ef2024449c89d90bb6007c00689b303b65b444eb84db114623ccbcb81f78b324e72070c0651345036601a80d907c226ca06cc0d901224bd44d140d9812226941f8887e812300d413489ac80af10b417d402b8ae203640ef800f0056015c14a814f1f6e519202bc02b04ca15c4007916b0c1216cc2fc85a9012213fc32780e100ae540c6bd8cb681c300ac17a86f506290246048802b0ae215dc0a996d300af00ac17a804504ca0364048857104c6453402b402b84ca03642b8800f22d618242fc850717ea00ac070825d2bea098cb1786e90f8207da12ec5f901c215c4007916b01b20994304850717ea09e414a815521a602b2070c571001e45ac06c82650c1217e42838bf504f2038414a93e4805715c4007916b01b2099430485f90a0e2fd413c86010b6616d42db85a90ada1594015852704ba16a42da800f0ae245ac13280d90c1217e42838bf504f24ee404887750f8e1d3c13181992c5e32cc2688c6684f334e463a8c79099631da132c26505ee09e41918d1684f3) (ReplayFast.packedGroup 6 0x12600c8130804300d43e38019806a1f0c03482ef0032024406b8048803301a402b81af00ca006401082f905e60fcc3e187ab0f4e0bec0249241083e032410a84b3029a045424a8ff3082d015e00c809507e61f0c3c78056812b1e9c00c8021012e0b6c2bc819905e6025204bc0650f860b6c0d580650032008417c83290f861eac3d687a7000600d421980af10b6174441e8097248e5e2432e8a0c815f0194194843310ae216c40292470c8e192c30d8529015e2fd498e8106815f14a42a480b323d602bc50640b3882e495410f40afa3d62b9c2eb9213037e495a034c34f00d2034a010c0690f862b141a780690032008417383f30f861eac3cf87ad0f4e000c17d82db248202cc7eb80af06da1fac38d909481671f0c00c83f3083d02be31f857703ca1322034c2db041a019400c83f30f860b6c03481fb01660372034c065015d0086010806901b202be00c83f30f861e9c17d80af02e6060c2c880ce81b31f0c0108ac480d300843e1803504d2008400c83f30f8600d406c8069141203764078a5a81b3006401087c307e6034c059c2fb05b6083486180b280af019417d8035041e284c3c0840b0386015c0b9864281af01943e1801907e6490406c402180ca00641f98ac300424bbc0328a7f0816012400c83f30f8614d406c809101d20482024c7c3009100863e18021009300d43f4402181ae00843d58019061201243e1801907e6019492083670f02015c502404980ca00641f987c324820364024809081b30d1c0d4842f0bd6214c42d9221248e552c2cc87b8809300641f987c30a6a107c1a7822b009247ea06bc02101a600641f987c3015f0b6c0fd820d169602ba069c7c3158902ce2868b3880431eac00c83090f860bec010820b00320fcc17d82db006a019497780b3082a05fc30c89ff140e102c0d480d9001608d40d340b380ca05cc0598a39142102ce00c83f302e6034c032878f05f600d41d58a390166190c41e840b0a7215bc048800b2fb9034e0328a3915a9033e16d803515c2302c616820d019d00863d3802100320fcc00182fb05b605cc16181390e362ea41c18389210902ce00c87c302e60fcc17d82db1472082c14392ef0d0a2a040e189fe804305cc3d587a705f613643d587a705f6008483f838920ad00863e182fb00420cdc105402180320fcc3d3800305b60b0a00cc7c307f6035c07a87ab0f4e0064010802b1929008617d82db0c4a3f04010401981ae03743d582db0032000406984f90d4a02ca00cc179003203d43e1879f0f5a1e9c00182db01a60d4c06f8147033216ac4048c9681a705e41e2879f0f5a1e9c17d80d3028d035e3e183fb0f5a1e7c06e80f50002035c64a8c97028d035e06e82410001034e6528c830706331a04ccf3d0b263a0200cc0dd0f4e0bec00c8099000202ec43488191a8d026600c80f501ba1e7c3d682db000204ac1e291d5192e1b4c331402f802652dcaea401981ba1f0c3d587ad0f4e026400c88e705b61e5419482fb000204ac099859502f6073401786db0a0e4df417d803515e6265c06b80f1036500be0e682db0dce0fec1e094b1005e358c06981aa82670b6c3528001016702cca6440198f8603d406e879f0f5a000464a8c97003102663d584f902661e9c3d6879f0f56037407a809905b61a940bc8c6718d2205a0bcc00101b904ce3d387ad0f3e1eac06e80f5013204cc00082db0d4a0b546508c9f102d04ce3d584f88133026427c82d505f6000409590811e760e0c79440998132000417d817b02570f141c6409985f60b6c6fc8c6d0c4a37b46df8383013237ba07ac0dd059a1f0c3d583fb0256037416687ab1e4603d43e183fb0f3e1eb43d3822905f6351c4768147198e0e04652412b878a3c8a07ac7c307f6037416b82290f561e9c2d340df813a4f441ab40dd81ba1f0c3d5879f0f5a1e9c17d82db1f1232fc65e8ef907160e047458f4701ea48348818a6501be1b941fd8585236103d63e183c507f5037e16d8a6501ea46d206ec7ab0f5a1e9c7aa8f8905b61e5417d838906fa3a2c7a3804902d606ea059d16510d63eea053c3e71f1102661e286d3014d01a6504801f14d900f60c7833a806705a4a6e4019828e0fea001c099006a1f1c01e876f0032026416d87ab0f5a1e7c00183f3248a0252001c09500660fec1e383c50006483201ec76f0032037a019c2fb198e325c1c38ca880070b6c4768a65000654ba013c7df0a86113a00cc2db0032009c0348099006a1f1c1f9873680331b1416d80272eca12cc034823905e60bfc65a80990a6a00d43b9876d0d761f1c3d6879f07e636ac1b68013003200cc23c85c50a5655442108cae806718f430a85c50a3a1454019841f042900ce0ad812b005f1cac97789d2804f02642cf82db004e0124be28069007a0b9c65a80990a6a1e9c3d6879f0ee64fd436282bd005e18fc9e697c12e4e13540cc402f85b614d402497c527ea0af436283f305e600f41738cb505f610845a5909520121c7401780dd21d100be173803d00920fcc2108b4b005e0bec84a82f320121c7416d97c105fe00d436a803322d643bc283913d0c7a159469a403387e62d2c21081890a6a07540458d670b7a008c7cd80bf109e0242017c2db2f825c9c0cc83b3196244f2013c06905e60bec01781310f1e1e9c0138065147200cc19b82c880670bec17f817b007a)) (q (ReplayFast.packedGroup 6 0x41820cbc0011bb506560008e5e83070004783417580023592098c0011e9504ae0008e708203000481740af8002398a02bc0012061010e0008da0806f051c00082e11c6900563758146801b015c15f4003801a004c0378003006d0036009874f036a00040068043002a02bc4b980b2815f00040068043015d0056000800d00860c147bb80130e9e0e9c025800d00860694661806f0f3a465427684e50a6a18dc08094ad0b7e008c0f380148203000400680b3008714d403784fb2a5e004c3a786f90de610dc02183572da60e9a021c001001a004c037810109f654bc27a87c10f3a1d3c66186370ee60e9cb698043025621a4011817510820e147dc412b8df21bcc09580e5104e08b41ad41018de61be421b84fb2a5e13d43ce874f198618dcbac86b9074e0474b6980430aea440c16c40f780021e82037c001033500560008b4b084238c2009c7c1000200346ca800101ee004c3c387830f3618e2009c001002a0034009830702a6036c3e186371e2a060c86e40158002004c07580f7001a1be43d1879d09f60054aca8441023e065c0378ed4802b1f0c3d184e909ea1e7437c801301ee14d4006814f002a18f4a569503020216cc0cb811e802b14d400a80010f4608c200ac4fb09ea039407581a7070a247c2f184a9023a46b41b58744802703dc3e1800d0c6e06543d1879d002604c413280011f52005483341a780023d7a098c00102620c120cac001060e004e3e1801281ef1f0c00680f71eee06520d2c0011319065600080f70f821f0c0068305060e13d47dc866d1792153c4e740f7801a03dc000800d034a051464e80010f8613d40ca8f5e834b00046ca800c8337327400641978002130c0b48ebc832b125c33685490a6e5d745e0402f80023652009cf77001b004c2518001005e004c337830d032a03b400687c1031e19b44e7829d16462c2c5e44195802600343e080b5031f0004a094119a182431c38c90ca805f0fa4017406788ee171403386ae805f00043c380130cde0c1c194830d01da032c0068637023215dc0f583e3257a101401794130e8219b44e78b23178a0c4c0ed8d86823300041b181190f0e61e4006842483071c640a3411b8002496208cc00103d20462009c001002619bc18680ef0a6a19ac08d867106c6035c49a87850c0a06748d985db065606c423e81d882370004337830d002614d400680ed01de0c1c0c1874f033a0d640738094816b1d04336801f1791004e00081690f1e1314337830d01da039c009816b260202d4000816b02d24c04006841f295502d6000800d0236108c1dc83ff1e363bc47b58e530d9202d415741839bc6065a0bfd52d311a5462015c02b0d2a033415c823e82f700046fe82cf1fc505e60328aec82cb11ecad9415f80ca2b9a0a5c00102a25504187414780023d8a09cc001195600047bb8039110a0062099c0010b7218f469298651af504c600095950882208a095c001017602e4aca8441236d04860008d2e80d705140a7806a82130d540cd410780023d8207dc0011c7103de00092f281eb00046f940f1800207d2002c00506a502a625c80a880d301a4a8580f11b0635e2078c27f1315037e8ca970681bb0f24af0406f832a01bc0ce40c380b2030a067c009019d036631b823e81af198432c81d90ce1034e19182f6819f1d7ca6440cd8da219ca064c66d04a100d601a870b0ac6156c3c540b38e264daa01ac5d5006a18ec42e80af9eee0c12053cd7d004502465a5814b248101c66a08d3f19fd015e32b8878808b011434a87608093000479640318062012405d80010bd21b5c7b240498062001400680011c72188c27a8f2d25ca3bbc78c8dc700023d7c4fb8001051a1ce2018c005001a000401880399bb64d147964031800200340028cab195a00642bd8edb001a1ea444240199ec63cb416a8dda80175964987916a800700c40b780030032011411380b90046003431180050002222400581ef07a210f2018c003001a188c00c84fd0d2a001400087c3025a34c419680fa80331f0c00080030062001400680190dc2013431184ed09ee0e4c11381d710de3b6c3668cf305d6015c0b7837503da09d40269193311a45ac04786c521650066018800307260034311801900720004002800d03be3b6c1a440398c66241a018c6230006003400c873f1c961cec3ca800500020594390800c80331bd439783950f46498c3ca87c880070014006800100060064182830f00431b443d1875080330064a308030803300140008232802f00042bd400380061f0c006886f000a0004018843d079e0a4200ac38b1d65000e0008005060e000c1e78001000a10f2001c005021200060008021012201c400c803901ee0014006800300920f2c1e6801711da02ec43480152b0e138cac383cb079a0b6c0cc81f30a6a3e1c9928703053e057c06681a4802f00e400b409180020084002800d003200e40488021000a003421482db0f2a03dc04c8869002a339c0cc4099a2ca01bc7dd409188520bec5bc812b0121025601e85db01150006010801900720084002800d05f600040e5835c80030bec214809502560004053929a812f00fc39f409581320254747837b1e9102561be83891cfd0246048809505aa0eec6eb837d1bd102567a38f8906fa3d52048cf3b0dde3caa03dc5b30aea22c2034d50b04fa01ea02bd19506d1) (q (ReplayFast.packedGroup 6 0x9acadf845109ca13b406687a92a8615c4442863b110a192406781d6804b0fbc349802522d6119c2308009038e084a012c3ef0d2602cc276849b2e0e5834b2c802503ea1ecc13595bf06b20dac23d867b04fe015c0f78423024a053407b87a300a609e41c5820680af0dac1ac87b308f609ac0ee82cb015e1e8c02b40af859609fcbf988250fc65ef4057814d05c9048e13e81e105960a02059c26b0842048c00283ef04d61a4c27b823507320db489584e51f1602cc11a82250da20334a64873304021e8c97385bb2385048e09186070c1a1a4c21084f7046a04b43798817000504b61f7869302460334096436daa86084e001812d913a0db2091c693084211541f7826b0442092412682970b5e10940969729085202fc1c791c3042623541cf8122885309ac0ac82e4884b09ac14b85af0f46470a211c2e504d508d63058605046908062d98575040212ba210c3ef0d2609ac36587b3300256fcb2c86cf051a50043e0832c87df1a4c27d890308d2175c13587b30fb21cc438b87a903b218a417e886704f618ec09943c1895a05e2196c3fb069a14bc15bc3c100ca2bea05bc603116a02da135c32d0091091e12383a484d318dc1194265856e0fba11ac6130eb906a61358265090a06a20d9c1b3046a1214134441f8f520a1a20ec5610f821eca20bc637048e08ca130c787074909060ba8107090a09020abc12b090a0982094c1570252038213dc14f02ea067c20b814702a6069c38c81071b9a09ea20bcdc704f707d413d8130869356341a4879d2205104eaea85ec882305e40cf86b5019e3de217fc14f029205541a5802f034e1d5c32480ce80171c2c005429b8c160e42143c28705360bfc442440b857258d414343fd858207ea1ecc46d02f10386070840a87a70ff41ec854f07a50f1e1e38065150d0efe5068065077d02460f9814f03f500c60188090816b00c405a40278062009a069c03101a5032601880c8806b00c401a425980620962104c0310411102e01889d284b700c412d440980624bea177c03105dd100e0188740880300c422743ff80621f7a1fec031091d0fee0188416853b00c414e41ab806206aa1fac031113d0fce01884be869b00c41a641e38062078a1dec03107790fc601887e8837300c40dc43ef806249ca164c03105910fb6018959687d700c443843e98062559a1f3c0312ab90f960188be887c700c44ac43e1806225521efc03118410f760188bc287b700c45f043d98062308a1e9c03113cd0f460188ade879b00c45e243cb806229a21e3c03116850f160188be2878300c461443bf8062299a1ddc03114990ee60188bd2876f00c457143b580622b121d9c03115c90ec60188bc8875b00c45d743a580621f1a1d0c03116550e760188b22873700c421242a190be0a840cf43998f2a0e3445a9194871f178cc20438d8ae2003c8b5438780624d7a1c2c09f02f10dd61ba84ab02f10e0e0518178870351b4310838908550816206810b0a6e165c10289212e46168c2f8975e86ff4c3c0bc41ff83b6187c2cb81ff0b36168ca298644855b0ab40cf437d8666067a1b8c031083d0a3e21893c7146505e6147837102f2103c3e9892d066e16642f5981486e31f041478065276e2bba1b4c62f30d50a3e0188bde847f1c4c1064179806205e460f423da20602ec0078368845700ec01f82b8833f00c40cf415f835a0dc209cc153034d036601897090a8615240af40cf80620e12010c03101b2008434c80cf0492002419686ff0455008614380210571033e01880cf01b3559416640cf80621f1c01880d90eae033c45a8755047a1a643d1850708ce0a3c09c40d980621e943e340cf8dea1e541be80cf0c6608fa067c6f50f2a0df406c80cf0ea50df616687a307dd0dee018841c86f313348ca411d844204b43898fb1229e04721bbc7130435035e15e843706ad000600080d686eb000424040b3800202ca01cc00100710066000801886e700046d742eb80020baa1b6c00126d50976000825c83bb00040ee42638002098a13cc00104f10dae0008e36826b000409a4369800211d21adc00129050d66000844486a7000486e40db8002036a1a7c00107c90d260008440867f00043b3433b80024c52195c0010f250c8e0008670862700042e64311800242aa187c00109610c360008fca86170004a54430980021372176c00105d90c1e000863882bb00040ae4305800210d2180c0010b490bfe0008fcc84ef000413b42fb8002394217cc00124ed0bce00093ac85cf000498042e180023fba16dc0010c2d0b66000902c85ab00045d242d3800249b2167c0010fb50b36000830a8593000478a42c78002630a15fc0012909086600082188577000489242b980020c3a157c0011b4d0a6e000958285230004add428d8002541a143c00106090a060008cd884fb0004639426b800234a2134c0011a4d09960008d2084c3000473742518002429a120c0011eb908d60008d1e846700043da423180024362116c00121bd08ae0009064844f00046d8421f8002438a10ac0011c75083e0008e72841b00047b2420b80023f420fdc001061907d60008eee83e7000418341ef800237220f5c001211907860008cea83bf000484541d7800234920eac0011a45072e0008f5a837f000476841bb800232aa0d9c00118ad06a60008c58834b00041f1419b8002) (ReplayFast.packedGroup 6 0x5c03580e50e9e105a037c02f01f501ae00b800501d600bc072806f00d6105a037c017005e001401b81f3062a1e5411980cd09a501ae3a980f0805f005c03580e5038e01ac00b86f901ca007401d8151005e00dc0018dc728e202dc04385770f4604bc08f406b802e007401d80f905e201ac3849471116a02e405e80370f3a1e8c8818f8b1fd501ae0028037069100be06c8844802f001400c8017000a00dc017806f007100be45a80970039005e00b8005805e001407d4055871e1dd2017c02f22c20072017c055005e0bf40d3402f805e001602a82e5027200dc454806b003a1d5c0e380c51f1600141728155052a028432782fe80d700141728055003a055414a830c80ab036c0bc80550a9a038202ac05501b61f040594057865e0f7a02ac52900ae090c05880550dfe01ac05d835b05e501ae29480570486015420b80db006e01ac28180a927ed0156058852900ae036c0bc8003038a036c0358054816314a402b8243017e000c14b8dcd016102fe3b7841680af1be401b82350f46015a035d16b0eb61e5202bc057003a036c294814f00d61f04067406b8c7a0de44b94057806e1834303805722c222140014057817e015c0e3800280af02fc30886f901b614a401b805728e2194c0978769108201ac93580ce80af184406d852923961e54026812f00ad02fe303860d006e14a405f910302b1036e17280050142007206cc221044a000a053c3d10a6e0eda01bc5fb0c6e18c401b852901b2029c19680b32bda11b40a498650009029e3d480a70031032eaf6832c814f1ea431b80a7019503663d486350c6e032cb2c80370a5218c407098b501b205e400c8355052a0a5c25540d98a9615041a640d381c20f4c2a3806503a60d32065c0cb0f5203c2065c7a9006e18c431b85fb05ca14a419680b3280257b489b8145062502ce0bc80d90a7e0d3201bc0b301961ea407a803701a600740aa831681a702cc3d480cb003100de3d480b3019600dc186801d052a0012066c151003902ee0a7801c816718dc05998b501761ea400c40bb85ca02ce0cb813904d5029ea8a80fa80ff01fc03283e480ff36341d9407d8aae05e203cc5e502f1014e53f8065074100d615c8151006a014c7be4035857203c407694d102a2014c7bd8e551e661c6c7bc82930069014e0f982b9017603c4074825d116a01e479b8cbd0e3e014c7c04079916a1c6438e8c9f1e6a014e3b7876d0ee606d4053403586323c22016c29f055900ae7448178805318649b7401d803a09ac014802d1b9a00aa016c26b00520834a01803501f61a240164035803a00a4135802b87ea0dd2014c423005200ac00e805306ea0fa420e80350f661ea4037c1bb1109014e014802b0846071c39986d1003a20043cb87a9115225cc96e812119864b9a01ac01d09e2157c0bc81a9036622141d24029832e00a4163402d8d96000c44e402b81ea00a6016801d04d600ac014837506760a5c0cf40298a5209ac194822900521b7c01582dd106e231c392402b84d605d4014802b01a600741358375006a108c0a68156806b1a540bc82e5029a157c365820e805705d40148695005a007409380e1005600d41ba805302f2157c3658183063e0402029c01d048100d601480d304d500ae014869504d63b6cadf87a9005500a60ba802d003a00a4135814706ea090401a82e502f215643898230806b05e41728125029a156401a87d510a21f94029812b032a09cc03e40538faa21443f297bd04be001201ac713042900a6014826a805b09ac144800480530a5c002401d803a108a012c0bb048d0076012826b0052011c0a9801d0e16002c016868d2be2139c203401d84d600a40a98025003a373415f940301f5007600e83a4805b051c15f940301b61c641a9401d84d600a413d814502a600940a3801d005a1e9401a824300061bfc3b782be806b011c01280f926aa04cc11e401d8c1e1e14454801d00de036c1fd83bc805b011c134823301f218d4a7295f108c6195432b82bf226e1c42014c02504d600a40168055028e00d41198053062600249ee94e480ab1b84026869b052e53941198785071e114a016c3a5004a051c37586ed04ca18bc2b085050eae002c0fd4029804a03d401281470dd61bb403f826504d61e5437082970dea00a402a802d057d01563ca888d005b157c0be40298dc2097c3ca83950dea09ac14b8289009a00940a386eb0dda01fc1328125005a0dcc170817b037a00a402a8079311a1f749f68a410abe077c38c81ea80ff1a5c012826b00fe1e54370804d052e1d6ca7293ed2322157cb528713057d01fe3cd80250f8207ec0a387a505920c440cf82a32c0a014e10a82d7041500d645481fa804b0fbc029802f006a1a4c03f8717300209ac3d48423004a15c43ca86e1009a0a2414b916d116a1d6c2eb818b22f602cc0a680bf216502ce8e185c3298a104c13a80afa8f20e6c0e5407f806a014c012869304d6117400186f30492093414b875b147216142294057844205640058427019d00d62118053004a0fbc349826b0f662244b1c81a1113a19cc276845108ba1b340bc8057015e474c091828d00fe02cc01a80ce8167109c29140af844e08b4243821e80af1a4c44e8227004a1ecc228817908ba13b4349889100a60fbc135805723a6084a02bc057311a093202bc28d090e0daa029c0250d26)))) (q (q (ReplayFast.packedGroup 6 0xa62e4802881cb1cb412240df81960aba006c00d05d10006002800081b7001428c40d9800a0caa06ac0cb2439034e0028362819f00143d940cd800a0c8a065c0050cdd032623d856a818f11ec23040c588f6119a061c47b08c503062578178817f129c0bc40bd895205e205dc55102f102e624d8178816f12740bc40b588a205e2059c45502f102c62af8178815b15640bc40a3892605e2050c49102f1027e05081788137026c0bc409d8d7205e204bc49902f102260448178812711bc0bc40918bc605e2047ce5d07b501961dd8065140902361b383b8810f0f2c0328a0e80f70f140328aca80df0f84032891280db0f8c0328916808b18ec2a98e6708ad00ee42a819e80731b140bc403582f2158c0704031813a038200fc06500720fc4177801f00a60f6c6ef8142803f01941f882ef00a600c41e28035003e0014408912b01c203f42a787f080731f0400f4035806a014c0bc801f03821f041f8403580ca007c3e082ee803f019403f803505de007c3df83c5007600e49bc83da8077019401a82ef003e1efc1e2930f0ac60f6c29788988073238c0bc401f81c20ce401a801f00ca0bbc03f8267075a00e41dd803b078a096c3898ef306a20f6c0bc855d045900ee070806500fe00d4177801f04ce0eb401c83bb067200ec1ed83f301aa151c9ac88c7119e21dc3fa84d70282064c223806d0bba05e201dc03500ca0bbc070807f003e099c1d680390776177c01d403d8aba05e201dd30f2d3a05e40bb83c48073038419c857d23f606bc1f6818130ae063488f80fd0cca0fdc815813701860f142028ef30686131c1ed86df109900d603f8053007200dc029807f00ca00ec01a83ba8077076c9414035806a00dc02980650afa00ec1f88031022e0f1201dc5e30afa158c93583db008a045c29783c4806b014c01d803507e100ee0bc803700a6076c03f806500760f1407f85331b3a4e8a01dc179007600dc032855b007a0f6c29f804587e60e6c87395c522f243a201ec03700a6076c03f80652a764a0c1dd403b80a601fc01ccf6f01c100de20c8052806b068c03f40318a6e042c0ff402f800a07640498232804359643a68021009a00bc9d59180805f5964026869b29ca5c2c010916d044200141c9802f04660cfc35c858e805f45b4010869b044200ba010c2210d36596402694e522da175c010402582b60382010c0050e9a0cfc3ba4017859a0aac094400f8082003c00b869b2cb245b4a7292bb014610fa00cc11b037d005e020801711ae1a5c51c9190802f003c00b92bb1f5e00642fc860b046500660078017003207241d34019801e010400b92bb08c6028c250808d2a32067c45a96330639005e0079519000a005c35586911f5e176c00c4017801e01040028021013e0c1404f8016804300940108535001e54649c186350b22176c32781c9007a02540f8805d033e14449e940258082127481c84650c6a196415d8307080619b406480b5053a0ec497a839c8043003ca8c80210122027c04e80c1018e4e0c3858649082100860078041000a008423293830caa195c17686350bb61e1c32785110e1e00c41b890e8804300140208305001e005e0518108801f5464020806d088e00140078021006a005c8c884632072195432b86590d2e0664012803701c20c14194813b08060824336873d07ba3b9c2a3867c806f0664048913705620d7c6a384030cda452c39e83dd079a06e42978ed8804b00944e080a1033e5eb4050819f01220524160957f057617ec06593d2804b0384a5081fb006e04ec201866d01a6009201bc2f90c7618c420d82bb0535005e0078021006e024400b8635006a1d3411982bb0c0a1e14160803b0bc6527a01bc017006a4c8c8c78a38802f18d401080170e9a0aea012d24b07b9005e0108041001e00dc31a8039093a005c04784a1006a00940fd8e8723061e6ca6140258c6a005c2b8853500760114011839103ca51e41bd80251ed1011631a80170ae21e6c181403b8c6a15c417c925722ca0e4201cc021001e0104232935501e6409432b82bb07f900de0109519000a02841a5814b0e1602cc5f640358042003c0208005116a00dc232935527060bb417c85710c6a1e1c01c803b069600d201dc0f3204a0e440fd40398082119432b949f015a0b040484037801e010401b91910eb20cc41d1403789420084a8c858d12121e1400c40258c9e034a010d8c71f5e54642eb80050d220082007d519000a1a6cb2c916d0bae003c010c6ab00331d3422940178c76180c30286070c7a172a007d16d00821a6ca7296592a321d342eb82330f0a114a002c005001e006400e8005001e08ac00b815d0f8200dc00780210466009407d4021803a0014007822b0e9e1d4a007c0390e6600ec002800f003a00dc3c38045012e1a5445a806f00420bac97384c1300100860f68097116a1a5401f824905160c2436880c1018e18542da807b0d96021c01087e6810f1a5408e86ca80df071c01cc005001e00e2022c005001e107a01dc005001e007401b806e801f518400e803b002e03840028037010e036400184f509f613a405b80450e1216cc0078f910a4205e4058833d04b20752058c60d0c1633dc67c847f0a2d02a63ce918c810f005cc5a406f8e120a1a035c04d04ea037a017c6b903b1005e01780fb005e005c03580052a2a03c2035c06f005e) (q (ReplayFast.packedGroup 6 0x512019c0d704760342009c00500ce03bcbe0802d000618dc065874d0f361dc43b5876f033200cc04292bd012613fc30185c501d6086c0b882e30025024e27381650c2a0e0c2dc80c080cf000c065853501be036c06a8fbb03324a7c02586090c0612e40bc85e7004606443b58165035a0522016c01f0806000c31b80cb0a6a00b403380df01b64c747dd929f2302012c011816b01c9019e00f802d0806000c31b80cb00ce0334131809909a5019e00f802d000a03bcbe084030c6e1d343cd966314ca00cc95e80e4805b007c0cf840300061f0431b80cb005a036c054931d23020b243898019014e0ea408c402d8006032c00696632302134c066400d803e100c00180cb000a004c09d82e30ede086cb02802c8007007c065800500ce000c00684030126067c05282df30c24f043b781d12c0a09b2052c01f0262040c049819f080600340018067068a00143e0876f01ca02ec35a80a505c6066a098c01f0806019c08980e48207019c00f835d0805024e00f800d0e9a024c201800300ce18dc002879b0ede1f041ae8199020603b407782e300665f0415392bd01920e0a081c35d0196001415c80fd014a02ec072c7130521029631b80cb01920594a194093803e100c006800300ce18dc06580050a6a0ba416f8699034208e404980b1022602943a680c50a0e503430184b90ee21dbc0c882a5264a094c89f81d10167059c01140a5812600c400f81ab0261024e0028093000500fe03c85db01890036001803f014a034c006918101b1029600f806701a2100a04cd18101a100fe00f800300ce100c01f80d101620014049c2df02b500fe00f8403019a1e14302860b01960be406985350002000c0338637007e351c1c88fbb0132459422d80d6807f03343c280cb02f214d400080030c6e0014174828504760364062803f2ea2035c8b2403f8c6e032c00180cd0c0a182c17c80d30721000e03386370196001429a8003007e02940728001019a05e43c28285020608ec04980c501b20bd406b80b2820718dc065800301ca05e4142803f000a092cbe29181104203b417a819f0d6a0d140cd40e5807e000c31b80cb01ca598c8c08507033e12dc35a876f0e26087a072c01f0ee2000c34c80a5007e001411c80c50126019c31b80cb0a6a1e6c3b787c10ed6032425b8507080605c405993f9078619ac2bb92bd09c200cc0e840b3803e100c0cc833905b102962ec800301961d340668b870f0a13bc34d9181059a0a5c22940938196001407680fd059900fe0a28091017602c4033803f05ce07a400f87132aaa040c72c408582ce067201fc0bb016603940658535010a00fc001803d017602ccc3080e50ed618dc06582c90126029416684ef07820e0c0cc40b38006032c29a8001019a05e43c280b30f0a001429a815e807f02ec00180cb000a14d401f8001019a05e43c280b302bf08ec25a40b38c6e032c0018285000a092cbe291810caa2084386818a807f1e6c05d80cb0a6a00fc042c1910e265e2a01fc76f0006024c042804d007e0f02042c0930ede1dac05d800300ce585c04280a585120c82042c01f0806032c038c71303a1019e0cb8091031a1e6c033816f19865d942714067831a01c4065863700ce141c25c86030c1206340cb8535010a024c0c840858ed61712038c16d2a71019e033818d0f36065c05984df01421dacbb2801f000a1cbc009835f0c6e14d42958071010a0f3caa381e31a6d021600f863701960c3c0c940718c2a4e546ff4067831a01c4033816f0345019e03881a1031a1a640cb80bb01621cbc29a860309be12e404280930ed61dbc38985c507821abc033815f007e0a2c05241a38342063434c879b032e02ec39786370196001429a82850a0e1854b0b80a1017202dc31f85bb03460a2416f95472f1622c20d1c0cb059a0a948788128834318dc0658609071a141a038c18d0f36065c05d80cb02e205bc3b78cc309c61c4c0384197831a065c0b7c16f2a71065e0c681970f0e03963c280e4832f06ec0c6876f0f82032c4a781970e263e1a0cbc0c9000a03f4389819f032b1ad47c14193831e100a0c6c5350002034c1b7418b85ea3e1a0bfc2e305ea000a0bec19f02f704240a841798bf6183c11941778a9a069a09bc0b1026d058604980c082bb13b4a0f415b867201220acc3690749055e162817e82ab007c2014153833e05461998048829f01240988283020d013e00f804e817b0f6405680bc817f0eac495400f817e003c060414d866e103c3dd894b0efa4b6439387250eca19d437192388297001407680da8293024c2e24145816a54ba0a1c3d9015a14920a0c529286e228c4569135254a02b419b838082730e24128413781da0382099c00501da0352097c0f5082504b607a8022825700c488f4127807202441ec80c0824b0494c594123824a159a090c12527dd032609280c8814b0494052411f824a15a208ec1251f590426092810881c30584070411b82b20382058c0b101c102b605680e0813f027c07040898112038208bc38501c103b607680e0822b158407041138aaa0382088c55b01c1043e0a680e0821b054c070410b828a0382080c15501c103fe0a880e081fb0d2c07040fb8222038207cc11301c103de08a80e081eb043407040e381c60382079c10f01c103c60a480e081d716e467a40d78a6a035a074c1b90829) (ReplayFast.packedGroup 6 0x24d2017c0350046012c00b80090016030c9a385710b0a0484ab8863d01c600bc15c4035809613ac2c380c2805f03f4080819f0d6a5924a85402382ca012c00b8023057600241d240238016012c00b8009005e048427781fb044a0b0438a86570db203142b880c9257a05a4bef80230cca5852017c04b002e002c01784ef021a507caad81f2805f012c00b816500160ae40fd80fd02020894160819f0cae197c33380c51fea00bc2b8858507ce592403440178d260572004c7c100fe002c004801706020f6c37481470d26507c023840a802f005c004807f0a52111c19480350aa60f6c37493172d0100d619480170012002c223812309da13bc0fd82a9078a11ac03f8529012618ac4408883064a236c47a803500e60eec202804f25ae00da01ac1f70915005e004807f088e045408883db078a11ac46f400980fe14a40058447001204540888017283e031c0238041009618b42ea82db065203f40cf86b5006a1ba498b967e806b1ad402b96d5080216740e783be802f002c349868d002e03f40cf851b0329005e15c81f31f0e03fc99282a08013002c294807f004a111c0049519008240e4a0f862d0d261a5c0a386e9006a0efc092801700a201740fa8107045e060a01ad2cd05a60552004c07f004a0d1c00481470dd2023a004c30b00fe18ec34996390e02507c06386cd000e0024023804b0ae218b430a82fb24f2524439a81cf03d20efc0468627190d00962a9823e802f0eac03981848017111c34d804d004a4604024801700fe01640058529006a507c08a8553007a0d1c1fc8295007e01cc1ea8086807f51d4113403d87760f142e9807308d6058a01ac00b00b200940248155002e00f403e80352cb201fc01f834700aa051c37480bf077d015617b83f8807f0f6c3c883c48017002c02c401780b201541bf80552406015434d804d018a00948c08155007e13b427780170b16154c0e6876f072e0a54038401784424ab40c480950116005c14a8299059a0ad42294017a7a2005c14b835680ab00948c0869b009a507c02a4059804a01241d24055870600e49e8835711ae0732024c0030041011619a8048804b00940088044804b0044b2c81810049011601083a4804b004401083a50022596411b802100fe067c49580250f220f6c1d783be804b067c00c869b009a507c1d7808700fa002a008c045015e016c16f805901da013411080110792079c07a974a8023016c17b805901da01341108011004a04040788ff30279009611b805900b6011407682f700d6088402680110d360154c308061004603ec09e8025311a031202ac8b500aa01341c686dc80ab013434d805480d7170c035810f1fe60dc4108406b844201341b88222802300440974061b0c20e549a64059846e01640a9405f8eea028c2e240258162009417b8ff2808b011402dc23702a501160228059846e0422022c05f01da011411b88b5009a1a6c1c68221033e016427680b109d6137c08a805b018a1854484827500fe0184094832902ea01dc016861d06c10186026869b007e06c4897405981da016408d405f846e067c02f810f02a1017e02c80ed00be3fcc17b80e080bf016402288b5009a0e34110919500be01840d2834f06ca04b41cd406181da0b7c070405f916a013434d838d044203ec03080f907d60b7c15983770d460c6a02dc10102a5016611b819f00b204040a8405980d622d4026869b0442016413a805b00be022202cc23701da22d40ab8221071a0134022806b0c6601d48ca805906ed022607682211fe61ab445b407582264af425b918904e901ae0768045116a013434d838d04420314a9680b1011209d4035805906ee51644a783a480b303b411080f105be0facba580dc808b01141bf8260808b016411b86130d360134062819f04421e243c380a505a21f441d28045014e010c03a8077022a021c29990c0814f08843c4869b009a031402c80a505a208dc3c3813f074a1a9c0cf80a700ea05d2053c237033e03b408a918d05ee0df46cd826f1fd902963c38613044217f41d285df08be1d543ba40598d360134062878700b20e541c992790749016611b86130d360134062819f071a088409f86b5116a029c58b82b107ae0df4052805b00b2085c351803720d9029e11b869b009a031405387d10239029e07680a7020213b416640a781da463417b823701da22d40ab814f033d02960558023030e4fc204cc1210071007e00f92de8127007c2044085803e2b32033c01f15f100ce00f8afe805b007c5094019803e0ed2009c121012200e41e088d70ee90036002817e8007000c3e080050f1e00b40098a3900661d2c006801900ce03f404f813680cf007c20181a70a9e0edc3218a1301d2129200cc177019600140a580fd026a0312006c01f005a004c019874b1472100c00187c10c6e032c002853527f2179c03386090c06183c30884b7097212ec1648191086e0214049800d00320ae42a680fc812718dc06580050472008c06281ad01b6171417a80eb043502161c1816080cf28e431b80cb000a035427f80ef0cd603140d6838327ad00ce00f840300061f0406580050f1e14d400080d3019a05e4046878502660af403382c30065019e00f81a70a9e153432d83b70386284a009c01f005a100c00186370196001429a806701da004c00080cd04c61e14019819902ee))) (q (ReplayFast.packedGroup 5 0x488443987bd0b420142009c0130031005e00c814d002d016e00b8141003100ae015807e80b300644a0801680af1ff400b405583f20062028c489002d013e0408016809b605400c404b9bce005a024c53d002d011e0418016808b5e3400b4041a7d2005a01fd369002d00be22480168047186c00b401b875e0062007c53f002d002e2068018800f00ac03f80050c6a4aec0aa952f0e9a28e400580d10096001c1314009802e008c0158003007e001407e807f0c7a0f64048800f013a010407880f301f2042c05e801b008a00bc3b7876d0a6a002402f804b01650116015807f003600141674041805601fc1ec8091001e1a840a1403f82a600fc001809f024d00fe0118016807b00ac101402f8b663d02015d3b7003100a619b80188007000c00c4027822e4f32012c65d002d008e29f81a6804336f400b401d8046069a009c337081e0a3a001cdb70005003600b80630109000e1f8854f034e0094001807900420f64002800102fa0e0c0174003808a05f400283f10a9e069c000802500060e9400e952f01360a54009874f02aa06640c74005800a003403f401d804a0074010800107b200aa001c0030131009600181208047000cab840218006047a007c003001d006e0018020802f000c047401580060cb2008c003004d003600180cf0029001e79080038006006c0ac40038036000c31b80cb000e003400b8504800f000c3a780050036032c00380e70c6e000c10c82330022134a00dc023033e05ec00d4023804a0e940148003046e008c00684f509e6039c3a7821880731ffc0464035abc20232017c0390781008e01280290002008c1d240298036087400283a50036154c1a081048037006c0178005005100be00d8115074900a600080ed004703643a7800280370da41d281330006032c00bc74f02f1004e16a8008800f140c00582b880030004003807d047d001e0008007002e067c00d801907e202dc050844712a607349e88173002600a405a80bb0d0a0814033401b8032006c0008017033e002c003874300ca14a4884806d00de228445688a71076488495287f71196171c03d80bb029a023a00dc40f0031005e00380170016000405b80b904ed005e12f8108800f001c00080b70172002c00b8069033d001e00b819f000202e405b80970016001c2b88c552c91001e0038017000202c4005800928ee195412b4007802e000405886970036464400382548037000405888d70035005e00080b7001602e407e82a6801304ec1d3815480030004004800b031e005c0aa401b94720e9200bc4a30749000601a80230016012c00b802f09de07ec158801b02ca00241d280030002) (q (ReplayFast.packedGroup 4 0x14000802b000e067c00180251142228c45688a7244244d495288cb001208dc036806f2eaa2e6c00b805300720032004c0010ba2015400940078002006c1f880010ba2004a001c52900120052000c065001600f40158005000e003c1ff801d1b26228443e8011000601041e38009000254bc342803f009205cc39a803700b6006401d8154803b001c00783ff0006007c02c83c6801f000c0d7803501ee003c01340078042001c0d7801d00460adc001812b033e0ccc35a804e8047000c0d780f7070d0076002802b001e002401180012a5e0212007c00f0039008e01180290bde067a014c03f02e6000c01881cc800f001401083ff000e1a14017803f0092012c0b98735078e00240008029033e215409c81548053008c2f740278006009a010c003003e009c01083fe804f01e4013402180420f1a00fc0ad0011002e019803d001600b42898086801700140058029000607f4021819f006203f4026801f056e011402388870d6220fc193824f0549010e00581fd00860136ae88024808700a4001801f056e015c023827104e61ad408b8042806700140158003007a00240568529000254bc005804d033e070400c8032809b002c01480510046173c02640518056001400180fd2a5e002c01481fd006600bc1cd906880331ad40db88c5119e) (ReplayFast.packedGroup 0 0x3d07e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34703 : (runProg 6 (evenMask 217) (s34703,get4 s34703 0) p34703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h56 h63 h64 h78 h80 h87 h91 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R (R Z7536 u30 30) u55 55),(R u1 Z3 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4905 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1570 u78 78),(R (R Z5693 u27 27) u91 91),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2318 109),Z6960,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z166,Z3683,(R Z7685 u55 55),Z166⟩,⟨Z1006,(R Z5062 u78 78),Z1006,Z1006⟩,⟨Z1850,(R (R Z6170 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R (R (R Z7178 u16 16) u80 80) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u23 Z306 23),Z4012,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1139,(R Z5181 u78 78),Z1139,Z1139⟩,⟨Z1991,(R Z6484 u55 55),Z1991,Z1991⟩,⟨(R Z2781 u120 120),(R (R Z7308 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z477,Z4558,Z477,Z477⟩,⟨Z1316,Z5410,Z1316,Z1316⟩,⟨Z2178,Z6794,Z2178,Z2178⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7388 u16 16) u80 80),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7593 u92 92),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4927,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1621 u91 91) u127 127),Z5761,(R (R Z1621 u91 91) u127 127),(R (R Z1621 u91 91) u127 127)⟩,⟨(R u45 Z2334 45),(R Z6983 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z186,Z3758,(R Z7727 u55 55),Z186⟩,⟨Z1038,(R Z5089 u78 78),Z1038,Z1038⟩,⟨Z1878,(R (R Z6248 u16 16) u80 80),Z1878,Z1878⟩,⟨(R u113 Z2602 113),Z7215,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4166 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1162 23),Z5236,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2044,(R Z6576 u30 30),Z2044,Z2044⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R Z7327 u16 16) u80 80),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z512,(R Z4755 u78 78),Z512,Z512⟩,⟨(R Z1354 u92 92),Z5474,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2222 43),(R (R Z6839 u30 30) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3191,Z7419,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z7630 u55 55),(R u65 Z65 65)⟩,⟨Z926,Z4982,Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5830,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z7023,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R (R Z7756 u55 55) u92 92),(R u65 Z232 65)⟩,⟨(R Z1094 u87 87),(R Z5125 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1936 109),(R (R (R Z6282 u16 16) u55 55) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2669 124),Z7244,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4248,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1217 56),Z5269,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2062,(R Z6690 u55 55),Z2062,Z2062⟩,⟨Z2971,(R (R Z7346 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R Z587 u16 16),Z4803,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1494,Z5608,Z1494,Z1494⟩,⟨(R u107 Z2239 107),Z6904,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7448 u92 92),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7655 u30 30),(R u65 Z125 65)⟩,⟨Z990,Z5007,Z990,Z990⟩,⟨Z1778,(R Z6018 u55 55),Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z7097 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z273,Z3873,(R Z7787 u30 30),Z273⟩,⟨Z1123,(R Z5151 u78 78),Z1123,Z1123⟩,⟨Z1972,(R Z6338 u55 55),Z1972,Z1972⟩,⟨(R u56 Z2736 56),(R Z7287 u55 55),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4484 u27 27) u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1276 u27 27),(R (R Z5352 u27 27) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2090,(R (R Z6768 u16 16) u80 80),Z2090,Z2090⟩,⟨Z2999,(R (R (R Z7365 u16 16) u30 30) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z628 45),Z4854,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1515,(R (R Z5664 u27 27) u91 91),Z1515,Z1515⟩,⟨(R u107 Z2275 107),(R (R Z6926 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3353,(R Z7491 u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z7568 u92 92),(R u65 Z20 65)⟩,⟨Z761,(R Z4911 u78 78),Z761,Z761⟩,⟨Z1575,Z5710,Z1575,Z1575⟩,⟨(R u109 Z2322 109),Z6964,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z174,Z3707,(R Z7695 u92 92),Z174⟩,⟨Z1016,(R Z5067 u78 78),Z1016,Z1016⟩,⟨Z1858,Z6186,Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z318,Z4081,Z318,Z318⟩,⟨Z1144,Z5197,Z1144,Z1144⟩,⟨Z1995,Z6506,Z1995,Z1995⟩,⟨Z2785,(R (R Z7314 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z489,Z4568,Z489,Z489⟩,⟨Z1323,Z5441,Z1323,Z1323⟩,⟨Z2200,Z6801,Z2200,Z2200⟩,⟨(R u109 Z3150 109),(R (R Z7393 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z7599 u30 30),(R u1 Z37 1)⟩,⟨Z883,(R (R Z4940 u27 27) u91 91),Z883,Z883⟩,⟨Z1625,Z5769,Z1625,Z1625⟩,⟨(R u45 Z2338 45),(R Z6994 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z190,Z3762,(R (R Z7735 u30 30) u92 92),Z190⟩,⟨Z1042,(R Z5095 u78 78),Z1042,Z1042⟩,⟨Z1885,(R (R (R Z6256 u16 16) u80 80) u92 92),Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z7222,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,(R Z4182 u78 78),Z356,Z356⟩,⟨Z1201,(R (R Z5247 u27 27) u91 91),Z1201,Z1201⟩,⟨Z2049,(R Z6584 u30 30),Z2049,Z2049⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7332 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4760 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1424,Z5486,Z1424,Z1424⟩,⟨(R u107 Z2226 107),(R Z6849 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z3198 128),(R Z7425 u30 30),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,Z7639,(R u65 Z69 65)⟩,⟨Z932,Z4989,Z932,Z932⟩,⟨Z1742,(R (R Z5966 u16 16) u80 80),Z1742,Z1742⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7054 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z244,Z3828,(R Z7761 u92 92),Z244⟩,⟨Z1099,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1099,Z1099⟩,⟨Z1950,Z6296,Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R Z7251 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,(R (R Z4322 u27 27) u91 91),Z385,Z385⟩,⟨Z1238,Z5275,Z1238,Z1238⟩,⟨(R u56 Z2066 56),Z6719,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u124 Z2976 124),(R (R Z7351 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z593,Z4811,Z593,Z593⟩,⟨Z1499,Z5612,Z1499,Z1499⟩,⟨(R u43 Z2243 43),(R Z6908 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3317,(R Z7453 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7660,(R u65 Z130 65)⟩,⟨Z994,Z5014,Z994,Z994⟩,⟨Z1782,(R (R Z6040 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z7115 u55 55),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3877,(R Z7805 u55 55),Z285⟩,⟨Z1127,(R Z5158 u78 78),Z1127,Z1127⟩,⟨Z1979,(R Z6364 u92 92),Z1979,Z1979⟩,⟨(R u56 Z2748 56),(R (R Z7295 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4490 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1290,(R (R Z5356 u27 27) u91 91),Z1290,Z1290⟩,⟨(R Z2099 u120 120),(R (R Z6772 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7371 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4861,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1546,(R (R Z5670 u27 27) u91 91),Z1546,Z1546⟩,⟨(R u45 Z2299 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7574,(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R Z4915 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 Z1582 63),Z5723,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2326 109),(R Z6972 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3713,(R Z7703 u30 30),Z178⟩,⟨Z1022,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1022,Z1022⟩,⟨Z1864,Z6214,Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z7189,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,(R Z4128 u78 78),Z331,Z331⟩,⟨(R u23 Z1149 23),(R (R Z5210 u27 27) u91 91),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R (R Z2021 u47 47) u55 55),(R (R Z6534 u30 30) u92 92),(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7318 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z501,Z4734,Z501,Z501⟩,⟨Z1340,(R (R Z5447 u27 27) u91 91),Z1340,Z1340⟩,⟨Z2204,Z6810,Z2204,Z2204⟩,⟨(R Z3179 u64 64),Z7405,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R Z7603 u30 30),(R u1 Z41 1)⟩,⟨Z906,(R (R Z4954 u27 27) u91 91),Z906,Z906⟩,⟨(R (R Z1650 u16 16) u64 64),Z5781,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),(R Z7001 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R (R Z7739 u30 30) u92 92),(R u1 Z195 1)⟩,⟨Z1076,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1076,Z1076⟩,⟨Z1889,(R (R Z6264 u16 16) u80 80),Z1889,Z1889⟩,⟨Z2628,(R Z7228 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z363,(R (R Z4205 u27 27) u91 91),Z363,Z363⟩,⟨(R u23 Z1207 23),(R (R Z5251 u27 27) u91 91),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2054,(R (R Z6592 u30 30) u55 55),Z2054,Z2054⟩,⟨(R u113 Z2937 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4769,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1434 u27 27),(R (R Z5589 u27 27) u91 91),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u107 Z2230 107),(R (R Z6853 u30 30) u55 55),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3203,Z7430,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z7644 u92 92),Z88⟩,⟨(R Z960 u27 27),(R (R Z4994 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1768,Z5984,Z1768,Z1768⟩,⟨(R u49 Z2496 49),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z258,Z3842,(R (R Z7773 u30 30) u55 55),Z258⟩,⟨Z1107,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1107,Z1107⟩,⟨Z1962,Z6308,Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R Z7259 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,(R (R Z4422 u27 27) u91 91),Z392,Z392⟩,⟨(R Z1248 u87 87),Z5287,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2076,Z6736,Z2076,Z2076⟩,⟨(R u124 Z2986 124),(R (R (R Z7356 u16 16) u80 80) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4838 u27 27) u91 91),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1504,Z5645,Z1504,Z1504⟩,⟨(R u43 Z2249 43),(R (R Z6918 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3324,(R (R Z7458 u30 30) u55 55),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3654,Z7665,Z158⟩,⟨Z998,Z5021,Z998,Z998⟩,⟨(R u107 Z1819 107),(R Z6066 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z7140 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3881,(R Z7815 u55 55),(R Z294 u78 78)⟩,⟨Z1131,(R Z5165 u78 78),Z1131,Z1131⟩,⟨Z1983,(R Z6458 u30 30),Z1983,Z1983⟩,⟨Z2759,(R (R Z7299 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z455,(R (R Z4496 u27 27) u91 91),Z455,Z455⟩,⟨(R Z1304 u91 91),Z5363,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6776 u16 16) u55 55) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7378 u16 16) u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4871,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1552,(R (R Z5678 u27 27) u91 91),Z1552,Z1552⟩,⟨(R u45 Z2310 45),(R Z6936 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3392,Z7520,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,Z7586,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4922,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5753,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u45 Z2330 45),Z6976,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3735,Z7716,Z182⟩,⟨Z1031,(R Z5081 u78 78),Z1031,Z1031⟩,⟨Z1874,(R (R Z6238 u16 16) u80 80),Z1874,Z1874⟩,⟨(R u113 Z2557 113),(R Z7193 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z344,(R (R (R Z4144 u27 27) u78 78) u91 91),Z344,Z344⟩,⟨(R u23 Z1154 23),Z5214,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2028,(R Z6552 u92 92),Z2028,Z2028⟩,⟨(R u56 Z2852 56),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4746,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1350,Z5454,Z1350,Z1350⟩,⟨(R u43 Z2213 43),Z6824,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7412,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z7614,(R u1 Z45 1)⟩,⟨Z921,Z4960,Z921,Z921⟩,⟨(R u128 Z1660 128),Z5794,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R Z2381 u78 78),(R Z7005 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R Z7750 u92 92),(R u65 Z225 65)⟩,⟨(R Z1089 u87 87),(R Z5119 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z6272 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2662 124),Z7236,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z372,Z4216,Z372,Z372⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5258,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2058,Z6630,Z2058,Z2058⟩,⟨Z2963,(R (R (R Z7340 u16 16) u55 55) u80 80),Z2963,Z2963⟩⟩,⟨⟨Z565,Z4779,Z565,Z565⟩,⟨Z1477,(R (R Z5593 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u107 Z2235 107),(R Z6892 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7440,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R (R Z7649 u55 55) u92 92),(R u65 Z115 65)⟩,⟨(R Z985 u87 87),(R (R Z5000 u27 27) u91 91),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1772,(R Z5996 u30 30),Z1772,Z1772⟩,⟨(R u113 Z2508 113),(R (R (R Z7065 u16 16) u55 55) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3854,(R (R Z7779 u30 30) u55 55),Z267⟩,⟨(R Z1117 u30 30),(R Z5146 u78 78),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1967,(R Z6316 u30 30),Z1967,Z1967⟩,⟨(R u113 Z2725 113),(R Z7280 u55 55),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4475 u27 27) u91 91),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5305,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2082,(R (R Z6764 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2990,(R (R (R Z7360 u16 16) u80 80) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z618,(R (R Z4843 u27 27) u91 91),Z618,Z618⟩,⟨Z1509,(R (R Z5657 u27 27) u91 91),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z6922 u16 16) u80 80) u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3328,(R Z7465 u55 55),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z162,Z3675,(R Z7679 u55 55),Z162⟩,⟨Z1002,Z5045,Z1002,Z1002⟩,⟨Z1833,Z6086,Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R (R Z7174 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z7837 u55 55),(R Z298 u78 78)⟩,⟨Z1135,(R Z5172 u78 78),Z1135,Z1135⟩,⟨Z1987,Z6470,Z1987,Z1987⟩,⟨Z2777,(R (R Z7303 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z469,(R (R Z4508 u27 27) u91 91),Z469,Z469⟩,⟨Z1309,Z5382,Z1309,Z1309⟩,⟨Z2155,(R Z6783 u92 92),Z2155,Z2155⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7383 u16 16) u80 80),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4889,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1563,(R (R Z5685 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u109 Z2314 109),Z6944,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3412,(R Z7527 u92 92),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3433,Z7552,(R u1 Z9 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4908 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1571 u78 78),(R (R Z5696 u27 27) u91 91),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2319 109),(R Z6961 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z167,Z3684,(R Z7690 u92 92),Z167⟩,⟨Z1007,(R Z5063 u78 78),Z1007,Z1007⟩,⟨Z1851,(R (R Z6172 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u49 Z2530 49),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4073 u27 27) u91 91),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1140,(R Z5185 u78 78),Z1140,Z1140⟩,⟨Z1992,Z6486,Z1992,Z1992⟩,⟨(R Z2782 u120 120),(R (R Z7309 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z478,Z4560,Z478,Z478⟩,⟨Z1317,(R (R Z5431 u27 27) u91 91),Z1317,Z1317⟩,⟨Z2195,(R Z6796 u92 92),Z2195,Z2195⟩,⟨(R u109 Z3137 109),(R (R (R Z7389 u16 16) u55 55) u80 80),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7595 u92 92),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4931,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5763,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2335 45),Z6988,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z187,Z3759,Z7728,Z187⟩,⟨(R Z1039 u92 92),(R (R (R Z5090 u27 27) u78 78) u91 91),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1879,(R (R Z6250 u16 16) u80 80),Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z7216,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4168 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1165 23),Z5237,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2046,(R Z6578 u30 30),Z2046,Z2046⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R Z7328 u16 16) u80 80),(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1355 u92 92),Z5479,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2223 43),(R Z6843 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z3195 128),Z7421,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R Z7633 u92 92),(R u65 Z66 65)⟩,⟨Z927,Z4983,Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5855,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7032,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7757 u92 92),(R u65 Z233 65)⟩,⟨Z1095,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1095,Z1095⟩,⟨Z1939,(R (R (R Z6284 u16 16) u55 55) u80 80),Z1939,Z1939⟩,⟨Z2670,Z7246,Z2670,Z2670⟩⟩,⟨⟨Z380,(R (R Z4266 u27 27) u91 91),Z380,Z380⟩,⟨(R u56 Z1219 56),Z5270,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2063 56),Z6694,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2972 u60 60),(R (R Z7347 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4804,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1496,Z5609,Z1496,Z1496⟩,⟨(R u107 Z2240 107),Z6905,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7449 u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7656 u30 30),(R u65 Z126 65)⟩,⟨Z991,Z5010,Z991,Z991⟩,⟨Z1779,Z6022,Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R Z7098 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3874,(R (R Z7788 u30 30) u55 55),Z276⟩,⟨Z1124,(R Z5152 u78 78),Z1124,Z1124⟩,⟨Z1973,Z6342,Z1973,Z1973⟩,⟨(R u56 Z2737 56),Z7288,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z406,(R (R Z4486 u27 27) u91 91),Z406,Z406⟩,⟨(R Z1278 u27 27),(R (R Z5353 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2093,(R (R (R Z6769 u16 16) u80 80) u92 92),Z2093,Z2093⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u45 Z634 45),Z4857,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1516,(R (R Z5665 u27 27) u91 91),Z1516,Z1516⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6927 u16 16) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3357,(R Z7492 u30 30),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R Z7569 u30 30),(R u65 Z21 65)⟩,⟨Z764,(R Z4912 u78 78),Z764,Z764⟩,⟨(R u63 Z1576 63),Z5711,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2323 109),Z6967,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z175,Z3708,(R Z7699 u30 30),Z175⟩,⟨Z1018,(R Z5068 u78 78),Z1018,Z1018⟩,⟨Z1859,(R Z6194 u92 92),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4083,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1145,Z5202,Z1145,Z1145⟩,⟨(R (R Z2017 u47 47) u55 55),Z6518,(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R Z2786 u120 120),(R (R Z7315 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z495,Z4572,Z495,Z495⟩,⟨Z1327,(R (R Z5443 u27 27) u91 91),Z1327,Z1327⟩,⟨Z2201,Z6806,Z2201,Z2201⟩,⟨(R u109 Z3151 109),Z7399,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7600 u30 30),(R u1 Z38 1)⟩,⟨Z894,Z4941,Z894,Z894⟩,⟨(R (R Z1647 u30 30) u64 64),Z5772,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2339 45),(R Z6996 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z191,Z3763,(R (R Z7736 u30 30) u92 92),Z191⟩,⟨(R u23 Z1044 23),(R Z5096 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1886,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z7223,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,(R Z4184 u78 78),Z357,Z357⟩,⟨(R u23 Z1203 23),(R (R Z5248 u27 27) u91 91),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2050,(R Z6585 u30 30),Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R (R (R Z7333 u16 16) u80 80) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4761 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1425,Z5492,Z1425,Z1425⟩,⟨(R u107 Z2227 107),(R Z6850 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z3199 128),Z7426,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R Z7640 u55 55),(R u65 Z70 65)⟩,⟨Z933,(R (R Z4991 u27 27) u91 91),Z933,Z933⟩,⟨Z1754,Z5970,Z1754,Z1754⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7055 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z247,Z3829,(R (R Z7763 u55 55) u92 92),Z247⟩,⟨Z1101,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1101,Z1101⟩,⟨Z1955,Z6302,Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R Z7253 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,(R (R Z4324 u27 27) u91 91),Z386,Z386⟩,⟨Z1239,Z5277,Z1239,Z1239⟩,⟨Z2067,(R Z6721 u92 92),Z2067,Z2067⟩,⟨(R u124 Z2983 124),(R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z606,(R (R Z4826 u27 27) u91 91),Z606,Z606⟩,⟨Z1500,Z5615,Z1500,Z1500⟩,⟨(R u43 Z2244 43),Z6913,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3319,(R Z7455 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3641,Z7661,Z139⟩,⟨Z995,Z5015,Z995,Z995⟩,⟨(R u43 Z1789 43),Z6042,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R (R Z7128 u30 30) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,Z3878,Z7806,Z286⟩,⟨Z1128,(R Z5159 u78 78),Z1128,Z1128⟩,⟨Z1980,(R Z6416 u30 30),Z1980,Z1980⟩,⟨(R u56 Z2749 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4491 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1299,(R (R Z5357 u27 27) u91 91),Z1299,Z1299⟩,⟨(R Z2100 u120 120),(R (R Z6773 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7373 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4863,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1547,(R (R Z5672 u27 27) u91 91),Z1547,Z1547⟩,⟨(R u45 Z2300 45),Z6933,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3375,Z7507,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7576,(R u65 Z25 65)⟩,⟨(R Z774 u80 80),(R Z4916 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u23 Z1586 23),Z5730,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2327 109),(R Z6973 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z179,Z3715,Z7706,Z179⟩,⟨Z1025,(R Z5077 u78 78),Z1025,Z1025⟩,⟨Z1866,Z6218,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z7190,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z333,(R (R (R Z4141 u27 27) u78 78) u91 91),Z333,Z333⟩,⟨(R u23 Z1150 23),Z5211,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R (R Z2022 u47 47) u55 55),(R Z6542 u92 92),(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z7320 u16 16) u80 80),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z505,(R (R Z4739 u27 27) u91 91),Z505,Z505⟩,⟨Z1341,(R (R Z5448 u27 27) u91 91),Z1341,Z1341⟩,⟨Z2205,(R Z6819 u92 92),Z2205,Z2205⟩,⟨(R (R Z3180 u30 30) u64 64),Z7406,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R Z7609 u55 55),(R u1 Z42 1)⟩,⟨Z907,Z4956,Z907,Z907⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5789,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R Z7002 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R Z7743 u92 92),(R u1 Z200 1)⟩,⟨Z1077,(R Z5116 u78 78),Z1077,Z1077⟩,⟨Z1890,(R (R Z6266 u16 16) u80 80),Z1890,Z1890⟩,⟨(R u56 Z2635 56),(R Z7229 u30 30),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z365,(R (R Z4206 u27 27) u91 91),Z365,Z365⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z5252 u27 27) u91 91),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2055 56),(R Z6594 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,(R (R Z7337 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4772 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R Z5590 u27 27) u91 91),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u107 Z2232 107),(R Z6860 u55 55),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3204,Z7432,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z7646 u92 92),(R u1 Z89 1)⟩,⟨Z972,(R (R Z4995 u27 27) u91 91),Z972,Z972⟩,⟨Z1769,(R Z5990 u92 92),Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R (R Z7060 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3847,(R Z7774 u30 30),Z261⟩,⟨Z1108,(R Z5138 u78 78),Z1108,Z1108⟩,⟨Z1964,(R Z6310 u92 92),Z1964,Z1964⟩,⟨(R u113 Z2718 113),(R Z7261 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z395,(R (R Z4472 u27 27) u91 91),Z395,Z395⟩,⟨(R (R Z1249 u87 87) u120 120),Z5290,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2077,(R (R Z6748 u16 16) u80 80),Z2077,Z2077⟩,⟨(R u124 Z2987 124),(R (R (R Z7357 u16 16) u80 80) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4839 u27 27) u91 91),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1505,(R (R Z5653 u27 27) u91 91),Z1505,Z1505⟩,⟨(R u43 Z2251 43),(R (R Z6919 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3325,(R Z7459 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3658,Z7669,Z159⟩,⟨Z999,Z5024,Z999,Z999⟩,⟨(R u107 Z1827 107),(R Z6068 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,(R (R Z7142 u30 30) u55 55),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u78 78),Z3882,Z7819,(R Z295 u78 78)⟩,⟨Z1132,(R Z5166 u78 78),Z1132,Z1132⟩,⟨Z1984,(R Z6460 u30 30),Z1984,Z1984⟩,⟨Z2768,(R (R Z7300 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z459,(R (R Z4505 u27 27) u91 91),Z459,Z459⟩,⟨Z1305,Z5368,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6777 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7379 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4876,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1554,(R (R Z5680 u27 27) u91 91),Z1554,Z1554⟩,⟨(R u45 Z2311 45),(R Z6937 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3395,(R (R Z7522 u30 30) u92 92),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,(R (R Z7588 u30 30) u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4924,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1601,Z5754,Z1601,Z1601⟩,⟨(R u45 Z2331 45),Z6978,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z183,Z3739,Z7721,Z183⟩,⟨Z1034,(R Z5082 u78 78),Z1034,Z1034⟩,⟨Z1875,(R (R Z6242 u16 16) u80 80),Z1875,Z1875⟩,⟨(R u113 Z2558 113),Z7200,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4152 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1156 23),Z5215,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2032,(R Z6554 u92 92),Z2032,Z2032⟩,⟨(R u56 Z2853 56),(R (R Z7324 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z509,Z4749,Z509,Z509⟩,⟨Z1351,Z5464,Z1351,Z1351⟩,⟨(R u43 Z2214 43),(R Z6826 u55 55),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z3185 128),(R Z7413 u92 92),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,Z7623,(R u65 Z62 65)⟩,⟨Z922,Z4961,Z922,Z922⟩,⟨(R u128 Z1666 128),Z5796,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7006 u30 30) u55 55),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R Z7752 u92 92),(R u65 Z226 65)⟩,⟨(R Z1090 u87 87),(R Z5120 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1925 109),(R (R Z6274 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2663 124),(R Z7238 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4224,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 Z1214 56),Z5263,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2059 56),Z6638,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2965,(R (R Z7341 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z568,(R (R Z4787 u27 27) u91 91),Z568,Z568⟩,⟨(R Z1489 u30 30),(R (R Z5596 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2236 107),Z6895,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),Z7442,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R Z7650 u92 92),(R u65 Z116 65)⟩,⟨(R Z986 u91 91),Z5002,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1774,Z6006,Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3861,(R Z7782 u30 30),Z269⟩,⟨(R Z1119 u30 30),(R Z5148 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1968,Z6326,Z1968,Z1968⟩,⟨(R u113 Z2726 113),Z7281,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z402,(R (R Z4476 u27 27) u91 91),Z402,Z402⟩,⟨(R Z1253 u120 120),(R (R Z5315 u27 27) u91 91),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2084,(R (R Z6765 u16 16) u80 80),Z2084,Z2084⟩,⟨Z2991,(R (R (R Z7362 u16 16) u30 30) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4844 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1510,(R (R Z5658 u27 27) u91 91),Z1510,Z1510⟩,⟨(R u107 Z2272 107),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3337,Z7468,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z163,Z3677,Z7680,Z163⟩,⟨Z1003,Z5049,Z1003,Z1003⟩,⟨Z1837,Z6094,Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R (R Z7175 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4001 u27 27) u91 91),(R Z7843 u55 55),(R Z299 u78 78)⟩,⟨Z1136,(R Z5173 u78 78),Z1136,Z1136⟩,⟨Z1988,Z6474,Z1988,Z1988⟩,⟨Z2778,(R (R (R Z7304 u16 16) u55 55) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z471,Z4516,Z471,Z471⟩,⟨Z1310,Z5384,Z1310,Z1310⟩,⟨Z2175,(R Z6784 u30 30),Z2175,Z2175⟩,⟨(R u45 Z3115 45),(R (R Z7384 u16 16) u80 80),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4892,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1566 u78 78),(R (R Z5687 u27 27) u91 91),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2315 109),(R Z6949 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3417,(R (R Z7528 u55 55) u92 92),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3434,Z7553,(R u1 Z18 1)⟩,⟨(R (R Z749 u16 16) u47 47),(R (R (R Z4909 u27 27) u78 78) u91 91),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1572,(R (R Z5700 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u109 Z2320 109),(R Z6962 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z172,Z3686,(R Z7692 u92 92),Z172⟩,⟨Z1008,(R Z5065 u78 78),Z1008,Z1008⟩,⟨Z1853,Z6174,Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R (R Z7181 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z309,(R (R Z4074 u27 27) u91 91),Z309,Z309⟩,⟨Z1142,Z5195,Z1142,Z1142⟩,⟨Z1993,(R Z6494 u92 92),Z1993,Z1993⟩,⟨(R Z2783 u120 120),(R (R (R Z7310 u16 16) u80 80) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z483,Z4562,Z483,Z483⟩,⟨Z1321,Z5435,Z1321,Z1321⟩,⟨Z2196,(R Z6797 u30 30),Z2196,Z2196⟩,⟨(R u109 Z3139 109),(R (R Z7390 u16 16) u80 80),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z7597 u30 30),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u127 127),Z5766,(R (R (R Z1623 u87 87) u91 91) u127 127),(R (R (R Z1623 u87 87) u91 91) u127 127)⟩,⟨(R u45 Z2336 45),Z6990,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z188,Z3760,(R Z7730 u55 55),Z188⟩,⟨(R Z1040 u92 92),(R Z5093 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1882,(R (R Z6252 u16 16) u80 80),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z7217 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,(R Z4170 u78 78),Z353,Z353⟩,⟨(R (R u23 Z1172 23) u55 55),Z5242,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z2047,(R Z6580 u30 30),Z2047,Z2047⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R (R Z7329 u16 16) u55 55) u80 80),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4757 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1356 u92 92),Z5481,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2224 43),(R Z6844 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3196 128),Z7423,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R Z7634 u30 30),(R u65 Z67 65)⟩,⟨Z930,Z4985,Z930,Z930⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5962,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7037 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R Z7759 u92 92),(R u65 Z237 65)⟩,⟨Z1096,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1096,Z1096⟩,⟨Z1943,(R (R Z6286 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u124 Z2674 124),(R (R Z7248 u30 30) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z382,Z4290,Z382,Z382⟩,⟨(R u56 Z1220 56),Z5271,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2064,Z6713,Z2064,Z2064⟩,⟨(R u124 Z2973 124),(R (R Z7348 u16 16) u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4805,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1497,Z5610,Z1497,Z1497⟩,⟨(R u107 Z2241 107),Z6906,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7450 u55 55) u92 92),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R (R Z7657 u30 30) u55 55),(R u65 Z127 65)⟩,⟨Z992,Z5012,Z992,Z992⟩,⟨Z1780,Z6034,Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z7110,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3875,(R (R Z7791 u30 30) u55 55),Z277⟩,⟨Z1125,(R Z5155 u78 78),Z1125,Z1125⟩,⟨Z1975,Z6344,Z1975,Z1975⟩,⟨(R u56 Z2745 56),(R (R Z7293 u16 16) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4488 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1286,(R (R Z5354 u27 27) u91 91),Z1286,Z1286⟩,⟨(R Z2096 u120 120),(R (R (R Z6770 u16 16) u30 30) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R (R (R Z7367 u16 16) u30 30) u55 55) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u109 Z657 109),Z4859,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1517,(R (R Z5666 u27 27) u91 91),Z1517,Z1517⟩,⟨(R u107 Z2277 107),(R (R Z6928 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3359,(R Z7502 u92 92),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7570,(R u65 Z22 65)⟩,⟨Z767,(R Z4913 u78 78),Z767,Z767⟩,⟨(R u23 Z1580 23),Z5712,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2324 109),Z6969,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3710,(R Z7700 u30 30),Z176⟩,⟨Z1019,(R Z5071 u78 78),Z1019,Z1019⟩,⟨Z1862,(R Z6198 u30 30),Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R (R (R Z7185 u16 16) u55 55) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z4084,Z328,Z328⟩,⟨Z1146,Z5203,Z1146,Z1146⟩,⟨(R Z2018 u47 47),Z6526,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2834 u120 120) u127 127),(R (R Z7316 u16 16) u80 80),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z499,Z4590,Z499,Z499⟩,⟨Z1338,(R (R Z5444 u27 27) u91 91),Z1338,Z1338⟩,⟨Z2202,(R Z6808 u92 92),Z2202,Z2202⟩,⟨(R Z3153 u127 127),(R Z7401 u92 92),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7601 u30 30),(R u1 Z39 1)⟩,⟨Z904,Z4943,Z904,Z904⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5774,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R Z6997 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z192,Z3764,(R (R Z7737 u30 30) u92 92),Z192⟩,⟨(R u23 Z1045 23),(R Z5097 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1887,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1887,Z1887⟩,⟨(R u113 Z2617 113),Z7225,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z4194,Z359,Z359⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5249 u27 27) u91 91),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2051,(R Z6586 u30 30),Z2051,Z2051⟩,⟨(R u113 Z2924 113),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4763 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1427,(R (R Z5587 u27 27) u91 91),Z1427,Z1427⟩,⟨(R u107 Z2228 107),(R Z6851 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z3200 128),Z7428,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z7641,(R u65 Z71 65)⟩,⟨Z934,(R (R Z4992 u27 27) u91 91),Z934,Z934⟩,⟨Z1755,Z5972,Z1755,Z1755⟩,⟨(R u128 Z2475 128),(R (R Z7056 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z249,Z3830,(R Z7764 u92 92),Z249⟩,⟨Z1102,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1102,Z1102⟩,⟨Z1956,Z6304,Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R Z7255 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z389,Z4334,Z389,Z389⟩,⟨Z1241,Z5280,Z1241,Z1241⟩,⟨(R u56 Z2068 56),(R Z6722 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 Z2984 124),(R (R (R Z7354 u16 16) u80 80) u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4827,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1501,Z5630,Z1501,Z1501⟩,⟨(R u43 Z2246 43),Z6915,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3321,(R Z7456 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3652,Z7662,Z141⟩,⟨Z996,Z5016,Z996,Z996⟩,⟨(R u107 Z1815 107),Z6044,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z7133 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3879,Z7810,Z289⟩,⟨Z1129,(R Z5160 u78 78),Z1129,Z1129⟩,⟨Z1981,(R Z6454 u92 92),Z1981,Z1981⟩,⟨(R u56 Z2750 56),(R (R (R Z7297 u16 16) u80 80) u92 92),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4492 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1301 u91 91),(R (R Z5358 u27 27) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R Z2101 u120 120),(R (R Z6774 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R (R Z7374 u16 16) u55 55) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u109 Z664 109),Z4866,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1549,(R (R Z5674 u27 27) u91 91),Z1549,Z1549⟩,⟨(R u45 Z2301 45),Z6934,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3378,(R Z7509 u55 55),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R Z7578 u92 92),(R u65 Z26 65)⟩,⟨(R Z775 u80 80),(R Z4919 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5741,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u109 Z2328 109),Z6974,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z180,Z3716,Z7708,Z180⟩,⟨Z1027,(R Z5079 u78 78),Z1027,Z1027⟩,⟨Z1867,(R (R Z6234 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z7191,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,(R (R (R Z4142 u27 27) u78 78) u91 91),Z335,Z335⟩,⟨(R u23 Z1151 23),Z5212,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2023,(R Z6546 u92 92),Z2023,Z2023⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z7321 u16 16) u80 80),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),Z4741,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1342,(R (R Z5449 u27 27) u91 91),Z1342,Z1342⟩,⟨Z2206,(R Z6820 u30 30),Z2206,Z2206⟩,⟨(R (R Z3181 u30 30) u64 64),Z7409,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,Z7612,(R u1 Z43 1)⟩,⟨Z908,Z4957,Z908,Z908⟩,⟨Z1653,Z5790,Z1653,Z1653⟩,⟨(R u109 Z2361 109),(R Z7003 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R Z7744 u92 92),(R u1 Z206 1)⟩,⟨Z1078,(R Z5117 u78 78),Z1078,Z1078⟩,⟨(R u45 Z1892 45),(R (R Z6268 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2647 56),Z7234,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z366,(R (R Z4208 u27 27) u91 91),Z366,Z366⟩,⟨(R u23 Z1209 23),(R (R Z5253 u27 27) u91 91),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2056,Z6608,Z2056,Z2056⟩,⟨Z2946,(R (R Z7338 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),Z4773,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5591 u27 27) u91 91),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u107 Z2233 107),(R (R Z6885 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3209,(R Z7434 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R Z7647 u92 92),(R u1 Z91 1)⟩,⟨(R (R Z983 u87 87) u91 91),(R (R Z4996 u27 27) u91 91),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1770,(R Z5992 u92 92),Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3848,(R Z7776 u30 30),Z262⟩,⟨Z1111,(R Z5142 u78 78),Z1111,Z1111⟩,⟨Z1965,(R Z6312 u92 92),Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z7263 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z398,(R (R Z4473 u27 27) u91 91),Z398,Z398⟩,⟨(R (R Z1250 u87 87) u120 120),Z5296,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2079,(R Z6754 u92 92),Z2079,Z2079⟩,⟨(R u124 Z2988 124),(R (R (R Z7358 u16 16) u80 80) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4840 u27 27) u91 91),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1506,(R (R Z5654 u27 27) u91 91),Z1506,Z1506⟩,⟨(R u107 Z2269 107),(R (R Z6920 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3326,Z7462,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z160,Z3671,Z7673,Z160⟩,⟨Z1000,Z5036,Z1000,Z1000⟩,⟨(R u107 Z1828 107),Z6074,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R Z7149 u55 55),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z296,Z3884,Z7833,Z296⟩,⟨Z1133,(R Z5167 u78 78),Z1133,Z1133⟩,⟨Z1985,Z6462,Z1985,Z1985⟩,⟨Z2769,(R (R Z7301 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z460,(R (R Z4506 u27 27) u91 91),Z460,Z460⟩,⟨(R Z1306 u91 91),Z5375,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R (R Z7380 u16 16) u55 55) u80 80),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4878,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1556,(R (R Z5681 u27 27) u91 91),Z1556,Z1556⟩,⟨(R (R u45 Z2312 45) u47 47),Z6938,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3397,(R Z7525 u92 92),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3467,(R Z7590 u92 92),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4925 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1619 u87 87) u91 91),Z5755,(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u45 Z2332 45),Z6980,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z184,Z3741,(R Z7724 u55 55),Z184⟩,⟨(R Z1036 u92 92),(R Z5083 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1876,(R (R Z6244 u16 16) u80 80),Z1876,Z1876⟩,⟨Z2574,Z7204,Z2574,Z2574⟩⟩,⟨⟨(R Z349 u87 87),(R Z4158 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1159 23),Z5220,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2035,(R Z6562 u92 92),Z2035,Z2035⟩,⟨(R u56 Z2856 56),(R (R Z7325 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4751 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1352,Z5468,Z1352,Z1352⟩,⟨(R u43 Z2216 43),(R Z6830 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 Z3186 128),(R Z7414 u30 30),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z7625,(R u65 Z63 65)⟩,⟨Z923,(R (R Z4979 u27 27) u91 91),Z923,Z923⟩,⟨(R (R Z1672 u80 80) u92 92),Z5797,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7007 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R Z7754 u92 92),(R u65 Z227 65)⟩,⟨(R Z1091 u87 87),(R Z5121 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z6278 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,(R Z7239 u30 30),Z2664,Z2664⟩⟩,⟨⟨(R Z377 u16 16),Z4232,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1215,Z5266,Z1215,Z1215⟩,⟨Z2060,Z6658,Z2060,Z2060⟩,⟨(R Z2968 u60 60),(R (R (R Z7343 u16 16) u80 80) u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z579,(R (R Z4801 u27 27) u91 91),Z579,Z579⟩,⟨(R Z1490 u30 30),Z5598,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2237 107),(R (R Z6901 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R Z7444 u30 30) u92 92),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R Z7653 u30 30),(R u65 Z117 65)⟩,⟨(R (R Z988 u87 87) u91 91),Z5003,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1775,Z6010,Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z7073 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3866,(R Z7783 u30 30),Z270⟩,⟨(R Z1121 u30 30),(R Z5149 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1969,Z6332,Z1969,Z1969⟩,⟨Z2731,(R Z7284 u55 55),Z2731,Z2731⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4477 u27 27) u91 91),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1254,(R (R Z5340 u27 27) u91 91),Z1254,Z1254⟩,⟨Z2086,(R (R Z6766 u16 16) u80 80),Z2086,Z2086⟩,⟨Z2992,(R (R (R Z7363 u16 16) u30 30) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4847 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1513,(R (R Z5661 u27 27) u91 91),Z1513,Z1513⟩,⟨(R u107 Z2273 107),(R (R Z6924 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3351,Z7469,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z164,Z3680,(R Z7682 u55 55),Z164⟩,⟨Z1004,(R Z5058 u78 78),Z1004,Z1004⟩,⟨Z1840,(R (R Z6106 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u49 Z2527 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,(R (R Z4002 u27 27) u91 91),Z300,Z300⟩,⟨Z1137,(R Z5176 u78 78),Z1137,Z1137⟩,⟨Z1989,Z6476,Z1989,Z1989⟩,⟨Z2779,(R (R Z7305 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z472,Z4536,Z472,Z472⟩,⟨Z1311,Z5385,Z1311,Z1311⟩,⟨Z2176,Z6788,Z2176,Z2176⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R (R Z7385 u16 16) u55 55) u80 80),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z724,Z4896,Z724,Z724⟩,⟨(R Z1568 u78 78),(R (R Z5688 u27 27) u91 91),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2316 109),(R Z6950 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3418,(R Z7529 u92 92),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z7567,(R u65 Z19 65)⟩,⟨(R Z750 u47 47),(R Z4910 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u23 Z1574 23),Z5709,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2321 109),Z6963,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z173,Z3688,(R Z7693 u92 92),Z173⟩,⟨Z1009,(R Z5066 u78 78),Z1009,Z1009⟩,⟨Z1856,Z6178,Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R (R Z7182 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4076 u27 27) u91 91),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1143,(R (R Z5196 u27 27) u91 91),Z1143,Z1143⟩,⟨Z1994,(R Z6498 u30 30),Z1994,Z1994⟩,⟨(R Z2784 u120 120),(R (R (R Z7311 u16 16) u30 30) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z488,Z4566,Z488,Z488⟩,⟨Z1322,Z5437,Z1322,Z1322⟩,⟨Z2199,Z6798,Z2199,Z2199⟩,⟨(R u109 Z3141 109),(R (R (R Z7392 u16 16) u55 55) u80 80),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7598 u30 30),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4939,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u127 127),Z5768,(R (R (R Z1624 u87 87) u91 91) u127 127),(R (R (R Z1624 u87 87) u91 91) u127 127)⟩,⟨(R u45 Z2337 45),(R (R Z6992 u30 30) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z189,Z3761,(R (R Z7734 u30 30) u92 92),Z189⟩,⟨(R Z1041 u92 92),(R Z5094 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1884,(R (R (R Z6254 u16 16) u80 80) u92 92),Z1884,Z1884⟩,⟨(R u113 Z2605 113),(R Z7218 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,(R Z4172 u78 78),Z354,Z354⟩,⟨(R (R u23 Z1173 23) u55 55),Z5245,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z2048,(R Z6582 u30 30),Z2048,Z2048⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R Z7330 u16 16) u80 80),(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4758 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1359 u92 92),Z5483,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6846 u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u128 Z3197 128),(R Z7424 u92 92),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,Z7635,(R u65 Z68 65)⟩,⟨Z931,Z4986,Z931,Z931⟩,⟨Z1731,(R (R Z5965 u16 16) u80 80),Z1731,Z1731⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7053 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R (R Z7760 u55 55) u92 92),(R u65 Z239 65)⟩,⟨Z1098,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1098,Z1098⟩,⟨Z1947,(R (R Z6288 u16 16) u80 80),Z1947,Z1947⟩,⟨(R Z2677 u120 120),(R Z7250 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z383,Z4294,Z383,Z383⟩,⟨(R u56 Z1221 56),Z5272,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2065 56),(R (R Z6715 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u124 Z2975 124),(R (R Z7349 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4806,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1498,Z5611,Z1498,Z1498⟩,⟨Z2242,(R Z6907 u92 92),Z2242,Z2242⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R Z7451 u92 92),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R Z7658 u30 30),(R u65 Z128 65)⟩,⟨Z993,Z5013,Z993,Z993⟩,⟨Z1781,(R (R Z6038 u16 16) u80 80),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z7112,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3876,Z7804,Z283⟩,⟨Z1126,(R Z5157 u78 78),Z1126,Z1126⟩,⟨Z1976,Z6356,Z1976,Z1976⟩,⟨(R u56 Z2746 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4489 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R (R Z5355 u27 27) u91 91),Z1287,Z1287⟩,⟨(R Z2098 u120 120),(R (R Z6771 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4860,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1518,(R (R Z5667 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R (R Z6929 u16 16) u55 55) u80 80),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3372,Z7504,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7571,(R u65 Z23 65)⟩,⟨(R Z772 u80 80),(R Z4914 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5715,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 Z2325 109),Z6971,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z177,Z3712,(R (R Z7702 u30 30) u55 55),Z177⟩,⟨Z1021,(R Z5075 u78 78),Z1021,Z1021⟩,⟨Z1863,Z6206,Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z330,(R Z4126 u78 78),Z330,Z330⟩,⟨Z1147,Z5209,Z1147,Z1147⟩,⟨(R (R Z2020 u47 47) u55 55),Z6528,(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z7317 u16 16) u55 55) u80 80),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z500,(R Z4733 u78 78),Z500,Z500⟩,⟨Z1339,(R (R Z5446 u27 27) u91 91),Z1339,Z1339⟩,⟨Z2203,(R Z6809 u30 30),Z2203,Z2203⟩,⟨Z3158,(R Z7402 u30 30),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R (R Z7602 u30 30) u55 55),(R u1 Z40 1)⟩,⟨Z905,Z4950,Z905,Z905⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5777,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6999 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z193,Z3765,(R (R (R Z7738 u30 30) u55 55) u92 92),Z193⟩,⟨Z1067,(R Z5100 u78 78),Z1067,Z1067⟩,⟨Z1888,(R (R Z6262 u16 16) u80 80),Z1888,Z1888⟩,⟨Z2626,Z7227,Z2626,Z2626⟩⟩,⟨⟨Z360,Z4196,Z360,Z360⟩,⟨(R u23 Z1206 23),(R (R Z5250 u27 27) u91 91),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u56 Z2052 56),(R (R Z6590 u30 30) u55 55),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2928 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4766 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1430,(R (R Z5588 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u107 Z2229 107),(R Z6852 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3202,Z7429,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z87,Z3596,(R (R Z7643 u30 30) u92 92),Z87⟩,⟨Z936,(R (R Z4993 u27 27) u91 91),Z936,Z936⟩,⟨Z1756,Z5974,Z1756,Z1756⟩,⟨(R Z2483 u80 80),(R (R (R Z7058 u16 16) u80 80) u92 92),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z251,Z3831,(R Z7769 u30 30),Z251⟩,⟨Z1105,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1105,Z1105⟩,⟨Z1959,Z6306,Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R Z7257 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,Z4336,Z391,Z391⟩,⟨Z1244,Z5283,Z1244,Z1244⟩,⟨(R u56 Z2069 56),(R (R Z6732 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 Z2985 124),(R (R (R Z7355 u16 16) u80 80) u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4828,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1503,Z5638,Z1503,Z1503⟩,⟨(R u43 Z2247 43),(R (R Z6917 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3323,(R Z7457 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z155,Z3653,(R Z7664 u55 55),Z155⟩,⟨Z997,Z5019,Z997,Z997⟩,⟨(R u107 Z1818 107),(R Z6062 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z7138 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3880,Z7813,Z292⟩,⟨Z1130,(R Z5163 u78 78),Z1130,Z1130⟩,⟨Z1982,(R Z6456 u92 92),Z1982,Z1982⟩,⟨Z2754,(R (R (R Z7298 u16 16) u30 30) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4494 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1302 u91 91),(R (R Z5361 u27 27) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6775 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7377 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z665 u78 78),Z4868,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1550,(R (R Z5675 u27 27) u91 91),Z1550,Z1550⟩,⟨(R u45 Z2309 45),Z6935,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3380,(R Z7512 u92 92),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z7584,(R u65 Z27 65)⟩,⟨Z776,Z4921,Z776,Z776⟩,⟨(R u63 Z1588 63),Z5745,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨Z2329,Z6975,Z2329,Z2329⟩⟩,⟨⟨Z181,Z3733,(R Z7709 u55 55),Z181⟩,⟨Z1028,(R Z5080 u78 78),Z1028,Z1028⟩,⟨Z1873,(R (R Z6236 u16 16) u80 80),Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R Z7192 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z341,(R (R (R Z4143 u27 27) u78 78) u91 91),Z341,Z341⟩,⟨(R u23 Z1153 23),Z5213,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2026,(R Z6550 u92 92),Z2026,Z2026⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R (R Z7322 u16 16) u80 80) u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4743,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1343,(R (R Z5452 u27 27) u91 91),Z1343,Z1343⟩,⟨(R u43 Z2212 43),Z6821,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7411,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z7613,(R u1 Z44 1)⟩,⟨Z920,Z4958,Z920,Z920⟩,⟨(R u128 Z1655 128),Z5791,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 Z2363 109),(R Z7004 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R (R Z7745 u55 55) u92 92),(R u65 Z221 65)⟩,⟨Z1088,(R Z5118 u78 78),Z1088,Z1088⟩,⟨(R u109 Z1918 109),(R (R Z6270 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u60 60),(R Z7235 u55 55),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z369,Z4209,Z369,Z369⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z5256 u27 27) u91 91),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u56 Z2057 56),(R Z6620 u55 55),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2952,(R (R Z7339 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z559 u91 91),Z4774,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1466,(R (R Z5592 u27 27) u91 91),Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z6889,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R Z7435 u30 30),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R Z7648 u92 92),(R u1 Z100 1)⟩,⟨(R (R Z984 u87 87) u91 91),(R (R Z4997 u27 27) u91 91),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1771,(R Z5994 u30 30),Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3849,(R Z7777 u30 30),Z263⟩,⟨Z1114,(R Z5143 u78 78),Z1114,Z1114⟩,⟨Z1966,(R Z6314 u30 30),Z1966,Z1966⟩,⟨(R u113 Z2720 113),Z7276,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4474 u27 27) u91 91),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5298,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2080,Z6762,Z2080,Z2080⟩,⟨Z2989,(R (R (R (R Z7359 u16 16) u55 55) u80 80) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4841 u27 27) u91 91),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1507,(R (R Z5655 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u107 Z2270 107),(R (R Z6921 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3327,Z7463,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z161,Z3672,(R Z7675 u55 55),Z161⟩,⟨Z1001,Z5042,Z1001,Z1001⟩,⟨(R u107 Z1830 107),Z6078,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z7834 u55 55),(R Z297 u78 78)⟩,⟨Z1134,(R Z5170 u78 78),Z1134,Z1134⟩,⟨Z1986,Z6466,Z1986,Z1986⟩,⟨Z2770,(R (R Z7302 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z466,(R (R Z4507 u27 27) u91 91),Z466,Z466⟩,⟨Z1307,Z5377,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6781,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3105,(R (R Z7381 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4884,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1558,(R (R Z5682 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u109 Z2313 109),Z6942,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3399,(R Z7526 u92 92),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R Z7592 u92 92),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4926,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u127 127),Z5756,(R (R (R Z1620 u87 87) u91 91) u127 127),(R (R (R Z1620 u87 87) u91 91) u127 127)⟩,⟨(R u45 Z2333 45),(R Z6982 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z185,Z3756,Z7725,Z185⟩,⟨(R Z1037 u92 92),(R Z5086 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1877,(R (R Z6246 u16 16) u80 80),Z1877,Z1877⟩,⟨(R u49 Z2579 49),(R Z7205 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4160 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1160 23),(R (R Z5235 u27 27) u91 91),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2043,(R Z6574 u30 30),Z2043,Z2043⟩,⟨(R u56 Z2859 56),(R (R Z7326 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4753 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1353,Z5473,Z1353,Z1353⟩,⟨(R u43 Z2217 43),Z6837,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 Z3188 128),Z7415,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,Z7628,(R u65 Z64 65)⟩,⟨Z924,Z4981,Z924,Z924⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5818,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7012,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3816,(R Z7755 u92 92),(R u65 Z231 65)⟩,⟨Z1093,(R Z5122 u78 78),Z1093,Z1093⟩,⟨(R u109 Z1931 109),(R (R Z6280 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2668 124),Z7241,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4246,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1216 56),Z5268,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2061 56),(R Z6678 u55 55),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2970 u60 60),(R (R (R Z7344 u16 16) u30 30) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4802,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1493,Z5606,Z1493,Z1493⟩,⟨(R u107 Z2238 107),Z6902,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u63 (R (R Z3237 u47 47) u55 55) 63),(R Z7447 u92 92),(R u63 (R (R Z3237 u47 47) u55 55) 63),(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7654 u30 30),(R u65 Z118 65)⟩,⟨Z989,Z5006,Z989,Z989⟩,⟨Z1777,Z6012,Z1777,Z1777⟩,⟨(R u113 Z2511 113),(R Z7086 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z272,Z3868,(R (R Z7784 u30 30) u55 55),Z272⟩,⟨Z1122,(R Z5150 u78 78),Z1122,Z1122⟩,⟨Z1970,Z6334,Z1970,Z1970⟩,⟨Z2734,Z7285,Z2734,Z2734⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4480 u27 27) u91 91),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1275 u27 27),Z5347,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2088,(R (R Z6767 u16 16) u80 80),Z2088,Z2088⟩,⟨Z2997,(R (R (R Z7364 u16 16) u30 30) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u45 Z627 45),Z4849,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1514,(R (R Z5663 u27 27) u91 91),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6925 u16 16) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3352,Z7484,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z165,Z3682,Z7683,Z165⟩,⟨Z1005,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1005,Z1005⟩,⟨Z1849,(R Z6134 u30 30),Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u23 Z303 23),(R (R Z4004 u27 27) u91 91),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1138,(R Z5178 u78 78),Z1138,Z1138⟩,⟨Z1990,(R Z6482 u55 55),Z1990,Z1990⟩,⟨Z2780,(R (R Z7307 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z475,Z4554,Z475,Z475⟩,⟨Z1315,Z5395,Z1315,Z1315⟩,⟨Z2177,Z6793,Z2177,Z2177⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7386 u16 16) u80 80),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4904 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1569 u78 78),(R (R Z5691 u27 27) u91 91),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2317 109),Z6959,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3420,(R Z7534 u30 30),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34703 ok34703)

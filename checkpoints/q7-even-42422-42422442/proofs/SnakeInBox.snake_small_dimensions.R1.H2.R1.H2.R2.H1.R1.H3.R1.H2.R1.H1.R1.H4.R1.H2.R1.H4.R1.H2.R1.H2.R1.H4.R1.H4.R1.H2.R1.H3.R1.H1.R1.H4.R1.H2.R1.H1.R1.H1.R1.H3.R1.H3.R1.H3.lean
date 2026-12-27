import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s20502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379517371482252951582) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 127552879132686) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744829) (lf 1062977067757174888) (lf 141300197744829) (lf 141300197744829)) (lf 7584194637)) (node (node (lf 110512261111943) (lf 8265069192104676802624) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926672416805) (lf 96768163708966) (lf 59926672416805) (lf 59926672416805)) (lf 59928820162629) (lf 3252619)) (node (node (lf 26939175854093) (lf 81372987424776) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446953) (lf 17181573200) (lf 62126769446953) (lf 62126769446953)) (lf 990910679573217428) (lf 3375433)) (node (node (lf 972878684850667668) (lf 96766418878476) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 33539064487979) (lf 828759099868315690) (lf 33539064487979) (lf 33539064487979)) (lf 1153045214430691536) (lf 900819991971561526))) (node (node (node (lf 1597587) (lf 837761897184313384) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 7674701296663068655630) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 8781713131959281877052) (lf 1613893) (lf 1613893)) (lf 16040943823)) (node (node (lf 1006739467) (lf 113257214492748) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125901) (lf 114360618450986) (lf 130303739125901) (lf 130303739125901)) (lf 114912858300559) (lf 3293455)) (node (node (lf 114908697059465) (lf 6493992579054663139336) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 6936741473815424745508) (lf 1466419) (lf 1466419)) (lf 2023575) (lf 3440993)) (node (node (lf 10403094669) (lf 7231862344203410636812) (lf 10403094669) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 8707908131370195288106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1925283) (lf 1335408))) (node (node (node (lf 11074117765) (lf 113261241024556) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 129752305074196) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 8781713142954398154832) (lf 1646665) (lf 1646665)) (lf 13577312604388730732592)) (node (node (lf 9887797105876965343236) (lf 14161412144) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488437388) (lf 103366038880306) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 62127843434569) (lf 3227941)) (node (node (lf 1220629) (lf 8560054936911655288840) (lf 1220629) (lf 1220629)) (node (lf 4093943829) (lf 1044936279626416164) (lf 4093943829) (lf 4093943829)) (lf 614427) (lf 3375473)) (node (node (lf 10551960982613777367054) (lf 1153018271025725452) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 8560136023695180660784) (lf 1564735) (lf 1564735)) (lf 15638257863) (lf 7600959357463881646096))) (node (node (node (lf 13355835527) (lf 105565599039546) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 1153024868632461332) (lf 12550758539) (lf 12550758539)) (lf 128106595131529) (lf 1711434935858593852)) (node (node (lf 9961593089371192508422) (lf 1071972722542493758) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040419471) (lf 104466221613116) (lf 16040419471) (lf 16040419471)) (lf 114912858284177) (lf 3391803)) (node (node (lf 10671546503) (lf 1153029265873731592) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 1153051257985663012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 794717) (lf 819744752043212816)) (node (node (lf 3020234789) (lf 8781505939988143390732) (lf 3020234789) (lf 3020234789)) (node (lf 12819325111) (lf 1153051258790969392) (lf 12819325111) (lf 12819325111)) (lf 128108541313192) (lf 92369177608216)))) (node (node (node (node (lf 1106053) (lf 954873082769113118) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 6125057700878335901710) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 8707718990081450033212) (lf 106115557171377) (lf 106115557171377)) (lf 13429734148749316948012)) (node (node (lf 110512261111941) (lf 123158187999296) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538124849165) (lf 104464745218086) (lf 33538124849165) (lf 33538124849165)) (lf 100344827939109294114947140) (lf 3514795)) (node (node (lf 44533509398543) (lf 96766150443016) (lf 44533509398543) (lf 44533509398543)) (node (lf 11216124835161333661712) (lf 130857722298476) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 680007) (lf 3359055)) (node (node (lf 2080595987) (lf 104463000387596) (lf 2080595987) (lf 2080595987)) (node (lf 94905178124558541550665754) (lf 828760199379959850) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1594332549051072546) (lf 13087752250))) (node (node (node (lf 2483101701) (lf 8265006128515753967656) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335497) (lf 8781713106670514438158) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907571875973) (lf 8781695118660283990078) (lf 125907571875973) (lf 125907571875973)) (lf 1958095)) (node (node (lf 10403029131) (lf 15033172044) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511117) (lf 17181261866) (lf 103915728511117) (lf 103915728511117)) (lf 131405532717199) (lf 3522833)) (node (node (lf 114910844559501) (lf 7231862342004387381256) (lf 114910844559501) (lf 114910844559501)) (node (lf 133603213598867) (lf 6567833613938326896676) (lf 133603213598867) (lf 133603213598867)) (lf 6510288921) (lf 3539297)) (node (node (lf 14832279693) (lf 1153011673955860492) (lf 14832279693) (lf 14832279693)) (node (lf 4362575931) (lf 828760199782613040) (lf 4362575931) (lf 4362575931)) (lf 15638241477) (lf 6715326490739862650896))) (node (node (node (lf 13221798021) (lf 123156845821996) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 828752501322055700) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874249) (lf 1153051262549065832) (lf 57729796874249) (lf 57729796874249)) (lf 16577880247)) (node (node (lf 9731940491) (lf 15570985064) (lf 9731940491) (lf 9731940491)) (node (lf 16040468651) (lf 127555295051826) (lf 16040468651) (lf 16040468651)) (lf 62127843434513) (lf 3227943)) (node (node (lf 14295441557) (lf 8560081958509419560968) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 7231970443788607258660) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 3252619)) (node (node (lf 104464276209806) (lf 936849886958714892) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638576148511) (lf 8560145030894435418160) (lf 34638576148511) (lf 34638576148511)) (lf 16577781927) (lf 1008885487811264528))) (node (node (node (lf 1122313) (lf 12482871354) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 96768029491236) (lf 26941055131685) (lf 26941055131685)) (lf 128107668906121) (lf 17249001711)) (node (node (lf 9731956871) (lf 1071984268823871592) (lf 9731956871) (lf 9731956871)) (node (lf 16040583311) (lf 129754989428796) (lf 16040583311) (lf 16040583311)) (lf 114912791167120) (lf 3375425)) (node (node (lf 1261021641035644936) (lf 1153051256106614792) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719529) (lf 8560081975002093977638) (lf 106115288719529) (lf 106115288719529)) (lf 1810645) (lf 819744752580083736)) (node (node (lf 774711505958748292) (lf 8781713105571002810380) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819292319) (lf 140749837844530) (lf 12819292319) (lf 12819292319)) (lf 7315742763) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 10603823134) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 6936723447322287325198) (lf 26940786663433) (lf 26940786663433)) (node (lf 869299194305118384) (lf 1153029269363392572) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906717868)) (node (node (lf 110512261243017) (lf 109958679593032) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238059478307602444) (lf 130853024677926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 100344827939109294114897932) (lf 3227913)) (node (node (lf 44533509398537) (lf 104462731952136) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460905) (lf 6494001601647080685604) (lf 12953460905) (lf 12953460905)) (lf 1777863) (lf 3490127)) (node (node (lf 1269907) (lf 129751768203276) (lf 1269907) (lf 1269907)) (node (lf 103916399648939) (lf 1062950678538584106) (lf 103916399648939) (lf 103916399648939)) (lf 1876163) (lf 13423370312))) (node (node (node (lf 4630618117) (lf 123156577386536) (lf 4630618117) (lf 4630618117)) (node (lf 97318121808009) (lf 93468420816916) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 1153052359242137662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856913489)) (node (node (lf 11476787339) (lf 123159127523406) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 104465416306736) (lf 130304812884133) (lf 130304812884133)) (lf 1071971074416656526) (lf 3359007)) (node (node (lf 7674638247921714299016) (lf 6272640657369000624136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1089973376418857106) (lf 8560081973902582349860) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 14564368537) (lf 3211625)) (node (node (lf 120956615032972) (lf 828755799320117260) (lf 120956615032972) (lf 120956615032972)) (node (lf 532541) (lf 846777896827060272) (lf 532541) (lf 532541)) (lf 15369543845) (lf 7379472327789397770256))) (node (node (node (lf 2617319431) (lf 105565330604086) (lf 2617319431) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 828755799856988180) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 110514274869385) (lf 2056315)) (node (node (lf 11611021453) (lf 846773492539424816) (lf 11611021453) (lf 11611021453)) (node (lf 12819243151) (lf 12617973820) (lf 12819243151) (lf 12819243151)) (lf 62128917192781) (lf 3244331)) (node (node (lf 3691192343) (lf 140749837500424) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503578646) (lf 8560145024297365651492) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2056403) (lf 3375485)) (node (node (lf 319523) (lf 7674692288364302270476) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 8560226095687728234544) (lf 12953575607) (lf 12953575607)) (lf 1621357445551800392) (lf 927820695592353808))) (node (node (node (lf 40133852274697) (lf 14228602938) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124898341) (lf 104464611000356) (lf 33538124898341) (lf 33538124898341)) (lf 8560262142083443769480) (lf 140754267586798)) (node (node (lf 10671480971) (lf 6936606350433440595976) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176731369614) (lf 127556100358206) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 679955) (lf 3506497)) (node (node (lf 84122774184073) (lf 6936615359831718608908) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 7231970444888118886438) (lf 864792845495894168) (lf 864792845495894168)) (lf 1843297) (lf 10940039198)) (node (node (lf 1026915284114751620) (lf 91268994875406) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 8707718984583891894322) (lf 1581121) (lf 1581121)) (lf 15906726091) (lf 10201169944)))) (node (node (node (node (lf 1597575) (lf 123155906297886) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 7231970431693979353102) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 1153035866433257532) (lf 565315) (lf 565315)) (lf 62129856929871)) (node (node (lf 7379454317793297612932) (lf 1008916275210747976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460059301) (lf 12349423658) (lf 103915460059301) (lf 103915460059301)) (lf 100948774286038799349235726) (lf 3195149)) (node (node (lf 79724190736521) (lf 130851011411976) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318390276241) (lf 8781397866791225835556) (lf 97318390276241) (lf 97318390276241)) (lf 2023635) (lf 3490139)) (node (node (lf 10671579275) (lf 6272631652368769122316) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 8560136020396645777450) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892547) (lf 1736867))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 103364025614356) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 1153052359644790852) (lf 15503794375) (lf 15503794375)) (lf 62129722695729)) (node (node (lf 1155085) (lf 15033303136) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 129754184122416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535523156041) (lf 3490079)) (node (node (lf 10134659219) (lf 8560036922513145774088) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 6936777502612443775012) (lf 499763) (lf 499763)) (lf 761931) (lf 3309933)) (node (node (lf 120958896734348) (lf 828759097855049740) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953559227) (lf 140749837828144) (lf 12953559227) (lf 12953559227)) (lf 7047274535) (lf 100065222246416))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 1153018271562596372) (lf 11611234443) (lf 11611234443)) (lf 128107132035269) (lf 2056379)) (node (node (lf 17043571204103) (lf 1062965522348212272) (lf 17043571204103) (lf 17043571204103)) (node (lf 11476983951) (lf 15570763880) (lf 11476983951) (lf 11476983951)) (lf 53331750363153) (lf 3211569)) (node (node (lf 10268893319) (lf 8707709954294892953608) (lf 10268893319) (lf 10268893319)) (node (lf 105015777091751) (lf 1153035864822644772) (lf 105015777091751) (lf 105015777091751)) (lf 2056347) (lf 3506557)) (node (node (lf 1368227) (lf 1153024868095590412) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 8707908134668730171440) (lf 1581247) (lf 1581247)) (lf 128108541542600) (lf 9664593936))) (node (node (node (lf 92918464454791) (lf 927847081589702720) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723179) (lf 129753378816036) (lf 59927477723179) (lf 59927477723179)) (lf 5167996939) (lf 137455464202430)) (node (node (lf 13892837519) (lf 78074452492296) (lf 13892837519) (lf 13892837519)) (node (lf 35737416605713) (lf 17181474884) (lf 35737416605713) (lf 35737416605713)) (lf 1728659) (lf 3195205)) (node (node (lf 119309428007061) (lf 1153002877862707212) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532782744) (lf 8560145025396877279270) (lf 105565532782744) (lf 105565532782744)) (lf 1585320401457348688) (lf 837764099630121004)) (node (node (lf 12282306727) (lf 12349194254) (lf 12282306727) (lf 12282306727)) (node (lf 1441187619047702576) (lf 882808893406216252) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040943787) (lf 10201464856))))) (node (node (node (node (node (lf 90117) (lf 100066161770526) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 129751902421006) (lf 15503646887) (lf 15503646887)) (node (lf 106115691389105) (lf 140753059119208) (lf 106115691389105) (lf 106115691389105)) (lf 7584194605)) (node (node (lf 84122371432581) (lf 927847083871420480) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350157) (lf 97867675353126) (lf 33538393350157) (lf 33538393350157)) (lf 44535388872717) (lf 3293443)) (node (node (lf 44531361898509) (lf 90169080578056) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695639569) (lf 129757942218856) (lf 62125695639569) (lf 62125695639569)) (lf 990909030104334484) (lf 3424585)) (node (node (lf 972878684850667656) (lf 97865930522636) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638576115755) (lf 6936768498711723900970) (lf 34638576115755) (lf 34638576115755)) (lf 123709823844560) (lf 13087719478))) (node (node (node (lf 7158066364012550996100) (lf 864783492532666408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1153029266276384782) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953832472922519257092) (lf 1153051259596275772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1958123)) (node (node (lf 2885787659) (lf 13825065036) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511141) (lf 127554758180906) (lf 103915728511141) (lf 103915728511141)) (lf 131405666967751) (lf 3326223)) (node (node (lf 114910844559503) (lf 828752500516749320) (lf 114910844559503) (lf 114910844559503)) (node (lf 3959873587) (lf 8560054952304818077732) (lf 3959873587) (lf 3959873587)) (lf 1108004269683425430) (lf 3473761)) (node (node (lf 12684845205) (lf 8560027917512914272268) (lf 12684845205) (lf 12684845205)) (node (lf 1548349) (lf 1153049059365027882) (lf 1548349) (lf 1548349)) (lf 1990851) (lf 1597552))) (node (node (node (lf 13221601413) (lf 116559776186412) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 17181081620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 1153051260938453072) (lf 57729796874309) (lf 57729796874309)) (lf 16577880243)) (node (node (lf 9887797121270329483274) (lf 1728696) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879669927) (lf 104465550524466) (lf 11879669927) (lf 11879669927)) (lf 44535523123217) (lf 3309861)) (node (node (lf 10268876947) (lf 8707628889501600137224) (lf 10268876947) (lf 10268876947)) (node (lf 499749) (lf 1062950678135930916) (lf 499749) (lf 499749)) (lf 1007643) (lf 3408241)) (node (node (lf 86441664369572064459407374) (lf 6936777489418304241676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 8707709976285125509168) (lf 35738356244535) (lf 35738356244535)) (lf 15638257831) (lf 8265042144118633463824))) (node (node (node (lf 11208417415) (lf 109963645616186) (lf 11208417415) (lf 11208417415)) (node (lf 15772115115) (lf 1153051256911921172) (lf 15772115115) (lf 15772115115)) (lf 128107668971721) (lf 17249034487)) (node (node (lf 87420906365067) (lf 1062957271447396420) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819161231) (lf 107764756545596) (lf 12819161231) (lf 12819161231)) (lf 123709085573265) (lf 3440955)) (node (node (lf 12282224791) (lf 1153035862943596552) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 1153052357497307172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761933) (lf 837759150552727568)) (node (node (lf 10773096719422698307588) (lf 1153029266142167052) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819325087) (lf 1153052358302613552) (lf 12819325087) (lf 12819325087)) (lf 128108407095464) (lf 94568200896536)))) (node (node (node (node (lf 1138821) (lf 109961766567966) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 7231862345302922264590) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 1153025970828460092) (lf 141300197728441) (lf 141300197728441)) (lf 15906717924)) (node (node (lf 92919001391241) (lf 12885819456) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723173) (lf 114360350015526) (lf 59927477723173) (lf 59927477723173)) (lf 100344237589254090412032012) (lf 3547567)) (node (node (lf 26939175837705) (lf 97865662087176) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686313) (lf 17181802604) (lf 11879686313) (lf 11879686313)) (lf 974919) (lf 3408207)) (node (node (lf 2080595979) (lf 107761535320076) (lf 2080595979) (lf 2080595979)) (node (lf 94905178115550791936065562) (lf 6936777505910978658346) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1892581) (lf 12886237248))) (node (node (node (lf 4630585349) (lf 109962437656616) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160359) (lf 1153051256509267982) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026937276696404162) (lf 1153049060707205182) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 62129856946281)) (node (node (lf 11476770955) (lf 917580) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 97868346441776) (lf 130304812916909) (lf 130304812916909)) (lf 131405532684431) (lf 3375385)) (node (node (lf 114910844559497) (lf 8560027915313891016712) (lf 114910844559497) (lf 114910844559497)) (node (lf 837769598262853778) (lf 828759099465662500) (lf 837769598262853778) (lf 837769598262853778)) (lf 5973286937) (lf 3162467)) (node (node (lf 14832607381) (lf 6936723446222775697420) (lf 14832607381) (lf 14832607381)) (node (lf 4094124077) (lf 6936777509209513541680) (lf 4094124077) (lf 4094124077)) (lf 15638241445) (lf 86871082516496))) (node (node (node (lf 7231862348606289805445) (lf 11543642156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 8707601874500905631764) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 1153052362060709992) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 2023655)) (node (node (lf 95117487743115) (lf 15839420524) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819243175) (lf 129754318340146) (lf 12819243175) (lf 12819243175)) (lf 53331750395977) (lf 3326247)) (node (node (lf 14295408773) (lf 1153018270757289992) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 8560136017098110894116) (lf 34638307680295) (lf 34638307680295)) (lf 2056413) (lf 3449251)) (node (node (lf 104464276177038) (lf 1062950676525318156) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575611) (lf 8707718983484380266544) (lf 12953575611) (lf 12953575611)) (lf 15503777959) (lf 79172354015248))) (node (node (node (lf 13745036271623) (lf 8265069188806141919290) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538393350187) (lf 97867541135396) (lf 33538393350187) (lf 33538393350187)) (lf 7969930299079227113608) (lf 17249001663)) (node (node (lf 10671497359) (lf 1071986467847127148) (lf 10671497359) (lf 10671497359)) (node (lf 855780697633505422) (lf 130854501072956) (lf 855780697633505422) (lf 855780697633505422)) (lf 123159329751184) (lf 3408193)) (node (node (lf 1261056275853262868) (lf 1153052355618258952) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115288719513) (lf 1153018272770555942) (lf 106115288719513) (lf 106115288719513)) (lf 794719) (lf 837759151089598488)) (node (node (lf 1026915284316102818) (lf 1153051256375050252) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1564855) (lf 7010609522600271380530) (lf 1564855) (lf 1564855)) (lf 7449960491) (lf 109961363914776)))) (node (node (node (node (lf 1138823) (lf 8265069173412979130398) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 6936768483318561112078) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151792) (lf 8560226102284798001212) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 130307833233580)) (node (node (lf 6198790635083801870468) (lf 13422395464) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292645) (lf 17181229094) (lf 97318390292645) (lf 97318390292645)) (lf 1695823) (lf 3293449)) (node (node (lf 10035389090457605750796) (lf 114358336749576) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879653521) (lf 6936723459416915230756) (lf 11879653521) (lf 11879653521)) (lf 2023641) (lf 3539279)) (node (node (lf 1269899) (lf 130851279847436) (lf 1269899) (lf 1269899)) (node (lf 138001394393259) (lf 140749837778986) (lf 138001394393259) (lf 138001394393259)) (lf 1876131) (lf 123156241842252))) (node (node (node (lf 4630683653) (lf 11275206696) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289445) (lf 96766955749396) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026937276495052932) (lf 1153035866970128452) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856913457)) (node (node (lf 13624270987) (lf 13825343566) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 107763951239216) (lf 130303739076749) (lf 130303739076749)) (lf 1071971074416623758) (lf 3408159)) (node (node (lf 936845489248256140) (lf 6494001586253917896712) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8929061901273685835922) (lf 8707655926492527198244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15101272265) (lf 3309929)) (node (node (lf 120958896783508) (lf 6936741460621285212172) (lf 120958896783508) (lf 120958896783508)) (node (lf 4362575917) (lf 936849889374634032) (lf 4362575917) (lf 4362575917)) (lf 1062977070777794724) (lf 94567664025616))) (node (node (node (lf 2617368583) (lf 109963377180726) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 8707628896098669903892) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 128107132035271) (lf 1007675)) (node (node (lf 11610988677) (lf 846773493344731184) (lf 11610988677) (lf 11610988677)) (node (lf 16040583345) (lf 12752191550) (lf 16040583345) (lf 16040583345)) (lf 53331750395921) (lf 3309867)) (node (node (lf 3691241495) (lf 7231970428395444469768) (lf 3691241495) (lf 3691241495)) (node (lf 11437512780695877238806) (lf 8781532974780047196196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1728667) (lf 3391869)) (node (node (lf 352291) (lf 8560136003903971360780) (lf 352291) (lf 352291)) (node (lf 106115691372703) (lf 8707800048277673082928) (lf 106115691372703) (lf 106115691372703)) (lf 13282160193960348811304) (lf 14228258832))) (node (node (node (lf 40134926082057) (lf 123157785346106) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 107763145932836) (lf 24741897609229) (lf 24741897609229)) (lf 8560262142083443753096) (lf 140754267586750)) (node (node (lf 13892706443) (lf 7010393326728413020168) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731336846) (lf 129755123646526) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1745107) (lf 3522881)) (node (node (lf 101715094462613) (lf 7010402336126691033100) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897448) (lf 7674692302657953431590) (lf 105565532897448) (lf 105565532897448)) (lf 12986944728738600517712) (lf 13087522846)) (node (node (lf 10847144912192706764834) (lf 93468018163726) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 35738356260913) (lf 1153035865762168882) (lf 35738356260913) (lf 35738356260913)) (lf 15906726059) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 10604118046) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 7674692289463813898254) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 8707908141265799938108) (lf 1614019) (lf 1614019)) (lf 62129856897103)) (node (node (lf 7379454317793767399558) (lf 123158724870216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 95119232770189) (lf 103365502009386) (lf 95119232770189) (lf 95119232770189)) (lf 100949364644900102929465358) (lf 3244301)) (node (node (lf 97316511015053) (lf 17180983304) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 6494019616045590200356) (lf 106114751766673) (lf 106114751766673)) (lf 1728663) (lf 3318163)) (node (node (lf 12550660251) (lf 6493992581253686394892) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 8707709972986590625834) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892515) (lf 1736899))) (node (node (node (lf 11074084997) (lf 109962706092076) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222793) (lf 104463537258516) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512007) (lf 8707908152260916215888) (lf 13490512007) (lf 13490512007)) (lf 62129722499121)) (node (node (lf 42332338626571) (lf 950349691261059092) (lf 42332338626571) (lf 42332338626571)) (node (lf 8707655931444491223180) (lf 130853695766576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53331750412365) (lf 3522847)) (node (node (lf 10403094675) (lf 8707610875103090622472) (lf 10403094675) (lf 10403094675)) (node (lf 3422855189) (lf 8707664933691781955620) (lf 3422855189) (lf 3422855189)) (lf 1007709) (lf 3342701)) (node (node (lf 10551960965571011592206) (lf 6936768482219049484300) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685107373) (lf 7010609521500759752752) (lf 12685107373) (lf 12685107373)) (lf 7449927719) (lf 102264245534736))) (node (node (node (lf 13355786375) (lf 12214730806) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 828760197903564820) (lf 15772000427) (lf 15772000427)) (lf 114912455598217) (lf 16846315707)) (node (node (lf 43432789811215) (lf 1071972721602969648) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419495) (lf 15839199340) (lf 16040419495) (lf 16040419495)) (lf 62127843385361) (lf 3359031)) (node (node (lf 12282175639) (lf 1153024867827154952) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 8707908128071660404772) (lf 101717107859607) (lf 101717107859607)) (lf 1126020867216195738) (lf 3383707)) (node (node (lf 1400995) (lf 7674701295563557027852) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 8781695110963702595632) (lf 12953575583) (lf 12953575583)) (lf 128108541542568) (lf 7379409281792660979736))) (node (node (node (lf 110510650499207) (lf 1008911876090331200) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964941) (lf 130852890460196) (lf 59926403964941) (lf 59926403964941)) (lf 13893197963) (lf 17248821441)) (node (node (lf 7600770206283894702214) (lf 6051171642093026263048) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446957) (lf 127557308317776) (lf 62126769446957) (lf 62126769446957)) (lf 119311307415701) (lf 3227973)) (node (node (lf 119309428007049) (lf 90169349013516) (lf 119309428007049) (lf 119309428007049)) (node (lf 1531963) (lf 8781695105466144456742) (lf 1531963) (lf 1531963)) (lf 1585320401457315920) (lf 11544059948)) (node (node (lf 11342766215) (lf 103363622961166) (lf 11342766215) (lf 11342766215)) (node (lf 175926223028272) (lf 1044938479991849020) (lf 175926223028272) (lf 175926223028272)) (lf 15772246187) (lf 7084306415907579953182))))) (node (node (node (node (node (lf 90119) (lf 102265185058846) (lf 90119) (lf 90119)) (node (lf 15503515783) (lf 130851414065166) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744825) (lf 1071986466035187820) (lf 141300197744825) (lf 141300197744825)) (lf 62129722466349)) (node (node (lf 92919001325701) (lf 113262583201856) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477755949) (lf 12349390886) (lf 59927477755949) (lf 59927477755949)) (lf 59928820162573) (lf 3326211)) (node (node (lf 26939175854089) (lf 91268592222216) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446929) (lf 130857453863016) (lf 62126769446929) (lf 62126769446929)) (lf 974937) (lf 3490121)) (node (node (lf 972878684850651272) (lf 12349177868) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94902964506261946789871642) (lf 8707655929791062081578) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 140752589652184) (lf 102265521045562))) (node (node (node (lf 872488965) (lf 7600923341861002149928) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 1153035863346249742) (lf 128104447402149) (lf 128104447402149)) (node (lf 1459205866317692932) (lf 1153052359107919932) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16040911055)) (node (node (lf 2885804043) (lf 1736780) (lf 2885804043) (lf 2885804043)) (node (lf 97318390243469) (lf 129753781469226) (lf 97318390243469) (lf 97318390243469)) (lf 114912858267791) (lf 3457297)) (node (node (lf 97316510998665) (lf 6936714436824497684488) (lf 97316510998665) (lf 97316510998665)) (node (lf 102816619585683) (lf 8707628904894762926116) (lf 102816619585683) (lf 102816619585683)) (lf 1777753) (lf 3490145)) (node (node (lf 12684845197) (lf 8707601870102859120652) (lf 12684845197) (lf 12684845197)) (node (lf 4362575931) (lf 1153051258388316202) (lf 4362575931) (lf 4362575931)) (lf 8929278100447367282850) (lf 7379382255796850196496))) (node (node (node (lf 11074183301) (lf 14228488236) (lf 11074183301) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 6272631656766815633428) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 1153052360450097232) (lf 44535120437257) (lf 44535120437257)) (lf 16846315699)) (node (node (lf 9887797121270128132100) (lf 14161510460) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819243179) (lf 107764085456946) (lf 12819243179) (lf 12819243179)) (lf 62128917192783) (lf 3162407)) (node (node (lf 14295408787) (lf 828759097586614280) (lf 14295408787) (lf 14295408787)) (node (lf 499733) (lf 140749837729828) (lf 499733) (lf 499733)) (lf 104576584825608356753915930) (lf 3457393)) (node (node (lf 87421510402190) (lf 1153019370537369612) (lf 87421510402190) (lf 87421510402190)) (node (lf 35738356244511) (lf 8781496952580097933360) (lf 35738356244511) (lf 35738356244511)) (lf 16040911047) (lf 900799097828081680))) (node (node (node (lf 13356032135) (lf 1008908577555447866) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 91270471270436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 119311039013001) (lf 17249034479)) (node (node (lf 9731956875) (lf 1062977062656868435) (lf 9731956875) (lf 9731956875)) (node (lf 16040583335) (lf 114361826410556) (lf 16040583335) (lf 16040583335)) (lf 123709085524113) (lf 3506491)) (node (node (lf 12282159239) (lf 8781695088973470040072) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 6936741474914936373286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305045) (lf 10939924496)) (node (node (lf 95119098552453) (lf 1153035863212032012) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564859) (lf 846777896961278002) (lf 1564859) (lf 1564859)) (lf 1925227) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 927828389892030494) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 8781388847497343172622) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728433) (lf 7674728343549600366652) (lf 141300197728433) (lf 141300197728433)) (lf 130307833233580)) (node (node (lf 110511187435657) (lf 927851479636213832) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 127554489745446) (lf 59926403915789) (lf 59926403915789)) (lf 100344827885064449117683724) (lf 3178761)) (node (node (lf 44531361882121) (lf 12349145096) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460909) (lf 17181818990) (lf 12953460909) (lf 12953460909)) (lf 581655) (lf 3440975)) (node (node (lf 3959676955) (lf 114358605185036) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559987) (lf 8707664936990316838954) (lf 105016045559987) (lf 105016045559987)) (lf 1925349) (lf 13087801408))) (node (node (node (lf 1409392645) (lf 1008922876038610984) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 90169885884436) (lf 128104447402121) (lf 128104447402121)) (node (lf 954873085387358340) (lf 8781713133058793504830) (lf 954873085387358340) (lf 954873085387358340)) (lf 62129856946257)) (node (node (lf 13624254603) (lf 14228766798) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 12349472816) (lf 130304007577741) (lf 130304007577741)) (lf 1071971074416656582) (lf 3424537)) (node (node (lf 792713258540826760) (lf 8707601867903835865096) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1089973376620322978) (lf 6936768495413189017636) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 15101272277) (lf 3309923)) (node (node (lf 14832607373) (lf 1153012773467504652) (lf 14832607373) (lf 14832607373)) (node (lf 499771) (lf 8707664940288851722288) (lf 499771) (lf 499771)) (lf 15906676933) (lf 7084306408210998558736))) (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (node (lf 10994520700901422022666) (lf 1153011674492731412) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455614661) (lf 1153052362329145452) (lf 114912455614661) (lf 114912455614661)) (lf 2023607)) (node (node (lf 11610988683) (lf 950356289404665892) (lf 11610988683) (lf 11610988683)) (node (lf 11879637135) (lf 130853829984306) (lf 11879637135) (lf 11879637135)) (lf 62127843418185) (lf 3162411)) (node (node (lf 954846693886673028) (lf 846777894142705672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437260579116744491030) (lf 8707709969688055742500) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1810587) (lf 3187075)) (node (node (lf 855771350710796430) (lf 140749837533196) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691405471) (lf 8781505959779352690736) (lf 106115691405471) (lf 106115691405471)) (lf 1908841) (lf 9664299024))) (node (node (node (lf 13745036271621) (lf 927843785336537146) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055131661) (lf 12349374500) (lf 26941055131661) (lf 26941055131661)) (lf 8560226109437932765320) (lf 17248936127)) (node (node (lf 113810124972175) (lf 76974940848136) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176731369638) (lf 17181409340) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1008921229322158224) (lf 3440961)) (node (node (lf 1261056275853262856) (lf 78074720927756) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717107875993) (lf 846777896155971622) (lf 101717107875993) (lf 101717107875993)) (lf 778319) (lf 89620399128600)) (node (node (lf 8412490009117514285188) (lf 1153052355886694412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 8707709977384637136946) (lf 12819292319) (lf 12819292319)) (lf 16040960235) (lf 927825091357147160)))) (node (node (node (node (lf 1204359) (lf 113260301500446) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1153018271159943182) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231119024) (lf 8707800054874742849596) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906668716)) (node (node (lf 7379382255801213173892) (lf 927851481917931592) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 96768432144426) (lf 97318390292621) (lf 97318390292621)) (lf 61028331806735) (lf 3326217)) (node (node (lf 10035389090457605750792) (lf 127552476479496) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460881) (lf 7010510435711887654948) (lf 12953460881) (lf 12953460881)) (lf 1777815) (lf 3359067)) (node (node (lf 1532059) (lf 17181016076) (lf 1532059) (lf 1532059)) (node (lf 138001260109995) (lf 7231970447087142141994) (lf 138001260109995) (lf 138001260109995)) (lf 1925351) (lf 1597516))) (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 97866467393556) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 1153049061109858372) (lf 5302198343) (lf 5302198343)) (lf 62129856716849)) (node (node (lf 13624500363) (lf 15034122336) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884109) (lf 114361021104176) (lf 130304812884109) (lf 130304812884109)) (lf 1071970524325265550) (lf 3440927)) (node (node (lf 936845489248256136) (lf 6936723444023752441864) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4094058533) (lf 1153018272636338212) (lf 4094058533) (lf 4094058533)) (lf 15101272217) (lf 3342697)) (node (node (lf 120958896783500) (lf 8707628891700623392780) (lf 120958896783500) (lf 120958896783500)) (node (lf 499757) (lf 1044936280431722544) (lf 499757) (lf 499757)) (lf 1892455) (lf 6863008529720864587792))) (node (node (node (lf 9597689991) (lf 8265069186607118663734) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 1153014973027663892) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 114912455614601) (lf 2056435)) (node (node (lf 774698310208405636) (lf 1044951123838697520) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468623) (lf 13154844740) (lf 16040468623) (lf 16040468623)) (lf 62127843418129) (lf 3326251)) (node (node (lf 10268893331) (lf 7674692286165279014920) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091763) (lf 1153029267752779812) (lf 105015777091763) (lf 105015777091763)) (lf 2056395) (lf 3416479)) (node (node (lf 417827) (lf 8707709956493916209164) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 8781587024572645507120) (lf 12953575607) (lf 12953575607)) (lf 128108608430249) (lf 1008885488885170192))) (node (node (node (lf 79791760605864921497911300) (lf 12483166266) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 114360215797796) (lf 59926403964965) (lf 59926403964965)) (lf 5302231115) (lf 140754267521214)) (node (node (lf 10671480967) (lf 7231754255613330292744) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176328683662) (lf 17181425726) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1728707) (lf 3547567)) (node (node (lf 101715094462601) (lf 1152999579327774732) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897432) (lf 8560136018197622521894) (lf 105565532897432) (lf 105565532897432)) (lf 12986944728738600517712) (lf 837761900606865448)) (node (node (lf 10847144904496058220550) (lf 96766553096206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441187619047702576) (lf 1153051258925187122) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16846282987) (lf 14228324376)))) (node (node (node (node (lf 1335435) (lf 94569274638376) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 8560136005003482988558) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 8781695117560772362300) (lf 1630403) (lf 1630403)) (lf 1648379043718709350)) (node (node (lf 7379454317793767399556) (lf 13422690376) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739125925) (lf 104465013653546) (lf 130303739125925) (lf 130303739125925)) (lf 114912858300615) (lf 3293453)) (node (node (lf 114908697059469) (lf 6125057697579801018376) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751733905) (lf 6567806592340562624548) (lf 106114751733905) (lf 106114751733905)) (lf 2023623) (lf 3375457)) (node (node (lf 12550627475) (lf 828752500785184780) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1153024870108856362) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990891) (lf 15033720928))) (node (node (node (lf 13221568645) (lf 1008900880974053420) (lf 13221568645) (lf 13221568645)) (node (lf 128105521225897) (lf 107762072190996) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165191) (lf 8781695128555888640080) (lf 13893165191) (lf 13893165191)) (lf 62129454063665)) (node (node (lf 42334217707533) (lf 14161313828) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 17181311024) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 62127843434573) (lf 3178789)) (node (node (lf 12013707411) (lf 8781397851398063046664) (lf 12013707411) (lf 12013707411)) (node (lf 417829) (lf 1153019372147982372) (lf 417829) (lf 417829)) (lf 761883) (lf 3162479)) (node (node (lf 10551960982613777399830) (lf 8707655913298387664908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 7231970450385677025328) (lf 12953559213) (lf 12953559213)) (lf 16040927463) (lf 105562780467216))) (node (node (node (lf 10134610055) (lf 864793388137316410) (lf 10134610055) (lf 10134610055)) (node (lf 102815948431499) (lf 1153019371074240532) (lf 102815948431499) (lf 102815948431499)) (lf 128107668906181) (lf 16846250171)) (node (node (lf 43432789794827) (lf 1044951124778221630) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819193999) (lf 15973417070) (lf 12819193999) (lf 12819193999)) (lf 62128917192721) (lf 3424567)) (node (node (lf 10671546515) (lf 7674701293364533772296) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 8781695104366632828964) (lf 135802102669479) (lf 135802102669479)) (lf 1810525) (lf 1597475)) (node (node (lf 1466531) (lf 8560145011103226118156) (lf 1466531) (lf 1466531)) (node (lf 12819325111) (lf 1153049059767681072) (lf 12819325111) (lf 12819325111)) (lf 1049465172316979368) (lf 86871619387416))) (node (node (node (lf 92919001325703) (lf 105560633081920) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350181) (lf 17181212708) (lf 33538393350181) (lf 33538393350181)) (lf 1053955576127045770) (lf 17248813248)) (node (node (lf 1187857) (lf 7010402333927667777544) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 129756331606096) (lf 62125695672337) (lf 62125695672337)) (lf 990910679573217476) (lf 3293509)) (node (node (lf 828746454143238280) (lf 91268860657676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638710399027) (lf 1153051258119880742) (lf 34638710399027) (lf 34638710399027)) (lf 141302345474257) (lf 13087637548)) (node (node (lf 15503532199) (lf 104463134605326) (lf 15503532199) (lf 15503532199)) (node (lf 175926223011888) (lf 140750106329148) (lf 175926223011888) (lf 175926223011888)) (lf 1941613) (lf 92369580261406))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105563719991326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 17181032462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744817) (lf 140753327554668) (lf 141300197744817) (lf 141300197744817)) (lf 7315497005)) (node (node (lf 110511187370117) (lf 14228652096) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 103365233573926) (lf 59926672416781) (lf 59926672416781)) (lf 59928551661581) (lf 3350935)) (node (node (lf 44531361898505) (lf 93467615510536) (lf 44531361898505) (lf 44531361898505)) (node (lf 11216124835161333661736) (lf 17181769832) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 729111) (lf 3391821)) (node (node (lf 1269787) (lf 103363488743436) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 1153018273038991402) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 140752589652176) (lf 12483584058))) (node (node (node (lf 1409359877) (lf 954868685393625128) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222823) (lf 1153049057485979662) (lf 101716705222823) (lf 101716705222823)) (node (lf 117111478853765) (lf 8707908142365311565886) (lf 117111478853765) (lf 117111478853765)) (lf 1958119)) (node (node (lf 9597722763) (lf 123152819290188) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 130853293113386) (lf 130304007577765) (lf 130304007577765)) (lf 131405666967695) (lf 3490065)) (node (node (lf 114908697043081) (lf 7010501413119470108680) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213631667) (lf 1153014974101405732) (lf 133603213631667) (lf 133603213631667)) (lf 6510288969) (lf 3514795)) (node (node (lf 12684796045) (lf 8781388846397831544844) (lf 12684796045) (lf 12684796045)) (node (lf 35738222026797) (lf 1153052357899960362) (lf 35738222026797) (lf 35738222026797)) (lf 15906709733) (lf 83572547584016))) (node (node (node (lf 13221666949) (lf 1008900882047959084) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 6493992585651732906004) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 8781713156148537688168) (lf 57729259970569) (lf 57729259970569)) (lf 2023667)) (node (node (lf 9887797121270329483268) (lf 14161674320) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879669903) (lf 114361155321906) (lf 11879669903) (lf 11879669903)) (lf 53331750412305) (lf 3211559)) (node (node (lf 10268876933) (lf 6936768480020026228744) (lf 10268876933) (lf 10268876933)) (node (lf 303125) (lf 7010609514903689986084) (lf 303125) (lf 303125)) (lf 1810643) (lf 3482023)) (node (node (lf 104464276209814) (lf 846777894411141132) (lf 104464276209814) (lf 104464276209814)) (node (lf 35738356211743) (lf 1153024870511509552) (lf 35738356211743) (lf 35738356211743)) (lf 16040911015) (lf 927820693310636048))) (node (node (node (lf 7305658333200028598407) (lf 102262098198586) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 93469494558756) (lf 1417261) (lf 1417261)) (lf 128107132035209) (lf 17249034431)) (node (node (lf 87420906365063) (lf 1062977069569114216) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040386703) (lf 127555966140476) (lf 16040386703) (lf 16040386703)) (lf 123159329751240) (lf 3350935)) (node (node (lf 1253401) (lf 1153049057083326472) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8560054953404329705510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843421) (lf 13087408144)) (node (node (lf 125905692598437) (lf 1153049057351761932) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 1062950679075455026) (lf 12819325087) (lf 12819325087)) (lf 7449976939) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 86868935409694) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 1153011674090078222) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197695665) (lf 8560172059089269456956) (lf 141300197695665) (lf 141300197695665)) (lf 130307833233580)) (node (node (lf 110512261177481) (lf 1008916274136842312) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723149) (lf 129753513033766) (lf 59927477723149) (lf 59927477723149)) (lf 100344827939109294114947084) (lf 3211529)) (node (node (lf 44533509398541) (lf 103363220307976) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686289) (lf 6272640672762163413028) (lf 11879686289) (lf 11879686289)) (lf 974871) (lf 3457359)) (node (node (lf 1302683) (lf 127552744914956) (lf 1302683) (lf 1302683)) (node (lf 105016045559979) (lf 846777896424407082) (lf 105016045559979) (lf 105016045559979)) (lf 1990885) (lf 13423108168))) (node (node (node (lf 2483134469) (lf 14228455464) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222821) (lf 91269397528596) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026930679425286276) (lf 1153051259730493502) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129856946225)) (node (node (lf 10403045515) (lf 1008919573745631310) (lf 10403045515) (lf 10403045515)) (node (lf 103915460010125) (lf 103365904662576) (lf 103915460010125) (lf 103915460010125)) (lf 936862535504150670) (lf 3522841)) (node (node (lf 936828446616682632) (lf 8781388844198808289288) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089971177395601554) (lf 7231916400593078714404) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 14564368585) (lf 3178857)) (node (node (lf 103364428988556) (lf 6494019602851450667020) (lf 103364428988556) (lf 103364428988556)) (node (lf 4362575917) (lf 1153019372953288752) (lf 4362575917) (lf 4362575917)) (lf 15906676901) (lf 92368640737296))) (node (node (node (lf 1006706695) (lf 864791189114060854) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380184383522) (lf 6494019607249497178132) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 128106595147973) (lf 16577781943)) (node (node (lf 9731940485) (lf 950357388916310052) (lf 9731940485) (lf 9731940485)) (node (lf 16040468647) (lf 17181327410) (lf 16040468647) (lf 16040468647)) (lf 44535388905489) (lf 3195179)) (node (node (lf 2080579607) (lf 1044936277747367944) (lf 2080579607) (lf 2080579607)) (node (lf 11437512784544503578662) (lf 1153024869706203172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1728715) (lf 3219847)) (node (node (lf 303139) (lf 7231970430594467725324) (lf 303139) (lf 303139)) (node (lf 12953575611) (lf 1153029268558086192) (lf 12953575611) (lf 12953575611)) (lf 62129453998121) (lf 8265069165716397735952))) (node (node (node (lf 22541666230281) (lf 113262180548666) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416811) (lf 103365099356196) (lf 59926672416811) (lf 59926672416811)) (lf 8560262138234951729288) (lf 16846348527)) (node (node (lf 13892722831) (lf 6051162634893771505672) (lf 13892722831) (lf 13892722831)) (node (lf 1071953479747289230) (lf 114361960628286) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 123159329702032) (lf 3473729)) (node (node (lf 1261056275853246472) (lf 6051171644292049518604) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115288604825) (lf 140749837746214) (lf 106115288604825) (lf 106115288604825)) (lf 778271) (lf 13087473688)) (node (node (lf 1026913085091496068) (lf 90169483231246) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1564831) (lf 1153024870645727282) (lf 1564831) (lf 1564831)) (lf 16846266603) (lf 83570400526360)))) (node (node (node (node (lf 1335431) (lf 14228373534) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 140749837549582) (lf 26940786647049) (lf 26940786647049)) (node (lf 1597507) (lf 8781587031169715273788) (lf 1597507) (lf 1597507)) (lf 1957999)) (node (node (lf 7379454313395251101828) (lf 14228717640) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577771) (lf 97867943788586) (lf 130304007577771) (lf 130304007577771)) (lf 100949364644900102929465414) (lf 3178765)) (node (node (lf 10035389090457605734408) (lf 129751499767816) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751766697) (lf 8560036937906308562980) (lf 106114751766697) (lf 106114751766697)) (lf 1728711) (lf 3391835)) (node (node (lf 10671579283) (lf 6125057699778824273932) (lf 10671579283) (lf 10671579283)) (node (lf 7010609527555859234970) (lf 7674692304856976687146) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1990887) (lf 13826023502))) (node (node (node (lf 9463472261) (lf 102266124582956) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 12349243412) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 1153051260133146692) (lf 13893181639) (lf 13893181639)) (lf 62129722695761)) (node (node (lf 7453250302387237781643) (lf 1736816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 127555160834096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1712209) (lf 3473695)) (node (node (lf 936845489248239752) (lf 7010510420318724866056) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4094058517) (lf 828760198977306660) (lf 4094058517) (lf 4094058517)) (lf 14564270233) (lf 3178861)) (node (node (lf 990895282450497676) (lf 1153014972490792972) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115557187757) (lf 1062950678941237296) (lf 106115557187757) (lf 106115557187757)) (lf 7449944167) (lf 7379517363785671557136))) (node (node (node (lf 10134560903) (lf 14228570166) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 8707655917696434176020) (lf 12550774955) (lf 12550774955)) (lf 119311039013061) (lf 2056427)) (node (node (lf 1171471) (lf 1062946276331118640) (lf 1171471) (lf 1171471)) (node (lf 12819194023) (lf 13960151120) (lf 12819194023) (lf 12819194023)) (lf 62128917192777) (lf 3391789)) (node (node (lf 10671562903) (lf 8560136001704948105224) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957927) (lf 8781587017975575740452) (lf 101717107957927) (lf 101717107957927)) (lf 1663131) (lf 3473789)) (node (node (lf 1351843) (lf 8781496932788888633356) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 1153035865627951152) (lf 12953575583) (lf 12953575583)) (lf 128108474212521) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 109964048269376) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898317) (lf 127554355527716) (lf 33538124898317) (lf 33538124898317)) (lf 7181279307) (lf 140753999085758)) (node (node (lf 13892706439) (lf 1152998479547695112) (lf 13892706439) (lf 13892706439)) (node (lf 1450033) (lf 129755526299716) (lf 1450033) (lf 1450033)) (lf 1990867) (lf 3178821)) (node (node (lf 101715094446217) (lf 81373255860236) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040758936) (lf 8707709970787567370278) (lf 101717040758936) (lf 101717040758936)) (lf 1585320401457348696) (lf 13087604776)) (node (node (lf 88859811120682653817520134) (lf 97866064740366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028284) (lf 855787295641944124) (lf 175926223028284) (lf 175926223028284)) (lf 16040943819) (lf 123155503644696)))) (node (node (node (node (lf 1597579) (lf 100066832859176) (lf 1597579) (lf 1597579)) (node (lf 97318121824421) (lf 1153024868229808142) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663171) (lf 1153049060572987452) (lf 1663171) (lf 1663171)) (lf 13503521126143666995278)) (node (node (lf 1138699) (lf 1008919572671742028) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 107763548586026) (lf 103915460059277) (lf 103915460059277)) (lf 131405666967755) (lf 3162383)) (node (node (lf 97316511015049) (lf 6272631650169745866760) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 828755800930730020) (lf 864788446778294416) (lf 864788446778294416)) (lf 1630359) (lf 3408225)) (node (node (lf 12550627467) (lf 6936714439023520940044) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 8707718980185845383210) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1925315) (lf 15033983072))) (node (node (node (lf 10000375941) (lf 11543347244) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289417) (lf 127553281785876) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 1153049061915164752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13577312605488510795824)) (node (node (lf 9887652990688889487364) (lf 14161362986) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 12349489202) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 44535523155985) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 6936741458422261956616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417813) (lf 846777896021753892) (lf 417813) (lf 417813)) (lf 1007691) (lf 3342703)) (node (node (lf 10551960982613777399822) (lf 8781442889593360089100) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565801365676) (lf 7674692308155511570480) (lf 105565801365676) (lf 105565801365676)) (lf 16577798375) (lf 900799095412162576))) (node (node (node (lf 11208351879) (lf 7600923351756606799930) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 140749837598740) (lf 129205167038635) (lf 129205167038635)) (lf 119310502109321) (lf 892989)) (node (node (lf 43432789794823) (lf 1062965523287736382) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583339) (lf 2097336) (lf 16040583339) (lf 16040583339)) (lf 123709085573321) (lf 3359035)) (node (node (lf 12282159251) (lf 8560145008904202862600) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 1153049058962374692) (lf 135801968418983) (lf 135801968418983)) (lf 6510321741) (lf 734170311808974864)) (node (node (lf 1351717) (lf 8707718963693170966540) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 8781713125362212110384) (lf 105015911309471) (lf 105015911309471)) (lf 1049465172316979368) (lf 7084306412609045069848))) (node (node (node (lf 110511187370119) (lf 12885524544) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 93469628776486) (lf 26941055082509) (lf 26941055082509)) (lf 42336231399437) (lf 3187075)) (node (node (lf 9346855575561) (lf 1152999579059339272) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 130855843250256) (lf 35737416572945) (lf 35737416572945)) (lf 8117540287063797563540) (lf 3342661)) (node (node (lf 972861642219094152) (lf 93467883945996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399019) (lf 6567833617236861780010) (lf 34638710399019) (lf 34638710399019)) (lf 141302345441489) (lf 837769597188259894)) (node (node (lf 100616656707719) (lf 114358739402766) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691421881) (lf 140750643200068) (lf 106115691421881) (lf 106115691421881)) (lf 7315742797) (lf 94568603549726))))))
set_option maxRecDepth 524288 in
private def p20502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106c217443f883a10fa132c1db04c90cc60ee833086670774199432f83ba0cba195c1dd06550cb60ee832c989f07746274ccb83b6332a642c1db1909357606780c91ab7008c674815502fd35660a081b09aaf02e408b4d55831e0fb40b181cc9aa7180456d4d518872148a073c0e701920464011815d18e5353e0dd85410931353600a814c8ae714a42b5816d1a2e15ca345c68b0e510f8e075819b07c607226a5c5970bb535262b481b3036a052c0a280c90045351e21b8522967f0d1c59f45dd8b561772671c65919c515de2b585769a8b15bc0a781bc8e9705040b447038e961c0a6a1cd1702d11ab6356874b0dda0fda3d8c0730f61350627c85229a7f0fac33c4d3d8172123a69ccd3907f934c62b78d30889710d42254683800e1c6c34146bb8ade1aea69dc14f02d524f61058aac8e1301bc0b646f582fa05fc0ad83728d531bd435446ab92ca24bc107893c8a0f1aac0b7c75b0e1105a60b7850702d134e60b58d379a2a1bb2672c7290de60ff23a2c7470e8933762b78cdc99b70f140a783f719b63392669cce70dd50d8e1f0867d19a50d861b0852106c534d607481349a670f846694d31837a336c1fd4d2f98de06c2696c08300ee008a071c18f038a039c071812119d205fa648c4f3192134ae1ec84109a53159c686867b1a4f14542c24d25806e035236dc75b0db53416311864b8c8e192c2d24ceb9a1a0f6c29086728d630f1c3588d04991f13cc64746b18d620ea46754d23866a29b2379c6f50de533be0ab83ef18ad1c9639283a919dd1c3e3a3870e9a4301c40b643d3831e0f4a68fc4f70ab5347626c80711225346e05480229a33058c1f48c5699f303c40114c5b879a316a676c6e90de21d6c39386b10e4a33e40de46bb99da053c39481bd0dea1aea36ec74b0db9345e3908d158e961ab2689c5670a01337666e81bc99df33bc1fb47538eaa1d4c3304d118dd21bc43ad87270d621c940de853d0aed343e1f18c5a99b30f8c66c4d0b82a20f246854d0d87b6315a67accf50d61342e294856b031a06140de4d098cae19542d246b98d7233bc1fc4d078cb20f9c33c450189e61402682c15319c9340e0b18c5689fb13cc27e4d018e4e1c92667c5ed199d33fe09e832a830b06140b54cfd829e339204ec43b0a45026e04d8009013933ee32c83be99f3141c2bb4cf78c46189c2d24cf58eb61c721e9c3d302c6071a073c16101cd33ce2b381b299e30fdc3928cef8e4e1bc21efc3df02c6316a676c5290aed33ae3ad86e907ed1b860c686530ade054c19183c907121b843aa86b3037933a60a381430045339e3aa875299cb15bc1e2818d0379338e1f2867298d731ac3a94ce18e4e1ae266fc323157d33761fb8cdb8d621d6c3744cd982ae316a0f1c03503c5335e297856909fd1b1603a86c50e9a1a3266ac5cb0b92148a669c6590c9a19ca656c1d90b9632b2668c5a70bb5333e2d3860e999b076c055829f04c9332e2f980ab05420992659c1dd0c860d7c6598206999310341df4cc78bd6330a662c05d0a45330e0528250998305342b481b488d717042354cbf992a1af265ec1dd0c8a0cba37ec71b0df932ee36486bc997307742c7832e996f10ec01144258832109265ac1dd002a0cba659c015066532c60508101017d32be2978522995b0194103419d833e067401146998e9e1a62655c5ab03e1314636885c511291abe0eb8c508d1705b434586ae83df075c2d581ee995316bc653c1d703dd320603085228867106c21941e983ae010415781e88e7717a433fc1d30cfd07ae0eb81ea8e6f1a5c05f467f8146121c33f46cd83ae320233fc6090e6e19fc36682508d0f1a1c39d46c98e9a1b12340c1d7009216c40f745c58d021b22255c41d00c212ac2e2843e994b182c651c5ef0be2156a650c0a304da093264fc6c70d9f1d3c3674c9d83ae32720f8c1d703e1327602081f09937325434b4c99883601242d8842e83e707440f94c9783ae16ac0f54c958e9a1b32649cc6f036d1ce639c869d8e361a72648c52f191f15a42804c8d8d361bee3a486fa991708bc644c1d703d1321e0eb80490b6207b2360c7490d8132162fd80b504c93206195832d001a163c0f84c7f8aca14b42c14615856a1846308858d0c2922560e9805303e922363ad86b08f831f046408c7f099a12e43e847c1911a31fc3e284bd0f8122364468891097e2252446c4d509922232641c1dd032206541984c8189b6133c26188a098ff1f1c3e584c10f7d31f602885b903e931ee05a855a98f302cc2ad45e38bc6202a63bc53309ca160a073c0e718e5178e3fe85cf103517862f1858b0bc131d6279852d0a4524ae109820b125531ce0c781c498e30e7c62fc65d0cb61692239cc5f039a06660cc802288db11cc288846c8bef075c2d881f08beb17dc2fa855a98df06440c9802298db14dc0c14c6b8eaa1c7a634c47b0969319e539822f156531964bd822f13011c4629186630ab51a26344871098c7196433a43998cb2191419841858d621d6c355417d830a14540be4397873215641cb4c618b6e17ac30f4c5f82ba065c0e64c5d874a0fda62dc19b038d0d461e1832306a13166318862d1835315e0c781c698ab15ac26e85290af515ce2948572815302a4056855a98a716842c68c51808a07c2627c13d065d26860e781e291eb2684017802911e926864d080251251) (ReplayFast.packedGroup 6 0xe726ffc47b0045104e1ed84129bbf00fc02184fe9adb15a40a58d6c9bb701e46dfc0e9025936b60c781b49a9331bc6a441999bfa072c0e4816103313416325867699d70394074802298b715a462b8dfd031e14540b081c9036213fc0538043004506e60208dde835f06bc2a681b8947702e426a8dbe8f330bf455c47179a1219d63398d050ce90ffe294857681cf033c07343cf95562abc1c08a94879b145428f846e866f268465d81f4835706ac675833b066e29ba0d5ca3515820d04535415d86d206ac42b83cf02ba21c41d68323079a0f041ff8dda879b37f41958ac108162b3a0aec18f0f321e6c1dc8dc718b60f340ae81af0a9605841cd81c9073a0cbc45280b10b1e167401180d3108a184c1da860715d10f3e1b481ab10ae205c3708871077206546e3854b114a0f3c1e0839d04ae21141da86071b590f3e1e78a3b068a2b82370c3ad0dc1065e0cb8716975709a45d5415d82ba316a6fec15d18ad37ee0c781b29bf3174c6fbc0750d271a4c3994df5894e13aa24dc4bb08ea126a6f9c257072d37660a88dd89ad305846b44df181d607226f7c6010ca619825f5c32307920eb45f54ded832206ca6e3c195077206ca675ca39066a28b25f9c0d1058115162a287589387099417087c18cae19e22ebc6c10d3506ae1b488571b8e21c419181aa89db181c33041ab8ca60dbc0a081ab08c60eb43fa8817031a0f246858389116a1b8c33d8d150ace1fd42c2852502d506ae1b783db031e34340e4852102ba053401f804503560c5c1de82b7036a152c1708678835721141d6836f1a1a05740a68045007e00e4008800f06d2371c67f83110356270c5d5827f167106ae0c783db039203ac07c83111a1a148428a840b0356161467586770c4e0b9c68482450bae1f042768bf29bcf379c6f78ded17060a244d74def84d209fc13e89b29bdb09c413989ba9bcf379c596899b04ee2c6a6f3cde713320a0c5904deb84d20a0413e8b9a9bd309c413a8bc29bcf09b4135899e9a9b00246a64d458016006c0a64185829e06146a24de5808e10ca231c15302a21f72229c46308a6148a2e0c5c10b7e148a6f1c7f50a5222d26f0c707091d375e138827d170d37566ea83391bad377e2d782b303e1373639081511b9937760a8816a9bb72b842028aec9b8f0dbc1dc819506d20f3c32c8dc7073a313c09e8643029a19cc33c8039007e103c31482e1039204b43e98817115a036c6e54dd9829e200a6ebc34314d53756560833d14dd374e2b385849ba3095c1ce425f84be16926e7c03f0299373668a816a8d9f1b3c36c4dcb92da23e408589f49b9313742bc456b878e054c2b583f69b8f06546d84dc5884e052c66b46878d0e18223d8c81d00de1ec26e1cce70d651bfe0058094800f1bfc003447f88fe1c526e0c0b1004536fe300848e9b7b00f42194dbb883e156a6dcc3d90c5219da6dbc5af193917562ea85d70b4936d631482f29b670b542564db18cb20e6a6d7cc8d0845098e131839c8c4b036c0dd4573829e15ca310c6250c4216926d6c61115d136ae21f85229b2336440dd4da980c210fa680cd010aed369e0a48531191d369632c86789b470d0c5364da180fa05640bf4d9f8a7e123a6cec7591a0215e26cdc4750e293666290818081eb10d449540f181e203d40114d978b6210ca6cac15718e51c3e38787229b270dcc0c14d918a1a12626c7c3c9031a35926c6c1591ab5038e0ab80e28e331c6430e4d8b89e613fc0d880431aed3626021842e9b0f02e46ac470d9a2a1c326c2c195077d360e05380d49b03159c0da4d7f82c60fa40e34d7d86f60efa6bdc70f0d6d027602e809c9af30d0c5b04d77815203526bac64d07d619ca3a4c03901291c3635a870d0e9112a62fa84a908f935ce0a8816c9ae300f42164c778ace31da0afc16502bd35be2ac86789adb033c0dc4d6b824e34be2b38d2e9ad305740114d678c0218fa6a7c5290af5344628a8c7299db159c2c14cc988ea1262661c54109311c5e0ae813e8d071a0c38b4ca18b5210ba63ec1f906c92cfe59f816c8bef01242fb4b3f9a2a1c842bd492b88ea125a3adc047085d1d5601c803d09fd1d3e0b2874d80b6148a0afc15f00451d262b68d4e8ad715ac68847478ad633b239dc27b0e751cfe02085f68e7b0d1459f473583a2330a396c2ab19911cae108892a8e4f085463e41d383a632820dfc56f037d15ee2b5857a83eb07440fa425183a60942126c1d30499094e0e98252849f074c127425583a60952211c419084512662b684988af315ac2bc41c38ade070a0ddc56f037507062b781c0892f15b424b449b8ada126a2a2c7270a891a9e39386a68e0b1c9c38246918e921a4237cc74f0df11afe3a786be8d4b1d1c35246858eaa1a12383c7550e0d1b5e3aa86d68e2b1d6c38a46df8eb61b7a373c6e70e7d1c6e37387348dff1b9c37f46a18e361a82349c71b0d2516263a685888e331d3439e469f8e9a1a7a2c4c72b0b111c5e39685888a8b1c642a247158e2a1512342c7170a89001e342800683ef07440fb4d6582a606f62b781bc9ac714a42bac56b0ae935860c78d5f82ae071a67fc1dd19fd335e2798cd6996717246594cc783a6331a1ccc1dd073110ae20d842a8863106c218413f89f204fa0f6c1d703d9081e0ec82068a0713cc28144ff89e613fa23ec41f08f910b620d842c885f)) (q (ReplayFast.packedGroup 6 0x1bb41fd45818c9a34fa2b7c0cd02bd14262b7847501b612fc74481bb0a121a14359447b8c9a159c6a3843709be05940af858118de11ec2ad866509593bde21089389deb138c63f4ef384d22d3a362c72700a21b1266ec5630766181c1fb8cdd0ea71bac2a187529de319f43394eef875e0fd238ac47502de1c54284892a98db057c6364ddf987a377c6374eed99aa081a764c58b1d913bae20f847b19d13ba62c9859b0bb53b9e2c9859b03b2075c2ec82428c930d941b086490661092622d84590492365e0248d969dcb01c448d4ee38b1a16542ed4ee1808a329a76fc34316553b7623385e09db706441994ed9811e091a76bc13d0661344e2968d129dab06842ad4c6d887631b2769c1d703b60ada248c3bd0c2112362468539092119063208756994311646504ed184020d9a767c1950cb20e72766cddb00453b2e2f9860a9d9316543054ec79236382e7058abc9d8b197c6244ec381b61262760c05501253016153861098032edc600863318093afe14a8eac9d7b010c2194ebb829e189275cc2ad0c213ade2ad865704c93ad62c7859d0c153ace33d8e0e9d6312ec7064eaf8b5e07c2756c0ab01a93aae2048ade8f8b15a464887c49d532e745c3827d164d3a9e21e84b49d4b15a42ad4ea384ae0bb2750c0b105e53a7e07b80229c5b0ef47164b5d877a2d7274ec1db05713a6e30380bd091d3a660ab8d0c910712ec4414139831e315c0e480a702713a5e2d68de49d2b0e5c1ab82ec896318a433c8555096212d421b84ee8f8338a43e0860a9d2719941794e918ab617d47484c7b8cb231ec1ce4e918c5211f23e2cc990a05132e26587c49d1f34ec68b83fe9d1b065406883bb03693a2e17d83fa99a7334c1fc4e8988ea036c0dd8d7b09313a1e18082fb10393a161d28cda9d070ebc17c83fc9b3f06341e28d308a7714ec6cf4dd1828a052c0114ad395a62b441bf8a989b9f076c69780ab004530260d98dcf03692fc65998de9170923ae1f2865917d9239e46c88e70c6623aa5f6c195077637425cfc193019a06d25c6cb8d173e2fc41c08c08971b2fb45cd837d17192fb61c1837f17d93a06132858d03e139fe2798d449cfb164c2cd85d91c11363628a8d8c9ce703a41008e729cf72ffc6038487139904fe0aa813e9b33144c6cc4e798b32081a73bc54b0ab206c273ac19308f602da739c43b00cd39c602a8037012d338e33e8ce29cdf14dc0bf818101220dca3e7c4d509a212f43e74e6d82b6022c1b6818298fb0fac326815b06da31f2634c0f318d11ed61e283c70f6939ae130825701a935ae29a85670b06020c03b8d6a9cd305246474d278392072c2a68d269ccf1934323832e9ccb14cc26f85829cc703bc31484b282c3138c2c185110a2a12bc2ab81c48273058409c80229bb70c4c6ed4def8ac637ba4e1c0b1138516660ec85989bd309a46f44d678ace359a6ffc5bd19a12cee01d8b3a83c7073c0f143878a5a0e1a6f8c6b9037d32be25984b1087a37fa320c7450c8131b62798cae8953156c05984a8987b106c7034c3b875237ba5f9cad307e62ab25bdc18f1be12d7618d8bf29633068c0d08e12962f106c588c79b12cb15a458849398a5a159427e46ab92721aac10a821b1631252661d8bd10c5e30f20f6c23103d924e64b28b7b041a2d72395c92112921cac58b821712710f361e68c6c9cc3077c709828b1c31397e72d8b9105022e0272dc26904ea2eda5d5cbab16712da627a841d1663193472d4b118a622c424dcc9b9139609bc4d8494992422524598820d16d139761198e529cb7056c2914a35946a0cf45164d6789c6161a27fc4d51acd0e1e2b284fe870b0e1c2a1838485fb0bf472cc6030c7d0d3e2b3834e9caf16b42194e5583ba076c1cf472783a21c9a70ac0411c29394e2d58e51808207b2725c5ab047200ec0f6422d845a392a723c25b04b2166472382069c9f170c66845998b3208140114e4d80b201541774e4b8b86392602c82068d9f17a412843098d9e0c222ebc5d7017d391e00c85a49c73014471c4e45814a0942721c05103ed37d608e8df49c8317ac1284e3f8c6638f62db85d29c77014c71cc5bb03e938de0298e358b7207d2719c5d3197f1c6c365450f997e09421a7c5350b090d361a7850f0699251610c821b128903060188423191a0302718c02f134138be22d8c989c5b03440d74e2b862a1042714c5ed0c1504ee09d80af004515ee293857a9c4f26ec596828d1785389601e85a908c210ba711c5f30b5e0a743074e2196122aec31c8b049c3f0a747084b11829213fa499c4410bb1248649082190426087448e49219242086c107893292432c444904e1d922a2a341068a76813300e404c4e1b932a0a2453e4e139c36384c4d98275133d384e13d8e129c3727545a682731735386670c827705122c9270cc9b504e2269270bc0170032192a70ac5af03d91aa635487289c270a345904bad808232225bfc15d06ed2c4610a8b10967708c46444b29975e2cf41408bf4963b2c745948bad04d22cea594c26f04ea2ca258ecb8d16fe0a0458e4a5b94b60d1c59b4e118b5e07aa707c5650a5a1612706c55f0ae9382e0828a069ae7345c6b94007800e1092704c1d903ae0912703c56909f937866f0871e9b8f15a46e34e058c52318a701c195036933e66fe8c5b18ae063c0e4814b02c233e2700c54b0a9a) (q (ReplayFast.packedGroup 6 0x33cc0f4833b16620d1c466433b83d2050473783730a3605540df832b07320eec6bb407f8a6a3e746768115010e01fc22a834f0cf6154c0c9819503223c945988373065606fe0a08a5b0676292208acced022a048431389f4822b3e740a08e71035e0e8c2b381b1031e061c73b8ced069e3b7403484b70cf62adc2f1862713ea01540578097094e160401d8a69022a19e41b98d98822b27d41e082e31be206fc54086b7041e1a9408a87ac8c4f3e740a085671ce206c40c881950c4e2ab47be8de9867e2aaa313c34f1f3a05047388e7719da3a442b381b10aa614d433c8aad02ea18a43138de89d23035c7bf4e7199da0d3c29a8037024e39c404b815900b601644608e910a453e765198f9b82ee2ab27bfc66b0c9a19a47bf4f9991821c42057c0af031e03ea7cbc27b163537a66f485229eff19e417985c91c913a46335866905e537a622a805b087d364e2b38159184234ba68dc1d903b60bba62cc1fb00b2364a610c1551a3517d63328e90893f17d424f847c982b05dc048807d1dce3bac2744b4d969a3164609862b18292d3660b8c1d0c6e3082590cb211bd637a45c14b21965a2d341378b209c8708cc64b4cbb8052390c65d89a096770a8c59d4e31851a38c2421c6070c02210a706c03f02713596268857898d731ac7064c5d9a1e0f9c32c851b0a42072425486788de3158429486f118b933b629a8cec87d30fa47bf46b98d723592628ccd318752fce5f98ad087970f2c132473598a21cd27cacad1068a28da722c5e91c893e4e24084450845183e133860e9f1b14541ad8f8c9f233e3c570837d07062a6a7b4cf69194d3e3e1be838115393e36656820700c6148a7c5c0130016025a7c4caaf04162a1a70cc1031301384e70c8e129edb20747b68e611c333864147827913313e1e76080551ac203ea350c0a5198e038435086d29f0b1b2c36a8f8383ea00141284d218a5634827c0ca3719fe2afa7bfc16301f2072a0b0c4e302c11ebe18287ae9efb0d541954f7b94be0cec5f44f79803a003c06a4c4d8c6618e46264f77828e050c67543b787960eda7bac681194e16ac2374de188ea12ec3008de10af11aa635481128a9b153453641f3849a327c0f94f73803e00740098d489ee332a415e8c889e4b075c7928ca69edf3dbc5ee863117ad3dbe31a8633187d070e0c681530792070a7b6ce13057e20726cdc72708461be4363499f9b36267a6a8c6591aa13a8675082649ea305f40c181470a3605647a848c7918e156a7b5c03b03dd389e01680be9b5708647184a49867e29220e4c18f0391366e6cd8dab04fa09fc4ea4dab9b3626f41448e269b370a2c14682811375267e6cd899f13360a3c713499f850a267a6cdcb33134a0a0c5a6454d955a086456c44af99aa36aa1dbc30d076e10420e2c56d0abe366a0b0c0ed02c215242a684af0a3e07127b4c00d00120cbc2cb82069ecf00340058391053209942ce83309ecb0094243844708453d8e56f8aad081a2b4262ec3c318b91d2e3a581b099cb0c146728dc89e4734247914f618ac215e25bfcb7f06e939c608c8e709c8f07647234d8b8ad2362a6a4cd6d1a9130ee2b18c3a8cc3158429487211a2a1c7c6738661068a34ea25cc4b90e513d7e26381c08ad7149c2b54da587ca36927aec2bd19520ada747c3b51d1d267e143899e9eb70084008814c8d5f16ac357482b8f5e01c44154f598a5215aa747c6030cc1330e2948e8e838305bc44680db038206fc2868cc29eaf053c0e04f558a523c7a7a9c1411921398e2708e629e1f01047874dbb8c0e123a27ac4f51b753d46637855a9e1b06547864d918ac23c7c2a1cc6b0cc114fe0b7888d0a8614fc6c84b3f89b201c459f4f4f9832197c6214e9f81e63a7a7a6c51d00cd3d2e2e984230df21cc2310c6210969347e2d28c5f1a3d34d61898d349e93155c0d84d1b8a36056468d4f47861e1262441c4d111053d161c08aa29cab065472a4f4384ea2a6a685c1411a1507fe0ff80669e830a3455c4d018dce1b2a378cd010de13cfe0228c889e7b246c53e820d15251266096813701ae12dc24c4f3b85aa160279cc63515ad3cde0b28f1c9cc710dc7314e7380f605947394f3583ba076c1cb4f3385e2017c1034f318b5a13f2797c30f02593cb610d8a7c8d770f2435d4f2b8aae06d2794c5fd137209ec1438b809e4f10242068ade998b018466246bb8ac21aea747c5611d1d34c61e381531a613c962c880229de319341f58ef089731bcc1fc41bd8d7206f207ac4b901e93c8e67b858086cb07e432683eb06c93c8611a81e89b8b090457d4c6d9b8a31b46e84f1f8ac215da78ec64d1da1396630b82fb1cb114ee314858089db181c05e853b09d912262b186610a7e122278dc57106c51a2634486f09e330fc41b14cc98976332278bc319048a04b416c82ba9e2b23ac18f4ef9886a3be2789cc6f19e53c461f286789e030eec0d94d519e02156a50ac9c1129603fc50a464f8c9e354277cc0db08ea3be2787c29b1d593c361dd81b69e1719341f08da49e1316b42154f0787ba2fb2276c563076613b2782c5c50d353c0e0c683c5074a37c269ec2b9056e17f469e4ef9838235ec77c4f018cb231ec77fc39d0bf717ec23e4efd860a0ff277dc3e507413be625f84989d13159c7464cb7883a32da6a3c2fb075e0ff269fc23d06f11ace34c868e8d0b) (ReplayFast.packedGroup 6 0x14d41a7867b01a2012c63e864d16d20fac071812d1eee1bd2071c15b0ace3a340688ced09c631dc29a8083024201dc6b5807d028605dc674864904b212bc2a780b68097034400e83010a6a0d3c33d8ced0096022c041812100ee1ddc03e8d2f02e233a412c80b70a9e033e77682ef0cda0baa025c0d10a6a04b407480e500961bd43bb8ce8809714d46d3804b0f36356a025c0d118ee00440a381e5009610ac784813a818b206c09680d7115621d4459889d10b6070c23a84351af61262056c18f1ac2038c33384f48153007417d85351cd222da042c147019e06c203ec1930322008c0ac8d2d19d605fc0d0812c80cb019403e407f8cca0bb203ec7af1065019618082ff0fb1007600e8ced1b4e1e6c042807d00ca02a403f80ad08fa168467440a9814e047414f407f80ca007404281a11b4e0d3c2b381e70f36199c33282f11a3602ac674406580fa007404281a10286051c29a8da70f360d3c2b38ced02b201fc05488c10e22156c00f80651d2502a60308f9880ff0564009854f093e17ec00f82f100be0bb203ec01d010a068429a834f0cf601fc2b38ced0152056403e843d03060db446087110942316403340a98a6a00746d38ced09c6137c04281a70342050c0a3879b069e19ec443807f0ace02a473e8ce91dd6029c05580c502e618a417888c1003d03167a8866717e502a60d38177182a3b9c5f98ce90cda199c05384b50a2e02a2042c535003a369c3cd834f0cf601fc2b38ced018a05fc0c080850122022c11a82410356360c2748d710c2203547bc85b3032602b40d98cfb0152145c27b8620853f33bc07d41ab8a6a03140c0807f02fe08a4120808b012202146d0801d1b4e1e6c1a788b70ace33b427481ab0942129c252829f0aa606442918dcf0cd60bb214fc1b30e22185446a88db0c562362124c1951e0106ae062807f0a6a05fc048808b19da0d3c00e84e91b4e060411480851b421e6c6da866d05de346c14f8f12818b00746d3879b069e19ec2b380c50ab2195c33386590cca06cc6668249077e05d406680d31b1a076417640c582aa056c290851b00fe00746d3879b069e19ec2b38ced018a034c0d581b3022a3c441df41ab808206540d2832b035503160aa85351b42159c6e78c210b26075c2d080c51dce05d473e40c58a36159c0548ced18ee137c06a860b018a069415c4249803a01fc1a7867b0a6a069c0be8da10302021404881551dce364c01180cd19f5007e336866b0cce148c054855b093a11f42fd85a10046019403082ee803b007c7cd801c83cf23042ad401f869e01fc00e8da7010a01f433d8567036206bc0ca8191077e1e6c6978dcf0b26075c2d0860b057500766d3807f19da0d3c33d853519de007400f84e31cda221c40b88a5076222b444b885708ea10d41e384990d120fd209dc5a91e2d007e00f858913e9007e676801d09d2007c12485a90b5603dc03f8535069e007467684e9094e1e6c46084a5094239f42b3804b028e04ec0f387108097012c697424980fe14d400e8ced09d2129c3cd88c1094a39f421585d90b8205640f3817d1a5e08dc02541e782b231a4674401f803a33b427484a700fe14d455d88b70f36129473e8567156e18ac55c86111e12007c0f282b1035e06d407b813a803f091402f8c6919d2012c6ad401d99de33b463b84df0b1227d400e8019003e03ea00ec07f19de31dc67684df0b1227d4460856703ce056407d80af067600740d886570caa05cc2ea82490799079e29a807f18ee230467684df19de0d3c33d856702fe051c0a1858913ea12ac2aa85590cc619641cc81b50e22114c1df84391c1234240f38aab067a29a22c4c1cf0fa512ae460833b0026005c04e843b03f6191c33586691cce0bb42fd8711032a068c2558e170baa3a840f382448957163412d81f11ba90cee07d80af18f1073e4c080ff1211045633280a9093e156a043cbc9179a18ac5e5407f869e19ec03f8086818b146c27a8c210152156c2d0847c810f0dcc556407f869e19ec29a807f0dea051c0438c890286075c08a8f75196e033404f826719521a040f78ab7130224245598ab9004a121c7b28c8d018904561a7867b0a6a01fc37a8147010e32240ad81430ace33b40e78b9f1e4a0cec06884e9087a045219dcca70b1e06d464183eb1e39073e1a7867b0a6a01fc37a8147010e329c2c5815b029233b40d381a31afe0cec46081cf166110fe22380c0867701fc676853509c604b46d48114810f14d4043811591822cc2043c535069e19ec03f86f50292021c08a81a7034635fc5b4815b028e33b40e784e3025a0184255843f1e16166c76483bf1ab602c415d41cf8a2e19343e98981121203fc4fa80610956129407d84af01620fac1764115955e0d0c53440878a6a0d3c33d807f0dea051c2b38ced18ee021c08a81a111822da4326815b1662193c229844d0876073c00e8b9f015218442d98d08839f356c06a859303b6329415c411596d219340ad88c1036a2cc422981930876356c2c981d903b6168439582b70c163db2043c53500fe0d3c33d86f5029231dc0d388c1166210ec676844d02b6193422981a31afe137c2b387d313022adc5598a69121210640e7821b01fe27d407d80b101662a542ad82730cca078c55d86bd0b6e17ac2c4407f869e19ec29a856719da3e740a0811518ee1154043807f0362)))) (q (q (ReplayFast.packedGroup 6 0x12e534806906da08f420481a70096117437a436d881234fa12ac62115661cfc4c0423f804e09ec137845304ce0db4250823f0c2a095431089810bb22ada310c22f1c8607a44c74255805617a4534897b14ee102411e862114ea3e4c37b8c95063e046c4f780a51afa0952310c129063d185625584a115b2009c13d85fd04ce1754721829e8bab099c2ec423f89420db4013827b04de099c11f85d5121223b472e89148bab099c7258b3b156d08fe229890308a6128453b8267004e0db41378a6904f625ec11f86148ba31744534897b1206102411d8125063d12861b6802704f609bc22982670942110422384430baa035606a85d18ba207a4644803b11d91746117823512110356534897b1206174411d80371f1603522eac4ab0942111c1b6802704de2ab459d890c8ba30494094891289430db4013827b04de114c25085d114d207a44c045d189420db42ea81e9004e0db425085d504f6099c6448b3b008a23b44bb85e30dee1bf436487330e4e25f416789930c5616dc2e845d586da009c13d845312f6188453285e9059e29ec31585b70c4e175421246278e321bda310c4530c42240c1fcc21507f11886229802704f625ec250836d04ce1856536812509ed1756019866289430db4013827b08a6128401580330cce185413782310ba91856137861512111286013826f08a612842dc864f094216e43138453094216e42db86468943009c13784530c42193c310862708a6128431089ef0c930b3453244a184121284013826f08a6225432487310df21092333c97b0cc7069c51646498412174c31586490c9f29a4540822115591926313864794ca0b3c53d4627845e087c54244a18d8e1284365462184120fe4013826f08a6175430a8231047612aa30aca69046a2ab22eac903121208bc486436d804e09bc13c84530bfa127c557836d041208c4119821f121e2b9c54383f98b72111c0158d9b0e4e1814719436d8bfa114c30a849e86c301040fbc2671911009e22985fd04ce299c54c802706c22a6c020828519162a52013ca990baa2a7c1b6845314ce17f413381f7046a08bc48382eb004e0fe414f41f7888232240f5800d008a00ec2c785ab1462241c55185e30dee1b240fb461584ce2eb41b045e3806610922eac45314ce16ce13385f686db114c53385d506da17542298a6704ce16cc7218aa28b67114c53382671e7e16cc483845314ce099c6438a9f14622eb44bf8f650dee1b24644800d03d6163c54c81f7867e2a5c197834906ae29fc02885b9042a07da2eac45314ce17f413382eb053e010464485fd05d60a7c54a82851536069c2298a670b66241c518802719322a7a013c45314ce2a5401386fd0e66175454c45d98b5632722eac209044208dc53f8aa30b72111c31c85d2804f009c133845314ce17f4175829f008210942238cab154516ce2298a670b1208d454c458984ce00ec644457780ae05d4049453585a23e1a27bc409063d114e13a828d08a512be2208d88895729b413a8a9889431be438d84230c0a174a1b0c361130e25fc13c8990893f299c53c827914dd127624e828b1e851276552827115d111f611d817706f1114e4bf8343068e2a6c1fcc1a7146107b601d81ec87eb1a341ccc6c90e4d0e26551827715cd0db61178a9886c30d84552827715d10d86147827b15350cee651861285ff110404a42f184ce1842175c2eb050e09ec54a42eb954a09b455c429f93022644137897e83cf1d2404a80370361070e6b48522835718bc31c88e8830734dc0b4417d9a2a1a120b9ceb30cf62dfc20a417198b638346d6413b83ba07641b040e5833619641f3839c81c716ec2f58f82819f25ac62584471871031601588f4815b169c30540a987de03e433c85550ab212d428f81cc80ef350c2bb406587520ecc41b401f8bd238c4051850e803b369c45b807719b2205c00e834f0cf6019478a81951b4e007c1d888a50c0202a41dd861107ca31f457983c710ad02a62b381b51d722ba203bcda700ee007c6d38871074a22dc00e82f7078a0fe43758ce718762292045c5b90bd21cd2042c1dd03b60e82041c1531b3d01f627b833080ef33bc40b40658a6a0d3c33d8da719da12dc00e801f025631dc27181231b2a0194452815b0a420bdc45b8817115a225c42b83c707620fd437486eb02de339c07a8c3b0c2e369443840659cd205fc0c18147116e229444b860105ee205c45683b100ca1c2c389816f19ce1bcc3a08c3b07ea18fc43883c70c2e3c2c42b406581ea185c1878313191221141b985e1105e3c2c0f085cf077e2d2a025c5e1047a08fc0be401d803a007e1a7867b1b4e221a00ec0a9003e164c0eb81db0b420074305877b01a20aea00ec01f003a012c1828764803f33bc00e801f00960c1405480650f660c143d583b111d631f43dd87b50f72194c0c6832307121b7c3a88c3b0f99012e0548cef1096007403288eb18fa21d440d86e110b5007e054834f0cf614d42b38ced18ee138c056801f10960344746804b0f4601dc67681210106022c068834f0a6a35ac03e817119d2096405b854f019e19341f580e2809704b406280e901ca31f437a8b6919d1007e29a8567069e19ec00e80a919da012c3be8e871cda022c0428009002a05640748ddb18b201f40338517022a007c17940859aba04b40728d5b19d202146c281ae8097) (ReplayFast.packedGroup 6 0x293e5278b2a9333009c5288999157129460138aa4933309a453c468993321a2453c827f132126665348f4113011d063a08998936f00ec1118c888e93294419f8b888e8f1d243a349af84d209fc4db499b953e2cd24ccc99913360a347cb499b933609d44d74ae19cbe2c7c1378b42949729141378a4a95873dec5a24a9f970e09cc4e04a9793522cd41368b2694bf0a1c5a14a5794be0d1c5a24a5384ea295a527ce5b170129165298a4f0502291253fcb0315ee110c57e46238c46296e2d7860a949306541ce4a319206083c48241bf89ba06fa354c4dd0d5231524e1c9cb138627965688339157d27561cb8cbd0739272e6d18ad093873e54447c0451dae163c65344f189e23e44447837f152d161e2b3858693732ed410b8b409363158461d84d11b39269647188d8874319641d049998e822ccc5c282731379262e3168635157125de7c082eb867a29b214fc2eb053d24d6323827b051a2c7a47ccb2b067a2ea247ac18d078a0fda3adc9390eb6344a474c40b15791c4e1f3871291c7238c084811111f1238e484810713e9236655a891302162632466c4a709d1225610d89a08d8b085401286c49123009c4c88aa504e629e238bc5ab0466176a32bc0110e2d195632a865719ee3412447cf9115811f4660587d117dd20ce0ec81db05d91f461c18b9c8f5b13446358dee8aeb1eb449a45438a8615d235dc18d0d750d961b483648f6b16a427e47ad8f5a2dd23d7c04503dd1eb610d8b1280fb13e403e46418c02190461d47a386462f923cbc2131c6d1b9e1098f051c6d1b562f58e410c6616dc36a86e70c391e5611b81ee8137110404d470d888e1c323c4c04f020a01d23c1c5bb1c76340430f477784d627523aec75d0eee26bc13c89ba8eef0a3c13d8b828ebb26f45c2827717851d2679489b904da2e423a3cf29176d1d063a0827f050e09b459247418e82269413489b48e8309bc14089988e7f136426e88908e6b13cc75247338e66135426887c28e671efc26e888e8e331c644f18c33090a30da38cc7191886120c4f547198902121c4f247158bd6028c71c8c9f04a11c4e0cd8db08e2314847c6470d8056366a384c52b167d1bde13f8daa8dbf09bc72242ab85561842025c3550095031603480c48d9f0fac79b46cb854a39722fdc2b31c2902d605a85fa88f714cc23d456d8ada1c52363c3dd1d291ade0cf8c7a8d4701e469a469f8ad210ca344c281050e25ea342c33d14991a0e25d87d08b3f07ac644858d0016099227bc3bd07ae167c27b46679c42168e2d1862f0c662c0a2d1cab90c562ada2cfcc570a42270a0e3c69f0d2d04e60c7804503ae37f40e38d5f0a2a05346608c3d027116465868b010c5a2c2a2bdc58f1a95157668785211a0d02a631480a8889714cc6e94417804e2ae20dfccf51ec103762e7844a80232c5c00840218cfa2bd2008c79701ba1e2420b81bf0f22106c0088cd70f35004620d80110042186c0a641bf8cce1e7c3ca80110b221e6c2b48e8d03e21df40ca84bb0abe1dbc29484751d621c7438f872102de1c1c68a80f50c2e06fc1dc81b5017236ea0dfc5a30ede14a40108f0b0f060cbc1ba81bf1bb9105e3338b170f2e03743c4879f0ece1dbc0ca84c70cb213d42ae8d630f2a1c7c23a87071d3623ac3be40dd8cce1e7c3ae87970836105c2cf85910f461e54305857b01ba2c443b740dd8ac20ffc0a780dd0e3915ee2bd87731a1a145461e879a8c3714bc703457b8af6186c3cd457b8f1a199c3d187970f3e1e44262857b0e3e339c61d87948a8b194c2b684750a89199e30c879a8c3714bc61e46198a5a30f2278cae11f1e2b0a0e2c18d1d75037e52d833d14910376300888d0ac2194c262856d031a06ec06e80df038a1c546f084f111c6186430d80310d05198e7308e128a13053c284464f99361b3a1fbc74707ed127e11c8f6a893b127424f46498aa2148a323c99d136209d44e546278dce1b521c4c389131d188608088ec8c2b241c4858381121d05f60a880710a5605f40b645d187de2dea076c0ed18e515162a28dee8987007441d884b098617422ecc2d505a607222e8cc770f6631dc41f8839060a18443008ab9063e08242e8834903f22a3c56d823d045e08ec5818a79122e16e465d45d186ea2b6a261c4c3107513de1eb81c8898714cc33d8dd28957036c2618435029e1c34690445387a210521cccabf1a462b4218ec31d1db10e36532821915190db610b8a64866b13e427985531811095619a8aaa847f14a40a88708844f33846c740d580e620ea025c38d0659009e02580270955012e013823f0b662b52013c23f004e09ec137827908a617f4133804b093e2b8c557822f190d012e02580d51316319464340d5993a07a42d88c668097012c45e8a6912f629cc021836d04aa29d40d681a5034e035427b8209044e29942dc87270d961c6c1cc84410ba618ac53e811514f50e662168d1309dd035653a890308b6035212ac36d04aa0e6448144a18a460d747764399847613da12ac637089209544f784a1059a29941cc82d514f50e662db85d307321cba250c2150c91095603480d7014a013c083825486db03f4092811b0252240c4f78a75014a013c31b825584aa29ec24a8c6106da038212ac90313de112412a82cf14c909562dc82150ba632fc44a404b8ba209544bd8a77009629ca1b6c6e70d45)) (q (ReplayFast.packedGroup 6 0x1f9c52987f08a1b260c27683bb0fc618442b3850d0b0614cc62c85388a1b260c27683bb0fc6184425b853889db0e8c2768c7d0a1a0c141fe86eb19ce14fc6408def100914fe67387071d0a21c464086011dee1222276c56707460eec30884ed0f6614e425b8c7f0fa514e61f886031a8e2b6c37783750e8a396478544ed860a0ff4276850d896e135463f88a489db1bac67387070a1a1ffc27688108a1b1bb468a86eb19ce1c1c0a78d21098613b428688931cca228a286c0db09921ba43758539111a14fc673850d1912189229cc0db0dd21bac0b7853f19ce14e47614983803a260c2b38c5d07e2063c6bf8375031e35fc42d8c79064621d263ccf810282322a4c1c98310960eec5dbcbb70ff1260e4c183f104ce0efc0ca88ab0c0e33ec13386110ace232c2ad88b71dea2e146338c7893070fc413383bf0c2222dc6458b8511561f640d380bd1305322e68988b68a7314e47474c898a7a3a3a075c0d101d63cba0e0c4c90381320e1f283a0990321a466d881098fb1eec66d87aa976f2edc40d4c7b84ce0efa08bcd87022d2d0e5a1837898bb063c62e4c79816a2242639c14f0e1d31ae4848ab3088e2ada633c1a71a2531962b188a498c3159c62b85150b05316e2b38d110b0531663f584cf0fe1255648b8903051a23b22efc0a30d25111622085de86bb11144aa435b86b60d72628c6830fa9306e06886108f9718a400881db0f9525566098955088e303250dcc1b1436314262ac03b194d306e60d897098a3284c0818bbe983726ec08489d08dff004c37f4a1b821e040450d4b9981563492199c333128e26ec0868bbe965b3e24537462789a6208a30fc6270c3d1be637c8b2d128e086c5e0495792ae243a5bbc5e70b752dd62908f4c96cb01c448740c7818e2aba5a5c44109dd255e4c380ff13f51d3602b874c92a7014444a473389b61cca222c445181e11244a94445888611144ab49599696306a49fc92512b209d449f457596ca15d2421c84316ed2d2e5a5827517312d965b2820f042a24925b2cb4b12ae08345ba4783841a1e0a421cb1304ea2d923e5c2df0ca91cbe42188a4887f028407f843e86670ccc3e543959ad231ca0e6cd6903990cce088810b13a1031e39789fa81870e5432283328007030c00180c691e302c402ec0fb00ba320244ac02500e91f2e4788731821e244a0a6c1910299017602e80fa81c73254071472f820a243a232c059006e049c23246f98df2249410e8b4a8df3086410b89568ba71104274442f888210ba250c447094107d600081f4884716e42e9872f0e621b2437c81f50002108a26bc267199d119e23384d68d0f17a43438f84813305dc04c46938052175c44a457788b23262250c02b0f121a4c71f435d86ba148a232c577012e115423284a08997132c39fc4d30e7d1a0e34187ca984316e42e9871b1f0930563158e3c97e32f34359878883db16bc15381ec818302840604be99b5e031a060c1030181143e28781e28bbb099c75744d78b7a08e42ee44cb89ae13442654be58a923caa3dfc177035d03062218483018110fe243843e89af1f2c26b87be979b028407f80be979700dc7604bc981d60fbc693431f84ce0c7a5e1c4cd0f912ede74288748e1f06343874bad806e35da529c3c518a1291e61d8dc319f9211e64d8e40907b2eb44238601107929165238a4504d2294a5dac02715d12d165748b4514dd2eb63018607114d0cee798833a94bf0a1c4c2427f84fe297a3f7c6030c0e1fba4c1c97b11220cf41c889829753180c303887c84bf317c12f4b9b881e2bb2203c405080e2ec25c8c88b0c0221fa30ec601102116ee2dd81f51a021872474c26704d209b45378db7130d097e12f839c883b10746574547881223a200fc275003d0cd62a383348e23146c3884895805222525c4c02b1f2518860218ca08a6b047c29a4173803a05ca0e7cdcb039e04143104783892a1e0a47fc10111fd1f0679887c0970b17dc49c4b4383f20c4c1224675902a10d440546558caa19d2387c3c5037912ee12b8b42893712ec387849a970713cc7988ca48e1f1c3c2bc4b818a561ab25b4c01119d52d16146898685df16f41774b439e663a8a0ccc3ef015237f4008819881530fbc05480f90a42072a5a0cae30bc628e259fc67d0ced2cde5408ab7042a2422599c2b9126a0af235cc629002233da260c3c70d7101ce26080728d5b1ab46ee4b258c722bea590c63117810c5e18b8d2a8a87158432983ad0a851ed61d487b4897312e46e44b1f82162ab22aecbcf088e252a25cc305097112a61f38659031e159c62b855d0392146c25447b58a5233c478f475b85820adc7988eca81bb159429687b50eb501ce295807301b92c6e05a855a962f14b4798875a962316842c9860c926b01040f740778a5201da323c9351722191c1398b42919f2c445f448bb91760cfc4674a43868e290a588c33d16892b8602885b91bf1292e22386c4936b26d4525827104fa2a52525ca6904d6299a4daca6f153609a4557441f9d52107c7798bc6883f375c1358b34883b107420f84ad002126ce59089b3136a09ac1428b24936b2ccc13c8b1a93672c846f5828b17e11dde05582648ebb1d744d989b504da1dda4dac9b317360a0c4da49b3850a0a1c13789b2948f292c5234a4f95c2293a57acba9166e0a045f34a9f804e2b6a0ccc0f10331) (q (ReplayFast.packedGroup 6 0x6600c8eb300b60ee403f809d18ca34a4759834f0fa622dc40b88710ca61fd4759844b112e359c456818d0b0e12dc6e985150a260f6418a867702e6185c1b2856d105e1c04039409d80323acc452407f8032016c2c38dd30a26112c07e8db909d1006603f888700b60d3c03f87f500fe016c00c809d116e0d3c1d181691a660eec1ba861107c6301a0b4c53f102d027602d807f17920066443801900b60d3c1d1809d02d234cc0b081a282d322940d881690ff106c640b88b7148e21c20b4c7a70fba0c14312409d80b6112a00cc05b0896159c1a78019013a05a444b41a3914a068c3d387dd0fca1fac3f98463078e3be20d1c8170fa6225c25588ac82d33b943e940dd938203745f0416187ca381208bc8ff11ed039e4b088f7090e25a206ec487179d02be742880c813b374c29687f4812b3a143d5407f80b6383a02ec70300e5016e02d80950cf600743f4405b812a159c33d805d0746016c63b807f111621fc5c888770ac613344438ef518fe344c63380dd162e221409581a3015e21843298def031a1d442a280e70ad901fe04a867b100e19ec02e805b00fe31fc0958c770ace2c5c06e8167012a222c04e8d190cda0dd45c88c00815f02542b3867b0776045c41c405b82ce02542b3867b00ba05843de888b10fe158c300878b0f1a221c279852d0eaa02bc4308653031a1b842848851110a193423d805a815f14b404a85670cf601740ca83bb0cb22e0c41c80bd015d058604a867b00fe201c2b3805d02ce006463f845b127101fe04a807e815f232c5d68990812b02bc04a8c770ace01741d180b5003a1fc43f584cd0fea3bd458b8c7f01ba12243f9812b0e1610d423a85a3092d039e472863311ad02d600e87f8815f039c057809518ee159c02e83a302c214b477a8b1718fe140463380dd096e04ac0d186670b46199439a80b5053e05a429f83bb10762104286883e82d3205433a8811093224aa0b0c0e7015e059c04a83a3102e14fc1dd861102c212dc29c884482c331dc30883e315fa2294266889681cf174404a40af82ce025463b856700ba0e8c0578bb7032a0eec45b884b1dea2c5c63f8c670256045a057cc770ace063c04e81611a320f0400887a1113a216c073852b1ab21ab204ac01d012a02bc3d34095812a05a400e83a3060a02bc3ee87f109aa18941dd86110a721f8a057c169012a007427640958fb200740b487f90ace017403488b719162edc29681a30776160c057884a80b7016c04a416980ba159c00e80190a6605a40d8867b18ba34641ba818f0f9a18043dd87b906461f4c6898b8319fe2f9a0d8c67b0ace31741df801d1a320dd40c783a3060a07243f887e703621f920e4c3050ace017403483a31dfa1bb45568d1505521d2a0b4c01d0ace017400c856700ba14cc2c1845b127222da057c4b7015d045e2798b8507261d02075c6030c0e203a059c2591ce902be17c8e830dda1bbc68a86a5022e05a202dc05700b631d200cc18f015e00640f340af831e079c37f8009002e01541ca409d83920484630405d81d619ec445805d0cf603ac04e8c7718ce3bd42b3887f0c022c5c05781950776228c41c40af90fe31dc6338ef507460efc4308def0ea205bc43b86471109017633d80eb1116017468c818f003a19ec2b380eb09520dd4443852d1706344c67f8adb0c02217466f884e80bb19ec075888b01d619ec3de80eb0cf601740ca8659077602bc0d388870a5a362a057c0eb0cf601741dd8839003a065430186590ace02742968b8506761e6456d83751e760aaa04ec0eb00ff19ec443405d81d619ec02e81a71a26221a02ec01d01d619ec396837506f20efc18587bd0c9a159c0e7888709e614b40598e65013a23c402e80af03f201fa059cc7f039e2c5c06e88cd0ccd01fe05983eb00fe156a396c67b01d61ef42ef872d17222b6a451cb85114525de19f834714d5255616c872a9147224446583929127242455b821b14d11d4e558898902162442155c95505562642382c5df05a224344c280ff13f1177e4868b1f13090cee279833a8a1b03d424cc4890e1506f630182fb1d1606f429e87528913180477b848887c71804301883e855703fc50141b19bde0f0c66940eb893206c41f882ab01d60efa155c49907c606c61f88499003a063c6bf84a9077e0dd44c185670a1a06c467f83f1077e1f4c4528601060a2b6c15582b111f106c60c781b101a60abc06f81dd033114361f88499003a063c6bf84a906ea260c2b3852d1706344c2868d530f9914360a083f1077e0c1455682a312ed12263838ce70911126600e89830a1a31dc1f883a309321fac3f885df077e1f9c6f7875102de1c143f98ef50fe91c16068864788ea10d47a345df89320eec3f185df18fe1fd22efc4e30bbe319c3fa45df87e231dc1dd8611032a159c3fa84f3170a03741c9864716860dd224ccc7707e20e8c2ef83bf01a214fc44984e31902202c33a8805102a37bc23a87510eb205bc382849900e60c643fe453f98ee159c7428c8110c6180426688710a7e3bd406e8b170dd61c2c4378b0307fa18cc07a489398fe205a2efc3bb0c2231dc2ef8c7f108a229444b84cd0a71177e1dd8611032a31dc07e8567096e138c29c883f108a18042798b8501ba319c48b839314f22c0c4c885df15490e4e1c98b1a8a1b260c1d184ed0f4e0c1428687dd0c4b) (ReplayFast.packedGroup 6 0x2c0eb8b8b16720edc0f083110ee90e0e1dd805d00160eac1c18bf7081e302a1ddc05d00160eac0ed81dd171e103c3e843b783ae07745d5430f973e002a0eac2ab03aa0af215fcbed00150af62b380191bf50346068800a83cf00440ed8dc081db0eec005407780ba002c0dd840d03cd00463cd85690836140c0a086190f3e158461e852f0f2214544b2876f0022330c03b877300e203b43b342ab831e05aa0e2c30f001506ee02e8689001505c62b083b119c905b61558bb482d700646c040d591d6002a064c75d057a002a042c33915a101fe03f857880cb009c5748a9b11d22aba009c2bf0cc6002e4228da70fc6004c41b800b00ca14a41d1884b0f5a20fa009c65900ca15c400583b9002620e41d187e30ffe3d647788834802721140ca86590ad213d41f3808519f1002e4228da70fc603540b583e11d9e3c2c1bd800b032a05c4009884509e615a435b82c90cb213d403285610c9a03f46e38411028231b41b487b100ed004e0b6806480171ecc00585691089002e06a819506f605c432c816b07c2059c27a81bb0026002c35b80c91cfe324a0ddc0d5032a05ac7858d330bea13cc422416d81aa3c6c0b540d5906e21140dd83d1029e05ac1db883900ca14a478f87211a2a0f543d9877b0efa38ac6a483691ce605b406a881c837705ac1db883900ca14a478f871d111a0efc0a781c5031a06ec06b80fd00ca19341ea8571096221021e8c3b7107205ac1dfc3d30ffd0ede41b83b70f6a01921dec7251e3d0ede1db83c5106d0ede1e0816b1a061ffa1a6c375048d075601f819882d705ac41a41d183a207541a6417183ba076c3bc8659073d05ae0a880650a5221142b4816b031e0edc0d9416b8ffe05ac41c806507623d620b5c16b108a15a43ff877b0efa0f6c0b8416b82d620d403286bb106d05ae0328529106a3c7c3908d15108a054403285291b8e05040b543b78282112c0b5406590920edc41c8065003a1f8c3ff83bd0ace00647428837032a0f8478583350c5235421dec01d09861f8c295856700321ffc41a8e85078e20dc0ca81b302820ec43564065803a159c00c84a9031e346426181b3028220dc41a806507862e043f143b790923acc422438b8ac20ea447a431785ee0c5c18d43779ede2f8c625863d18890d3e1948bd117b218b45ed4329865218dc3188bde86530efc5e9431b929218d431d8c46862f18cc31e8c40861b0c34145828913210c364bd828f14f10aae20b826b14a10a36146827d05162ae2146ca69050a29e212fcaad043a24320f3ca7d16160a344ca40ef81de2da20e1c1c309961f0c5e187d483871cfc1558899099e229a08bc0d30add02ce06680b28133285408b8105021625d202ec05d077a0c5c04c83bd00ba270a0dfc637178104e600d8c5f033a008c1cd832904bd026602e83b680ff157c452405d877a017474c830d08260ef402e83d316fe15a46d680d3031e06cc5cf8335080a315c09c85150a3e148461e8b831d3a070a02ec05d037e0da403f8eb3105d01fe02e81bf06d20dac1de88eb00fe0ef42b3831b01a238b47598c771da606d47ad8d4d0bc231bc04c8045025a255415b407f83ce01fc33d8aec83cf3acc43883ad07c61f4a02ec1bf06d20dac02e87fd10621f842b08cc303ce05044178e2d192220aa03fc3ad10e901760df836906d60ef4475834f0636034471683350282118c329807f075a101c2b48d6d1ee606d47ae8377030e092c24485e116ba1be42fe809900b20f440748aed05e604cc3348629096e1b3c3a783210a4a0e2c2a186e31172226c02e88b0880f0dac6f188b7075a22d43d688a480ff23ac0df836b1c5a0504231831b077a0da43fc87f70fea35b47b9837700fe12243f58b5d0a4e17f42a1434f892e101c24c834f0fb2206c21a88b8869f0eb41a783030fae14a43d687cc893320140a784a0880f1f9c3fc84070f4d125e3fa88b70fa622d440b806f09ba15842b94489828a0da43408f25111e381c0b2851307a23b421bbc56901a214bc3ad86810c3506fe1de88eb092e126c0df831b01a238b46b68f731d663b4c0a0814519fe118c1bb87e51006330c42c437786ee0c8c1d68489080a2fac3b98ecc88c7126443941bf8936125c0df87e5100637642318eb310b1118e3f287b90e12330c7a98852837f126c759849708c6126c47581bf09d2206c40c87ab0a5213743848f6110161c8468a8f5302d513a64758497037e118c24d86e1094321cc3dd849902821c246488862837f1f9c3ee87f90f4e1fdc0df8d8e8937125c5bf44998fce330c40244979b4e125a195ccff1bda0caa24bc49710ae1b8440b449791d621c2244cbef19fe2982203c3ad080d112e68b8f1e84bb224c2258903043a29da0cfca2f042628fa00dc19f0036097223dc65f13d5119610989048897224c10c8217122910d62b0806f03cd101e181834e87ff243c32f891683cf14a40a7868b07fd071e0f38bfc81c3071c07043e386060f662a3834e877f18ac5ea439392362af4085899486cb144c647425d84ba27521a7cb9b155d08a611484648677006456842ab81fa1cca154c0251799098e10e84a083ff05940ff41e78802101a0e4c0190cf906c608c8bca8273101409c41a3842a2b820b9c55f093505a600c8aae81e303e400880f0813b1974131407f89a21fc2039c99b135e2a5a02dc0271615))))) (q (q (q (ReplayFast.packedGroup 6 0x636134818d16790ad6076832d01da0ad402e8eb51dae39dc0e48d7486a308744dc432d9d6a0cb21a7ca4314f906361a38a5c82c32ad44c6810113fd02c645c888310f900860588021031a0f141d1856107ed02c6010801901623a143fb40b19b4e02c2010c34f06a205846d3802110ad0d3e2318161804205841a7835110ad0d3e0b0834f0042006442c835180323c621a7c34f198605041f8801906ca338a1a7c3f100421f9400c836282c305843f3834f10ea1804434434f9eaa0fc400c86610ca23bc4426802187460084076834f0d620d447ac87e686a31ac401080ed08c50d3e370802101da058600c8872804305841a783c707e200641f28020869f0e8c1a7815306a20bec7ac870f08e71f9c231cda710e10d461a78153116621d46c786b5111a1b7438e835111561414758416182c20e8c1a78e630ad60e8c0a983c7037a22720b0c3a3069e0f1c1f8801908e63bbc26086e90a7a118c25c8f5f18f622cc33e816088e70be4231c153078e33743e6434f82a60f1c00c8cdd11510c6e6d3881684cb1acc4a9419b84ca066c0e64317869e0c5c31c831a88a7110c2db8f4a8347111c0d1444b938a0cfc4bc443594b20cfc5d7426784b202da059c2670eed002e059800a8023004400541398272002a20fcdf30015006e00d800a80bb0174005441b84ce2e6220bc2671ca1105625d800a88272ccc005440b84ce1aba203c2671e7d10161338c96880734f4005440184ce390a124c24900150f2e13383ca87fb3c3400543e79d12002a1f1c2671d590f6e1338e8087af099c72943d59c8e002a1e9c2671c210f461338c86879b099c62942b18562002a159c2b300150a9e153800a83cb079400541f184ce07c2151c2a300150ad615a800a855f0abc005429b8536002a152c2a500150ab6156800a85430a8400540d381a6002a14ec29d00150a6614c800a85270a4c0054297852e002a14ac2950015096e12d800a84b3096400540cd819a002a0f5c26703d50996133826485830b0400542bb8576002a15bc2b700150c6618c800a8197032c005439580ba002c1da8aec81e303c41ca43bf9e0e002a1dec01d0cf90a364c082851321038e36480e2850306a476a4117851a2ba45378281155d004600881168273004409c43bb80223a7a1dcc0111e450e560088394839b00440e643b7802219521d5c0111ad10e860088d1e873300446364397802238321c2c0111ba1057e008815e833b00440ce436f802235221b4c01119d10cf6008864a86470044649430d802231ba13fc01118bd095e008847284970044638422780221692011c0110045070e10d8a6c837706ec5ad8271174106ee1458279164506b676f8bb08277095c00540eb8cfa318a058c019116902460088d6918ad01f61868b4480ef2b94147898c804f3c9c048802700ee0da42294077835a017403b8f3f0f8a1cba013c1ad00ba002c01380b100ba002c0d6807d077206ec00c883d00ee167c09d815d06de03ac3e28d0b0fdd02c602e800b035a0ee40dd807d064601dc36680911e4e12441d18415078202c4125838507ae1b9411380ea816301740058747034e1d241378bb8812306b402e800b004e01dc04887c504fe06b2048c05d001606b403b83b90b3e102c79385f70032314c35781a7016209940e1861b1a8a02441e641c3838613bc5d9828713910c7652f8aac835b1244585840b09222b6a058c3b900ba01dc629826501621abc79f81a70802102c2068019035a04cc750831d0c52139a0d6c9b7034b0b64096413b877213da03bc3b900ed01f6301885a80ef01f403b84090922017454f800a80fb017400580770922266203bc077027601f402e81a480ef124403b413b8922017400581ad0276224213fc05d0e5d06ee303860310cd04ee24881ad037609fc206813a84ff0174527800a837701740058409133106b602e827f035a0cf424881ba867b069c45d81a4835b0174005849104fe06b4205833d165106b606f88f9034e06b213fc409081a233a0d6caf504fe0cf44ce41a5990a02ac0d281ad1d6d0d2e1cb834b073212fc26388a6873331441cbc7cf072e131426487c8872f1f3c3e3838389ba227a1a5c8af0d06134c4504197832e03c20b1c02715f9005e0b180170f150c2e0ca83a082c7058c3c3819503b60774641416387060c2c1a58163075215842e88cef0eda12e43af41638786058c677876886970ea429486f11e3e0ef439486f302c60ff442d830506950e0e185838b0ee10d9e0ad836686d729f419e8ace86970f041e18b7b0ec10c560b1877e86170c2c3ce41638c9a07640ee83ed02c60d9a185c01903ae07746ea42b98616002a134c33f0d0907862d085930c15071e0ed81d71da6379c005406f857226cc005401780ba2c4400b806f0816103402e800b03b6075c527413b834e2b0a037c06f00ba16842c98613002e017400581db03ae077458e8741067e069c522406f9d56005e02e800b03b6077403783b50b42075c2c9813b002e0eec1c18b3904ea18345c6406f83ae07740378405073101be02e800b076a01ba09dc05d001616840ed81d70b26184c4d9406f80ba002c0ed81d7169e2e7420f82690806071a00bc3ab03b607741cb805d0016075c00781d9002e0c5418887630eea07845a38b1306961dfc09d836b0ed6024c03789248757076c0ee839700ba) (ReplayFast.packedGroup 6 0x1cc790834e80e706340e4899480bb00640e48177034e072c1bc805d08120fc403941cb8032072411d823500e607a20c6c0190172072c134818d057601740e485f708fa0d3a0e5c1c9031a006405c8073004e072c1398a7c83d309a415d41cb80320724196847d172506360f481c91676127c05c803b039609a40c68681157a2c2c5838af90bd218e433f422386121b7a0f4c01903922aa20c6cb3b017208d40c641cb8bba0cfa0c6c01903922ee45c9826d04d20aec603849f180618e40c686810e762ffa0c6cc070c7217a4104822316de16e425884bb0882326473d404b846a3152010c2e105be072a00cc1e90276012c00c8d61031a012c68180198532193402581c90ce6194400c8367004207a402e83a3063614a42d18d9086370c6c3ee401986ce008400c8818853307a414c805d07220dd42ad439183d2017418d436783d20174430840507220d9c0f4805d074621fc3d685291b4e1fa2202c1e900ba222a1c8c1e900ba221a1c7c0a106390d9e0f4805d003222220c6c1e900ba0d9a025c3eb03d20a640e4855b071e0634025858f0c8a190c2eb438f83d20a640e48cff06d50d9e1ba85f686a313d46258c490c5e2f7218ec02f06a107a60138c7b072207a430681e90bf20a64274840b034e0c7414c85b303922cec1638c0317fe301c50b89cd087e25420f4c5f9053213a40f481a70c260cfe0e483f683d317e414c840507e213a42d9839103920d9c22581e904420cfc58543678bf20a641f88391071e07242828435058608bc1b345f983920e441b5455b8392233c52b839119fd13d66268be10c5618e45f14045808a1e52276cbbf16422f12273c5930b42182c2cc44a1803200742b385030299105e1878385051505360d7814d0369104661b863918690f366218c3f0c722f5a193c1db09410c46547828515010a36077867c8357239c0d588d50c56236a0dfc58d082d05760ae863b037d05766098639177d03be1468311039201742fc80ef09da045c02080ab02ba1044193858d03e10576020805d0f8a05740fb40ef851a18442fc8311039213b405583cd0822068401f81db00ba045c2d9840707b605741108e07028a0e1427a82e101de156a1e6c05d09ce0c9c1e681168c230c4402e81c90c2213b408b46118bf20a34188805d03920fc402e80ab08220c9c2c6803703e117e602e831103920192146c1c900ba0c442768287850e2ba455c828313210a1e143828f05190a1e5578287130d021e04385f90c7218bc61445f98bf2309a19fc33f147e28bc48083f914790cfe308833f12162a0c1fc8ac4853f0bc414f45439c3a1aac315854314f10c6e6d3831a8c33253c4a289228c2708bc2034611867e2b22306cabf067e28da0d2c2c30349182611d831e87eb0144223802b07ea01d22fcc633185917de0e48ade8a43121c30487390005072601381c886370c6c010888686c700941b14505850e0a0c1368c23174a14140228f670a41141614385b3186e07c40fb85ab1892301c1f8822112d214145be4405846e10122ebc7cb0ce116de5718aeb121e2b9c557826313f51696275834b1601168e30e881a8b3f2374470862b11bd16660eb81db00dd156e73586c713a914e677f855a8933126429c458993c2277431589de8af315a4004814b051510761dd8ea700450a2e0d78ddf0365066600b819884f30eec20e4271927e09e41458271128515ce5038103132915be24a861e8adb0854587456b80863afa2a3c1d90b320e822a2c54516ce08344a045458436083c498449989322de4106895e8933086c24c45438436083c49d45398a722d4229fc21514c914e658a8215124d149e31388288a432fd419f8a6286cf0d9c28986f506f10d9e1b9836706f109de13b8aa88a3717e42f6806e8a2f145c35887ab0556126c15e45178f4e145c3b08e850f520e5e1cb82aa8a2f34643d58e850f4d145602a80228a23154c3a6830c8a1b0c4433e4509819a008a282c10b1495114e11e8cd084d70d5c724406584d601921cdc63108a50c4627683110735103656d8ad1051e2612188c311081a01742038361035d140e0228041035d13de53a8afd05162b9224bc51b0a2e13e424b44f58a221454033440f94da2b6c1458ad08737103c17b805d14da0e6c1458ada84f3247c13c892c89df00e418644ed85e201721cbc397057906ee0dd895889d317cc2d7860e89cf17cc193426b82da139c141827d04d6299c0dc897e89cf2a5413b8271130206e453441eb83ee07ac0068cb8899f057c6a08022899714a46e68f5489872bb4585828b14f913060d981b5007e0f8a25fc5f30c1d0f662af8d648307060c1fd43cb9ee20ada1cdc3d91ec5068e01581a2801703cc00543278796017215bcde7056d089e1ee8f3504fe0e6c04e8327044d12ee13786868963084c61041bd876606f2160c99f058112862c981d70b42183c4d9449b802e0e5a24cc20f126d125e03380228923256c32f896882c301540f3410f82c212444b6810f13e912460848e188913238c55a89ff020a244a231c9051212082c48144538056114a1cfc19d073d0fde4ca8b0b050e2af218ec31d15b50fc611a858885132b944c6828914e90d965a98447125d0d8e08580be86a3175c4d0432d964e0d1c52a42eb92ee28d215ac9b906a2086c59542b185d62afa134c2b50562006402e867d06d5)) (q (ReplayFast.packedGroup 6 0x105a1a3c1a903720d842d183470ab50d861a183451459069e178840d035219d4206808506c203bc2b3867d034d0d861178360881b02140d7807d080e08bc206408585e2019408b8287010a3c3a354c2590191023604681708d2b11b40b8467b960e2c042218af88c0f032452d82b689730bc41d9860682e3227434a80d502e1024604880d3035d05c60b88862837f02e406680d30d52035c35d41718cf605c444d819985560af401f819882e31bbc33d81bf02e20f0c2b086f1075212e467787a48cf71b4c40541bf81de0dec0b881bf0dde1b7444d801d0ace0dd419583a50cf51b7636985d102e21bbc37886f90fb505c60df86d31002174436e889b0dde06fc0b887b68dbb06fc36988010f020752369c1bf10a61b4c3f58da7112d1b4e37986ef02a70f1c0a986dc8d2b1bbc21ec3b30c061b4a0dfc1bf1a32202a0dfc1bf003a1fac37981bf0f1e159c326819507c2225c279852d1a2619840a5838502be148c21e8694837f03bc377867d1a66218c37a83c507d606fa37ccda7101106f60a983c703791bd637783a910c51bce3778e8510c51bbe07788768dcb0ed4151450981a61422371c2fb01a91b861d482ae8dbf03bc33e82a28c0f181c0e546dd837a0352369c2f103951b3e01b803b05811b360ca8eda8d83033436046b786861ada363c357196a081a360c259056d07be28181ee8d77063c0e646b985b601ba35bc5d5068a2932125c19504950dc607783708d6b37dc60a46b387620a8a2a5c54b0ab206d2276c4ed039505b62fd816c89db0c4431585dc80330064276435d80320d720aec01902b90c9e00c8326850f006414344e78032139a20bc019082d053600c814c8af300642bc4599803216622bac0190ae914e600c85388a37006428d428b80320a2a27bc01909ed0a2600c82888d6300643df4271803209c2248c0190921089e00c8226881b0064206440f8032103a1c4c019071106ee00c81ba8983006426045038032140a1cfc019073d0c3e00c830e80ef006403b43cf80320f3a0d6c01903591abe00c8b64838f00640e346ad80322f92355c0191d9d0cae00c832a8273006409c441f8032107a351c01916590ffe00c83fe8037006400d409d80320272199c01906651a8600c8a1a818f0064063469d8032255a34ac0191aa11a2e00c8bb488270064209468980322d02343c0191c051a1600c89ca8d0700644f2467f8032270a1e5c0190795032600c80c88cf700643d1467780321c4a278c01909e1185600c8614866b006419a44038032100a072c01901c919d600c8f948ce700645a6467180321cf2336c0191ca90b0600c82c08ccb00647a7466380322fca330c0190d6d197600c8c088cab00645694651803238021b7c01906dd0ade00c82b686470064191424b8032092a327c0191355192e00c89d28c8f00644e7464580322862321c01917f1189e00c8c108c4b00645ca461f80322ef230ec01915c5186e00c8c0e8c3300645b8461380323032308c019182d183600c8bc48bf3006460e45f78032275a2eec0191849175e00c8aea8bab00645a745b780322d22009c0190025168e00c8a6e80df0064037455b803228e228ac0191775141600c88c489eb006446841b5803206d20dbc019036d0e7600c839c89d3006460944d380322f02261c01917f512ee00c8bbe893b00645b944958032274223ec019130d112e00c8a10887f0064543443580322db2205c019155d102600c890e880b006456843f5803226ea1f8c019128d0f5e00c8a1c874700644b8439b80322e5a1cac01915350e4600c89fa86d700644e34367803225321b1c01917ed0cfe00c8a12867b0064469432d8032276218dc01918310c4600c8c1e8613006450f42bb80322f1a0dfc019181503be0778019072902ce0df80b2856b006452442998d720a62157c01915c9019600c8064854700645764299867a2cfa0d7c019035d07d62dc86c10b8a07d44d0427392d2312410a8b7c836700640d9426980a62dda131c019108508ee1b4813e83e308bc18f82a48003331c369869d0142125408180bf00021a820f4c3d70535072e00c8ae883931a3c34c8002823b00645734085803201040fb82090b6617540dc81d700ca02ac0e48ae715c62ba408e8ae50d46120401181cb07e23e54042813d1581072e00c8ae501fa04d448782e105b20fd41cd8a90823b00645718ae701fa047409385b7121e0b6c1fa8a868393006402081f100ca02ac1ed81b90b1e07dc10485b30baa075c07e81c915662adc55c81cb023a049c4fa890918d6013c01583f900ea2a0434a82db0e36305455d41cb8d46008c19c83451556072c51941c9803201040f8806501560f6c0dc858f03ee08242d985d503ae0a1457b8b0303921a8c0118339068a2b2c52081cb864a313a0e4c28501fa04740938a03122e0fd4131831105b62c220b6c01902d9070e00c89b480fb006403e41a78032130a08bc019022d063600c849c81db0ad430c405d95b2070c486402789aa134c45c4019804e006200fc847014d00662fb805d003207240768269003e0abc151891b15522c2c4ca8abd0146193c053c0a306c5007e0768269014e017400c81c9069e29f4554836b1616069c67f899506ae3cf400f40ed98f6029e05382f101d9029e07681c90032016a02ec1c900ba2b7a039c037014e145202ec1c900ba) (q (ReplayFast.packedGroup 6 0x40c47e410d820e04344b943139442276c07f895c85d70d6c1b8428185022aea0aec15d03950a4616c8131934a04c404a42819232042c4c9427d92122364086898084f709f4539427594ee09f455b427194ea09f455a4269824a106a132cc3f088e30ca131c33105d5096e624824792d2111c61b40b1848e0ebc05884c5097a1bd2123c3af01621bfc26886d28467137c0b8422f84b6037a10fc9a312de1e5c4cb421594d2240c08289ee83e314dc0b841a9957a2c0431e8b0681bf0adc037858d01be06840d481f1042a0adc06f81a90b4201bc0e180d10342034c36085ef0be2146c20e834b09d6231a10ac06f0be217bc15b80df003a0cd414040df856e037c1a3806e83e313e465240df856e070c36085a10b3a01bc0f885f10a3606cc0c886cd01be0a3410a40df83e200741ba80de842b034c068841d0b4907c62ce85950b1a16841dc41df95fa2bfc3178ab480430eac01041bb832a3bea0d2ce1b0545068e1e183c90cf9048e1cc81ca817b0c8c354838480fb0dd4123407184ca000a015c40b0812087408e402980fa0694042802b00521b2c1ae812903e20c7c10f82f100e2072a03ec085005200ac0d286cb06ba04a40f8836680e3130c32183f9086900a60428029059e021401482c900e2135c345407185e2069404280290592072c13881bb04c60fe42db82750c4900a60148085058601f2014c02900fa102417882a3051a021401581a506ba04a416281cb054602542be801d0afe02f43fc807102e211bc260851d1add02f60d2860507ad00a60428029063e08f4178840e805300ac014808480fb0bc42d181cb04ea0e52015c2f100fa069404280bd00560f8a05ec085017a0c7c117836a805712dc04282f703be09a42fe80bd05221b5c3a1840904f6193c02881a50c8e00ac07e8123074608cc32581a3088e085403a868d0d9238ec31f4233810a08cc1e940bd810a102413d831308020694042835d07120c7c11784350986025405e870d0c850f5e30e811d0e1a10fa1c4c0fd024619141eb8a4b08950c4e204827b01fe025418984370a2e10fc07f86c5071110de2008084862709a404283131c3d09a6204827b034a11ac04281cb0d1610dc13486470c32186c28c80fd0d8909a613480fd09a60474525843e89a7192c1fc864e84d30c7c16482c709a617dc1d1864b0c9e18ac13444d3858e025426980ff07f2112a28cc09501fe0b1c3224517834a10da269c09501fe0b1c1eb446b810a08cc18f81a509a608cc2f0871709ca14cc23544d38d16021411982c50b56075c14cc57b1dc60a6213dc085058609ec34543e388020d7213dc085043e0f4a0d2c3e308fa09ec1f18085034a0254163869c84f70bc40e5827b14a109a6104826887c7010c0d283e305e21a2a0d2c1a50963010c02381ae834b069421682a318ee0a320d2c56905e202142588129024606bc2a581b5002e16cc58c830d034a0b241628b750cf112c663f86de80530c4c01444a988de05c21ccc3990c1a18e42fc443788120474223861c87e30fc421b84d2879709bc25841a38c8e068c3254337866e10221b7c33913ed0cde19c890a80c30cdc146806115bd043e099810f0129018603081478d620d32030c061069a0dba030c36f025a152c0d78143028e05e41e582dd05c2079c03086790a322cc41b9444985ba0ada1b7c36f025a0b741e5c3cb0a060ada1b7c4490bbe02540e3836f08db198c35d44498bbe073e6df8094825b04b40e74337866e0a2c19b816b032a06bc2c78ed7003a0ac21e8c1a505b2073e0e7809485630d3415843378a06329c281801d0ace16c449c814c843705dc1a6418d8b72083c19b416d82da070a08dc1170b4e12fa014c129055e046c1c881250812034401486cb0b46306c0e5868b05920b0c2eb843f0bce18b43c1402981a20494204811b0722013c09482af01fa0d7408e83d1183611240c685a303960b2410d80290d6a175a21bc4470c3d0f6e2d1821902390e9e157861d088604720d3c3a7034e06ca1d3c1930a0606541ed43998c5e18ac269435d88da0d740b8428b85823b2c15b4081810205c20dec037035d054e21b8170829315a40a485311b420a2a0a7c53302e1025604a83eb029e1eec0a9801d0a2e1bca0a7c0950c9a054c00e87a70fb2159c3b286f307be0f843d5814f07621f4c2798d130cc205041cc81710a561b8c69c40958f7206f406a8153003a1e9c37987bb012a054c3b281d4837b054c00e87a70de61f643b282fb037a1eec1d38c7303aa1eaa0dec1530fb21bcc25481bd0f550e2e1d78d3882a71f643eb8153051a1c6c699872082a71f5c379828d0e4a1eac0a9838b0f75054e14687250f561f643798d3302a61ee2392c6f319b20a8c1d487ba8e431eec37989b10f991c6e1ba8ade8e270b8416a82b68c130b8406440ef81de18220f8c0ef03e10a6607782988a4f03bc29343bd81de0ef2075c0ef01d502c607780b08e1f03bc5d4470b81de2cfa1b9c0ef06e51c0e0778828863f03bc18f470181de208a37fc0ef10f11be6077887e8deb03bc43d46f381de1ef2377c0ef10491b76077885e8da703bc44046bb81de221a33ec0ef0ff5156e07788268a7f03bc3ef441781de21821bcc0ef10b90d36077837880c703bc445405781de015c031815906990dd60778374881b387410d853e84ef09dc4ca43618ad2) (ReplayFast.packedGroup 6 0x27e2fd8060812f0ea400340658a9a101456d8ad9050a084c31c825f150a019404b82e705ca0b6c4fc866304462a6204bc13715ba049c2f389851c5e148456a40658a9a082456c825f0076084c542805911862b6c20282850126025c0f880650b16165c2e38cd515ba056c0aa8e7907aa027c36a8a9880cb2b641098a85080a2b6c142854d00ca0a6c16c8985020227e2032c20915b2153412f8213150a016401d8093012e07c4103815b0302166403280c8805702a407f80a5000e0f7465681d900560164724858b0b92012c15b8037073e0dc40ba817b0c9104de18b8028805700ac19b821d01eb0ce456440a981fe029400383dd04561a0a052c0ff06f602941ac8682814b03fc17180f5000e02941c8838113e5029607a80ff05ca05b400383cf026e18540968105043a085c09a80a51546299c0548a98814b0e04052811d0bae168c72085c30c4216ac77086d1088a1bec3444137800e08b409b8f45023904de172816d026e041c5534137800e0e0405286d50bad03d607f82e5000e0f3c56682e301ea170c56481078c6600a207fc4f10616001a054c5c30b563b8438880a881eb27dc55582d702da1a0c1ac8e49121604b408280d081530dc422280a881670b640ec80f500b2018401b80b3199602ac01181170476024c06840f593ee2aac485812d020a02cc665811701a103ae5788a7104322ac2044c37d000d01ae2b3808880c715247a44007882e1e1c031800703aa2012003c41701d62134239802900d6018c2b8800708e503ae075802881e303440d740eb882e0dac43480eb029e105c30085670c9a0fac1d881cb0f8221c2075c0eb082e12e40788473095621bc3c38567061e03d4069853b0c5215542ac841d10e205140d940f58a9614ea078c41701e212e40e283b1081503c6239852b082e12e4075830501a2152c0d785810a76050430b886f01ea141c69d40eb81d62012077c64d099d03ae326834908e60c5420683ed1aaa0e5c38580d710e6185c2948f1f09ba1c8c3a282fd01d60c141f486dd02e60de2075c40d06920c541f6839710e613746aa82e10c2e11cc0df863f0bfa0b5406440e5807a10a2044c14f011101960a183690a1202ac09b806481b3180401440b5838a073a054c1f1011a05fa036c0d1038a0182019c03900f2008a003c305078e34c40be83fb0a7a150437486eb111a07043838f5701ae001c435862902a612d44328a3b0d59001e1e3830507f61ba44468f5701b21b6c0e886eb0e0e34c40c581890a8214f40c3817d0066060c036810701fe21a42458419000d00ce2b38141036e02e443484d5091610640198006813b054c259406b805201ac1e380630ace02740a081af036603440c382fb1a6102762b3809d030a34ec0c38d1502d61bb474580d0813b149429580898696160a031c06310e501ae206880480c715c41b5402981de0fbc0778d19005202d445c80ef1ac21fe4294806305fe216c0a88089041202743c28f1f09960d9c38e871f028201a403586db02de1c1c1ad834701520ae4013886d063e03941d8833281cb11d42b0818f0172034c066848f039a17fc06b8197199205cc190850b0b760d4a04ec06301de35843fc885b016a1bc445c408980c603bc6b087f910b600a405a88b901521bc417f80b5117221b441084c7047e345c6a74029816a22e40778d610ff214a40c7806305fe19dc072813b013a098407582f907be0b8442d819b02a21c24014838b06e207ac338402981120ed401440b5816a03bc15e8567031e03c40b3865d027a1a0c0778d1906e903c600b80ef0a5a0af42b282ff00c60e5c1e08141075e0c3c0a2800f01e10ebe17c83af005201a40c144398e9a024a17fc40d01df018c1b580ef00c503f607e82fe812f03f404b443781fa174a21ac0fd1695024e07e8092863f03f427540fb81fa03ea04dc0fd013504de07e831e812b04dc04a412f825e0252099c133012904d609a809487f30fe404a408f811e025203dc07b012902360468094838b071404a40d181a20252218c4e3012904860908094825704ac04a4125824a0252093c12701290c6618c809480f301e404a411982320252074c0e90129032e0658094823f047c04a440d8ba202520cdc1db033509d613a811c84e309c4157402183b600821e5c639079509de13b82a284df01a4206423b832208ea02bc16500ad088e1378222845708ac1b9432d88f60cb2136c2c307a105b60b6829e83eb083c0fa40a784da029a134c269052902ce059829a801f003c2bc4129825215aa04bc441012d10ae220842a885b11042184429888210b2213c4410bc105c623881708837109c0b8440f88b205c2200c45b02e10fe6270817087cf11740b843e388aa05c21f0c45102e10f5e227817087a711340b8408f811e05c2044c08902e10f262148170878711a40b843bf88c205c21dcc45702e10ece22f817080f701ec0b843ab8a5e05c21ccc43b02e10e2621c817086c7090476e40ef8732196433680ef0c9a0f8415a88b7077e0984279852d191e0d6c3a6838481df0e6440d838910b60f1c07e80d507ca0ecc1ad82f906c603bc28a4399803a2eda1c4c09510360dac00e87f911563a1425c83e710e90dae14686b286cf3d542948d7286b70ecc01441bb8d5606ec1f08c4e84cb09944b1434b82e2139404a434781aa219a086c10d11e6)))) (q (q (ReplayFast.packedGroup 6 0x11c2d48ca7068629f2000c0a5054600dc092899500022c2c14781c4800304944ca811f140e02840f68a7d034a00bc14b80bf15521a6c0008b0d059e2a4c0fa8b070b7a114c56f40a58052161c01b84dd0992135444f80a50c521642052c03709b6135426e85870992227c0a986e5055a1ab46d9857280b71644164805a813f023c04a408987820dfc355800680830dfc0034037806e29d41a182ae806f00dc0208089180a058a044c041054e027a020cab5010a008404482b30081022655a802115fa022401b8aa10bd2029455a80850042079415780ab12260ba41738aef15160dfc12786d10b8a2b5c393879515f5029655a80850042079405282b3026e1e5456b40a5956a0084020c041011308d456b403780ee00dc014407781120a2403b8297013f2bf432f82ae80ef02241448a75131a0abc0158ab5021e010422480210e262bbc03b8aff07e61afc36c830715ae18cc6e240778dee2bec1208ad6806f022403b8293053a2ad40208afd004208e401b4077811201dc7118afc81130224157808505360d0c53a408985922bfc14a82f115fa13dc3658afb0c5600a2020c8d9012900de31d8b24805b06a40144021805a00dc0e181170be6183c016803704e2045c01085a70b5a09d41d3844304f500de015806101a200dc0208065860a00a2020c70318fe156a01bc02b00c2034401080370ab6369c04d8d1d0a7d00de03080d10042136406a80368043008401440378dc2001a010c02d011201bc015806100ca034c066804100760c1401b852705c200844ff867d01b618a4377408980560184032802d008200ec05c85fd054200a418287030e02149c1ec855f14ea2a8438f87070806123423b84790a1d01ce1d6800680cb00b4020802b007609c417c85268083018402080d0805b01842fd802d15b600b456b863b005100ee2b3814f0b0500b603085fb0a0600b405481ef0d0207dc14d803b00ca047421f83a7072a17a41e540658cbe00ee0e58a7f068a1a5410d8a40805b01842fd802d03960ce4565402d80c200ec0168339158d00b614280cd01a2075c0888109066e00b41b7403b83de00ac03085fb0a06075c282811d02ba0abc34081f7074e0d7430e80d1019a03d42408109005a108c4f8402d80e606c402a823a805700ac104806502da104c01680b30412027a01bc1df13162aec31d8b08805b00ac032803700de127c01640378056082421380c3006e00b401580290606023409382091bfe0d3405240378412030c01680370056169c032816d11822ab41b18ab500760f0c2ed85bf0b8202243a6817501250226046807b0786166c2e0808906e100ee061802b0b4e00b4014820900ca00ec26d844502320bba061c02b005a019424f82b6814b3ce456e402d80520824032816d007600ac48380c308122424181890d008a240405285fb025a23b4051802d017e1a5c64a81d31c820dfc48c82e912210296484802906060824032816d01a20322032c03b0056082403280c303d204b40528409121223b4141829d122e0b840758918823723b44848731012902960328209005600ec06181e9025a0294540843f12fa0a0c14e8a8f05c22a44075c62f00510296104802b0076019406181e90b56084405284bf050d0296032803b0186102c14e80a4819709f404a40c388c602ce059820d042229a2059c03b06da2a02032c06500761a8c10480b30186032c5348341069a05dc51940cb841200ac03280b31dba082c53a80290c6a18ec53d8dff14f1030e49e8a6c8167019401d8a8514ca1a8c104834d02ee0d045174065805608240f48060807700ac01d820900ca02cc49a812c816700ac01d820905b20b8c07f80a90f5e19d2032c03b093e00aa01dc03b00ca2ab2044c03702b6057c04980ca80cb00ec205802b0b860824059806505ae2ac4044835705b6081c20a80151966030c33c40b3816600aa01dc02b007602ce03782091c9d02ae244813480cb046c015403b808204ec01d82090cfd00ee104806105b200ec02082a101a2085410b83fe80830bc408b403b84120184055802b0b86076402c826b006e008c11d834c80570824032803b00560974059838d03b20164020806f022e0b0436780ab004613e407a4041807600ac059838d04ba0194104804102da0adc0758219117a03d601b805903b20344284830d012605dc09f817b02ea0d5c77640eb80560adc104816d04ba00ec059838d00b207641ed806511922a8c1148afb01ea03fc075837f0a12001c09e8651049103d61ac82e51c922c1417185b50bd618d4500856f198d02ce109820b14ed010602082a10285022609d800706fa02ca020c02b00760ed41ed402b81ea0224020803b00ca08240a1829b0055050e1048060828309b406440f58412101c0d3816c811300ec020808901ea084c19c8a8281530d5c0a18f6880830824030820900ca00ec0208ca70b1602a40a18141043a11920a1c58f0b161b1a0a0ca8d04222452054c03b00ca082410d826b033e0d14044c43f0426047201dc20908162adc0448b371502083c534803b1952029632f8ab881130194104808906ae0dca044c0891bd228ca044c0650412022412e817706e20824032808914d2102c1ab82548113102c20380a506ae0d645558ab1083e0222052cee10b161a046568e4906e231ac0bc84a880cb2ab4104854d00ca) (q (ReplayFast.packedGroup 6 0xb0c02e85510aa6167c45f839d000e0dfc282405d858601240448013008607640368047081e0f4c20083b900ba021c06680ee80bb08241b8805c81af011c1dc8dd300cd022602480470802103c033834b00da02242b38687000e035c07bc29701bf09b403e40d7856e0ae41a687050ca902262d6804905420ab406f860a810f0594326852280ff047408781ca80db0074033c06d063e01240438067008e01fc09d80891cae001c20780290c520eb409140b99562244408289fc8113010c1e4828a810f01fc16482c7052a01b402383d3010e0c7a033c07f00da011c1e98133063e019c14a82c7010f1ab425a4067808e01b418f804907721004207807f04b2106c0ed83d3011209142b4808702360eec0334087808e1004207804901120914036831f00520ee408c807f04b204ec20d8133000e076c1e982a101720b7407c80f7010e068c077881e8173011c20780490772100403f825903b602242b4824507a6019a044c04700da100403f82d9051a3b1a03fc1350092046403684b7025e0bdc15c808901ae04f409f85ad002602e408986a50e4601fc416413f827a379475e81ae827b01b418f808901ee011c1dc8139802e0d82044c017008e0f4c024806d025e0c7c25a854918d20ae420083b9011204f409c80678a02369c1c2806702ca0dc4342413d808e01240978029081e16b428684ed0cbe35e2044c047025e00a4044840f059604f42d6828d185630c43158c2e827b011c1e9806d025e0c7c25a85550aae0b2c1ce8549077204e407f836104020caa09cc5570a92379475e81b681131b7c044813580da04ce314831e8113022400b8029008e103c0998aa3154a18ac55341338b5a0f0414683b6825f0124117806f025316b430541258a8a247c2b68b228233011c207840100920a345838f2d123503c670e826f146101b6023840100920344078806d06320f4415b40f18092011c200840f01a2071403ec24500c1011e03e81c500fa034402482c10b5a10bc02380f0822f155c0c8841c81cb15a40da407d886a01f42d6842f085614b4007407d81ca071403e40e581ca159c02484290856003402180470b1e0ff4131405f80be06ba072c52d191e011c217858f00fa051402480e50252045c32c81ba822f007419882b9056103962968c8f008e01f421b8145002e159c0248013061e1ab4164841c80fb01241608043085214b46478e0f034213cc310856700fa00a200cc0e5003218f431a85f8821f18ac2eb40bd86ee00a202bc64d06e90126024828d00ad01f608a866680af012405e802900fa0a9406882b306a2045c0878056822f057404083cc821f129c18f4057809202f4014807d01a20acc08781170396015c0408e2f1885045e31c863b187e289c717810512cd043e024802900fa0a9406882bb01022f5c7178e0b1295015e515810512d101262d88049085e00ec2d886810092365c217807d05660a9401480bd0756075c1e98e0f06c2015c63a86690ccd02f62d88049085e103c001408189aa13741d886f480fb01f415381d7009216c46cb842f0d020eac1b08081003602d203ec68102320c6406481d7009216c434f8d970236043c34081190632032405e81d7009216c434f8d97023610bc08b81310aee0f4c12c802303fe07ec03e41198d020ae408c411b802a05141914119803602f66cb85b1009210bc34f868103ae08c404080bc80f301e404a41178d02075c0a48d968223197c151410f81d2079a086c24b000d024e02c8092821300e428840f581f2103424d82ab063e030c155828d1601039600c84e90c66184206dc4c909ba2152010c0210d29032e085896a804f00a401384dd0f25030e014802709920e0a05fc2e1026102ce0a7852d085902ae1f280068153035400340a5807203f2047c4f90a9e154c1338022810b0b7c037405f808e0532020c10d062500ae0ac81550a1100961c481708043136c132401b811e018400d8021072615f401480a500be0a040208025025a00ac06482870cce079411b8ca105ba13f4236405b998a03ea015c02900c2388c14f81e500560c1402d8ca112721aea015c29f00560212052c021011e15fc1c9408f851a0e4a042ca9515021c544c0405f804a188c304812c808304b4173812d00c20094112801b0502050416c85af053e00a40f2805b08162a54096805f038e0b8c0fe81f90ea604e4020405b821618cc4c7404d86a200a2012c02514d20d0c20540258036042c23e834312f5006e030801b004a240a00dc909081223b414181e5009a016c00d89050442177a02dc2370bbd013648b80c9121204b417080eb050100b631c802880372454484840911da0a0c010802b053a241c05185b9050604b40e380290c660a0425382e90ea60dfc00381d303e61b441a485c5003638d402680231bfa03ea012c3430811008601b811b0196044404a400380760a34000c03700022af40108025005a2af40888003123500960008abd0042021406881af0a961ab40e38095026600e402a808f061a1cd4072867b0007090456f4001814a000448d80031d7226540978025058e2aa413b80a306320a9c05f8a7d0d361a5c3498691160e169c1668a931e7a038c0288895161a16f42224003814a00a4001805b01a1000e01b80a500522c2c31b8b070002246c1518995035e0a3c242831900061a6c37d8b8915f2) (ReplayFast.packedGroup 6 0x23ec49488ef123a01e601886e7196101ce2e680c500e625bc5048a4b141501ce3c4868d0d1e1b2434c8cb1043d01b60838b53125e28344d38031043a2fc202ec2f10542388c14b82d900f900ee17882970076388c534403b85e20a5c01d82a1130100ee2e6803b05e20a8471180f68077388c17882970076028418e820900da02341a681ac80770bc414b802706860cfc09084ba804f01ec013803b05e20a5c2f98e2302522cbc1a1861e80ab0bc414b8054807701e4039803b05922c2201dc07b00f22ae2013c07b00f212dc22180270396017404e80910c5200ec058409d801e173421084b708861a54134802700e601e408f82c9145203044f4405d804e12dc221807900ba027414a89eb00760a3204ec00f004e01e403d844300ba03444de4027888601ec03982f1052e0a8402e8027137d0176007848300622fa2013c2f105420a5c31484b70886009c061805c80a7014c0c640278886009a04bc169067608f408e407f82a612a2014c07f0051006600c8028804300840144095882200a2048c3290051023e3208028811713fc0144089987600a2043c3030051021618080288107180c0144081899a00a203dc63d005101e631b802880e718c4014406f89aa00a2036c5cf0051018e26d8028801f003c17880630e1e019e1da81ca80c700540074027896e00ea00ac43d0051003e01484d5114a00a425b84db18fe0eac0618027001e0d8400a862904f1017e02c8061035e05ac04a807909dd017604f806080b30c9c06881c680ab0a8405f4043824e0182020c2bb0cbe2f8201ec399095100ae1bd8072800f0ad400340258d0e001a011cec5062100263a680fc8007000c2588047001231fc21440098006011c01d4003800600a40e28047004600242d685a9010219ca004c047000600a40e2802309b6135426e800905a212c401280c3004e10cc37a80f302a6045c07284ad055a155433982bf012d0096001800905a20ae4774829880470a34023804916b2004e1a1831a801300f400480030052071402384db09aa132426e809d113d002601e8009000600a40e282f7008e136c04e801d00260bd41e08c5b015600a426484d50dfe13243f983fb0dd2223467e88148027011c00182c518c2000c01481c509b6011c04e84c909aa1bfc09d800700060a541628297008e00a40e284db013a132426a82f7101a136c1e28041077e16240818f028013002400182cd008e00a40e2803d09b6027400e80c28013004c004800700060b340238029038a00f426d809d059612c415c8023004a030c01485db09b6132426a820103b2024c0a7804702e2147c12b86ff015e1fb2012c009000e000c16680470052071401e84db013a132426a85ad0b5219cc1d286fe8047024c01484db008e32b40618023029e16a40b84023808e030c01484db0166176c0b840138012001c00182cd008e00a40e2803d09b6027416581d909620ae417b82050b92080c0098093004a053c38540138026055c12b401380521374264801d0da6204c04180da8013000c16680470052071401e84db05860b2c0ec84b105721944009858b0b2a170c2e582050b92008c0ce809307660e742aa864900560022009c00305960b0c18580470052071401e84db03b212c415c80430026008c2d48066804705c42898da48027136c0ec8049073232b40ce8227064a16b401180cd0025010e18581d900b2024c1d983e11c9206740ad835f0c920e7201ec047006d00260ec808f033a0e8405b854702aa3352001c04300da0bb40238003026e0a8402e883305e60184150804904860914358803d02c21a7c08d805e8007011c02e80030092010c03682ed10660bcc12c800901d20b040d783851d2d0026037804300da0bb412c82f31066011c02e807b010a01541eb804905823a5c023805d00c612b407d800908650216023805d0856011c02e804300da0bcc03d883300ab0d8402a801a80f70f9c21584fb035d01be021806d05da0964179883301ea0242036c06d008e017403d8ebd00dd01ee023805d1b7901b6023805d00da01ec2578e25075604dc1508e4d027101ee036803d0ad20124360804700ba071c15b811b02760b740118007085e01ec1d686a080db01b4037c04700920b0415b82a105ba04c2021c049008e010c03740258b860092021c043007a0a4415b406f83b2011c02e80490d3e01b415b82d900de0c8c02c813080df0124023805d0d3e1b040ec806103f60e141b4805e80db011c02e8003895e000a033c27f057d01762d685a9026d011e02e8089008e00a420780d5000e0eb403f405d80ce035c2be805d061e02240238233081e0f4c20083b9009203c4036806f05720b5416485d9002603fc02181dd092e021c0428007032a092429c866f0cb619240088c4e810f2a745798af11512022c4fe4085834617d440f8087061901be024808900da03c403380d70afa017418780470696103c1e9840107720b042cc806f048a010c1cb813b05c2001c24b80b90346207c04380ee80db0b4c042405d8112011c207840100920174036800701e21cac16980ec81e30b3c35c40ed8e5615d424c82c906fe0492036c05d008e02242078401009204ec03782cf01e1017602380290112103c20080490a860824044806d008e00a420783d308020ee4024805d03560bac076405d8112011c014840f0596))) (q (ReplayFast.packedGroup 6 0x400a86171c5217b42d384e90046071400280d10c0d003e25d806500d5002e000800b0735000e00680150005002e0068011002a093412880890bca17ac3ab86070e8a0bdc04581c4801300c436886fb0849000600080070696159c00580250012003475c80650815002e008800d000e0d2c032814f0466008400a80470752022404787590b9a1a9c0058069001e355c0b5400f801a004404487510ca60ea400385670b0a0054187801d00ca158c0c385530322003c0d7803900260a5c15c8093087214d433582f48027004430f84f5067a11fc1fa400f801a005475c82a103c23934284400b801a001c2b38015061e053c009803d01f6031c156869c800300340038015001610dc0e284e7001e034400f80b5025a000418686630a06112200bc5a70889002e0068021002a011c00384310016001c00e87f5001a0ec40068007003a019400a81690572026c357400b801a005400580070ace14b41c3814b002e045c5c140238022003400a8022804338a42c985af0b4e009c3148437001a00540e28007001e034401040278022003430b8007002a0d2c011c065011602a43a18ce70111007e0068007002a03440b5401b8c220e6c3098495093a028c01880e30e6d003600680068027066400340118df20ec40008404801f049c095816b035e01840c98191006500261d68012800f00041468ade8003000400780090ad2006c00a828d127214b4003400f877a015a004c001001e00242bf828c8013000400d800f003e0ef403283b1051a0d341ba80090b9a025a004c567066a005402383b1002e00240d781b301a6004418685110a46009c01e4009802a159c1878d19066a019402383b1002e35340048029004e08cc02d869d018e00fc0d081150045009e21b8027094a1a72014c4a905720fc2004c00900720f8c07740238ace008c0a6402780ca10dc1f884a300473ae4014401f801e006c00a801f0001008616080f7056d007e068854b035e005c1de828d069a0dd4250816b0afe0c64084812d0e261602007c01b002a000400780d1077a0a341a6831900bd003e007803680370004006828c80270ed405440098e9a002405281bc801b1aec00682f10106019a006c52d1272159c003c0470b050006088800105e2019a000c01b0046003c00085d516b2011c00683b10d75000600381110036007c0108eb90046004c02380010572009a009c023001e004a000c2b9005610d4000402b803a0d32013c147069a00740f8807f063d008e0e2801f8036044400f80219af2072a00fc01b000e008415b8023000a007a011c01b00420adc003802b004600b405e802f00f62d6401382e1144900be0078c3e805b001c00d801f0036008415b8023020e00b44d489ed005e0b844ba402d8036008c0838101005a283c1a18308805b006c01082b705c217741a18b628043001c00d802b0042189c1a18b548043006c53e8007003600ac010802301a2021c01a81e30d861bf421280d301a2018c1a7817701fa35340068b0080470aec1a18b348043001c00d8abd0056008c0688021003d00ae2d680471c5202f2010c021020e2c347638df505ce0074122834c80470adc00f8005020e026417080cb13d9007e188834316bd006e0888007008a006c0118bdd0b5e0acc7118e290096279c5d18c4b12ce028c00f401b82220114024801b01a206e4020807b00ca199400686ba8037001c0888045009200b42d78e2314b638a402585e5008600ac4a5801b1382013c3628ee104422daa015c10713da17745d3896b0146029c34b8c950056094a021c55d020e033a016c0450092010403d8665005a091c11a86b10136010a016c32d009230dc0188045008201341048235044212445be810b005a01c2026c32d0192013402082db028e09cc5be849100a2042c03a802d039101161538b0a801b381c49c84350755001e08880451d923ad405685a70be617bc1518017075a04340038355189e0cbc35b800d046e329a022c1cb06860d145b0804514c5000e2d68e290005013e4e08b8714b22f3c05185e3191a389a01dc22f015900b601d805901920b0402480dd0e3200b404a89e3186e16ac0758c3905c2119c02a8a2301ce124c050804f055100b601d82c100921c6406e80c900b2014c4f5802d01d6279c4f685ab0b7a015449983f880ab16f416f865680a7018424382c100a608dc603405380760b04024805301ce121c0648c49009a096c16d86c516f9014e11a8ade80770bc41fb402f85e2011c14b8027007600bc16d8b6a805f00bc178805280770bc4023802705420a5c4e04027800a0bc415080870202278c0f186bd0d921e5c16d89ac800b0bc402a803b043200141c781070542009c02e85f7092a011c32381e30d7a1b243cb82db0c9d01761a18054800b00ec083805d00da048450280550686017403681210076015410c82f105420e8c017831d000a0b6c0c6844a80db0bc41508e23052e173406f405d9c46009c03b4055804e388c03b803b020e388c53d85f30252388c53982db00760bc41508e2300aa299403c897a80ab388c02a812113dd015601d810705e20a8471182970b9a017402a804706ca01b4096404f809e0382036c2e700f9015601d81071c46009c02a405d8076041c711802700ba015602a8b5680bb00ec17882a11c460a5c2e6804700ba01b416d892100e6) (q (ReplayFast.packedGroup 2 0xec40e54001801a0ec40068001000e001400b800f001a00440008005002e004c24a80030c2600540e28297017600240054017801a004c0018ec9000e005400c81c50572007404d801706b900660068ec9002a12ec00c8065010a169c0568445051617cc112801a8027003400a81b91d7200ec00c4005801a) (ReplayFast.packedGroup 0 0x88007000201bc040806a80030044006800101b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20502 : (runProg 6 (evenMask 217) (s20502,get4 s20502 0) p20502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h64 h78 h80 h87 h90 h102 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have u57 := (R u62 (R u58 (R u26 Z2953 26) 58) 62)
  have u60 := (R u62 (R u58 (R u26 Z2959 26) 58) 62)
  have u50 := (R u62 (R u58 (R u26 Z2964 26) 58) 62)
  have u42 := (R u62 (R u58 (R u26 Z2965 26) 58) 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s20502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5249,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z979 87),(R (R Z7063 u16 16) u80 80),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1655,(R Z7759 u28 28),Z1655,Z1655⟩,(R u62 Z2748 62)⟩,⟨⟨Z177,Z5769,Z177,Z177⟩,⟨Z1108,(R (R Z7308 u16 16) u80 80),Z1108,Z1108⟩,Z1955,Z3322⟩,⟨⟨Z356,(R (R Z6748 u16 16) u80 80),Z356,Z356⟩,⟨Z1219,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1219,Z1219⟩,(R Z2204 u122 122),Z3652⟩,⟨⟨(R Z614 u80 80),(R (R Z6920 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1471,(R Z7568 u28 28),Z1471,Z1471⟩,(R Z2482 u111 111),Z4478⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5369 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1017,Z7146,Z1017,Z1017⟩,⟨Z1731,Z7791,Z1731,Z1731⟩,(R u127 Z2827 127)⟩,⟨⟨(R u1 Z195 1),(R (R Z5819 u102 102) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1131,(R (R Z7326 u16 16) u80 80),Z1131,Z1131⟩,Z2026,Z3388⟩,⟨⟨Z386,Z6781,Z386,Z386⟩,⟨Z1254,Z7414,Z1254,Z1254⟩,(R u107 Z2240 107),Z3760⟩,⟨⟨(R u78 Z702 78),Z6939,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1518,Z7623,Z1518,Z1518⟩,(R u113 Z2517 113),(R (R (R Z4710 u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5491 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,(R (R Z7184 u16 16) u80 80),Z1035,Z1035⟩,⟨Z1837,Z7837,Z1837,Z1837⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z269 u14 14),(R (R Z6246 u16 16) u80 80),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1147,(R (R Z7344 u16 16) u80 80),Z1147,Z1147⟩,Z2055,Z3491⟩,⟨⟨Z459,Z6813,Z459,Z459⟩,⟨(R u26 Z1324 26),(R Z7448 u28 28),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u45 Z2310 45),Z3826⟩,⟨⟨(R Z749 u16 16),(R Z6981 u64 64),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,Z7655,Z1572,Z1572⟩,(R u113 Z2604 113),Z4869⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5714 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1082 87),(R Z7264 u64 64),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z1879,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R Z323 u23 23),Z6618,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1190 87),(R (R Z7362 u16 16) u80 80),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2082,Z3591⟩,⟨⟨(R u107 Z556 107),(R Z6868 u64 64),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1407,(R Z7485 u64 64),Z1407,Z1407⟩,(R u62 (R u45 Z2332 45) 62),Z4002⟩,⟨⟨(R u26 Z894 26),Z7013,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u127 Z1611 127),(R Z7684 u64 64),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4949 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5279 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z7068,Z989,Z989⟩,⟨Z1662,Z7772,Z1662,Z1662⟩,(R Z2757 u50 50)⟩,⟨⟨Z183,(R (R Z5780 u60 60) u124 124),Z183,Z183⟩,⟨Z1112,(R (R Z7312 u16 16) u80 80),Z1112,Z1112⟩,Z1964,Z3337⟩,⟨⟨Z363,(R (R Z6767 u16 16) u80 80),Z363,Z363⟩,⟨(R Z1225 u23 23),(R (R Z7392 u16 16) u80 80),(R Z1225 u23 23),(R Z1225 u23 23)⟩,(R u43 Z2216 43),Z3680⟩,⟨⟨(R u45 Z631 45),(R (R Z6924 u16 16) u80 80),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1489,(R Z7578 u28 28),Z1489,Z1489⟩,(R (R (R u49 Z2505 49) u50 50) u57 57),(R (R Z4544 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5377,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z7167,Z1023,Z1023⟩,⟨Z1773,Z7809,Z1773,Z1773⟩,(R u127 (R u87 Z2833 87) 127)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5829 u60 60) u102 102) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1135,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1135,Z1135⟩,Z2038,Z3399⟩,⟨⟨Z395,Z6786,Z395,Z395⟩,⟨Z1299,Z7423,Z1299,Z1299⟩,(R u43 Z2249 43),Z3764⟩,⟨⟨(R u78 Z715 78),(R Z6945 u64 64),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u62 Z1523 62),(R Z7633 u28 28),(R u62 Z1523 62),(R u62 Z1523 62)⟩,(R u113 Z2551 113),Z4772⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5500 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,(R Z7192 u28 28),Z1041,Z1041⟩,⟨Z1856,(R Z7845 u64 64),Z1856,Z1856⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 Z275 78),(R (R Z6274 u16 16) u80 80),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1178 87),(R (R Z7348 u16 16) u80 80),(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2059,Z3501⟩,⟨⟨(R u78 Z498 78),Z6824,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1360,Z7454,Z1360,Z1360⟩,(R u109 Z2315 109),Z3854⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6995 u28 28),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1584,Z7662,Z1584,Z1584⟩,(R u113 Z2616 113),(R Z4878 u102 102)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5729 u60 60) u102 102) u124 124),Z141,Z141⟩,⟨Z1096,(R (R Z7295 u16 16) u80 80),Z1096,Z1096⟩,Z1883,(R u127 Z3242 127)⟩,⟨⟨(R u87 Z332 87),Z6678,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1194 87),(R (R Z7366 u16 16) u80 80),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R (R Z2098 u102 102) u120 120),Z3614⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z6880 u64 64),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1444,Z7507,Z1444,Z1444⟩,(R u109 (R u78 Z2362 78) 109),Z4074⟩,⟨⟨(R Z930 u90 90),Z7031,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1615 87),(R (R Z7696 u28 28) u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2688 49),(R (R Z5018 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5289 u60 60) u102 102) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,Z7086,Z995,Z995⟩,⟨(R Z1672 u80 80),(R Z7781 u64 64),(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,⟨⟨Z187,(R (R Z5792 u102 102) u120 120),Z187,Z187⟩,⟨Z1121,(R (R Z7317 u16 16) u80 80),Z1121,Z1121⟩,Z1969,Z3353⟩,⟨⟨Z372,(R (R Z6771 u16 16) u80 80),Z372,Z372⟩,⟨(R u87 Z1232 87),Z7399,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2228 107),Z3686⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z6928 u16 16) u80 80),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1497,(R Z7593 u28 28),Z1497,Z1497⟩,(R u113 Z2509 113),(R (R Z4612 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5409 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,(R (R Z7175 u16 16) u80 80),Z1027,Z1027⟩,⟨Z1781,(R Z7816 u64 64),Z1781,Z1781⟩,Z2846⟩,⟨⟨(R u65 Z232 65),(R (R Z5844 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,(R (R Z7335 u16 16) u80 80),Z1139,Z1139⟩,(R Z2046 u111 111),Z3460⟩,⟨⟨Z402,Z6793,Z402,Z402⟩,⟨(R Z1305 u90 90),Z7429,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u107 Z2272 107),Z3794⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z6961 u28 28),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z7643 u28 28),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,(R u113 Z2558 113),Z4804⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5669 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1065 u23 23),(R Z7217 u28 28),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z1867,Z3105⟩,⟨⟨(R u78 Z287 78),Z6457,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1182 87),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u87 Z1182 87),(R u87 Z1182 87)⟩,Z2063,Z3521⟩,⟨⟨(R u43 Z522 43),(R (R Z6847 u28 28) u64 64),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1383 u28 28),Z7463,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2323 109),Z3873⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7003,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1603 87),Z7673,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R (R Z2649 u50 50) u60 60),(R Z4885 u120 120)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5740 u42 42) u60 60) u124 124),Z159,Z159⟩,⟨Z1100,(R (R Z7299 u16 16) u80 80),Z1100,Z1100⟩,Z1888,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u87 Z340 87),Z6722,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1198 87),(R (R Z7372 u16 16) u80 80),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u45 (R u43 Z2115 43) 45),Z3618⟩,⟨⟨Z593,Z6892,Z593,Z593⟩,⟨(R Z1460 u90 90),Z7532,(R Z1460 u90 90),(R Z1460 u90 90)⟩,Z2435,(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R Z934 u90 90),(R (R Z7054 u16 16) u80 80),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1625,Z7708,Z1625,Z1625⟩,(R u113 Z2713 113),(R (R (R Z5033 u60 60) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5304 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z7138,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7786 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2790⟩,⟨⟨Z191,(R Z5807 u120 120),Z191,Z191⟩,⟨Z1126,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1126,Z1126⟩,Z2018,Z3373⟩,⟨⟨Z380,(R (R Z6776 u16 16) u80 80),Z380,Z380⟩,⟨Z1239,Z7408,Z1239,Z1239⟩,(R u107 Z2233 107),Z3739⟩,⟨⟨(R u109 Z659 109),Z6933,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1514,Z7600,Z1514,Z1514⟩,(R u113 Z2513 113),(R (R (R Z4682 u42 42) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5470 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R (R Z7179 u16 16) u80 80),Z1031,Z1031⟩,⟨(R u107 Z1818 107),(R Z7831 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2853⟩,⟨⟨Z247,(R (R (R Z5863 u60 60) u120 120) u124 124),Z247,Z247⟩,⟨Z1143,(R (R Z7339 u16 16) u80 80),Z1143,Z1143⟩,Z2050,Z3465⟩,⟨⟨(R u65 Z434 65),Z6801,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u58 (R u26 Z1314 26) 58),Z7435,(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,(R u45 Z2299 45),Z3816⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R Z6972 u28 28),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u78 Z1548 78),(R (R Z7651 u28 28) u64 64),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u49 Z2579 49),(R (R Z4846 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5699 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1071 87),(R Z7237 u64 64),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z1875,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z305,Z6478,Z305,Z305⟩,⟨(R u87 Z1186 87),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2067,Z3546⟩,⟨⟨(R u107 Z547 107),Z6852,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1391,(R Z7478 u64 64),Z1391,Z1391⟩,(R u109 Z2327 109),Z3878⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7008 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z7678,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,(R (R Z2675 u120 120) u124 124),(R (R (R Z4898 u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨Z173,(R Z5761 u102 102),Z173,Z173⟩,⟨Z1104,(R (R Z7303 u16 16) u80 80),Z1104,Z1104⟩,(R u45 Z1899 45),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u87 Z346 87),(R (R Z6732 u16 16) u80 80),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1215,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1215,Z1215⟩,(R u109 (R u107 Z2141 107) 109),Z3633⟩,⟨⟨Z607,(R Z6916 u64 64),Z607,Z607⟩,⟨(R (R Z1465 u90 90) u124 124),Z7541,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R (R Z2459 u16 16) u64 64),Z4326⟩,⟨⟨(R u87 Z967 87),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7734 u28 28),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2720 113),(R (R (R Z5051 u60 60) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5255 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z980 87),(R (R Z7064 u16 16) u80 80),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1656,(R (R Z7762 u28 28) u64 64),Z1656,Z1656⟩,(R u62 Z2749 62)⟩,⟨⟨Z178,(R Z5770 u120 120),Z178,Z178⟩,⟨Z1109,(R (R Z7309 u16 16) u80 80),Z1109,Z1109⟩,Z1956,Z3325⟩,⟨⟨Z357,(R (R Z6764 u16 16) u80 80),Z357,Z357⟩,⟨Z1220,(R (R Z7388 u16 16) u80 80),Z1220,Z1220⟩,(R Z2206 u122 122),Z3654⟩,⟨⟨(R Z616 u80 80),(R (R Z6921 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1477,Z7569,Z1477,Z1477⟩,(R (R Z2483 u80 80) u111 111),(R (R Z4504 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5374 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R Z7157 u64 64),Z1018,Z1018⟩,⟨(R Z1754 u50 50),(R Z7793 u64 64),(R Z1754 u50 50),(R Z1754 u50 50)⟩,(R u127 (R u87 Z2828 87) 127)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5820 u60 60) u102 102) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1132,(R (R Z7327 u16 16) u80 80),Z1132,Z1132⟩,Z2028,Z3390⟩,⟨⟨Z389,(R Z6783 u28 28),Z389,Z389⟩,⟨(R u26 Z1255 26),Z7418,(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R (R u107 Z2241 107) u111 111),Z3761⟩,⟨⟨(R u78 Z703 78),Z6941,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1519,(R Z7626 u64 64),Z1519,Z1519⟩,(R u113 Z2518 113),(R (R (R Z4712 u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5495 u42 42) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1037,Z1037⟩,⟨Z1849,(R Z7839 u64 64),Z1849,Z1849⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z271 u14 14),(R (R (R Z6254 u16 16) u28 28) u80 80),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 Z1175 87),(R (R Z7345 u16 16) u80 80),(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2056,Z3495⟩,⟨⟨(R u78 Z486 78),Z6814,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u58 (R u26 Z1325 26) 58),(R Z7449 u28 28),(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,(R u45 Z2311 45),Z3827⟩,⟨⟨Z750,Z6983,Z750,Z750⟩,⟨Z1573,Z7656,Z1573,Z1573⟩,(R u113 Z2605 113),Z4871⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5722 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1083 87),(R Z7289 u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z1880,(R u127 Z3238 127)⟩,⟨⟨Z328,Z6637,Z328,Z328⟩,⟨(R u87 Z1191 87),(R (R Z7363 u16 16) u80 80),(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2084,Z3593⟩,⟨⟨(R u107 Z557 107),(R Z6873 u64 64),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1408,(R Z7487 u64 64),Z1408,Z1408⟩,(R u62 (R u45 Z2337 45) 62),Z4006⟩,⟨⟨(R Z906 u50 50),(R Z7021 u64 64),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u87 Z1612 87),(R Z7686 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R (R Z2680 u120 120) u124 124),(R (R Z4963 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5282 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,Z7075,Z990,Z990⟩,⟨Z1664,(R Z7775 u64 64),Z1664,Z1664⟩,(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,⟨⟨Z184,(R (R (R Z5783 u60 60) u120 120) u124 124),Z184,Z184⟩,⟨Z1113,(R (R Z7314 u16 16) u80 80),Z1113,Z1113⟩,Z1965,Z3339⟩,⟨⟨Z365,(R (R Z6768 u16 16) u80 80),Z365,Z365⟩,⟨(R u87 Z1228 87),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u43 Z2222 43),Z3682⟩,⟨⟨(R u45 Z633 45),(R (R Z6925 u16 16) u80 80),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1491,Z7579,Z1491,Z1491⟩,(R u113 Z2506 113),(R (R Z4578 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5387 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1024,(R Z7169 u64 64),Z1024,Z1024⟩,⟨(R Z1778 u102 102),(R Z7811 u64 64),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2841⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5832 u60 60) u102 102) u120 120) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1136,(R (R Z7332 u16 16) u80 80),Z1136,Z1136⟩,Z2041,Z3432⟩,⟨⟨Z398,Z6788,Z398,Z398⟩,⟨(R Z1301 u90 90),(R Z7424 u28 28),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u43 Z2251 43),Z3765⟩,⟨⟨(R u78 Z716 78),Z6950,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1524 26),Z7634,(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u113 Z2552 113),(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5503 u60 60) u120 120) u124 124),Z87,Z87⟩,⟨Z1042,Z7198,Z1042,Z1042⟩,⟨Z1862,(R Z7847 u64 64),Z1862,Z1862⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z276,(R (R Z6278 u16 16) u80 80),Z276,Z276⟩,⟨(R u87 Z1179 87),(R (R Z7349 u16 16) u80 80),(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2060,Z3506⟩,⟨⟨(R u78 Z503 78),(R Z6828 u64 64),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1371,Z7456,Z1371,Z1371⟩,(R u109 Z2316 109),Z3861⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6997 u28 28),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u87 Z1600 87),Z7663,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2617 113),(R (R Z4879 u102 102) u120 120)⟩⟩,⟨⟨⟨Z146,Z5733,Z146,Z146⟩,⟨Z1097,(R (R Z7296 u16 16) u80 80),Z1097,Z1097⟩,Z1885,(R u127 Z3244 127)⟩,⟨⟨(R u87 Z334 87),Z6690,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1195 87),(R (R Z7367 u16 16) u80 80),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R (R Z2099 u102 102) u120 120),Z3615⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z6882 u64 64),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1445,(R Z7511 u64 64),Z1445,Z1445⟩,(R u45 (R u43 Z2383 43) 45),Z4078⟩,⟨⟨(R Z931 u90 90),(R Z7033 u64 64),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z7697,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,(R u49 Z2694 49),(R (R Z5026 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5293,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z996,Z7109,Z996,Z996⟩,⟨(R Z1675 u80 80),Z7782,(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z188,(R (R (R Z5793 u60 60) u102 102) u124 124),Z188,Z188⟩,⟨Z1122,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1122,Z1122⟩,Z1996,Z3357⟩,⟨⟨(R Z377 u16 16),(R (R Z6773 u16 16) u80 80),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1233 87),Z7402,(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u107 Z2229 107),Z3688⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z6929 u16 16) u80 80),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1501,(R (R Z7596 u28 28) u64 64),Z1501,Z1501⟩,(R u113 Z2510 113),(R Z4630 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,(R (R Z7176 u16 16) u80 80),Z1028,Z1028⟩,⟨(R Z1782 u102 102),(R Z7822 u64 64),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2847⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,(R (R Z7336 u16 16) u80 80),Z1140,Z1140⟩,(R Z2047 u111 111),Z3462⟩,⟨⟨(R Z403 u80 80),Z6794,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1306,Z7430,Z1306,Z1306⟩,(R u107 Z2273 107),Z3799⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z6962,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u62 Z1534 62),(R Z7646 u28 28),(R u62 Z1534 62),(R u62 Z1534 62)⟩,(R Z2574 u122 122),(R (R Z4810 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5677 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1067,Z7223,Z1067,Z1067⟩,Z1869,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u78 Z290 78),Z6459,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1183 87),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2064,Z3524⟩,⟨⟨(R u43 Z531 43),Z6849,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1384 u28 28),Z7471,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u109 Z2324 109),Z3874⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7004,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,Z7674,Z1604,Z1604⟩,(R Z2651 u50 50),(R (R (R Z4891 u42 42) u60 60) u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z5744 u60 60) u124 124),Z161,Z161⟩,⟨Z1101,(R (R Z7300 u16 16) u80 80),Z1101,Z1101⟩,Z1889,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u87 Z342 87),Z6723,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1199 87),(R (R Z7373 u16 16) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u109 (R u107 Z2129 107) 109),Z3619⟩,⟨⟨Z594,Z6893,Z594,Z594⟩,⟨(R (R Z1461 u90 90) u124 124),Z7533,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R Z2456 u64 64),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R Z958 u23 23),(R (R Z7055 u16 16) u80 80),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1627,(R Z7722 u64 64),Z1627,Z1627⟩,(R u113 Z2714 113),(R (R Z5039 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z7139,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7787,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2793⟩,⟨⟨Z192,(R (R Z5808 u60 60) u124 124),Z192,Z192⟩,⟨Z1127,(R (R Z7323 u16 16) u80 80),Z1127,Z1127⟩,Z2020,Z3375⟩,⟨⟨Z382,(R (R (R Z6778 u16 16) u64 64) u80 80),Z382,Z382⟩,⟨Z1241,Z7411,Z1241,Z1241⟩,(R u107 Z2234 107),Z3756⟩,⟨⟨(R u109 Z660 109),Z6934,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1515,Z7601,Z1515,Z1515⟩,(R u113 Z2514 113),(R (R (R Z4684 u42 42) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5478 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z7180 u16 16) u80 80),Z1032,Z1032⟩,⟨(R u107 Z1819 107),Z7833,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2856⟩,⟨⟨Z251,Z6174,Z251,Z251⟩,⟨Z1144,(R (R Z7340 u16 16) u80 80),Z1144,Z1144⟩,Z2051,Z3467⟩,⟨⟨(R u65 Z437 65),Z6802,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1315 26),Z7440,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u45 Z2300 45),Z3817⟩,⟨⟨(R Z746 u16 16),Z6973,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u78 Z1553 78),Z7652,(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u49 Z2588 49),(R (R Z4856 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1072 87),(R Z7238 u28 28),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z1876,(R u109 Z3150 109)⟩,⟨⟨Z309,Z6482,Z309,Z309⟩,⟨(R u87 Z1187 87),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2068,Z3572⟩,⟨⟨(R u107 Z548 107),(R Z6855 u64 64),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1394,Z7479,Z1394,Z1394⟩,(R (R u109 Z2328 109) u111 111),Z3881⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7010,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1608 127),Z7679,(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R (R Z2676 u120 120) u124 124),Z4928⟩⟩,⟨⟨⟨Z174,(R Z5763 u102 102),Z174,Z174⟩,⟨Z1105,(R (R Z7304 u16 16) u80 80),Z1105,Z1105⟩,(R u109 Z1931 109),(R u127 Z3300 127)⟩,⟨⟨Z348,Z6733,Z348,Z348⟩,⟨Z1216,(R (R Z7383 u16 16) u80 80),Z1216,Z1216⟩,Z2196,Z3635⟩,⟨⟨Z611,(R (R Z6917 u16 16) u80 80),Z611,Z611⟩,⟨Z1466,Z7558,Z1466,Z1466⟩,(R (R Z2460 u16 16) u64 64),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u87 Z968 87),(R (R Z7059 u16 16) u80 80),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7736 u28 28),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2726 113),Z5198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5265 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z981 87),(R (R Z7065 u16 16) u80 80),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1658,(R Z7763 u28 28),Z1658,Z1658⟩,Z2750⟩,⟨⟨Z181,(R (R Z5771 u60 60) u124 124),Z181,Z181⟩,⟨Z1110,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1110,Z1110⟩,Z1959,Z3327⟩,⟨⟨Z359,(R (R Z6765 u16 16) u80 80),Z359,Z359⟩,⟨Z1221,(R (R Z7389 u16 16) u80 80),Z1221,Z1221⟩,(R u43 Z2213 43),Z3658⟩,⟨⟨(R Z617 u80 80),(R (R (R Z6922 u16 16) u28 28) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1487,Z7574,Z1487,Z1487⟩,(R (R Z2484 u80 80) u111 111),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,(R Z7162 u64 64),Z1019,Z1019⟩,⟨(R (R Z1755 u42 42) u50 50),(R Z7795 u64 64),(R (R Z1755 u42 42) u50 50),(R (R Z1755 u42 42) u50 50)⟩,(R u127 Z2830 127)⟩,⟨⟨(R u1 Z206 1),(R (R (R (R Z5825 u42 42) u60 60) u102 102) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1133,(R (R Z7328 u16 16) u80 80),Z1133,Z1133⟩,Z2029,Z3395⟩,⟨⟨Z391,Z6784,Z391,Z391⟩,⟨Z1292,Z7419,Z1292,Z1292⟩,Z2242,Z3762⟩,⟨⟨(R u78 Z705 78),Z6942,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u26 Z1520 26),(R Z7629 u64 64),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u113 Z2521 113),Z4742⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5496 u42 42) u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,Z7189,Z1038,Z1038⟩,⟨Z1850,(R Z7841 u64 64),Z1850,Z1850⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z272 u14 14),(R (R Z6258 u16 16) u80 80),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1176 87),(R (R Z7346 u16 16) u80 80),(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2057,Z3498⟩,⟨⟨(R u78 Z492 78),(R Z6819 u28 28),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u58 (R u26 Z1326 26) 58),(R (R Z7452 u28 28) u64 64),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,(R u45 Z2312 45),Z3829⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6991 u64 64),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1575,Z7657,Z1575,Z1575⟩,(R u113 Z2613 113),(R Z4872 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5727 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1093,(R (R Z7293 u16 16) u80 80),Z1093,Z1093⟩,Z1881,(R u127 Z3239 127)⟩,⟨⟨(R u87 Z329 87),Z6673,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1192 87),(R (R Z7364 u16 16) u80 80),(R u87 Z1192 87),(R u87 Z1192 87)⟩,Z2093,Z3595⟩,⟨⟨(R u107 Z558 107),Z6875,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1411,Z7492,Z1411,Z1411⟩,(R u109 Z2356 109),(R (R Z4038 u60 60) u124 124)⟩,⟨⟨Z921,(R Z7026 u64 64),Z921,Z921⟩,⟨(R u127 (R u87 Z1613 87) 127),(R Z7688 u28 28),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,Z2681,(R (R Z4999 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5285 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z7079,Z992,Z992⟩,⟨Z1666,Z7776,Z1666,Z1666⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z185,(R Z5789 u102 102),Z185,Z185⟩,⟨Z1114,(R (R Z7315 u16 16) u80 80),Z1114,Z1114⟩,Z1966,Z3351⟩,⟨⟨Z366,(R (R (R Z6769 u16 16) u28 28) u80 80),Z366,Z366⟩,⟨(R u87 Z1229 87),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u43 Z2223 43),Z3683⟩,⟨⟨(R u45 Z634 45),(R (R Z6926 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1493,Z7584,Z1493,Z1493⟩,(R u113 Z2507 113),(R (R Z4580 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5403 u42 42),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R (R Z7173 u16 16) u80 80),Z1025,Z1025⟩,⟨(R Z1779 u102 102),Z7812,(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2843⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5840 u42 42) u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1137,Z1137⟩,(R Z2043 u111 111),Z3434⟩,⟨⟨(R Z400 u80 80),Z6789,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1302 u90 90),Z7425,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u107 Z2269 107),Z3773⟩,⟨⟨(R u78 Z717 78),(R Z6958 u64 64),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z7639,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,(R u113 Z2554 113),Z4789⟩⟩,⟨⟨⟨Z88,(R (R Z5660 u60 60) u124 124),Z88,Z88⟩,⟨(R Z1063 u23 23),(R Z7201 u64 64),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1864,(R Z7850 u64 64),Z1864,Z1864⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u78 Z281 78),Z6302,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1180 87),(R (R Z7350 u16 16) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2061,Z3517⟩,⟨⟨(R Z509 u90 90),(R Z6839 u28 28),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1381 u28 28),Z7457,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2317 109),Z3866⟩,⟨⟨(R Z776 u111 111),(R (R Z7000 u28 28) u64 64),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1601,Z7664,Z1601,Z1601⟩,Z2628,(R (R (R Z4880 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨Z152,(R Z5734 u120 120),Z152,Z152⟩,⟨Z1098,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1098,Z1098⟩,Z1886,(R u127 Z3246 127)⟩,⟨⟨Z335,(R (R Z6715 u16 16) u80 80),Z335,Z335⟩,⟨(R u87 Z1196 87),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R Z2100 u120 120),Z3616⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z6885 u16 16) u80 80),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1447,(R Z7522 u28 28),Z1447,Z1447⟩,(R u45 (R u43 Z2393 43) 45),(R Z4106 u120 120)⟩,⟨⟨Z932,(R Z7035 u64 64),Z932,Z932⟩,⟨(R u127 Z1617 127),Z7701,(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u113 Z2708 113),(R Z5029 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5295 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R Z7117 u64 64),Z999,Z999⟩,⟨(R Z1676 u80 80),Z7783,(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,⟨⟨Z189,(R Z5798 u120 120),Z189,Z189⟩,⟨Z1124,(R (R Z7320 u16 16) u80 80),Z1124,Z1124⟩,Z2006,Z3359⟩,⟨⟨(R Z378 u16 16),(R (R Z6774 u16 16) u80 80),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1235 87),Z7403,(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u107 Z2230 107),Z3733⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1510,Z7598,Z1510,Z1510⟩,(R u113 Z2511 113),(R (R (R Z4640 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5451 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,(R (R Z7177 u16 16) u80 80),Z1029,Z1029⟩,⟨(R u43 Z1789 43),(R Z7826 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2850⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5854 u42 42) u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z7337 u16 16) u80 80),Z1141,Z1141⟩,(R Z2048 u111 111),Z3463⟩,⟨⟨(R Z404 u80 80),Z6797,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1312 26),(R Z7433 u64 64),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u107 Z2275 107),Z3800⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z6967,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z7647 u28 28),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,Z2575,Z4838⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5688,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),(R Z7226 u64 64),(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z1870,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R Z296 u102 102),Z6474,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1184 87),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2065,Z3525⟩,⟨⟨(R u107 Z542 107),Z6850,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1387,(R Z7473 u64 64),Z1387,Z1387⟩,(R u109 Z2325 109),Z3875⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7005,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1605 127),Z7675,(R u127 Z1605 127),(R u127 Z1605 127)⟩,Z2664,(R Z4894 u120 120)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5747 u60 60) u120 120) u124 124),Z164,Z164⟩,⟨Z1102,(R (R Z7301 u16 16) u80 80),Z1102,Z1102⟩,(R u45 Z1892 45),(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R u87 Z343 87),Z6724,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1200 87),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u109 (R u107 Z2139 107) 109),Z3620⟩,⟨⟨Z599,(R Z6900 u64 64),Z599,Z599⟩,⟨(R (R Z1462 u90 90) u124 124),Z7534,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R Z2457 u16 16),Z4270⟩,⟨⟨(R Z959 u23 23),(R (R Z7056 u16 16) u80 80),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z7729 u64 64),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u113 Z2718 113),(R (R (R Z5044 u42 42) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5324 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,Z7140,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7788,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2809 u23 23) u63 63)⟩,⟨⟨Z193,(R (R (R Z5811 u60 60) u120 120) u124 124),Z193,Z193⟩,⟨Z1128,(R (R Z7324 u16 16) u80 80),Z1128,Z1128⟩,Z2023,Z3378⟩,⟨⟨Z383,Z6779,Z383,Z383⟩,⟨Z1244,Z7412,Z1244,Z1244⟩,(R u107 Z2238 107),Z3758⟩,⟨⟨(R u109 Z663 109),(R Z6936 u28 28),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1516,(R Z7604 u64 64),Z1516,Z1516⟩,(R u113 Z2515 113),(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5483 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1033,(R (R Z7181 u16 16) u80 80),Z1033,Z1033⟩,⟨(R u107 Z1828 107),Z7834,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2859⟩,⟨⟨Z263,(R (R Z6234 u16 16) u80 80),Z263,Z263⟩,⟨Z1145,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1145,Z1145⟩,Z2052,Z3488⟩,⟨⟨(R u65 Z440 65),Z6803,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u58 (R u26 Z1316 26) 58),(R Z7443 u64 64),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,(R u45 Z2301 45),Z3818⟩,⟨⟨(R Z747 u16 16),Z6978,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u78 Z1559 78),Z7653,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2602 113),(R (R Z4865 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5709 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1076,(R Z7247 u64 64),Z1076,Z1076⟩,Z1877,(R u109 Z3151 109)⟩,⟨⟨Z315,Z6610,Z315,Z315⟩,⟨(R u87 Z1188 87),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2069,Z3575⟩,⟨⟨(R u107 Z551 107),Z6857,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1395,Z7480,Z1395,Z1395⟩,Z2329,(R (R Z3962 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7011,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1609 87),(R Z7681 u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R Z2677 u120 120),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z5764 u102 102) u120 120),Z175,Z175⟩,⟨Z1106,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1106,Z1106⟩,(R Z1939 u102 102),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z353,Z6740,Z353,Z353⟩,⟨Z1217,(R (R Z7384 u16 16) u80 80),Z1217,Z1217⟩,(R Z2202 u122 122),Z3639⟩,⟨⟨(R Z612 u80 80),(R (R Z6918 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1467,(R Z7563 u64 64),Z1467,Z1467⟩,Z2475,(R (R Z4360 u60 60) u124 124)⟩,⟨⟨(R u87 Z969 87),(R (R Z7060 u16 16) u80 80),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z7740 u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2734,(R (R Z5205 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5274 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(R (R (R Z7067 u16 16) u64 64) u80 80),Z986,Z986⟩,⟨Z1660,(R (R Z7765 u28 28) u64 64),Z1660,Z1660⟩,(R u62 Z2754 62)⟩,⟨⟨Z182,(R (R (R Z5776 u42 42) u60 60) u124 124),Z182,Z182⟩,⟨Z1111,(R (R Z7311 u16 16) u80 80),Z1111,Z1111⟩,Z1962,Z3328⟩,⟨⟨Z360,(R (R Z6766 u16 16) u80 80),Z360,Z360⟩,⟨(R Z1223 u23 23),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u43 Z2214 43),Z3672⟩,⟨⟨Z618,(R (R Z6923 u16 16) u80 80),Z618,Z618⟩,⟨Z1488,(R Z7577 u64 64),Z1488,Z1488⟩,(R (R Z2485 u80 80) u111 111),(R (R Z4542 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5376 u42 42),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1020,(R Z7166 u64 64),Z1020,Z1020⟩,⟨Z1772,Z7808,Z1772,Z1772⟩,(R u127 (R u87 Z2831 87) 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z5828 u102 102) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1134,(R (R Z7329 u16 16) u80 80),Z1134,Z1134⟩,Z2032,Z3397⟩,⟨⟨Z392,Z6785,Z392,Z392⟩,⟨Z1293,(R Z7422 u64 64),Z1293,Z1293⟩,(R u43 Z2247 43),Z3763⟩,⟨⟨(R u78 Z714 78),Z6943,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1521,(R Z7631 u64 64),Z1521,Z1521⟩,(R u113 Z2549 113),(R (R Z4748 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5499 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1040,Z7190,Z1040,Z1040⟩,⟨Z1853,Z7843,Z1853,Z1853⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R Z273 u14 14),(R (R Z6270 u16 16) u80 80),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1177 87),(R (R Z7347 u16 16) u80 80),(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2058,Z3500⟩,⟨⟨(R u78 Z496 78),Z6820,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u58 (R u26 Z1327 26) 58),Z7453,(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,(R u109 Z2314 109),Z3830⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6992 u28 28),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1578,(R Z7659 u64 64),Z1578,Z1578⟩,(R u113 Z2614 113),(R Z4876 u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z5728 u102 102) u120 120),Z139,Z139⟩,⟨Z1095,(R (R Z7294 u16 16) u80 80),Z1095,Z1095⟩,Z1882,(R u127 Z3241 127)⟩,⟨⟨Z331,Z6674,Z331,Z331⟩,⟨(R u87 Z1193 87),(R (R Z7365 u16 16) u80 80),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R (R Z2096 u102 102) u120 120),Z3613⟩,⟨⟨Z565,(R Z6877 u64 64),Z565,Z565⟩,⟨Z1412,Z7496,Z1412,Z1412⟩,(R u109 (R u78 Z2359 78) 109),(R (R Z4040 u60 60) u124 124)⟩,⟨⟨Z922,(R Z7030 u64 64),Z922,Z922⟩,⟨(R u127 Z1614 127),(R Z7693 u28 28),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u49 Z2682 49),(R (R Z5009 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5288 u102 102) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R Z7081 u64 64),Z993,Z993⟩,⟨Z1669,Z7777,Z1669,Z1669⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z186,(R Z5791 u102 102),Z186,Z186⟩,⟨Z1115,(R (R Z7316 u16 16) u80 80),Z1115,Z1115⟩,Z1967,Z3352⟩,⟨⟨Z369,(R (R Z6770 u16 16) u80 80),Z369,Z369⟩,⟨(R u87 Z1230 87),Z7398,(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u43 Z2224 43),Z3684⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z6927 u16 16) u80 80),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1494,(R Z7588 u28 28),Z1494,Z1494⟩,(R u113 Z2508 113),(R (R Z4610 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5405 u42 42) u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1026,(R (R Z7174 u16 16) u80 80),Z1026,Z1026⟩,⟨(R Z1780 u102 102),(R Z7814 u64 64),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2844⟩,⟨⟨(R u65 Z231 65),(R Z5843 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1138,(R (R Z7334 u16 16) u80 80),Z1138,Z1138⟩,(R Z2044 u111 111),Z3439⟩,⟨⟨(R Z401 u80 80),Z6790,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1304 u90 90),Z7427,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2270 107),Z3793⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z6959,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u26 Z1530 26),(R Z7642 u64 64),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u113 Z2555 113),(R (R Z4796 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5664 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1064 u23 23),Z7215,(R Z1064 u23 23),(R Z1064 u23 23)⟩,Z1866,(R u107 Z3045 107)⟩,⟨⟨(R u78 Z284 78),Z6306,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1181 87),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2062,Z3519⟩,⟨⟨(R u43 Z519 43),(R Z6843 u28 28),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1382 u28 28),(R Z7460 u64 64),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2322 109),Z3868⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7002,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 Z1602 127),(R Z7672 u64 64),(R u127 Z1602 127),(R u127 Z1602 127)⟩,Z2647,Z4884⟩⟩,⟨⟨⟨Z158,(R (R Z5735 u60 60) u124 124),Z158,Z158⟩,⟨Z1099,(R (R Z7298 u16 16) u80 80),Z1099,Z1099⟩,Z1887,(R u127 Z3248 127)⟩,⟨⟨(R u87 Z336 87),Z6716,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1197 87),(R (R Z7371 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R (R Z2101 u102 102) u120 120),Z3617⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6886,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1456,(R (R Z7530 u28 28) u64 64),Z1456,Z1456⟩,(R u45 (R u43 Z2395 43) 45),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R Z933 u90 90),(R (R Z7053 u16 16) u80 80),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z7704 u64 64),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,(R u113 Z2712 113),(R (R Z5032 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5300 u42 42) u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,(R (R Z7136 u28 28) u64 64),Z1001,Z1001⟩,⟨Z1678,Z7784,Z1678,Z1678⟩,Z2787⟩,⟨⟨Z190,(R (R (R Z5804 u42 42) u60 60) u124 124),Z190,Z190⟩,⟨Z1125,(R (R Z7321 u16 16) u80 80),Z1125,Z1125⟩,Z2017,Z3372⟩,⟨⟨(R Z379 u16 16),(R (R Z6775 u16 16) u80 80),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1238,Z7406,Z1238,Z1238⟩,(R u107 Z2232 107),Z3735⟩,⟨⟨(R u109 Z657 109),Z6932,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1513,Z7599,Z1513,Z1513⟩,(R u113 Z2512 113),(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5461 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1030,Z1030⟩,⟨(R u107 Z1815 107),(R Z7829 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2852⟩,⟨⟨Z244,(R (R (R (R Z5857 u42 42) u60 60) u120 120) u124 124),Z244,Z244⟩,⟨Z1142,(R (R Z7338 u16 16) u80 80),Z1142,Z1142⟩,Z2049,Z3464⟩,⟨⟨(R Z405 u80 80),Z6798,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u26 Z1313 26),(R Z7434 u28 28),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u107 Z2277 107),Z3810⟩,⟨⟨(R u78 Z722 78),(R Z6970 u64 64),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1547,(R Z7648 u28 28),Z1547,Z1547⟩,(R u49 Z2576 49),Z4840⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5695 u42 42) u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),Z7234,(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z1874,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z300,Z6477,Z300,Z300⟩,⟨(R u87 Z1185 87),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2066,Z3528⟩,⟨⟨(R u107 Z545 107),Z6851,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1388,Z7476,Z1388,Z1388⟩,(R u109 Z2326 109),Z3877⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7006,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1606 87),(R Z7677 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2670,(R (R Z4895 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,(R (R Z5758 u60 60) u124 124),Z172,Z172⟩,⟨Z1103,(R (R Z7302 u16 16) u80 80),Z1103,Z1103⟩,(R u45 Z1898 45),(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u87 Z345 87),(R Z6730 u64 64),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1201,(R (R Z7379 u16 16) u80 80),Z1201,Z1201⟩,(R u109 (R u107 Z2140 107) 109),Z3632⟩,⟨⟨Z605,(R (R Z6901 u16 16) u80 80),Z605,Z605⟩,⟨(R (R Z1463 u90 90) u124 124),Z7535,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R (R Z2458 u16 16) u64 64),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨Z960,(R (R Z7057 u16 16) u80 80),Z960,Z960⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7733 u28 28),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u113 Z2719 113),(R (R Z5048 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5360 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1016,(R Z7144 u64 64),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7790 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2810 u23 23)⟩,⟨⟨Z194,(R Z5818 u102 102),Z194,Z194⟩,⟨Z1129,(R (R Z7325 u16 16) u80 80),Z1129,Z1129⟩,Z2025,Z3382⟩,⟨⟨Z385,Z6780,Z385,Z385⟩,⟨(R Z1253 u120 120),(R Z7413 u28 28),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u107 Z2239 107),Z3759⟩,⟨⟨(R u109 Z664 109),Z6937,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1517,Z7608,Z1517,Z1517⟩,(R u113 Z2516 113),(R (R Z4700 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5485 u60 60) u102 102) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1034,(R (R Z7183 u16 16) u80 80),Z1034,Z1034⟩,⟨Z1833,(R Z7836 u64 64),Z1833,Z1833⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z268 u14 14),(R (R Z6242 u16 16) u80 80),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1146,(R (R (R Z7343 u16 16) u28 28) u80 80),Z1146,Z1146⟩,Z2053,Z3489⟩,⟨⟨Z455,Z6809,Z455,Z455⟩,⟨(R u58 (R u26 Z1317 26) 58),(R Z7444 u28 28),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,(R u45 Z2309 45),Z3825⟩,⟨⟨(R Z748 u16 16),Z6979,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1567 u90 90) u126 126),Z7654,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u113 Z2603 113),(R Z4868 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1077,(R (R Z7256 u28 28) u64 64),Z1077,Z1077⟩,Z1878,(R u62 (R u58 Z3176 58) 62)⟩,⟨⟨Z318,Z6614,Z318,Z318⟩,⟨(R u87 Z1189 87),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2080,Z3589⟩,⟨⟨(R u107 Z554 107),Z6858,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1401,(R Z7482 u64 64),Z1401,Z1401⟩,(R u45 Z2331 45),Z3974⟩,⟨⟨Z883,Z7012,Z883,Z883⟩,⟨Z1610,Z7682,Z1610,Z1610⟩,(R Z2678 u124 124),Z4942⟩⟩,⟨⟨⟨Z176,(R (R (R Z5765 u60 60) u102 102) u124 124),Z176,Z176⟩,⟨Z1107,(R (R Z7307 u16 16) u80 80),Z1107,Z1107⟩,Z1950,Z3318⟩,⟨⟨Z354,(R Z6747 u64 64),Z354,Z354⟩,⟨Z1218,(R (R Z7385 u16 16) u80 80),Z1218,Z1218⟩,Z2203,Z3641⟩,⟨⟨(R Z613 u80 80),(R (R Z6919 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1468,Z7567,Z1468,Z1468⟩,Z2478,Z4470⟩,⟨⟨Z970,(R (R Z7062 u16 16) u80 80),Z970,Z970⟩,⟨Z1652,(R (R Z7753 u28 28) u64 64),Z1652,Z1652⟩,(R u62 Z2742 62),(R (R Z5219 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20502 ok20502)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s33733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 864785690750451740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 765699906710355976) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 1099005864239333480) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 79791760605864921497911300) (lf 878296496611885096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723149) (lf 1117004865827602462) (lf 59927477723149) (lf 59927477723149)) (node (lf 102762974726248130400632852) (lf 6936741460621285212172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543862660726840)) (node (node (lf 5301739535) (lf 900799095143366672) (lf 5301739535) (lf 5301739535)) (node (lf 135252682408102) (lf 9150593961442522431532) (lf 135252682408102) (lf 135252682408102)) (node (lf 1810635) (lf 792727002838024212) (lf 1810635) (lf 1810635)) (lf 3490065)) (node (node (lf 1237127) (lf 864774695634059288) (lf 1237127) (lf 1237127)) (node (lf 175926223028284) (lf 130856850145294) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 13154648132) (lf 7315693637) (lf 7315693637)) (lf 3457357))) (node (node (node (lf 1597579) (lf 878307490654584856) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 927851479636181020) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601103884) (lf 6936723444023752441864) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131407344877774) (lf 127555966140476) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 6198790635083801870468) (lf 900827140743299136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709976289488486540) (lf 9150359772062875484200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 581655) (lf 107761535320076) (lf 581655) (lf 581655)) (lf 16980599027)) (node (node (lf 149534722342920) (lf 7379454313390888255504) (lf 149534722342920) (lf 149534722342920)) (node (lf 16711688377) (lf 9150512907644345892928) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 1098968479770247204) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 101715631349897) (lf 7600833261072361553944) (lf 101715631349897) (lf 101715631349897)) (node (lf 1614019) (lf 1826976) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 93469494558756) (lf 7047274535) (lf 7047274535)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 107215269134364) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 1135023662652096540) (lf 128104447402121) (lf 128104447402121)) (node (lf 183623744045070) (lf 6051171644292049518604) (lf 183623744045070) (lf 183623744045070)) (lf 13724936101522781798484)) (node (node (lf 13624270987) (lf 1117004865827602499) (lf 13624270987) (lf 13624270987)) (node (lf 105564995944616) (lf 9150503887250951602216) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510288981) (lf 1044923084010487822) (lf 6510288981) (lf 6510288981)) (lf 139104664527069)) (node (node (lf 10805715085) (lf 7600923328666862616592) (lf 10805715085) (lf 10805715085)) (node (lf 12819194011) (lf 7822347340931912024140) (lf 12819194011) (lf 12819194011)) (node (lf 193520556802136) (lf 1062942981286101034) (lf 193520556802136) (lf 193520556802136)) (lf 3391789)) (node (node (lf 10478020865789331144716) (lf 7822338305145354944536) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412670170696942895236) (lf 1728688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 1044931881714122790) (lf 66527500509225) (lf 66527500509225)) (lf 3375473))) (node (node (node (lf 10134560903) (lf 109962102112286) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 927836086473162782) (lf 1400875) (lf 1400875)) (node (lf 15101141137) (lf 846764700271607820) (lf 15101141137) (lf 15101141137)) (lf 9298276040563618513108)) (node (node (lf 81000834017453136398098436) (lf 1135030264486920288) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16443220117) (lf 7600959372857044434988) (lf 16443220117) (lf 16443220117)) (node (lf 15101272217) (lf 103363622961166) (lf 15101272217) (lf 15101272217)) (lf 3293443)) (node (node (lf 10182728842672787832836) (lf 9150593946049359642640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980123837) (lf 950362884595482632) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 882806692772347960) (lf 1876131) (lf 1876131)) (lf 3522881)) (node (node (lf 123158188531864) (lf 109955994861596) (lf 123158188531864) (lf 123158188531864)) (node (lf 12101532535098123534404) (lf 15570985064) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040960235) (lf 107763548586026) (lf 16040960235) (lf 16040960235)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 107212047613968) (lf 155659) (lf 155659)) (node (lf 15369314469) (lf 954857684640038940) (lf 15369314469) (lf 15369314469)) (node (lf 15772262603) (lf 846764700003172360) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 1949872) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84122371432583) (lf 1008913530189774888) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577771) (lf 1135020364117164062) (lf 130304007577771) (lf 130304007577771)) (node (lf 134705007206549) (lf 882802293383659532) (lf 134705007206549) (lf 134705007206549)) (lf 136905641238713)) (node (node (lf 5301854223) (lf 1008885487810871312) (lf 5301854223) (lf 5301854223)) (node (lf 1515577) (lf 7600959383852160712768) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 103364025614356) (lf 1826971) (lf 1826971)) (lf 3277077)) (node (node (lf 10330428896601853558792) (lf 1008889885857398808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691389105) (lf 950362885400789012) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778560549) (lf 15570567272) (lf 6778560549) (lf 6778560549)) (lf 3440975))) (node (node (node (lf 1089541) (lf 954870333587488792) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 1135017065582231580) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738501) (lf 1062946278210371592) (lf 14832738501) (lf 14832738501)) (node (lf 3014760) (lf 127556100358206) (lf 3014760) (lf 3014760))) (node (node (lf 7379454317793767399558) (lf 1008911880586788928) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2886000655) (lf 7600923341861002149928) (lf 2886000655) (lf 2886000655)) (node (lf 1777863) (lf 129751768203276) (lf 1777863) (lf 1777863)) (lf 2056427)) (node (node (lf 97316511015053) (lf 8264898028930557345808) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953526441) (lf 9298113881832055013440) (lf 12953526441) (lf 12953526441)) (node (lf 8389369933) (lf 91270202933286) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 7969822186296669536392) (lf 9297933715856727310360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412161093) (lf 14161313828) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1098975077108449316) (lf 15638257831) (lf 15638257831)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 113262784528412) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 774711497837576222) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165199) (lf 1071934786035105804) (lf 13893165199) (lf 13893165199)) (lf 139104664576213)) (node (node (lf 1155085) (lf 1117005970372755534) (lf 1155085) (lf 1155085)) (node (lf 864788446778294416) (lf 9150539916047970631720) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510288969) (lf 90169483231246) (lf 6510288969) (lf 6510288969)) (lf 1139548161054572732)) (node (node (lf 11879456905) (lf 9298023783451228373008) (lf 11879456905) (lf 11879456905)) (node (lf 137451705696410) (lf 9150593979034708475980) (lf 137451705696410) (lf 137451705696410)) (node (lf 23623114840) (lf 101166882226232) (lf 23623114840) (lf 23623114840)) (lf 3309875)) (node (node (lf 10478164998020038557708) (lf 8265069170114444247064) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 6912811079) (lf 950367286131720252) (lf 6912811079) (lf 6912811079)) (node (lf 128108608430249) (lf 103365233573926) (lf 128108608430249) (lf 128108608430249)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 116561319460894) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 1135001672419213342) (lf 15771984011) (lf 15771984011)) (node (lf 123159128375440) (lf 1062937482385784844) (lf 123159128375440) (lf 123159128375440)) (lf 974951)) (node (node (lf 95117487743109) (lf 6198790635077291409424) (lf 95117487743109) (lf 95117487743109)) (node (lf 134153036562580) (lf 9298059827641410191404) (lf 134153036562580) (lf 134153036562580)) (node (lf 761931) (lf 129751902421006) (lf 761931) (lf 761931)) (lf 3211529)) (node (node (lf 14295408787) (lf 756688302966538264) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 116009215295500) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 12349341752) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 303139) (lf 123151745007644) (lf 303139) (lf 303139)) (node (lf 12101532535098123517960) (lf 1949919) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943787) (lf 134151828045866) (lf 16040943787) (lf 16040943787)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 927848735286345744) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 900825483422728220) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1062937482117349384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413930401964) (lf 8707709980683172020280) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 110512261111943) (lf 864785690750451747) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390243469) (lf 1117015860944044062) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 1098975075497836556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1121531563521802424)) (node (node (lf 927820697673220230) (lf 774698303697960976) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524279021593) (lf 9298059838636526469184) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056395) (lf 747687708834709540) (lf 2056395) (lf 2056395)) (lf 3424537)) (node (node (lf 10330573028832560971784) (lf 7084306412609045069848) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115557105825) (lf 116009483894820) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241445) (lf 1949856) (lf 15638241445) (lf 15638241445)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 1134990677302861848) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 1117004865827602460) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738445) (lf 8560136001704948105224) (lf 14832738445) (lf 14832738445)) (node (lf 8255332403) (lf 15973515332) (lf 8255332403) (lf 8255332403))) (node (node (lf 2885787659) (lf 1135014321366990912) (lf 2885787659) (lf 2885787659)) (node (lf 166029074677774) (lf 9298023796645367906344) (lf 166029074677774) (lf 166029074677774)) (node (lf 2023635) (lf 81373390077966) (lf 2023635) (lf 2023635)) (lf 68727329366077)) (node (node (lf 9731956873) (lf 7379472327789397770256) (lf 9731956873) (lf 9731956873)) (node (lf 16711622825) (lf 7822338331533634011208) (lf 16711622825) (lf 16711622825)) (node (lf 15101305037) (lf 1098969579281874982) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 2080612379) (lf 7822284261949826400280) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115943859833552900) (lf 14161412146) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 101166076067876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 123158389325852) (lf 13221798021) (lf 13221798021)) (node (lf 128105521225897) (lf 927833887449874462) (lf 128105521225897) (lf 128105521225897)) (node (lf 15101190349) (lf 1071938084570038284) (lf 15101190349) (lf 15101190349)) (lf 139104933028053)) (node (node (lf 42333143965709) (lf 1117009266760155220) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378164161560985618) (lf 7379562415175108132908) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 5973286937) (lf 882802293517877262) (lf 5973286937) (lf 5973286937)) (lf 25636585590)) (node (node (lf 3422740499) (lf 9150503874056812068880) (lf 3422740499) (lf 3422740499)) (node (lf 35738221912093) (lf 9298167932724164952142) (lf 35738221912093) (lf 35738221912093)) (node (lf 942181) (lf 129754184548460) (lf 942181) (lf 942181)) (lf 3195197)) (node (node (lf 1288063580368977934) (lf 9150539907251877609496) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 15503794375) (lf 14161510460) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425608) (lf 882802295396925482) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 136350381572126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 954868679756480542) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 6272631652368769122316) (lf 1728707) (lf 1728707)) (lf 2023667)) (node (node (lf 918813498284261508) (lf 7822104113566684741648) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819308711) (lf 9150503889449974857772) (lf 12819308711) (lf 12819308711)) (node (lf 1007699) (lf 765699907515662356) (lf 1007699) (lf 1007699)) (lf 3195149)) (node (node (lf 954846693886673028) (lf 918817891967795224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592287) (lf 950367282910494732) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 1098981673909780540) (lf 1990819) (lf 1990819)) (lf 3375433)) (node (node (lf 1351843) (lf 864783491727163420) (lf 1351843) (lf 1351843)) (node (lf 14564270277) (lf 76974940848136) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 1062952877964492860) (lf 8389501029) (lf 8389501029)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 107212584484888) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 1008911876090232860) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 792723703497785352) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040935654) (lf 104466221613116) (lf 16040935654) (lf 16040935654))) (node (node (lf 92919001391241) (lf 1008900885470511148) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460010125) (lf 7379472340983537303592) (lf 103915460010125) (lf 103915460010125)) (node (lf 974937) (lf 101164465455116) (lf 974937) (lf 974937)) (lf 2056315)) (node (node (lf 113259295359110) (lf 1116971880478392336) (lf 113259295359110) (lf 113259295359110)) (node (lf 1515689) (lf 9150503900445091135552) (lf 1515689) (lf 1515689)) (node (lf 1810525) (lf 846766900637040676) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 88520954912905) (lf 9297915701458217795608) (lf 88520954912905) (lf 88520954912905)) (node (lf 869299194305118368) (lf 127557510103144) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547845) (lf 91270471270436) (lf 16443547845) (lf 16443547845)) (lf 3490133))) (node (node (node (lf 2483200005) (lf 92361661374492) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 1117005965339246620) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 1099009160089862152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727597867093) (lf 15973843052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 1117002671837872200) (lf 11476770955) (lf 11476770955)) (node (lf 97318390276241) (lf 8265042157312772997160) (lf 97318390276241) (lf 97318390276241)) (node (lf 1630359) (lf 96767761825806) (lf 1630359) (lf 1630359)) (lf 14020088513050675216444)) (node (node (lf 88520417976457) (lf 9150359758868735950864) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614182553) (lf 9150539933640156676168) (lf 136901614182553) (lf 136901614182553)) (node (lf 16980353229) (lf 828755800662409258) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 1269899) (lf 7822320290746845429784) (lf 1269899) (lf 1269899)) (node (lf 117111747289221) (lf 127557510234216) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 8707908128071660404772) (lf 66527500738633) (lf 66527500738633)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 107213658325022) (lf 2617319431) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 1134999473395925022) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15101190289) (lf 765699906978791436) (lf 15101190289) (lf 15101190289)) (lf 139104664461525)) (node (node (lf 81000833945388945089052676) (lf 1135023662652096579) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443187365) (lf 8265006130714777223212) (lf 16443187365) (lf 16443187365)) (node (lf 16711885013) (lf 101164599672846) (lf 16711885013) (lf 16711885013)) (lf 210014909153342)) (node (node (lf 1220629) (lf 9298086833846011674640) (lf 1220629) (lf 1220629)) (node (lf 1423205656265465900) (lf 9298276022413756923988) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1892581) (lf 127554087092274) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 123708011454617) (lf 9298275989428408090648) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 1062965523690389572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129196200) (lf 101166478721066) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 138549404860446) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964941) (lf 954873077803057182) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995510293) (lf 8560027917512914272268) (lf 51132995510293) (lf 51132995510293)) (lf 66528306077753)) (node (node (lf 918828891648401540) (lf 79166850695184) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16577405095) (lf 9298086849239174463532) (lf 16577405095) (lf 16577405095)) (node (lf 1007643) (lf 1044923084413141012) (lf 1007643) (lf 1007643)) (lf 3375377)) (node (node (lf 10268893331) (lf 1116976278524887064) (lf 10268893331) (lf 10268893331)) (node (lf 1581247) (lf 14161117196) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1044942876427747396) (lf 7852597349) (lf 7852597349)) (lf 3490121)) (node (node (lf 10773096719422698307588) (lf 954855485616750620) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595131529) (lf 720657313366704136) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1044939578966605886) (lf 68726792233005) (lf 68726792233005)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 878285499884830736) (lf 90117) (lf 90117)) (node (lf 11611218085) (lf 900814488306286620) (lf 11611218085) (lf 11611218085)) (node (lf 5302231115) (lf 96767761776648) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 15570698344) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79791760605869319544422404) (lf 864783498371137576) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068316684945203691532) (lf 1135019264605519902) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311307415701) (lf 8707628891700623392780) (lf 119311307415701) (lf 119311307415701)) (lf 13872496542763149099064)) (node (node (lf 2080497675) (lf 918813493921284112) (lf 2080497675) (lf 2080497675)) (node (lf 135252682408086) (lf 9298167914032467279916) (lf 135252682408086) (lf 135252682408086)) (node (lf 2056413) (lf 93468420816916) (lf 2056413) (lf 2056413)) (lf 3522833)) (node (node (lf 1253401) (lf 918817891967811608) (lf 1253401) (lf 1253401)) (node (lf 175926223028280) (lf 14161133582) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693605) (lf 1062977066146562152) (lf 7315693605) (lf 7315693605)) (lf 3490125))) (node (node (node (lf 1335443) (lf 900827138058944536) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 954873077803057180) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 91268592222216) (lf 13758980293) (lf 13758980293)) (node (lf 24696946792) (lf 129754989428796) (lf 24696946792) (lf 24696946792))) (node (node (lf 7379382255801213173892) (lf 918841539252813888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 9297933724652820332584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 974871) (lf 8707908114877520871436) (lf 974871) (lf 974871)) (lf 16980599019)) (node (node (lf 149534722326536) (lf 7527028265980833103888) (lf 149534722326536) (lf 149534722326536)) (node (lf 12416524441) (lf 9298086860234290741312) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 11007164452) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 6789122479188201341064) (lf 7822194189957278826520) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630403) (lf 116010289233956) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 846773497975242788) (lf 16040927463) (lf 16040927463)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 109962102112284) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 1117015860944044060) (lf 101716705222821) (lf 101716705222821)) (node (lf 183623744012302) (lf 6272532573176966791180) (lf 183623744012302) (lf 183623744012302)) (lf 13724936103172250566740)) (node (node (lf 11476885643) (lf 1117004870861127756) (lf 11476885643) (lf 11476885643)) (node (lf 97318323159184) (lf 9298077839840896450600) (lf 97318323159184) (lf 97318323159184)) (node (lf 5973385289) (lf 130852622286862) (lf 5973385289) (lf 5973385289)) (lf 139104664527037)) (node (node (lf 11879456909) (lf 7822284257551779889168) (lf 11879456909) (lf 11879456909)) (node (lf 16845889707) (lf 8265096220299510841420) (lf 16845889707) (lf 16845889707)) (node (lf 193520556802136) (lf 1098971778305130538) (lf 193520556802136) (lf 193520556802136)) (lf 3457327)) (node (node (lf 10478164980977407000588) (lf 9150503878454858579992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 1826992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 11812519974) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408241))) (node (node (node (lf 11208302727) (lf 109964249595934) (lf 11208302727) (lf 11208302727)) (node (lf 10994736873683535806474) (lf 954857684640038942) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123159128408264) (lf 855771899526365196) (lf 123159128408264) (lf 123159128408264)) (lf 2023543)) (node (node (lf 95117487743115) (lf 1135043458626453624) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443023509) (lf 7822320301741961707564) (lf 16443023509) (lf 16443023509)) (node (lf 16711885001) (lf 104463134605326) (lf 16711885001) (lf 16711885001)) (lf 3318163)) (node (node (lf 10182981044251920580612) (lf 9298167898639304491024) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548461) (lf 14161084424) (lf 1548461) (lf 1548461)) (node (lf 1925351) (lf 1044936279357980728) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 123158188531856) (lf 112155286552604) (lf 123158188531856) (lf 123158188531856)) (node (lf 12101460469257547055112) (lf 15571083368) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846266603) (lf 127554758180906) (lf 16846266603) (lf 16846266603)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047630352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 1008900880973791260) (lf 11611185285) (lf 11611185285)) (node (lf 13758980235) (lf 855771899257929736) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 16376004724) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 92918464454791) (lf 1116999921246863400) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119232770189) (lf 1008922871206674462) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470204565) (lf 1044931879969292300) (lf 134704470204565) (lf 134704470204565)) (lf 136904835801273)) (node (node (lf 113809185431691) (lf 1116971880478375952) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737953443865) (lf 7822320312737077985344) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 127553281785876) (lf 1728715) (lf 1728715)) (lf 3293461)) (node (node (lf 10330573011789929414664) (lf 1116976278524903448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691389089) (lf 1062965520469164052) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906709733) (lf 1099008062188847212) (lf 15906709733) (lf 15906709733)) (lf 3457359))) (node (node (node (lf 872488965) (lf 1008913529116033048) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 927853678659469340) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906480325) (lf 1098975075229401096) (lf 15906480325) (lf 15906480325)) (node (lf 24696946792) (lf 15973466174) (lf 24696946792) (lf 24696946792))) (node (node (lf 7379454317793767399556) (lf 1008913531800387648) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228210703) (lf 7822284270745919422504) (lf 4228210703) (lf 4228210703)) (node (lf 2023641) (lf 15973056524) (lf 2023641) (lf 2023641)) (lf 2072701)) (node (node (lf 9731956877) (lf 9150341744470226436112) (lf 9731956877) (lf 9731956877)) (node (lf 12953526425) (lf 9150593972437638709312) (lf 12953526425) (lf 12953526425)) (node (lf 6241755165) (lf 828753601639153702) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 7969822190145161576584) (lf 7379562404179991855128) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734143692805) (lf 14966620196) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 11812503588) (lf 16040911015) (lf 16040911015)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 116559171977244) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160357) (lf 864783491727163422) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714383) (lf 78074720927756) (lf 16040714383) (lf 16040714383)) (lf 16980549875)) (node (node (lf 42333143932939) (lf 1135020368882270286) (lf 42333143932939) (lf 42333143932939)) (node (lf 168228701880338) (lf 9298113868637915480104) (lf 168228701880338) (lf 168228701880338)) (node (lf 8120967257) (lf 6936741461720796839950) (lf 8120967257) (lf 8120967257)) (lf 1139548160517701820)) (node (node (lf 11879587985) (lf 7822320286348798918672) (lf 11879587985) (lf 11879587985)) (node (lf 1126004373065121946) (lf 9298167931624653324364) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 15101304993) (lf 103365905481788) (lf 15101304993) (lf 15101304993)) (lf 3178809)) (node (node (lf 1288046537603203086) (lf 9150512885654113337368) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4899528711) (lf 1044951124644003900) (lf 4899528711) (lf 4899528711)) (node (lf 136904835899561) (lf 127554489745446) (lf 136904835899561) (lf 136904835899561)) (lf 3506545))) (node (node (node (lf 13355835527) (lf 123156241842206) (lf 13355835527) (lf 13355835527)) (node (lf 1053936882281627786) (lf 900825483422728222) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123158994157712) (lf 130852622270476) (lf 123158994157712) (lf 123158994157712)) (lf 16712130803)) (node (node (lf 112711552868493) (lf 6346364587667236257808) (lf 112711552868493) (lf 112711552868493)) (node (lf 134152767963284) (lf 7600977387255553949740) (lf 134152767963284) (lf 134152767963284)) (node (lf 1007709) (lf 15973072910) (lf 1007709) (lf 1007709)) (lf 3293449)) (node (node (lf 10268876933) (lf 774702701744455704) (lf 10268876933) (lf 10268876933)) (node (lf 16980123837) (lf 950349690724188172) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 882808891795603516) (lf 1925315) (lf 1925315)) (lf 3260741)) (node (node (lf 319523) (lf 136347495153692) (lf 319523) (lf 319523)) (node (lf 13490512069) (lf 16376291444) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 12349472824) (lf 15772246187) (lf 15772246187)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 1116982327450206224) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 918839882200645660) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 130852622237704) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 103366441533496) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84122371432581) (lf 864785697394393132) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577765) (lf 1135030259721961502) (lf 130304007577765) (lf 130304007577765)) (node (lf 9002984002601856041108) (lf 11812306956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9187586568371679461560)) (node (node (lf 927820697673220230) (lf 864770297587548176) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1405158271937216536) (lf 7600977398250670227520) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1663131) (lf 765702107344224292) (lf 1663131) (lf 1663131)) (lf 3473689)) (node (node (lf 88520954929301) (lf 7379454317788934766616) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288670369) (lf 14161412256) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443613413) (lf 16375873652) (lf 16443613413) (lf 16443613413)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 1134996726496591896) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 1135019264605519900) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480269) (lf 103363220307976) (lf 15906480269) (lf 15906480269)) (node (lf 1126035163149394130) (lf 129757942218856) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 2885804043) (lf 954873085252239432) (lf 2885804043) (lf 2885804043)) (node (lf 166030416887822) (lf 7527172394363048755240) (lf 166030416887822) (lf 166030416887822)) (node (lf 1728663) (lf 738678309348737038) (lf 1728663) (lf 1728663)) (lf 68726792364093)) (node (node (lf 97317584773263) (lf 7527046280379342618640) (lf 97317584773263) (lf 97317584773263)) (node (lf 16711622809) (lf 7822347338732888768584) (lf 16711622809) (lf 16711622809)) (node (lf 16980386013) (lf 11141382182) (lf 16980386013) (lf 16980386013)) (lf 3227941)) (node (node (lf 2080595987) (lf 8265006119719660945432) (lf 2080595987) (lf 2080595987)) (node (lf 117111747322053) (lf 116010826203192) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 8560136017098110894116) (lf 1908841) (lf 1908841)) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 136350381572124) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 954855485616750622) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893214353) (lf 81373255860236) (lf 13893214353) (lf 13893214353)) (lf 16980582645)) (node (node (lf 42334217707533) (lf 1117009268907638868) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685090981) (lf 7527136367765052981292) (lf 12685090981) (lf 12685090981)) (node (lf 8120901657) (lf 1044931880103510030) (lf 8120901657) (lf 8120901657)) (lf 210014909153342)) (node (node (lf 10134659219) (lf 9298077826646756917264) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311917) (lf 9298276019115222040654) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 15973351584) (lf 942183) (lf 942183)) (lf 3244349)) (node (node (lf 10551816850382935736334) (lf 9298113859841822457880) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13490512007) (lf 14966816828) (lf 13490512007) (lf 13490512007)) (node (lf 1117020816129425576) (lf 1062946280492073002) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309941))) (node (node (node (lf 1122313) (lf 136347495456798) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 1008911876090232862) (lf 59926403964965) (lf 59926403964965)) (node (lf 1990867) (lf 792723703766220812) (lf 1990867) (lf 1990867)) (lf 2023655)) (node (node (lf 7527046280383705464964) (lf 8264825971336519286800) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819308695) (lf 9298077842039919706156) (lf 12819308695) (lf 12819308695)) (node (lf 679963) (lf 96767761874964) (lf 679963) (lf 679963)) (lf 3244301)) (node (node (lf 1237015) (lf 927825091356753944) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1062965519932293132) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 12617777212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408201)) (node (node (lf 1368227) (lf 900812289282998300) (lf 1368227) (lf 1368227)) (node (lf 15638012101) (lf 720654014831771656) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 130854501613628) (lf 8389501005) (lf 8389501005)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 107212584501272) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 1116998268757737500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285601153092) (lf 6936714436824497684488) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131407344877774) (lf 107764756545596) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 110511187435657) (lf 1135001675037114412) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 7527046293573482151976) (lf 130303739076749) (lf 130303739076749)) (node (lf 729111) (lf 8560136003903971360780) (lf 729111) (lf 729111)) (lf 1024123)) (node (node (lf 1187857) (lf 1134986279256309776) (lf 1187857) (lf 1187857)) (node (lf 1515673) (lf 9298077853035035983936) (lf 1515673) (lf 1515673)) (node (lf 6510321749) (lf 882795697656070180) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 101715631349909) (lf 7084324427007554584600) (lf 101715631349909) (lf 101715631349909)) (node (lf 869298094524989600) (lf 129756533358700) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16443547813) (lf 792727003911766052) (lf 16443547813) (lf 16443547813)) (lf 3539285))) (node (node (node (lf 4630683653) (lf 92369915805724) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222823) (lf 1135020364117164060) (lf 101716705222823) (lf 101716705222823)) (node (lf 1695823) (lf 15973023752) (lf 1695823) (lf 1695823)) (node (lf 66528306045013) (lf 134156257230956) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624254603) (lf 954875284275494988) (lf 13624254603) (lf 13624254603)) (node (lf 106114751766673) (lf 9298059825442386935848) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023575) (lf 846764700405825550) (lf 2023575) (lf 2023575)) (lf 14020088513050138345532)) (node (node (lf 97316510998665) (lf 9297933711458680799248) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845889725) (lf 9298113886230101524552) (lf 16845889725) (lf 16845889725)) (node (lf 1843423) (lf 846770199171924010) (lf 1843423) (lf 1843423)) (lf 3326247)) (node (node (lf 33537051025429) (lf 8265042148516679974936) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670172896167502018) (lf 129756533489772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032777) (lf 127554355527716) (lf 8121032777) (lf 8121032777)) (lf 3342697))) (node (node (node (lf 4764803079) (lf 94568939094046) (lf 4764803079) (lf 4764803079)) (node (lf 8560118005452542083208) (lf 864785690750451742) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15101173961) (lf 96767761809420) (lf 15101173961) (lf 15101173961)) (lf 16980549861)) (node (node (lf 81000834017446539126980612) (lf 1135023667417153620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443187349) (lf 9150449846254446313516) (lf 16443187349) (lf 16443187349)) (node (lf 14564368537) (lf 7231970431693979353102) (lf 14564368537) (lf 14564368537)) (lf 3162371)) (node (node (lf 46731190509587) (lf 8265096187314162008080) (lf 46731190509587) (lf 46731190509587)) (node (lf 1423205656064000028) (lf 9298276029010826690656) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1925349) (lf 129753110380594) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 123708011454609) (lf 92361661333532) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 1098994320709419076) (lf 1646665) (lf 1646665)) (node (lf 1117020815994978472) (lf 8707709972986590625834) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424633))) (node (node (node (lf 40134926016521) (lf 138546787147806) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124849165) (lf 1117002666804314142) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135043605) (lf 8707601870102859120652) (lf 64327135043605) (lf 64327135043605)) (lf 13872496543863466164312)) (node (node (lf 1171471) (lf 756683904920027152) (lf 1171471) (lf 1171471)) (node (lf 12819161239) (lf 8265096202707324796972) (lf 12819161239) (lf 12819161239)) (node (lf 12765696388744587329562) (lf 1062937482922655764) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3408145)) (node (node (lf 10268893319) (lf 1134990677302804504) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 14966423564) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1062957274937262148) (lf 7047258181) (lf 7047258181)) (lf 3375437)) (node (node (lf 10773348923201055662114) (lf 1008898681950502940) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15638143177) (lf 1071938084301602824) (lf 15638143177) (lf 15638143177)) (node (lf 110016824868412175078228012) (lf 1098986073030033476) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 89619861569552) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 918828887084204060) (lf 125905692598437) (lf 125905692598437)) (node (lf 5167996939) (lf 87970057437192) (lf 5167996939) (lf 5167996939)) (node (lf 139104127590573) (lf 15839133804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79791760605869320014209030) (lf 927848736896958504) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292645) (lf 954876376337989662) (lf 97318390292645) (lf 97318390292645)) (node (lf 134705007206597) (lf 93467883945996) (lf 134705007206597) (lf 134705007206597)) (lf 136905775456441)) (node (node (lf 43432789794827) (lf 927820693310242832) (lf 43432789794827) (lf 43432789794827)) (node (lf 135252279607446) (lf 9298276000423524368428) (lf 135252279607446) (lf 135252279607446)) (node (lf 1810587) (lf 846773496901500948) (lf 1810587) (lf 1810587)) (lf 3178773)) (node (node (lf 31337759301641) (lf 927825091356770328) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926223011896) (lf 116009215361044) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564549) (lf 130857454272616) (lf 7852564549) (lf 7852564549)) (lf 3359055))) (node (node (node (lf 1597587) (lf 918841536568459288) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 1008916274136809500) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906480331) (lf 846773496096194568) (lf 15906480331) (lf 15906480331)) (node (lf 24696946792) (lf 15973449788) (lf 24696946792) (lf 24696946792))) (node (node (lf 7379454313395251101828) (lf 927848738507571264) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488437388) (lf 7379562412976084877352) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104419557378146326) (lf 127552744914956) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 2072827)) (node (node (lf 79724190736521) (lf 7600815242275805528080) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 8265096213702441074752) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 765703206855852070) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 7969714099905612644488) (lf 8264916047727113371672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1663171) (lf 1062965521542905892) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1044931881579905060) (lf 16577798375) (lf 16577798375)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 109964249595932) (lf 13221568645) (lf 13221568645)) (node (lf 97318121808009) (lf 1135030259721961500) (lf 97318121808009) (lf 97318121808009)) (node (lf 1504245711217672206) (lf 792711609138135052) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 139104933028083)) (node (node (lf 13624500363) (lf 954876383787122766) (lf 13624500363) (lf 13624500363)) (node (lf 105564995944592) (lf 8265069178910537269288) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120901717) (lf 10738581518) (lf 8120901717) (lf 8120901717)) (lf 1139548161054703836)) (node (node (lf 97317584773257) (lf 8265006115321614434320) (lf 97317584773257) (lf 97317584773257)) (node (lf 104466222497946) (lf 9150539935839179931724) (lf 104466222497946) (lf 104466222497946)) (node (lf 193520556802136) (lf 11409817642) (lf 193520556802136) (lf 193520556802136)) (lf 3522863)) (node (node (lf 10478164998020038606868) (lf 9298077831044803428376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 950362887816708152) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 101166210285606) (lf 136904835915977) (lf 136904835915977)) (lf 3441009))) (node (node (node (lf 13355786375) (lf 112163272884254) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 1008900880973791262) (lf 11611234443) (lf 11611234443)) (node (lf 113263389507728) (lf 882793497290637324) (lf 113263389507728) (lf 113263389507728)) (lf 991351)) (node (node (lf 112709673787531) (lf 684626310076760080) (lf 112709673787531) (lf 112709673787531)) (node (lf 103366442385556) (lf 8265042159511796252716) (lf 103366442385556) (lf 103366442385556)) (node (lf 14564270233) (lf 8707908115977032499214) (lf 14564270233) (lf 14564270233)) (lf 3514795)) (node (node (lf 10182981046450943836164) (lf 9298275985030361579536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2072765) (lf 14966390792) (lf 2072765) (lf 2072765)) (node (lf 1990887) (lf 1062950677867495480) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 1008911880453030032) (lf 113254932398108) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12101532526851584983048) (lf 1099008065611399276) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906726091) (lf 129753781469226) (lf 15906726091) (lf 15906726091)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 864780748316999696) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 1116987273641295900) (lf 15369347237) (lf 15369347237)) (node (lf 15772278987) (lf 882793497022201864) (lf 15772278987) (lf 15772278987)) (node (lf 1135037413930598572) (lf 12616958002) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 92919001325703) (lf 1134999473395925027) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125925) (lf 1117009263874179102) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 1062946278478807052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1121531563521933528)) (node (node (lf 113809185431687) (lf 1134986279256293392) (lf 113809185431687) (lf 113809185431687)) (node (lf 66524816023593) (lf 8265042170506912530496) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 129752305074196) (lf 2056403) (lf 2056403)) (lf 3375385)) (node (node (lf 10330573028832560988180) (lf 1134990677302820888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691323553) (lf 1098994317488193556) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 15839002732) (lf 16443580645) (lf 16443580645)) (lf 3490127))) (node (node (node (lf 1409359877) (lf 1116982327987077144) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 954875276826345500) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758931085) (lf 11812274184) (lf 13758931085) (lf 13758931085)) (node (lf 8255348851) (lf 127556503011396) (lf 8255348851) (lf 8255348851))) (node (node (lf 1138699) (lf 1116998271643877440) (lf 1138699) (lf 1138699)) (node (lf 4228177935) (lf 8265006128515753967656) (lf 4228177935) (lf 4228177935)) (node (lf 1777815) (lf 134149814779916) (lf 1777815) (lf 1777815)) (lf 68727732084797)) (node (node (lf 88520417992841) (lf 9297915697060171284496) (lf 88520417992841) (lf 88520417992841)) (node (lf 16711688377) (lf 9298167925027583557696) (lf 16711688377) (lf 16711688377)) (node (lf 8389369885) (lf 846768000148668454) (lf 8389369885) (lf 8389369885)) (lf 3522847)) (node (node (lf 7969822190145161560200) (lf 7527136356769936703512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681079912863791333380) (lf 950362886608748582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 6936804524210208047140) (lf 16577781927) (lf 16577781927)) (lf 3473761))) (node (node (node (lf 11074183301) (lf 116561319460892) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 900812289282998302) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092016033906830) (lf 720657313635139596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662549)) (node (node (lf 15944059559941) (lf 1008922875703066708) (lf 15944059559941) (lf 15944059559941)) (node (lf 168232929878050) (lf 9150593959243499175976) (lf 168232929878050) (lf 168232929878050)) (node (lf 6510288921) (lf 93468018163726) (lf 6510288921) (lf 6510288921)) (lf 9335178535360133824700)) (node (node (lf 6493974569610265067656) (lf 9298059812248247402512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 137451571331226) (lf 9298276018015710412876) (lf 137451571331226) (lf 137451571331226)) (node (lf 15101272225) (lf 107763951992900) (lf 15101272225) (lf 15101272225)) (lf 3211577)) (node (node (lf 1288063580369010710) (lf 9298086838244058185752) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 6912860231) (lf 1062965523153518652) (lf 6912860231) (lf 6912860231)) (node (lf 128108474212521) (lf 129753513033766) (lf 128108474212521) (lf 128108474212521)) (lf 3178869))) (node (node (node (lf 11208417415) (lf 123158389325854) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 918839882200645662) (lf 1417261) (lf 1417261)) (node (lf 696403) (lf 1098966279404814348) (lf 696403) (lf 696403)) (lf 16712130791)) (node (node (lf 112711552835717) (lf 7084234350616960499728) (lf 112711552835717) (lf 112711552835717)) (node (lf 134153036398740) (lf 7822338316140471222316) (lf 134153036398740) (lf 134153036398740)) (node (lf 761883) (lf 134149948997646) (lf 761883) (lf 761883)) (lf 3326217)) (node (node (lf 14295441557) (lf 864774695634042904) (lf 14295441557) (lf 14295441557)) (node (lf 16980091053) (lf 116010289037324) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 1044938478381236284) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 352291) (lf 138546786844700) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 720652915320127496) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 882808892869345340) (lf 1941613) (lf 1941613)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 1116999919636250640) (lf 1138823) (lf 1138823)) (node (lf 11342766215) (lf 927847081589604380) (lf 11342766215) (lf 11342766215)) (node (lf 59928551710789) (lf 1098966279136378888) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413527748780) (lf 104465953177656) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 92919001325701) (lf 864785690951942188) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812916909) (lf 1135043453861691422) (lf 130304812916909) (lf 130304812916909)) (node (lf 9003002017000365523092) (lf 6936804511016068513804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531562716496056)) (node (node (lf 113259362508938) (lf 918813493921300496) (lf 113259362508938) (lf 113259362508938)) (node (lf 1405189058262794264) (lf 7822338327135587500096) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2056347) (lf 96768030408740) (lf 2056347) (lf 2056347)) (lf 3490073)) (node (node (lf 101715094462613) (lf 8264898033328603856920) (lf 101715094462613) (lf 101715094462613)) (node (lf 7121298999747529801888) (lf 116011094507580) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906676933) (lf 792724804888477732) (lf 15906676933) (lf 15906676933)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 1134990677303123992) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 954876376337989660) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306960629957) (lf 127552476479496) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 15973810280) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 1008916278633300040) (lf 9597722763) (lf 9597722763)) (node (lf 166030416855054) (lf 7600959370658021179432) (lf 166030416855054) (lf 166030416855054)) (node (lf 2023647) (lf 747685508603494414) (lf 2023647) (lf 2023647)) (lf 14020088513050675347548)) (node (node (lf 10805715087) (lf 7822194185559232315408) (lf 10805715087) (lf 10805715087)) (node (lf 136902151184553) (lf 9298086864632337252424) (lf 136902151184553) (lf 136902151184553)) (node (lf 14832804045) (lf 96768433061930) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 2080595979) (lf 9150449835259330035736) (lf 2080595979) (lf 2080595979)) (node (lf 125908377215173) (lf 116011094638652) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032805) (lf 8707709969688055742500) (lf 8121032805) (lf 8121032805)) (lf 3162467))) (node (node (node (lf 1105927) (lf 136352529055772) (lf 1105927) (lf 1105927)) (node (lf 6789194545579406164104) (lf 1008898681950502942) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15101190345) (lf 738678309214519308) (lf 15101190345) (lf 15101190345)) (lf 16712114405)) (node (node (lf 42334217805837) (lf 1135023662652096547) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685090965) (lf 7600923344060025405484) (lf 12685090965) (lf 12685090965)) (node (lf 15101272277) (lf 130853696028686) (lf 15101272277) (lf 15101272277)) (lf 25636585534)) (node (node (lf 10403094675) (lf 7822347307946563190800) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 9150593983432754987092) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 134152231059572) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 106113677861009) (lf 9150593950447406153752) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503843527) (lf 12751364158) (lf 15503843527) (lf 15503843527)) (node (lf 1049465172316979368) (lf 1098975077511102506) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3252619))) (node (node (node (lf 40134925950981) (lf 136352529055774) (lf 40134925950981) (lf 40134925950981)) (node (lf 33538124898317) (lf 1116998268757737502) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728659) (lf 6789140486433576091660) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 918828891648401546) (lf 9150269686876188377104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16577454265) (lf 8265069181109560524844) (lf 16577454265) (lf 16577454265)) (node (lf 1007691) (lf 846764700808478740) (lf 1007691) (lf 1007691)) (lf 3293453)) (node (node (lf 2080579607) (lf 954846689523630104) (lf 2080579607) (lf 2080579607)) (node (lf 4362592287) (lf 130856044822540) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 130854635700286) (lf 1876069) (lf 1876069)) (lf 3424585)) (node (node (lf 1400995) (lf 918826688060915740) (lf 1400995) (lf 1400995)) (node (lf 13490495625) (lf 792711608869699592) (lf 13490495625) (lf 13490495625)) (node (lf 8389500973) (lf 1098981674983522364) (lf 8389500973) (lf 8389500973)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 774708756306296856) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 1135012667535654940) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 90169080578056) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040935630) (lf 8707908141265799938108) (lf 16040935630) (lf 16040935630))) (node (node (lf 110512261177481) (lf 1135014320024813612) (lf 110512261177481) (lf 110512261177481)) (node (lf 6936768500368374268044) (lf 7822194198753371848744) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 974931) (lf 8707709956493916209164) (lf 974931) (lf 974931)) (lf 1007731)) (node (node (lf 9346855575561) (lf 6346436645261274316816) (lf 9346855575561) (lf 9346855575561)) (node (lf 2039993) (lf 7822347334334842257472) (lf 2039993) (lf 2039993)) (node (lf 6510321741) (lf 1044925284241702948) (lf 6510321741) (lf 6510321741)) (lf 3473693)) (node (node (lf 119307817394325) (lf 7379472332187444281368) (lf 119307817394325) (lf 119307817394325)) (node (lf 565315) (lf 15973736608) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 6936741473815424745508) (lf 15369543845) (lf 15369543845)) (lf 3359063))) (node (node (node (lf 4630814725) (lf 94568939094044) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824393) (lf 1008922871206674460) (lf 97318121824393) (lf 97318121824393)) (node (lf 183623744045126) (lf 134149546344456) (lf 183623744045126) (lf 183623744045126)) (node (lf 13724936103172250681444) (lf 16376512628) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403045515) (lf 1008918479804039244) (lf 10403045515) (lf 10403045515)) (node (lf 106114751733905) (lf 7822338313941447966760) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798002143725928598) (lf 855771899660582926) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14020088509751603462204)) (node (node (lf 9731940489) (lf 7379562399781945344016) (lf 9731940489) (lf 9731940489)) (node (lf 12684976283) (lf 9150593976835685220424) (lf 12684976283) (lf 12684976283)) (node (lf 1827023) (lf 882798996190953514) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 33537051025421) (lf 9150485864056349065240) (lf 33537051025421) (lf 33537051025421)) (node (lf 7822338331541218279556) (lf 15973638320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032745) (lf 129753378816036) (lf 8121032745) (lf 8121032745)) (lf 3178861))) (node (node (node (lf 2617368583) (lf 105564055535646) (lf 2617368583) (lf 2617368583)) (node (lf 8560118009301034123400) (lf 900814488306286622) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758963857) (lf 87970325872652) (lf 13758963857) (lf 13758963857)) (lf 16980549845)) (node (node (lf 81000834017453136398098442) (lf 1117015865977405536) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12684927125) (lf 9298023798844391161900) (lf 12684927125) (lf 12684927125)) (node (lf 15101272265) (lf 8560136005003482988558) (lf 15101272265) (lf 15101272265)) (lf 3187075)) (node (node (lf 46731190542357) (lf 9150539902853831098384) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581245) (lf 116009215262728) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 1310770) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 105563922038928) (lf 94560953024540) (lf 105563922038928) (lf 105563922038928)) (node (lf 40136939708425) (lf 14161576004) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 1071960076816187434) (lf 7315742763) (lf 7315742763)) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 138551552344094) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 1135017065582231582) (lf 59927477723173) (lf 59927477723173)) (node (lf 102762974726248130400632900) (lf 90169349013516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13872496543863466164280)) (node (node (lf 2080514063) (lf 774698303697944592) (lf 2080514063) (lf 2080514063)) (node (lf 16577454247) (lf 9150539918246993887276) (lf 16577454247) (lf 16577454247)) (node (lf 1827037) (lf 130852622336020) (lf 1827037) (lf 1827037)) (lf 3440913)) (node (node (lf 1253527) (lf 756688302966554648) (lf 1253527) (lf 1253527)) (node (lf 35738356260921) (lf 116009215311886) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047258149) (lf 130855038353476) (lf 7047258149) (lf 7047258149)) (lf 3391821)) (node (node (lf 88255274378863047984037892) (lf 1116985074618007580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012041) (lf 738678308946083848) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639757) (lf 13154779204) (lf 139104127639757) (lf 139104127639757)) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 79169333723152) (lf 90119) (lf 90119)) (node (lf 11342749829) (lf 927836086473162780) (lf 11342749829) (lf 11342749829)) (node (lf 13893214411) (lf 828750301493657608) (lf 13893214411) (lf 13893214411)) (node (lf 130307497500845) (lf 134156391940212) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79791760605869320014209028) (lf 1008898686447255592) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318390292621) (lf 1117005965339246622) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 846773496364630028) (lf 121510330671253) (lf 121510330671253)) (lf 136905641238745)) (node (node (lf 2080497671) (lf 954842291477118992) (lf 2080497671) (lf 2080497671)) (node (lf 1107989974287171734) (lf 7527172407557188288576) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2056415) (lf 11812372500) (lf 2056415) (lf 2056415)) (lf 3227925)) (node (node (lf 31337759285257) (lf 954846689523646488) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691421873) (lf 116010289102868) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852564517) (lf 1099005863165591656) (lf 7852564517) (lf 7852564517)) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 927848735823216664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1117002666804314140) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 1044931879700856840) (lf 130305886871749) (lf 130305886871749)) (node (lf 3014764) (lf 134153036005436) (lf 3014764) (lf 3014764))) (node (node (lf 7379454317793297612932) (lf 954870336271843392) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228210727) (lf 7527136365566029725736) (lf 4228210727) (lf 4228210727)) (node (lf 1777875) (lf 9003074034455920082956) (lf 1777875) (lf 1777875)) (lf 2056435)) (node (node (lf 88520417992845) (lf 7822176171160722800656) (lf 88520417992845) (lf 88520417992845)) (node (lf 16711622809) (lf 9150539929242110165056) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 96768164626470) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 7969822190145161576596) (lf 9150359763266782461976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1613893) (lf 130856045019172) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1062946280089419812) (lf 15638257863) (lf 15638257863)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 112163272884252) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289445) (lf 1135043453861691420) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893197967) (lf 6936615359831718608908) (lf 13893197967) (lf 13893197967)) (lf 16712114419)) (node (node (lf 7453250302387237781643) (lf 1008919579315667022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105564995911824) (lf 8265096200508301541416) (lf 105564995911824) (lf 105564995911824)) (node (lf 5973385241) (lf 6936714440123032567822) (lf 5973385241) (lf 5973385241)) (lf 1139548161054703804)) (node (node (lf 10805715081) (lf 9150449830861283524624) (lf 10805715081) (lf 10805715081)) (node (lf 137451705696426) (lf 9298113888429124780108) (lf 137451705696426) (lf 137451705696426)) (node (lf 23623114844) (lf 11812470834) (lf 23623114844) (lf 23623114844)) (lf 3162419)) (node (node (lf 10478164998020038606860) (lf 7822347312344609701912) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5302198343) (lf 14161477688) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 8560136018197622521894) (lf 136904835915945) (lf 136904835915945)) (lf 3457393))) (node (node (node (lf 10134610055) (lf 113262784528414) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 1116987273641295902) (lf 15772000427) (lf 15772000427)) (node (lf 123159128408208) (lf 1044923083876270092) (lf 123159128408208) (lf 123159128408208)) (lf 974963)) (node (node (lf 112711552835723) (lf 684626310210977808) (lf 112711552835723) (lf 112711552835723)) (node (lf 134153036562596) (lf 9150485875051465343020) (lf 134153036562596) (lf 134153036562596)) (node (lf 16711884953) (lf 127552879132686) (lf 16711884953) (lf 16711884953)) (lf 3178761)) (node (node (lf 10268876947) (lf 83564897206296) (lf 10268876947) (lf 10268876947)) (node (lf 16980091053) (lf 950340894631034892) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1098979474886524984) (lf 1892547) (lf 1892547)) (lf 3195205)) (node (node (lf 1008911880453030032) (lf 116553869934620) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12101532535098123534344) (lf 15839420524) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726059) (lf 15973302314) (lf 15906726059) (lf 15906726059)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 878307490117713936) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1135001672419213340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197963) (lf 1044923083607834632) (lf 13893197963) (lf 13893197963)) (node (lf 1067481769849749676) (lf 15570108466) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 110511187370119) (lf 1134999473396146216) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125901) (lf 1135023662652096542) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117540287063797563540) (lf 130853696012300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1121531563521933496)) (node (node (lf 79174434898054) (lf 756683904920043536) (lf 79174434898054) (lf 79174434898054)) (node (lf 66524816023577) (lf 9150485886046581620800) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728667) (lf 15973122068) (lf 1728667) (lf 1728667)) (lf 3408153)) (node (node (lf 10330573028832560988168) (lf 6346436649659320827928) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557171377) (lf 14161182740) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241477) (lf 134156391809140) (lf 15638241477) (lf 15638241477)) (lf 3539279))) (node (node (node (lf 2483101701) (lf 1116999920173121560) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 1008918473160097820) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906611405) (lf 101164197019656) (lf 15906611405) (lf 15906611405)) (node (lf 7852679219) (lf 129755526299716) (lf 7852679219) (lf 7852679219))) (node (node (lf 1006739467) (lf 1116999922857476160) (lf 1006739467) (lf 1006739467)) (node (lf 166030416887846) (lf 9150449844055423057960) (lf 166030416887846) (lf 166030416887846)) (node (lf 1728711) (lf 1071938084704256014) (lf 1728711) (lf 1728711)) (lf 68727732019261)) (node (node (lf 97316511015049) (lf 7084324422609508073488) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524441) (lf 9298276011418640646208) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 1044926383753330726) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 1269787) (lf 7600923333064909127704) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 14161362986) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 8707691955289546227748) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 123156241842204) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222793) (lf 918826688060915742) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893214409) (lf 792714907673067532) (lf 13893214409) (lf 13893214409)) (lf 139104933028069)) (node (node (lf 24740957921293) (lf 1008922877850550356) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378164161560985618) (lf 9298167911833444024360) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8120901705) (lf 855780695753605134) (lf 8120901705) (lf 8120901705)) (lf 1139544861982818492)) (node (node (lf 3422724115) (lf 7600977371862391160848) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 9150539936938691559502) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764448) (lf 127555161292904) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277113)) (node (node (lf 1288063580369010702) (lf 8265096191712208519192) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 13893181639) (lf 1098994320172548156) (lf 13893181639) (lf 13893181639)) (node (lf 136904835670185) (lf 846773498377895978) (lf 136904835670185) (lf 136904835670185)) (lf 3195253))) (node (node (node (lf 13356032135) (lf 136347495194654) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898341) (lf 927847081589604382) (lf 33538124898341) (lf 33538124898341)) (node (lf 1745107) (lf 10738565132) (lf 1745107) (lf 1745107)) (lf 2040055)) (node (node (lf 774698310208405636) (lf 7526956208386795044880) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675520786580) (lf 8265060173910305767468) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 680011) (lf 738678309751390228) (lf 680011) (lf 680011)) (lf 3178765)) (node (node (lf 14295408773) (lf 900803493189877784) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 950362884863918092) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1062952876890751036) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 417827) (lf 774711497837576220) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 792710509358055432) (lf 15638012103) (lf 15638012103)) (node (lf 7315742797) (lf 1044938479454978108) (lf 7315742797) (lf 7315742797)) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 1135014318145765392) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 954868679756480540) (lf 15503532199) (lf 15503532199)) (node (lf 42336231399437) (lf 10738532360) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877774) (lf 127555697705016) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 110511187370117) (lf 878307491996762156) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577741) (lf 7084324435803647606824) (lf 130304007577741) (lf 130304007577741)) (node (lf 729159) (lf 8707691942095406694412) (lf 729159) (lf 729159)) (lf 1121530463204868280)) (node (node (lf 113259362508934) (lf 954842291477135376) (lf 113259362508934) (lf 113259362508934)) (node (lf 1581241) (lf 8265060184905422045248) (lf 1581241) (lf 1581241)) (node (lf 9224371956932425629850) (lf 828752502127525924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375389)) (node (node (lf 88520954929289) (lf 9150341748868272947224) (lf 88520954929289) (lf 88520954929289)) (node (lf 869299194305118384) (lf 116011631378500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676901) (lf 6936723459416915230756) (lf 15906676901) (lf 15906676901)) (lf 3473749))) (node (node (node (lf 4630618117) (lf 13086474268) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 1008919572671741980) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 129751499767816) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528306159701) (lf 134155988795496) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403029131) (lf 1008916280780783688) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766697) (lf 7822320299542938452008) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023623) (lf 765699907113009166) (lf 2023623) (lf 2023623)) (lf 14020088513050675347516)) (node (node (lf 11879456911) (lf 8264916043329066860560) (lf 11879456911) (lf 11879456911)) (node (lf 136902151184537) (lf 8265096218100487585864) (lf 136902151184537) (lf 136902151184537)) (node (lf 16980353237) (lf 93469226188842) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 1269907) (lf 9298023787849274884120) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 116011631509572) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258185) (lf 103365099356196) (lf 7047258185) (lf 7047258185)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 138551552344092) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 1116985074618007582) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893181585) (lf 747685508469276684) (lf 13893181585) (lf 13893181585)) (lf 16712114389)) (node (node (lf 80999653353768227677749252) (lf 1135023665269669972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491669) (lf 7822284272944942678060) (lf 12416491669) (lf 12416491669)) (node (lf 14564368585) (lf 11812323342) (lf 14564368585) (lf 14564368585)) (lf 25636552766)) (node (node (lf 945840594210685075) (lf 9150512881256066826256) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 68723570745373) (lf 9298167936022699835476) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 1441952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 123705863905425) (lf 9298167903037351002136) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893165191) (lf 14161526846) (lf 13893165191) (lf 13893165191)) (node (lf 9150634525732254580904) (lf 11812552746) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 138546786885662) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723179) (lf 1135012667535654942) (lf 59927477723179) (lf 59927477723179)) (node (lf 1744981) (lf 6936714439023520940044) (lf 1744981) (lf 1744981)) (lf 66528440393785)) (node (node (lf 918828891447050372) (lf 9297843639466133225488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416508055) (lf 9150512896649229615148) (lf 12416508055) (lf 12416508055)) (node (lf 614427) (lf 882793497827508244) (lf 614427) (lf 614427)) (lf 3326221)) (node (node (lf 2080563207) (lf 1008889885857382424) (lf 2080563207) (lf 2080563207)) (node (lf 516127) (lf 1098994316951322636) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 12751994942) (lf 7315726437) (lf 7315726437)) (lf 3457353)) (node (node (lf 1351717) (lf 927833887449874460) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 1071934785766670344) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315497005) (lf 12617908284) (lf 7315497005) (lf 7315497005)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 864780748853870616) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 918844280247222300) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601153036) (lf 792724803009429512) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040902862) (lf 1071984267280318524) (lf 16040902862) (lf 16040902862))) (node (node (lf 110512261243017) (lf 900825489529700416) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486564) (lf 8264916056523206393896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 974919) (lf 103363488743436) (lf 974919) (lf 974919)) (lf 1007723)) (node (node (lf 149534722342924) (lf 7084306408210998558736) (lf 149534722342924) (lf 149534722342924)) (node (lf 12953526425) (lf 8265069192104676802624) (lf 12953526425) (lf 12953526425)) (node (lf 8389402717) (lf 1062939682751217700) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 101715094446217) (lf 7527046284777389129752) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 1728672) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 8707628904894762926116) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 107213926793244) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 1117009263874179100) (lf 128104984289447) (lf 128104984289447)) (node (lf 1504245711217672206) (lf 720654015100207116) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 13724918087124272316500)) (node (node (lf 11476787339) (lf 1117004865827602467) (lf 11476787339) (lf 11476787339)) (node (lf 864788446778294416) (lf 8265060171711282511912) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1777753) (lf 882793497424855054) (lf 1777753) (lf 1777753)) (lf 139105067245805)) (node (node (lf 97317584773261) (lf 7527136352371890192400) (lf 97317584773261) (lf 97317584773261)) (node (lf 16845873323) (lf 9298276015816687157320) (lf 16845873323) (lf 16845873323)) (node (lf 1843297) (lf 1044928582776586282) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 33537050976269) (lf 9298059816646293913624) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412634141899923931268) (lf 134154580000884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047028777) (lf 15973253156) (lf 7047028777) (lf 7047028777)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 107215269134366) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 918828887084204062) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15101173905) (lf 828750301762093068) (lf 15101173905) (lf 15101173905)) (lf 16443547861)) (node (node (lf 81000834017453136196747268) (lf 1135030262339436640) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16443220133) (lf 7527172396562072010796) (lf 16443220133) (lf 16443220133)) (node (lf 16711950553) (lf 1071960074937139214) (lf 16711950553) (lf 16711950553)) (lf 3195139)) (node (node (lf 46731190509573) (lf 9298113855443775946768) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559213) (lf 116010289004552) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 846777895753318456) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 123156108083344) (lf 105557411479580) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259970569) (lf 130857454690408) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 103365502009386) (lf 7181262891) (lf 7181262891)) (lf 3473785))) (node (node (node (lf 79790579942186610048679940) (lf 774711505823563816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 954875276826345502) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762089264516544363790356) (lf 792727002301153292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13872496543863466033208)) (node (node (lf 43432789811215) (lf 864770297587531792) (lf 43432789811215) (lf 43432789811215)) (node (lf 104465954029718) (lf 9298113870836938735660) (lf 104465954029718) (lf 104465954029718)) (node (lf 1810643) (lf 10738630676) (lf 1810643) (lf 1810643)) (lf 3457297)) (node (node (lf 1237139) (lf 774702701744472088) (lf 1237139) (lf 1237139)) (node (lf 1441187619047702584) (lf 130856044838926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 1098986071956291652) (lf 7852630117) (lf 7852630117)) (lf 3440973)) (node (node (lf 10773348921001831055364) (lf 1134999473395925020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262138234951729288) (lf 747685508200841224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639725) (lf 130857454403688) (lf 139104127639725) (lf 139104127639725)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p33733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eb62f985bb1c653cde3698f370a893eae2978fa982da12427d3c4cf0b761a027d2c3770da93e362d485d49f13127c1f3471b863a1c6c7c48f8c9d8f05640ae8ec715393e8e1b08f729f1327bc7c4898f14923e6c7c4898f02ea27bc797c1b11e5d3e861f384a103153cbe3d387f70e463cba7cfc07903153ba60e28ee91e85150e26485429f3b14dc2484f9b8a4215027ccc7570ebe1fdc3d887230f5e3d440e64f9786ea0e043ab87f70e461fd40e684a30dad3e562c8816b041d3e4e2378ec69f2315040ba8f8f8f660734396c7630e593e3654f84df1df93e2e3528f789f130c7438d8f8789ce3bf27c2c5150d913e0e29084cd0a8206343d58f818fba1c427bfc5f31c753df6336866b0ae53bce77981cc9ef71fac3f486ba9ef30d943644f77869e0d545518f758a663dce35286c89ee31d5c3af87f70f621c8c3d781cd1edf13b42a24eef9dde1fd27a4cf490e453db6225861a8e1711bc3854f1d8e563c741c04f6b88de14d42484f6988de12427b3c3b309193d9628f8f638f4e151a7b0c75f1e02073a7afc40108713d76237848c9eb71ec43d74f598bc23b52775c1b102ea3bac0e64e599cb20632055c58f1c5d02a6054800d01553d5e29986c89eab168c2c585d49ea703f40e84f51893615127a7c6470caa15ca7a6c15d1e0f11b47834f4b89ce069a7a4c7f70f4d3d1e33186949e8b15143d387f71e871c8c3fa8f0c9e83139c7824f3f8f621e642404f118a5a3c3a38dc657153a292438d8a970ca62a8c4f783551e213c56263846d1e293cf63d78f1d8f621d7a38dc71b13dd3c5e78b87928e373c7438d8f3b865a3ce61bc83989e6f1e9c792c7f70fe91c6e5248657153a18d438d8a9f0982149c2368e490f521fac3c9848102ba0de43378321131e1e560be83028e3706c4293846d0a76076c79281d9123a263c263817509021e4c3ca87eb0fba1c94387871b0396062c79ac11d03853cce1aa8eec9e630c741814f2f86ee0732787c3751e1d3c7678e865715393cb63698f2b8fea1fdc3ab837e9e1314ec7844f298f1a1ae2793c7eb0fd13c9626f852708da05640ae898f066e07642a781a7035a14c425d807315361a542d983fd1532130c1d4847d1e470fa4790c7930fd61dca78fc7dd0f293c761ae834f13de2a5c5248f1186ea3c4278dc46d098212047368e489e331a6c77686d30fd23c5e3f587f89e2b12040c68f138f261fac3874f118a4e18d40d88f0f0ca62a8a787c69b1dda1fa43f587250ff23c3672d81cc9e171e4c3f587249e13137c77c4f0789021e543ee871b03891e363c687e89e0b05f40d34f038c6a1ae2327c6450c9e15ca780c7b10e553bfe1b781cc9dfb19bc3484efb8fd61c6277cc5330a9d3bde25d86909deb1ebc3d887e09de70dfc778c7231ddf1fdc3ab4eed8d361ae2775c1c50e463ba63fb87169dcf14dc551835513dd3b9632b8ee389b21a420fec03d03f93b8629a83b3091d3b7e18784d3031d16b62d785ad09793b762f486189db71ec438a4ed98e8e1cba76bc58b0ba53b562c5860e9da704a407746c38d86164c3094ed18b56186207cc5930d9103d607a800f01f13b3e27184bc9d9b162c2d4823f0ba53b2e2f082a29d9316a411f8e9e9d8f14bc2484ec58cde138c2e786929d8702fc1354ec1873a10641d8476d8f4a1db275fc7390e5d3af62d085c29d7702c406f4eb9873a11ec1d74eb789ae12f2739c58d0ba91a5e0278e728d1f1a3c25586969d6b06e40db80268de31f943784eb38a721b2236dc6db00151b7e36f800a9d63165c3064eaf8f9e1f943db43c3874210dc1e14ead873a161423d83b0886b135c2484427886a109c28b4eab8e0a1d1e3f187469d5319040b287bd8dc61f4a367c5570f7a1f8c3da46c78d8e140c3674ea787420f0a752c06f09793a8e2d185d49d43168c2e947d18ed61b763df87d0859f053c31781ef0eca1b743a382ce9d3f01a410d47398fc61ce22f1c60b0bc6179428b4e9d8ae6009c10c8573004e19cc0c083069d1b08cc0f88e9b041e15642ad8e8c9d370034007821b0ac609aa74cc5e704d53a5e0a782ca8e971d1c3f1874a9d2b1cf43774e93874201442ce83be9d230e84028859d07811c2e26c84928dc71b8c385473d8fc61cf2747c5e70c1d3a3610d801504d51bd63d286f49d171bcc3b4c7d50ed13a260f880510b3a083a399c7d50e6518562c1803904011846308855b0c293a1e37c81178fee1c8a08ac115002a045a742caa10b7e2b9a741c5d1048e162c1514e818cca1a0473fc3830fb61f743ad45db8bb629342de8a7a9cfb1f243bb45db8b7e16ec52b45d98bb615642ec4e7b8a7611bc26a84bc87ef14ec26f854e87db0fdc1f684bc9cf317a430d4e77869a39d635486a70ae539ce1d0848b0b320f0a738c4e5035139be27281aa9cdb1ea4735c7eb0f2539a6293847f1ccf070c732c7950fba1c6a731c521038639862a187190f1b1fac3d446e58dca1e3272fc1d913bd3976197816d0351396e25186d28c3f1a94366461d8c3e158c30e4e598e461fdc3864e57864e395627381aa9ca71b4c1a3c72b0f621ffa0d6c1ad095a068a1a2c3470a2a0d12728c58d0ba1393e2fe86030ae53936068811e9c9717fc30285729c93130428d85449c8f14742a34e45899a1522721c51d0a8313342a040bb816e02ec28b4e4183d207f271fc04701e1) (ReplayFast.packedGroup 6 0x64424d81889f9b19942998fcca03718d47bc500b8c521b5c801cf250f81216e1b2885a9feb13e427581c49d8f11bc7634f6788de3d9a770c46f1dc13f061e383e6870b1ecc3b083849f5718a43e3c7c90f8d3ea62568ef69f3b14e43624a9f876a123221ac18d031e05640ae807d15ae2b4423785370cba10d242dca9f0346296c5338a650a42216c4bf830b0a821ebc3d8875f1f2b0dcc1c1485b90b63d8627383270cde194c17482e71f2a1a4a763c6511f392f5e2638fbc954711bc29b8fa8954314e436547458ec61d1254fc1a314b60dcc5328fb10f5e1ec43af8a9d861a0e0a54bc7f70eae0e0a524cf3d1f6127be15a898f8ffa1d0e3e487428e5709841a641a383460d7439541a3834627ba48ec15d0389068e5248a971ec2068c551471b88de3ea20d1c1a3153e06c4395834f1fea1c6c5508ec71e220dd44c786350c722f5c7d58a9c83472a7c0d8872b069e068c1b78e151d8e24740eb898e9eef199434d83731e590c0618087e89ec30d943954e1581fa2f567b083808e572a7c0d18e1513de29240d881d9131e05d438d8aa10cca1cac551869b20163fc2395ce1506f22a7c0d189ef149206c40ec898f0a661a943648fc106ee18d40ba871b1542134c33281cd17aa3ffc39587f70f621e443ff86d309d6120432e8a9c9c2b27bc54b8a9f1c2a2a8c1aa852d1eee263c7638a489fc7134c296846d02ba18e42408fd90cfd3dde38d8aa10cca29241ba8f190c6a18e454e816d2005385638d8aa11eee29241ba8fe32036263c1878e14a0371a941a48a49035e406a7bbca9f0a661c6c550866506de29240d8901b131e134c1878f76a0372a7c38d8aa10cca068c0eb891d203303f480bc1cf202b1cac3d887ff0dad3f8e54f85330e362a8433283090636263c2698f779eee05d454e8fff09aa1fdc7f1870d0319404e31a86c89fcb11b40ae8fe4a02305bc0b48026a01f16ec1f34a9f93de402c54f500d897212dc181500b86ee2922804c5370d993fee06881c2953f1c6c5508a9f099614842a287a70fee292438d8aa10cca3fec3fa86d309f21c8c0d18fff039e05d407e898f03aa2472803c4070a2d40162898438a0034004175500388de0c6c26d82ef20033a242494ffb952e0dcc7fd4f378a3e1a6c79b4fff8e461fd40e68ffd89f21b4a7fdc71b1542199454f89ef1f623fe63d387f70fea1b5a7fbc5251fb53fd638d8aa109aa138454e8881131d0c063f587d885ff0bfc25d83009fe71c7c3d887f09fb71a6c332846d098a18e47ed4f899f1219ea7f8ce5303993fbe0be8fed89b6069a0d1c1a31fd70de41ae831707313fa6281850506913f9e2368fe58c7212027f1c15902ba2a747f0c46f0cba1242787c379063e0e62763c71b15420d540d88881153a13540ba830f0cca0dd434d86d31d8e1f743fd48818a5a134c31c8f4c83472a5c787898f034614ec4f7888114923ddc54e84d50a9d3f7e0e68fbb9de20e0a7bbc17503621c6c550830f09a6149c0ae818d1e2a1c3c31a87eb0e323ddc0e24a9b8a762a6a799c44b02293c3e0d1853b11022a6e270854e95333bbc1c041a393de2a5c38d8aa1153e3ec43d387f70e46068c4c78a4910ff06c40ba837f86e207320d1c9ef153e220443f817d149206c454c837f123a2a6c18d81a31dcf0d947dd804305c92a6e38d8aa11f621ea43f587930e321484265887f02b207140e1834f01a21a9454d831b02d605b454e846d1dce120254cc9ef153e29240d8817d0e362a8454b8fb10f521fac3f487190a422a8c1aa81c502b22a640d384db153a18e4799437f836205f454b887f1e1e0dfc0d180931f770d941748fbb05c90dfe38d8aa11f620dfc0be887f069e0c6c0d182e905ca024c7ddc65b041d3c3e38d8aa11f621ea43f587930e321484265888110fe05640e2834f0d4a0c6c0b5816d153a11b47ef848115363b9e31a86cd05ce180c10748818a322a5c38d8aa113de2204297853314922a7455181b1098a18e41aa8f071e9a05644c7817d09c20c6c0d3488193de2a5c38d8aa1153e132c7d887af0f561ec43ee875f0e223b9c440871b154227bc54f8a971f621ea43f587190a3205f452481b11e1e24744f785391f75220638d8aa113de2a7c54b8fb10f561f7438887af0f621d7c26588811dcf263c1878fe1031a057454e8ee707093f860ba8a4891031c6c55089ef153e2a5c7d887a90fd61c6428c817d149206c44408f0f95460d540e281591532069c26d8a9d0c723c3a54cc9ef152e2a8c1aa871b15422a7c7d88a4906ff1ebc3d8875f06120dc41bf48818e362a847d8817d0f561f743ba87a90fd61e4c2658519110214e429b8a9b153a11b47ef81590636069c0d684e500e6024c54c83bd075235841f4867908f93f7e236817d0e362a847d887a90fd61e4c265847f07522a6418d8fdd813639ba7edc4810f261fac3fc86d09fb339ac3ec4fd7812602240134fd58cca3c627e9c46d075211f27e8c7d90cfd3f3e79287d68f3b1fdc3ce84a49e7b3cf41c14fcd8d9218d433f4fcb8fba1eac2a247618ec61d827e4c7fd1f8f1f243c54fc582ba18e478a4fc380f2063a7e0c15d153a0dac7dfc65d0a6e1b22763c71b1542134c3ed87110cfe063431a86391d8e11bc54e4fbd82ba06327ddca9b1f7303d47dbc0d118dd3ed60688c689f670dac195839a9f63132c7d7c5210a89)) (q (ReplayFast.packedGroup 6 0x6ee5688ad90376068c03e815d098611b4370837f15ba14b42a087a90f561fac3ee87930e2212040c4863506123bf20ddc6e1133606ec831c66f208d06ee1bf86e10376266a3f4c5910ba906ee56e852d15a2130c56c85450f521fac3c9846d09020ccc3f4869b0d7206ec52d8f4520c30dbc82fc66f0f29413e3378692a08f18d482350279e420f827f2c2c90eed3f8e2f98e228f5f134c2968fe48eef24bc56e8ad30c2203d42f980d119191b8656d837f15ba068c33286e113360c442698fe315ae1ddc26a84d715b22b448278f9a8eef2b6c332837f15ba1b844cd81a306223f8c56b87af0a5e134c2de86810fbe1f243bb9026a0030ddc7f847af83462b6c33286e113362b647cd84d306221ebc3d887e10b7a1a02370cadb0cca0dfc56e852d0346400425f84e109b6139456c8ad715a218e42e086e10cf540068008ad90a760dfc56e8adb034616f43fa8ad70a5e153c0eb82c9103a176470147f58cca1a6c26286390cf61f5c3fb87f50da1417674482e4a0032b6c0d185bd099619941bf8add0a5a15143d787b10fc21a0433d83090c722b5c23790009fdf0c6c0b68feea00318d431c8ad702da400282dc1750399412e2de904aa0b305640d350578eae0e0282ac6a30d4215ca3b1c7dd0ee91c863b18720a0a71a043eb90518fee1fd43694ef98a763be2827c5c11dea1a02826c66f0ca60c743484f459e8a126c24c8ff09f9719bc19386949ebf0ccc3474aa38c4610f42f68f5e90b7136c551478b8192107a38cc46d08fd1b867e587da891b03440e3437f86fe14cc0c886e0876b12347b383b50c1d1b86370878b10b60dfc29981b1034641341ba87191fbe12fc26e8175209e269a38cc1a30a76153c0ee814b08c217648188718a09f0dd47408a970b822672826c30d0616269a3c5c37f0a6606443c5504b87061d5c3ad87f70fba1c8c3ed81cd09461a0281dcefb0eb13f363e086288f170dfc270885b0dc214cc29d81b10a9e075c7e684970936068c1ba81cd0e461ca43fb87c90eae1e2c164903b08aa2a7449c8af701fe110a81dc1a30bb22a7438c4fcd86fe1384299853b0a9e075c7e650318b7a380a812c7750fba1bf27e6c85b0dc20dfc0d18375059240c422d80f51f9a24e48128af0a063068c2ec87191f9b0c342de8e808e332b9c38ac5bf1c051c4e1d48e2c8dc30dfc299885b0d4a068c370871303222b6a389c99b0362134c818870f0e261c543f587c90f621c643bb87e113360c4426985bd0a66409c26a8ad70a4e05747e6834f0389409e4cd853b0a9e0774230845915a22b5403e8fc08dc30dfc29981910dc13fee3b886f907ce048c1e380d11f7b2b542288ad29dcf1e1437c46e186fe2b6c37084cf15a2224e230881d925e116c164902715a51b860d1837f09c22b6c2de88930a661a94332817d06ca0c6c37086350cba19ec56b87d908da149c3f587930902056477381a88dc31b3417382e9009a40ea248c52b1ff510d63ee87c486ff216c0d886a503461b8421a904b103a2694185817506fe1c8c3fb870d0e2e3ef425f84d1098e2b9457d846f0ca214dc7b38aef0a5612421bfc1b106fd3ef67de818d15f60564763c4d91d8d207682586e1103a130426689a30a6e064240ec85b0dc210d4825866f0a4206c435283750a8a41043d3881d0fee0d94329831d0e460b9c17481cd009a05cc10783050ab2165c10d86cd002e14dc0b84f078a4e3c1a825c6e12093139c329866f208f0c9c34850458ca61a42821c1f105cd3d861d483e0886b1b8442d81a3112e2b6444985211ec2266c0ba84cd0a8241043d5836f0fba1c4421a83090cde0d943299021036e06e418182e705d20604808903f809a05c27b0c8930dc20d947b050358a7214dc56983a915ad3ffe2278ad4973f0b9c81a82e88dc3068c42d8b9f0dc22c041868a97134a0c6c1608dea952f0dd4332830d02ea292654b8ffe8dc3216c5cf8a49207d002e00587a50dc140fe29081b106ea410c8208309134e40fc0be87a70fee1c8c3fa8eff0dad410e1ba852103623e647ca50418a4206c47c8503f8a8a392425f8afd15471974551503d82ea0632819c7af0f621d7c8194a4990b62e7c52481a29dff198c2518eff060529261868371149140ce1868f94a03701dc0c744918a6e1b24248834f02b207125cfcad9173e078456d84cb0a42068c2de85450f4e1ebc3fb87b10e461f848198665203540ce449885b036214141b290330d0219ec18486350d8e0ba4173816b2077165c10750378462307280dc6a5203619ea5cfcb9f206d40e62368159090140de1648d56973f2e7c56c5035809a083a819c4a3039a0dbc8104b9f95b6132c290885b034616f42a28d890f5e1eac2ec87b10fba1f843888b9f133640c60ba831108692e7e2de8d89173e2e8426584e501360fbc8168681061240be0be8e6ea05b198c815c17d09793cfe04d817d063639ba42dc85b0a66064479f50298d023eae7d587de9e7f216c5338533205225fc2698a5b03460c3435285bd06ca1b2431a865d0d06298c3f0846d0a4e057479f47998f621e62814ca670a76068c270854f03ae244416485bd1c06176422d8a5f204f03d4812c0d119251c0e3b18702a047068c054901f18591e163fb8784a0431a941b28348a03f01dc03d899ca01719948054e9983ea3a6280ec53303231a943298f788313) (ReplayFast.packedGroup 6 0x1f8e0c087e2a12f1ffc84acf0103a1399e296815d1cce1eba849c45b15a1424618c825ea11f0ddc820508d82ea06c40e5508b8d361ad2736ce491cda11f2844c5210a8a06c4843c7a7022e072a813c4431f921b523fbc7191cd61ea42a2447f9e5e1184568908715b616ec22c8ad5078e266c268845f15a611fc3fb90890a66409c56b84d50cba3d347ae85590ab6163c30b8d84a04f148c1d490270e314226797908708c22b4456d85bb08b22b541e3845f15a6100c56e85f31fc310f431186e58dca1f2a3fbc45f0fee05642998fe11401421e797845f15a611fc78486111e123d0c56e47f78fee2b72807c3c7201d421633290838d361b4a797c99b03762b647978a5aa1033fd435c4f2f9402266c7978e44a0ff17cc313507d8fda1ae283dc599077d3f461e384429e2b131c31c852509023c5473584a31fa141e6201843ea0ef146c31c90738a8a39b4240447f826a28044cd847f15b6134c0f0854b08be118422c854d14b62b4c5688ad5036216ec1e3907306ee416c393876307c20e9c1d48ad720eb19747ae507395a62b7430885f3021233a23c9c4d709260fac3c94fe182ba2b5c26a8fe0a0e33a4c175506fa02a416a836c58f077d41ae269815d0f5e3c4e789818a9fff3ffc33d50018cca1a6c80050698db61c127ffc49f07c13e862dd86829e23100c21e47eb84720c1223fc47f0fd63c4478d8ad90a5e117c230865709b21a3c7ae8f690b9620727a6cf5d1ed205bc1df4f1b8a7e0782788c32508fd3b0627a86ba9d3712dc34a481d809e0efa3f5ca0113362b5c0ae8527098e1fac569881d0a8a2b64230845915a22b541d483c71d2f100c38c87911d071e1421e481d95a6266c56b815d0a4e131c23f87a91cd61c6424083a90c6a41a456847eb88be0782212c4250a2d1f9634d8fa48dc3163c1dd46df8dbe1ba223fc81d0346266c3f2892f00ee280405586e1059211fc60187eb015120763f281e714021f9440e8fa108fd2a7e297854e8fcb2804741837f1336068c37080ab15ba14b43f28ad100fa13442df8a9f074e39743fb4e83828e266c3f28ad109a2068c03e8a0106fe2b7429680ab0dc216fc54f83a71ffe397629a8e5c953f0fa43b987630efa1eac2a28ad908be116454f4e5d89b23972734c041008a123a032c18100ca12f272ec6571eb91f96500837f15ba1f9422e87f79fca2b4a3f5c6571ecd1f9623081e08fc705fc01347dd8be6106c21e87850ef51f6e74185d8876b11bc1da47d58a4e3d323e7c46d1cd11f2628d8f1a8f7f0d5478841fd8b1207f23ddc5811d811ed60f78e968f6307d474d461583d218523d2c4db1cb90b360f782cc85a307bc16842cb83de0b2a131c1ed04c50eb61ce83ac875f0e741d743b1873a0ec20fdc1e903f508060f48200890311b4240447d88da11f20ffc1e903fd07e60f481f88e031ec4380471f8f621c7a3bcc7b10ef11c1e3ea87068dbf1f9436f47a38fca1f3a3b3c7e50ecd1d463f287508e631f9439847818f921e0237fc7c90dfd12963ee84a48f431f743ed479f8fd61e7a3bec7eb0ef91d063f5874089f71fdc27d47558eaa1eea3b7c7550edd1bae3d286ea8e9f1efc3a747098f7e1c222abc7e30aad1b6e3f186da8aaf1ed42ab44fb8f4213ea3cfc7a309f512963cf84a4842716840f5c1eb04253d9e26b85351ecd1dd629b87749f97139c7e54f41864e3d02756c03b1d593b0e0fa8ec2a0d30c947624e9f83e63a7a830c5ab1cf10eee1d083ba87830e841e0463388e618ca0abc47502ad083e0f8820e8a9f14ec2a7421b83e6086a24ac46f0929123e237848e892711bc2494411874a10421dec3a107790efe1d083be87b30e8c1ec426b83ea09aa226c53d0899395e0be8e569d9307cc7644e8d850a3a32811c3d109793ffe56986110be630da7fdc1cb09ee10fa3c9c45715aa0ffc22e83a70f262b4a7f2c6111e8717cc6c64a9f95a62b543c9c5f30806106a3bac46f0cb22a7a391c6e101561dd43918792912714f41e784bc8f271364237865702da1a44347849309760fe4738477595b22b4439184c90dc202ac26c846f06fe2b7429685450f561f743ba865702da1a443478493097616cc1d381a900e60fa2391c3270dc11c4623d8bbe88ff0dfc7f240ab8156224c37080ab09c62b5c236837f15ba14b456c84c108fe266c0ae85410f521fac3c984810c6a0c7477e447f81562b641bf8add0dc22b5c260852d09c615143d387f70e4611fc0ac83330e22078c04d877782fa39c2388c6e109c60dfc0d381ad02e6026c52d892f059206c40e580ff1ffe1dda23fcad909822b7429685450f521fac3c9846d20c61202055cad70dc20dfc56e852d03462b4426180ab09ce137c4cd8ad902ba01f42a087ab0fba1c440c581bb82ea296a055cad715a2130c236837f15ba14b40d181bb0156266c0ae807d0b7e3d0c3f5879308fe0ea45698fa188be24bc16490229e871dcc3878fa0912f12841f340ab95ae06ec56884c30dc20dfc56e81a30b7e02ac0eb8a5b125e06c403d8ffb0fee296c199869b20c23d0a055cad703460dfc37081bb01562b442df8896886b10d43ba50678fe21e0e3d8878281572b7419986350a762b442a790470d1e14c43368ad30c2217542f983a9015541963cc87f0912f14ec5688ad715ba225c2a7853115a618442f983a91b06362c6bd858d0775))) (q (q (ReplayFast.packedGroup 6 0x2b5c56883a919421fd62cc83ba85d70bac56d8ad700fe2b743fa8fbd0b76424a7decadd037601fc50081d7218a24ba770c5f319510bae175863515ba3b840dd807f14022b5c2968a5b0362138434d817d1f7a06a40ac908109021e441bb81171e4a3bfc3695081837601fc52d81d7125e126c24c8e529f7b06ec03f8a0101563b84337817d09c20c1412086949def03f466b42eb95ae0bac0ac8ef715b6280456e852d1fb53bde0dd8ee100fe138477e42eb85d62b6c0dd8a0115ba2b5c0558ef7013e2b442dd87f49def2b7456b8639098a3b8423681bb00fe296c0eb892f09c214ec0d48173187a3bdc7de845b08a22b4456a83dd01fe032c7fd4fbd95ba2b4c3088f7e9def18e426281bb00fe28042968a5b0362075c497847d0f221e5c78f81170f021fb40e590b501fe3ef2175cee1037628040558ef721e21a3c12682ea9def06ec03f84e11ded3b860dd8a01065e02aa205c40b087134367ad854495b305ec0524793816a03ba25dc073035501fe25d807f10b606ea25dc1bb00fe05b425d47239df63c9c84044bb95b22b7428f81bb00fe136c25d8adb099615143d587ad0f421d8c3e3872315a216ec3c98ad30be6188a3c9c5351ed6123c31a83a71ffd1c8e5008ad915ba147c25d8adb099615143d48f270efa06ec391807f09b63b8404f8ad30c2217cc68687930c6a1af435a81bf208f13d420f47938376136c7708ad309260e9c1f984210f26034449744bb83762804391807f09b6411c19c90ed0cae1a4423584bb01321e92876c1bb09b6195c7b550d18f421d8c7ff50b58be6434420d506383620712823c1bb0e460ce403f86571d8940d620184faa05b19ac3194d658976069a3fbc59907811b3e1e38f108c6f146c26083a90fed101608680268793026487643c58cf23592082c3650d99032e0dd80cb035205cc259902d094901fe1e28ad115b22b5c28d84c1080a0f2456d85bb0a861ea47358105125e01fc0ac871914020e9c1d4903515a6296c2a187ad0f8e1ea477d87a70f0a06c487781c315aa032420384390bda18aa03fcad915ae0f1456883c915b618dc28d85430f561d8c3d085bb00fe13040dd81ad00e60fa41f3849f0cf611ec67f410595b22b5c1e28ad107922b6c3678159140202ac10e81048d9f18dc03f81bb035a02643918a008c6f0c6c0dd45fb813206b22f7c6cf0bf5101603f8ad9078a2b4456b851b098206ec56e85430f561e841e48adb0b7618e483b90990d0605641e5c073061206b21e4cad9078a2b4403f8ad70a36150c3d48e6b098206ec273866f07920564823848087933d040dd419d813206aa03fcad9078a2b4456b8a010156087403f8159033a2b6c0f181058982146c2a287a91cd61c641d48ad30236041452d419d95ae2b6428d84c10a8a1ea4735807f02b212040dd819d20c501fe0dd8a01015643dc56c8ad7078a2b4450080ab216a0874260851b0a8a1eac3b187a91cd61df40dd8183112a224487a8adb00fe43e456940cb895212e40d4407f8b760ea41f4871908fa0f84016815b0c7618dc1e583c900fe1b9c36d8557019610142f7841ea1f324bc52d8413020b04142298ad4820b16ec0d884c10a3615143d587630f4e1e140dd8183112a22441e383e107ce3f441d58057020a01fc37386e90db61bc40ad80db1cc543de04c81e2a1eb06ec0be90f0a1e7172c2b950998ec61e8484c50f189ce0ce40d450ef81fa3f42876c32f035943ae2ce8ea6a1d312ec0d550e79f8e1eb2872c4a1087d0f160dd84e515ae2804055809f065e0f14870c17d03550f1656c83c5216b046c0f143c5837624bc52d81b10982146c2a287a91cd61eb43e387a7013e139487081590e32398c1d3845d15a6106422b8ad5078a42d41ff43c58f0a04241e250e183761dde197809f0eed432e27b81caa16b16cc31550ab9e4a1e1434d86d1093e110a797c5e10c1d11fe26a8a9e837742ac23f81ba93370e9c31a8f5c88ff42d479784d51df106ee8558ad721ca2b448708a011336057423f892f00f206ec0c590cb0e1906ee0dd899aa1cb280485a8f2f08fe24bc22d8ad301ea034422a861d18d5430677d81c2a1573cbc85a8add218214c48558ad709aa153a855c99b1e5e116c56884d108fe24bc03c8a0121ca2b6c3d785bb20d61e5c25090aaa1cb42d479790e38a620fda865c117133611fc4978a0114b605d40d890caa1c342d44cd84cd09a62b647848adaa1bf168c30d4f238752148c7918718a1bb012c1df50db887a3f2436850d982ea03fc0c590d79f023fea86ac7f91cd61202869c3c701fe434c7fd4f139e261202869c76307cd434627a86b487c70c646b4418f89a218d424a83a707d2063c1f150cf8a2210e2866c66f0d29432e07e81caa1931e0438e50c78b9e172c1df46c58d4a1b12862cad30c22430e07a90bf8be642fa860cad315ba17cc308847f125e280407a90bf81a232a285ecfc70e5142ee3528516a07318d481c50b98d361b4285bc5b307cd42d623f81dca167011c07750b18ce218ca857c43d215b13d436850ab9cfa0f9a854c69b214f19943684e5381fa0ddc72981d0a14b010405150a38aca1982850c3e91e4211f27fdc7270f123fea84fc7c30c4d063e2508679031d41e633286d2878b0f141e79078a13b199479b5079a0f22b5284dc0450779426631c8f898b763e22204c4090a2d) (ReplayFast.packedGroup 6 0x430c2d98451134203fc8558fcc8ee7016c23c83dd03b605742638f7314d224447fb8a6709be0c8433790fb0d2a2b443b985b308b6297422880791f8229827b9c15d0a4e076c29d8f731fb6226c44e893b1e6a18d418b835d06f2431417f834505ce0ba40268e8d02e2005c23a815502fe16b41a48e75041216440d180a10b7a01dc6134f7383b6443c79a863506f20c5c1ae8f72a223137c77ec3211df93cd60ba81b1098e05742938f1309021e443cd81170e423cd40e5510f9272442626f83210cde1a541bc835d05fe0e5c11f82c2a18723ac4d486112186267a880c45b15d12b464888a690c2203d4500d0bf14bd0f7623c83dd15f6298c84789a287bb016c1ee910108f2149c5009109134a39243d487ab1cd61e8418b836b134e19941bc903f218a18d417f848108fa19ec0ac83a70b6616ec2de82e5133a068c11b8ad0a21b1e4438c510b809203ba884c47902ba016c1ee852714020c5c8848a6503620dac1bc8a01207e420631a84810f22045c840510982ba149c72487a91cd6120431a805b06f20d8481f510786f20e5a880c3dd00b6077c329866f06424402882c321218a4132880c68f0d2212b4271836106f21b1c1cb83070b160af47c643dd88f20f748808a6314ca39243d48a6912fe39ac3d78a66a2030f7453183dd12fe0f74500847914ca016c7cd87a921f7149c0ae8e6b090218d47c1c37906ba44023cec5570ec90f76500847900b6077c88283dd13462bec57e9041062e05d41b7835d068a1e740ac8f830622068c15e83968f3b0d7418b90fb05d20b940dc859b0cc215a413543dd82360f744d289a9134e392433bc7a709f73c9485443dd8a4e05741ee8b031fb62c021eec17502ba149c23681b120823e6c7c1836f0f4e1ea43d58309022e3bec7358f81039607142408719031600c402b84fb160a0c4433b879d07ba020437487518ea20d6227dc3a70c6a057429381c5069e070c064846d0f5e1ab427d8401082e0d147f482e715e210e4758c5e71d6144160ef805b0cde0c841bc835d218a0e5c34a82ff06060af4881c5a90302086a880c66f0642431434982ff05d20b9c02685910472083a87fd0bd0885406e188901aa1fb02e413550fb86f20c5c1a482e905ca1a9c872c59b0cc142be08481ca9ea70ddc7a950a1822e1e9c2a1447980b642bc0ed88fd13ba25ac5048175098e4394299901d141a43ec50180790b7619947d186350cf61f7c3f08e7d1db60fa40c58479214143ee4ee817503b623f422d8a0508aa281c07f840308821e3c1bc872d204206bc0e550e580b642bc4b58a0913ba076c47e8a0f21ca283487cc17521eb1a6c877c6651ca54396507852509be0c8433786910d2a18d42d990a121ca280a850c4c702ea01e485083a9140a11448698a06a1cb283c2e7845b0346184450280770be60ff461b50af9416016c8728a011412146c8578544a1cb439450550ed81fa0482872ca0f141239243d38f250fca2772865c5eb018a09aa862c4ad09560de418150afa15e1e9a85bc11b03bd42be08b896b13ba0de481081af21030ddc82d503fa0420ba41738155207d3fee332867e8b9b17242e685729fb317842b94f73872e0bfc1738c539d1a0d125f8cf250fc92b7618885bd0d052b6e07f90cb08812b5e2e7869495ab13dc20f4ad381fe072a568d00d07fd296e2f98a04940328044d184cd15f5280626384c1134906ee3b78736815737f423d8d0680ff16541df405b837601fc270805b153e02aa497c5bb099e199420183c7087a1e247e384bb0ffa13c43684895836207321ecc3d9097902ae055807f00b606ec270854f0a622b4c77c8add15ae05ac44a84610c222b441de85f3075238ba44ac07f00b606ec270854f0a622b4c5008fb9125d02ae03f805b037613842a78531015522467ec867a81572b4c56b81bb140202ac19781ad0132027c04a892f01ea2b441de80d1075231923e7c7890ff642ba25dc7a10ec6129434083e702e60c2425d42eb865e06aa02dc1bb00b6216c17546e18e2e045c3c286dfa1ca072a02dc1bb00fe280456b852714b606c40eb892f00b6056436f8ad301a2070c38e86ff0dc22b6c26287cf07522b4422a8ad501fe3932370c05b02b206ec03f8a0115ae075c497819b0dbe2b4c06880f505d60dfc270866f1f961a442e790808dbf01fc17585331402149c52d81b108b611445688ad509863fec38b8791038a12041a780cb8c6a3dca02dcad708da06ec03f8a0105d60dfc0eb892f216e2b4c07a80d118a6057c0ad832f218a2b6c262805b15a20ea42dd8ca10dc2329202dc07f05d606ec500837f043a296c0eb892f0306225444883db013e39c422a8bf102f62b5407f80cb1896016c0888083015a1b7a862c07f203a0baa85bc07f05d606ec2368a0106fe296c0eb892f08b611445688ad5098603fc1e390b715b616ec7fd877107ce01cc19780ca9ff706ec03f8a5b03ae24bc3c290ee819706ec03f8a5b03ae24bc07f84e10a7606a406581731ff542de1e381bb08861e243b190f500e642dc7e5509381fa073a7dec52703621c643e78791023a045c0e742eb80fe0bac29781bb09c23ef4228845b15aa2b4484990c521da43c60b6848ea1db2b6c26785bb0c6a0f1c0dd807f14b6075c49780ff074e43443c48442a18b424c32b82eaa12701fc175852f0376138438d508195a6)) (q (ReplayFast.packedGroup 6 0x13247d04e1586e23852902c5e7240945ae1b4916aa2f715f48bd50638a42418a3dfc1b10f7d46061b592288917166424550c5817246020fec317218907a60f481fc8f7700dc3dd51f989aa47e28b1c4e122c51dd626b8774a46b1a94919c3651f7d3f162968fc4a463452c36a52018d360dd47a242098412081c900522f83b211fa75bc46f1d6d48b60be809f0f491f7620185290fb948ae03c8120a453194c363522789560c12912c5670abe174a911c0990ba948863fc8f270d69487e26a852f1eb948761d090f189b643c290dc09f2421486630c844ca42f091410752158a2a1b2a909c82f0b76208a908c3a1074613941ff520f89460732906c1f718ee09f463d43418682145a6e0c6a50d9507260e48c271b4a08846e0520b848e2e7a904c24723d1481e2738471074640ae337902aa40b0a243075203861e4532900c2ff042a085c75a8e75069147fe1b191fd84060b9a21acfc1086a18aa74bc3c70a5613441d4815d1d2d47ee3c28f10a3f314bc24750f3819e034452f448b89160f023eac5c721e51af626387d48d6f1adc27586bca3ef17d431351f5899641da8f9c1b11e89470e0d891c29e93151c7a481ce9f2313ac27c8f908787012c2ca83c2a3e315ac13550ab817242aa8f7c38323db3bbc36b516d809245b28f5c55b041d47a62c891e78092083a09cc13903c547960998114a3c718bc16851c7806a475a5d0cbc317420dec0a591c6a3c3164412691df8086083a8eec6eb0e69476e2b1860ea1cf100c34d90e6a3b300d405791d7a39208028eaca71075229aa8e9c62f029e0b4276cc2f10a111ed676c87b4a3a3018c10d51cf8b52086a5c0c10917012fa629e861d17d114262838509069147361ed8462833b0cbc0ce51cb8c5e18f28e4d12501ad471e29d81e2a38b086c00d8572a3871a6c7a2421984320c128e0c109039d46fe11e8063237b16ac10d51bb80b207aa8dcc11b022918c608d80f08367018c01341518c6205440d98ff083f71ccc0fd51b7863606aa8dac53d0c3946ce2f490dea363192c85851af836214840e151ad863a461e32b9186a3570dbc8d4cf250da91cee3aa873a9d3f16ac74f41f9806a07e28d3c0bf00d204628d2c4e70d29468e01b83ad1d1603628d0c02f1c81467e2f382891d853db62f085ab1ed9467601a8e40a3370fd4749519981021dbc3765159807e04948ac51978bc2182a8cac4d90a6e19447ae519387f2163c02283c0a30f139c0b68f6b230e124a732c4811cca12428c8c4c922a1463e26485489f1f125c2508f8f0a89463626785bb21a1439e8c586d10932127c2a290e70879462e3fe87ff1f8e3d6c21e84970a8946266438da304fe37c22e5c5cb0d25461e337817d0d2606a48c2c0450b1e0fe41df51838bce165c146860ea3030a2c02480f6a2ff16ec42251658f8e1eb2742c3db0ba1376e008801f01dd36d62ca85990d8d367e2de89f2983f16ec4f941c9839208bc1118c1e9833367c6fb41c9839230626cfcdab04f6324a697cc0f1a5e088468e4d9d834616f47424c9d993a3684642827b1bbd3276641827504de31f2641d1651b6d3206637827b1a4531de6418c9d190209cc63b4c9d84f23672641cc9d1b6a09c46ed4c7b98f609d413d8d9e98f7320c1378c7aa2fb0dec15d81d507b945ee11181faa28f451c3645179801e00740b85177801a005c0b85175817a043a8b9c021002603da8b8c2090cb60b9a8b7c8dd0b7622da8b6c597041d45ae19482b7072d45a638187b2a2cf03440915165993e09c46ef516383b23be26cec27f1b3945866c682791a8936560468026839308a46ca41c1838213b40e4515f899615128aec44109d215128adc51d0a89456605a80f0a0d3013424a44f3809a0144247439f8ab6186a0dac02d20b6074427981b1036a06cc02b84a502ca0e7c83451578282324a8aac7c70c4d454e1ab81c6a2a3147c2a2514f83ea0d12860c72501a214ac860514d89a606324cdc5291335452e27a843c93371a6c2f984d50a5e100c85487f90efa3c9c20d899b0d69452634d8e52a28f140c282834aa28b003407851438ac617428a0c0470096123a89fc0b5022544f63aa8736897312b425c83fea0e7146c839513b83760eb289cc5390c121b2a89bc44b08cd44d62018440a26703f408f51318b763622897c1b120b544b63d08680a2570ea46c051298ad2183a0e9c10921fe074a86cc3c721b1449e08c8459021d449639986f2a24717e435d5121a242448c6e7827b18fd448e1378271190d44866d18c7304ea366a88fc26f04e637c26eacdf5192209d46ea511d8b76402a72cc1751cb2416a88dc6d722333f3c34050d980f2436288bc4eb0a8944561fd83ef0979169e2d385a50979444e28d8480a21f130426384c3137544261378dd6a1f70ea438c50efa0ca3bb2861c00f04d542ae1478e98a0df099c2b9502f89ba153a800c3df1b013fa604f8323205d3f6e1bc835d1fd1398e1b586c694c306bc810477381a2398a23cc175036240021eec47900b60f743b98a6314c2268c0d8901d15fa3dce3328ad186ee41ba530c9a314c605d40ed893515fe1a6c88490ef15f91dce02d83dd0ee614cc352836106f21b2c810834501863a623b9c05b08f20f740ed8773135225fc53089a7098a199431c90c308b626742dd867b09f61f5a530c9a911d6137c190866f0d2a) (q (ReplayFast.packedGroup 6 0x71451685f324ad3aae0a782cb1d5605828a6c1591e0b0c6c782483984ca0d3233fd2d50ffe3c043fd8f8106ea19fc1878175252e063454b914d20b64bc431a815903620d3c96488388cff4b543fe87c70cfe4c0c93a530586aa0e02981c47f08b64ab44dc467fa5aa1fec3d087f91cd6199426285250c724a2c33f87bf1e320564184830d069e0d4c172896b040625a293ad2d50ff61e843fc8f271cd61a6c332837b08fe4c0c26285250c724a2c23e867f0f7e3c6493a815906120d3c6ab930502864c1e17282c504060b1a982cc6f083225c2981c9c10a5217cc4ba83550d754c0607f92b7822a3312100c58904014aae034810ea2830ea495586ce89e74504078441b88364adc35a4053876e39a48a084f300a53c7678e81cca49b17cc29680d1038e1c7439087810fe64932925c4cb06ea19940ba924b1f223dbe3d38f6f1fe14bfe2659150a0b314949454f218c7214941e384cf20b219f418481a703560564039928b1e420f9a82cc525099e1f643ef8e6b1cfa4a2c7e0815900e606920e2c1b106aa07340e2817320b11b9631486e508853f7e1b88fdea5fb14c454d52fb920a115448052f986e2073a97bc5290d7613d420d52f58f8e1fba370c0ff08061b840e352f383623852978c66506ea1a6c79640858806021255bc5bb156d4bbe2de85bb15494aae95592e6a5db0ea497352eb8e061e6a2f5c3750bd54ba629183a90b7639fa973c4c50a4611f2972c4a103994b8e6498c2d023a335a2f5c6651492126c2f550238ce6408a202c28b08094b8607e837724894b7e10182e4a5bb16541dd4e7f899e39fa96dc6350bda1b1296cc98f056546c68d88572a5af16cc7ffc6350cf51e2e14f829d0bda1e2a73fc47d0f2e39ac73e87d91ffd268e8ff89a28bd739fc33f44118bd6104296ac375210949d61ba9274a5a71f0c31552d18be617dc49d4f9389aa3e4a967c49f1e213eee18781751f754b361338e76a5971be409052c986320ba2963c37724914b161628e04a587034c65452c18cca493a95fc7e32526224a896cb0b163a16ec201912ca57b1bc437452bb8b7618aa94bc30f09a619941ba9296a5733a1c08f52b7874e18d490f52b58ce6085c18252b38b161742946c31904060ae494652b1880640a235cc6390d713b7e3ac84f91ef5022e0458026836b0ddc842418d861e05d4269866506ea1a6c36992490ff61ffc3eb870d1e0219fc76f818d0c7206d2302c6590c0a1b32924c1171e4a4922957c78508894ab62dd8628821b042489a408b8fc60854045810d07ae01c2896c6231fc21f1424f912ca5573f1c3cb52818ab24a02954c55f0ace174290cc56704350e8e2b383a30ad60e9490c52a7816a4a7a952c24524f14a8e0be8306a5430a24308529f80be043a94ec5bd1b1143ae02890eaa53736d41dd511b8b7a446a94cc59324094a5e33f87d7022e3c947fe905aa52b199436b52938ce619c472551198cca446483c52918ac215b430751198b7a4462729c1751ca541ee26a8f9320f647e2947c21b00da0c0a920c3f51cd20efa894c377248115762ae9128a51b022c10a82548b9b07c40fa829c8843097c2e68e50883b107427484209ca3097c12a85a91ca12ade2de8ab69f9f3f3c7d34ccf81fa333a944d2890b2a145c354860aa0db0fcc836528b898a3f9a944c5950bca182a943c6111b194a1601e8589075e1db439a81fea507179c30552818ac6182a93fc6b11c6549f625584ad0605499e25684ab060a37d4933409187a602441ff527b80be028293ac69b24e915a62ad85690cc149e62cd829123cd49de1498610a4e30a1c2025269a4e249a293ad221210949ce14b8610a4e315742b4860a966f13142678b36a4df37d47eb518b8806462c36b526d8c6a1f22202c0b901e5042e0858404a4c319941bb9260a4d710543fc52698b26198275bc53d079e3ada933c215004d422e31c85f9211510567938e6b0a52131431c847d082a40a2736c3a91cd9499622683cf08d5314e18b8379072e0bfc62982e4882b105435a526383e20b921dac4d7076949867c886d2a4bf18d4366525d89f2073a92dc07302b2490a3aec7c70eb949662dd84baa4af0dd434d90850ff21ff44008f270f8e1d8435a862b0cf20e0a92ad1350dca189a8f7c66506e647ba929d1350dca41fa928c00d001e043a7ddc0fd06e23eec0e84e8186ea292424d8e80887f42f421f524b822e3c94925524f86ea3bcc27c8f2ca49b1aec823c4eb208d39ee33983d51cf5292633283751491492e1ba9249a0f213e482d5247823e1be4922c1171e4a073c27c90788d03134c1878680860319ec18086b4a44f369c88f8dd2a44b0e8c23884bc9b3f17dc3134c1f9b3e170460f521181c603a40134c919dae162c8ed4c4f992211ec627415782f2055a6b2c4ab1ac9103e0bd8070818f103c0634df583e60c126f6c17d244e06aa682cded1bea11ec68251b781364894908502988da148c3cf4e83909621340134085810a18a424b8e830f81021e89a86e50c51021633290288003021400080868d0705f48db467d8cfa126434152438b763c8a920c665247f1b5c7e49134833b05f40ce523d90f221f40134f198cca0dd478c523b8be648e62dd8403078e3f8287dc52321f548de2de85bb132547160f991c4891b14ac246501b89a6406a56ec4d315b93c8e2618f229f43) (ReplayFast.packedGroup 6 0x19947cb91ef0dae0d4418483cb0ff21ffc4ce8e6b1e02073424d836504060b9417381590c6a19744dc85270901265607286a50fb20d942999013252d264e32e8f928fb3264c7f38a4912ee06c41b891ef061a26544e483510fb22692524c30f02ea29224e4cbd50212115c4e44fe7a496264c0728fe70f4e3c941b89294a0134b6c3124fe789963ec4724854512ea147432e8f6712e13e862de86289e4336d475349bb8cba40224c9c99313760c3c0ba8a251e2f06c47ef4993a49625bc7d887b30ec20dc43d7838107960d444ce87d98572355a3d7c371070518ee1a891ea87970c341878992875748d4072c0e502a20f2c59487af136e0eac22f84e116363cfc588868324b63c121d5c7af02a203944db817d07962ca42628b2d0a3639243d48e6b06363f7458890590b7635a46c4821d07920674189815909561d3424087190fd61cc431d83ab03fe348a35bce7d0f590f2e07281510f5e3fbc4db43018c3a3642072c3010d6e117c0a88f171e4218e41e58f3f161a16ec26280e50fb2199433d4f1786021adc79084c50a4a054472487a91cd63f9c0ac83c908ba4c3a072c45f1156131431c85251cd63c9c7f3815925723c5c77680e5037e31ba1e5c3010d6e117c79084c50c7214940a8930d1e7e28442a191f50f5605643d0909907963e8235bc30108be05443d7896d03623c8426286390a4a0c044d991510f523bec7358f27221a3f9c63781bf1ae61adc1b185f500b53c8618081511e42117c7f7926f16494c3e82c929d8cea176494e8aa49e430c043d781511362117c3d781511e4226ac26783010a6a26cc4b6851f036245443d387a90f561eb43c28efb0ec61f1c88685bb08a626bc551c3c707c20e9c551504786ee073a790c45d06031ebc0a8930f263a0c044d68b1508c22c1c2dd817d09c211647908b1286030c043a48301261e411c270931d02a24b9e497845916390c06987904709c206740a892e708c2284455285f30cca16f418052e7a61e411c270931d02a22c2c04d8682a08f4c3c98e87af02a24b9c4d84301898a18e4294867b06021f643be8e6b1e4e411c7f381bf0d6d4b9e31c81510f5e4c6c97383a9263f11844d5531d88fe4c3e987815124de2c9458b81510f5e26cc98e8f3f16194c762628639261a14b41d4847d26371e4498ccf2503694c5e0848444a61f1ebc98753138b2a164c7ae530f82a23fbc4d984cb25174544896cbf10f4d41ae1e38e6782121b923d7c1510f5e4a2c596845f1ccd3f1602381709ccf05443d7928b165a2c6c50e81b102ea1164591810d021222063c7872d03951ebe987845f262606c4987817502a244b44408fc51cce41ac31c87af06ae0c4406480730f22016c08b81cb01f6053415c8461154e4ba4552512da626054433a912d06120c4498b8b15155617cc864805b23fe49a46c6512da61e054498b8b150be6118458a84d308b244b2864c1b121914c5e23f930ea62b1a6c3328300a6274c3c22f8151261e118422c9239a472284a988c20305720a9291cc5f3142248e450a530fa51611e498650c986ae03542fc930f23d64324823530f8a5a0d5c2fc91eb1fe61aea986c1511431443606480eb22194a2e94592431f354a2e0a88a1d09a6490c8a8526f8996491e33b9150a4871e9c7929260a21b071c1ab805aa16b0ae402d50598cea17648984ff98ff61e8433d4f17863605f40d68d6524dd3aae8428f1720b1254e32690b08e9318e497445b98a5242d21f1c3812076071a0a8ceab06ea063418c8ff91fde3fa40a884e11e0a1a0c0ce815900e64bf41f185b90e9206c41a88953098a149c07e92450e2e1e44248848126062bca4a9cb4701fa0344923474994522904519930501fa133c2919245221916e61ba83810eae03f492243e3929a257c921895282a33aac7fc8fe91fde0f8c1878319043a0dd4332818d1aba05443a487470dd61cbc6ab85b9261a4a2c07e92450f221e9c9878fb106a22d5c59b8b030a4e080c8ff8d230c6a07a423e530f948a3924520528b8cca258c945895ea61b0dd433291eda3da0e022dcc21d0236026460b8ded000208fc1198d891a4616e480bc02f03fd3fe61f1830f06ea19940c68ff911ee03f44bd81b1202d4c2e22889c49ff306341f1830f1d563fe418c821d06ea199423f89d3098a25ec0d8852726120d3c1a889a9040647fc15c82e51a2a18d46a3815902a212043a3879b0e5e1c840fc81c2a61306c47cb4ff987c60c3c1ba8665031a275c7fc8fb112f50f8e1f18eaaa60b290451483a914654c0e31a91fea5e3445c83c52b9836e055a755c18d06f63aac186830f13324ae427086831aae052416352b9831a3aac186830f13323fbc56583750cca2b3c945cff91c913aae0c68a491d0205d475585bd133105461658151059945ee8bd8ebf042549d627481c6a4af02540b581ac8aaf155c3e651eb8a5603540e3514d809202e414591eb04d514667438120838b4ae40e7418d838a063496a88010ec20dd4982418da5aa1ffc7ad92ff0ff239ac0c681831fde45347828cff097e28f46ae85250c72146423e514d82b2416451e418da5aa1ffc7ad92ff1aba07bc0c689769d570c6c6b4467f86e2410228cc03b1d55071696a87f91cd619fc270847f1536146429881c5229a4a2a0e2d2d510021d841ba81c506120e0a0e2d2d50ffe3c043fc8efb06ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0d881cb0e521bfc7265343805615dc20c934187be0eb2761c5e71d854cfe0ae8e589e7f3cfc174533d83560e54031823d04354cee07a8fb4a51f0bfc2b28671251d4ce60ae8eeaa66f05f433783271be94cd63c281170955032e39480cb1f8e125c22153298a8e15242749328a667147c2a351138982444a59bc4cb166d43ee26190fa8977133c25d420983e20822732c5271cc942662619098a403147c90050d1899e4342789c4c71e254cc62e2868c9ecf19447b34c2b8d6230aa74dc4d91d354cbe3d3925d86ee497274dc6511df912a62548e9aa22f0ddc88b532d86ea3dc2995c375222e3922990c5ab1db9497608b925d26414aae05f92aaa653126c440532786ee3e9492ec0fd24b94c962768546910303fc4408440a6470dc407e82b4a41f05643e45051a0a21d5a88bc7a71ee3045c79286d50dae13e49074e5b86ea1d5c3af8f711e4a3d6c88b8e5aa6433c9408b83771cb63d4a986c7d504bd4a761d283a10871496634d86baa4570ddc915525786a60e022abc5570c7948c636b849f246112b618e84aca0a70424829522b8d361b5484a87ff09363d6c8a850958daa1ffc0849094a4071a6c36a518b86ee3e4436a87ff1eb63c042a084ed20b545762fa86ba8fd713647b544ad8cde0b9c34786910b2212b427183050fd63e32874c17503a143962669150a0b305643bb4551899615427b7cf9102ea132c33292491edd101602484048973139425c81a8a0a70dc40e8500782ea3f7a7ffc0850c9615cc32d80849f1309d46eb4f3fa1ca0b92733c51f1dd939860478e7095b718243664aa382ea480a497c78d0d75227e384876a91233d6c2a447cf8a7a401a159c0fd06ee0aca3a7c7670f6d12ae07f84aa8dbf01e47c444ab95b6128422143c981fa48aa189c7430e51039607f86de81971ca408b8fc70f4e4572000ce43000202648298312800312ac22f80010196114c58f8313078e16ec73340cb8792390c18d81ad02b20394255885b0626133c29c80010a421d3c2a280c90f4e1ea43d587ad0f0a3bec73587630f8e418c1a784530f9e032c24047cf899e14e458e85bb15451d3e2908e61235d0f262558313000216ec229906b14290eae448848086270c4c79f8e42862700041d58b0b1c8612ac22f8675063628441898159079206b455285d90b7a05246a74313961a39243d48e6b1df60c6c28d84cb0826060c38c8481235e161401b83ad0ed61d3c94e8d69043a0c4a255ce4300023ffc1d5889f099e12ac58b8b1509c211b422c866516260f1c92c87ce8957227c1d58e43000212ac27084590b7624bc58e874d8d063c14039874c913f390c00080e5095613842308665033a2a942de8683012602247e6889f11423c9436b836f1d6a40821eac3d509793ffe29f84aa9faf169c2e947518a3a462a3a6c1591e4512ae7eb800109562c5c72180e510b62c941d483db20a60cbc92b83bd1b0112ae7eb8e430956026482944ab9c86039442d800109563f5c26783db1c86039442d80010a3a15143d48efb1ffe416410e832f079235a40ac9063235e035472181830002039435583130ea21d327ffcfff21d112ae3328b1502fa0c6c2558e490f4e3c9498650e9863606b2255c4ab21d13ffe0ac8a130c6e285a7ebce431e7e3ffc72180e510b600045838b0d1616228444f86a517aa0d94990809301123f5c75a834d04ca02e402d80d50292316a990ce490f4e3c9418d817d0cca1a0c255930d8606497e1b786d682f305e40b381a49fff00047218f3f1421390e92f845f00024c343328e43075626c429384c501ca497c29c89b30a8a1eac3d086a506ca11744d585bb1ffe1b2298ec15d09014c4630480eb06da4c4298dc0eb18cd497e00080e5263614cc230930d135a26ac92f8459135d497e33284cf0b76100c1e386cf1fc2436c3c485ed0bee1a643d0805b0cf60d9c92f531b9c86000498689ad136614ac987c4cb0a8a1e9c792866506ee1b5a81fc365207d4c3672192f183623dca92dc36d00b5490e05d80f6882f105c8144e439c86117c000896d01ca286492d92431c91390e000896d09a605d450986651c86118450892e508b22852972c6cf08060f1c3c490db09e21292721ce4312d94b6e7b4849509ae3a4a95cc5951d4d496e91a8a169c8728649218e42a3f709cc69d400180020dc488e448b809e122a2a8c7d70aa21f828d8c7a7231d414e1ed90589a1b47ec3d34ab58b823622559cd0d0ebd0f2e3329052810b42c472786cc80030f2c00084e1033a00041e5845908c2117c04281b115660c348d84ab3956a2acc33283750dae1ff43ff8fc71e024b9478851b189c21a0c18d81491bd502164f98c1f143e28841868084a097305c69182211a653f9e08c86211bdb04246614bd582ce4ae245bc49b209500060008f3f079522d62658bd48003039435283cb000222d445b836506363f9c55c80990792495c8b88ded02ce085410b80271d6a39dc13491b09fcf0c346b4400181ca0f2c000809910b63f9c7d887a71e4a045c0d8910d82fa40ce18d90139dfe0dd436b4fe7944627cc8198e4897ab1d5c3af85519e4a3d6c97840018796060c08d831b035a305c6b48d5d061a000437386e90e8e1cc416682cb0aa218bc00281ff1b260b8c69149c98eb23bec7fa49958b7a3a023ecd1650c510f2e07287d908c226541b8896f0362) (ReplayFast.packedGroup 6 0x53c3178ea8a4eb354413c8d348df72394069897081cb1be437d80e51df649d2778d0931de21eba9e7c1d700010f9e1f3849c9e2b057478a53cd82da3e4a856c72d10021ca47e380ff21594f2e9d883471f494c9e3fc8725264d2b5e271866f064a2b5a0ddc1bb03d14f260348112a7834f0487d506980a241a237ed0ed01fa1be437e81170ec60f9c0e84e738cde139c7e58e730d214e8e1ba93a2a78f497437c90ec9ffb3ff472453c58e8a1e3a7facbb50d622efa369c1b11e3a0e0425187570eb23c9477d8ff50da54f0e35090b0a24714b41ab91228e33057438c4e4383c2390a9e0c7910f0a1b3a9dfc1db07ed3fc60ba81b106ea3fc298ec1db08fd419e83386baa0fb149c98e4f1f9e3e13e483e53bd82ba131c732405382de014a9ddc6570fd5063e00a80f08313149c0ae81c2830b063c0ac8189031619e40c25201836248029dcc1d71e114ede273833303514dde29c860926ed4ed6080935aa7670764270832b02da39a40d64095812a06a29d8c0fd208d4ebe32b871aa6cb4d942a353ada1263a1c89946e1836203443705153819e454a849c37121251d461b98750a75701e409143858a3e0e142a053a98b1e1a32449c4e311253f5e2c88fd6a74f07cc17f53418af64d024cac9950f5d4e962c5860a9fab149431c8fd4a7471a6c1a98a9920f14e861bb8fa5068e22529cfc37905fe0d141738e8d07294e761b5865d0a6e487c36386c90b2a10ac351860e9eeb0d947ba539b84a606b2372c1010dc94e6662d811d18054e5e74580dea3af0f7c8d1501784fe160c8eb500984f2366a2c3c587202d3cb6804867a9de70dd40d8869b06aa3cb42518ef2989703446254f478b660c247a3539589c2075c0ce43ed8b4a169c1f683c109b21762767c5d50ba619bc767511f9b46447c6e753939c2636dc10f8dc8a4ff49fc71b53919c4e19e4710502d8a721824362474f8ae6174c73a874b8c8e40b218ac3150e96478a1d7c02d0af20f7c23d83af0e9e170a75fc02f23763afc720538f8b0609fc8ce5363a6c642a256ac3550f0714b406892590fe21c7c3c18ad5038d4e3634d92cfa0fe1f044adc7851e4a4b3a4a1c49f0da1245e3328ef4920f0c84337830291e3256c4a1837912b6250c48b890703624e34478835d062e0bfc1a2821106ee098482d87290e860aba9c6c95b12860de44ad8943122e0cac9c5c35d05fe0d1499083771c554576296835722b93dbe1bb8f6ea713256c4a1938506f23cc40be832d06ba4e1a3cac53903210cde3378379066e1e529c3c1df07314e1626f895b12864e147ed854ea70b256c4a1832d06ba137c0ec837918a619bc17f839722ee1a549c1c23f239d47061ab91ea83a70f1c0e9509d8b4618642ad85d2956719949a4495b86e6256c3d38f71122d256e1b9909d124e256c2a28499156646a6396880126914276493895b0a42241a559c92712b6151424d8907112a245a4afc4cb21392576559838092970dcc34d851f099a15148d487a6926b0dc449a4927924e257c48b9051120d24d60d883551e39249e493901d12b9249e4938935129526567b8875692ab0c344ca49358cca4d243ff8f01122e0dd44838455036247044aa49278cca245c1ba85bb099e241c0d891ef1f2e3dc4184830d06a21f5c4938935260619ea9c0c4090ae54dfe18791ee9e6319bc798537d80de086a7fed35b0f4d3e6634d91a91ec9396e3ab8e5b1f323c9424c8ffc912318ac44887caa6f71b2434786910b4a41529bcce231b6e09cc6ef53778d4a0d9c365537580161cfa83dc10919a9415e1ba8f7120ad39a62978e6920f54dce32a858b0d1d1f462c287d0a6e30fcc1dd536f84da183a3e8c47b1d721f44321536d828603d230ac27d0c2947762ee826298f731343208c5c852b0a54164415182a2242a63bc015001e0292638c015001e0282345cc7718f60a0413b8c7082c7053c0b143fb8d160fec2ec4fc38062477404041ff8afa07fa7c7cd731aee0e1c6ab4eeb86ea3baa56cc1d7153512762688fc2837b17cc201852d0d360f1c36790db0f0e12743be8f270f3e107c0de86ba887f076454d41cf82120dc40e78f8f087d069e0d38ad903591ef692081ac8c83053c23d862f02c61ef4320489f82c6227c1d84161829e05829b5cc3307be386a1e8c3d107fd1036206844c9daf4a0476b53698a3614742908a2ca6cf29642f98a4ea3bb47740f451af8a4246bc77d87a90a8d3d260d88f48a6cb45a408f4f039e063e4a168c7390e8e46ec2a982d09deb132c2dd85431dea19ea9b1cfc908854d3e02b802b023a02028c4c24f0342028244bd189269d0f9e24d8896830b1344250818507cd1c6e26d871a80a7135c029536183b20f72326c37926be0d1417f82e505ce085c10a90110cbe19341348572a6bf0de410450518d360dd40d883551e3a0e042519050a6bb132c2a4535b8f0a3c94856535986ea1a6c36a834720b54d5e292835526714b3e96786d0a6ab139c3485353806606fc06b535180c608dc0535189a6a2323413d9188a6a309f413f8c86a69f369c639828123114d366908cef08f6346a1ecc5ad07b14d2e1b6922881cb1e1408b80e49dcf100c08084411dce39329a4c3730dad4d1e1bd8000a15b110c220849f21594ca636b8fc908894c9699a87a7264a4ca236cc1d1039e128425184f709f211147e486d8a68b)) (q (ReplayFast.packedGroup 6 0x3d462a4d2581ea315a600c21d0b02170c6008d151a4e08d416f8d490cf23552600cd230fa7090c1198d2b0cf20b7c69847cd8f9a2ffc1198bfc8f9b08f41228d108f7709b468a8c5b1972010c8344643843a001413c8d5b0552190c39d8d57048a348a39dc26d17fa300c5f68bf30dcf01246b046438bee4d046a0876482c7058c002463f807617d43e84315844e2b220b1c2771ae500b633c8581006200b42fb83ac805b1dac36e85f50c7900166ad85ed04da344c0b183db005a34f40028d390c7e1eec69a82430e760b5c6784005805a34f42c0816307b6356c68983150bda356c689816307b600b469e85810c861b9c6a1826d0f7634ec8f486b11a7e19e469b862f0c7a1f343e987470eda30041d6800523c530062f6826d0f7634d43d1c41326d91cee01d91fa8dcf09b42cd8315041e01243dd4643805a34f40b183db1ab6344c10e8d35048a08cc6008d25006201648e58d5b1a2618fc69d8d35048e34fc1198d250b4200b469e8245180208743d18d428c7f00b469e858102c60f6c6ad83151a2515fe01d8eb8862b458416e803b19e100b66ad8d1304da16740168c0119ee34d2016c57f1a72356c689826d1d1208740b183db062a350c1718cf11a6e00b40c3814f1a6a08cc69280590dcd15fe6ad8d1304da3a241218d34862b356c689826d1d120c5469282331a690c5602c857f1ab6344c1368e89043a058c1ed8d35048e34fc33c85a10e76084a0b1cd5b1a2618fc6008d35242e08741238233048634fc6928d390aee16849a18d3d0b3a01441e0847702c6350c33c831505ba34ec358864323761ce43e6431582c6350c33c8cf1030e34dc168c14f0629058e028859d078211dc2458cf11a6e00b40c3814f02c60b4438253439a6a356c6899217048e34fc1198d250b4218fc60080590aee090c69c821d00620f7c9a18d3b0f46350c8e5c2e319e234dc0c3814f0dcf020c16886e68f470f7c2bb86790d62170c3db87a3239634da9a1cc0107be00c48b0c2dd05be33c46a191611d71485e6ad8d130bda09b47448d3d242e34fc2c891e9041e1eec62c804d05be10646788d4322c23ab290bc63f1802356c689826d1d1234f42f683df242e0b8c6a182dd05ae34ec69c86b104621b1c55d52178c7e30046ad8d1304da3a2469e83df006234d42f68cf123f61eec62c934322c30b7c8b08d42a3f73a2469e858124f2350c75c9161859e34da31fc63f1a6941a609287928c7f356c689826d008617b467b82450b3616746a18d3d1d521eec62c82dd0c7d3aa609d8ea89f1b093c15f4ed3802a03ba754cc7701dd362e20983ac9aff08fc7c64d67882603d26b0c0b51da5356e1398d449a2f345c1398d389a831ce48dd4cfb8ede1bb404147bba7ae318462c827718d11b8e6898d1f04ee34621e2c3c504fa47ea1e2cd4104de35ba14ac6fb052a355c13686e327ae35848f0824519ee0b7c74482dd05a615d41e282791a8634f431fccf11a6e11ec16787ba878b35ec6c58cfb1ab60f1401b863e9ac3304413c8c008dc70a546ab826d0b2e33dc60b463f88f618bc0a782cf0c7e0ec43e980d50dc6059267bc043242d0a5614a86fb9a8a09c469142959aae09b483490eb19ee19d437d8275052a4f5c6b585971ac20134171820f1ae2087411982470b0a34b46bf93da9ac341a487586fb04ea0a546b5807319ea359c16c93d9035a4f9a14ac6fb19ee41a46ab826d05ba358416982df0d1e091c14a836b0c21358616f827919f643ac6bd93d51b151bee37d82dd1ac234e437d906921d634f40398cf1035a061c16f93e51a85358637d8d5704da090c1c782be8df741a48758d3d19ee34ec6b08d430b0a1bec16b832d19e234dc0df847b1d520d4c50b46fba0d243ac69e8d611a8616149eb859719ee19d46ab826d0df60134107821d0466091c6928d3f1aff16841ef93ee8df74f6469d807319e206b437d4d619a7601cc9ee4cf7a0d201cc6ab826d22c233dc6b08d3b1afe350c9eec2e305b233c40d693d90df706fc0c386fa9aff33dc1368d5720d245846b08d3b21d634f46bf8d3905ae33c40df847b27c228b26bfc26d1aae458467b93eb1a7e19e44a84d61a1d634f49f58d3f00e60b7416982df19e206b469c8d4308f6061c33c89d099ef09b46ab916127d641a4875807304ea4f7c9ee8d6b1afe35e416e82d319ee06b46b081870cf24fa29eec27504da355c8b093eb0b2e41a49f6804d27ba0b741078d711ada0874119858507be34b42d093efa3761cee39d85c2a7db359c67f53eb848e32429f4c9c301a623d26b3c27500e64f546b882d3035a359c9f3c18711df23bc06980d511c923be47780cf12e14f9623d88f101a627029f0c0d311e141a683493df85be351413a8d72a0d3355c136906927be4f5c9f0895192a2033c0698a30a7c313649f084931d12014486393e384861a3a9f0c597009a083c16b82470d1d4f7e13693df0a6e0b7496d53df8c2245829eec26d009a0b749eb8597041e0b5c12393d927b619e46a182751ae14f6e69f82751ad94f6669c82751abd41a66ab826d20d245821e2cd8b078a360a9ebd3d71a8209d46b753d7850209e469d5069a0d2090c1238d931b1219e46b450698b2e083c83485370c2125464a880d512154f5623d88f1019e034c51653d384da03d29e8c3db014549d6136927501ea316a754c47b0076) (q (ReplayFast.packedGroup 6 0x2b7e507893b0a9e14c47dc8af294bf05640ae8aff133b195c7c9499b9e4a1e14918493388b611546778af28dc30dec0ee43f7933a0fdc22d899b22c61844635845b08c203d48b189331f6e297c22a93010c221b84575499b87ee2674270805b13362b7c77c905115e12b7e4cd846111fa016c1ba8aed08aa281a4cdc9dd08b6118448880f51f6e297a370c6e115f112ae1ba8aec882b18d438d43f7895610541fb8ae7133a266c9e78a5c93372b7c67c8a0289574bf44ce441594ba26748b18ae90956105457044ab940626748b18ae908b224c42288cf315bd105634d8a0303620fdc57390a90ff21ff43ff8fc71e0212ac498845f15be10544cd8ae295db42b407f86d887ef3c2457483f70a62317256ac5f315a92676603899d058a355a4cecaed133a117c56f499d95da267457485f308264a1a4cecaed133a301c02d8f0926fe2b9a67cc413126203d467c4aed89ba2bb477c845b133e18444d485f308c225ac4cf80f51f6a23aa68bca990da92bb6576902e99f303441628c5a95db301c2998cf915da2bc622d8af308c203d47db893a95db016c67c845b0a661844297835508c236346b985f315da057468b8cff15e2355c16a82e11d8a0b2268bc30f1e2933e622d85330c2231ae5078f431409301e6038c6b08b6281426e8ef9141e116c7f24c6b88b631ac4cf846101ea3edc4754cf38c221b862f986e099df4d1457c4c6b89ba3be4635845b08c224ce308893325a2363265ac15d1fed31ae22d8c6b023603d48798c6e98d705d423f8c6b1e6a31ee31a8c77862e0d749cf4c6b89ba3be4635866522922bfa635c47f15fa3f6c1fb449189222bca603c99d1406301c4988c6b1df21354571815d19fe45dc8528c17203e068c194856498d7280c603893115d22974635847f15c531ae79a86350c7244445734c07980e297262fc5f31c71301e6038ae71e12117c5748c5d8c223d0c56f4c07a5e2280a602c0d101ea3192600c3c701fe43fc569489f82ea3a6c4d447d393522bfc5748e9715f11f360ee837b07b91eee2688f9e85bf0dc416f449d81fe0f1c0ba90d709391ee618a909b03591ede298843e8f4718d479a476789a201e48694755861e0b7a39dc52712390f6675283d88dcf057403c90fb25d6459a370c11b267507160d880fd03891b6e0d886bc8c8719bc25e438f8a4a0e3a320d20b05cd18fe3508eb30ab915961b08f388aa70dfc50643af80624d020e2c0d103890e3e2618480870f072c3d38f50862b013c1de42df8362131c99f42d38b1a19842b285d685a3149c99c41638a561b82014c1b11cb100166ad8d23005236040b182d3000a355c136859d1d12087416f82dd04f233dc123831517da317c6338c6d189a317433c818705a10c560a1831485a700a400282771ab617b413682d30dc635ac6a582431d110c5621680f48053356c0b1802905a70b4c69140299ab600a469142bf85523442079c1ed0166015c36d402981e600a40b182bf05ba0b7c6c38d63006233e40c38d5908f6160418a42bf81e600c40b18581000a09e416e838718be31340c382df18da317423d8c7b029e0afa1c3c26d05ba00c42c091e905be091c6a48cf31aaa351c0c3847b062b053c32082bf8bf2227a079c02902c6001413c826d180203cc6018bed2412303a079c26d23c2353c63382df0276361c16e8cf9057e3562014c163000a09e46ad826d00520f6c1ef831501e60b4c68a8c5517fa0e3c0a18f8c862b0b7468a8c5517fa050c02380ef0f2631dc65982a90f990b3e26d8f5c81e700a41ef83db000a09e46ad80f319de2fe46268cf3048a010c09d80a9014a3594031817b060903ce6ad80f31a45069e6b291a481e700a41ef83db02c6001413c826d05be03cc6aa8c15034e31b2079c02907be0f6c002827904da03cc6038d4918be069e12280431d5103ce23d803b00520f7c1ed8581000a09e407981a717da31741228149059e02a41d881830bf231ea0d3c67908f601240a182bf180a091405280a9034e018c0bd8f4b09b60c5469442bf88f600ec2c0826d059e359c1d840f388f600ec01483df0b02001413c85ed18b6300c6a3813d059e49d420983b08053058c6ad80291a2a0b7c16e82d31aaa33cc1c38d48805300a40b1800504f209b4079814306ba0afa1c3c6790c7d03ce0798c63070e0b02079c2a70556315c6358e9f187d00b609d80f48053001413c8d5b04da00b4014803101e61f341d78c5517fa04ec3c982a919650ebe07987cd04f20914154873a846b1d542e140f384f2345460182370f760aa4693402d82c6356c07985530b4200b468a8d27046a08dc16f8d49075e300a016c0f30b42154c0b18d5b0f9a190c12182331a560b7c0168d308c87356c002827902c603cc32185a10f9a015c2a9821d0b0209b462a8d110476345c37387a307591b9e3b786ed0106061c67782e1005a3482321c6431a461684136823318ae1b9c65a46438b42154c68a87bb1a4e1cec11a82df1a920ebe0168d5481e708740b1800504f2356c3dc864301e634543dd8d270e7608d416f8d491aaa19e41d782dd19e503ce3dc8643043a058c2c0800504f209b460082330fa6315c65a85c3009202d409487b701e61d9c6c54c019ab6348a3dcc21d02c6160400282791ab609b41548c010f6e1ee43b386eb075a104c6ab87cd00ae020408d8d250466) (ReplayFast.packedGroup 6 0xe5a694c4d71a4f14dc1d090749a4b13940ce91b69a430e8432e921e98bf14d490e4b9f82ba32c2551d1f905c6487a465c4c11cd91a2e906868a91930e8400980250042006c43491952479229645288510a5a149c43348a58a3e2292463c2251b85231642b84130ad6159c2af86170c16317a452c5210a362122442d0011b11219e1d088e1232a233a424c3a100260094010801b1d06465442b482787423492408c8c71022209c44288a51a421c3443388c511922a8c5cf8848918b231c462901d11951b8e33786e29a43219c08b8811104e2214452817506ea225442448c5918a221445288491de6219a462c8c71022209c44288a507420c3c4648d21118a349632b921e9a4320444138885114a219c1ba93571091301e1b99078918f20444138885114a231c424867f10cd204660388c70a76204490388c89023301c4638d211092199443381b103ae204444289a71149348644288a510ce0dd460388c709c214ec90388c91fde3c1446281591d563be44654cf98cae2ad2603cc07119222144528ba19742481a603c885114a21247d887a7265a219a442c88511960e847ed81fd20ea22144658c0706c231aa603c88511960d8462e88c90ace458c42d832b10ce231c4628e490f4e0de40fe817d05fe4cf40ea92e11021221662e856f0abe1aac6038309110a23143308d2119e70d74174488599e622144134cf39fb64872442cc0706ba3174464856b00420c444428379068a45ac1354c0799e61eac3d08cf9118a349431a81fd0742301a679c84918ba23246798fb1118d349662e88c919e6231c2658ffa99f3212462e86ab0ade11dc6908cf902ba209c1ae832b1e7d33e662e8cf91191348662e88c919e6231c265815920ed33e667991f5118d33ce4248cf3104e3174464847910cd33ce3558c5d0ade157c677866103b231da677c52f24392ad626d8ab48dc714ec26f92248acb0c842b243c5878a1b8a62ec35d18ba0de4284920698bb0d7462e8c6b802600940b88c5298bb0e8426c8657180f3f6c7ae4c0586ee470a5cfc3a102b205748fc88c4960b06c486088948a0f143428384bc9607141490a4aff848206aa3b3c1750ecd2be60a080f48fbb0f1c1d487dc95ef0a1467b4af3a7b6319a578c71709191a3616c868c95d702d48a2913e8ee705643b94ae982da3fb2573d1510932420a56fd043173d2a5e79293489343138477c499f861e0b7a4bfc1b1200d1dde1e3914b214d154e32593c283a70b4c0e985530cea1ddc4bf9163272a118402d8d9d06e6402a4bfc77708b2117c4d0897f133e29a608491288eef19943bb896b11d625fc52fc377126306c480c4927868e4ec23bbc66522c6016c1b9877711fa4d243fe87ff10021d0c780876113ba0acc9d8838104c206bc1a786e08eef458c1bf805b06e61994299877712224d248f78f710ffe1f5c3c887c11e02225442d849b124e3cb429386790b76120482c89308eef458c1bf805b0cca14cc5078315269247bc52e87f90ff61ff43bb8e6b0f421f1c0ac816d14c6131429384810cf23cb2507c665135306c44d3d1a92761154e16981d30aa6269c8b1817d00b60dcc8248939141a0dfc1918a6703624ec4394872d0e86200499186d70422198c18249a7934e3c244d4837b1d360f724d4c9a703ba3c222a9c2d303a6154c4d3893b1e11154e8b193952772154a370c6a50699074e16989a903a61b8449dc45902961f3630e8e088aaf41f438c85850aad1b860c186e103a70fdc78487cd12763c243e68a6702ea0fdc1b9845915ee425427c81d28f9b0fdc1b987cc93530b4c0c1805b273a0c5c1ee85649277299c49c889d81fa497403c92ca8f9b19941878fcf25290c561b9911c85a70b4c02d8a6906f20c5c9c542d38f9a2c0c18a8b050cca0b4c4d4830f14d205d454b8375252e493c0d192490c6a0d3c38692c91137056455147cd85a626a4534908f141d0b4e1698a688bf719c418142d385a61f34581893b1c910b4e3e682d315fe227444d85fb14be078a55ac16d092524ee169932f1275297e18f84db06ba3f6c0b6864d20ba123a169cadf05a617ee7f78afe85a72bac31a817d14be016c18f87cd16062b9c5748adf08ee2bc43d48e6b222605647a585fb160a0b4c55a81a295e31f347248b0295d7297c02d8adf18ed2b9e52f805b15be2b86272809b063e438256fc1d514be016a3e6cadf03ae1f3256fc93b15c22bcc56f805b141e03445348ae383624eb2570d10114d20c5458284510b7641ac57c4adf95be1edc5794adf941e07641fb83db08264ecc57f83a906561ee4602893a8f9b0fdc1ed845f15e6283c3e6805b06564ecc3dc912b15fd297e3e68a0e92670bfc181867326791f361bd8933160a1f3458193cf14d124ce18a8b03141e14847b18a6906e2283c248c1171e4a124244fc16d27751f365828fb10f4e045c5348f2506e2124644a84a326910c56248805b062a1f3449d81d71352283c5348371036205d482d87291f8e4e8456884f5093e227c98b8af8913f1f3422c893a8f9b29a4248805b0f9a12ac57c47d383621c3a3e6ca0f14d206c4248805b08a22bcc387c0d127591246507831503b6076453487cd127626a444f8a5f092224cc5744491836213443dd90d90e1e2be477d845109210c5626f8adf141e117c57983f707b611fc57f845907521f4c6c083151e81)))) (q (q (ReplayFast.packedGroup 6 0x4646f6411f819e047a088c56b0ace185c408819d0042006c69881350221200e0808ce08f1347e416d921e8eef1e243fd8776891f3d74171848e8c43057483941cf862e3cfa0cec1cf10da067440886211036200c43188371f361e9c405c7851e4a1dda401c80b0c42206c2b58013004a159c30b88371a52200a405c1cf10da0674265924710f91b8e33b85448c43073c436819d0c42132c41b85210fb21512310c5bb10c616cc2de921b10b1073e0ce88110ad600842b3801b039e217c371830d061e216440d939502321884405810119d51b8e0e7885f23de06721d2c3731fa9073e1d28869039e348443e41cf874a21a40ce88110ad6159c30b86e3039e219491d88628dc733bc40d84d30742487c31a866521521fec3d0867b0b76116c43143a5906e0e94371887c874b0e9423b8837033a19d4009856b004a159c8b1817108b6185c69a46e388ee15bc0ce86750abe1aac33086390ad6159c30b8cb5103607646c743a588ee20dc0ce86751022004c2b5856f0042157c43283a510c6118440580f101a21b8c43e860b1826198431c8ca68dc7219441b819d10220e94431846110160344009802101e211dc2b580250ace458c40d81710c2e31421d2d141278218e40ae887d22c6206a0e7c865106e004c0108461101603c40688caa833b1b8c0ce81cf104620dc009856b004a159c00d8617074a14c422d93bf087e218c051880b1036209c0b8807910d205745fd43a58ad6157c4328825106e1aac78491630a660e947d188c903b6206c0d78635277a202a411c6e3039e06742b585670c2e20dc4118829203a21f2414c85f101614ec009802500362b54432920710360774413845b02e2028c45c48238ad6157c41193b908be20963058c131c71208e00980251036209c401c8e310d11b8e3718fdb10560674371852f114e21040d888110a6622c434d85311146100c81487f90f0e3c4424f90b88dc71b8c415819d1022208c453880315b2118422f88211082228474b88a290071b8c408882b101e03fc00d80210222200a411c1cf104e0672401c56b0ace185c67546e3839e0674408802100364efc21f8111104e1b8c4269385105206c40ba880308b63004459480381fe2134009802101e2312c45d46e3839e067421f93bf10221b8c40c880901fe200c4238811080605d40ce8881035e0e9446248039012206400d802102220674009856b0ace116c30b8845014601e45fb46e3833a073c00d8021277e044440886e3277e10fc401815d002600944138171021232c2371c013033a073c21f8025104e05c400d8021277e044440880ff0dc603c462580ff173e2092371c811036206740e7856b0ace116c30b8b81104630040b986e2970303fc0ae8cae905720441ba819d039e1b8c0b9882b20a50e9629d83a508e214cc85d482b8e521cb47e38801246106760ce8b81105621b44288c6b1a1f1a6c686c17527412e060ce8b8111560cdc0e74c6b833a2e0445581cf10ce2384824836108ee31aa5c0cb81033a21b4408856b0042159c00d8fe697030674436837b039e20442b580210ace006c0f09207023218845c04cfd800a3542628c15d18a12e863e08626902f147424c849f1a1a15120cecba1033a073c40b80cb102133ce04d8e7091c705c40ae8d0e902f20444328cf310be238c4648e490f4e1e1440b4cf390220c841bc88e310fa0d84661c39702960e625d0c19d1741304e43285f310f92fe627183fe819704241bb80cb0db12e8629f846691c7147487348179e22127c3a8419d839e238c0ce83a11742205c8ca9389101620440848ffc97430674405922b1021238e0e7853f10222294461c547276a1e9a45cc863106e21a403c815d17f1222e0be832709ce3d04417c147035115060849046833b14fc0ce88a5222e151a231c3771ee1067629f88a51022004c01288370a82067440d846310d205c40ae856b0ace185c67e419d89ce117472b819d10c601cc42c84c90a861eac3b185bf1f81175e0be8f308a83150441b8013004a0c840ea881b08c61334434817102ba41cc31a8cf28a8314fc42f8ba103c1118e1d08e5c839f073c43a4387829638220e7c463105e073c1c3881110aa117c46e85211a72045c3d3854088c7073c1c3845f08ba237445c84c908c6075445788550a42151499687a688c70e1c0e7845d1172159c2af88c31116175c23148c3870e073c22e809911720e842b585672552185c6be8d8507be304a231c56b0ace185c2df8d84839f238c0e788dd070e075c4088d3b0ad600842b3801b0232330a0e7c85510ea06c440883871186238c43a851d0a7e100c0e788af03aa34942314d3b821221d2471c82f10220e1c47188dd10aa3e6c3d3811710ea34e60ba81b1215d238e42a882f1186238c45781db08c222e474b847f11a5238e41788c3074215ac2af846111723a5c4698d2123f2487c471860b05c20d547f1438790ea21540d88387105e05d440a8d3b10224d146008d39118534ee43a8815070e20bc46e881101fe05d442a8d378362421c7cd4387902234dc43a88dd102a215429081b101fe032c99a83869a6f205443a881101fe006c01081111a6e076445788550362424c3948fc70dfe39344618fd11a73116c45c4d37902203fc2b5856719871884661491d8a42247269ad2a91a1e05749098e349a6304246754d2b862e) (ReplayFast.packedGroup 6 0x19943bb84a509df13c42774ad394fe405c4e08ad3113a2cc2569d017138229fc0ba8455145a2d040d890ad15a5405e8b19009962a401e53f8a2d12622d0c9008b470cfe270480390491689401e4988b4320033ec47ffc6651d0f2a5c3d3493192623a1c5a34931926223c47ff89c1200e40027ffc1d71ffd401e5248a7e926324c453f5001a03a2d12498c375203a2d14332893114593ffe2708fff1d0e29fa7ffcef9168d3a1e8288a2c9c3b03f41e48c9b9d0e423263cce1d193636cc1408c78993709f413f8c9a9c3b328c6dc827b1c393ff6152829d26264a0a7fdc4cf25c9123e749848e8ef71a6c1d844ef89de436a20dc3c707630ddc0849026867f1a6c29485f30806256c3bd87e708350cf619f833d018a145a0f2c1e51aad06ee0dd83b09fef30cc6db822f1c413fb664f8e2304f2377a7f3d3690a893f96194829a81ef003400a80f69f1337dc7c48c929fc714141a64dc3843e370a7eccdab185a08ac6f54da79bee44246d54d9ba23e3f646d382771b353f6688f827d244d3f4e4f48109146d1a86861820e8a47148c6ac46498a6e1a8432486c89f9f0d846e04f6f947e3dbc4ba4fc98022008c0b892629e1732bc785912e991b19cc56f82e9040e085c0b8817f060931fe1d4841c892b14dc24a4c73991a31cc13f900898e731cc1398c7e9f8318d48884fb9896612c41814fb78652097a7dac559214539be2d491d11cdd2ffe5fe822317fd0da61b483171e7124ce0be89329cdf05f472b8e6f0bb13e7e1a38f529f1b49745d04f69a65e3ec27b1d2210fc93d463528adb8a722b6a730c17b1cc13d2e08090269e93115c30d46ff86f20c7c0ea8f10883f17cc20f41cb8df21bfc08b87ad1ea2072a6e9d0030c4532366d38dd304e232327a1c3810eae1d7c7928f5b15cd2a6654c90849e2b09ac86581b90a2d025619780949e230d741cc4335866a1f5434747238a5a1c8a77ed21f103a3e4a779c4e706664112762c05f089604c47624ecb8b0200dc1d64ec5817e044a720c57d045e390275cc55923b53ace2248f2e9d6319143194eab825244fa179c2f30979174e2c882470ba913de2c882470ba5107e27b84f920ce107a6cbc65f1ed130866cb8c209d5301e48b34ea5854e34ca74dc3211d363bf274ec58f0b1a3d72570c1d515c11bf603d86fc87b311641ec4e9b8b1a1a526cbcd971b8d39b623081dc9cd30a7489082d29b2f08bc6cb4e5b863606a2726c13503c537c619885ca9bdb163c9b84dcf87ea426a5eccb8b17ca11ec5ec4d9d88de0fcc748447183ea11cc23885e70b2e15ca3edc4b30fb5363e1b1805a9b1708dc8e84d7d8a1e064a096c12d24f5359e23784af094e0ffc21690ea9acb0f6c0544d638b4611cc238858b1fb1356e0278170814300fc09e80a09aab11bc23a8041033205c25b0cb89030e2d826a8cb87030e2d7a643cd511aaa31fc13b8c869aab0a0413c8dce9aa332346e982751be134c610682e68ce306c434d93ca889315642ad86188677006c010810e80d747940358133071a07740f184e108a2115416282c71aa21124191867105fa34c4352833b0406096c0cc8d291e7d34c6224838d00d604cc0ee91e503c60b1c17e832309620b142a584470a7a145c8ba808d1aa911261c6813303ba47940f182c709c21144224853d02fa0c8c28384bd0a1e0e3409982c7058a49441b1834d0406467c9388d309ab3130c7e94d31871a04cc16282a3255634c26aac20304b534c61c68133058e0b1403582a31a62096a6a8c339219903061c18eef0da901ae099838d058a0d8c03540b58c323b74765406b871a04cc163824704a2094c16291e503ba078c270806b035212cc0339175021e02d405f80c10546162c6a8406b871a04cc1638247058a479403580b5017e02f406082a30b1635440c9c50d069901ae1c6813303ba064c16382511d9201ac3edc4b1060901ae099810f00d60e340ee81e309c2479429e84bd0b4e152c33782c524a214f4223845108aa0d0407887da9aa3078c228853d1a9e140c1a64d4f8a2e1a942f1434186860d02627cc4f1911351e1ba89948feb0eec3fa93a89a7f18e49764d3b816a04ac22593c88fa30dd472d403b80761f4269ac035202d22ee01e88ba8c4313043104d31817e4a7a38cc4c70e3134a626a8e689a4b05148c448cb8a3a232a1d8c589076134861468eb0996304949534caf898e41f22bfc5850afd329e021935087470e8c0884c6b88b20442208c29124110a6e14d916c818b03142084421a61a1082629c5391ffd021629c80848dbf133c36f4c5186f24c1a625d3a71d390eae26283aa982714a48454c018202494a104c31904112fee080925497ef0d7462943b1807a0ec2368c6d11f923f425cfc66d0b5246925c0c1b122a52b567ad85468f2700fc3c948e38d4e42c2464c03f017204f407748c58bba02c43b2873d04c522ee2c4913b03d102ae0558e0a917330bc1108db09167160c8d0488194ee2196538863914e921662908f4890570dcc901482986a20e02413c4191c35033629380cd02be070a412c10925f1208e3968801036915be195835d0ad615bc01085670abe0de417f8fdb243a0d1433091c5103747fc135481186ee42520e7c35d039d185e07f9363215a1284569419d874218d431c8ab5109904668d48540822304442b585670c2e067440880210036)) (q (ReplayFast.packedGroup 6 0x184407a8ee0841308244ba8a3d099a06444f38fe70f4e3c941bb8f911f4908261048a7f139d0c86932846684130c843b3820903be23c42668191065a0de41b08317068a0bfc81083951d1a06bc3b982e484131d9c190837906c20644196852b062e0d1417f902106d640fc0db86350f6208248478a8c84133e6c3d587a1099a199448b8add0cf616cc10447b19d1a0aec15e82e50f6205c2104c379211e21a453c8a53013a08247db4767951606c4190837906d63dcc5aa46d18be61e0a190c6d115a60c82372c5110a260d22368c3210da2423c54746d183220cb41908f9b0f521b441bc835d062e0e5c59883988da33c9c77d91c109f2448a190c9cf151605d47c38b568563140428886c883230c8415881910a621b44352836108be279c365937711e210cc7b48a628da30c840c882b10da2438c54646d18642064422d8a79151e185e2dd849d8c52400c854432183220ac422d90e30a620c8435591630d4a0d8422f86cb26ee23c4228843303a631bc0678b47147d0c861588f0f03220ac422d90e3064225d45208a3f1446134c2dd866521521fec3d08c7b0cf50c860c882b121c60c845ac8d0f13a10c860c8832113a6117c803432183620644158845b08be23c422883211676185c599432191e201e41bc835d068a0c5c1ca811505fe3a341729177214a03f45f942b183220ac49bb83610a621a9436585fd0a760de41b086a520420d142878f14856306440ed88f103b20ac4190897513ce290451f84df08b611445118a350d3603fc3b3849d1e8e1b42190c2b10322076c4789009151a137c22d845114f22a141e383210cde1a542d986e4a01306440ed88f103b240244e9845b1c3a2cea804c1db200f19c447842b18322076c47881d9056225d44f390f914810ac60c881d90562274c9788a8e9edf06c456842b186f20d741a28261062e0bfc10881db11e23dbc85487fd0e860ac4080845115093dbe0ed88f1104706c43cac823276106463ca81911e1f0d7478741918f2a07544788413008e28f454581b11ede14e40c88b550cca3e661bb90189edf1e540ea88f10826011c51e8a8b0ce22d5a3cac413008e2a2c51e8f6f16aa104c0238f990f2a2d5a7ccc413008e273c5458175147a3e1e34d93a09edf06c47b989ce9ed3033c6374b47944616ec5a34f51a2ba4bd48fb4f439bee0e3470c4f398a5a45747f991529deb16ec646c3c70dc9314e70e8b38980b2a3488e8a78968f25d44f38a230ece28d2278c4cb09e121361938f86909718d477a464b819e0f8a1e8c09b2445011e196804707a22d1c60289e7147e285c0be837112be29043528539142e0dc451f884b109a415c4ca8955069e0c244fc86c90d96192c95a8e4e980b279c5a38a17209229041b8922b1ee228d43d3918f089e288a5a3c9e7066e28fc26586ff11e24cbc2a445ef86e61b5c41588290daa18a431386670cd21a7c2bb85ee916b04247e846e3a1424ec21e8c047065a0f445168521180a22d45a38b271652132c37148b594e22a349bb8373116a298a602d04902fa3cc4547836f1f312d1e1b98b46916b22d44144b47951e257c5464b4586e60d547a14b438b22166c3494b4198322bf68558da687a30cb4023833707a22a3457e926f151d2bf6434831f06f24e9c0be832d0a720d840fe82ff0aa614247dc85ad1c9e3f3a499c10119a90f4619b831f06f24e9c0be81fd06ba0bfc7dc89330a1216b40ea83d111e23da455e8b5887a323c41bc835d068a1a94810894b0746314c1338f6907a1252e034917487a3148457e80fd019e4d92023c32d008e25d44a58a1707a24dfc51f43d192ea2d041e88a409683212c42686a50a720d9418e86530d8a40b404282e70c0632324a5c94b1ede279a4a5d105148225d41e8c9e7099a4a2a023c3d1008e29fc29f81e11f361e9c08b894b10fe4dfc546494b899a29c459381752112000407e88f087a329fc02383d1168219fc4a58a8e9683423c53843d1865a14e42a98365063a194c7e486c51ea240fc173860306de323482088691c9d011e0238a7f07a23e6c3d38f25211e2a3c8548a8c966345f40ef43d186f20c5c9d382ff06ba0d140fe8f3102e63e6c3d58f810f523c9c266908f151e21a434d915d14c6099c13287e304160b9c1728f4f02b2013c02082170b52062c1e88b3100fa29e2598ca53157a2b2a023ca7f008e0cb21b5c36b062e194c7d48306808f3e6c3d587a106f20c5c81f8635211e0de48108513062e0bfc29c81910aa60d848a78869151a2b74529935f042e08541728e4f1d6a013c0238438962b49744784ad393a6261c55ec521180929fe4c38a2d86ee3dc43d38faf1383126c24c9015112924c621682a4894b033c0e04307862e19bc826865323021a3c1cb830709c64dcc6bf432d94fe12945a1832d168a132c49888f1265e3f9a498c32d168a12945a184cb1fce1e9c7928a7f200e2c5449886ff138124c62528b43065a49845a2432da0120d741968f39201212945a18a2d126223c40ea8a7f211e2702498c4a516864da42a387a724ba29fa278cf3d0a91129653f84f1157a12944788461166211642df906b168113c625288f112622c5415e832903b60e6c498835d1629129651684a50ce22d1a25fc1b12761129653f8931162a405c4e081750a662b4c478845903b64efc2308b411df22d1459883c7097e) (q (ReplayFast.packedGroup 6 0x4e8204ed309069e0dd40d88527064a0ae443b883304063dc48ff82e50e2e1e4431a864702b2070c24080c90986108404e89be90ef0c941a781b10cde44bc3928efb1cd6062465780c90c6a173447186930faa099c1018e688d3b0b741e88c6b0a4e263443c887710f60574263837313920d3c4e78aff15c63e5406087570eb21a7c34e8f251cd6155c33486d695ff131c0ae8527064a080c15c82e70c6a191c24087910f363c9439086d70daa2bee25184f91e26070c03980c9084127261b98a8d13920e024e3ce6b138e47fa4ebd0ef0901095e10b825687a31a6c1aa8a8c85bb0b741a783550cde275c57d84e71f9605f442683270b1a18d43e4830502b22e7c1e881a895f70dec16e834f06aa275c72487b30ec20d4416981e126560dcc1c18d5705722b8e4c6830b14b1275e1b98a931ee21e443e089d71f962b862d9862893af275c657863509592b2633486670d3e155a16ed30905b9234e5cf91d08b0f20a416942dd85ba0ccc3378fcb02fa21342c68635060a2e7c1e893b702b21f2454987230ff220aa16ec37b0a4e234c0f08d7305ba26241b9895c85bb0c746b48d5d0cde11dc0ae830b19fe45dc17082dd1b261a3c7d48d230c5e0c1416685a90e8e086c39782410b0e305a55bc3730d36345a546c3731a2d2a162df8f2294d343ec22b8b3c93a30db489c48b588a2116c5a988b5167d273e1a8835503a502560b58094938f18d465749c599ea35ac23d8d7093733fdc0d1497f834235ca4a5cf2922a1234e26084c71311234657f8e6e919b056403993b68e1f263447b81c51389172e3048f9c8a2716fc314436b863a3d3c47185cb0ae50826289812304121c3c1b5482582023f42387cb27151a0dc438788f1095607144668b4e8e1f4e545648461167216fc9968fcc86d708245aa852102462c9c2a387a71e4a045c289817d151a06c481942098a26082441281230e1e0dac1b9845518090dae38788d111e22a141b98c051dce0daa468d39508c2116455b85d90c3a38d2387d3cf0e1e06c44788ef125e60df40e288cd88a20cb2387c8f10c3a045407e8cea841308244129001151512467928ab28413209428981230362082447881e3031a1244387804689232d5c1b892f3038a0d44196937715f508260d882091f621e9c08b8f25221908260d8837109222b1c186820889230dc4248832301322334467882907022bec1a7835517aa4a3410182b916ae48448ff8553084112462488756904b144c09188d111a623c4412832d14fe29c2469c4e108be075c230832d25ce2c2a468c123164a28b4538482588b62c2c22885bb191a2c723b1ce6d205d144e4a585130ec623444e889870cca14cc0d8837526921fec3fe87ff0f421f1c7808895104a126c4e38f2d0b7611544dc48d192fe144c3b1894b11a623443558a8d036205d41ba88950e4a1c9c08b8efb1f021d5c41481d306ce3c5c184830b1592154c10191ff05ca3dbc9d08159093213ac0c581c300e6032421082b911e207141b58c5288430a7413384209297144c4a589cf13a229a447880d115c6261a534c123130e07849a349cf8a2625fc5aa8f9b0f4e045c43f8a8c92ff4dfc289494b8a26011c5aa89cf061e25fc54545138246144a220c6270f821f0c3c28f271d8211023b1c1230a261d8c5ac9051151922de792882a8ec7048c289876326fe274a3b1c1230a264dfc82889868a2726c459386651ede29c21b5c45b065906463bb876303210c1e0ee818c841322dc7ef41d586c64b7a086c10d217a34e20c8c4d300f2403a091c12313ce07540c8904904110646091820903aa458c51e8191065a147451f84cb0a8a1e9c5348b1483ab0824787812304120cdc51f8a4106ee048c10481d912be28f2091c30703220824091853f06d60cac1b0832d02fa0de47878509204207f41a282ff03aa143c289894b0b5a23c476e8ee724ca2a121b5c36b06592b4e2de900a86d70cac1b0817d06f23c3c284902103fa0bfc0ea850f11e216b406891af02b206a46c582e482470d74104832b03220cb41838a6911e2391c3d9870301a20de41a282ff072e0dac5fb92a11d1a0a1c8b58159024632a463e8c99235e08ac9b34a698dfe082218fc1d91fb62a6a183ca6906c208240be8379060e0de4104831f14d2458c545836103220cb45aa8b47072a2b4c57082bd156e0ddc8054b47841229a48b18a8b03220cb40ea8ad29677363414b8c6e9667187471c4b3182f606aa1b5c32d0c2203d41b58ca915bb17dc1694a6994d23c3c1044a69841207640ea8a8b200e2d5a44ecf5b1c8d21a69978e468d771aec3d8cbf10fcd0826104886912ea279c0ba8191065a1ec4478889d1ea6288c39484551f8e043451a489d90d222744ba49178d360ddc26983112231063e006818e90d308240c8832d10d214cc48b898714d22b4e4788a7f86ee0712534c459277e271c53489d0922f0644196820910d21dcc47886a50a660d8436585ed122e2fec3138a850f9611543808ea914f1245e0c8832d04121dcc48b48698412064443489d3130e401c4c381db065a274c2f9852b0d361f943fc8f2718f61ad2434c191065a1ec447880d114fe21a45474a7f8f620644196852b041217cc48b869b20fe1f043e18f251e4e429c35a8fc11519245e47880d110d303f464d91328f6308243b9c1db0ecf1164180436b865a) (ReplayFast.packedGroup 6 0x4f1c3e081bf0c520f7c7de40cd86ea06c4093852702ba3cd40ba912f26ae2c1439287271df639ac7c080cd0e321eec2c283ad0ed61b7431e862d0cce3fc2083c1d302ee40ec41440938016262c005812701260d540f789cf08fa1a941a7886f10e6041c5408ee7150e1b9c395c45514f5041e263815d0a4e104c56d81070c6a435223ec09306aa002c54a43d78632206a093c1ef0a76002c293837b0e560d3c1aa89cf024e204c40a89650d4a11f447a84e117aa0dcc48c81b1111a265499683090f2205f42a982dd03e61e5c163820b04320d3428781b91d6a1d6c1eb84bd25260a8422880f08eb724644ab81150c3a41ea23ec00b0e56049c1aa8965106a2462093c1ef024e075c3b3412783de0d543ad879b106214cc0058c6b06ea06c44e7834f0a4e11dc1bd8835105a265c4468995265a0c243c881f310ee18d4240847d037e049c23089bd0bb20ea42df931b1385049e43c89cb0c3a049c084813f0266312243cc6350a66114c4e18d590ec626f2093c9cb0c3a0424647812719a921de10586a50c3e0ba414691771d6a0d3241ac1ef0a660dd41a7912f1e161ca431a87c70c3e17b43134831801621dc4ec479b8eb606c40f789cf0a4e0c6444682dd265a1e423adc1ef06aa002c3ad81d709c23be454a475b83de273c1aa834f00161e6c4c58a5706163e543ab875b1e4a3e049a484a317ad1e6e0f78c6b0016149c15c8203131605742638a950632154c8ff837310e20b7431a87910f363c9439086d515f64d22395d3090126002c48c81ef03ae117c270800b06e62a041c0831b02fa3c143ac8fdd02b239ac87d8a7a81274c2404945db863247fa049c00b0126262a16fc5051f0907be16f8e490f5a1f1c3d48e6b0f4e3c94260872b06aa0d3c0058527106220d40f7831b05ba07cc0f8820b06361e5c5ea817d0d4a27442a9837326561b5c43a8a81043218a440b834d0bb62a1c28781b91606139495f41ef86e60dec16f872b06aa07846ae81ef1c921ea473587a71e4a1304005852726561b5c36a88731592262a41ad32b152920c61a8800b2656299a16fc00b0e560d44580835516b61a941b982df12c22a444e881c516910b7e005872b06aa2d6c1a88b01069e149c54881b105be27540be831b111a1a944e88b490f2e2a44996879105ba20c40f98293050a2c0c1a641f383e60b9a418cacd1c1218747508a691c0605642df883090670d1417f927d1f72099c2d691c4906333cc59e421984ce09942b980270ce608623cbc65b1a610b7e395800b15220dcc1a88b0105be3c2c18583090c6a47fc566472b8e560dcc29384c112b91cfe4158a948e57002c82b8a908e1f35cc0a58df68da705ac10582e485bb0d8c16e46bd84fe318234fc37307011a761858f948c070d441aa82d28017180c80e800a8c07002c824869c8b5f16bc32985390d8a180c72785fd1efa171c349469d8016194c1bd81e108ee1a940dbc36502ff19bc18e82e905ce01340b881b702fe0d341828e8d2642354a335c1cd060919a68118e4a8c9706c41ba84a48bbf047c9ad86f88aaf05ac2ab45af8d4a19ac758455786da082c177436b86da47f2134c3750da5064e18e8653207d041e1b984c70a4e4d2436a86690cce1a7c2ab87970f361f1c3b085ee80531434287872a8017002c083802907a20dec0c982c70666137c29d866f02fa0c145e081cc8327064c19984df0a76149c13481b106ea12941b1866f02fa4cdc9038095060a47fc10b82150caa3d3c75a92cc84d32f5419984df10fa21e4337817d06e602541828217042a0dac0138eb50ab609a473b834f06c62a3427c84a4895b130c03d85bf0752459c81283e8894b273c32581d28327137c29d852706f60ccc48d81b10cde05f41828f97111a4cb41a789cf0f220b7416381cd0a1e2ef42d58edd03250b7610191ff03e740e417241cd897a16b49be40298016041c1e8802911ee26341ba84ab139a114438740298016041c1e8802902ba0c744e489cf039a3cd49818876839b0dec0ee8373039a18d48ff8ae3058e35220e6c4c702ba32bc3c88f2513361b5454484f908a239945414029898e0574293831d12360dd40148eeb225e0c2c4e78725138e24b20adc52702b505de4e784a503a5056e35e8f1f195d041e005837b020e139c337832702b63f2a0afc8b70fcd056e0be830503c62342083c00b02b6041c1bd81e7063a35a42938d731aae0df46bb8c51058e05642568ad70c6a443c24087c90f22258c92e8a9282b70dec0f383551ae6041e1bd8363058a079204ec6d525621fe2049c15d139102260f981f104a9002e16e84df18d619bc1e8800b02fa0c9c99b845f03ae4e540d58f411fba175c0398093011205641b7809d0da60d3c4e781039d6a05f45ea8305004e474413285af0a0e0d3204eca8314b22a1453e400b87a20b743378c6b09be149c236869d03620dd4984834f06a2273c04e8877106220d4419831d1ee21e443e0888d10f605640af815b05ca082c0838173094605dc182934904221fe43fe8743056a0abc081800b0e7e098c34f85df0f3d041e0d881cd27421ca434c869f0e8620e41828211056a0abc083810326ea098a41cc1810fc63ad441c487b8a4e21ea446c375093612648d481cc90f7120431a8ae10d2521de1ba81b10a4e057426381751cb244bc1858725111a223c7358ad11592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266438682d3139e0734985470d86320214104800b0cca149c26286dd85ba2a5c3c84421861a1082248c00b067a0c3418483a506ea1b7429384c520a21cfc49684910eae1e44414870c8e7f002c50783a48b0f1e4416e43a58302021410485270016131439f83a50cca0dcc18d934923de1fe4400830d1cd61d8452c82dd0b0d1cfe1d2800b26fe2632395c00b0e47199434fd3491dde1a7a1d2c00b030202141aa83a504111c661868f2b21091c5e3aa800a8e1b0b740e946dd8302021410446a78c52202c3e04683a5b24d220c0d235030119fe1108ebe8b0b0c642c246698caa37c2333c36d0f2d19363378e9a8c9704dc89b463f805e390231dc4191d9518ce3538632824b04943c945ef8a4e1c622f1c123142d17167d8800a810b19d404245c1826e3cca0c2c4cf03090fb62ac83ec8b5f0c64326458586ba4d7a2a3c63f0d8d13ce2968b808303060423f448fa73232e205dc0bb09e5108674085c108aa26fa1eac6a712a50f460be8e5a83030f44005818103ae14bc26a817d0842123c0d8871b02da0c6c31a91f903520e9c03983f51a52114425583d51669123e0be800b0a5e135438d816d063618d48fc81a9074e0fd46948a7d08a246343bb8a88884305f4005852f09aa246c4aa892d0e3605b491680950c6a197c8fc894d077e0e9c8c684510eee25621eac5bb099e46341f487271cfa3bfc3ef867a867b47bc005418186f606040ee4193861e3dda0c0c52f09aa14ec237845f08c211640a58141091e0f54308818103a631cc19e889683030f8c0c9818087ab14bc26a83d487c74dfc00541c38202070a1bec1dd08fd064e1aa852d03620dd43df869b0c6a3e4c0ac8ee88017021400581930411070e1b9869f23da345c3ab849f09ea4aba0c9c1c3010a0f4454a81b106fa064c1f1896521261ca47e388b487c7064c22f837c87ab0d8c7fe437d8326070c042837d06aa2a545a6847f14fe24ec4b2437d8386021455b9057152905de2968efb1e4e05dc78143138d4a20e433442d58876040495b42158a7a19cc1ea41cd8a5603541f141c38016021491a82088327064c042837b001608247f781e302fa136c0b68fef063620ba0c9c00b010a08240e19235010a064c7cd87a7022e3c9443f873e8387002c042820913aa2a440ba81b106e224d47ef8f1d16b60c241858351159a2c0432e91fe832702145a289d88303260c19f898482ff060410a8304810b02140bf8193036f14bc9d74193810a05fc32b8f9302de487c29784df06f611fc3b181dd08be05040a3814b20da123c03f868f06620b541528897139e26e20bfc085203a002c042817f032606c4193817d0cde0c1410881b711e2424c1899322836f05f433784df0a76075c9ca8e57039a05245c9419382fe06c40c9834f06aa273c46a88d911ae236c4e9831d02ea0dcc4468995274221fc996830b09d61cb43ab870d0e2e1f04565880123fe080c32382e502b2062c0e180730192108415c88f114fe17ba0c9d30902ff0f44547408586fa002c329808509b214dc763919504aa349c74e816f02fe0c7432983650b8a2b7a0bfcec702de136432982551a4e4654863831d0ca60d9482185ae810b41242a3808506f6148432981e102fe06c41ba8f450d3206da0bfca53130e064c0bf4547810a412429080470ca6151c3d987610f523bec18e8585036218ec33f89a28b0b0c743298193105247fc531419386de064a0bfcf9b06163cf2042c6530d560dec433831d02fe136429b8ec7232a46b412a8e9d02de02142f18585069e0d441bf85c5863a194c362902d05ce17fc03f81f10b8a1d3a2f1c37b03c2262452a830b1a92178c1a7835114ca1b1414982e68bc70d946af40859d8e05bc26c865304aa14dc74e9195063a431c042836b0b0a0d4444c85ae8b0b3b1c0ac8268810b194c12a85c702b221ac82a8085069e27220bfc65306f62a2c82b834f0d4a41240f0817e86fb0df400585850bc6024c1aa88f1008e1f4c54745e386f6078c0498d73008e0d8c2f145858016024c2c2437d81260df2316c6231fc21f0c27a8f7a86fb002c18e866f0b0a14841be817d11164d540ac86350a8e1e9c3d481171e4a18b454781b1202518b61aa872286fb011c1bd81e11ad2178c1b18d7306aa0df4547904113a5178e20986111b1a17dc2f982d28b0b2a2c8288b56896f16cc64644ad9cea4e02204c66d1efa39d420444a58f9e1aa473a8f7d07a9107e068841f249911f632b8f4d1d3a0952207c66f064a3b8a141c8170ea10956337831d0d2507de23793130bc507be1548dde824f0aa46e441078c124d2a049c66f063a3b92005c093024e29fc005812703de024c29383d10c96041c9bb81b1117e2304849925d0e5a1d5c3e088010bdd041e093809307a20dd40f7800b095607145a984511699024e0f7809309c2049c08d800b06f6041c1b183d106362a543cb887510e21a942a981c114ae0b1c0fb9377150212b439541f782360454543861d126507060be831b06c62f54101809504320d341a28eb5011a08543418255060a01ac25b840e82ef05640e0410786e6024c09381ef0016149c4e783810eb21d040bb81d3094a041c0ac8a95019e06bc3528365069a0c6c13082e503ee0a0a0bbc1ef139e2ada066cf252105024e04980cd024e0dd40d881ef001612ac4e58455137a130c70a925d275a) (ReplayFast.packedGroup 6 0xadc0c3c1e31ae5031e063879301ea1aac29986a50d92327c0e986cb0b2648146ef82711b6e0b641718cf71c263424619818711de10fc16240c78f9e031c14982130eba21bc619887310d621c2439cc331b6e3fdc110858b1afe3722438c8fb12d201e44f9475d85121d72430c861058d21be054886b887e0b1a430c38d06d1031e3e780c686970fd470d40c784260b1c71180c718660d2c430854b06d121867e785f3121a27fc03d8a288697240c4fa807b143d031e06380a8842709b415b821305120a5c1498c9f1b6e1f3c1a5475d8a063f8a1a5cddf0bda08745e88bd308ca21ac61988611c3601fc96e800d08fe1d742978ce100d645d41a586a525111d7608e88ff0c4e0aac3ae4861806a07a439a86f510c121ae6ef823d1b920aa441a421384261f3e22a87ce90273b1467042139c46204c232821310d5204e1488e93193e386c4098419143d21ae4358c331bbe388c10e826d1b6e22cc3978e250e7a4774059886d88963382435cddf048a08f41518dc922b2219e1548ce0842709b414282871b6e084c64f48638b823892109c21d271e1cd437a872f0e7200d4232821318662186418883599c2112c7124831815e047406b4213843a094c11e8e211b9238947628ce100ba084a093c12719c120be1bb8a6a902709141238812905b0f6c2354829a33e338240dc44b1cf1205e58b8b2507522c3240ac26d0591204e9b58e20901723b44d5807b1321200e40180fd02122502401c913020229ba3e7c7cf022a33843e9c0fd021224123e7c9e511f20454401475d8eba0e023dfc271193d1ef68df8dc88f7723fc07f8a148f3f282c517890901ea034c64f479b8e9e2cb23cbca1b0c72178a3c9c6110eb6388a3b3c52924b11d8e53685f314ed1d6e3ac81d30bee28ca3acc5f514b51d567098db7272608ac8df8c328e831d0456e8b4a8ea329142f98a2e8e9f17cc58b47418bea17cc577473f989a319423d8c6c8e57002c295852d16351c660058b29065a43245384717965e000453b470da3aa29b236ec4030f3e1e1c3fc894308791af68fc84d50a5e1ef2353c00b12260344536469f9ade1af468c460384da0b122f5cc951b5a09fc70845c5973e39ca1bfc26d06fd161e7a18d728aaf0ddc80a854089e70ddc084932889df419469f44bb8d36457423187e68217042c27944218bea17dc58d43e38016033c06a893e86ff225c89093131d1d0db62fc8ca886ab0ddc16840bb88de02ea1a8c52f09be3bf474e869282173fcc085431384d2247c03e893c84d301e403b8aa483ab01dc61741cd9c2607061c98d72835b0d7c8834181820248fa08cc66502320f1c27741198cca16ec3bb83c70975042e2968eec818f07646b9408b81a22a9a029c55306da26ec02984d70625002e1f1800a81133a548ee40858c6a18e438d820880170dcc00580850b8a1e9c7929294810b002c0e081ad036219940c080850e560d4408c8af526921ff43e38457255a2b92042c355039a07040d6808b10b60264197800b0cca060404282030572176c98881d504be022431a842102b216cc36e83ab119d022e82881b1001619940c088e111be04645a8808b0c063e5a045cbd5065e0d8c369928d0216022c9088eb504ca031a0d6c18106f6078c1aa81cd065e07040d8800b0cca3fbc7f48b3706fe0d942ab81ad06a2269c49b41ad9a960cbc1348159035a091417245579fd20d943528181227211aa1bfc18120a2002c34f92f316ae497430185270b0d0d560e081b1001619940e6818106f61cac1a7835106aa216c1bf855706120c344448887158e05f42a98bd50d4a199c08c8ac50bd6114c55f86d304320d3416f84570c6a4ba455c45eb8cca269c494455786f61cac1a8835506fe07341a781c100160c6c333855302fa1a945ea8375070617ac3ab8635248a0b9c2ab82df01f607c41a683a304310d560e09051001606044aa8ace838306041aa8a930aa60734353832302fa21b443586a517aa0d948b8872b06a229940ea81c102d6499c10c81b906991b7604c8365064645c435285530406176c0e082b909ca39421aac1cd0d4e0c8c0be818106e6002c1bd83551faa2a2c57490f70f491a9e0c0837314aa1a9c549800b061a0734332885b1516131488d46a780160d5438c469f86f6078c0c68962867b1a6c8ae41cd801619940e68e870b8907360c0800b06f607340f09347131107360c0800b0cca23cc4d489888303002c0428181067a08244cf833d0302021400581cd0d3e082429386dd139e1a9a36ec53308c21a9433284c506f64f3c1b386c90c6a47bc9a483090ff21fec73587a105ba48dc33d46a7a0ae0cf234fc00b067a25540c0869f11e2149c2628665036247bc9a4811920ae0c243fc87fd139e39ac3e382dd124a115495689208d3f0cf4507800a8923249c83c44218a4e14ac196433d8d4e073421084e108c2002c19e830d061219941b9911d0d3e12444e746a78016199435389cf0d3d1a9e21081cd09c20cf4184800b061a06040428209098a0c5424886650a4e4ddc36e890f149e3b9c22a8a5089231a944318861149a154c33381c08843002c33281cd0d56108404281810412149c00584c50cca0cf4184830d061e1b744be442183a60dcc9a48eef10510e962dd86a6839b002c1d2837b09224f3c1ba8181010a082438b90510cca06c408c89cd0842)) (q (ReplayFast.packedGroup 6 0x36dc06b821d018e30cc8df8dc9044638841fe8f54818f17840398ff710e6168c06340d79b6e00ac7128df7005a104c5e88bd3085610cc2178e1b193e00fc6ef82710c3644940f4403f8bc20a2478a86a508921832015ce251bee00ac61991bf1b92049401f821d01ad04be0f78ce0805700fc10e81251bee38940158e21045208c46e48e131d3e3a341788ce11bbe049e1558e18807f04946fb8e25007e30cc8df8dc9048a035e0a485c119c207bc059c285058500fe0158e21016637240168df71c4a388c0448c9f17a22f4c06b8ce1015e04743e78e1b084610a415482ad007e377a06bc8631bed02ce0168df71c4a388c0158e210112327c092841304663a7c7468ce11bbe02cc08e87cf01ae386c1ed8e91012616ec21f892a824b00ac7108e251bee36dc0928ff704461ef2092c02d1bee3894711802b1c42022464f803504fe104c9c787350dea037c05780d98b823382044c57708261dd46ef81ed0bba02246db829101b2087493c8e891c4e386c1ce8125186646fc6e485a1024d049610e8e891c3608c41d78e130eca0b5c3a38d0923a6383206cc0891b6e0a443ba8ddf01b230cc8df8dc90552049206cc0891b6e0a440248413010237243ba8ddf05523584670408180e616ac119821b1d12015470d936b075e00c43b786ed0e660202044c7751bbe09cc0448c33237e37243ba8ddf0552338402f844b1d550226209863f0e6a1db41d7842d1c3500ae7118e251bee1d646e4879d193e1da409780d91bee389410e85911052377c13c80b1005a104c0158089104d04be3b4821d1bee38943ac8dc90f3a36dc1108c330de2377c15182a919c204bc16146f18eb237243b48db7005a37dc712879d193e00d4711827f043a168c2098e791036338422780af0baa037c2c786f30de2386a3b4cdf71c4a1d646e4879d193e168c71188071b6e164412385d31052377c3b480d981b230ca3b4c02d082600ac3b486f3104d20a614285e90d41209e058827901bd1da61ed87690c760fcc70d4807805a37dc71287591b921e7464f85a31c46104c13f8035271e1cd437a861b01be377c05787e990da39e2378c03d0de11e763ba8ddf10ce1dd46ef8d7300d61e4e1538e188eeb17a414b47599c4a168c6fb8bd117a608fc10d806f00da1124767473382360b0a37bc61b224a4672378c7330401049e1138e1305ae049c684461b806a3aea14bc28721f9049e7068ead0c5e1e72092c12519c103661fe87e881af00ac057934f257a0362063c44f0c3500fe1a08e18805b00fc06b8df710d636dc01f80d71bee00b464f80c70a7e052441381270c220a5c48188fd04e2377c902877511e239243d687c71b3d0a5e6fb803f1b6e049c30880d7018e14fc41383f51c3600b464f829704e2034c6ef92050b261dd4713832d1ae611ec684804103320b9c8bb8d24852f049c063803f0bda2814313889d0f95049e06b80c70a7e37dc01f8289024d00b614b802c8ddf06840f346e99f7e43aa06bcdf7007e035c2cb82931e5e38920ffc6ab048e174c27b820f1d120f6c33a8653009a386c713803b1a11035e6198db7005e37dc01f834b193e1bbc1ed88711c36162406b827110de377c2c5919f1c423fdc670934f03fe1ba2377cdf70dee031a342c02f239218fa1a5c143052e03d2079d23521d5020e0998d72807f37dc01f8c9f1c46031c29f8083029221dc71080f31b6e0914021919b1c3610644fa834b07b620a41368cf70b361b1c3ac8a32869702a405280631b92089c43c40f3818e37dc041803f193e388c13f80f307b60d2c1fa88291c3503ce29f8826810737dc21f8083007e327c619802b1bee388c3c983db0d0a338408e88071206106470d83f31c421bc410e82311d12384c136828505ae20c46ef8d091c1a1bbc0a780f28de300ac9a786e90de217dc41846859bee031c29f86848f271e4c06340839bee031c04186f7887e1e4a041cdf7007e327c71183db106a1bdc70d403f9bee050c6fb8e23018e14fc01f80f5052236dc1438ddf04da14fc619802f07f622cc39a86eb0d0a338402b82ab08d60f6c04181831ae63d0c0f3487992fe384a09dd16522b500fe01f813b24e2049e6ef81271c4921de1fe882687f736dc6198bd117a608747fb822104563724709846708d60fec17b83cf10eb0be425e48719b6e327c619802b0b2a21bc06b83f30afa3882437cdb704e248146ef48359bee36dc13f8c330056031c29f83f3106921ae2cb829319ed20a62c080c70a7e0eb40578828824f192c8df8126875b00dc9cb83ac81af031c29f80d7106b388431f87350dea20c4414cce10d0b192c71240d78f3e031c29f8bd117a620a406b86f30e664684110822b1b92384c76682f70d0a4452414c11b023a20d423346f79b6e30cc01b84190c7609fc45d876f1fee088437b8dc910623b2467047e98b4609343f44827829211aa3e7c5770832475a3cfc0b1015e20a46ef47938a7e11aa3aec59521b91cc60a28d72818f37dc063843f829635ca063c0c71bed07fe39881fe869710641a5421385263fda063c0c712121e7c235821313f610fc1fe8e210eba0a4c6db82231b9246fc712475d93f616f45218e2324521d4221fc9fb186610fc14b8293193e36dc7fb811d044233847648dc8887f27ec5178e230ea21a94581834d050a0a1c7fb8c9f07e6209a109c0c70f3e) (ReplayFast.packedGroup 6 0x278a35eca710016279a346c913001623e233fca6b00162782322c93d0016240231fc4e10a5e05b46cb86bc8bbb26dc4d689af067e177230dcb2916222c8c9e08b1a8bbb26dc4d689ab13621f744d745c1a31a1f122d0cf9f0fc9021633a808489df156c8a1443f887e284a23ec1751021110677a8a14887f1ec416440f980160dec07c897887f717d492b8f1d09da3b7a1aac15f05910c1e1a78ab685eb19bc26f853b08de14bc23e8657222a0952179c77d1e4e4bda164c5f30ecd0b1617a82f281070b1434d8213010605743f3931913bd0b1650e835514ed0aae000871714d629c4536869b09de020a153c17d05d5084e26286390a4a275a0c9c34f0426064c0adc30f0016056c4f64213801625ec4b393a312d5056e0ba92c081f7287453b8b1b24ba06c457840f9801625ec183896681b718e408540c78412178a041c5250d7100be00588fd001600ba02ec63902b500be48693a311f100ae6fb802b005e00fc04182c6805730cc6fb8ce101b600bc01f802b00160174063870f0592084c48f40c7986637dc67080db1c4a00bc6fb803f186600ac005805d05560b2448f8293018e0fea017c0f91c4237dc02e8c33005e036c670811b007e00ac005834b193e033c068805b052636dc31f87350eda0ebc70d842b226e389207ccdf7005e30cc06d8ce100ba170471240db854e0172017cdf700ba00bc01f802b001604dc4a285211c4a04dc07d85ed0896192c16289410c1211044a4402f8b4237dc2ee8dc9047e38841198db70afa30cc0178ce1043a017406d8ddf051210fc07c45a18bba16846e440db9bee0174015834b193e087401f8c330016036c13890b48bbb33846fb803f00ba0aa46ef82890cfd00fe01f85a11c490a9e08e834b193d03e66198ce100ae017407c84130856386c9b582a68b43168402e40db805e01741a58c9f04e2467439a86f50dd6036a156c28d1d1103660ba8d36807f37246fb8e2500ba00fc8cf80d91bbd00fe6708bd317a2017415682a91e86377c1b4803f085e3aca1a5c433069517062f0844b21bd03e607c86108b431784768454785ee21d2044ce4b011114462f3828d0b2e1a82280cccb04e2331a0e6c1cd109d0aae2f085a31e923d52153d199075d09ce595800b1485073600588a8824f179c09340c5888e03120c7c5e70d41049e3528f1481f30c8409385010a2203e20c3c6450a8d049e30785e5064102266ed8e4f01e9017602e808926423892070c27f193d02266fb80891bbe388c5e98bd100ba08cc71285ab237e3a7c61985a10436338471080e10b82049c0d1836905563d0a093c23103990386119843f058d02266fb8db71c460174044821d047e08f47108c331c4a049c15b82bd01c2327c2ee8f3319c1049e6db80891bbe388c139802b0016016c15c81868113377c7118db704e6017430d812703460a8c15d8e250b560a9c10d8e210112063a30dcddf1c4636dc139802b0016016c1518143058d049e6ef805d1c4a3a7c3aa812719c117061368279193e022407b45a18b220eb2093c2f1024d160e6d18c25045e37ba0e0c1c118110eb62d491cf00de0eb2153c23f239e050c0c784490c3a113c75141eb801a3b4a02ec05d1bed04be136826a80bb01746e48e250b823384156858681c3022407a40d9854e161a02ecdf71c46160c7108dc90b4200ac00580e1043a04bc64f80d9048a36dc13f938f00b61cbc15187391c4a3b14670805d03d503666e48c330c3638943468ddf05520362346c2850cff10fc162461b825e327c015800b1c46038410e861b1b6d04be2c18e231c42372471287750112192c09745839bee00ac0058e2301c2087412382531b6e30cc2c18c9f0c3709fc02d82b90bba33847268d728bbb4e3c39a86eb0dea09fc01780da8b0737243ce8e248aef02e4145910a83df01e460440db815e04749a780db07b6104c23541c198c2047465d40e181c237da094c26d01dd038621f80e10252327c6e48e23005607042bb81a31d12033c06a89230bea15ec550892c838337240708129193e388c6db827f03460a8c0e08c3310c2386471282ad102507060d18db70b0637244308e191c4a19fc156859f0fd103866e480e103de30cc30d8731038207bc61985dd0aef0a142bb461b9b9207bc61993930e62186a0f7c221045208946db8e211c2616446b981c102663384712882903dd07066b98393058d03866e481c101c21cc461940e1844208a46db80e11c4107066e482c7038203847108227039903860708e2483830704163461b9ae60e4c37745dd99ee47842cd868e8af7140c867412982521dd471241298af637246ef812910cd15ee6e485779bbe0b0c4308792838307049c943ad80da3b3a1cecb61178907fe61081ff044608a460d41ff9b6630c41108dc683db10641d641258b463b72087c68d0d2903862c88ea081bb1f8c182400381ba000c07040d7979e2f2423d8b8881030f6c1df402d8236043a015cdf71c4a00ac2f080d710d60a4c2cb8c330c1a07b4710802d043a08a41078dc9001a46f2016c02b005a10ac01684131bee389401580d7052621ac61985970bc218340f68e21010237240928c9f0f3e2f4c5e88539007e377c70d936b0af6468c153811b0b0e0b120f6c5a303fd04964358c33082610dc208829b1c36388411983af1b921d942d08d4081af38946fb802b005a))) (q (q (ReplayFast.packedGroup 6 0x58c155811f060e07840e18a42860f002c0d881e116563ce40008944823f03341ae82ab005e058c08f802f069e002c19e81b113661fc438f873b01262c92155c02f042729cc00589e883231414802416382c60aaa08fc307143103360c8835d019a0d3c27d811f04250b861c081178eae1f4408b8f2509da13ac7864213943a084c39882c9a22e3ec2109d1ad1652071e88b8e4883230d74066834f0322047e005811e832300bc0f084fb069e28744db852103623e6c3d483631df60b4c0e382c9019e084a066c69b069e064418e833f109a18d473380cd05c10cfe0c8869b069e0d740498355151a0d3c1b1833f0bc50d560c8835d01261a6c0058355069e0db44d840cda0be1f9c24c836f01990646183835d0322286c55e8a7486db0d8c19fc33f00b50d561b18f9b06aa016a0c8c69b0a3e0d3c1b1819086ab1e3419e41918322016a19fc51b0bea24bc72442e18a3e252a164c1b120c624748f5815916524eec58d42ab805e0d8c5054241965a002c52242138e2e25220e1ca19031a27a20c9c02f143106462fa892f25fd00160028d8c82ef1ee489541638016363a0adc24f0d2903ee64980fb1c0903fe1638dfc80bb360420c8d8c805f0d7402e901d00ba137c337831d0d2a1a44170802f02fa0f44182824111a500be02e866f09be0c743488635005e03fc395800b069e056c4db89810f623bb20adc05d01fe19bc26f831d0d2218d4017872b069e056c00584c70db605744eb8a7682b7017404980ff001600bc38c8d8e81ff017480e80ff069e28744ef802f087d03fe02e84df01fe00bc1b1875b0c22024c33784610fea0c1c9828e2e823f415c4f640ff86ca03fa085c0d306d903ee20c8dfc8107088c611405d86ba03ec041800b00ba00bc1a789471632042c2308b0f08b22c8453a86cf03621e1c77d91eb24b5042e041800b01f601744a3802f16322cbc005845908c22c840de8b0e81f70d941ae810b069e020c01780fb023e056c0eb847f0411056e005802f041211fc22c814b02b60d8c02d86110bf238120adc69b001626b4589847d14d9047e34d872b001611dc10986b902ba1fc43cc815b001626b469f931e81f719940858083001600bc58d811f165211fc230845903ae2c442ee872f01f613ea08fc0830016042c1a7802f08ee047c0adc1d708c20aaa08fc00b08ee26dc0ae845908c2186a085c35d069e020c005805d005e1cac49f8949021623c419f82c90be625043f784550f8e4aec322410b8016252434d846d0d7218e43f387f10f32148c346893d0362115481a894081f705d47fd408386ba020c0178a3114360d3c1aa8365148d020e1ae80fb00ba00bc1a7808308fe14bc08f845908c248e456c810a823f240c47c88ff03ba14a420a8f18810703ec02e802f069e020c08f93cf08c21baa08fc8f911fe1c3c478408381f61aac1a7810b12da020c2f1410b86c61aac0c940fb80ba03ec1b2890d279e13ea07dc34f06ca056c50e40dba71a279202ec35d005e0d3c02e80db01f62c6450d80d1021629d40b181b11642123422a871d161e1e0408f885b164d047e63f85f724b5042e58c8b2f0da2286a07dc36501b61cc4017800b14620d3c1aa40db86ca017406d852f09c200bc0b691f91b2e490407ac4e107a1036e085836302ee00bc08d836300b60f8c07a834f0e32036c08f81b1091a1c843f98c1301f5047e02d802f14ee219408f40db9636036c5364177805e046c07a805b142628740698797023f17e46568ca90ad21b0a085c34f0e450176085805d005e0d3c1b28363165e2c6450d817700b50176085802f069e01744d6896d0a560d9420f89b680bb00bc08d836301ea042c02d81910d5601742fc811e82ef17e43c1405d8d3600bc08d805b069e284c02e83e3018e05dc3fc90a88323042c08d802f06ca0d8c50e8b1b00b603d40688611084232a2085c1910d56002c08541918016046c017836506c628cc3ad80f503a6047e30892c28217046c07fc02f06c61d6c30892c481cb19bc0be8327060900be07f800b0a62064422887b715b2116c01780e50c8a25041e3877b06ca2522072c19108a21edc072810b06ca1cba085c0ff0ce200ba072c0ff005e002c0c887b7069e03946c7402f81fe002c0178531032211443db8ad908b61a3433f8a7514de12dc7e540ff81fe14c40c884510f6e2b6422d810b142228543dd83c708861e3c39683770db1042e07f834f20ad03fe0c884510a621edc56c834f0d1a277c0e189e481cb03fc0d880cf01ca047a017c02f08b614c40c88ad90f6e114422081b10016042c4a085df8cca155a085c02f08b614c40c887b708a211041b2800b069e363c00585df1646021408545df81fe177a220c00b0cfe0e94537402f805e06443db853115b223fc22d8a1108a21102017c3650a6206442288ad908b60d3c1b1802f0dd917062e092ba805f0dd40178a990ddd064622f81908e63291c0058b2e8e5f28ec0058b2289f729dc00589ec83230d74298819109be07742a7419186ba0d94228872f08b6064434d84fb14363d446c744fb89f60df406344fb8d360d3c29286b909f61f9a0c8c9b712922cbc591819116211cbe228845b00160c1c5238a2912f624340c88a3a836737d40d980dc8e1f0dd47ea415b82b625ea378c4c702ba062a377c4ab14751bb64f283a513c11bae33f86bd0e92) (ReplayFast.packedGroup 6 0x2c47e81d712d61c740e992d5252e1fec31a8f8111363e4a0d1c3d507ee068c52e89dd03a61aac22d861115f228021eac61703a5068e0d181b10f2a074a0d1c1a300b6074c34d8665245e394c4b541a383a64b54524837510021d8454e81a30ffa3f1c33a873302e6002c08d81d30d561354297853b08de20f407c883f17aa05b491687a507aa1aec6cb8d29140620940dc84ad1cf6281a399d0f503a51c76091805b00162822375d3790dd636f413b8da08dd709bc13e8de48db72c5c0058a2e8da3002c51546058a6e1812361c9f313ee0e944fe465f9106002c41d464d83ea41ba110cc350442372a2fdcbab17c608bc5b245d79496002c4ed40bb8d4a02ea2d0c37713bd16062c0827d04f631a22c0cc550502347a28dc2751a0211ec6e8451984ea3762204c27b04ea36820efc6ed03bd0e061408e0483bf0de429f8241062e105417f83810812077c63b83950c6a19747468123241e0b92204c379062e3ee47ed840905fe10540fe885b02fa048c2d684c10a3639243d48e6b0db61bac0f9438186f20c5c120853f270e036c28c8379082a0c5c17f92ab201a090499086e5089a0e043698123121a28ec28d88c28a33146409184c10a3e39243d48e6b062e1b422b7c11519d5146637685190a7e077c7f545198d56036c1c0427f9a46363413f8c6e882f462c4b542bb8372099437041ad9cd63bec0c484170bdd036e06d82bb0359127623191b0888714848f943ad8eaa44ba1d5c45702210da607e810113c907b62c081ec81b70e5c06d436382fa17ec20a8bd50cce11f410c435f9ca613e47cc42b78a3243a2115cdc5184608ac6cc40db81b60adc0d6430386ee333a0e7cbeb17ba11ec5c7412d811a2cc206dc36901b604b44ff892d039e07644cc8a591c3a2aec53f845b1585073e06d812d125a27fc567849d14b104b618b81cf0cde0d7c26f869506f204b20e7c0db06d20d7c1b181d906761c741d5831706f2073c52b8cb506050eae49592f1121d0d8e1b4835f03b2036c47d896913b605d42d0435f86be036c1b1856f0ce229521b1c65f12510d7e06d89db13f6087e8969332835b0c5c0d640db86be036a0e7c31706f24a3c0b4836302461e8c17340db81b60de418b821f01b60da40ec8379062e4a3c19d816905fe073c1b191770d860b9a181c1690245036e06d8369066e077a06dc5d701b60eb418b836908860e34947833b03be05f406d8bf702d20d8c181815902460b9c33185270c6a16f41d545d781b615be3698379062e05a224ec0fd0e65110e1bc8d2a875b2584548867116b5036e1b4849d03b214ec18b833b01b619bc26f80930d2a1934221856f071a2f046f583ad118e370c6168dab18e2082c06e456f862e0da424e80db043f137c337812d0d29074610f8c1c825b3cc488182fe81b70de40ec873b0ade036c4f5837702ea03f40e88f01148e1ffc3f240db80ee076418880db025a30ba2b7c56f04c21052096d2510259036e03b81d90622336461780a908b611543e980da893b0da40ef831706d2175c0be9107071a241c3ae849d13d51d763b3875d148e118c3e08fa08ecf290c1bb85bd1c564274714475da4ba3d922ebc8f9121a24241bc837712be175c48547599b76385c1158c348eab05d43938f810de11cee47c890d11ca245c4854739a26a4f1415a473386ee2162395c02f073512764f685bd0939036e4f180db13d91c8e33286391ff242122ffc5ff1c963df49984721899a134c521471f85ae4b6a38ec96911d2265c4be882313311c6621589308adf15bc4bd471799521ac4656470fa2ca41fa33bc6771f611bbe2de8e008adf259c3f2898f05650cee19d83a287030cac8c3816d0702136c7ed856f07a20b946cb833d23bd197e36986ef02da2fda0b7cc09182a1ac4608416985fe05a400d921882d31054133826507aa0d8c17282e702de05a432f8c4a86c7105413284090482453c105820d0fc60d8a377c53f1fd6077c376c31706f20904661439784820de481083171fb6105420483970a1e2c0c14481268da309041bc86d08dd714446c586c505c60f42368c2ff0da2105236dc31703e60de420a82dd0b0a00848f846d38482048c260852106f20c5c17f84151c921ea473586d183e63a341cb46c39f6a086a35ec2411ae51aee26d87a5012a3652066c5fb01991ae60b683330cae33e444f90708d2307c417346838a8616fc3ec46418bb213947eb45718ac207c42b8866105cd186e1c98c4e8bbb329464c8679195916be9c88e128a1345a49d5450589863d8225dc3730d0512de0178e20894b49046e7448d87e63a4a23ec2410da5110e1208fc8888309048b8443f82461af220fc2411375105612083448813090428442ed84820bb2174c24105d10bbe12082ee85cf090417343e3886e1d721c0c24124c508660fa821886c70d8c419436d8a7a12921b2c4b108110d76120864086ab09041a6434f848231420f9c24103e50cfe13c88c4819b033479f433d848216ba172c24105c90c1e06682e485c310ac87542ab805e37da118c2311b0909061b280cc83270dd4170411786ea045a0b1c851001622aa08fc14707a1033601780cd023e0d74120411f805e0d7406682ab02c6047c18381932746290a183c4bb0555047e066835d02c617d408f82ab235a12ec34d802f069e28f429286ba823f00bc1ae869b019a)) (q (ReplayFast.packedGroup 6 0x15a6304805a876b4ddc02d40ef8a5e13540178ec70ca2465432485cd01de1b1c02786a3085601fc2b483b48b9b00bc6da8659243d0dfe1bf8ffd00b5161600983aa8207040c02d40eb81d6016a1bcc379082916062b286928ae714cc366449385ae0b64249451b81b6016c1b080c9031e306224ac38d0689063e0c782e317ed063e0c780db1d12398c2cb820f009a1254007829b06c2016c0918e990a35063e06d8e891cc6165c107804d092a0a6c1b0805b0d4a048c0c78573071a451a0c7c0db1cc6165c0c74573938a1cfc13a8d3d19e211ec6a1451b9baa341428d8c4e8ad7080c18c82e48027004c326436380260d8a2b4c0130bfd06ce00981b28113004c04440dd80260372029c01300a5086600982188207004c0814567802620e21b2c01306c90db6009836c8acb004c7be433580260cd22afc0130b09150e00987e28a13004c3ea44ad80263ad2250c01320a912260098f4e88d7004c32743dd802640421eac0131ce90eae0098e768747004c72743a18026392a1cfc0130ae5009e0098026862f0c5c1cac1db0e550d3e4f9845d13e90cf61bc8f10845b1d6419e822d045e30ba19ed0371b610cee10e8c1f0b7e289a19bc0db21f90b4e06d8c1900b50b3e13e828118e90a7e536800b13c509ae3a0875101b6002c3cd422b87b61752112c5ad060907f6273869283bf2edc3888b8683a33a946bb419d994a36ec1388de282d30dcc4174163845622e411281d082230dbc06d811100b503ee07d826f0f7d03ee6db827518f903860708db718fa0a046de40e181f6038471140fb84fa03ea088cf8f0217348c1378d4481f709ec65440f18b021a7a077c02f1ead03666a28d2304e231ba051c00b10a501760fa81f10b9a448402d4025853e366c02d40218ab20e7a00dc0130d8e4dcc29984df26f5004e0128013003607f4693401b80360084005885e804320dc00dc01b1082009400983d51492216c1ca401b8676002c1ea8665004a004c29b83a10756000463588a103c2058c16785211095004e00d80ef07aa0e8c2b585670abe182c00983ab0ba2008445088b11f5a228a010c00b0abe004c1d5801b0ad6182c42b88470be60f541d185670abe17448bf8e328027157c00d856b0c1603bc1ea80250742004c010805d243a33bc078833d0146002c42b8847033a03ec08585f31c76016c235848906360d3c9168168814703bc19e80130042006c078855f0ad6182c06c405d8abe006c2b5860b01de00941d0802100ba47e471f8395067a028c06cc8b1114642fc42040a387aa002c7dd883680bb157c00d856b0c16028c005801b01de0e84009802101e2079c423805d18dd028e077855f003615ac30588b1114617cc0f38d8c8037044422883a3004a317c077839507aa044400985670036058c0ef826b08a6113c19e81e72566028c6378d89182e047406c917e84d710cc0ef40d98016036442f41df81de009429a83a318be0f5408885670abe113c229929d0ba2079c0648d8922fe002c19b40ef81de077c06d805b0ad6157c309917304d6238442888bd0bf20354654426b804a0e840178aa304d503be0ef80db00b60094009802105a603bc0a0931d11c221441ab86bc85a700942b5855f0a6a0b4a1eac3a307ba0f5446e43dd83be0f7223cc373210904ee09d907e882f0d4c1fbc2411c450f761d18855001622ba012c3a307aa009400583dd11ba1b4c45743dd804a002c1ea83dd02c60b2442f43dd804a0f5406d805b0da60cec1d181110ad6159c2af845308ae22f430791730ba245bc2fb80d5194500961ea8013004a008400d8e83106e21440ef932b10810e8e62e833b0222114c19d811107420f7435583a307ee002c42388491bfa0ea422b884487ef0e841ee919507aa058c4538e49222e217a1d1c33b026e0e8a1eec3d5114a0cec088845702c60fdc0058845108e0f7442b43f79146228445883dd8e1e150a1eacc6b06750b461ab82d0872b20840058818867b2024005880e866f203c41088ab11421424722431f84fa36aa150c24105410b4e306929c84d715ac010826b03a50a8664382a100b50a8e6fb8dd704ee38120e9c2a30d16016a0d1c65516860bba02dc3d50016016c0d181d30cae3e0a0e9c2d303460f54005805b066e0f740e942d387aa002c0ef805a83a7068c1ea800b00b6074c2b282d283a7074c53283d50016016c34d8f0f1a1a26920e9c1a30126074a181cced05671ac467441d3805e0f5400584a100b63cec0d1c3d50016016c0ef831706f20bfc120914f082a0acc0e986ab063e068c1ca8c771d1a0b94181931d06760cf416143038ad245e413541a380b60c5c1bc82ff0482453c20a81db09424aac19d8477067a068c16189390606299a159c00b00b60de420a82611602299433283771ede1b5c4d287fd0dfe1d0c159893687ab0fdc503841707aa282a1fbc417141611641fb441793ba105c23c821f05a511e642d81c70e390fde47e83f70f4e49744ee43f787ee11e450543f783a61aac1fb88fd08a227743ad8f8c89434d8402d44799c924ccc8c7935d1c8e1c741698a03141a3d9c50243f7940e23f41ea8a0b264a27721a3cfa5068e1b621eac1d30d3627741d8c3b1094220420d1c71d08fe1c740d183d5122227740ed800b00b50f5638e81a307aa016c98e81d911d6068c98e81d308f223f21eac71d0346) (q (ReplayFast.packedGroup 6 0xffc05087690172024401340a18482143425884ff094e4a9412286cd102a043c5e882e1065607ac05042e188de2f9c5e38be117d6073c33c86b116b10ac612081d908ba11bc23a84af094e01340b882b105c210cc3b4841107fe027c16142e185622ebc16b81d905c6090428584af09fe129c21c82990b2e21ac1ae83fe856311d4026846f02e2076422e850b095e13fc2538577087203ec238809f0b920ffa048c09122990a665b682751769076628584ff03b210e414681db848235f20ecc28b053235f207bc1231362002c4ba40f188de2da45ca828104ea2e6c5d78b930b2e0b8457b919f16ba2df408e80f1048e2052078cb5d172e12bc2538b9907fe0f7c322401d8482036c07b80f11f1203c400e8391092903c62f381f5003a036c15881db01e207644a886090aba1aec9b7846b26e60cd41c9851a83b30ac40ec853301b614ec07b82d396f2049a078d18301e1076615885e7003a03dc06d86070b2e164c2ca921f0246076430d82ee83b30ac42f380db0c0e164c2ca921f003a07648bc87108563179c00e80f701b60ac41b083910c0e165c08842bd97522eac28b42b1857a03dc8c182d301b61aec8cf82b11dba0c8215ec5e7057a4dbc06d42bd857a00741b0859701ee052c16942bd8c12036a088c2411831007606d860901b604442f3936f0b26460c15e801d0dfe0b0c7d9401d8482036c08885e726de16542c9918301ee1c4491a800f003a048c0b88316857b0ca4173429581b60ca4107411181b6090407b8f8901b6090430480f7193a063c15e829518dd03de06d93d3048203dc088829b057a1a2c1cd4111a156036c0e8824101b64f4c09f80f7022107461208da681ef03dc06d8fe504822bf207bc0db0d764f4c07b838907260af4855821b03a104460888398875f158c2ac8408862f0c5c4e2403187be0ebc0188cfa881313642c0439597d2049a18bd34d04f61cfa167c18f1a4101c625984af08ea01c2137c50104dd03ee2cb804d041d03c6078839501b503c618b80fb01b600bc20482cf072603c2167c2cf0bd5102606d8409005e3272204c0db0c1214cc18b92991f450c5e06d802f1832036c18b93d2872b1dcc9e940fb81b60c2407d8409072a4f4a204c0fb01b600bc60c4115979a2dcc13d8ba481f71dcc33a80db005e155435d84090b664acc399865908aa179c08a93d301f61e2a137cc43188209bc62340fba7a6179406780d5129e245407d8109199917962f2890311f224143e980868bcb0da4675440981b615549e9802f0bca4a6420445e581b6320c3c680da8813036c2aa860906124f4c299802f0a7616bc2ee86c90a1a036c0938408856318242f282b10b264dba2aac0db005e15523cac02f0a663702097c00f025d0e769e98b6f073a23ba167c2cf192e09ec6d7479384ee32a23c6c4090f1703ec64244098812036a094c11b02511e1e21993d2870337dc1c08c928217042c6b9449186ee12423c1c22f1751124692e87a722be13b427584908f0335cc6c6827d1a451bde8a88ae70936425a138c2710ded0d8e18d83628b031a442c045a186e6168212bc5c704ad15ce37f93ce840300f41004367805e15ca15dc3670575040e18d810280a711bc02945c586320b721fdc35307f512d619385c486cb12d41b2435d8d220d723bdc3731e950a767c4829c868f04241a342cb80160b2c4b3476f89421b2a152c89705491db6584800b14411da65d78bb504ee2eea1adc35b161d01c603880268ecf088c8bd43138626202a3adcc33187a1ac461b473d8d3624fc48988ff036a06c49354555a7a60382166c30d061625e2165c00b0eb627aa131cc5b1a9609ec68a40098e7a1d1c16582cd00121554131475d895a0d323adc30f001627b47ca8eef08f11d6618d82e484af0c9412b41fd867207f2053c3db014d10be478893d075224fa0e8c1d11a891096217842486b7002c513435986b6002c1ac47559c9222dc3d3450986621424347475184823e2238ccb430caa0b9a10bc41504ca150a02dc21700b515ae2b5805a85770aec02d46058c0a016a009c01300b50d8e1b1805a84db1c6402d40db81b6016a0f5c26d03d5049e1368126830f09b40c3474184da477a39dc26d23cd1cce1368f588e5709b4859405380a6016a23ec47d00b5086610c805a8bb7176c02d45678ace016a333c66700b50dae1b5805a820f041c02d471d9676016a388c26d1d311a8613686a08b97172c02d46d9a272016a369c26d248503de13680f68d7709b475c46a384da3c5205ac0b500b51a7e13688c88d1709b457c466984da3b0a32cc26d1da919461368f2e8c9f09b467b435d84da0d72326c78b00b5192613690ca8abb09b42ae461784da4a42309c26d192118468ff805a8c1f09b48f4460d84da3a221d0c3a100b51806300805a85270a4c02d420b8416016a14cc29900b50d9e1b3805a85170a2c02d42918522016a147c28f00b503b6076805a851b0a3402d4285850a016a144c28900b50a1e143805a84cf099c02d40e781ce016a101c20300b5083e136820e858309b416042c384da0b0a304c26d0c21181e1368612854b0a9402d45ff8c0e016a102c20500b50836106805a853b0a7402d458584da183215cc2b900b5038e071805a81d303a402d426584ca016a10bc66f0cd247fc0bf82170c8e12b42c242dd85ba016a2e6cadb00b5) (ReplayFast.packedGroup 6 0x244c3328f6f11fd07666e986d6839f11fc47841bfa316244a0d1c3a30d9505fe33784df0d29056e28c85dc827f08a4688412b9b7636641148c1c824709d46a2410384a6056a078cb6d176a09ec5d140d79f8e111206ac80300161f4a050c0a101b6035447b824111ca239c1ab83770b0d0356472800b072e23b2050c8ed00162392048c00b06f614fc47281e30d1a3fbc99588f08087139c193866f034605f49db93370eb2039411b80430e82018c0814077848e0b02038c13f0c0500fe005867f26562892019c50f0a1a00cc746835480671f6c019824304820a44024820f0ab6143c2868297069900ce121850f0a1a090416b82d9006614441a6403389fe143c23780291d221434285843901aa0282014c0291782090c01940298052143c2868077048200fc156834c807f00a4120803f0d5611bc875859d0962129c22e8d9d07ea116c03882e30d26035c048802a80e301dc01980290c1a036c2598e7100e100ce014860d01b611bc01990ea81af11cc237866117d502463588be680ef12c4259830504662f02038c1e7172500fe120802907e600fc16c846f0052167423984b1094e01c434a866080e311bc01490eb08561434550403f8052367401480510b3a00fc14a846f21d601c4306832f049211746b380f108b6079a038c029007e11bc875850d0b9a0fd401480510b3a0a5423790eb0966129c6b3845d08b601c416b807703c6069203bc1e7170a2d745b48b95037e27fc486807712f501c61218bc0807f00a425884b3007e01c43068091005200fc038860d043a0f6c2378bbf17662ec45dd862f07860a645d784710b3e17245dc86790af2170c757863c80e3143c28680d703b22eea01fc029096212cc01f860d00e20246119830480e300a430685ed00a207c423a84b10ed202445b680b902fe009a01fc50d0a1e02845e0403388ba0b1a014c50f0a1a00fc120803305c601c406d8123025600a45db8ff503d610640e78b6c83d72c6c0efc00b1465073e145834c825714342878033048201c417184ff03b21b32014c12300e200a45d7828d1775048e038824101af143c28680a1850a0d32038c03305c60b5c25784a71782048c1ff886b1782129c257803305ae0b8c09183ff048a12c43498241007e0284038828104f22f245e78bc517962ebc20c86791d1a2b041138bac80e32f040388241179a035c0ef8e8d175d048e2c8835c81af00cc16b87da814300cc1208bc100e20b5c25884b316de077c5d78e8d060902465da8281177501c6019804d048200fc0f884af094e02440508769080a02e4095813d00e20ffc11c860e814300fc25784a708220ffc09e93d2812300cc25784a701f60244123886b07fd024601984af094e02441ff8d551aad02460f88d63177900ce120850f0a1a035c0918091048200fc0198b6d05320a045d79183177500ce0918091014200cc25384af07fe166c01f8247039e20540a58b6905020c5c5cd41cf894e12bc01983ff048e048c048803f039e0b0a0efc27704ea2dca0e7c01d02962e6c1408b688247024405082d9096600cc7388241007e2ed41ce814b172902461208bd10482143c286809101af035c1a6409181420b6425980331ce200fc0ed8285051a2ecc5c38bb717762db46a88419037e25c2019c2410a1e143401981d9014200cc435859b007e19445de40338142166c12080330c9e2ed45dd87690502035c5b6403381420b642cd8241007e0f6c06d8203012200a45d7828501ae2ecc5c38bb717622eec5b681bf0066106431d89f514261dac185870902c100a612080288123036c5da829115ee2ebc0488145058d028605081db01af00fc86240a187b60b8401f846f01ae0cb425384af039e0ffc2c8824101422f6c5bb8bcf08320c5c5f240a181ae11bc1208123094e12bc0e783ff048e00fc1ed81df03d6035405041eb848e164493b8293062e1aac3098b8903d62f220efc24716ce2dc40ef927705261aac30981eb8cea00ea0efc46f09fe048c28686cd16e60ac4520800b1651035e25384af039e0ffc2c8803f07b607b40f5803f094e12bc0e783ff0b22077c123824101ae0c5c06a80db01430a1405041ed83be090406b8b77062e03540f68bd8862f48141498275175d073e1ed81cf10d60b865df8b87176e15fc3b2874723a62ec20ecc28d0699073e120803f0a1a11bc27f86cd01aa036c0e7800b03b20b841588b29163607ac28684ff04821b34237800b1652077c068814912910ac623782b10d62035c19642e196e62f340df8b8a839f00fc120850d09fe1b3423781cf065a29045f382b1856210645ed86b117910ac65b786b116ed07b65ed8b770c760cfc0ef8285175d035628684ff0d9a035415880d717b207b41408b76856311bc1968a410bc617e41a98bcc81ab143427f86cd08de07640f6812301aa0cb20f6c0d717b20a040f5cb6708f62dc206ac46f00160354594835716dd07665c68b77037e2f3a050cbaf0142052c16340a187b602465b48b9b172e2e545c280b1037e07b201fc1d908b6113c22e850b095e12c427f84a70482024421c8597007e0ffc4358741053208dc5d784710c3a16c201fc2410142091c40a82cf007e2ebc13a8b788143165c14c8baf08e2179c2e486a0812309040ec845d0866024430782470aee1da2048c43300920ac412081d908ba07c423a84af094e))))) (q (q (q (ReplayFast.packedGroup 6 0x9e429986a5075a17b45fd427984f211644fb89ff0d360a6496789f48533117c13cc279003a27c4148c8fb13ee12ac4ed427984f211444fa427993fe17cc313801d13fe27c4131c8b70f8107ee615838083cb12243474139803a04e20e8c01d0236079206dc01d058103661b9838301821d7c2758ad480b3052c06c4001803a00040f18f1b00b200740008f1b12aa0dd44af800b13fe216c99589f880b30dd404c85510cca132c191820305ce4b5c14840018d7a355c00e8375000225542a8895f0cca132c16385db040618d469183590cf61d4c2da81fa8063016401840b382222fa42cd8751052a09dc2f385390d7e2f04351401d8dda007413183930166036c088801d04c60e4c05980db063e42ac0e8426384f2007405980db04c60ca4161427983a202cc06d90ab0559030e13c80c307310746059801d01b60d740e8401d803a02cc06d82990166036c172801d059d09e61bc8070803b02cc06d801d066e09e4173401d803a14e4059807117d2036c19e8379824e030c1cb4337866e0cf68558378863f0c9418f8e04866f02cc18880da85cb02e439582e4859f036c05980e0831f1a3c34a866d091102ce0c7833d066e157c16780db01660a5219bc33701b50cf62af80db053615dc15180db0abe0b0a19bc415071a1d420c7c3370abe063c1e286bc866f157c06d873b0ab60cdc261833d07121052261c0db0abe0a6c67e43c581b631bc14082751b1a34846a24241878a0a0471741878482061a04ac241012909be120826e83ff09040ff40f1848203c2259c2411e4101be120806e8087090402142638482098a258c2410eb512561208af2891709043ae447b84822a8200dc241003507be12081ee80bb090402e447384821812136c24104d905be120816e88e309042d7446d8482160a0e0c241038111ae12086e885bf090416f44458482159a220c2410dc910be1208c7888370904370437f84820dfa05ac24101691046120864c854b0904152440984824a6a202c2411db10fe61208db4853b090414e43ab84820eaa1ecc24119b50f161208e1a877f09046b543ad84821b2a1d2c2411be50e8e1208e1e873f0904712439d8482337a0e9c24103a50e6e1208d18804b0904012439984822f4a1cbc24117a10d261208348872b09046304391848234b21c5c24118110e061208c2486f7090466e4361848237721a2c2411c410b461208ce0852f090414b8fec821719e46f44071848201c408583b480e3090403882d107160d12168c0710a720d847d183b504820b941a2838d05a10d761c98241021501c61208071076a10cc64e4071848200940e983b500e209041ae436184821bac1da435d878a0ed2015c24100550c461208c9c859b0b3450d831112d90b3600582cc86a31b0c0058aa5155e0e945544031845200c2051c0a31159088e2be82231d790b4e1fc9193230a4eec2ec42bd84822d02061c241193a1c4406186490a721a9415e827b16f60b4a1a6cca104ea378219fcde304ea329219ac0330b2e0e5413b432b848230ca192c2411bed02460488908864309042d58d3b1036074a18bc00b14490c4e3508284860b0f6c24542e180161a341708903060a191418983270cde0c5c1a888f0862f395c7a08f5f00e605642d98f228627002c784890d0d1a0b8448185290be61a6c31a8f62860b002c784890d0d1a0b8448185f30d361154482895b17410b860058f09121a1a6c228845b120a106c32242d184820b8c60c824105c62bf2158c2411ad90a8e12082a284fb090436341158482045413e828116d50ab612087808533090437540e18482038214bc2971bca0a04642429784ea1e4a14ac24107010a4615c825e800b052c002407780ee0a4a145c53b08c20f6204ac5610ada182c04a417f864a05fa13cc59304ed00be01785330edd09de2f38584846f118422f83be844b18cc1cf41ed848e4f8a0d3c3392736069a0c3c5fd030e194c28441eb947e002c59341bf8482327a045c08b123d068e58c800b14610546005815082d72ab400589fa80df1b642b4857a80db01bc0368642812b07c40fa802480b70254478805b03c605ac7f781ea82d7025411288f0812b016c4a281c71225016e489816b12921a6c11b88f100b6251c0f6873c80b708dc47888ff122605ac4a481bf034624f426181b10482203426f831d0cde1c6404a804301ca4d547e58159173e18d4783835700b617520dfc23711e205ac48988ff129214b40d880a1037e131c0ae9080846f08dc112d1ad04ed05ae0b5822511e105ae80e81eb034611dc2a9816a844b20340778236837f07ac489831d05d20b9c026837708ee06fc4a4869b0cde028440688ff22f205c41d68225068e150c23a83131126250213bc09303d506fe0f581bf014108960f580a1044a25240dfd01d037e2512112c0a10bb6244c1bb82d111fd068e0d188ff122606c4112901d036e2524478869b0a5a116c23686dd127d089647f89130362177c4a341a388aa25020b5c947127a16ec0f5831b0a6609040b5865b0cce110430f82e701f60ba20b5c53b03d613840be831b02d61a942998241101a02541e085d11c5a068c217416b8ce6089418285a90b562f7a04ac31b02fa13840b5809508fa0b943a080f4846f07ac42d852f03d6138448989490d3605b46cb90f101ea12940f6c451076225020f5c9470142) (ReplayFast.packedGroup 6 0xa623780291d21040604d801281a3080c18c82ee81471d4414a8d21022101ae198818e805f0344005810903460614017897900d6242c4f5837101fa0adc22a8079002501ae0c2810908b2068a017c1850212068c22c81cb02020c8c068800b121600bc77b802f0212068c2258e08805f0344005890b043e00bc035801d0212068c0c28455002611440b5847f02ee07aa017c1850212068c228816b003a034400580fd1706061427081090346028c231817d042a33ac3e08619089241fc2f0802f148d087e06880fd06e2338c06883710212068c2258e2a813f027c00941cb81160344005890b030a04240d189eb06e21154009833b0df90616068800b13d600740c281cb043e1cc20e5c01d030a071c0f5885b01a2002c8c589788367080c04541098202035e1d884f901ad0406068800b13d5034600e8a75003a03440d18a1b0362035e08483b10a82155c27a8729093e035a068c01d01a2251c22c801d14ea04040e38184820300740f5801d01a2251c08089b508b2061450d8a75157a216c5974101803a03444a38a7514360ddc82084590309034600e810114ea286c0d881850a420344371801281a306cc068844f02d5034600e8a1b020229d40d881850a4203f40e580d1226506ce00e81a3020229d406581848203007450d81b303460404773816b08b6004c7e8878f0e5a12fc53a41b3803a286c53a845114fe05aa0d7c45b0025068e00e8a3900162c820c2c01d04e505ae00e81a281f303e40a5915681f3355c0a18c6e81cb1a941d640c780f216ec31487cb0f8a3b6c3bc87a121321b7c063852f0309033e150829d0b2e182a04ecf6d06410106198808a807f18d41b34013803a0274005803f12de19fc009918b02d5004e00e809d001600fc4b7801301f23c24067835a807f004c42d80f91342007404e800b007e288a009c257013a002c134801302d6024c3aa8a228027004c07c847e8027007413484df013a002c12b80f9002625bc7a083270cde05f487085a1008219fc3f287fd0e862f540d980e503720844157932304c224041aa850d0515004e00e867f013a095c1ba817507f6004c0d74269803a095c07c809d06b6063433f4257813a002c514421783ce0c741a1874b088a08620f3c2171e6106be04e83730d362adc41580c106a61fe41858e6b035e06dc53c816911e106de26385250b8906be04e8a4d124205a60ba810c82bb39ac2e2410d9f3e20aa00dc6530d22006a07cc01d02ba043404e800b01f225bc067835b02d20d4c80e8a2882d3007404e800b0cfe03e44b7815d03ba004e00e809d0016033c1ad84df108619bc80e831d14521c646a39359061606bc04585db04060ae4323825700260eaa07cc15d03ae0074322867f003a027492e87c101fa0dd40058aed01f205a41ad86651f3212ec0d78261083628a483f8451143d05a604e800b203a28a40729203042227ba0aec01d013a002c0f3835b03c200fc35c8a22821b007404e90570cfd033e9bf809d803a04344d580cf0c8a09e433f809d16224ee42b9835a813b007434d8a110cfe06c40b480cf0c8a09e408689ab08be2c1c2b98b0f0d722c2c04e81b6821b0074535801d1422057458380cf0c8a09e408681b788b203e20aec01d019e191422f8278819f0074535801d04f205740678b0b036e0a641ad415d803a033c585827902360df2067c01d01fa28440d88527052226ac0ba84c7211a057439287271df639ac7c08189207a1bc4067830905ba09a2148c01d142206c49d8872d10020a443f28b108523007414c8b0f0522198c77942998cca0a4600e8a5f142109e600e816b0cfe28b450841e782d6132c7ff854882d7007418b8b0c81ff007430140f9803a1db2077c01d03cd02ee185808a815348d400e80a903c6087c398924b1fde03e2054c657081d022e045801d02d602a400583730bae03bc47d925d10d2124407e87a713ea27f437b8e49231e02ec4ff40ef803a175c04580a9001605ac23187a71c8e463c1a740bb93e63d9c4fc40a9803a02a44c889f10116292c0b580bb003a0ddc22184f50a4205f433784630f4e39242a28aab092e126426484f3154a3adc55440bb803a022c525816b155e0b244f840a9803a022c52589f1211e05aa045c08b003a03bc05d8183015203fc005891f04d20b1c61640bb8176022e22a845b003a03fc0058aa901de022c48f82c70c3a04046478aeb19a902ee00e80ff001603bc48f899101762a9c53f8a4a8177007407f800b08a22aa405d8aaf01de247c5258aed0cde12d4193836f254502ee00e80ff001619d405d8aa708a20d4205dc01d0cea176407f800b154a133c977852b01762ac42f98749262a2aac29780848177007407f800b01de247c0688ca508262a9405d8aab08121c4a05dc53309c203bc29d80ba81df007407f800b04f214cc0778ad9132103be00e80ff0016117c55382790cbe0a4455780ef08c211645558aa51d2e2aa2148c01d01fe002c9788a4a84f3117c00e80ff00162ac4553801d01fe002c2308459154a06f455440ff803a03fc4fa89f108a2117c14840ff803a09e414c845513e60ab408d84130cbe0b044fe80ef13f210241d480fe858300744f9831513e10ab614c845911f50a6600e82790a6627c44fb829911f62b64230896913e61b3c3c78fc70e5a1ff42eb837520b613e436a429993ee)) (q (ReplayFast.packedGroup 6 0xfe40889205062100ee07c807f04f6032401d8111062230748cf8cc9023a00740a58c80807703e403f82750d82032429c86ab03da04248c186bb0ea237a427b85d3048e19d41ed80fb0076340a0f6d1830699042607c80c90a7204240c2d1830ea104262cb80f900fe1b040648539240a0424161810b8296042a084c243021103e629c80f927a6324c07c80fe821307b4084802e817701f4045409b8136002c134827906b60a5c04d800b04d209e41ad80bb222e3eba05dc09b001609a413c835b211e095c0be81850cde06c424c84c10aae02ec13942e19dce0072134c2e106ce116400e82e106ce026c005835b14fe1144134427f82b2010a0c2c185003a026c017866514be0d6a0c2c09b0016061413c802f06b6199400585731ede095a0c2c02f01361484987835a81773adc1b3409b81360c0405d801d030a291413f8453146509fe1908e46830b02ec06cc459003902ee06c8a45030a0dcc1a3818506e609fc3ab86f907060c2405d817d12f60d6c1e480a0817709fc3e0879101750d1e01782f5a23a028205dc4df08a228cc17a8a410c5216cc82786350175036606c8013231e0c863d3827f88c60d6a06cc44f04fe25ec0c280d9061e0c2c0178ad7011509fe51984e51c8e1ecc3818761030a026c1ad90ed0f5e01cc18490e0822f075c00e409b84fe045c00e81d7148a0d6c04d8297893a004a08bc11704fe0d6c337832724ba1f0457091a4822f0614017809b062a004a04dc27f02fa06141ad8375052e00bc3328321003a075c04d8a45022e2a7404587a514823a1c7244321830a0d6c08d8320852f06141ad8297003a0c860f184ab08aa0d9a14bc27f03ae29141ad8185235a4cac520427f86b607740f080d708b20d9a137c31b05d1097e2728012844b12242b28224846f221460b41df84be3f64045419d82b6002c4b34145863a0b9a099c5bb005d04be03f81450d7902265fc801280ff0c9407f832502860e5c03f8089025d01fe0ce832b026601fc137811d003a0c940a586fa826704bc192919f033a01fc07f81330df50676192819d03b7046c07f419d864a067400e412f80fe0c9409780fe833b052c1ca407f837e0c9419581df033a01dc03f8325046e0e5c09b81da846f165c00980ff026e1174328839c833b0cac0ef8597033a0c9408e801d04fe0a5c0a5823700261174328839105520d8211bc325003a01fc11b429783be01dc192427f83be0c94690838b0669077e015832503be004c23080fe83bf077c19280ff00fe0c9411bc14b068d077e14b83250b22091c414839e833b0c9411980da81130c94015845f0c124a647ba407f872e0c940a1807f011209f403f83f70bee17d40ce408980fe0fdc2fa85f7011206761ac81de81130224028865d06f61fda097c14b04fd022603f85990056194c01781d30112118411b84ef025d022621785bb064101fe1d8859508564dbc1d583a90732022403f804f076e3b1c00984ef005e16ec0ce407f872e10ac1bd807e87630eac2ca842b0c2e1aec250846a875710ac30443a98b2a0c942159204873316541cc842b07750e661bd839781fe0c92044c43707c6182435d855d0c2e0dec044438f87fe004a148c291001628da190c4610025077e0ef8320871714cc015437b88c200aa1acc45f00550d1e1c582b107be0efa10bc2d90e3d076e1bd83df07b105360a6848f0039073e1998690832732f408e8c6281e30a745e180f1024d057634c85ca81830a94941829c81771154291801281233cf4722405b879e004a00ec05b003a415c1ac401d80162014048853b003a0d640ee837509c205f405d890d0d360d4c5ea831b08fa118c1a38791120a03040458955005e19bc38c866b02a3085c0ed40c1812215ac2ed815902da18d4478838f014102ee00e81dd06b2002c04886a5203a00bc42d866511e2131423180d70fae1f0448280a90c4a00fe33d85ed007d02a62dd80a188aa004a00ec00b012200744868f09005e0d6418a80d725f5007604886ab06a6007405080a9039d0076048801d02a20d62054c69b01520dcc05d80c08153131c292882b02ba1fe2048c05b001624241cb890d012243943d487b31cd61d8434e808b06b202a40c988f106a606da1cbc6a5246623c402d800b12124cac1ac43938bea105a1c6c4dd002508e611c938305490a6614c800b13c90e260b683d087030cc4017426192e2002c13042e181ae0d6a00ec01d05c10b3600e82cc80ef007403b405b803a016a06ac01d01a90a7e00e829e8427007410941cd803a07321bec01d0db50de600e85a0838700740e14367803a1cba1aec01d1c850d6e00e84fa86b300743464355803a1e5a1a8c01d0ec50d3e00e86a6867b00743a7433b803a205a19bc01d0e190ca600e88808643007421041e3803a078a18bc01d10b90b9600e88a8858f007416341e1803a07820eec01d03b90b3e00e881e8593007458942c1803a2c5a15bc01d14290abe00e8b1c855b00744d74299803a29ba148c01d163d0a2e00e8b2484f300745964273803a2ca2134c01d1635098600e89ac84af00744db421f803a26ca0f5c01d1431072e00e8a12834700744b64185803a28720bbc01d13bd05ae00e8a7282b700744c0415583920964045413f9a5e08bc09f4091803a016c0058090824705547e2410b824631ba084c5dd08e209d40ad810b067d) (q (ReplayFast.packedGroup 6 0xc4005805302d601dc0ce8f9b0f4e3c943d49235087e41e40d6836f14c1013603f8053009a024c21f407f813600c4005805302d619dc017404d813600c4005805302d601dc0ce8f9b0f563e043d48e6b099a0c5c069829908ee188431a83290cde0c740a282e922ee45e4026802701ba150c23a8f3111260dbc0098ca71e6e01fc25181b701761bc203bc00b0062014c0b58077087e13042908e490f5239ac042802f0636010c0f982e310990216018805300ee10fc005816b1c921e9c792831b02fa1994042809b000a497c1b140858cea1aac8fa895f02b20dbc0664077863605f401884db15d205b408f81e280a70ddc4e0800b006228b40618077235a0a2c293805301361f9442687f90c6a39ac13f848080a701dc1bb8a2d036200c400580050ca6014c00e81c527960574160405380ee030c3298f5f0b66002c0188a2d235a0a2c0be805308a6115c16080130676118c3b8879107d2233487d407786ee28b40618053006200bc33284630dae297c3eb87c10ffe00747808077112a126c33d8635010a026c13e85ed03b1021603b800b0e460214145853508ae0cf408240479c92391c02340c38062030c017835d003a1244061802f001600c410f817506ba007407e908d0e4e3e0480d808b0e5a20043928e6b09a60ddc0da9079013613ac00292350b8a0822061c0310016030c10f8175018e3e1c04d40c78062002c0618377043e05d444a872d10021c9c7c082e50cde07840d880050dae126418e81070ca60aec0a285db05d203cc105808b02b2465406e8e59031645dc8e791bd0461030e18e866f006207840618005020e194c35282bb0cce051434885db05d203cc105919501ba45dc8de821b0916158c1898d5281872af404d405381a600c451682908063030c80e802f0062199406a80c300620ddc80e802f0cca1b5c3ff8f010ffa1f1c3fd87a10ff239ac7b780c70a66001400584530ae60984167889500a614ac24d82090b8a022c2de8f2c818f030c069901d005e00c4005861d0cca031c7b785730559035652f801c818f03542b740318186034c14c800b062e031c00e803102b611542288013053e014c373843e806340740178665000a0aec2a980d30532002c18b853302fa138418d8bd508fa0d8c42d86670432009c1b7843f08361b5c88e8527098a143c3fc8013042a39ac730803105c607ca063c0d308b20a62029c6a50a66001429d89930cba487c23980531039030e0618459018d042e1b781e6818f030c069800b018e0ab40be84e108be0c6c0eb939505923f7431f808b00260abc2df874c818f026c0698d0f0531030e0858127003a030c228800b06a2056c04d80c70d36189c18e87c123560452061c09b0636045434d836f0daa1ff43e3907f0185049e00e86710135045620a900d05fe110495593210899042e04d801d01a619c414c40c78136002c01780c70141042600283b4820b4aec00940fb889e004a069c0d301f6078c07d82d5003903ee21d861d070e3642077c5cf0025034e06980ef01f6026c017923b180203fe0098461003903ee07780d3005e100c01f801308c20b8201fc665078e16ec267877721b63f843d08699007d03be06980ef08c2004c0de80f9a03a026a077c01d1dce034a036c06d0435034e06980ef01e3117c00e40ef81a6116c0098ef5191a00bc2d985bf02fe022a069c0d7053d026604c801c8187114414f40b395b2007203fc35700fd01de2dd807188ae004a018c00509420e8408240058062039400280710f0d0016059800500ed02ce03880c30aee030c01880b323060392059c005006202ca061c0050ea201c40028787054501c603880050ea2030c002807101a600c48c180b381663e2a038c14100e1030e00282bd01a501de01880f101a501c60028d5680b3064c605403b88564ae2019cc3707be38ba002c0ff0066030c0024033807600cc22e80fe8077004c061803300e221ac03f803b00ee01640c3802f0b760d2c19f405980ee016400980c3006601c4045829b0b7e125203bc0c300ee00ca02cc14b01fd00ce0778033040e036a019c0ef0b2e00cc01886170d76128407c80fb00b211ac0778597041e090c12380310c2e1aec250886b08c204247bc82e309720772084c031205d01661078243003600bc12380c300b2004c232814b0b76125207dc05908ce03bc01880330c2e1aec2cb84a101f221ac03f80c3021503e60248be90da503be061834b0621030e06180310d4a42ac1d640c38062034c19a80310d4a034c084807f0bce030c5f486a316ea09ec5d340c380621dd42f491b50d4a1a8c07f80330186045409740c3a36a00c435285e90d4600cc02c80210eea030c9024059806214f407f80590d4a050c229814900fe03bc2f486a30066045494c8f7881df03fc09b80590d4a192429e8031089a12bc09383ac80b303fc0a180ff01b603bc123805881df0c4407f814908ae004c0a584531d2608da070c6d10591034e01880e480ef01dc038403b83e207d4038403181f2032401d80e1007603e429985370a7243ac07d818500fe0a040f6814b003a0b0c07780d3048e08cc0c18e331b9a09040188c3683db03e407d818500fe0a0401d8d8c830b052412282c281f703e401d80c9052900ee07c80c90a7203ec01d81ed10d606120f6c1110213052407f40fb81f2032429b853921d6) (ReplayFast.packedGroup 6 0x1f143f6862b0b721abc60381ca81a3034c02780d081a702e400180810ab616542cc80d303a609940b083d7030d058600180810b2a034c028809b0b3215d483680b900aa05fc09b808b0b7e055c3588d8682af328c6dc828b19c9043e2df85bb01e70e0404540d3810216642ca906d017201440a185610ab6156404d80d324fe079409940d3813649fc2dd8381030d02e6001826d00c616542c782a5004a012c05c863101b2015409e815520c2354a031c08100960302028c09b00060e9c02880f101b2018c0408115009614bc26a837f02fe022c2df80a70be60bcc96940a78b7e0384835829e80c7000c2ca858f00c605fc04580210b7e0e8a031c2a5004a0e9409e906102a901560a0814b054a16540604051814e034c02a82ab00a20cac0318081001a003c02581bf023a449c16840638ab2156c30c839e80a315342a59185094a093c2cc847100a1015600180a701e646140228dcf010214bc2cc871b02360154031839b05621d9c1c840f38136029c06981ef01e60fdc2f9826109c20a9a079c59501020034007804b224e0702069c08b0b7e01ec1959185096d029e228861d073d00d601a8093a24a037a047c1cb180209a2028c68f005d000e00190eb00a2466c0e240518006014404990ea80cb072c185826080a3000c875820300ca022c017820700a242dc2978217091a16f470b40518406022c103800301e6026c032805103a20a4c6b48d8d0d7a0b640f34051a1d61674028808101062a7a032c0030b3a01440408065011d02960f08d56811f080c04582071ad203fc0f04065800643ac07982d905ae3e4c0f0809b1aae0a4c0f9405d80ea00aa014c3e5092e0fa2001c2030006061c0324003814a07c40288bd500522fa400180d3004e05ec10180a70b3a023c032808b085a055c133805d021e06d42b2802f0c8240c202ec08b03e2066402e82d30e29034e0dc80e704ca109c15040a78b3a014404781f1004e05ec069805d0216029c57440d3834a0b5c0d540a581a6029403280030406043c0d781d0821f022c028859d021601ec2df8c2708560414614841f0cae07ec04d40d380ca080c0c340a580ca080c0c580d480cb000c1018be900a2167401481f1011610ac00e8429084603c4032810b0b7e145c20f84ad013602940f080d30cae05bc03e82430a3e1a0a069c1051b11029e16c82d71ed50296028859d011e05ec38d816d05b206a2032c14700c305246ab40038006034c2ce81f107aa1a9435482030856025c00981af01aa00ac030806500eb022c04d802f0b7a49fa032c5150a0607c41b2810e80c307c416c818f1f69000e03082030b3a014408581f107aa000c2d281052776195c16b8ee28007080c04585bf03e20f54101808b082630d4707807b00ea01f40758ca500061bcc38381611a160b5c171816d1c2e0ebc1034061840614542ce80510216022c01481f107aa16fc5f4806515ee09941a180a700c20fb40ee8df880cb080c2ce8051021607c41ea8be900520a340c580a509b619cc032428d81d605240abc42b0541029e053802707ba055a094c0b9025100c601891c6851700c48ec428180623f4a13fc03106d109ee0188720838700c40e1427980621a1213bc03106a909d60188d3482c300c40b0427380623a0a138c0311cbd0596018816481bf00c406f40038062000a134c031056d095e0188a34848f00c451e4243806225da120c0310bc5068e01881a282ef00c40bb4085849e021211cc1870549023e12f84db021502160cf818a80bb021402e401b8666006a02ec08f004d007e00f80110c6201720dac17b036908ce0d6838e84630f7c633415d8b2e057414642218856020210fc5a304550866129818683d700c40f5421586ae0d4c0f541ed8d7a162c2c681ec841f00c413841cb8062072a104c0b90c61081e01882cc83e71af40f6cd8d03cf1ac46c941e385e210520eec03106f1076617c82f105ee141c20285470a1e0d220ebcedb0ef20f9a0e2c4db071106f62cc810a836b01fc25e41b180ee03bc12a411b82364f42052c11b014906b608d882c823f046c08f41938236119a089c11b0225062e08d8d648313046c0f1418782360b1a066c11b03b90076066801c80e301c400e410182020072075c0eb00390616229801c826b04d400e4141828200720a5c14b003904de09b801c8287050c00e4131826200720a3c147003905260a4801c827b04f400e417f85720072071c0e3003903a6074801c827f01cc09f40a3800a028a0bac717037d05ae11c91ce82bb001413b406f800a01ba0adc12708f504be00286088257001415d4127800a15a2052c3db0149047e1ed8468822b0f6c1dd410b87b60f02083c3db077904161ed85d880270fcc00940d587ea004a069c3b30025033622e8012818f0fac00940c387de004a05dc3fd0025025e1f88012811f023c0094085812e004a041c4d7002501fe1e9801280ef138c009400b855a002c4b94053800a0daa026c12b044208bc0414031809a48d40188053009a1a94042829f00fe13e4005816b00ee06747cd87a91cd63bec0698299087e17bc0c4833708ae0d3a042c04d000a00c4005805302d601dc0ce8f9b0f5239ac2b48f9d083e18d4657843e80ff013400280310016014c0b58077033a3e6c3d38f25062e021403f865305ce1b54105810a810b0c7403fc02f009a)))) (q (q (ReplayFast.packedGroup 6 0x8400b85bf0365005e00b814b1c050086078801d002e051c0a581df030a05041528127021e17b401040298282052c0514017830a005c2f685b301e200740938021813618ac3e58f5b23220a448358212802f005c00680eb0b66061400e80f10af600a40a4817f0116056c015809b0076008410f403b9c7218a435987c10d063c9441581ea8053005c0758185054246cc70440178b66061400e80f1000a026c2fa862b0f821f2c3c28f5b23220a4410a83c7087a13a43164015805e16f41a2401383964e34134400d802a0034050861d002a025c00180d50026003400b80290076013c77c80ff030e087405081af0095013e06680fe80970e7c04d8e39187636fc71a85f30be222cc3578261039603843bd937f0e6e0f3411a403b802a003407f8017019a17b40148015001a03fc05080d52372019a014c015001a03fc0d78097000601ac01485950a76030402583c30c6202dc29781f68053005400680ff002e025c012c0cd1df1005e00a800d01fe14ec00980c701aa025c00180170116061c0e480291fb1005e006801501fe02840d78013018e035404b8017065e00bc8dc827f02fa06a4027869708e24f3401d8ea70966008404d82b31c79005e29d861d237209fc5bf902a801b005400b80250116003406a809703120a9a006c1dd002a035400980250116000c028825b002e42dc006806b00aa35d404e8059050e105202ac017216e01548da8b9c80ab005406a8013004a022c001805104b6031c04b82fb05fa12f423a846f1ab615aa028c0250632022a016c4b102ea0474181400d802a17b400b80d500a20f0c01d800d001e00b403492e280a3165400a80510856031c02e80810c16005c02a885b216d02062f0840c80ab017400a801700aa03542f6806680d30624033c71d182e0474662405d802a03540098051002e01540c380030856111c02e825b0c960cbc85b8d9080c706246c8405d830e14f42ca8003047601a4031805d017a00b2031c485090e0bba02ec46f1a9d015600a846f00a2004c06380d5012e000c29e81550a8e077a028c0170856064a012c01500260354001804d0006005404b80d5018e004c01240298a8e2ee45d1822f16bd009611685fb0a8e2f843c18b62802f00a400a80d50026005c001802501160116697813f17fd00a601280150026031c06a809700060764116808a804b005406a8003002605fc8484017800605040a58015026a01c400980d5053a05548308e35187636fc67580d3195500560018015002e05040a582a504da165408a923500a9005e00a80510311005600b8003002a00940688080804b00540ab8067002e0144001842904da009401780e50386026a012c157005e16ec26783a7008a09f4012809b00e6454435b8028808b133c1d386350172434404d87ab22a10056033802f002e014400183a7008a0054215826d0772009431a85c1021200bc2dd90d10f56133c04d802b22a21acc73f8246804b00bc2dd827d013600ac93f810504a20bba00ac0450096019c0288003035a0054152817f020a009413e805c804b00bc2dd84cf074e18d42cc85c121a204543d5865d01364544135401580a2473429e804500960054001859505120454031814d08de1a9429b80c50a2e197416f401580ce00bc2678015002e000c1d380250096074c2f685c10b7618d431587cb0f8a1de43d083e105de127c1848fa6804b055c01281d3028610b43184067802e000c033800d00960114056842b04da15ac04581870b7e04dc17680a7198202fc0578c66814f05ac05340ad80ce0114025800d002e014400181ad020e05fc04585bf015a37b408a8559043634ba056c003002e02b2083c2a50b2a018c763811481a3166417640ad8cae0bb2033c003002e03441764015802e000c00a800f015a055c03380e3054a05fc0a4808b0b7e02fc2c7816b020a41b408581630d121faa05fcc671a3a09d46c14067801e055c00a801700a2000c03581ad085a074c05f8187020e0864033410780ce046c0d38085a26200ba033ccc5182e047463740178006013c0ab8067002e041c2168084820f019c00b804f02ae014400181ad01c6021613281d280cf013c2148487020d005e0288017035a013c00b80810ab2041c241906d060a055c3628051000611bc8e6853d00ce11bc04d82a5027a077c0aa8085066200bc0b0802a810b01b402e406782fe0524045805d0b7e01b46974017860a013c0ab86c501360144001842d084609b400b817f0292022c2df8305005649fc2c7822b0b52412a00bc11f0a7a074c0c38085005a019c00b805f02da0d040ee8d7682db129c23782eb02e1021636281870136184404282510662070401781618b7649fa035c00304da01aa0abc5950441034e0578278814f1a240b1405180a20e9c05385ed0b2a049c0408115009e3b1c7c9802f0c6a170205cc59902120202053c79500a101ae152802500960822028c0b9014e03c40c380510136029c215842d08a2000c0e98b330d6207d4069802f00d6163c2e38267044901ae26f81f504ce01aa069c3a70b7646343e2862881a3195c0de40a78172026c00183a701a6012c02780d101b205fc09b808b0b7e029c2f9862b0f861df479385b90c6a3e4c08a8ded0aea16540ab40d18172061c069805101a2166408a8635009e026c1d3899d005e16ec8c687fb0efe) (ReplayFast.packedGroup 6 0xa2400c800d015e007c0038cd1026a353200fc15d00d20a242d9822f0b7e07245fa8071234d001e05780070b6601a41448019001a007c1ef8029026a300a00fc06902ba0a240388fc317ea022c8d38258803715f401840198afa01a41458069051204c40a38cb8802718d402940018002004c05080188027004c000801f0136006c18a802e803f0094008c06b0022007c00980430d364c9c9e5810d278e39ac2768173093601cc2e287a50075007e0c3801f0002004c270853b0046010c337832702fa2f54335847d0e320542011c08b005e0c3401140138026011c04d4081a03a00ba009c013006e0096131907e8027011c04d80130b66009404085290be61a6c00084df02be1ad431a8254810305a40354047804a40740004025808e000401780130b760e340124047813600bc066818d0595004e31487c11e4a004c415809a8027000480e8013005e19940178fab0d01004e0238001203a00bc009900a808f00dc04d85f304c618aa011c047019a008a023c0470002008c0d0819b01e9011e0c38dea80030624046800104be008c04f82a680270dc40ce40018046004c046808500b6010c0068d57008e00bc1b9800109e20c3c0ce40479b0219d403b80ef0102362411e82451a66348c111913d0401010e002801d013500d6042800d00b60222011c1871aad004e109818901fa021401a8cc48023004404d801300c600dc03584ab005a008c00d802e80470dd417a40138136004401b885b008e1e9c7928013156600ba009c85b008e1eb43e3803b008605643e4863515c23d7a008c0230026026c0468077063a194c82781b101760044045401381f2008a007c00f0025023e007808e80cb003c032408d801e06b2042c00f0325007e007801e8103003c119407f801e030203dc00f019d01be007809480d7003c14f4069801e04ba033c00f04d5018e007837c80bf003c9d2405d801e3b5a02cc00f2501015600784a480a3003c934404f801e49ca025c00f232d0126007860a8077003c1964037801e0982016c00f01c100ae00781ca80474dfc017401d801e04bc1c940179c160c943588e0480230c2c0ea400f80561f3407d800f003a022c00b807b004600ac0088c2c805700740c38016803b0074011c451002e00668dc8018803b01240848023001e007401b8433086203b4073802d002e43c40b3832f0ae2009c046817b031200ac04d81ab1b1a097c35880850076364a024c1090046003c00e809b043a10cc0168017082642dc35e8d8d1b021ac46c982031a4622ec0dd808508ee00ee0f68fb51d09008e0168e5d006e003c00e80ed005a005c0c48049024645dc0b882030662054c17386550076046c0118687046d00ee00b8189043a03ec01d402388ea008c00b800f08620db408f4049802e003c00e8189006e056407680e70672139c0968167004e09cc0e6926d039d00f603f838e806f00742b5402d803a0032008c1391aad003e00880172372003c008801d0bfe00b410281d30ab2206c00b845100c500b600e800f0bfe005c10682388023005c00884510031004600e800f0bfe00dc1528017001a01bc04d80110b1a0864016802a8023007400785ff006e0a9400b8187043a00f407d8010807b00740068037001e17fc1528017009242dc0c3821d0826047c203803d067212a4224844c807b00bc2dd8dbb194a339c71681f9007a013a024c00f003a003401b85ff054a005c2098187043a360402e8c6e806f0074106800e804349fc1a2400f802e003c01080fb00a1008602c800f004200d62258d9080430164007801d001a005c02a8187009600d4144805f004230fc62c82a918ae08f411f823117d9008610e8017082600dc6898cb3004208f415f4037806e16240f4820f0e6a32dc37a804880bf087400b8413197e319468d8d3d023a083c60685b704a635e201ac05900aa012c00b8187043a003c00e800d082631bc02f8cbf1af6346c0578035271d017e00b8187043a003c00e841300bb00dc6918cc5009e07a2025c01d001a0a4c142857b0322012a02cc00f002e01468dc827f1989012e00b853d00aa061c10e801d00a2003c00e800d08260a4c2128b69172e2ebc0258b9080ab003c6ab40518406074a01dc01d001a005c20991b904fe32cc45d8cbe8023007400680170826047c30e8e31117636fa007c0170312005c228800f0c3a32ac61d811d237233aa007c451035e005c039800f0bda004404585bf0c561f2c380827f024100460078127003a18042f6807308a206bc298801700760044028802f099e16ec21a862b04d2002c3e5830f03ad00ee54d8199034209fc8dc8cd705260c1a007c01700aa022c0d785bf001e1384298801d001a10e4285853b1536065c01d81871c050156007801d001a14c42058451002e0234089801984fe0062007c1af002e062c02a853108a2003a02ac24d04a60a92028c4df0aca18740818e0880331874675400f819a09fc007854f19ce137c09940118032004408d400f80be046c0078112809f02bc049404b8b12083a024c0af01bd00ee2d3822a80532fd466883df19a500865fe8cb3023a315200ec01703b6008401480490ea200a4024801d052900a618f843302210086010801d002e04a414a401d803a005c219866925c5007600e80218ea210cc151401d8d3e028a00bc017030a0c0200bc01d0052)) (q (ReplayFast.packedGroup 6 0xa003c003002207ac00381768023005c35580190022068c2708117001e03fc08c8012803300440d181dd002e14cc3558019001e09c40728f710bda2e8200cc0030cca402c0c080a904d1005e001809b002b077490180350ff9004e06c8268802300440c181e1002609a406b81768027036400881830199004600181770022026c2f987e522aa1ff2008c01103ba05dc355800f09a6199456986d706be022c3fd80ff0f4216ec7d3867b0612004a008c177231607aa001c0030055003e04d8f09005d000e007800100c6000c01b937f002200ba001c0030136045c27080ff1e12036401781190059004600180f8801f003c8c5806a801f01ac01b800f038e00ea007c00310b6026a001c06b005600742318d470f22000c01b806526fe022c01781b70bb6195c01d4003805601ac00180d7005a000408b80630013127403840039aae01ac01580030002060c00e817f011601946a3400380561aac0048003000200dc0be80611ca90026015802f031a01aa003d1171c8d000e18e8011001e2fa400182510b66001c04d8009061200bc08280170be60fdc5f38e3b0d5a18e418d8015003210540928e388033020c06182c4802b03dc2698014802f003c00185b301360c6c0178309006e134c34d801586e60f2a007c00f000616cc003809b00120c7401585f31c7614a431587cb001a3d6c0184011800e026c0048016801f001c04d8009002e001c00180db0496094418f40038632003c00380030022036c18f4011801a003a001c60d0005003e003809b0012004401585f3002a00640458249001e090401080330106124a007c019001e022a00cc00701360044004801b0032095200dc21d013600ac2f9807507ed006603b85bf0041005600a80070136004401585f307ee002400c401580120044007821d000e026c01585f30036093c0108dbd1c5e00cc942400f800e026c008802b0be6002423b800f1c75004600380090022005400f83310002026c00e817f005e18e401280270b76008a013c001003a05fc7004025813600bc31c8f7e803f0054004809b01160c74017863900710056004801105da026c00e8001000e002400a817f0037005c04d40158012001c045801500330c7403a40158022026c003800906120fdc2f9803b08de487c00a806709b23d7427e8019070a00da00cc19f032a11b40ff85ad0035004604d801d000e002418e8203005e026c04585bd0041001e18e800700d20a4c014802f040640c4045400f866209da003c01f004a17b404d8009001e001c034817f01160a2401481490296078c02240078012026c02c802500520064034828f00fe15d42ca85ed000e003e00880270e1e003a01ac7c720fd003e0088529000200c4198808b006a16fc050800e804f004429480010c461f2c7ad831d0061001e034828f000e322c6ff8da510360a2c6694019853a006400f8027000200a40a0813d046d009e00f829d00d2006400080e301d200a4012809b028204f407f802700ee020c0178639031a10fa013c06f007a009c0bc80a48033009403485ed0136002400c804b0b2a01040158529063a00bc01887a90f5a1df43e384112576100c0388268808300640258595053a03242f68009008e010c015809b0a52009403480090822100c1348041066602840e84041813609dc55a921f03a1006604d802b0a520a740648029004a01a42f680090082011c84f877d083a10441d38401080609a402d844d014232c400c838f010609da023c0470efa1f0c31192bb0b7e03ca023c02b18fe107412083a7243e0232020c02b053a032401280690bda026c00480e9008e055c020877d18fe090455a921f034607ac268813a808300ac29487a90f8600c42898040808f026c015852900e200ac03485ed04d2100c20880438efa427a014c05f0052013c2f08e08806300bc13b915f243e07aa014c05f0bc2179c034802900860a4c0c3800d1bce32ac6df8e3101621624018404380b2017c2f3802900ba162c115802500d2002403f82d700061c2c0218c93064a375c6838dfd016215fc74593528087000405582408053092c128829c804b00a4021808b004a162c125825100fd00960048e37008e0004021808b00520164034809b00120094149824f011e012419c81a30032028405a807918710126004802f0b760c8c05090b71b25011e021808b005201a4004817f008e001c03d85e11c0d011e0048e3680870024021805f0bc238f2021c009063a00e601785bd1c6d00d60008e4703d500a602780258012382a011c6ef1b5222ec6fd401f80d20032004c635061200242d9831d005e19f43ef87c70fae3c94017809b0c5617cc23c802a80130c6418e802f011616f400482d9009a0bc420a93211c69002600f82d9063a0c2416d8635011600bc2de867d0fc23d6c00484d500a2342c6dd83450046383a00fc31d05b60b6431a8309011600bc2de867d0fc23d6c00482db05b2342c6dd83451c1e007c011ce330f6a185200fc31d0b2601443c4852f00a9002601785bd1a1636ec7078039029e007c71980690b26014402484770bce05946f180090e09007e04d92ff00cd006e11d806c8033023401a4011802200aa003c06902ba0a246d58069051e001c144801917de051c62d401980d20a24003828f001a32241ef822f1f86015c622813518b5001e034801b00d2) (q (ReplayFast.packedGroup 4 0xba4105917701ba0294746848a80170024002800302fe022c2de81e1001a050c0a481371af2319c6078cc1004201f44488071050100260c18003800600240ce40038012000c00b80010a6602ca001c0170426000c42d843f004600ac0ac863504dd000e109800100e2000c14c40098012003c00882430196002a008c01110b6005a008c00500320004009808b013205fc00882810522009c014878f0b661d843a282b504220974184802c8023001400e80cb0022095c3d487b3098239ac3b0802d06120b72009c0190026445c008401380020a0414880370052089c11485bf0b7a04040178327185d002600280170002003c038800d001200c401791950032007c045849d0026091a00fc49d002e00c40179195048e118c3c887c1006618a433786350b6607f2009c5bf0a261f043e58f250ef21b5c24f80348013003c12180010011003e00a800101b2004c08b8031001d004e00b80150016007c01f8080800b001400b400f8026003a003c091000d000e0038283000500de39c8002806b141400140338a46000a018c315000d00b63d780068057232c0014029810e000a013d135000500963408006804718dc00140218832000a00fc4030005007628e800280370c3c003401986e2001a00ac00101fd004e00a80028003000400340119c8e) (ReplayFast.packedGroup 2 0x2005400240018002000c00385bb0cca00943eb87a10eee4b1c14c4007800a020400b400180020364002c00903c200040068005000600bc00d827b1aae05fc005813703ba04146628071000e0a02006c017000a00348ca8017000a002433786a50ca60c740a286910256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33733 : (runProg 6 (evenMask 217) (s33733,get4 s33733 0) p33733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h56 h63 h64 h78 h79 h87 h90 h91 h93 h104 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s33733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z908 u26 26),(R Z5092 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1890,(R Z6766 u16 16),Z1890,Z1890⟩,⟨Z2770,(R Z7680 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z164,Z4256,Z164,Z164⟩,⟨Z1115,(R Z5289 u79 79),Z1115,Z1115⟩,⟨Z2178,Z6962,Z2178,Z2178⟩,(R Z3077 u64 64)⟩,⟨⟨(R u23 Z310 23),(R Z4759 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u91 (R Z1408 u89 89) 91),Z5500,(R u91 (R Z1408 u89 89) 91),(R u91 (R Z1408 u89 89) 91)⟩,⟨(R u109 Z2315 109),(R Z7215 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3397⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4927 u79 79),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6160 u55 55),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,(R Z5158 u78 78),Z992,Z992⟩,⟨(R Z1969 u40 40),Z6797,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7790 u64 64) u128 128),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z188,Z4556,Z188,Z188⟩,⟨Z1145,Z5324,Z1145,Z1145⟩,⟨(R u43 Z2223 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4790,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u91 Z1446 91),Z5771,(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u45 Z2333 45),(R Z7305 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨Z608,Z4959,Z608,Z608⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4152 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R Z5181 u78 78),Z1025,Z1025⟩,⟨(R (R (R Z2020 u40 40) u47 47) u55 55),Z6886,(R (R (R Z2020 u40 40) u47 47) u55 55),(R (R (R Z2020 u40 40) u47 47) u55 55)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u65 Z233 65),Z4639,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5394,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u43 Z2243 43),(R Z7063 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3201⟩,⟨⟨(R u104 Z394 104),Z4861,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u93 Z1506 93),Z5817,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z7328 u16 16),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,Z3528⟩,⟨⟨(R Z692 u16 16),Z5030,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1781,(R (R (R Z6490 u24 24) u64 64) u128 128),Z1781,Z1781⟩,⟨Z2648,(R Z7507 u24 24),Z2648,Z2648⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4218 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R Z5215 u79 79),Z1042,Z1042⟩,⟨(R u104 Z2093 104),(R Z6923 u16 16),(R u104 Z2093 104),(R u104 Z2093 104)⟩,Z2993⟩,⟨⟨Z273,Z4704,Z273,Z273⟩,⟨(R u90 Z1352 90),Z5474,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2275 107),(R (R Z7144 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3325⟩,⟨⟨(R Z480 u26 26),Z4895,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 Z1549 93),Z5994,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2510 113),(R Z7355 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3619⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R (R Z5064 u78 78) u79 79),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨(R Z1858 u40 40),(R (R Z6686 u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2708 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3980 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z924 90),(R Z5096 u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u109 Z1924 109),(R Z6770 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2780,(R (R (R (R Z7686 u24 24) u55 55) u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z172,Z4296,Z172,Z172⟩,⟨Z1125,(R Z5296 u79 79),Z1125,Z1125⟩,⟨Z2200,(R Z6975 u24 24),Z2200,Z2200⟩,Z3093⟩,⟨⟨(R u23 Z320 23),(R Z4763 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1413,Z5754,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R (R Z7264 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3417⟩,⟨⟨(R Z586 u16 16),(R Z4932 u79 79),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1656,Z6198,Z1656,Z1656⟩,⟨(R u49 Z2532 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3683⟩⟩,⟨⟨⟨Z35,Z4100,Z35,Z35⟩,⟨Z999,(R Z5163 u78 78),Z999,Z999⟩,⟨(R u104 Z1980 104),(R Z6825 u24 24),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R Z7811 u64 64) u128 128),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z192,Z4570,Z192,Z192⟩,⟨(R u23 Z1160 23),Z5375,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2228 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z382,Z4794,Z382,Z382⟩,⟨(R u90 Z1450 90),Z5777,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2337 45),(R (R Z7309 u16 16) u89 89),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩,⟨⟨Z615,Z4964,Z615,Z615⟩,⟨Z1742,(R (R Z6346 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R Z7432 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4164 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,(R Z5193 u79 79),Z1029,Z1029⟩,⟨(R u104 Z2029 104),(R Z6898 u55 55),(R u104 Z2029 104),(R u104 Z2029 104)⟩,Z2978⟩,⟨⟨Z247,Z4664,Z247,Z247⟩,⟨(R Z1253 u120 120),Z5405,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2247 43),(R (R Z7081 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u104 Z398 104),Z4866,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u93 (R Z1515 u89 89) 93),Z5829,(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z7333 u16 16) u24 24),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,Z3560⟩,⟨⟨(R Z697 u16 16),Z5037,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u43 Z1792 43),Z6574,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2664,(R (R Z7538 u64 64) u128 128),Z2664,Z2664⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4232 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R Z5220 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u104 Z2100 104) u120 120),(R Z6928 u16 16),(R (R u104 Z2100 104) u120 120),(R (R u104 Z2100 104) u120 120)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨Z285,Z4735,Z285,Z285⟩,⟨(R u90 (R Z1356 u89 89) 90),Z5479,(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u45 Z2299 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩,⟨⟨(R u90 Z495 90),(R Z4905 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1556 90),(R Z6038 u16 16),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2515 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5068 u78 78) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1863 u40 40),(R (R (R Z6708 u55 55) u64 64) u128 128),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4024,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R Z5148 u78 78),Z936,Z936⟩,⟨Z1939,(R Z6775 u16 16),Z1939,Z1939⟩,⟨(R Z2784 u120 120),Z7737,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z177,Z4329,Z177,Z177⟩,⟨Z1133,(R Z5304 u79 79),Z1133,Z1133⟩,⟨Z2204,(R Z6980 u24 24),Z2204,Z2204⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z348 u79 79),(R Z4769 u79 79),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1433,Z5759,Z1433,Z1433⟩,⟨(R u109 Z2325 109),(R Z7293 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨(R Z591 u16 16),Z4942,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1665,(R Z6234 u16 16),Z1665,Z1665⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7396 u16 16) u55 55) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4113,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R Z5169 u78 78),Z1009,Z1009⟩,⟨(R u104 Z1984 104),Z6851,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u49 Z2911 49),(R (R (R Z7831 u55 55) u64 64) u128 128),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4584,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u23 Z1171 23) u24 24) u55 55),Z5380,(R (R (R u23 Z1171 23) u24 24) u55 55),(R (R (R u23 Z1171 23) u24 24) u55 55)⟩,⟨(R u107 Z2233 107),(R (R Z7052 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3176⟩,⟨⟨(R u104 Z386 104),Z4804,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1454 90),Z5790,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2357 109),(R Z7318 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩,⟨⟨(R u45 Z622 45),Z5015,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1756,(R (R Z6450 u24 24) u89 89),Z1756,Z1756⟩,⟨Z2626,(R (R Z7452 u64 64) u128 128),Z2626,Z2626⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4172 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1033,(R Z5201 u79 79),Z1033,Z1033⟩,⟨(R u104 Z2077 104),(R Z6914 u55 55),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2984⟩,⟨⟨Z262,Z4682,Z262,Z262⟩,⟨(R (R Z1279 u26 26) u29 29),Z5464,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2251 43),(R Z7111 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4880,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1533,Z5845,Z1533,Z1533⟩,⟨(R u49 Z2492 49),(R (R Z7339 u16 16) u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3599⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5044,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u107 Z1818 107),(R (R Z6598 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2675 u120 120),(R Z7571 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3847⟩⟩,⟨⟨⟨Z139,(R Z4242 u79 79),Z139,Z139⟩,⟨Z1101,(R Z5271 u79 79),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6933,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R Z295 u78 78),Z4745,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1391 91),Z5485,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u45 Z2307 45),(R Z7175 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3373⟩,⟨⟨(R Z507 u78 78),(R Z4913 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u23 Z1580 23),Z6074,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2519 113),(R Z7368 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3652⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5078 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1874 104),(R (R Z6730 u64 64) u128 128),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u56 Z2745 56),(R Z7656 u24 24),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4052 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z982 91),(R Z5152 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1962,(R Z6781 u24 24),Z1962,Z1962⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z7775 u64 64) u128 128),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z184,Z4350,Z184,Z184⟩,⟨Z1138,Z5318,Z1138,Z1138⟩,⟨(R u43 Z2213 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3105⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4781 u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u91 (R u90 Z1441 90) 91),Z5765,(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨Z2329,(R Z7298 u16 16),Z2329,Z2329⟩,Z3452⟩,⟨⟨Z602,Z4950,Z602,Z602⟩,⟨(R Z1674 u128 128),(R Z6274 u16 16),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2556 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4125 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R Z5175 u78 78),Z1019,Z1019⟩,⟨Z1994,(R Z6881 u55 55),Z1994,Z1994⟩,⟨Z2958,(R (R (R Z7850 u55 55) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z226 65),Z4612,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1239,Z5385,Z1239,Z1239⟩,⟨(R u107 Z2239 107),(R (R Z7056 u16 16) u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3181 u64 64)⟩,⟨⟨Z390,Z4810,Z390,Z390⟩,⟨Z1459,Z5804,Z1459,Z1459⟩,⟨(R u109 Z2363 109),(R Z7322 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5023,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1775,(R Z6474 u24 24),Z1775,Z1775⟩,⟨Z2642,Z7479,Z2642,Z2642⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4192 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R Z5206 u79 79),Z1038,Z1038⟩,⟨(R u104 Z2084 104),(R Z6919 u16 16),(R u104 Z2084 104),(R u104 Z2084 104)⟩,Z2989⟩,⟨⟨Z269,Z4687,Z269,Z269⟩,⟨(R u90 Z1348 90),Z5468,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2271 107),(R (R Z7136 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩,⟨⟨Z459,Z4887,Z459,Z459⟩,⟨(R (R Z1541 u26 26) u29 29),Z5860,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u113 Z2506 113),(R (R Z7348 u16 16) u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨Z822,Z5054,Z822,Z822⟩,⟨Z1833,Z6638,Z1833,Z1833⟩,⟨(R Z2679 u120 120),(R (R Z7596 u64 64) u128 128),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3859⟩⟩,⟨⟨⟨Z159,(R Z4246 u79 79),Z159,Z159⟩,⟨Z1105,(R Z5279 u79 79),Z1105,Z1105⟩,⟨Z2173,Z6941,Z2173,Z2173⟩,Z3067⟩,⟨⟨(R Z299 u78 78),(R (R Z4751 u78 78) u79 79),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u91 Z1395 91),Z5492,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2311 45),(R Z7183 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3392⟩,⟨⟨(R u107 Z542 107),(R Z4918 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 (R u91 Z1599 91) 93),(R (R Z6098 u64 64) u128 128),(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u49 Z2524 49),(R Z7378 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3658⟩,⟨⟨(R Z904 u26 26),(R Z5082 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1879,(R Z6748 u16 16),Z1879,Z1879⟩,⟨Z2754,(R Z7662 u24 24),Z2754,Z2754⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3976,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z920 90),(R Z5093 u78 78),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u45 Z1892 45),(R (R Z6767 u16 16) u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2777,(R (R (R Z7681 u24 24) u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z165,Z4274,Z165,Z165⟩,⟨(R Z1116 u24 24),(R Z5290 u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2196,Z6967,Z2196,Z2196⟩,(R Z3078 u64 64)⟩,⟨⟨(R u23 Z314 23),(R Z4760 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u91 (R Z1409 u89 89) 91),Z5501,(R u91 (R Z1409 u89 89) 91),(R u91 (R Z1409 u89 89) 91)⟩,⟨(R u109 Z2316 109),(R (R Z7226 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3399⟩,⟨⟨Z565,(R Z4929 u79 79),Z565,Z565⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6166 u64 64) u128 128),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7388 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,(R Z5159 u78 78),Z993,Z993⟩,⟨(R u104 Z1970 104),(R (R Z6805 u64 64) u128 128),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64),(R (R Z7793 u64 64) u128 128),(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64),(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z189,Z4560,Z189,Z189⟩,⟨Z1146,Z5325,Z1146,Z1146⟩,⟨(R u43 Z2224 43),Z7027,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4791,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u91 Z1447 91),Z5772,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 Z2334 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩,⟨⟨Z612,Z4960,Z612,Z612⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6302 u24 24),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7425 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4154 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,(R Z5184 u78 78),Z1026,Z1026⟩,⟨(R (R (R Z2021 u40 40) u47 47) u55 55),Z6888,(R (R (R Z2021 u40 40) u47 47) u55 55),(R (R (R Z2021 u40 40) u47 47) u55 55)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u65 Z237 65),Z4640,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5395,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2244 43),(R (R Z7065 u16 16) u55 55),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3202⟩,⟨⟨(R u104 Z395 104),Z4862,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u93 Z1507 93),Z5823,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z7330 u16 16),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3540⟩,⟨⟨(R Z693 u16 16),Z5033,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1782,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1782,Z1782⟩,⟨Z2652,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2652,Z2652⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4220 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1067 u29 29),(R Z5216 u79 79),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R (R u104 Z2096 104) u120 120),(R Z6924 u16 16),(R (R u104 Z2096 104) u120 120),(R (R u104 Z2096 104) u120 120)⟩,Z2999⟩,⟨⟨Z276,Z4724,Z276,Z276⟩,⟨(R u90 Z1353 90),Z5475,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2276 107),(R (R Z7151 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3326⟩,⟨⟨(R Z483 u26 26),Z4896,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 (R u90 Z1550 90) 93),(R (R Z6026 u64 64) u128 128),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u113 Z2511 113),(R Z7357 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R (R Z5065 u78 78) u79 79),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R Z1859 u40 40),(R (R Z6688 u64 64) u128 128),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2712 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z926 90),(R Z5097 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u109 Z1925 109),(R Z6771 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2781 u120 120),(R (R (R Z7687 u24 24) u64 64) u128 128),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z173,Z4304,Z173,Z173⟩,⟨Z1127,(R Z5298 u79 79),Z1127,Z1127⟩,⟨Z2201,(R Z6977 u24 24),Z2201,Z2201⟩,Z3098⟩,⟨⟨Z330,(R Z4765 u78 78),Z330,Z330⟩,⟨Z1430,Z5755,Z1430,Z1430⟩,⟨(R u109 Z2322 109),(R (R Z7286 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3418⟩,⟨⟨(R Z587 u16 16),(R Z4934 u79 79),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1657,Z6218,Z1657,Z1657⟩,⟨(R u113 Z2549 113),(R Z7393 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4104,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,(R Z5165 u78 78),Z1003,Z1003⟩,⟨(R u104 Z1981 104),(R Z6827 u24 24),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R (R Z7816 u55 55) u64 64) u128 128),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z193,Z4572,Z193,Z193⟩,⟨(R u23 Z1162 23),Z5376,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2229 107),(R (R (R Z7035 u55 55) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3158⟩,⟨⟨(R u104 Z383 104),Z4796,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1451 90),Z5780,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2338 45),(R Z7310 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3465⟩,⟨⟨Z616,Z5012,Z616,Z616⟩,⟨Z1746,(R (R Z6348 u64 64) u128 128),Z1746,Z1746⟩,⟨(R u113 Z2614 113),(R (R (R Z7433 u24 24) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4166 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R Z5198 u79 79),Z1030,Z1030⟩,⟨(R u104 Z2032 104),(R (R Z6900 u64 64) u128 128),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u90 Z2979 90)⟩,⟨⟨Z256,Z4668,Z256,Z256⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z5406,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2248 43),Z7098,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u104 Z399 104),Z4870,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u93 Z1516 93),Z5830,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u104 Z2476 104),(R (R Z7334 u16 16) u24 24),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3581⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5039,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u43 Z1793 43),Z6582,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2669,(R (R Z7560 u64 64) u128 128),Z2669,Z2669⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4234 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u87 87),(R Z5268 u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R u104 Z2101 104) u120 120),(R (R Z6929 u16 16) u55 55),(R (R u104 Z2101 104) u120 120),(R (R u104 Z2101 104) u120 120)⟩,(R u107 Z3028 107)⟩,⟨⟨Z289,Z4736,Z289,Z289⟩,⟨(R u90 (R Z1357 u89 89) 90),Z5481,(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨(R u45 Z2300 45),(R (R (R Z7171 u55 55) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3357⟩,⟨⟨(R u90 Z499 90),(R Z4906 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1558 90),Z6042,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2516 113),(R Z7363 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5070 u78 78) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 Z1864 104),(R (R Z6710 u64 64) u128 128),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2726 113),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z960 u27 27),(R Z5149 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1943,(R (R Z6776 u16 16) u55 55),Z1943,Z1943⟩,⟨Z2785,(R (R Z7740 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z178,Z4330,Z178,Z178⟩,⟨Z1134,(R Z5305 u79 79),Z1134,Z1134⟩,⟨Z2205,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2205,Z2205⟩,Z3102⟩,⟨⟨(R Z349 u87 87),(R Z4774 u79 79),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1434 u26 26) u27 27),Z5761,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u109 Z2326 109),(R Z7294 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3436⟩,⟨⟨Z592,Z4943,Z592,Z592⟩,⟨Z1668,(R (R Z6246 u16 16) u24 24),Z1668,Z1668⟩,⟨(R u113 Z2553 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4114,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,(R Z5170 u78 78),Z1016,Z1016⟩,⟨(R u104 Z1985 104),(R (R Z6855 u64 64) u128 128),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R Z2942 u89 89),(R (R Z7845 u64 64) u128 128),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u1 Z206 1),Z4600,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u23 Z1172 23) u24 24) u55 55),Z5382,(R (R (R u23 Z1172 23) u24 24) u55 55),(R (R (R u23 Z1172 23) u24 24) u55 55)⟩,⟨(R u107 Z2234 107),(R Z7053 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3178⟩,⟨⟨Z387,Z4805,Z387,Z387⟩,⟨(R u90 Z1455 90),Z5796,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2358 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3491⟩,⟨⟨(R u45 Z631 45),Z5016,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1768,(R Z6454 u24 24),Z1768,Z1768⟩,⟨Z2628,Z7456,Z2628,Z2628⟩,Z3764⟩⟩,⟨⟨⟨Z87,(R Z4178 u78 78),Z87,Z87⟩,⟨Z1034,(R Z5202 u79 79),Z1034,Z1034⟩,⟨(R u104 Z2079 104),(R (R Z6916 u64 64) u128 128),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u90 Z2985 90)⟩,⟨⟨Z263,Z4684,Z263,Z263⟩,⟨(R u90 Z1344 90),Z5465,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2252 43),(R Z7113 u24 24),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1534,Z5850,Z1534,Z1534⟩,⟨(R u49 Z2496 49),(R (R (R Z7340 u16 16) u24 24) u55 55),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3601⟩,⟨⟨(R Z750 u47 47),Z5045,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u107 Z1819 107),(R (R Z6600 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2676 u120 120),(R Z7574 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3848⟩⟩,⟨⟨⟨Z141,(R Z4243 u79 79),Z141,Z141⟩,⟨Z1102,(R Z5272 u79 79),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6934 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z296,Z4746,Z296,Z296⟩,⟨(R u91 Z1392 91),Z5486,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u45 Z2308 45),(R (R Z7176 u16 16) u24 24),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3375⟩,⟨⟨Z512,(R Z4914 u78 78),Z512,Z512⟩,⟨(R u63 (R u23 Z1581 23) 63),Z6086,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u113 Z2521 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3653⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5079 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 Z1875 104),(R Z6732 u16 16),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u56 Z2748 56),(R (R Z7657 u24 24) u55 55),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4056 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z985 u87 87),(R Z5154 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1964 u40 40),Z6784,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7781 u64 64) u128 128),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z185,Z4362,Z185,Z185⟩,⟨Z1140,Z5319,Z1140,Z1140⟩,⟨(R u43 Z2214 43),Z7004,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z353,(R Z4782 u79 79),Z353,Z353⟩,⟨(R u91 (R u90 Z1442 90) 91),Z5766,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u45 Z2330 45),(R Z7300 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3454⟩,⟨⟨Z603,Z4956,Z603,Z603⟩,⟨(R Z1677 u128 128),(R Z6278 u16 16),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2557 113),(R Z7411 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4126 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1020,(R Z5176 u78 78),Z1020,Z1020⟩,⟨Z1996,(R (R (R Z6882 u55 55) u64 64) u128 128),Z1996,Z1996⟩,⟨Z2960,(R (R Z7851 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u65 Z227 65),Z4628,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1241,Z5388,Z1241,Z1241⟩,⟨(R u107 Z2240 107),(R Z7059 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3182 u64 64)⟩,⟨⟨Z391,Z4811,Z391,Z391⟩,⟨(R u93 Z1496 93),Z5805,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7323 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3506⟩,⟨⟨Z677,Z5024,Z677,Z677⟩,⟨Z1778,(R Z6478 u24 24),Z1778,Z1778⟩,⟨(R u56 Z2645 56),(R (R Z7482 u64 64) u128 128),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4194 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1039,(R Z5212 u79 79),Z1039,Z1039⟩,⟨(R u104 Z2086 104),(R (R Z6920 u16 16) u24 24),(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R u90 Z2990 90)⟩,⟨⟨Z270,Z4688,Z270,Z270⟩,⟨(R u90 Z1349 90),Z5470,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2272 107),Z7138,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3317⟩,⟨⟨Z466,Z4889,Z466,Z466⟩,⟨(R (R Z1544 u26 26) u29 29),Z5866,(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u113 Z2507 113),(R (R Z7349 u16 16) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩,⟨⟨Z823,(R (R Z5057 u78 78) u79 79),Z823,Z823⟩,⟨Z1837,Z6646,Z1837,Z1837⟩,⟨(R Z2680 u120 120),Z7601,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3860⟩⟩,⟨⟨⟨Z160,(R Z4247 u79 79),Z160,Z160⟩,⟨Z1112,(R Z5282 u79 79),Z1112,Z1112⟩,⟨Z2175,Z6942,Z2175,Z2175⟩,(R Z3073 u64 64)⟩,⟨⟨Z300,(R Z4752 u78 78),Z300,Z300⟩,⟨(R u91 Z1403 91),Z5494,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7184 u16 16),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3393⟩,⟨⟨(R u107 Z547 107),(R Z4919 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,(R (R Z6100 u64 64) u128 128),Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R Z7379 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩,⟨⟨(R Z905 u26 26),(R Z5083 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u104 Z1880 104),(R Z6761 u55 55),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2759,(R Z7671 u24 24),Z2759,Z2759⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3978 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R Z5094 u78 78),Z922,Z922⟩,⟨(R u45 Z1899 45),(R (R Z6768 u16 16) u89 89),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2778,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z166,Z4288,Z166,Z166⟩,⟨Z1122,(R Z5292 u79 79),Z1122,Z1122⟩,⟨Z2198,(R (R Z6970 u64 64) u128 128),Z2198,Z2198⟩,Z3087⟩,⟨⟨Z315,(R Z4761 u78 78),Z315,Z315⟩,⟨(R u91 (R Z1410 u89 89) 91),Z5506,(R u91 (R Z1410 u89 89) 91),(R u91 (R Z1410 u89 89) 91)⟩,⟨(R u109 Z2317 109),(R Z7229 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3412⟩,⟨⟨Z573,(R Z4930 u79 79),Z573,Z573⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z6170 u16 16),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7389 u16 16) u55 55),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,(R Z5160 u78 78),Z997,Z997⟩,⟨(R u104 Z1972 104),(R Z6820 u24 24),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R (R Z7795 u55 55) u64 64) u128 128),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z190,Z4564,Z190,Z190⟩,⟨Z1147,Z5373,Z1147,Z1147⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z7030 u64 64) u128 128),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z380,Z4792,Z380,Z380⟩,⟨(R u91 Z1448 91),Z5774,(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨(R u45 Z2335 45),(R Z7307 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462⟩,⟨⟨Z613,Z4961,Z613,Z613⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6334,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7429 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R Z5185 u78 78),Z1027,Z1027⟩,⟨(R (R Z2022 u47 47) u55 55),(R Z6889 u24 24),(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,Z2973⟩,⟨⟨(R u65 Z239 65),Z4652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5398,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u43 Z2245 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3205 u128 128)⟩,⟨⟨Z396,Z4863,Z396,Z396⟩,⟨(R u93 (R Z1513 u89 89) 93),Z5825,(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3543⟩,⟨⟨(R Z694 u16 16),Z5034,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1784,Z6534,Z1784,Z1784⟩,⟨Z2662,(R (R Z7530 u64 64) u128 128),Z2662,Z2662⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4224 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R Z5217 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u104 Z2098 104) u120 120),(R Z6925 u16 16),(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨Z277,(R Z4733 u78 78),Z277,Z277⟩,⟨(R u90 (R Z1354 u89 89) 90),Z5476,(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨(R u107 Z2277 107),Z7163,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3337⟩,⟨⟨(R Z484 u26 26),Z4901,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R (R Z6028 u64 64) u128 128),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u113 Z2512 113),(R Z7358 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3632⟩,⟨⟨(R Z828 u79 79),(R (R Z5066 u78 78) u79 79),(R Z828 u79 79),(R Z828 u79 79)⟩,⟨(R Z1860 u40 40),Z6694,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z927 90),(R Z5099 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u109 Z1930 109),(R Z6772 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2782 u120 120),(R (R (R Z7704 u64 64) u89 89) u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z175,Z4305,Z175,Z175⟩,⟨Z1128,(R Z5300 u79 79),Z1128,Z1128⟩,⟨Z2202,(R Z6978 u24 24),Z2202,Z2202⟩,(R Z3099 u128 128)⟩,⟨⟨Z333,(R Z4766 u78 78),Z333,Z333⟩,⟨Z1431,Z5756,Z1431,Z1431⟩,⟨(R u109 Z2323 109),(R (R Z7289 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3432⟩,⟨⟨(R Z588 u16 16),(R Z4935 u79 79),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1659,Z6226,Z1659,Z1659⟩,⟨(R u113 Z2550 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4110,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,(R Z5166 u78 78),Z1004,Z1004⟩,⟨(R u104 Z1982 104),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u49 Z2898 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z194,Z4578,Z194,Z194⟩,⟨(R u23 Z1165 23),Z5377,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2230 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3165⟩,⟨⟨Z384,Z4797,Z384,Z384⟩,⟨(R u90 Z1452 90),Z5781,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2339 45),(R Z7311 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3467⟩,⟨⟨Z617,Z5013,Z617,Z617⟩,⟨Z1754,Z6366,Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z7444,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4168 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,(R Z5199 u79 79),Z1031,Z1031⟩,⟨Z2048,(R Z6901 u16 16),Z2048,Z2048⟩,(R u90 Z2982 90)⟩,⟨⟨Z258,Z4674,Z258,Z258⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z5409,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2249 43),(R (R Z7106 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3209⟩,⟨⟨Z400,Z4874,Z400,Z400⟩,⟨(R u93 (R Z1517 u89 89) 93),Z5835,(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R u104 Z2479 104),(R (R Z7336 u16 16) u24 24),(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3582⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5040,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u43 Z1801 43),Z6586,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2670,(R (R Z7563 u64 64) u128 128),Z2670,Z2670⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4236 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R Z5269 u79 79),Z1095,Z1095⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6930 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z292,Z4741,Z292,Z292⟩,⟨(R u90 (R Z1358 u89 89) 90),Z5482,(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨(R u45 Z2301 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3359⟩,⟨⟨(R u90 Z501 90),(R Z4911 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1563 90),(R Z6054 u24 24),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2517 113),(R Z7365 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5071 u78 78) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R Z6715 u16 16),Z1866,Z1866⟩,⟨Z2734,(R Z7653 u24 24),Z2734,Z2734⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4040,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),(R Z5150 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1949,(R Z6777 u16 16),Z1949,Z1949⟩,⟨(R Z2786 u120 120),(R (R Z7747 u64 64) u128 128),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z181,Z4331,Z181,Z181⟩,⟨Z1136,(R Z5310 u79 79),Z1136,Z1136⟩,⟨Z2206,Z6992,Z2206,Z2206⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4776 u79 79),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R (R Z1437 u26 26) u27 27),Z5762,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 Z2327 109),(R (R Z7295 u16 16) u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3437⟩,⟨⟨Z594,Z4947,Z594,Z594⟩,⟨Z1672,(R Z6258 u16 16),Z1672,Z1672⟩,⟨(R u113 Z2554 113),(R Z7399 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4115,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,(R Z5172 u78 78),Z1017,Z1017⟩,⟨Z1986,(R (R Z6877 u64 64) u128 128),Z1986,Z1986⟩,⟨Z2946,(R (R (R Z7847 u55 55) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z221 65),Z4602,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u23 Z1173 23) u24 24) u55 55),Z5383,(R (R (R u23 Z1173 23) u24 24) u55 55),(R (R (R u23 Z1173 23) u24 24) u55 55)⟩,⟨(R u107 Z2236 107),(R Z7054 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u104 Z388 104),Z4807,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1457,Z5800,Z1457,Z1457⟩,⟨(R u109 Z2360 109),(R (R Z7320 u16 16) u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨(R u45 Z633 45),Z5018,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1771,(R Z6458 u24 24),Z1771,Z1771⟩,⟨(R u56 Z2639 56),Z7457,(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3765⟩⟩,⟨⟨⟨Z88,(R Z4180 u78 78),Z88,Z88⟩,⟨Z1036,(R Z5203 u79 79),Z1036,Z1036⟩,⟨(R u104 Z2080 104),(R Z6917 u16 16),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u90 Z2987 90)⟩,⟨⟨Z267,Z4685,Z267,Z267⟩,⟨(R u90 Z1345 90),Z5466,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2269 107),(R (R Z7115 u24 24) u55 55),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1535,Z5854,Z1535,Z1535⟩,⟨(R u49 Z2499 49),(R (R Z7341 u16 16) u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3613⟩,⟨⟨Z820,Z5048,Z820,Z820⟩,⟨(R u107 Z1827 107),(R (R Z6625 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2677 u120 120),(R Z7576 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3854⟩⟩,⟨⟨⟨Z157,(R Z4244 u79 79),Z157,Z157⟩,⟨Z1103,(R Z5274 u79 79),Z1103,Z1103⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6936,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3052⟩,⟨⟨(R Z297 u78 78),Z4748,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 Z1393 91),Z5489,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2309 45),(R Z7179 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3378⟩,⟨⟨(R u43 Z519 43),(R Z4915 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u63 Z1582 63),(R Z6090 u55 55),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨Z2522,(R (R Z7374 u16 16) u55 55),Z2522,Z2522⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5080 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1876 104),(R Z6736 u24 24),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u56 Z2749 56),(R Z7658 u24 24),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R Z5155 u78 78),Z989,Z989⟩,⟨(R Z1966 u40 40),(R (R Z6792 u64 64) u128 128),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7787,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z186,Z4364,Z186,Z186⟩,⟨Z1142,Z5321,Z1142,Z1142⟩,⟨(R u43 Z2217 43),Z7005,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨Z354,Z4784,Z354,Z354⟩,⟨(R u91 (R u90 Z1443 90) 91),Z5768,(R u91 (R u90 Z1443 90) 91),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R u45 Z2331 45),(R Z7302 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3455⟩,⟨⟨Z604,Z4957,Z604,Z604⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6284 u16 16) u55 55),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),Z7414,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1021,(R Z5178 u78 78),Z1021,Z1021⟩,⟨(R (R (R Z2017 u40 40) u47 47) u55 55),(R (R Z6883 u64 64) u128 128),(R (R (R Z2017 u40 40) u47 47) u55 55),(R (R (R Z2017 u40 40) u47 47) u55 55)⟩,⟨(R Z2968 u26 26),(R (R (R Z7852 u55 55) u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u65 Z231 65),Z4632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1244,Z5391,Z1244,Z1244⟩,⟨(R u107 Z2241 107),(R Z7060 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u104 Z392 104),Z4859,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 Z1500 93),Z5808,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3517⟩,⟨⟨Z679,Z5026,Z679,Z679⟩,⟨Z1779,(R (R Z6482 u24 24) u55 55),Z1779,Z1779⟩,⟨(R u56 Z2646 56),(R (R Z7485 u64 64) u128 128),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4214 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1040,(R Z5213 u79 79),Z1040,Z1040⟩,⟨(R u104 Z2088 104),(R (R Z6921 u16 16) u89 89),(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u90 Z2991 90)⟩,⟨⟨Z271,Z4700,Z271,Z271⟩,⟨(R u90 Z1350 90),Z5471,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2273 107),Z7140,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3318⟩,⟨⟨Z472,Z4891,Z472,Z472⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z5966 u16 16),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩,⟨⟨(R (R Z824 u78 78) u79 79),(R (R Z5058 u78 78) u79 79),(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1841,(R (R Z6650 u64 64) u128 128),Z1841,Z1841⟩,⟨(R u49 Z2688 49),(R Z7602 u55 55),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3861⟩⟩,⟨⟨⟨Z161,(R Z4248 u79 79),Z161,Z161⟩,⟨Z1113,(R Z5283 u79 79),Z1113,Z1113⟩,⟨Z2176,(R (R Z6945 u64 64) u128 128),Z2176,Z2176⟩,(R Z3074 u64 64)⟩,⟨⟨(R u23 Z308 23),(R Z4753 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u91 Z1404 91),Z5496,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2313 109),(R (R Z7185 u16 16) u55 55),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3394⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4921 u79 79),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1626,(R Z6106 u16 16),Z1626,Z1626⟩,⟨(R u49 Z2526 49),(R (R Z7380 u16 16) u55 55),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩,⟨⟨Z906,(R Z5085 u78 78),Z906,Z906⟩,⟨(R u104 Z1882 104),(R Z6764 u16 16),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2768,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2768,Z2768⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3979 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z923 90),(R Z5095 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u109 Z1918 109),(R Z6769 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2779,(R (R Z7685 u24 24) u55 55),Z2779,Z2779⟩⟩,⟨⟨Z167,Z4294,Z167,Z167⟩,⟨Z1124,(R Z5295 u79 79),Z1124,Z1124⟩,⟨Z2199,(R Z6973 u24 24),Z2199,Z2199⟩,Z3092⟩,⟨⟨(R u23 Z317 23),(R Z4762 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u91 Z1411 91),Z5753,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2320 109),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3415⟩,⟨⟨Z579,(R Z4931 u79 79),Z579,Z579⟩,⟨Z1653,(R Z6186 u24 24),Z1653,Z1653⟩,⟨(R u49 Z2531 49),(R Z7390 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4096,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,(R Z5162 u78 78),Z998,Z998⟩,⟨Z1975,(R Z6824 u24 24),Z1975,Z1975⟩,⟨(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R Z7796 u64 64) u128 128),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z191,Z4568,Z191,Z191⟩,⟨(R u23 Z1159 23),Z5374,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2226 107),Z7032,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z381,Z4793,Z381,Z381⟩,⟨(R u91 Z1449 91),Z5776,(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R u45 Z2336 45),(R (R Z7308 u16 16) u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨Z614,Z4963,Z614,Z614⟩,⟨Z1731,(R Z6338 u55 55),Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R Z7430 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4160 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1028,(R Z5190 u78 78),Z1028,Z1028⟩,⟨(R u104 Z2026 104),Z6892,(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R u90 Z2976 90)⟩,⟨⟨Z244,Z4656,Z244,Z244⟩,⟨(R (R Z1252 u87 87) u120 120),Z5403,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u43 Z2246 43),Z7073,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u104 Z397 104),Z4865,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u93 (R Z1514 u89 89) 93),Z5826,(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R Z7332 u16 16) u24 24) u89 89),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,Z3553⟩,⟨⟨(R Z695 u16 16),Z5036,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z6566 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,Z7534,Z2663,Z2663⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4228 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R Z5219 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u104 Z2099 104) u120 120),(R Z6927 u16 16),(R (R u104 Z2099 104) u120 120),(R (R u104 Z2099 104) u120 120)⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨Z283,(R Z4734 u79 79),Z283,Z283⟩,⟨(R u90 (R Z1355 u89 89) 90),Z5478,(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨(R u107 Z2278 107),(R (R Z7166 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3351⟩,⟨⟨(R u90 Z488 90),(R (R Z4904 u78 78) u79 79),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1554 93),Z6034,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2513 113),(R Z7360 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3633⟩,⟨⟨(R Z829 u78 78),(R (R Z5067 u78 78) u79 79),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1862 u40 40),(R (R Z6698 u64 64) u128 128),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2714 113),(R (R (R Z7631 u55 55) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4012,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R Z5100 u78 78),Z932,Z932⟩,⟨(R u109 Z1931 109),(R Z6774 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2783 u120 120),(R (R (R Z7726 u64 64) u89 89) u128 128),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z176,Z4307,Z176,Z176⟩,⟨Z1131,(R Z5301 u79 79),Z1131,Z1131⟩,⟨Z2203,(R (R Z6979 u24 24) u55 55),Z2203,Z2203⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z4768 u79 79),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1432,Z5758,Z1432,Z1432⟩,⟨(R u109 Z2324 109),(R (R (R Z7291 u55 55) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3433⟩,⟨⟨(R Z590 u16 16),Z4937,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1662,(R (R Z6230 u64 64) u128 128),Z1662,Z1662⟩,⟨(R u113 Z2551 113),(R (R Z7395 u16 16) u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4112,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R Z5167 u78 78),Z1005,Z1005⟩,⟨(R u104 Z1983 104),(R (R Z6847 u64 64) u128 128),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u49 Z2902 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4580,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u23 Z1170 23) u24 24) u55 55),Z5379,(R (R (R u23 Z1170 23) u24 24) u55 55),(R (R (R u23 Z1170 23) u24 24) u55 55)⟩,⟨(R u107 Z2232 107),(R Z7050 u55 55),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3167⟩,⟨⟨Z385,Z4803,Z385,Z385⟩,⟨(R u90 Z1453 90),Z5786,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2356 109),(R Z7315 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨Z618,Z5014,Z618,Z618⟩,⟨Z1755,(R (R Z6446 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z7449,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4170 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5200 u79 79),Z1032,Z1032⟩,⟨(R u104 Z2076 104),(R Z6905 u24 24),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2983⟩,⟨⟨Z261,Z4676,Z261,Z261⟩,⟨(R (R Z1278 u26 26) u27 27),Z5410,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2250 43),(R Z7110 u24 24),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u1 Z414 1),Z4876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1519,Z5840,Z1519,Z1519⟩,⟨(R Z2484 u128 128),(R (R Z7338 u16 16) u24 24),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3585⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5042,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u107 Z1815 107),Z6594,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2674,(R Z7569 u24 24),Z2674,Z2674⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4241 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1100,(R Z5270 u79 79),Z1100,Z1100⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 (R u91 Z3035 91) 107)⟩,⟨⟨(R Z294 u78 78),Z4743,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1359 90),Z5483,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2306 45),(R Z7173 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3372⟩,⟨⟨(R u90 Z505 90),(R Z4912 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1572,Z6066,Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z7366 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5073 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1869 104),(R Z6719 u24 24),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u56 Z2737 56),(R Z7655 u24 24),(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),(R Z5151 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1950,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1950,Z1950⟩,⟨(R (R Z2834 u120 120) u127 127),(R (R Z7762 u64 64) u128 128),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z182,Z4332,Z182,Z182⟩,⟨Z1137,Z5317,Z1137,Z1137⟩,⟨(R u43 Z2212 43),Z6997,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4778 u79 79),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u91 (R u90 Z1440 90) 91),Z5763,(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u109 Z2328 109),(R Z7297 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3451⟩,⟨⟨Z596,Z4949,Z596,Z596⟩,⟨(R Z1673 u128 128),(R Z6266 u16 16),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2555 113),Z7402,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4124 u78 78) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R Z5173 u78 78),Z1018,Z1018⟩,⟨Z1988,(R (R Z6880 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2949,(R (R Z7848 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u65 Z225 65),Z4604,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1238,Z5384,Z1238,Z1238⟩,⟨(R u107 Z2238 107),(R Z7055 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u104 Z389 104),Z4808,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1458,Z5802,Z1458,Z1458⟩,⟨(R u109 Z2361 109),(R (R Z7321 u16 16) u89 89),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5019,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1772,(R Z6466 u24 24),Z1772,Z1772⟩,⟨(R u56 Z2640 56),(R (R Z7460 u64 64) u128 128),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4184 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1037,(R Z5205 u79 79),Z1037,Z1037⟩,⟨(R u104 Z2082 104),(R Z6918 u16 16),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u90 Z2988 90)⟩,⟨⟨Z268,Z4686,Z268,Z268⟩,⟨(R u90 Z1347 90),Z5467,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2270 107),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R Z455 u89 89),Z4886,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1539,Z5855,Z1539,Z1539⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩,⟨⟨Z821,Z5049,Z821,Z821⟩,⟨(R u107 Z1828 107),(R (R Z6626 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2678,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2678,Z2678⟩,Z3858⟩⟩,⟨⟨⟨Z158,(R Z4245 u79 79),Z158,Z158⟩,⟨Z1104,(R Z5275 u79 79),Z1104,Z1104⟩,⟨Z2155,Z6937,Z2155,Z2155⟩,Z3056⟩,⟨⟨(R Z298 u78 78),Z4749,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1394 91),Z5491,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2310 45),(R Z7181 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3380⟩,⟨⟨(R u43 Z530 43),(R Z4916 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z6094,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u49 Z2523 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3656⟩,⟨⟨Z883,(R Z5081 u78 78),Z883,Z883⟩,⟨Z1877,(R Z6745 u55 55),Z1877,Z1877⟩,⟨(R u56 Z2750 56),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,(R Z5157 u78 78),Z991,Z991⟩,⟨(R Z1967 u40 40),(R Z6794 u24 24),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7788 u55 55),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z187,Z4554,Z187,Z187⟩,⟨Z1143,Z5322,Z1143,Z1143⟩,⟨(R u43 Z2222 43),(R (R Z7008 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4789,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u91 Z1445 91),Z5769,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2332 45),(R Z7303 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456⟩,⟨⟨Z605,Z4958,Z605,Z605⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2575,Z7419,Z2575,Z2575⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4132 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1022,(R Z5180 u78 78),Z1022,Z1022⟩,⟨(R (R Z2018 u40 40) u47 47),(R Z6885 u16 16),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u65 Z232 65),Z4637,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1248 u87 87),Z5392,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2242,(R Z7061 u16 16),Z2242,Z2242⟩,Z3189⟩,⟨⟨Z393,Z4860,Z393,Z393⟩,⟨(R u93 Z1501 93),Z5814,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2435,(R Z7327 u16 16),Z2435,Z2435⟩,Z3524⟩,⟨⟨Z688,Z5027,Z688,Z688⟩,⟨Z1780,(R Z6486 u24 24),Z1780,Z1780⟩,⟨(R u56 Z2647 56),(R (R (R Z7487 u55 55) u64 64) u128 128),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4216 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,(R Z5214 u79 79),Z1041,Z1041⟩,⟨(R u104 Z2090 104),(R Z6922 u16 16),(R u104 Z2090 104),(R u104 Z2090 104)⟩,(R u90 Z2992 90)⟩,⟨⟨Z272,Z4702,Z272,Z272⟩,⟨(R u90 Z1351 90),Z5473,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2274 107),(R Z7142 u55 55),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3319⟩,⟨⟨Z477,Z4892,Z477,Z477⟩,⟨(R u93 Z1547 93),(R Z5982 u24 24),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2509 113),(R Z7353 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩,⟨⟨(R (R Z825 u78 78) u79 79),(R (R Z5063 u78 78) u79 79),(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨Z1853,(R Z6678 u55 55),Z1853,Z1853⟩,⟨(R u49 Z2700 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3862⟩⟩,⟨⟨⟨Z162,Z4254,Z162,Z162⟩,⟨Z1114,(R Z5286 u79 79),Z1114,Z1114⟩,⟨Z2177,(R Z6959 u24 24),Z2177,Z2177⟩,(R Z3075 u64 64)⟩,⟨⟨Z309,(R Z4758 u78 78),Z309,Z309⟩,⟨(R u91 (R Z1407 u89 89) 91),Z5497,(R u91 (R Z1407 u89 89) 91),(R u91 (R Z1407 u89 89) 91)⟩,⟨(R u109 Z2314 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3395⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4922 u79 79),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6158 u55 55),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7381 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3674⟩,⟨⟨(R Z907 u26 26),(R Z5086 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1887,(R Z6765 u16 16),Z1887,Z1887⟩,⟨Z2769,(R (R Z7679 u24 24) u55 55),Z2769,Z2769⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33733 ok33733)

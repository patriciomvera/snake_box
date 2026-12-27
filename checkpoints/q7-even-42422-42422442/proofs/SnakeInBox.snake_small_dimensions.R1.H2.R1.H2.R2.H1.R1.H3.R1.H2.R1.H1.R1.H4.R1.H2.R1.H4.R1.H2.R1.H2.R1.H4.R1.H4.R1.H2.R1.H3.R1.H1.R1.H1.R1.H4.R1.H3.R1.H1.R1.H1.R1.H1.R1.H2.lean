import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 104466222546992) (lf 57349)) (node (lf 8191210140627843104910) (lf 16912449571) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 21475369016) (lf 116560715481146) (lf 21475369016) (lf 21475369016)) (node (lf 1135030266232471756) (lf 1098994321514725456) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 92919001325703) (lf 3457353) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 711652308303462424) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 1004399483054063624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 104464343203852) (lf 7449927719) (lf 7449927719))) (node (node (lf 927820697673220230) (lf 3506557) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449403407) (lf 12482723868) (lf 7449403407) (lf 7449403407)) (node (lf 1712209) (lf 129756532932628) (lf 1712209) (lf 1712209)) (node (lf 131407344877774) (lf 1098976173398310932) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3691192343) (lf 1144021518340046878) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841239) (lf 1144006672785080360) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827015) (lf 116011228807210) (lf 1827015) (lf 1827015)) (node (lf 17114816699) (lf 1098992669026058320) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335435) (lf 3309861) (lf 9003074055346641010738) (lf 1335435)) (node (lf 1351843) (lf 711647907975233552) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 13825065024) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101272225) (lf 1098953083653881864) (lf 15101272225) (lf 15101272225))) (node (node (lf 7379454317793767399556) (lf 3490133) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 6863008534118911098904) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 1004392886252634124) (lf 1679437) (lf 1679437)) (node (lf 1621353596925313064) (lf 1098966279539032078) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10035389073414974177288) (lf 107212047908880) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 63225878470707) (lf 16912449564) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858284177) (lf 14966833312) (lf 114912858284177) (lf 114912858284177)) (node (lf 13724904574675183108148) (lf 1099008059235991572) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759285257) (lf 1144013272338382900) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 100067638165556) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777877) (lf 122608298623024) (lf 1777877) (lf 1777877)) (node (lf 1720444884832141406) (lf 104466222448676) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 11074084997) (lf 3326259) (lf 1062957276816310340) (lf 11074084997)) (node (lf 15369412773) (lf 9371702673355143708688) (lf 15369412773) (lf 15369412773)) (node (lf 6912811079) (lf 139651399532616) (lf 6912811079) (lf 6912811079)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559941) (lf 3514795) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879669901) (lf 112160387203096) (lf 11879669901) (lf 11879669901)) (node (lf 114912724033677) (lf 1004392886386851854) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 90170691190804) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817677) (lf 13087473688) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061900174174208146) (lf 918821190502973470) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 122606552809508) (lf 1728659) (lf 1728659)) (node (lf 7986896951) (lf 792727003643379754) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 102265520652346) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 9298113875234985246772) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827037) (lf 14161526840) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 9002812839971183280166) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 112159850332176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877828) (lf 138552693194836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 1044939576282251272) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 15906349197) (lf 810740295393411100) (lf 15906349197) (lf 15906349197)) (node (lf 100949364644900102929465358) (lf 1062965520066510862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 1098968476816801812) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 945853788618670227) (lf 878294296917508126) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702859460787) (lf 138549069316126) (lf 134702859460787) (lf 134702859460787)) (node (lf 680007) (lf 116009617260582) (lf 680007) (lf 680007)) (node (lf 1908953) (lf 107762877497400) (lf 1908953) (lf 1908953))) (node (node (lf 1279038238836817932) (lf 1144024269602144328) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139100906021045) (lf 112162400469046) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321749) (lf 130856850522222) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 104465013604394) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 882809992380973104) (lf 155659)) (node (lf 123705863954585) (lf 17046683683) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 778271) (lf 1099009165123027054) (lf 778271) (lf 778271))) (node (node (lf 110510650499205) (lf 3457357) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728186064937) (lf 756688304577249304) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443753096) (lf 116011094310920) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 7674638245168773726220) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 138546787123228) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 122606553661476) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 114354578456596) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175943) (lf 1008913530189774888) (lf 3691175943) (lf 3691175943)) (node (lf 135802505322663) (lf 113260972589096) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 1044951123436044330) (lf 1630359) (lf 1630359)) (node (lf 2072701) (lf 7674593222366639472676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3244331) (lf 134153036005432) (lf 1089541)) (node (lf 1351717) (lf 1134986279256293392) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 1135023662652096576) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 936836692550746120) (lf 876645) (lf 876645))) (node (node (lf 5033271307) (lf 3473751) (lf 5033271307) (lf 5033271307)) (node (lf 1044931881915957384) (lf 100065759117336) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 42336231399437) (lf 116011228561420) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241449) (lf 855780695753490446) (lf 15638241449) (lf 15638241449))) (node (node (lf 88520417992845) (lf 13087408144) (lf 88520417992845) (lf 88520417992845)) (node (lf 92487031319405306755432466) (lf 92369580261406) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085556881) (lf 127557510103144) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664576181) (lf 90170691354660) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330573028832560988180) (lf 900827140072210486) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 8264979113515059462196) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 1062972119417978928) (lf 15101272217) (lf 15101272217)) (node (lf 17114816751) (lf 1044939578161299492) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 13221798021) (lf 3522869) (lf 1062977068025610344) (lf 13221798021)) (node (lf 3691323431) (lf 100065222246416) (lf 3691323431) (lf 3691323431)) (node (lf 6912794631) (lf 9298167931624653324364) (lf 6912794631) (lf 6912794631)) (node (lf 1990891) (lf 7674638242969750470664) (lf 1990891) (lf 1990891))) (node (node (lf 9887797105876965343236) (lf 3228003) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906201765) (lf 116558433779736) (lf 15906201765) (lf 15906201765)) (node (lf 130305886822541) (lf 1004396184921784334) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 10737877012) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844690577) (lf 100066497314844) (lf 114910844690577) (lf 114910844690577)) (node (lf 31339638579221) (lf 1134993975837982750) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 122608298524708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023667) (lf 96767761121328) (lf 2023667) (lf 2023667))) (node (node (lf 3959660571) (lf 12482797626) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 138550545711156) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 127557509644344) (lf 1810587) (lf 1810587)) (node (lf 3285391) (lf 1044926379994841126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209159) (lf 3473729) (lf 40133852209159) (lf 40133852209159)) (node (lf 31338833174565) (lf 123154966773776) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 139654889193596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 8781587002582412951560) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794827) (lf 3178869) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062952877965000844) (lf 1008898681950502940) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912858300559) (lf 14161281044) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413930598604) (lf 801734195516096532) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004497941) (lf 89620801388574) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 6863008542915004121128) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974919) (lf 116011228774438) (lf 974919) (lf 974919)) (node (lf 8389615723) (lf 130852622024760) (lf 8389615723) (lf 8389615723))) (node (node (lf 1279072873654419468) (lf 1008922877850550356) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105015911309471) (lf 116560447045686) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 122609506697296) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 1062952877561839658) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 103366038847538) (lf 1204357)) (node (lf 123156108132504) (lf 1144052856904466556) (lf 123156108132504) (lf 123156108132504)) (node (lf 1630403) (lf 954873077803057216) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 7674476113383164837896) (lf 1826975) (lf 1826975))) (node (node (lf 110511187435657) (lf 3440975) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 9371702677753190219800) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 1044951121154342920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 1098955282677432332) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 3539327) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416572945) (lf 1135017065582231580) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535388905489) (lf 122606956314666) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 114361826410516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 1144021519011135528) (lf 12282175639) (lf 12282175639)) (node (lf 1107986125593821334) (lf 9298167911833444024360) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 1098994318964588586) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347548) (lf 8560081973902582349860) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 1098992666072973368) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 8264852992934283558928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 17046683712) (lf 125908377182341) (lf 125908377182341)) (node (lf 942183) (lf 738665109437841416) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3490139) (lf 11476770955) (lf 11476770955)) (node (lf 7181131819) (lf 102264782405656) (lf 7181131819) (lf 7181131819)) (node (lf 59928820162573) (lf 1004417075508805644) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 936826793187803150) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015049) (lf 878288798956634136) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816485367955) (lf 7822230222052832739358) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229322190992) (lf 130856850292846) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443547861) (lf 1044925284241702948) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954929289) (lf 954870335600754742) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 954862082686713908) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 950367285460631602) (lf 761931) (lf 761931)) (node (lf 17114718399) (lf 9002947946860493013028) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 1008885487811166224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 116562057658446) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 104462731902984) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940491) (lf 3178857) (lf 9731940491) (lf 9731940491)) (node (lf 12685025445) (lf 138548666662936) (lf 12685025445) (lf 12685025445)) (node (lf 8707854109071898132620) (lf 116011094360078) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 127554087092244) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7674638256168252850316) (lf 116561319460892) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412501) (lf 112160789856286) (lf 64324987412501) (lf 64324987412501)) (node (lf 990910679573217476) (lf 1062965521542905892) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17114783987) (lf 1071953479075741744) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959644179) (lf 524323) (lf 3959644179) (lf 3959644179)) (node (lf 138001528610987) (lf 102266795671606) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 14161526972) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 936853187238428710) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 756688302966538264) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 116007603699720) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 7674485122781442850828) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431691) (lf 3252619) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288686607) (lf 837768490630152220) (lf 3288686607) (lf 3288686607)) (node (lf 113813078204559) (lf 116010288283668) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735143) (lf 801737494051029012) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190509573) (lf 954870333990141982) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 1062965521677123622) (lf 1777875) (lf 1777875)) (node (lf 8523833403) (lf 129754989854828) (lf 8523833403) (lf 8523833403))) (node (node (lf 1288081172555055118) (lf 1135023667417153620) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 105015844192414) (lf 139650191573046) (lf 105015844192414) (lf 105015844192414)) (node (lf 6241755165) (lf 129757338910828) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 9002947950159027896362) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 104466222563378) (lf 1204359)) (node (lf 303139) (lf 684626312492679184) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 13690830912) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348688) (lf 87970057191432) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379382255801213173892) (lf 3375445) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 7379508360984463310872) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 1004380791624548364) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 792721504877281294) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 107212047613968) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 13825064988) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 12617777235) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727329300565) (lf 114361960628244) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282224791) (lf 954862082686615587) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813353) (lf 819754092523339828) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288921) (lf 122607358115888) (lf 6510288921) (lf 6510288921)) (node (lf 16980353213) (lf 103365099323428) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 129755124301932) (lf 2483200005)) (node (lf 15369314469) (lf 7527028265980833103888) (lf 15369314469) (lf 15369314469)) (node (lf 8412670170696942895236) (lf 116561655005256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 6494001586253917896712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3408225) (lf 13624500363) (lf 13624500363)) (node (lf 15771984011) (lf 1134990677303099416) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 116008006352910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 1071961174449176590) (lf 7449960523) (lf 7449960523))) (node (node (lf 114910844559503) (lf 1008913529116033048) (lf 114910844559503) (lf 114910844559503)) (node (lf 133603213598867) (lf 100066161770526) (lf 133603213598867) (lf 133603213598867)) (node (lf 696403) (lf 1004396186398179364) (lf 696403) (lf 696403)) (node (lf 139104664330421) (lf 103365234393126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118757994471574) (lf 12214362166) (lf 118757994471574) (lf 118757994471574)) (node (lf 1414197357163397146) (lf 112162266251316) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1007691) (lf 1071972721737187378) (lf 1007691) (lf 1007691)) (node (lf 2089185) (lf 855780697364103206) (lf 2089185) (lf 2089185)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 7527172381168909221904) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 139651802185806) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 104466222219272) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 3178861) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906349233) (lf 954849988058529820) (lf 15906349233) (lf 15906349233)) (node (lf 61028331806735) (lf 950367283044712462) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590604) (lf 801730896981164052) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 548892) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 9298086841542593069086) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 1004396186532397094) (lf 729171) (lf 729171)) (node (lf 16577781943) (lf 104465551327282) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 138549404860480) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150619963546) (lf 954863182198341686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1663131) (lf 127558315638888) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 846773498377797674) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869320014209030) (lf 3293509) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 900803493189877784) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1004393985495842824) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 104463000043532) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 3375485) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449485327) (lf 100059853537308) (lf 7449485327) (lf 7449485327)) (node (lf 8191291231262545068174) (lf 14161526804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 97860293378068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 83418980840616371656237060) (lf 10603749406) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11437512781245968695318) (lf 900812289283194920) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777815) (lf 950357389318963242) (lf 1777815) (lf 1777815)) (node (lf 16980599019) (lf 114361961283664) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282383) (lf 15033172035) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650796011678) (lf 1135009369000771642) (lf 139650796011678) (lf 139650796011678)) (node (lf 16980386013) (lf 1062965523690389572) (lf 16980386013) (lf 16980386013)) (node (lf 3408153) (lf 104465416257584) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 936852088397889584) (lf 90117)) (node (lf 8191210140627843072142) (lf 16912769148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 21475369008) (lf 9371900854828492554298) (lf 21475369008) (lf 21475369008)) (node (lf 794719) (lf 1071984268823871592) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 3490121) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 86871619387416) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 950357387037261832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798631) (lf 936836692819181580) (lf 7986798631) (lf 7986798631))) (node (node (lf 927828394321764490) (lf 3539325) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1360113478563840014) (lf 109955995140124) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 44535523156041) (lf 129757338238996) (lf 44535523156041) (lf 44535523156041)) (node (lf 139654017663182) (lf 12616925204) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 2080563219) (lf 878301994170105896) (lf 2080563219) (lf 2080563219)) (node (lf 135802505322675) (lf 109962437656616) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023647) (lf 122608298573866) (lf 2023647) (lf 2023647)) (node (lf 16846315707) (lf 1099009161700474990) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597579) (lf 3326245) (lf 12752224312) (lf 1597579)) (node (lf 1368227) (lf 756683904920027152) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1135020364117164096) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101206689) (lf 738678308946083848) (lf 15101206689) (lf 15101206689))) (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 792726454291169416) (lf 819738699360550936) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928820162635) (lf 1004393985764278284) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257865) (lf 846767998940528654) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389090457605750796) (lf 1008913528579162128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92484965266054652776169490) (lf 17046683676) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573265) (lf 116011631378500) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549875) (lf 747687708834709540) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846101) (lf 1144021519816441908) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542185) (lf 9297978767246163886132) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368537) (lf 950373882396278832) (lf 14564368537) (lf 14564368537)) (node (lf 1720444884832075870) (lf 936852087592583204) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 1044949475376562256) (lf 13221568645)) (node (lf 15369281669) (lf 810727102059282448) (lf 15369281669) (lf 15369281669)) (node (lf 4899528711) (lf 113263388508236) (lf 4899528711) (lf 4899528711)) (node (lf 1925351) (lf 855777396815904776) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906250923) (lf 7822347312344609701912) (lf 15906250923) (lf 15906250923)) (node (lf 130306960662733) (lf 950350790370050062) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 93469226123284) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773257) (lf 1135014318682636312) (lf 97317584773257) (lf 97317584773257)) (node (lf 8929061901273685835922) (lf 954849988058808350) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 116011094540324) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 93469226237994) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080612379) (lf 107214866481210) (lf 2080612379) (lf 2080612379)) (node (lf 105016045559963) (lf 9371900851529957670964) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810643) (lf 14966833208) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 103365233541158) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981061849222) (lf 9298077826646756917264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 139652204838996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 7674728314962298044424) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080514063) (lf 3162479) (lf 2080514063) (lf 2080514063)) (node (lf 846773498378748044) (lf 819747494782369820) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100949364644900102929432590) (lf 1071972719321268238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484325) (lf 801731996492808212) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944596496403) (lf 878300893987373086) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573477) (lf 139648580960286) (lf 134702322573477) (lf 134702322573477)) (node (lf 974931) (lf 122606687027238) (lf 974931) (lf 974931)) (node (lf 135256306680024) (lf 114359947362360) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10478164980977407000588) (lf 1008918479804039244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091067) (lf 7822347328837284118582) (lf 16980091067) (lf 16980091067)) (node (lf 6510321741) (lf 134154580099188) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 936842186350592042) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 936853187909517360) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 17046986878) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 139650460008506) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 5239505895649074839560) (lf 1843423) (lf 1843423))) (node (node (lf 92919001325701) (lf 3490125) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 7527028270378879615000) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 122608164077576) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 801717703244398604) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3441023) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477609) (lf 954873077803057180) (lf 4362477609) (lf 4362477609)) (node (lf 44535523123217) (lf 116009618112550) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 129749620293652) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893331) (lf 11275624488) (lf 10268893331) (lf 10268893331)) (node (lf 855784546461073558) (lf 8265096200508301541416) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023575) (lf 1062965521945559082) (lf 2023575) (lf 2023575)) (node (lf 1711436586065756268) (lf 8560036937906308562980) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 872488965) (lf 3260715) (lf 114361960628280) (lf 872488965)) (node (lf 10773132748219717271556) (lf 1143993478645252112) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 117111478853765) (lf 1144030862041055296) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 1098966279136378888) (lf 942181) (lf 942181))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 1044931881915941000) (lf 9297978751853001097240) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928551710733) (lf 122608298328076) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 7674638246268285353998) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015053) (lf 1135014318145765392) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816619602099) (lf 9297915704756752678942) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085524113) (lf 129756533358700) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549861) (lf 103365100175396) (lf 16980549861) (lf 16980549861))) (node (node (lf 84628054252196339615170568) (lf 918841538581725238) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11511056563710617616408) (lf 102266661453876) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777865) (lf 1071979318672736304) (lf 1777865) (lf 1777865)) (node (lf 17114816703) (lf 7674728330355460833316) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 882795696314450053) (lf 3359031) (lf 1071986466303623276) (lf 882795696314450053)) (node (lf 6912548903) (lf 102264245534736) (lf 6912548903) (lf 6912548903)) (node (lf 13893181639) (lf 138552156323916) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 8560081958509419560968) (lf 1925315) (lf 1925315))) (node (node (lf 9887797112474236461066) (lf 3309923) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12684976269) (lf 9298113859841822457880) (lf 12684976269) (lf 12684976269)) (node (lf 8707854109071898132676) (lf 950356287928270862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 12617777172) (lf 15772246187) (lf 15772246187))) (node (node (lf 6493974569610265067656) (lf 107214597963804) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64325255864371) (lf 109961766567966) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 950367284521107492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089207) (lf 104465417109552) (lf 2089207) (lf 2089207))) (node (node (lf 2080595987) (lf 13087752250) (lf 2080595987) (lf 2080595987)) (node (lf 138001394393267) (lf 139650057355316) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827019) (lf 127558314950712) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 1071947978161717286) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 22542605918217) (lf 138548129792016) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 116009886015530) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 9002947931467330224136) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794823) (lf 3228021) (lf 43432789794823) (lf 43432789794823)) (node (lf 1062952877562298508) (lf 11274616860) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131405666967751) (lf 116009482878996) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 93462246801428) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 107212987432990) (lf 46731190542357) (lf 46731190542357)) (node (lf 134153036538034) (lf 819747495453573160) (lf 134153036538034) (lf 134153036538034)) (node (lf 581655) (lf 122608298541094) (lf 581655) (lf 581655)) (node (lf 8389615675) (lf 134151156957240) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 14227767331) (lf 1302559) (lf 1302559)) (node (lf 140200551866551) (lf 9298113876334496874550) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369941) (lf 127557510348904) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 1071960076816597034) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 882803388063350834) (lf 1335429)) (node (lf 123156108132496) (lf 684626310076760080) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663171) (lf 13422362688) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 720654014831771656) (lf 1843297) (lf 1843297))) (node (node (lf 110512261177481) (lf 3457359) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402149) (lf 6715425574329711493144) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 1044957718224109576) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 104466222252044) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 107212987195422) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369129474381381648) (lf 954875276826345500) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750395921) (lf 122607358967856) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 127555966140436) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 878301994975412276) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220062870) (lf 138549740404776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 950357389721616432) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585663037532) (lf 801730897383931940) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 1099008059235991608) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 86871082516496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 1144052852273938496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 855774098280972296) (lf 942187) (lf 942187))) (node (node (lf 10403045515) (lf 3539291) (lf 10403045515) (lf 10403045515)) (node (lf 10994736881380117200906) (lf 900803493190172696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551661581) (lf 1044957718492545036) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 104466222268430) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 756688304778575896) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213615283) (lf 98966650126366) (lf 133603213615283) (lf 133603213615283)) (node (lf 1008921229322158224) (lf 950350791846445092) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443547829) (lf 1098968479770247204) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307817394313) (lf 1008913531129298998) (lf 119307817394313) (lf 119307817394313)) (node (lf 1414162721943142426) (lf 1008905279020466228) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1007709) (lf 950373882530496562) (lf 1007709) (lf 1007709)) (node (lf 140204310388927) (lf 846770199574429734) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 2617368583) (lf 2617368583)) (node (lf 100616656707719) (lf 9664200720) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165191) (lf 9298113889528636407886) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 936823494652919816) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 3211625) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879620749) (lf 139648178307096) (lf 11879620749) (lf 11879620749)) (node (lf 8707854107422429315212) (lf 122608164126734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429645) (lf 129753110380564) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7674638256168252833928) (lf 123158389325852) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339638464533) (lf 9298077834343338311710) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854716114) (lf 1071972720797663268) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577880247) (lf 1098975076840013872) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644171) (lf 1335360) (lf 3959644171) (lf 3959644171)) (node (lf 7010609527555859234970) (lf 9297996782744185028662) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056403) (lf 14966833340) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 7674728331454972461094) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 810731499300290584) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 116009215262728) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 87970325626892) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449485355) (lf 98960341893148) (lf 7449485355) (lf 7449485355)) (node (lf 131405532717199) (lf 116010422517780) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449927759) (lf 96760781733908) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801187861) (lf 1008913529518686238) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 9297978760649094119464) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 1071972720931880998) (lf 1827033) (lf 1827033)) (node (lf 8255266875) (lf 130854501482606) (lf 8255266875) (lf 8255266875))) (node (node (lf 1288081172555022350) (lf 1144030866671910996) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 139650796044470) (lf 918836583665762362) (lf 139650796044470) (lf 139650796044470)) (node (lf 8389369885) (lf 130856045232238) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 801737494453698608) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1062952878098710578) (lf 1335431)) (node (lf 319523) (lf 7526956208386795044880) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 1135019264605519936) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457315920) (lf 74770548949000) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454313395251101828) (lf 3391829) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 7822230218754297856024) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893197963) (lf 116007872135180) (lf 13893197963) (lf 13893197963)) (node (lf 1621353597059760168) (lf 87970460139534) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 44533509398541) (lf 878288798419763216) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439284441139) (lf 14227767324) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085573325) (lf 14161510560) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727329300533) (lf 130854635290644) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159239) (lf 954862082686738484) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813337) (lf 7527091336166825705524) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973286937) (lf 116011094638640) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527037) (lf 936838887815708708) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 130854635929710) (lf 4630683653)) (node (lf 99517145063557) (lf 7600815242275805528080) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 123158724870216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 747672308692598792) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 7822320290746845429784) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 116009215311886) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 7674728318260832927758) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520417976457) (lf 10200834072) (lf 88520417976457) (lf 88520417976457)) (node (lf 6863008549520194945170) (lf 9297978755151535980574) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745107) (lf 1004399484933111844) (lf 1745107) (lf 1745107)) (node (lf 9298262528114529304756) (lf 1044926383753330726) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118757524684936) (lf 13087719478) (lf 118757524684936) (lf 118757524684936)) (node (lf 11585104749883086422042) (lf 7822347327737772490804) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 614427) (lf 1098994319501459506) (lf 614427) (lf 614427)) (node (lf 2072801) (lf 7674638259462424887334) (lf 2072801) (lf 2072801)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 819747502366670982) (lf 109960827043856) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 123159530176596) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 936852085713534984) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758505101) (lf 3195245) (lf 13758505101) (lf 13758505101)) (node (lf 15906250893) (lf 1008893184392282140) (lf 15906250893) (lf 15906250893)) (node (lf 61028197556239) (lf 950373880114577422) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639757) (lf 90163711868948) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422773267) (lf 1597468) (lf 3422773267) (lf 3422773267)) (node (lf 11363716797751741530132) (lf 116558836432926) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729159) (lf 950356289538883622) (lf 729159) (lf 729159)) (node (lf 2023657) (lf 1098976176351641650) (lf 2023657) (lf 2023657))) (node (node (lf 12550627475) (lf 954873085252239432) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 12214337590) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056347) (lf 129756533588076) (lf 2056347) (lf 2056347)) (node (lf 3293449) (lf 801734195918815274) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014209028) (lf 3342661) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061861) (lf 954846689523630104) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668971721) (lf 950352988990685192) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 1098955282677137420) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 3391869) (lf 113810124955783) (lf 113810124955783)) (node (lf 2886000655) (lf 918834384642424860) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125297806) (lf 116011630624788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 103366038798356) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 13087522846) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 954855485616947240) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728711) (lf 116009885696042) (lf 1728711) (lf 1728711)) (node (lf 16980598971) (lf 129755124072556) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014032031887) (lf 15033983072) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196298398) (lf 109963645616186) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14832804045) (lf 1071972722945146948) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 936845484885475376) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 1062952877964492848) (lf 90119)) (node (lf 8191210140077751713934) (lf 16912449603) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926222979120) (lf 123157785346106) (lf 175926222979120) (lf 175926222979120)) (node (lf 778319) (lf 1071986467847127148) (lf 778319) (lf 778319))) (node (node (lf 84122371432581) (lf 3342667) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 6641584554839210524696) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 116007603994632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 7674593209172499939340) (lf 6912794663) (lf 6912794663))) (node (node (lf 927828394321764486) (lf 3359103) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1360147563826987022) (lf 116553870213148) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 53331750412365) (lf 130856044576788) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017630414) (lf 12751142932) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 2080563207) (lf 918841537642201128) (lf 2080563207) (lf 2080563207)) (node (lf 100617327796375) (lf 7822338313941447966760) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 950367284923760682) (lf 1826967) (lf 1826967)) (node (lf 16846250171) (lf 6494001601647080685604) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3162407) (lf 129754989428792) (lf 1597587)) (node (lf 1400995) (lf 79169132396560) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 1008922871206674496) (lf 125907840344261) (lf 125907840344261)) (node (lf 8302034753247350751392) (lf 792721504474628104) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881915957412) (lf 7379517368183718068248) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921869) (lf 950352989259120652) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257833) (lf 846770197963816974) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389090457605750792) (lf 9663963152) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319406406334308386) (lf 756691603112132638) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085556937) (lf 116012436684880) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662549) (lf 792723705108496420) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330428896601853558792) (lf 100066497396790) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 9371765743541136310324) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272265) (lf 1044957720908464176) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563640414) (lf 1062952877159186468) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 1062963873886077008) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 98965710602256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6912860231) (lf 116561923440716) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 7674611221371986198536) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932933) (lf 3162467) (lf 42333143932933) (lf 42333143932933)) (node (lf 12684976293) (lf 113259898847256) (lf 12684976293) (lf 12684976293)) (node (lf 121510062301325) (lf 1004393985898496014) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846282987) (lf 96767761055764) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817673) (lf 1144021517937393688) (lf 114909770817673) (lf 114909770817673)) (node (lf 1482805) (lf 1008893184392560670) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 122608164306980) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 103365502828586) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946378259) (lf 1008913531397734458) (lf 1946378259) (lf 1946378259)) (node (lf 138001528627387) (lf 123157382692916) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810635) (lf 116011630624824) (lf 1810635) (lf 1810635)) (node (lf 3252619) (lf 104464745168934) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 113259361976336) (lf 1384489) (lf 1384489)) (node (lf 99135754527523827993837576) (lf 138553498501216) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 8560226073697495678984) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062952877965000868) (lf 92363272028188) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100949364644899552838074382) (lf 1071979316391034894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 91263223513108) (lf 15906676941) (lf 15906676941))) (node (node (lf 46730922074131) (lf 819744752982736926) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702859460773) (lf 7822230227550390878248) (lf 134702859460773) (lf 134702859460773)) (node (lf 679959) (lf 116011094556710) (lf 679959) (lf 679959)) (node (lf 2056315) (lf 127554087092280) (lf 2056315) (lf 2056315))) (node (node (lf 1279072873654468628) (lf 13691805772) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 16980091061) (lf 113261912113206) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 116011631624260) (lf 8389402717) (lf 8389402717)) (node (lf 3293453) (lf 1098971775351849002) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1044939578966605872) (lf 1106053)) (node (lf 123705863905425) (lf 17046683715) (lf 123705863905425) (lf 123705863905425)) (node (lf 614467) (lf 918844280247222336) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 720652915320127496) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370117) (lf 3359055) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 7822176175558769311768) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231115) (lf 122608298295304) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 9002812825677532119052) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854093) (lf 3473791) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 1008916274136809500) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412305) (lf 122606687879206) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 134148203675668) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671562903) (lf 13087604776) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161190) (lf 116559507521576) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002143725928598) (lf 1071972721200316458) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1711436586065756252) (lf 792723698129174564) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 130854635290680) (lf 1409359877)) (node (lf 10773348927599102173218) (lf 6198817656675055681552) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125908377247941) (lf 15033172032) (lf 125908377247941) (lf 125908377247941)) (node (lf 827459) (lf 6125057697579801018376) (lf 827459) (lf 827459))) (node (node (lf 5033517067) (lf 3391835) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 837753097870065688) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1004410478438940684) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638012073) (lf 103363622928398) (lf 15638012073) (lf 15638012073))) (node (node (lf 114908697059469) (lf 1144021517400522768) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617462112403) (lf 810734798640676894) (lf 100617462112403) (lf 100617462112403)) (node (lf 1008921229322191048) (lf 130852622024787) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980549845) (lf 104464611803172) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330573028832560988168) (lf 954863182198259747) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511025036863824265240) (lf 900818886352961588) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564270233) (lf 116010422566962) (lf 14564270233) (lf 14564270233)) (node (lf 17114783983) (lf 8560226089090658467876) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1105927) (lf 3424567) (lf 8707800059272789360708) (lf 1105927)) (node (lf 3691307015) (lf 900799095143661584) (lf 3691307015) (lf 3691307015)) (node (lf 15503794375) (lf 139651667968076) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 7674647250169005228040) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474035109892) (lf 3342691) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 15906349227) (lf 123155503644696) (lf 15906349227) (lf 15906349227)) (node (lf 8117504253868195217548) (lf 950357387439915022) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 12751994900) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674566190327676371080) (lf 10939269148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 29140480991253) (lf 9298059819944828796958) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 1044951123033391140) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023655) (lf 936845490254381104) (lf 2023655) (lf 2023655))) (node (node (lf 2080595979) (lf 109964249595968) (lf 2080595979) (lf 2080595979)) (node (lf 105015911276715) (lf 837769590544482358) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 129756532932664) (lf 2056415) (lf 2056415)) (node (lf 3318163) (lf 104466222465062) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 139647641436176) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 1004379691844468744) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 720654015100207116) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301854223) (lf 3277173) (lf 5301854223) (lf 5301854223)) (node (lf 1062952877964951692) (lf 1134999473395925020) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912858267791) (lf 116009617113108) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735147) (lf 936842186350477332) (lf 8523735147) (lf 8523735147))) (node (node (lf 46730922074117) (lf 900827138461597726) (lf 46730922074117) (lf 46730922074117)) (node (lf 134152566751396) (lf 7527091329569755938856) (lf 134152566751396) (lf 134152566751396)) (node (lf 974871) (lf 950367284655325222) (lf 974871) (lf 974871)) (node (lf 8523833459) (lf 12752224416) (lf 8523833459) (lf 8523833459))) (node (node (lf 10551960965571011592206) (lf 14227767363) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866527) (lf 123157516910646) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 127558315655272) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 7674728333653995716650) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1062947375842525234) (lf 1597573)) (node (lf 1008894837821472912) (lf 6198790635077291409424) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 1144024264971190336) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 6493893499862860808200) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261243017) (lf 3539279) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 6862999526919656341528) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 1062965519663857672) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1062952875548573708) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398543) (lf 116561319460899) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879653521) (lf 13690830876) (lf 11879653521) (lf 11879653521)) (node (lf 53331750363153) (lf 116010423418930) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329415253) (lf 129754989428756) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159251) (lf 98966985769012) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 139649252048936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 1004400585250062384) (lf 5973385241) (lf 5973385241)) (node (lf 16980549821) (lf 846774597486788644) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 2483134469) (lf 3522863) (lf 107764891746372) (lf 2483134469)) (node (lf 12148088997) (lf 756683906530738192) (lf 12148088997) (lf 12148088997)) (node (lf 7822338331541218279556) (lf 112163608428616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876611) (lf 7674584199774221926408) (lf 876611) (lf 876611))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 954846689523925016) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 1062972117002059788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 1062952875682791438) (lf 7315742795) (lf 7315742795))) (node (node (lf 97317584773263) (lf 878301993096364056) (lf 97317584773263) (lf 97317584773263)) (node (lf 102816619585683) (lf 819741997895434270) (lf 102816619585683) (lf 102816619585683)) (node (lf 1008921229187940496) (lf 1004393987374891044) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443416757) (lf 792724804620124198) (lf 16443416757) (lf 16443416757))) (node (node (lf 87971199107208) (lf 12214255651) (lf 87971199107208) (lf 87971199107208)) (node (lf 1414197357163462698) (lf 12080119860) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 761883) (lf 1044951123972915250) (lf 761883) (lf 761883)) (node (lf 9408965512754617893054) (lf 792724797640802342) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 1134986279256588304) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 123159127523406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 1044909887320424456) (lf 7315726437) (lf 7315726437))) (node (node (lf 13758472331) (lf 3228009) (lf 13758472331) (lf 13758472331)) (node (lf 15906250917) (lf 756691601501437980) (lf 15906250917) (lf 15906250917)) (node (lf 8707854109071898083468) (lf 116011228577806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441399517284) (lf 130852622024724) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1204243) (lf 286748) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 9371864810638310735902) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098997070630109380) (lf 1071979317867429924) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 97867272749106) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579283) (lf 548928) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029098) (lf 918834384642506806) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728667) (lf 116011631607876) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 8560226090190170095654) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 819738698689249304) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 1004392885984198664) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 801717702841499660) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431687) (lf 3187075) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288653839) (lf 1008905279020367900) (lf 3288653839) (lf 3288653839)) (node (lf 131405532684431) (lf 14160429076) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 104465416192020) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840614172431630340) (lf 10603487262) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437233557518980268054) (lf 837761893963087912) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1777863) (lf 1098994318696153126) (lf 1777863) (lf 1777863)) (node (lf 17114833147) (lf 134153036365940) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 15033172003) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196298398) (lf 954865381221597242) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101305045) (lf 130856850538606) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 9002812845468741419056) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 9002893911361545863218) (lf 1597575)) (node (lf 352291) (lf 83572547584016) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1144026463994478656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 104462731608072) (lf 15101305041) (lf 15101305041))) (node (node (lf 7379454317793297612932) (lf 3424597) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 8264952076524132401176) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772246155) (lf 122604941901836) (lf 15772246155) (lf 15772246155)) (node (lf 13282128667113555558440) (lf 936836692953399310) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398537) (lf 878300893047848976) (lf 44533509398537) (lf 44533509398537)) (node (lf 30240126951443) (lf 1135023662652096540) (lf 30240126951443) (lf 30240126951443)) (node (lf 114912858316945) (lf 14966816928) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727329169461) (lf 1098986069003108372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 7600878312461798129716) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 122608164405296) (lf 15101272277) (lf 15101272277)) (node (lf 9335178535360133824700) (lf 1044925280483213348) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 134153170813044) (lf 4630814725)) (node (lf 125906229469349) (lf 8264898028930557345808) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 855775197792616456) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 11879669925) (lf 109961363914776) (lf 11879669925) (lf 11879669925)) (node (lf 130305886871749) (lf 122606285078542) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 8707800029585975410702) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697043081) (lf 10939990040) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061901273753084066) (lf 837756396404949022) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728707) (lf 950357388916310052) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 1071947981517602854) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711134344) (lf 1135014320695902262) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104749883086422042) (lf 8265096207105371308084) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 14161510456) (lf 1007643) (lf 1007643)) (node (lf 17047716064) (lf 8560081975002093977638) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981128999074) (lf 7600977371862391160848) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 9298167936022699835476) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1062952875280138248) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758472325) (lf 3244397) (lf 13758472325) (lf 13758472325)) (node (lf 12684927117) (lf 10603446300) (lf 12684927117) (lf 12684927117)) (node (lf 100949364644900102929465414) (lf 1004417075643023374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484331) (lf 103365099159572) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013723795) (lf 138551552344092) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751741415444) (lf 9371900839435329765406) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 974937) (lf 1004399485067329574) (lf 974937) (lf 974937)) (node (lf 2007273) (lf 12617777208) (lf 2007273) (lf 2007273))) (node (node (lf 12550627467) (lf 13423370312) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1135007169977516086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956932425629850) (lf 129757338894444) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 9002812842170206535722) (lf 3326217) (lf 3326217)))) (node (node (node (lf 84122371432583) (lf 3408201) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786647049) (lf 10200776728) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 1004396184519131144) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 792721504743063564) (lf 7449944167) (lf 7449944167))) (node (node (lf 711647915559436422) (lf 3416479) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449436199) (lf 12214255644) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092566125265038) (lf 116012436029460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696983758) (lf 882803388063301652) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080579607) (lf 1134996726899245086) (lf 2080579607) (lf 2080579607)) (node (lf 11437512781245968597014) (lf 1008898681950699560) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2023635) (lf 116011094589482) (lf 2023635) (lf 2023635)) (node (lf 17114816755) (lf 134153170583668) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191075032088930599054) (lf 1135030264486920288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926222979120) (lf 112162668904506) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353237) (lf 1062965524495695952) (lf 16980353237) (lf 16980353237)) (node (lf 3490073) (lf 1044931877552980016) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155655) (lf 3473693) (lf 1071960077219250224) (lf 155655)) (node (lf 88521357598865) (lf 16913031292) (lf 88521357598865) (lf 88521357598865)) (node (lf 175926222979120) (lf 9298167921729048674362) (lf 175926222979120) (lf 175926222979120)) (node (lf 1040479) (lf 1099008065611399276) (lf 1040479) (lf 1040479))) (node (node (lf 92918464454789) (lf 3391821) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061833) (lf 6715371531134182948888) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769480) (lf 122604673761288) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108203214782563847118569510) (lf 7674611223571009454092) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 927828394254614662) (lf 3383707) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1360147563826954254) (lf 524316) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 44535523155985) (lf 134154579509268) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144045712696983758) (lf 107756703383572) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 954870334661230632) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 112161460944936) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 950373881993625642) (lf 2023623) (lf 2023623)) (node (lf 9372081034555501134010) (lf 747687701855387684) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 130854501072952) (lf 7158066364012550996100)) (node (lf 1466531) (lf 9663905808) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 14227767360) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 87970057486344) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 1044928033423917192) (lf 7822239225953552613400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551710789) (lf 122608164110348) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241481) (lf 846773496498749454) (lf 15638241481) (lf 15638241481))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 7822176178857304195102) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724066449) (lf 122609506451536) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662517) (lf 801730904363253796) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573011789929414664) (lf 107214598045750) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638497305) (lf 7600896326860307644468) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843417) (lf 1062965522348212272) (lf 1843417) (lf 1843417)) (node (lf 14093884496544902529118) (lf 1098981674178215972) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 1071971073140834384) (lf 13221601413)) (node (lf 1368103) (lf 819734301314039824) (lf 1368103) (lf 1368103)) (node (lf 5302181895) (lf 123158993305676) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 855780695350837256) (lf 1892547) (lf 1892547))) (node (node (lf 9887580933094851559428) (lf 3195235) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11476967565) (lf 8265096191712208519192) (lf 11476967565) (lf 11476967565)) (node (lf 130306960629957) (lf 950352989393338382) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 97867272699924) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559497) (lf 107212987154460) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638579237) (lf 10603724830) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 116011228758052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 1098971778305130538) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378251) (lf 12482723875) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648939) (lf 9298167918430513791028) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056413) (lf 116012436029496) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 936839987327336486) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271623) (lf 3440961) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786663461) (lf 116557896908816) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 139653010145376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 8707800026287440527368) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301739535) (lf 3482023) (lf 5301739535) (lf 5301739535)) (node (lf 1062946280492531852) (lf 954855485616750620) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131405666967755) (lf 1098994317085540366) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980484301) (lf 103365233393684) (lf 16980484301) (lf 16980484301))) (node (node (lf 46731190509587) (lf 878301993499017246) (lf 46731190509587) (lf 46731190509587)) (node (lf 103366241173668) (lf 98967321215016) (lf 103366241173668) (lf 103366241173668)) (node (lf 778263) (lf 122608164323366) (lf 778263) (lf 778263)) (node (lf 8523849851) (lf 129753110380600) (lf 8523849851) (lf 8523849851))) (node (node (lf 1279072873654468620) (lf 13826023502) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138551150198964) (lf 8265096208204882935862) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321693) (lf 116012436930640) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 104466222497834) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 8560226095687728234544) (lf 1138821)) (node (lf 88521290481808) (lf 17047249022) (lf 88521290481808) (lf 88521290481808)) (node (lf 1614019) (lf 927851479636181056) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 6493884492663606050824) (lf 2089183) (lf 2089183))) (node (node (lf 92919001391241) (lf 3408207) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824421) (lf 92369177608216) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181295691) (lf 950373879711924232) (lf 7181295691) (lf 7181295691)) (node (lf 15638257831) (lf 104463000338444) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 3506559) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477585) (lf 13422362652) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 116009886548010) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 12752224276) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 1135014319756378152) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161174) (lf 123156577386536) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 1071979318270083114) (lf 1777753) (lf 1777753)) (node (lf 1711436586065690716) (lf 7674638258362913259556) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 1098986069003108408) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 711647910256951312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747289221) (lf 16912449600) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 6493992579054663139336) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 3959775243) (lf 7822257240352062128152) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 950373879980359692) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 104463134556174) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417992841) (lf 107212584484888) (lf 88520417992841) (lf 88520417992841)) (node (lf 133602945179827) (lf 7600869293167915466782) (lf 133602945179827) (lf 133602945179827)) (node (lf 941365585509941392) (lf 130856044986478) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549813) (lf 936838893184614436) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330573028832560971784) (lf 954863182198366262) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511056563710483300376) (lf 918833285130879028) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777817) (lf 116011094655026) (lf 1777817) (lf 1777817)) (node (lf 17114783935) (lf 8707800041680603316260) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1006706695) (lf 1006706695)) (node (lf 6912663591) (lf 927820693310537744) (lf 6912663591) (lf 6912663591)) (node (lf 13490512007) (lf 8265096221399022469198) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 9002812823478508863496) (lf 1990851) (lf 1990851))) (node (node (lf 9887797112474236461060) (lf 3539303) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15906201741) (lf 9298167903037351002136) (lf 15906201741) (lf 15906201741)) (node (lf 8707800064226900869260) (lf 116008006647822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 107762877497364) (lf 1941613) (lf 1941613))) (node (node (lf 7674638247921714299016) (lf 116559171977244) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412517) (lf 9371846796239801221150) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 1044957720103157796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 1044931881311469616) (lf 2023607) (lf 2023607))) (node (node (lf 3959676955) (lf 116561319460928) (lf 3959676955) (lf 3959676955)) (node (lf 105015911211163) (lf 7527109351664846848054) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826971) (lf 130856044576824) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 1062952877293404198) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061863) (lf 711652306021744664) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035271) (lf 950337595827666952) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 6493893502061884063756) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 3342709) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288686631) (lf 819754091852234780) (lf 3288686631) (lf 3288686631)) (node (lf 131405666967695) (lf 116009885581332) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438291535) (lf 1098971775351734292) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801155093) (lf 918841536971112478) (lf 46732801155093) (lf 46732801155093)) (node (lf 134153036538020) (lf 7822239234749645635624) (lf 134153036538020) (lf 134153036538020)) (node (lf 103367511432038938879508502) (lf 1044951123167608870) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833451) (lf 114361827065936) (lf 8523833451) (lf 8523833451))) (node (node (lf 1288081172555055126) (lf 14228676692) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 140200551833759) (lf 138550679928886) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 129756533604460) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 8707800044979138199594) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1098976173398360114) (lf 1138823)) (node (lf 123156108083344) (lf 6641512492847125954576) (lf 123156108083344) (lf 123156108083344)) (node (lf 46734412161093) (lf 954875276826345536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 7674485120582419595272) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 6198790635083801870468) (lf 3211601) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 810731500105793560) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758980235) (lf 1071972718918615048) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 747685508603494414) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175837705) (lf 878285499884830736) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879645328) (lf 1135019264605519900) (lf 11879645328) (lf 11879645328)) (node (lf 12396576851988690042896) (lf 14161281080) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 68727329415221) (lf 134153036005396) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671546503) (lf 107214463828020) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558581) (lf 6863008549512073887796) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 116010288349232) (lf 6510288969) (lf 6510288969)) (node (lf 16980484285) (lf 9002812838871671652388) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 114361961513040) (lf 4630618117)) (node (lf 11342749829) (lf 7379454313390888255504) (lf 11342749829) (lf 11342749829)) (node (lf 8412634141899923931268) (lf 113263120072776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 8560027915313891016712) (lf 942147) (lf 942147))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 15772115115) (lf 10201071640) (lf 15772115115) (lf 15772115115)) (node (lf 100344237589254090412032012) (lf 1071979316256817164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 1071960074937548814) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817679) (lf 954870333587488792) (lf 114909770817679) (lf 114909770817679)) (node (lf 133603213631667) (lf 7822239229252087496734) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 950352990869733412) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 91270202982438) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972865490711134344) (lf 12215148598) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414197357163462682) (lf 109963242962996) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 679963) (lf 1062965522482430002) (lf 679963) (lf 679963)) (node (lf 2089213) (lf 846773498109362214) (lf 2089213) (lf 2089213)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 11208302727) (lf 11208302727)) (node (lf 127004935774343) (lf 1143993478645547024) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 138552290541646) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1098953083654176776) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940485) (lf 3342697) (lf 9731940485) (lf 9731940485)) (node (lf 12685025421) (lf 86865713807388) (lf 12685025421) (lf 12685025421)) (node (lf 1695823) (lf 122608298344462) (lf 1695823) (lf 1695823)) (node (lf 1639370194860933196) (lf 134151156957204) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1543675923) (lf 1335324) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 113260301500446) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 950352991003951142) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783927) (lf 103366039699506) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579275) (lf 1597504) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029082) (lf 927841584031465526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056395) (lf 127557510332520) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 8707800042780114944038) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 83567178907672) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 950350789967396872) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 76969572204556) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449485351) (lf 12080021532) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092566125297862) (lf 14161510420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538450182222) (lf 1098975073886666772) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 83418980840616371454885892) (lf 10940039198) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437512781245968695334) (lf 102265856147496) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2023641) (lf 950356289807319082) (lf 2023641) (lf 2023641)) (node (lf 16980599027) (lf 107764891516996) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521357582479) (lf 15033720928) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650796044446) (lf 12482773050) (lf 139650796044446) (lf 139650796044446)) (node (lf 15101305037) (lf 950373883738456132) (lf 15101305037) (lf 15101305037)) (node (lf 3375385) (lf 103365904629808) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 9002947954557074407474) (lf 1204363)) (node (lf 417827) (lf 9297843639466133225488) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 954876376337989696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304993) (lf 936823494652624904) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379454317793767399558) (lf 3473749) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 98966247473176) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 122606285062156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621353597059530792) (lf 1071944681774759950) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10035244958226898321416) (lf 878301992559493136) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 32439284424723) (lf 15033171996) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085573321) (lf 12751994963) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724936101522781798452) (lf 1098992666072973332) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31337759301653) (lf 1135014320561684532) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 8264961099116549947444) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 116011228856368) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 1098968476816965668) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 936856487249707076) (lf 9463472261)) (node (lf 12148056197) (lf 92368640737296) (lf 12148056197) (lf 12148056197)) (node (lf 5302198343) (lf 138551887888456) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 7674593206973476683784) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559947) (lf 3490145) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685025451) (lf 7822338305145354944536) (lf 12685025451) (lf 12685025451)) (node (lf 130306155323589) (lf 950349690858405902) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 8781587005880947834894) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773261) (lf 10201096216) (lf 97317584773261) (lf 97317584773261)) (node (lf 8929043885775664726162) (lf 102265185058846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 116009483042852) (lf 1990867) (lf 1990867)) (node (lf 8523800691) (lf 1098969579281874982) (lf 8523800691) (lf 8523800691))) (node (node (lf 118757994471560) (lf 1144021519950659638) (lf 118757994471560) (lf 118757994471560)) (node (lf 105016045559987) (lf 116560312827956) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608356753915930) (lf 14966816824) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 801731996895559718) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 1035920284480454790) (lf 8265060158517142978576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 9371954912317672259668) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 936853185225162760) (lf 7315693605) (lf 7315693605))) (node (node (lf 918813498284261508) (lf 3309933) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15906349221) (lf 1134993975837704220) (lf 15906349221) (lf 15906349221)) (node (lf 100948774286038799349235726) (lf 1044951121556996110) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726093) (lf 936838887815544852) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 139651063988252) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 123155906297886) (lf 103915996995749) (lf 103915996995749)) (node (lf 729111) (lf 950357389050527782) (lf 729111) (lf 729111)) (node (lf 2007257) (lf 12751994936) (lf 2007257) (lf 2007257))) (node (node (lf 837756402512576650) (lf 1135017070347386952) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685107381) (lf 109963377180726) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 130856045215854) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 103365501976618) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92918464454791) (lf 3424585) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128485) (lf 1134990677302804504) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 950356287525617672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 87970325921804) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600770206283894702214) (lf 3441021) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449436175) (lf 102258876825628) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092016033906830) (lf 127557509644308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654017663206) (lf 1062947375842476052) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1677910023) (lf 1135014319085289502) (lf 1677910023) (lf 1677910023)) (node (lf 105015642841255) (lf 11274813480) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 122608164356138) (lf 1728663) (lf 1728663)) (node (lf 17114816747) (lf 936856485370658884) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843104918) (lf 1144037463741677664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222979120) (lf 113262180548666) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353229) (lf 1071972723750453328) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 1098975073886732336) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p34238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200e47e8802a19b1b8c862c401213f203484cc90710c539a60c88e678eae0e3a72fc7670f19396e0f28e53901a392648388009c8b063482d4e3f8c16426271ac1d703fd08be01e822e9c2f17ec21185509c231b2437f48d184461a5446847c58e9a1f120afc6490c9a057c1a047fd91821ff2647c83910311bde37b8e49219a1bdc11387c11cbe0dfc8599093191e0aec70b8e4505fe39a4349825d21c20aaa647c05d11c60aac12d48e38d1e43aa3e6c5ab0b191bde72d86f71cbe0efc3e6881d8b5e06ea3e6c18d07020fc237bcc8f1c7e207402e87cd0dee396a413c68f052e39aa3e6ce53044e1f0471a826505061f3412f46f785ae38443e08e35006a0b64733865f043208bc40c88f51cbe43b472282d91cce1adc3e08e3504320b5c70880a7104e0acc1d888e3191e38fc40e805d044e0dfc12d826307e60c54322867b0d261e7c1a18e69003e1bdc26b8100903b323c71f881d21da391470b82ff1cbe39a434990ce991f43b47228e5f213e323c71450b1816e13c407e805b0b19387e40d88f710a9207640e8e1105ae396a40ec81d21ce399a40ed0ed0f8202f436782eb218a43b472287c1017a1b3c175881d0c92089c1a18e291cbe0dfc71f82fb1c2e323e09a90b0903b1f0471a865f014e00d43588e530432004470f8353046638a440c881d11ea23c441388dd05660ec464783e7065a42cc71f82fb1cbe385c731c1f907e1323e3e08e350cbe1ac4325863d191e1e2436c84a10966436473185fd086e167c3ca8552a1eb17d42a950f38e9e43c62d586ad0ec543b615f8e5aa1b3128425990d8a1d3102c259842090f322d443c50e785b2396a865c44f004d42ee2058545083d42ce11386430c92098c00c8342a127089c00b801f04c619141a14e499c92089c71f82f521260bdc70b8e691cbe02d485d46d58d661b52726c0a5021a031a477c59f0b19234603182608f8b1a542c647c1a166234487490cb1c9a39147248e5f06e20bc470b82f31cd208743e090e71cb60ec416f82dd1cce384435b80a7056620a43e2883b2186387a3e8c7d111dd235647888d4a1d343a44688e452166392411090eca1df07740ed8026a1db0bcc1788e691c2e1a4c875c05d04c543a646890b321251f8647b87e08f7f1efc00550e79c5243960fc87b107ed438e0ed83d6a1c31a2486750df84360dcc19248eb91d6132647888dc8877103c264843a898f102c3308545084112f626384bd0bb920e647a88388fff06b43e9c7d30ffd43763d883f2a1b7175c26850d98876398a86bc05f0b19434e207843a91db018c2c648778d121aba3e4c70910ee1f2447687209cd7017412f4e6584b6097400b864305751f363478e648f83394c3e08e6b06ae387a3e0c8d121a639343e687c107620d1485982210e16432c19e50c78f2a1cea470c7d111c1209647a88248f9b087486347c18f820b7c72d47c18f821f3286ac221009219e412247e58cb6102c01b84b308421c7436c47cd8f9a39ac70f83571ca51f367338345044219dc1228029008a01247088e631c3e1f3435b90c68f9b399c32e84b308161b5c46e88df0f8a1f3443a87e5084205cc06680a7218d236646c86d6919b18e43e888cca1a7394c1a48e1ea1a3104402f84f50d2211523e0c7c11c3d433e3d886fea19b431472d46bf8dd21afc36085dca197424c1bf8e5ea193066c1c947c18f82431e72288d1858a396a3e0ce5304ca42cc1ab8e5b1cd60b7416f8e111cce029c35b82b3104e1f0446888d9218e0a4c73286550dae12842598e63217e115c34f50c78eba0aa2862c3bf1cbd430e0ac8322907b1f2441e50c1907223d442947dfa16e1f7a85fc40f009219e421b50bd881e012433c8438a1770f3438250b98b4215523f9c1750f9a1fca85bc8f5104d42d633f869a89ab15e43b144cf89aa171426750b385a2396a858c1f9041d42be46f90ad916a1f92855c7e3215323c443a50a78e160d02852c8dd214723c440e50a18cbe00e411948718fbe21c406681730841427e17d8e1691931f144648638a13b1b5c41388f511b1426e33e869aa13317d42ce8624a12f1fa4721c907101904162b7881111e6229a081c103002e041252dca5b1c8629842818a6494b7296c61a8507186d390e288850b188538f67218e3d05de391a84ac6930d7a1c1a440c8e71101424e71f8e4905de3912848c60b0b4a14ac312508f8c1614ec2ce858ca11b09cc1338e36a117182c28d849309f141ae306906a88ef11dc235858ca1131b243804ca9995232ac2c6508787b642163c287830ca1420e82f82050913075c0134483891215d424146c58d8e1b142ee50818b5a06ea83fc5ad037941f645c86a191fa226a34fc6a10c4e1a7a83dc1d7017541e62f6854903c641de44e88f3100941d62f381e30c2a41ce401907191fa22e2837c48d096d159e2b685670f4141b6306844b0926146427c506b889613f2834c44b0c16147c27c50678ef61e72832c7810e1e0d02382c6c905751c0e38286430e05418e40689070fed41862d781bc912f1e84439c8151182243a0dfc1c9076d06d60df857903690f5643988f7112d0f4e1ea85db07a5417e0c981d50409417637c81008dc718240e190528dbb1b743718650a0b707640ff5059872e0c6c1bc505786360d6a82ac6030b22178430b5053830e07ba828c5e30a2612da827c219045d) (ReplayFast.packedGroup 6 0x21d2927c5f322d143ee38e90faa49b070c8c4488b9182222a887c5390be6443a925c8a1120149263b385f30f1943e630190f891f723f447d878ca48f06440dd510f8f1a05cc88751218c064482922c0ef01e6009a406c907101a414a87dc5f321f5490e0c691b88c2f180c30b5167a2ce0692920c2092251391630582091c8948fe304817d03dd48f62f6816b22d148ee8c781ac87ff42641ff523990c6100a91bc7790eee194243fc8f310fd152629c816b22d241dc2a45235a3220692919c3fd241206b23fdc7fb11e6219c2005231918645a4405c86f1015467e2cc919e920b06341038091036d1e864838607120a1e828f8c39d23e1467e0e485e70c061dc48cf8616907723c441d522f900a463c0d2522d920e2414915c771225548a62f38771039245168a2855f0aba225a8bdc611089614848bd47398b461ce2913c771244b181c3d0522381b2009a910c5390a91487e06181e6a43b05ac880521b90062192426c81111e621348f75219911a1fa28efc5f123bd485e1069090a34b16848d251fb87c247ea87dc17321f548560b981e4a4270d440f247cb801622d43e551fd87d647f28fbc5e70386468630491a08e731ce48fb521187461002907c6670ca148060be81a88aa714ec2fe8552a0a71824829514d8be24802450c8c111411fb643787ec911b241c44641af8ef60f848a641a5835e157c0d2520d8b7a16cc0f2520b835248268c78866a34b14ec8d252078a1a179c301848d24061fa43f5890711ce223445e84df0ab61852902c55f0aba0df22a7c53b0a9d480e06185070245385e29d8e16a403030c0f451ff830246528fec32b1cd147ee195872f06d5469639691a49f7309247dc51f990c610128e0c595238147de29d91a4a3eb063410381b8a3e71a3c3b1483590de20d28f8c30b080d47be124837c9067239c41951ed855a0f6a8f5c16b03c9460e3049182a13f05f4200909f222145ce304830f01c645cc20151e9a22621928f3c5f302d246b48f2d1650351225e3038896a23f181c88f51e38c2206640ec8204a3c307248d651df8186078a8dec4930bb90e3630185e50ece46f21c5c38b0b160e328eec8091182240244bc89703dd476e0c891d98b4606e2894c6112251475e2778102a3ab426420151d387d644c28e8c09120fd473e0e490d8a39b021403e802690b723f442d51cb8a72105c2a3484b920e212a452c907114a15ba8e4c7510eaa1942862d0c522e9471e2de912a8aa7168c2a9486d90de21b28e2c90d1127239c44951c380de06b28dfc609237d47060b581a8a31318248c451bf8bce185c45b8907101a414a8dec7a1226e185a8ddc31b037d46e630883ed20b546de195836aa36b0d5c0d351b38a7e17728d8c68f0d5d46be3b3912aa35b05a40f250fd80de069a724c1c30ece079472490fca35707947248904a353075401351898ece462482951a78b2e145430a51a58bfa154a890c5e7224143663b8919e917f218c43589071182203445f90d8a347169c87ac53b21e9467e303919ea34344840be88c303de205e4378816a33f22dc45f890711822164482886b07721e8c8cec2f30805466e2fb85290c4946661bc919791e621328cac5e70b3244848c9c1a9232322ec8c7c8f30ff546363a687490ca1462e3b89175231321cc89551878ade1fdc48388a4a30b218c43589071182203445f81ef0b6a185a8c1d0c503dd447688e912aa1334264482516b8c0e179c8b55147a28e20328c0c4ef0e0145fe3bf877d0ca144ee29f877d0e2142e629d90b8902b205489d8402a00f0bfc803517d8c1e1e041f687b4a2f703dc27c51798a7617ec2a951778a76154a2a7c4230a9d3d067a88f4105fa3cd28bac187222145ce43590e703e145c605e81e6a2df14ec2a7516d918222fa8b5c599227e185a8b4c1c903c9459e0f2916590061fe28b1c1c302fa396c0f75063a0c606a28b0c17d222102860cb844f0b19027e04f800d0141457e1878402a2bb0e7c200515b873e10128acc30f07f9455e30480e303e545560378462a2a71c9c3998650a2a305ac87dc53921f5453e3b5878ca29b0cac1eb514b8b5e06e28a4c39b06f145163039144a28f241c45b50fd8c0e43f28a2c617116e241c87ec80d120a43f287bc5af21ed446e303911aa287075c07781fca203165429c910090a321bc4285141a0aa44fe200913d917e44ee460886aa25f178489751398ece41548959137916e44d64838904a2671d3c0cc913186560e3a897c16f220944b60ec861120b60f5c0c98199067d43fe2f990fea257181c3a287a0a2530fa40cc905aa24f0e9420051258b6a1e32891c6070c2e15743d051218b32185a88fc7a1223b241448388630801446e2f28e5f220623ec2ae88fd1172185a88cc1cf0ed618240c3831b076e216c47e880f03dd445e3a29102a22b112c243511391fa23ea888c609039e07ba887c8ff113a152a886c8b920a9442e45088c112021e32884c78d20e2415244ec8f31139441e2f691058a7216442a5907d20a9440e30387671cbe1e8447d88fd121144062a581a91137226c47e87f8a1ff181c3b38e5f11f623f4407890921fb07bc2b687a0a1f7152c44e88f3100a079287cc78d0c2e41c683888faa1ef06440dc50ed8a761cc43628650a1d71c4c3c6472b8e461cac32850e79182205286cc6170abe07ba867d07303c9)) (q (ReplayFast.packedGroup 6 0xcac9a3c78107ad4d162dd84b8a68703940f6534190f6208a99fc6fb0df2194299ec671086d4cee0e181eea67311542c653378e6a45da99ac76b10c14cce367841509a54cc64008e43111a4bae97581eca65f038c0f8532d9c8607c2995c67508654ca61db932790be240a992c87520e6185a991d16d0c2d4c863c087b4a63f01940de531d832206f298dc44b09ed4c6645c92919006444c94853178b7212e298ad16d0c310206040818f10394c4e2468860a623011c21a530f8b1606e2986c5d909a14c2e21f9274a61317842c8850f082e4a62983c0f5004d4a6e94d854aa60b10e433884d0a60701741315301a59e1e7297fc77b07c21e7246cc63911b14bf635a8860a5f7023c0da52f9811e06f297bc1c104094bd619b8710a5e715d42c481ba8923124400552f18d521942977c67921a522f644988bca5db06340de52eb8ad6137a974c50524e94b9e3898415234d4b9602b82a4a5c7200c0f152e1882a45ba96fc3ef03fd4b760238436a5b7137496cd1c50f4d20460be80e5034e463c40852d790fe118a96ac5eb02de1c742a552d383321d5c968c3ef071d4b3e2eb84d2a59b188c10b44298b3e1cc4214916ea5971d5c1f787b4a593015404c52c7921606043e352c59126204a961c4cb008e10e2960c5bb096d4afe44d81a4a57b125432852bb8ea60cbc38852b98b721e9a95bc5bd24494ad67219135238f471c82952b39112234a724c0e303e621cc912489183b20812408c81111223922952d2a522554ac637a87a4a55f1c4c8bb44f38d8a13cc24f52ad889613e275fc0e71d7d4aae21f84de91571a6c45588d2a553010c21a52a7892a177283ac19b20e94a9648792a3a1ce07ca83ed07d0a8d4a862f3861703864a7e45b8e4303d94a7604985ab0d5a499a94dc6a11172185a94cd2210d4222e430a48a7914e243a94bc193004d4a563b39224a52707f40ec83f2a52348343c6528f91fe1e32946c6990ec54a2e41188af0d354a2633a8436a50f1bac942c49309ed4a0e24684dea50316ec26f527f8326058293ec69304c522b63e588aca4f719ac21b52798be6453a93bc12f010e239a864c25321911fbe3df87eea4eb123426e526f8bce49ba939c32b071546563569195090d49c625a85b90f1d442688480c8a4d3124c27c51ad8d9e13428d3c5ab0d5a12148cac5870ec546160e1923ea2c716ec0f251518d5a120a884c67f0fc544163a78762a1db464489050e980861542861c0590b19428613d8f64a11b0a0c7a450838896120283cc6cf0f1d41d60ca80269ccb1c948764871881621c2724c60524d1241e2f2910891fb17cc72448f78c06465247ac603230923ce304916291e317b48a848bf8c0622fa3e4c34b0f91239e308908291cb14e483c48db8c0641d246bc74523dd233e2f09104919717cc8d648c7872e415a462c603234d08be332822e8143184405048c1844a399236ac6550da922d632e90e8916709c484648b1843e430a437c219214107c630481f08c37180c30d4327843e0c9a192c21f06490ca610f83288647087c19142b3843a0aca20ec40b0839107e205841e8843102c210422d843208b2119c2190465137e30284de8a9714e42a545478a72151a30cc6030c3107b630481ec83e718240f947a38c0e1e8a3d3c6070f4d139630284e489c7181427144dd8c0a1372270c60509c108c610c823084570864115485f90de217a424c86f1091229e46088a69013230440448839182220a33fc8f10cfd1f6647887d8915723dc455481b91ee206a444c8f711b5221e47388888fd7239c3f547c791e61f1a422c8f310891f3e47e87ce910b23f44434861920e221242cc90710b120c648388308923218424848af90c2235a43dc86110f51f6e45a87da90af239442b47f191ca1fc231cc8f50c711efe47a87be8d0f233c3434639918a18e2456c8cb0c7122ae46386388b7f22cc2df48a9915e16fa453c8b10b7d221645585be8f9f22b42df456f915215ba3e3c8a70add1246442849080171f3c00547c38f8e002a33fc7c30015094633f821b843609420f7c60903dd49be2cc86158c0618522a7c59f0bf6153a3d2c6070f49466e305919a920b16b44824e358c2238d2263c03b098d238e11188e29cd7088c73550a7844e429a936c6932111419611390648e0b0894382424584420912219c40f086510e620784388e2314fc38841618a820582130c22304c1098e11182628c4b182c312425f8446097a12ec22304b9096e111825a8aaf14ec2ab45518a7615422aac53b0aa9127e209849e886b103c21a4437881e10da27cc60d09f1115620884548577089415d44fb8c1a13ea27bc60d09ed13f630684fc89ff183427f47b58c1e1ed21a0c22706810d0e1138342867f089c19f433b844e0cea19ec227067949460c890608407184410141fd8c2207f282dc61120b507fe30881fe8403184410051e38b4a494289dc3e923c51d463a8913a904f088c413505f8c22417a102c611040949ae226858ca4d307b42dd84dea4cf112c29084868fff16643ff9054a4cb124c26847ff8ffe230a931d143004d4986306844b0b19497e3cf87bca4bb1c4c3b1525b86ae0d647cc525990b6203a8a1c6112285495e238858ca4ab0fa40cc838ea4a7122c05e84d0a21f1c7488752518c1617dc2928624a3ff180c1d091fe90eb070c0f244c98992) (ReplayFast.packedGroup 6 0x4eec1164d098cfa1a72681c60d0c220bcc17b82f91ab2332466ec05d015e041a659c2db0612261417182f705f2328c7d38c9885b732844c283450b02160c307860b0b0a18442b98d9d05b620644128cdd058232a46598ca307f20dfc1b4872f0f7932ce160860f0c22340c64c8053060232dc6538cb304a20dc41fc4d03858218343078611016a041c02683f90e060dc465b8681043533766ce860d0c2232c46558d83198237d417f8cdd19ad32c6307861119620fe264ec12702050b6e115822d0072197c68182db193933760958102998318343078702996333741fb4ca1930a32c46508d390c1618446848213027e04a469d82f1198132d636f86509963261465082c11a7632c47d38cc1195a0be46aa4cad8c1a183c6564cb1858218343088cb11982040c0948d08996334d417a8d3a995b1b246bf4ca78c1a183c36486890e0d28e605a8704930b261416382c5194d261651c8985194d327e0e185e703c526166988a39193e08d4120823f0442173c2e5860b0b0a18442e0857305be0d7c1b28211042632d40b09177012201f40978145087202ec65884d1195a009c25689849a63327c30585850c2215cc0dd821094730b741698d9d193e34c4a0c8a39283533762e785cd282928e611a82dd0c161844a0f8a3901b6084a51cc60d0c16507451c85310c1a18440818cdca83f183451d812919a550760a0812919ba14145c3541b846a182c5c75419993e0424a0bc60b0c22084a9f2c73527c94d6e2c8935aa82b0cac1ed54138e5e1e72698c2f11a6135fe34987069a630b746bf4a3d85ea356251cc60d0c1628f451d85051471327e11a8c9f058e0b4c6888d1305e634c468982f105de32f468694118d2639aa7d4c03504553e9e30686111c6702d402e81069b9738cc6e58d9904fe3502730c3531f4d38ce7198da5050634ea719c27b0512353a1bbc37705060a0473043779f520a34719437586ee15b41ba540f805e413aa06c06300ba13e2a05c65f2816429685286d6a3031af43499180a81700d482746278c4e18bc36b540990f61f72a03c5a9041a466aa02c6f50f45500e21f850909bd5006385833ea7af00fc09393d6986f30dc61a8509188530de282850f186d4ffe35e86e8a7fb16842fe872d22dd4fee07c907aa7f311e4335804308714f962d7917927ca15529fbc5970a1218529fac5970c354fce02e8754a7e3156c2b58615228e07ba9f7c90d121e224c8b684dd0ab618529f6c5e727d744fc30b53e9857602c417653e78d521d8a86fc70921bd4f963a7819127c71d8c0dd8f93808619ac23c84369cab04ec0a284cc9c7305ac8ff4e3785760b8a13ace391f3a3e2c13a8e369c7338e413482811c8138e672a826b1f9138be717827f04e60a2c7164e2f9c5e0a141368e389c5f3e4c71753e183ea02cc07e53038fda230a772c3511dc9405e3fc880303c13e5e83981e69f2709e47c24f01a6ce478277ccf5f068e3cb276ccef91e023e5c1ab8ed89e030d541a98f009df3405c77c83591f2507a6349930283c307842da81e8a7b713842d88614832716240c9819727b613e29efc5e30c294f7607d93db81f2009a9ecc04727af02bc06f53d5809215429e9c6470c961c023aac2630eaa1a4c3da5363a6c6185a9cad39511714f462f28614a79f1fc40bb52e3a5c6203a9e6c5c70b920f629abd3570dc54f2e061851102414f2682f93c9040a239c2ec845309f14f262c4819709f24f1e24d8026a78b13f427d85890bb2081270bc59f1c2d3cf617a8f3ca5b7011c2a852458dea10fc24692da89134ec492293b1040608040cb8488a787021c03f8026a78302bc08053bf8b32185a9dec63f06794eee34e93b9915e208a9acc18703864d640f753b783b208029dad35920a54ece22980f509f1496692c83b6a76307540c981fea75f1c74467529b8bc24a6a9d6d341083949fe0ea927ea75705f49c553a985ee1e9a9b8c0c126e14e9e45c9120a3cb47948f053a589de14c29d1c18111ed4e8601f80dea73f141424684e0a52f065c94b539d818639ca831c16b0b2a070c831521d8bda060490e510182de44029cdc49f0bb9418e0c3906320a5204621f8810a217442c2a548478efe1ed21adc54b108e0d6a408c06f10214e662d98616a26f1e9489b861488f711ec237858c8d171a34345858ca72f17842a55395910a12e21fdc6110c1e0fea0d4c18103514e4e20b9220a497492c72f51018bd644029c8c2b70ca121464288910908f228442351998e8a46644854e6d839217cc0f34e139cda384c08b8e98a71f061c9c6c8f50801479e1cd91e6a71705a447b53899082238436b536582d24d929c3c18722ad4e168c791c0a7071e8445b538190122172886c80322194dfe28980c311b54df60b588f6a6f722f4271510183021c7488053798d1e098a9bbc33706561cea9bac00f01314dce4308800a6e3030c05f800b883a21ec005536f816a009a9b6c767221d4dae0b585ed0386433e8679120a6d3493c9b3d073224144061cd9100a6cb0e6c0d45363a56a22da9b0c4130bb94d7e07681eca6bb1054266535b8bc218529acd14720a94d5e43987a4a6ab1d141c653538e3a453a9a8c6890cd21942406d055039e203445b51c7839e07c2427c84f232e439c48591c6835f07640d7534f839e1dc48a2534d8cde4d2e35e86508d571aac212847ea693))) (q (q (ReplayFast.packedGroup 6 0x1e64a58949004d000603c800100f53e9e0e793349dc3064497c496786de0d9c385834292cb25944b380269cc325f44bf80269c9714849564e418a4618942ba857909f217640fe4e2f8bd24e4a698c27f1a6137d62f393629be317c490f4ded83024d926f4c1872549241e38e89069bc30d2c86f4dd986ae39826e9c3eb269121d62f388749b97070c87f4d5d8c1e35726e1c49b27f536fe0cc92de835f0fa40d74dab8b2a4b52117c219045d22d601b88b48e1b1c3432486450e021c3c3da4da98b22178494c43b58b3a0ed26d2c3330ea10eee18c83bb055a0ba41af82e69ac705cc6b14da1876e217442d90e7121234e26cec81503e1366627e84fb08a64f1a477c53b11dd1376284843f09b9365672186090ed644440e7856510c113ce2ee80b709e5363e3ab91d29b0743ec2de910e9aff0764308877b0bfe17726b5c1d903f9359e103818d037a450c8e64d638bc216449924d5d8a7a10442d7874b0b19356604786ae9aab1c748854d4f8b3a17d48b74d418826192c20886470a4635026a4c5271a2135163c385dc9a831bfc27b4d0d9db23c341a38ee0916738bc68688b31f1609f47204d3b881e10442d684849a73073c69ad2251a4315b40f743cf879e177268ed3e905c9334e3ab8cd29a27178c282848d272a4d6a688c40f082202442d684809a1b38bc7258f9104d63ef2681c5e11f2e4d6a672c1c90f2533762d0855099af16bc29e84110e9e334e0c8858c999349bc83991e0998b06641c9436987be08d41b44cb781e2126c27c43b58bea15421d9c3b50b7a0eca478c6a525e11e4e2ca88f08f171e2c2d98792996718648a381f0996316cc2de91a0995b44d4a024ca98b76451212ccc8704b110ee02386710875329e113822507b5328e366865098eb19f463a4c8f991e0ca236ac057012d096612c86d49943101484c87a4992723d42024c8d826a040a643c68f04b93206384832898f30d943b142c385320b0a63ac69b277208c2636c8210fb601ca4c3c07513071f6c410425984b2324c13e8d4e84b309fc12c46d59a7632041428da48b071a3c130432386fe0db2161c68f00ae09820aac2c304ca160c30785850c2205541ef83f71b860c8c1688ca31a9232341c943238b0616146438ca906be0e3a0aac1550612261a12cc28b18e9055663c8cb118da16142c18983072232b411286110c1e0fdc15a83b119420b0c1328345196608fc15e82c91b2a36ac6d4815504be329c689415586e2191c3478259004e36940aa86d5064620ec46e4cb398f232c44c1836698f331b416182650b06161463c83931b863524646c283050237b42e78c8c98db0b0c63c82651b7e35141348283050231b46b34ca384ca370c6a4826905060a046514c799b3a0b5463c4a418d2609724c3c2c31b3a261c5208dbe9957017412d4ca984ca36846e1826f050e0a24651cc6d1ad532863c48a3c993b05140dd4c879b9632846438d9904d20a0464e4ca19b96099469d8d4104de0a1c69a85cf18e9321e132826704f609f46b185cf190d32761328dcb1aba173c6404c8b80ae097a636c25d04b61a3c02b8c929823015c12d4a4184de359a4c3c2651b3a36fc1438289191637642e7c05705b71a3c12f42cb8216013c03942c38b9e31b416580bd05b60b0c17189871307183c30883cd07ed0b0e63682c3196229044c18d2085870b0c6368c789483505c690498fa7de1e8a4c4c5971821261e6368dd2930718343078315029204d43818df51bd2335c26c8b888b9f31b41b382db85b631b42e785cd130632c41ec4983993a0b6c11a823f044231b42e6860b0c2217042b982c9056a1e746508ca306620cac8bb8d1d0422084c653819d0212009c52089831312263c89c8986994f182c2c286110ae60844109807d0375328e2e785cd0b06183c2c2861107ae0e441fc4ca18b9a327416d82b7046a090411085830ae6328438891f304be00743284ca18b0615cc19591f304b9327616d8c6d0b9e17342c1860f0b0a18441b183db07ae0af41fc83911f4e32b46f08d9d05f2334a63ec76722890b6e63682db1ba52a461fb838e9483183c2c2857314822a444c891cd037531b61f28a3d8c1e182c3de49858cea1d8a167c29500ae1a4c12f42cb859e0f7c2c085830c1e16143088573130a0b2c16783df05ae368416dc60f0c220fda165c2cf07be0b2c16d860f0c220fdc30686111b060bc41778cd719ba35aa4c2c3f719510b2e16582db8c1e18441fb8caa859f18343078cb3059e1c0c65b42cf85b632cc6368ca1130a28f41678c7c9933014410d42cf8d92183430787070cf6329c0588705195a0d14017822b104622bc16785830c1e16143088c9907f20f341c84c999be235546f64c7d9966378263cc5cd0c1e182c2e094130f7928f618482e505c618343088a3d015e041c081805d025234341778d1098db32cc16d8309130a18343088c6d05ca0b8c51e80af1932041c63e805d05de31e251ec60d0c1e327484a8a3d19920bbc6624a3d85e228f264ecd8f05e2339264cc60d0c223272636ccb305b634e41678cb718da18343078611212a328c17a8c99016a340a69cccb305b60c244c282ed016234e26aac65f0d3534e630686111bc2322c6568d6705ea334c681c055020d32ce16d8cb31a060bdc17c8cd30c1a184408181291f4e3432681c2db1a0632ca698c6590cfa) (ReplayFast.packedGroup 6 0x113423f5541874a0e6c5ee538f872e4e3a47dd183080216f447d88648f431e84431553f916e348672191350f461e942de8d20a733218c43588f5226a45b49cc8566aa7b1d9c1cb911ca2af44d4721856722ad54ee45b8618aa7323c41555537877e0e4aa9ac66f0e7554ce3c1878511e242143a68762aa631d9c3c751b5a36a06b2755ce71022e3aaaa97c5410a7e0cfaa96c60f0f024d8426884cd0ce246caa95c39d080954a60768be4aa4f524c38f552581da07caa91c767280a4a8c487855f22da51da951d2a3280954862cc839f271d4a8e48780ed2545547e3b387a2aa331fdc8c78e4311765462a8ec8bd09bd546e36286fe91af0e8446b53c789264f1aa6cd4d91825544e0369512aa334efc2da923e996316640be874526c632c42da8896aa2f1d1444b55158b4245e298ad315121d544e1d081acaa23454c9f3550f803a008c20880fd09f14a064468e4301ca07cc0f8856b250154360be81f2aa171664a3b5509861e2922a27c505289d541e89e861a81d303a437788aca8ab038ca2a53258a424c92a82c23506cd50de24b80baa6c314f49b04c0fa86e22da526ca4d0a1a303aa81d5031825293e28a8509149d2a460c88a90aa0714545295501866a058296fc22725bd020e0419080a9ff1474a7ec49309f553ee373879ca9f31daca7bc5e528ee53d6838878ea9e717842a354f18a8214fc1a154878926521c27f54ef8a1a2f92a76c065037546f630691bc885f10bc2a851ad817a46b298dc4930a324c6aa75c4930df646caa74c065248d46ce32890852365539e2da8614a5d7123407292eaa7b7204c7218893116e4f6a96bc50925ae4fdaa72c4510b19538e43981eca7df178c9f754e182d6152aa6fc0bd298950ce1f29432a9bb12a44a454db887e03b427154d98a123082a6bc67121a55356017865f0461534e88f94c3a9861002a68c3f91ed9533e32f822ca99b0c641c854cb917e100a991d32310d553260c381f2a5b716b496d54c7844e088c1ca54c58296054c070850109bd530e43288032419530638991a2a97f0f947b654bd9c864442a5dc7b11ef10f4e113822507a552e63ab83eb26420e5493683dca3df061c8f754b78ce219bc8b7484d830e213482952698a3a49a2a5ac7130aa952ce9b38e6ca96330e42848c50a95f061c0f654ada1aa134a6aac5eb1aa946862f291a0a95708d4a54c3150545529e201921ba436079aa52c02f0461528e17b87a4a12b076c84a5305a60a1332a50c30f14d5527e17983b8a93b023c18a81bd29370aac151818f26f1526604581b4a92f130498854958a5238faa49c63911d149660e78da0a15f42bc36b47f382b21fca2abc30f024910b6216855682af055c0ac9258a9230c641b6548f90da100a315c3290c5608ca3f9c7f3107d523602e80fca7ab03b458c52db885643a496d93d50095522e1858aea902b20540f7530b8a064c2a92cd259222152261878a1ca90f15ec2ee548581b6133aa41c5eb229d52063b592a50f1951fe89e9476a8fb0c3c522547b8a361892a3cc52b1c7d4b5e96b88baa8ef179430b532da65a218aa3ac86d114551ce275858ca8e312ac3c752718bde49c2998c0e5091a4cc40f3546fa1a21632a36c1c322e551ae17883b8a50714149415469948a023c5b35451891a5142227c18f089d519e3ac926aa8cb43a40dd54638eae0fac99054618ce210caa2fc19128bb0254840545b8bde453a39bc7370e521942a2cc6cb093d515e283906ea8ab0c3c091545386560da2a28c50709bd513e2b492748b4b1694225851f0901432e20890ca8fc31f843eb544d90ce1012a25c6d1115951262918e3e9aab05bc6aa542d846a0c54a165447891a2522a22c30b171d510e44684e4a8831484835543f891a2234430856124e940460a984ef02953e667cc9011069a3c0a994d329229d508631d94209a8b193c32584131a8950f60c78262a87702bca1cc05501f950de89a87a4a86b11d423982ab25df01249774435886a10cc85f80430cd60aaa1dec21d043e0ef2a19c23506dd50c605780fca513096c12e80610f8943d62ce90f525120ed2a17c0b90575113e22788eea85b01fc12982a2a857088411282e2a8530f3417246c18d8219c42ee87850dd149ee239927aa84f13a42ee46c18ce21b0437454258ce60912a11c6c30dd1508632186e8a83f039426f409780aa025aa0ec4a710c1506e1bf8342a8330e2c1c9819506814bc615292f10555505e33a804721a550563b5876718150e0e1c183810b1915ce2b985dca82718fc32486e89f4f18247d353ef891a141437a93ef0f494f7e28293dea60f03c498353fb856a0f629f4c5011b314f3e33b8244a78f114c27f53bb8c1a112c477539584a6009a972d2e505554e4e838914ea5cb4b9404c5327a64e0ee29b2d3cf0f854d262828c20a66b26dc4dd8026a64b112c65b5317852a4c3e02b809aa0fb143c20b907d0c294be627d84ff089614d2423d3ff108e1ba2978c05704c54b7e1108366a5ab16f40f852ad839e45ca952d1e908054a66006800f01f9487e2d2851f222947ce96284dea3c344e47b851d38b664c5a8a3c75908a2423a89cc6232089442e11a82a2a1ff104429e858ca1bf034406b8026a12b0cc40b0c18b02c125462bb930e929f089c1118390929715f429f83410721252629c85e90f9d01ee4a78951004d)) (q (ReplayFast.packedGroup 6 0x178c282898eac1b17642e48527084e5832918cafd0bce48c430b560d81b21332918c1d917a248c457e53018bfe1b9c980560b8b56121a9ecc4c127b1575e2778702a4070634aeb4631844e088c1c5432783b21e041f683d8801300240028373064e18c410d44df891a480c26f56098cce1ba27d7c34b1f5d41fe04a907eac0f062c8a552bf875205ac03892bea46b48d430b5605a27e448200dc01b00420402b01c49702015806113822507b957fe29f8340abfb00fc0db55fb816e0402712ce7d02163892669c60f19a5430e0c790c2a9d31ebc2c654a58cc65292a13c1fb284d047e06194e9023d57e60e18767223e15b48c1513387d244caafbc5a9041a3b823e6c6af0e9e1f32aface532429496e1d0806d035540a6781925b20514fee01390ef27f557ce1cb90cca97b070c87d92150abe52f440052158bda4852af8c207248543062ff86e725fd41368bd85d124c132360fc8c8c9f5f0eb486095be9f5741347d7865d1f554136332865f20994d160c682091ad5222e2f980c32a622404404888b268a079aaf7c74f071d57b60c8838ea8f717dca3d473b8c761a3c39d8762abd70a5c16d55e98ee24962af3c1cf23414da60b49368a19f05a486741bf8ed606fa4c7c6f5091a263aaf2c39708014c8e9918402a9271d9c2f285990c2e0e3445b88b911861d0c39f9135222621b43d1878f0f1a1004376865b074a524c39055e3a4f20c64389836cabc3390c42c946ba8d6471a3e8c76b039e372c47e85f31b42545c0ab83512b7e1c2447c88412a621f4432d8720abbf08d447882a4abbb1d9cae755dba54e1942aecc51b29f9575e10485a9037144c63a79130abab1d14a6955d380c6097aae8c2ad05cd4e662f2859926464572994c76b26514ade4319399117e44d42ae92b6ab9f0e7c88e5507874a1664a838400a3cb05a41d291e490bf12342f881c30c1216fc3e7881710be223c8e383b905fe4c2aae6c57f0ae206eaae5d1132a614b5e2cb843f25ad57262fa90e921e9037606a80dd004d323e3148633191e08caae3c7b10e0557163478e6a994714f429f85d10ba6328aae1cecb1eea0d5c7ae542fa85e1ed2851c66b08713d46256845b083920ee23984328c5720a4851883b0c553cf60c885ad28cd3cd60538e9f8d6e0aca468c68f04c3234413080610b193a6674c8f511e7a3a7a74cce9905f20c0479a4e999d320bdc74b55c1802e003c04d55bf8e120c9aadec66306b200e411855a18062568403a55bb8cb208c2accc3732b3156e61348230ab6f4f649eb8480ab6b0664ab785db040906a61cf81a8a387166c8e155b389ca4714a0255b1914e5012ad7c0552781359e0c681bd1ace56b609981d503f94afe95f8e2eab5705bc95f8daaa5d7223472181c325d539062918e40a3e703b40f893f123e556a60c7820701e607f28fcd157061e47e2ad3c019003e0402ad2c4b328152c4e2f085e30bce2c4a94fc1c3253e1862ad1c22104460a8aad0c983045d567e2f885f31891096612c92889967070c659559d84164242acdd57526074c0c09150eba1d6468a7a7c781237a124c2be84d109de4c82792cf4f1e4956664128839193218c419355978cae11740009409a8121072a12d42505d15656839924eab270104ac8c66d0489563e385833cab1b03640a9558b809e00ac0858074ab1302d415d55878a1a4a029f9c55f0ad6119a3aac75527e6065c1024d278b4645da692cd251a4e1772ac2c8b710b20edc18c838e8f431d9c0e18815080615b43d05583911a44d495c55818ece1e8c439923eaaff17acaac557d8be6444ca60914ea89f23e4a609278a0e341548389278a14344d444686f5289e1e9a846c4f709f6114c07e4f8d9f1a3e741398f869e4b3c9479482891e613b6e76d83511f3d3d3e7a7827f21413d3e8468f4eaaf71f1499c55798e8a0df2abbc16911e555d62f185130c3155ce30285e326254866246850701ce1384901d219240555b629d853f0e754a4e104818d252655b2ab8c6ad012a487aab7c7570f694ae627184e10ad24ae28cec7a3233a0ee2720c0f71c82082c2e285c909f216240fe4ca18dea0c3c65052d983e607c42b5856d0b7616f496c84e4aadb0634104820290e319742598870aad700ac32a84b308ba1072ab4c1092acf540c6165565a3aa46baab1c18703862052ab0c55d2205557e2f38616aabb43bc8de555b83360e3aaacc16b11e554064d2894f83221d3c4a754f3a7f2134aa73c39707f950be35386a322fd159e89a8e430acd4f6e0f981f10abe539a9cbc81327b6224c2ad84e2a503179430c45b18a1a4a0445b85b0885b1cc42164e418416390297ac591272d42ce0ed9500a1271644a7947538ea64bd2717c5931c5d1b2e365942e86ff0dfc1e6909321660aea438c03710e131f62f28c7ca48b140c92251e78302479a896c3d322593996732854ea72717949c99476aaaf1cb42a7555580ca1ab424255538e161ceaa9fc5e529e9545e0e791351c861dc469a54eba0aa1bd4a9f541f8c1e53aa96ac6931c214b160c39516a2af390c96a91568b63039428695470c3616d42d8855b03e24b14a0f5551816a523296ac0e325a9553e21e84e4a91f523c461554da56a54eaaa5c297062d26169fc8043130a10e2aa4c50d2501159e0f881f30b7a159a9fac51527e9551e2868619250222daaa2c6a32a87) (q (ReplayFast.packedGroup 6 0x44d4436830501c2159c59c96150973038407b8be50dea4ae2182c305149212e44828bd089730a9c5f88afd0bce03942808619116e545c25c4905860a292457e85e701ca140430c88b71c861db459c81c303de05ec8a5814510391db60c682071ad50c165ed8afd0bce03942808619118621b4084961481d3184c3de40e5854e2fc457e89b7137603945f685e701d229241828b390426070c9149547228a31f45e88be50eca2fbc84a873917d2415445b88b91c86159c69086a103de0384375909302f61b6c27e8d991d0615d4afe46db920a14545ef43058eda03a45248bdb01ca2fb4a848ca90a2a144c5ef8be1120a4c6c07092390dd60a9c5f885af106244d418287a30f4a0ab43b287710ece1cf45e88bef03b20f8439785ff07b21d8c97f86db21c132a65ed80e92a122bf40728bed0bce523c30c476d81d2292457e80e517da0a9c5f885e717ca53bc30c88b70dea039cac140e981d212e659c84198b5e47d2074cafd01ca2fb41538bf1038648a463e8bd117de03a4116c72f218103a65f08afd038603945f682a717e231f45f7873917d2415445c88b71c864cec0c2818302f63484375856701c222149148bd1212a179c8a2876d0ede16e44db89b9137626d4397822d25fe1b3c25c80c5195236645f2850501d2106425a4ca98b5e02140dd44b9854e2fc457e81c318fa2fbc39c8be920aa22dc721933b02f6159c07088b9110a48a45e890950bce12e4654850f010a42045ef422d81c2171427d952881cb2f6c1538bf115fa16a40728a49280e08345f086250be217e45f791f516721e849888309017a054c047961e81cb0a9c5f88afd045a082459c81c30c3e56b45f091711c8634840f886eb01c20394b0d517195fa070c5ed82a717e2181c431880111f2100c184831116e208d48b88bef0be61d9c6e593112a621c4c05e810d0d9e349c26881f117d2122c40b85390b7d45c657e87390dce0f945f482ed0bda45c2ad6c22d15fa082459c82a717e217c406193112a5b1eec5f753118386079c4008e43226a3dfe99d888b8ada4a52116cbdb15fa04242d48345054e2fc40ce86251c7e17142fc85f717d22fbc5f080c31efe2f7c116850717ca55c4834844b16e256dc18883171cf908b60618f6f1d063d8c44582d70da60b747a68f2f062208b470fce1f07593dfe22b84170a223a0c9888f7ea9db022c0dd50038e6a349a482c51329de41b45f042a7854e2f6a3f7c18d040e450c4db89bb120a2f7c3f7808f239a4c0c5b881d503fa03dc185813117ca14247a647ef840e06d2153c7ef136e26ec15390031492081c0da9303831a081c8a195ad2399400e3db8afd0f722fb42f3900317a20a9c28086191172200c0e481e701862f8405e9113116e180c3f7818d17de1dac93c874b0b5e1e3c38996290d9e45dc5f4853910c2122c26981bb27f21d8a801c1092a121fbc0c683ed1122038457e87b917da179c15385010c32230c3f685af1e9d0a9e57e87b917da179cb108bd120061fbc0c683ed11220384af88a49054e5424385506780ca2072801c7ef2be229240c683ed112207644db89bb0a2a53bc5ef80f901f6400c2898be0a007112c2d6860f09264c6c82e87ad0df649842e185412366009c212808d09011c2e9818618854f1fbc0c6962117a20fb444880e12be229240ec8afd0f722fb405e80c317c20a9c5f7874b0b5e4c84b1288c30fda1c2ca848f4fa9da0492385c9b70a2a53bc5ef84930df21bec93085c32a590a9e5248afd01862f8405e878107da07644db89bb07c61b9c2ff9067064e0f5c3aa9509099e3d3c33a82b7016a1c2ca77810123921944801805526421a2418b82bd054d5886b139620a12702f457e80c317c21b9c1f285ff099e1e7420a87132125589e57e81c90f722fb42f386030fde06343b5874b0b5e58a4b1288b71172200c8898e6d0f1e49e405e86cf0e2645dc5f4853910c2122c2559626ac4b51dc94090550b2e2fa45ef853b24c22f942829624ac532bf43dc8bed0fde06340ce85c92c52292410381fd01ee2f94b16928120aa14145f485fb17c158b645b88b911862164401911310da06fc92792790802100c0ac962b86163ebab14c10915fa07242f39509294e100c061886b17c245b42fd905517d1425e997909728a946b68d6878ea663070c061850726611fbe3f787b917d9589e2688be0ac4b385c5f056239172584499d47ef8fde58863db8beeac3f0c2c5b847ef96721fbc5ed8afd20aa22dc72188c310da179c0e188b91006079c0f2816702e2164487d819d137226d48a08403267607c40c280a50f7e214c18583ac8fdf2f6c57e8b3903861fbc8b98a488fdf2fa42d18afd0bce070c45f840306121fbc4078e43100622dc0f3955f250202f42cb850117be385c0488be125e606ec0a785050902063c0c58be5085603c499a47ef95fa179c0e188bf08022fa42d1819d137226d499d81f102f6157c0c1818528ee06ec45c808f10062dc40f281e7074600cc05287ef02e94fa604781ba9a27045c2034ca9a0aa22dc69086eb117222142f089b71376344c25c93e917c912e625c91d3195158760d3854b00de1c4c8788bdeac3757645f2486990d21fac09185010d8f169c312449f8d8e127ab0cd18f2899585e8d38b70ac2b54242015613a29e23e44808e4322da4444b08c55f28ed583e2d59260931f) (ReplayFast.packedGroup 6 0x1bc5ef806511160a9c59c87130b4a2f8410791e28b4b2bf40e180e51552030c8d18be902d616544728557082a20042d292eb17c91aae44582a716721c4c52488db17d2468c5248afd0d562f8406185f111160a9c59c81c301ca2aa45f68f9724dd1aae52482a71672222c46d86ab17d1236e57e81c301ca2aa40be85ed02d616540d387f70ff2463c72188030d4222ec9a1855723be48849378be5017a2f8420a8bed092617dc28d84cc91172bf41538b3903860394554817d0e26292444588db17d205ac2ca81a70fee1fe4721880303da043c2ab48db94921c4c153850101ca31f45f6859d0bea083c312488b95fa070c0728aa902fa046408981ed101e200c2ab8be918fa468c5f645578bda05ac0f142a78e2629240728aa9054e14042ab806500de01b45ef8b710b564652005c5ed10061a840f19221038a071c330800a8aaf2f6c153850101ca2aa475f8be90b2a2bf40b585ed0e2629242ab8bef11162fb428a947717be48d445c83a911b62dc45f88d678e9643c2674c7b917e1222e0728aa90b2a2bf40b587b917e2236c3fc888b034d236e57e80e5155216540b585ed10061a8488981e1244254c405e80c3082a1b3c2678be0911715b448492948aaf03945548ebf17d22bf40b585ed0aae2f448b4880311721eec8908bec8aaf0a9c57e80e515523afc5f4816b14921eec5f682170a2653bc5f0849319d235fa153cebf17d2155c5f682a717421c74a9642a7854e3afc5f4855717da236c3dd8bef11162f441ef8d6691170394554859515fa05ac2f691691002201489a918f0f72069c4458bf09acf2bf45f480e5155205ac76581f90c4640da46dca490aae2fb475f8be90e260394554806d16e201bc5ef80650b2a2bf40b585ed0d5a43c46b38587082a582c910852511462f84405914c8aaf03945548ebf17d2165457e816b0bda0a9c0708a49137226d49ad8da91172230c33088030fda3c4446d8bdb0aae01bc0339371038a07926b3c0e51ace2aa246dc12111b601ac0378067038a071c0054f1195fa03945548a491d7e2fa49ad88b9100605ac8a64ebf854e03843898afd01ca2aa452494c117da31f493788c317b61fb4a8486ab0246030c5f04c7d8a2a144c63e46ab8e26545230ec3a517b50a9e38982a723460a9c5248be90d561ee42fb8be10b8a2bf40728aa902d6030c0f08805113a38bc5ef906917ca141c30e8ebe8d570a9c5f48bdb01ca2aa42ca8afd02d617b43898a490f721eec5f88bef0e3a2e843558bd1247a20044028803226a463c44e8865252a100439e856d21251aae52487b917e21eec5f7876715fa0394554859502d617b43558be101860784402880b113a240c9108e2f0f1e2f7c25683df1e222f9489183a916e23afc87886230b1635aa788c51f1e211aae0ec87b90c221aac5f295d921161a442bd951a8d571ee45f887bb17de1d9c2d391710d5632b62008cad10c51aae0ec861101ca2aa44db89bb07522dc475f850b17be43c42be85870e9a1d2435586512a664a9a75fc4d717e21c0c37a8ebea2e30394554859515fa05ac28086230a4a35ac5ef817b00de069c37a80e72b061fda891c0e515522bf44008805111a463c8e0856b0dea49d2883c6070bda14e40e4923d0ee24dca849c3a92c3a2dc26b3c06500de01b4b0b8bde854f0a9c5ed4c7d97c2153c5ef46db8bfa1772182c46117bd0a9e5f68a490db62bf40728aa90bce1664849861481cb0a9c18280e50f7921a60e18c7c81cb21a41828bef01ca2e845ed82a717e22bf410682091492347c59c48699ace21a45f44d67854e2fc41828bef0ece2bf42f980e51742443c38e956090d30c145f782a717e22bf44348b392982372a434cafd054e2fc45ed80e517420c145f7910717a238fc2d489b7137621a46b38a48a20f513cabe885910ca06fc20083490696493c72dd1dd2491347e2f981c30f4257e46e59311021a0d5c72d81f090d3042471f85f5054e2fc41828bef0ece2f6c57e934501c25424201886310d244d4061940517c2146c5f2430599522bf41828a490bce347c5f49107118a55d45ef955717c1441e5ed83052127230c6d0c86d2c29347e57e85e7060a29240728ba10b2241540b9910711721c4c40186a122d207849108bd1017a030c20a8be1120b0f8c980430595fa1eec5f680e517420c1459c8d6310bf46945f447ef9c864cea182cbdb0f761fbc5f641579002200c89a88b9224503960ab8419054e2fc41828bed01ca055c2918be50a562f7ca038be1041a2bf44828bd10ee22ce41fa8d1f10bd055e1828bed149236845f7815724062ce26d0c30519531eec5f6415797b62bf44828bd1054e2fc43b881c9033a1e84afc8dcb11fa368418881571f5d24165ed89052a1232a41828bed054e08341ef94d09cfb1b3ca984ca9920a0c145f685a917b647d4a844905860a2fb42d480e5136e26ec482820d1952359c59c4ca997b60a9c5f88afd0f4254b2482c0e517b60a9c5f88afd1492241459c87a117de038c57e81c30a0207c440987eb0246030c1168be0920b292484a830517da16a40728501054e2fc40c68209268a0384654890517c932a61828bed0412063457e8a490b5203944db89bb0a3603e407d8be1004e030ca4c81b7062e4f5c73e49058dea560c3f4931f02490c16072850117b60a9c5f88afd0bce186445b88c3111a))))) (q (q (q (ReplayFast.packedGroup 6 0x4824dad2970b192286a8b9238913f073c40a4883887e1234a6f906e89c710fc28584e290bf1bd43b887a28f6751fc20147779b2e364c1b98d5a8de7070c40a84030ada218c43291351006483491246e18eee4aea072c16b2441002e005806915fa0394554816b10bd002e034800b195112e61d2916a801701a4005885e860b4d9c8b4400b81ca2aa457e90ed01ca2aa457e800b11764482005c0e51552166457e85e7017e2274910841500162f9418281a700ca12e45ef86ab8896148430ec5ab090112e657e85e701ca2aa42cc9221082a01a405f89b7137638bc22d8be124de17fc28e849311724ecc2668803017a036406981e3193e009c0e48b390a8235fc5e843058c1a2bf42f380e515521664910841500d202fc4db89bb02fa2ce407b830517be38bc5f085ff0a3a124c27d84f92766133426586910af6036406986e1246e46a42ee4305817e0394554817d167203dc2b6817b0b322bf4290906b24621bac102830517e21ecc2d5904c860b303c890400b97b612e45ef8afd0bce03945548599113a488420a92f50e26002c8e081a707520194b0b400b81ca2aa457e91211172200c2f38599113a4884005803703c1002e0728aa902fe22e444e92f515fa179c2cc9221082a2f7c03480bf137226d41828be10016149c05e86e7099d0c1645b888d0ad60c1497444b995fa179c0728aa90a1249bc45c880322c603945548afd0a1249bc45b888d09ba0c1603487b7110501a605f80e515522bf44dc89b517de17cc0348be902d616541828bed09721c6438a9477116e22e445d888d10061a84889918f241a07940f092210f1e16ec0e281c7017a00dc20a86cf09662f84267851d0a4e2f945ef84dd28061acc30e86f311591876027817f034d12e60348be915fa0394554816b0b2a0c1494d8bec860b2fbc0348be9060a17dc5f084b90f722fc43b380e51552165457e816b0be602fc479910f16722e847208be5091a441c5e887030dea0f7c7b945619132223498544b98c3e0c165f780bf17b60c1410584b8860b2bf45f780bf17b60394554806917d216546c18ba10b4e05ac3dc90910c4a466c5f88bdf0a02148c5f092bf17ca38bc20b848d16e2227c451889d220e221c40588ff17a208d4355406980d22fbc05f830504162f6c25ccb3919d22bf42f980e5155257e447983a51a262e82182c0690b3a2fbc05f8e3f0f7251e48cd85010a462fc45ef8be117ca1d9c21f86f5280a471493a406997de2fb403480e515521664a3b88c310da22ec43f88b92226200c45b85fb17c217243018543097218745f888a116722bf42d0873517b61d2c42c8763060a0fb42018bd1061607243b583b716e20c6411a836c860b1a642fd8be10b8e171457e85f3017e26dc4dd87b50dd61a245248bd103921dac736878f096212cc255943f10c22f942b0917b060929266d283df279a0adc328866b0aa922860728aa923ee2bf230ecbdb01ca2aa44dc89b5292512e60728aa915fa1664a3b88b92226200c45b9135111a17cc05f8ba102d24da40f0920d10ea1e3c5e88b39096222845248bf1097208140bd861d2715292605f80e515522bf43a5917d17b61bac1d2938b02f615ac102927501ee2f92355c5f324e21b3c1ef831505da02f496081e680d32fb45f780690b424cdc35548a181ca2aa44dc89b507da2f6ca498bf08d5703945548afd0b3251dc45c911310062f842f98ba102d20784906878f09620394554950717b501a60728aa917da166457e8bef0be626e44da86ab0916124c5f2888b174205a445088b7117222ec4468803222621fc46581e1241a07140e385a10f1a1e3c389871b0e2e153c8b78bdf082a142421f84dd25ae11843598069005619f445648a181ca2aa48908afc8d57222c5f780e515522bf45d0816917da14ec2f980bf0d56140428e852724de33245f28bdf116e22e45e8888d1006232c43a81c10b762ce426e86110bba1e04441c6f517e11aae0728aa915fa2e840b48bed0b3217cca3b88b91006444c0f0920d235907b62f694e0817f1aac5d080bf17da2bf40f685f32a5907b63558ba1017e2fb45ed81ed11061eec5f7878d1b42240a441c6ab174202fc5f687bb0f722fbc3b38bf0817f02fc0f68afd01ca2aa452485e70b32448445c86a129c22fa439a8c7c8ffb22742de928e8d5702fc57e80e5155229245ed85a582d20e942d281e1100a200c8c78865034a047420345a582360464231c4072412069205fcbdb0b4a07b457e80e5155229243dd85a70f722fbc5f885f32492240448188090ffa220c450886d0d562e8468981e103ca45a406080c3017e07145e88be107be17dc6d481a507522dc411a8ebf17be166ca7081a717d215ac39a92e108c53afe22b85250d5a3e8c82195bb27721a7a6d4cba101ca2aa44dc89b500de01b40338bdf16e21efc2928235103208ac7d14d138b4e03945548afd02d62fa42fa933691b748bc0f0488b8e6a54522d2c1ed01ca2aa457e8bed0bce166493788b90d4253845f4911314922f6c4458ba10b4a0f7c5e883e5229e2fba445c0e515522bf493788c310da22ec8c788b910061aae0b481e1074a344c0d245a581ca085c0f687351ee90a9e01f8099002e037a0f6cafd01ca2aa452482a7167205f40e1888b0d5616945f685e724de22dc45c8e43100607b408581e68b4b29240728aa90d56) (ReplayFast.packedGroup 6 0x1dac0e791832222203c721885b222622dc1db83b90f1e453c82a86190e120d2c35b865b0a0a1c8447586d692270c144a041b9860a06e496089408e7b1414ab98409916e4a020dcc30513ce103c20481b9128a24bc0e4911b0e261cf449a93550b1e16442aa89368e7b49bc2c790d928ed06e62f2876b0c220ec432780250b5e335c0c6834321fe06e445b88b9118644d4889886d25ea1e3491587130e7a27cc9a989a308020e741b6823513211cf62078554837341543088cd70b5e17949fb8611031a43fc39e840f0c32561c2808913220606e438985551361244e4968d1113c106e60c691170e2615540dc820714cd10263088305081228444a18cd7137a48ac487916d108a217e2f385e100f521164f393f713be1864280850d1a2229aa204c305128216bc308818d21fe1cf466b840f27fa10244df89b10ee24e0c82a4409881e4ff44f79055116e44d49158a0e860b0c1420489e68acb2f6c2b287ce8fa327fc4f993b5137d1026204895b136e47dc3e8848f25d627ba3e8d09f073e26dc4c987d125d627ca204c8450812257403d895f10be243c3dd90568813244c422840912de1dc44ce919f091d25be20789f327fa2842247c40f232510262048595247a05ac4028803231e22e40d4912112de1dc4247496f93fe26fc0cc928e891f181491e88010bda14e40e48861091e200c4328805113a44d442c85950f460ef491284010dde1cfc48a4913908a103c2048015004a008c00e8913128e260473081c90ee24ff44b885950bda1e4c91e910710022014401848f10b244d444e8865076e1e8c20087090dde24561d291a8908b25bc4228947133e25c445c92eb224225ca422c76b081218444ce884503324b844f48915292627ca422c40f263226c44d989bf108a446a98cd5dd273227fa4cec5a725d649bc4f995cf136125be3b58015004a008c00e896f128e257c4ce85a724de573c03c499d8ed6415c487940492df1dac6aa85eb0b2a14e432783b10c961e243c38605039248f40b58801100a200c89a8861231e22e424681a9224225bc4ce940513fd26763b5899d25eb1cf43a79225137d26762d39239001525be4b1896f12e605542fb8da0860b0c144ce89470f6e25fc4cf88b922421ee44b9499f881e200c889923d24f221144b8499d881e26743dc899f00f647dc8c9c9fd27fa27a203dc40f002a0094011801d00f64ff44ae499fa2c2390c45b89b7133d26763dc8993839e46848b0880f2226200c2078953247a49e44f488458e2642e2182c8450f720c144ce923d100622e482a87b713f90c164c987b9108a415c42e85eb0e96256c0b5830503320fbc1c79125863206fa82bd16d101248f44cfd05512a5264e4228181073e3edc3dc8993108a06041cf8fb7133b1edc4ae484593de1d2c307840f27fa168487f923902f61ee42a8855525ea177c3898735133e1dac8a78845120205a48b691211339267e4cf9541271627f2182c015004a008c00e89b3060a01e24c9d39912a5211642289b3132616641d2919328ed21169cc839f133a415c18d8843108a216447f9125076d4bd62078015004a008c00e83b512ba254c9cc8078a5d7103c1da528f8e9e4a3a95cc77b257135562ca8d54a5c316843a790fea5bb1664a3b88c310da449a96bc74b27a645f2960c18d1ab94afe39a8f9ea57318440ec93609f3f168c2aa4d0d9db234341a4834d1f3d4a3e30585a721fd49c614f9592a4df1d3c91cc611033243fa2e6c5d30b9a1632918c5c10b861a2a917c66f0ca148768908169263148660fc94389c1b043470651dda8ee157494a51c582d23b22122d3bd048946c61519379055546b62ff91bc97df06345f74ffd921a224c985472984d23ff2370c7290dc146a60f680e50cc2549a8cac77121d945260c0831b229141368269574a0e7030caba907303c145c63a293eea2c7038c95045678806159c8a6c2f91a4136760e18d9ca247185c2af9110909f061c4279578a12f144406190969eb31cd48d14ef99df23d62887c7450f4943f62799320a1db47543d148a7914e489a85dc7452489424e1d2816f2401422e2cd90fca0df17b48f5506983f2040a831c8ed2af541861cf921ca0b3070c3c94e53838621d472981eea09b41cc6f8504383861b8c40788031be13cee14c85ce9e473cec1418f229ff7410c7fd8fc704ce3e6a821d0431f1e09bc7c4504384d209ec7dd5017a2ca069a46bc18111ad3f2642590589f6f48f48b291c09f2f58648e14f759f9209fc7da4f119f6e3a9c17d8fd89d7f0604a894da98be655da6d0c023004a077c9b04d5ba65a0ff269cc5f12661344e0619017238533a6401923c999346440d44ca9861e1bd490c41fb869656fa059c1fb016642340814c9f898249ea640c66b25b902ae10e80ab009e1efa01dc03b217531f60ac9598981f0a5c8d847dd82b2320234ec7dd115e1a725f8c5450f9222d255fc3c902bd2966257811914b11c3e2598545157d0f2e1e5835f0e1e0d025f7c08f20c12fb6188952a97d30e949c54be58386179ca654be1a15a03225efc20b2251225e8ee924e8acb15942b1889697b7242440787711a712f460e495849743199420f8b71a68208ba59cc05d0201048e25184ab024515862b08e2e95fb1b3cae84aa99b7e176c9654a49842e084c0c6889093730e7c83149b78bda5562090c06f0a16)) (q (ReplayFast.packedGroup 6 0x407c78f8349206123ae72b8e210692393a42fce771cf60d2c73a434d869a244a408c2890d351e1e8dc858b22f91bf6047881c8c9708d48d840eb814a03ac88446478b0e582a0f1c5ed018205c40f145c18bce4872285c50b10211596246850523e5123e2f380ed196501ee0b5929a80f329249db406980d225ec03d892d0aca24b403c89e70ece4a3c0bd92a280f300540128023003a01e499a438d838607c205fc5eb11d501e64f380ed125a01e43dc801d0c8e008c034810713ce192c38383f913be257a03cc9e701da1b8c40b891100f246bc03dca0f0f7224b203cc92d00d201e43dc8023003a041c4f3864b0c8e1c1c1fc89df142101e63dd892c80d301e403d89e7082614f430886fd13ae01a44e28923017e24e49608cd713fe26cc4a980df13fa35fc65489e281bf46bc4d18910817f01e437e806900f627144eb819d071a085c4d980bf2bba4b5c4ff40bf92a6248c00a84130a7a008c24789fd02d635fc4f180df273901a64eb86fd00f601a43c382091282256c2d3926f017e4bac1cf8181139627bc8e087f7226a46bc2e08a068bf316c420345c18bf24ae2034c9d70dfa1e1c03d89cb0b4e49bc2e087bb140e1eec03495dd12811bf64eb89e70c96191c42f879f125624b437e85a724de1bd44dd892925d625044ad87bb1daa05acaee89f092532fbc494839d131924a600e86470b4e49bc1318bef12522632496c07913f524ae03c820b13f50c162d383048b634e1443340798b6201e442f492984923f2a42fc85f25ae283a03cc07913ca279c490c6f5123a4fba48fd5832a75247628285e30aba15a430a88bd24e916c603c89e50b62279c28285e312f601ec4e58619116e390c9e9946301da532400545b193ce14144bd85b1141d246e04890809233165c985888d12b917060c68023003a24d22d8c0ed0dea4e5c96c438d8c2244a466b821680f301e42e0838d1236279c20785b112564ff4533891929d624b248cc5c10b621edc49545b18b820e3448d89e70bca03b448c892919650e3642f85c11242104c29e8d7f071a245c2cc892b081e51dc45c88bb0d42463c2d8891f03020e7c66e8a67238224622d8c61103324b8453391331b5624721c6c92b0c22103c9608cd7125a248448f87452a7a0e3448e8591257e299a03cc5c10c2601e44988213003a1704011893101fe279c2868613002a009432380e7197a3a7466b82631d2e16c44b2824912c224bc29945b18b62279a498c93110bd24d60808d6a92634b0468847d19afe03a203cc5c10c2601e473089370fa2085c209853d10be35fc4a18591225224d496b935512891f464f3850d1cc224dc9ad88b72a9224c203cc9bf0b82007442f896f004626f44f38e610b820054012801d0132184c01187d1135201e44d8806f02d6085c70c47d18b32143430987d10c2a22ec8c7895b030216644e6816b13b6470c1cf89ce939b060484581a9139926fe4b7859913ce1434309840f082216ac93787d11cc2185445d918f12b6002c4df81812a26069caaa898c937f05ac4f7496f93ce25ec2cc850d0c261f4430a88b71c8605f49a181c312b517062e0885f80f6272a2e0c85f12de335c2e081910b5e103c20990f71caa06ea4b7c9e713ba36844ad8d0d116e390c4b786f51a4125be4f4894490bf256c6d089dd1d72217c0e189bf276a25ba42fc00b038637d465893b50b2e25046a4885e9d7336844ee89e72a46283a6d0cda112f527766d089dd12f539862078cdd8bf633724eec6130fa2279c9e9946301da39844ad850923ee27746a489409cc300540128023003a32cc30c8079116e390ca644da18c96191c688874b0e0245f26a2c39f26f934ee0b581a89a23184c209853d1afe1ef2686d121128127ce89a91ae93d305f40e1935e93c30e7cb0249df8dea3ae24dec101227526ae2f391ea925314344944897912e49e24d1c86d22bd267e9b3923c933b1dac39e49938ed62f424c8c20b292926061f795b492e7085c10149718b2241f24b6c7350a9d258e7788ee905de3b8a1a7cd0d1db20d2c1a78eda92bb22dc9ef4947a62a48aa497c0950d5a34ea489c3531ea91f463e889530be617b4247485f881e276c9fe89de8fa3179442f464f839e07244a3407b80f6275a182c20b233501ee182807b0acb1eec5034305860a250403d891312f6279c327860b19ae0ec400a8025004600740ef80790be61ee43b587890c16073c1d886050a7a35144df85f70aca12344d5464f80f6244c4bd89e70c9e0ec4012802303be1e2430583b10a7a27942fb87d08c9f1dac0e78605091a193c4a4880f20a51e1e3dc8a0e8c9f1e2430583b10c96193c3dc878713de17d46d0407b80f627ea489c07b060a250490189fa91d71c7488b4845831a452a3e8c7b91a8906e61038bee80f706e44bd89e70372244c475840f125e1f446ae817b2222390c45b905500f621149fe89ee80f7179c03d492f93ce06e448988eb10be4d3a3e8c1cf0c260ec4207864f004a28449fe87d119ae1d3c0aa8341152123ae3b585e512ba24bc0e79145117e23ac200855f030e51dc4df88b71172335c42c911302aa0edc8a7834b134524be4ae876b0b5e103c00a8025004600744978981116e446c89a87132456259466b85c102aa45bc4b1890712e125766ae817b11d625ea497c5e527ee1864ac3896d0a02344448d48eb8bca) (ReplayFast.packedGroup 6 0x86e11482e6808f14ec02390a3193e115c0d1cd87023a00020cfc57d0ae21d8a0bcc1770ae215fc03281bb19de06841408a85007200246ab82290166362ca6a882110f21f6c0bc8ca50346331c02780730222067a0d1cd8b00ca088c2e985d10a7a15042bd857100ba02bc01380471b0a27146c389e30d9a068c4138d89090a117454c41a38a7e14f4a9c417982ee0a040598d8b29aa20843ed8cef034202f41658cc702f219d43ca956c82f336143328177194a00d41408231104221e40048d570452362cab58d89104e0b9a0bbc35319dd02ce3cd8bee8013091c6c08009068a0d1c1ea894b1afa0efc6bc40099b0209a429d849b10421f6c00486650cbe19646c28d8b1b1210ec9fc8ca518f600d4028857300e600f60d08cee8013360400483731af214fc1b8854106860efc6be40098012329424d85171b0a00f441087db103220946c08269048e08a46be817718f6014464c86811b1a02cc66382f5033d02ce63d8d8502f202cc0cfc2d71aed02ce18482a3033e02cc8eb419f98f636142bd85711b0e120422d811d146d05e6084812d00ea116c6c3417785ae35dc17a8cc7137a02ce0fc8d0e8013126c28b8d85007a208440f87f1103220e44128d8104d208640598d7d1a1e0194205887918d614fc29b854119de00241df8663068636441b884c70a8a17a406184af02f205dc0cf81a3000e086c12886850d0615bc440846700750026123857d0afe0e446bc83730012056445887cb0762014c7318cc68cc714fc2a083bf06c20d022f4c53b098e15142578a67028a361a059cd81016631ea28bc517194a208c45782690a7617a463d93f9216a36222f4cd81016701442b980b319dd15ce0858117198e343c00e8d768a2f208c45788210fb609a429d8047216a36249fc90a318f6115c0178051127233ba24dc49b0cc619646c8875d1b11126eadc803919dd0f561a283472a5e35e2135ccf70342322207eccf1034231fa05bc5710ae502ce135802f06a6068463695b8804310741ea8516803b07e405983f906e207e405983f7076202dc0108c8d092607e405983f9026a083c0c88213228e14ec1fb861f0b52007430689f1129e10b48428ca8804307e409a820f191a084c010862319664a6487a40b783f204d4010820f042616a405b89f10ec502de0fc813504261eec0fc8135191a008410782130c4632cc05980b70e260c2407080fd16462c6c24d8b090942283c24dc5e909362964587449b9132390c89a92950ada07cc56e40fd8be203f46188d9d169e2d74201947514b103f62f880fd1826126c52c8c2689372264721838d168d03f607e92a5249103f62508a0e816f07e409a9299191a008410782130c4632cc38980b307f2187c2d4830901c203f465e80af016e4c145318afb1b3a2d52059c13503f2084c311861f041e16a464687af093602ca57dcbd517e60fac60e4a6398322bec5a9946d14c52bee6e58b5081fb04d40fc82130c46083c2d48c8d1a1a03f465e805f07f22bec3d892849a1b07e409a8c8d0042083c10986231966187c94c80af016e4c1458a4cbda872491a659ca11062d32a62c685dd00be4f8224dc60d0ba242c2059c1350f6202cc24d4bef8cde55b224dcc8d0f5613c43d8813503f2188c27b85d109351bfe31d863d0dfd2e862588df8967302bca46401d803a008c07e4abf93060efc1a74a598b26472a508c5ad012a4452507cb2118962d845358c3f0386425a4fec45b14b113c6306857b09e21772202c40521321e8a4c1d0291bb23b741aa8f168043209c0fc8135004227f41df83c50786084c30f898293ff304c2888a52930704d40fc820f13060fe40c889f10721260e09a81f90426323430689ff0bba126e4c1849b01f927f60fc8135062e0a8410983f1041e16a4923498380b6017c310860d29d1008609a8317053a0a8464681f9041e084c2d481bb0afe016c9f080fd015e02d405b82eb0cce27f40104077930601da4ffc5d10af604d40fc8213191a1ec44afc62309ed0086109860d13fe1b7c28d85f712be13dc84685dd0f56114401091b307ed27fe109860d0c3e177435f877b0eea0fda4fec6bd21c127c63a7874b07f10f3e1e883ce8f3b1ef43ae879c93d30c3c53449e7aa7e186a4f2c1d9268d278e057812d09de2ce2018c0312b2d277e2f3929e926f00f449b42cb80560b2a03dc59100f527762f9953093b702d490c450b8b36142a4e6c03d174103962ca80e493971674ae449c58cba3d424b8c5e312e1252e2a0894a8843199421047dd86a21f724dfc12d27b126f6093943a83db16540f6403b8cc200ea4ddc5e72b3d257e209895e9367350403440b981725162216c5fb085926c637c941e93533b84a4e498d8f0252e24b7c605287d2596306948692c350d421a494b8afe252a4afd50f00d1108601e842091db0fec131806111d9257614c8c8a92a7144cacd49458bde200c8898df10b7a43aa4a1c1cf0bca532a3a9c7830ea524e60d08076926f19949d6822e926b197c82749318f62575a497cabf0d8909e67ce82791f0d24b6880800a925710ac2138600885f17ec2174273925624b47c782731f5924b61368267201d24ae7ea8fbb04fe3e22394c92b0e523e3413782771f2124ae4958f7504f60a0c7de492b9f0e3e141448f8a8e53099c136872883ff18442ee857f03fd24a62828a649227))) (q (q (ReplayFast.packedGroup 6 0x2f42e184150ba2134c14f853b05862e1460b80d5061633c2161c29f0a7615f42bf84b31b4e373410c83911ae209bc1b98b6e84330a7c2e740d58cc214ec5c284c7182e1f241858d96800f14ec0038d371afa035410c927127f20b7416f836506be36146528d8b1b2235ec6778d790cc22fc210cc0071a6e35f40cf853f0a7619dc1b290c681ab03546bd4031896600c206acd7d000e34dc06a82dd1949035610c8c7b000e34dc67781a10ae215fc0dd80d51aee14ec2bd811705864bbc85e84870a4e2872161c0d51aee31ec08b82c3043236246be8cef034215c42bf81bb050e15ec6c28485006211742598a991b160d5c0598d90858708640038d371afa08c62b8857d18f1086663d80071a6e35f467781a10ae215fc0dd80d51aee0a1c11085d10a7e14f429d85c30cda0864652823105261a3c546865105860d946c885451b0a4bbc85e84730dbe1342161cca51afa001c69b85d10b86435416f8d8509a6362c2598a8a8463355c028802b01aa35dc08b82871afa068403987d504620b0c6bc834918f90b0e29f85410afa15fc1a09537067d08c606a8d77050e35f40038d37068a0d7c63e8d788433001c69b82dd1af9068e25092ee82f30a7c3b140d5800e035469b41778cee1d8a06ac2d11af9011e31193a4807b051c09e82e6807709f422f869e80131a2400440079af6001c6be40098a7e14f4333934a800f001c16b800702ee329401a803b18f60a040048d892b7620843ed8cef03420b2c6638d0f003a3602004c03b18f60a046528035000e03540bb80091aae209c663804f014a011c01e82ca808f08643ea87d7103608c4a52862d1b221efc1b08d7902b233ba01dc0070012355c02b829500760a0c16d8d888077001c0048d57052a0b3c65282230ba214ec2e18cef0076362434793f905b2328c6c284d31b1619a42598179170900ee0048d57000e0b3c6c6803502ee56ec41188af007319f432c869a800f343c6bb8007007633bc01c813b0012355c01f805704f605dc29d822b104622bc02381a31b120a649fc809b1b0a0b8423e89371b1612b46c341a384f61a7a023ccef007205dc13d822b104622bc47080091aae015c01f813b08ae026c14c8d890cb210d46c284591b0e0b8424d8d8b09420f5201dc0071aee08a429d8c7b00763624155804708ae117422f8d85292e361a023c02f02ee09ec11588210fb600246ab8d31008e3634a088cc6807731ec017827b02ee00246ab822b104221e43ed803b008e331c67782c30342068a161c22319de1a3c1708d8b0cbe26fc4f18d851946107c33481798a8a3642023c04f022201d201dccef18f600bc0bb827b045620843ed857f0ae206840dd80471b0a116c6c381412599001e6bb827b02ee00246ab853b194a00d41158821215a1f6c01d817918f6045c1618457000e36143358433094233bc06481a1000a01ca003c03502ee08ac41087db215a207c3f88cef034201cc00280070192105c0ba42c3822e00f400041798d1e3294114853b05324fe46c282e70cce1abc22b847d126e12bc6c3403b994a00d40bb8d7704f608ac41087db10f242b40048d57044617442e18d8902f20b0c67784391b0a00ec2b784c7126e364422c87951b0e051431182130ae6134c24d45738c46174c2e8853f0a7a15ec2be866f0a661ef499f84ff03f21ed22b7c4a1095e361c0a2849a807736146c480350456208443c84571a6224dc01d8d8d094212cc6c88d8b0a2f1e6c33793fe887300246ab80570cb2329401a817704f608ac40d8837104622bc47082230baa174429e85410086009c05d812f086a115c23a8d311b0e363408d941106260254a444435808614ec9548439094219c46c583d58c4e1a6a161cd891aee329401a82290a7631ec08b807300020b9c002845708ba03246c284a128c105e66c48d7702f200f463d4179833a32940048d57044617542e8853d0a76150402b8179058636140218027017604bc9648a6708ea046c6c342c38cb2329401a817704f608ac41188af104221e40048d570a76273445a84591b16361c0a28a67021a331c8c083d482f333bc0ce8659006a05dc13d822b104622bc41090ad01aa00246ab816b1c9a331c0978179008636142a28d9106c20b0c1ead09b1b190b0e2be857f03d20e3c0fc929882f300d40bb827b045620848568e4d198e00246ab8057044614f42a080272592028c22b80c7019a34c408d8d8d1b0e11d48c08d850966362a06ac1770012355c2be857119de05e463d82c307aa35dc13d85170ec633bc01c82c31a1e0f546bb827b02ee08a40048d5702f231ec28b8d892b76208443c8659086a067402b82230a7a14ec2a0856f007e04ec01392e508ae03542b99417083e36122b9c16b15ed15be05982e68a2f14ec14c8b6502d62b82161c17918f633bc01c81770012355c29d83d51aee09ec28b93f9058636141b886651c3e08c228bc3d51aee09ec677803902ee08a42be85711b1256ec40f8857086a1d8c3ca956d0c760eb41b892f08937188c29a443587aa35dc13d817716cd0f560bc8c7b19de00e40bb80091aae0b3c6c6821b1b1219641418c7484370a542e7417999de05dc0048d57044614fc29e853b0afe15c40328281034206ec5428a9b02f23644ade8545104236143ed819f0d1e0a5c3358d77008e194410d8ca5022e000422b86df0869) (ReplayFast.packedGroup 6 0x15fc1c88007044a1b24009871314720b0c4108823215a22bc12d80a5021a393406485f107aa102c17a8d5e87ab2da40e483d48817128429d83731ae212cc6b687050cea003c86943d596d22dcc3b59327229d096e6618ce119be197c85a41638002001c11286c90a7a1a4c8a940fd9a0212cc67d404d997e0bd469940138a7e14f49a8400180020ab418480bd00260d7c02682e681ab00d40198cea809b00040098361044e01342be857100121d8a055c53b0af615c4a6b94610086121a009c2ad061202f400982e8808f12bc5d0403b9b9a12c46e340138002013405e82ad06120b8c11386bd0a7e14f433986510d2617a2000c04d007633cc6d78033014e0ab40008d3d01fa208485680131c9a03340638d15199a1284084811b008e36ca009c033055a029c0008d3d01fa2084856853b0af615c405580d51b66046c06484a1096236dca6b94610026010c004848681fb0d141618dac81ab02ac15680a7000202f41a280d501fa19c41f293fe81fb0ab418482e681ab34f425084bf1b6e197c35b90a510dd02ae68a82ad014e000469e8033068a36c433282331032208485688790fb602ac6dd8dad04f6035449b80c908ae042408d810d1b66333427786230a65035625084b30a2e36da055c40b1a2a00cc29d8545098e030c2578a671b66051409b8c83199a09f40558163059500062be857106ca36b46dd80011b6203f43b14001806614ec97790bd0942115c06a80c90fc623543ec825b19060a1c0d0800084b7115c29d93f91b6a0a2434f40d58236045c6d984751905013606a82f30099035601d843501aa0f541b082f31c11035601d843504460ab429f853d0a76121412d835f1bae1a3c33680d5194619446ea86df25dd096e01d8485068a0bcc12d449b8a7e15041df941a84b7088c053853f0a7a373c6a98e0305861a3c40c90b704b61ac435b86510cce3812242c7130afa15c4946425b85660ec429f85411b72506c6f9403b85e600ea026c2ef1ae500ee01d8dc10076096c1d88dcf05e2345c8728cce8077096c1d883190c4e0bcc2be857f05e200ec1c7862c8077096c1d8804d04520c641b6862704460bcc1568309017a00ec2428d2e80770bc412d83b1009a08a418c836d0c4e088c17982ad061202f401d8ce3090b1a4c173823d8a7e14f49a6403b809a08a418c834505860bcc41188af06da096c1d885d10af607e41fb87b10eba380c01d810312be084a01dc12f026e325c01d8dfe809b01342b9804d0632173c1b682ad061202f43ae848500ae0b9c36786bd0479121618482ab28220bc465f404d890a0bcc0268628843b0a44645404d8442096c1d880a7055a087405e85d50ba214f42a082f10c560dc42b78365093602ec65c8ce319ce00cc0ac869303f620f4026823b2729013665c857f0ae2097c645804d037631bc3e18287034224ca24dc36506e218d46828e0902b207ec42088af046a0b7c7358e050cf61a3c32d849a8c6b0d942be857128220a4c3b1463383f20fda2b7cddf0ade3342315c62b0c5b33540f48df28c5718ac0f48e631a5d18ae86e8ce28c53096c1d88627863215f42bf839105de0bc46b48cc31cc6342a242c4851a7e0bcc1788dcf199e15be11a941084b715bc12d84848bd30bbc6b2457385de34ca12dc56f014e0d1412d8cf51a7e00cc0ac85728b9f0bcc6a94573991e18ac159425b8ade33d4114856f0632029c019815904b60bcc2f48dce84b7056401980a7043a0d1419488b10c6e18cc15988290cfe08d41b8804d04b515be18c80a7043a0d142b7857310320b0c2e7803302b217a43ee8329116218dc319837106e60acc414867f009a49f410c45e9843a15f42bf883f107a20ac74f82b305e21ac431a82ef0f96013411e83911a1635a466181f90f620fe211ec53f0a7a088c349825f0ca208f41b6866f1aa1173e1a280a70ade15cc40c82c30a7e14f467b8ceb04420d942e7883d10563a7c1598d010d620bbc3398ced0d2619422e7cd070e120d146f0832519da0dc40f482f1197115ce85b883905660bc431982ef064a0ca41b88159197207a4676456f85e6029c1a28d051bbe05642b78d530586206485b8839056618cc194456f814e14fc29e822106ca38243ee8841107a22bc4158e9f0566381435886290c5e0bbc33986511ae61a3c24dc8111c050b0e01a827b045508666b28d7506ca34ca07ec0d501fa0b7c16a8d9a81fb035410c80fd18fe0b4464440fd8432035405e85c3082a1744269853b0afe15c40dd82c30936365c6d380fd0e1d126e05e85c3082a1744269853b05a2376c38781a11b790b0e67882d119ed035610c8309058608d424d8c95096602f42e184150ba2134c174835f18e20354641449b817a001c18486610a7615fc2b8811705d20d7c0dd849b050e15bc680854503422a322b7c037014e12cc35b90af0191126e05e85c3082a17442698dcd19ea36b425980d58a8a0352242c2ef1ac1107e3ef80c885870884004800705be0f5210cc2c30432107c0034439821a32ea21ac2f31b71107e110800905aa366c1eac2f31bbd0b0e10c829f017a0ba468d8143062d086614f8415017a174429d85c305a20d7c16f84d304320b0c6d68db719e6357c6c984b30a8a09bc5c242c38afa15fc10c8391017a170c20a85d109a60a7c161854519ea33c468084b319da09bc1b98b6c8587)) (q (ReplayFast.packedGroup 6 0x296c66d4231802600c400280d5068a03f41158821215a00040038229014a17442bd84f7034600e411981070432170c10e80bd09a20f0440f8857044a0c2429e853b0a82053c02b826b033e26044608263010e4f0c31d90d30461067e1a283f104220dc40ce83ad033d09ae3dc82328463028c11e80c919c212c466d4107878214ec05a81f91cc641a4083812f285a57345478aeb171a26dc59441a3821241a411840a5845200e40d1862304d608cc0008007078208741a28031000a035407e822b1046238441090ad00260c2429d821904f6260446080a505f2338432f86b3009a502c1448cd8814b0c2429d8ce3014a043411e80c9051312844b0427b8afe15c41088c9d042509ae0fc81370425068e10e8d2b002634bc009822900620d1400280d501fa08ac00080071046238410e825b104242b401c83c104ce068c25984a10cbe22bc29d82f71a46342c24d836d2656115c6848d28834712cc250853b0346348a133d40b01921ac405182ba846700e41148001000e0f0410e83450062001406a80fd0456208c45785d50ba6174429d857f0b8608cc1fb81fd016a0aec31e86b11a56502cad284a10962348c21984570d3e34940d18d2884b7089429e8541022e10e46398d2b1a5e02d402a865f004e01340218d22846700e41f282330c461ef211ec0a505f2032470284b31bf508ce0008007045200e41e0863307ca0d14018800501aa03f4115881b106e14ec118823306261c4c1fb87bd04160824a448a27149633945334233807208a400080070782001400983f306460862118c11b021a336a114c21d068a00c400280d501fa08ac41188af11c2004c29d8def1be608a432f86b3281612842588de70346426c6f542299bde37cc6f2865f0099087601c8001059a001a01cc0050026000400382250a7e14f42bd857d043a1b0c114803906ce0dfc34b922f06dd00e611483450062001406a80fd0456208c45780131be600e46f54229800a1d741b7421d800a0c2405e82ec834719ac41d40fd800a004c000800701fa350c6a983df05f232fc05a82f7057634cc3218e6a81fb00140098d5301fa00c4000800703460b346a8823d1a9a195433e8225061214f42a080b50452017401382ab008608746a5422986120a920d1c00501fa0004003830906ce0a941bf8d4681fb1d7400280131aa6350c1b68d4709360bdc699400581fa001401880130002001c16481a2843b0134959869a834714ec6ed8ddf1bae1acc33e86550d36234c444804d0dae068c6ea4219843235cc17a8ce284330bdc17c8cc2833f373c17c8cce81fb0014118403b9a02381c2a28df8800b000400382c5017a170c10e85d1033e134c018853b000a0a7c6ed8cf71baa12cc5c285450eba378a002c0bd043a067c01880131bb6322467b8ddf1baa045c015865d0966013446e88df21521f6485688b50192033c002816b00e500c601d826704de34fc01d826f000200c4003403b81fa00ec05e85d10a76170c119821925de42f40cf84d11ade11d41458c76843300ec1198d7101fa08a467680131ae635b432e84b3009a237485484c7043108ce07e821d80020b2400340fd807634cc13d8d60809b1acc25986d6807709940098001000e0d1429d804d006603f410e95c50d1e00ec12d827b04fa08cc9fc8dcd10de09ac4108ce31bf642b4052810d09660322135c53b27f20d1432f886f0d66208c47086d709663712119c233192d096e13295c51aa608f617c8cbe8077089429f853d0075087607e821d04f609fc6e4421d9a9a0a2469f40fd81fa08740008007047a0b14644423d8002001c143803084670be4637419f8ba214ec2e192ef217a11cc26840fd8d1e03f4143828b1b9103f634780fd19220a2464240fd8002001c020853d0a82089402b8027016a0b146688001000e0b1400982f91bbd01360098001000e08941a2853d0a823414026819f0d1e33fc1458c710082015c01380b501f9067e1a28001000e01340098d0504ca0874638828b19fe571407ec2f91971013613282250a7e14f429d80d519d609fc13e8cff18e2571434793f9197233ec052810d0cca08cc41090ad019203f401dc6c3241d004e01d801319e900ee0098001000e00ec51c83df1b7900ee009803b05ea333a01dc04d01aa004c000800706120d1429d8dbd059a0f7c69f8ccf1ac23734052810d0d2621bc3828821002e42b412f80c9094200ec25989611b8901360008007002600c61628dbc8027004c0008007058a004c00080070d92089429f853d00621a4c02640318026000400386c9044a14fc29e8031009b090432840319aca01343448013033e000400382250a7a15041648235047e0ad4013823d00aa15c42bf81bb017a174429d85c31bae376c644826b1a36045c0188a151baa04dc26892ee809b00040268006847b0bd4668419f84de0a246b740138026067c1b38001000e0f346e8419f86120004003822500260dbc05e82ed047a1a4c026ca3919a20bd46b240138002001c1ef801306da013429f854106861b24184857d0afe067c15290e10725067e1ef8001000e004c1b6804d0d92089429f853d0afa15c43498163a7ce1942026c04d0d26097c00b8704809b14fc2a083430d9215f42bf839321c2067a009c001000e0f7c51c83e5059a0354364822506120d141b0801302c60a94394804d0afa) (q (ReplayFast.packedGroup 6 0xc441d4806d0806447c433856d0aba48ea1e7c65d2a610f061e08fa284db09b471d438985c60bb4a5b9422817302e41e74387870e0e2483144f1a17e1542210c05f0af6177427895fa87832dc4210416f878205bc53b47db9dca3efa3ebcb130c2d1f561cf916a8f931f241d28397150d1f265b5839b15111f0e034860d26c11eae7f582f91d491e6e2e285c901751e56208841309ee01a2198c33121c51dd630294468ed30bd47d9472386ae3cca36dc53b0db51c463888eeb1fca0d447ed47118e223bbc1a48fdc8e230d5c1a58ee88e1f545c40046d9861204740888eaa8daf1a3c645925084d309a47918f3684d31b5c7b282691e611b5e13682771e510b2e3ed82ca8d3f1a7c1c546c3a4e6518c195869f8d26097234dc75703320e4c554941104051a363e28c8a8d071d143b381871c9115ce34185731eba3d5c1a48eca8d073d7479583531d951a063bd867b8bfe53ea169c5d90b920b4ca56425d84ba097c3ab955a8ae7570c85380110ae519de8118fa106a63c3a33ac1c92651020e0c780828ccb0ccc38846638322199c357868f24621a341c983911caa05542e883828cbf04ec8a5465d8cb62362321d2950e7e1d0c2b187670c0e17cc0e18dcb1efe4c4440791130f9e277435a865b0956236231dc8dd0dad05d60ba8b288c6f51ac4a141758c6e002c5758b8f16ee2dfc0acc1871ca645d4407885b037e05644018e6d00661dac0e183b91c8622dc88985f327324a049da914f0f1e12c40ba865b0d6e1b5c47087f48c6f002c88c8b768c6b10dc2aa463389ee13e437580e129c61e9a316c76925fa1e3a315c5a1220918a640e81b5031a084a264c78107b9107632e841d09921b62313d21b07f918560e788bf080117a62f992908b9f05cc90a90771c5d15f61f689e48ae70d8c9e7441d8cba00dc20e4571816a04022b7cf4d1c52045c741453d8cb20a1482745379a0212c467e45179876105c62d44bf8e461c42095c12b2781126e2fd91bc887316842c6440b8bf64992189c3a523890a26b0881ee833f20042af87ee81fb0ee405e95d0808f0c4c3be87750f020f9c20587ab008e0dc418d833d2031011e3d5840b01fa16bc3a587750f020f9c144819f062607242f980470efa174c30795010016064466b8cd3283206ec34a822922fe1c4c398914f1202202490a8c268867165c9c9440b808e2ed207ec7b9008e10cc21c8b99132a265c54b87750f020f9c144819f062607242f9877d0efe2ecc2cc840b176205ac3c989ab1d961c4c402880301fa43cc44e88b911e22eb4910935b08b23c4a205c439008e2ecc54b82890816067a21cc04708722ada242c59121f510e63dc8289033e0c4c0239369185910d612a839288670c4c219831b0f021df41b8833d0eea0f9c3d5901888670a240cf83130392011c54b87b917660f545d8840b8b42068e0d193a687ab44344d543c182e605a455a437fab52498a191c06f11b50c4e023878117ed0b0ea7a86148513011c58340fd8eea1e041f3877f0bb6084410b83ef033203f410290650252562409a8011284a0b8a10ec0710ffd05be0b78b04833f011c3ba8c2e82a3179c78041078022026a026c5e71189011e0a8877517920a2410e87810eea0f9c02683f11eda1e040a8877507ce087414487b9009a0fc43bf87a9008e400481d85d70426067c0a4813510c640dc27d8eb31c8613645d38b9d22ea2cba026c7810f521dfc2ed85d30c1e06343d5903b040a01347e6805d020e098a144c78102a21ee43ba83e70eca171c1448a73153a17cc0cf886510d6444c8b6878d28ee4154389858f22ee2a6a144c78102a21ee414482c327320e7c0c08af51f6e2ef420085a106250a263c08151043a1ee43ba83e7173e2bbc549828922410c4e0d1886485872bc454a89e117510a2689e819e84d7056401987f32b7d067e0cf840284cf0c2c5b3421d8eea1e041f387ab1eda1ee43d587a90eae1df43c082670b5e08740c88207283206ec135827b852a0c5a135c1510eea1e041f3947d2001099e3ba878107ce1dfc1088217130204d4023900084b71f1447641518eea1e041f3877d04ce089c19e9065004a05743a5877d0efe1e042e9860f0f560544a0c8f0f06ae0d4c81e8fa10ebe19dc12d42678eea1e041f387ab02a240641a48f0e84b71f14328423da49e4e040df423387720bcc1fe422984521d8a118c763037608a69388982843b1e043be87570322174c30785af0f7250640dd82130f8a08660478c8a834717cc3b285c722264abc3c6419f8efe1e043d487ab008f40ec17982f9008d05463d59022820f16bc3e240fd8332399a06acded0aba4522052c85910c5013618082fd008f3accac48fe680731504aff403187463fda009c51b09264b0c9324007a0c60e4a002c20d25f5000601c8001000e08a41e0821d068a00c400280d501fa08ac40d88371046238441090ad0026089418480bd0a7a15041f280a5020e096c189819f02a2054c05a8055004e010c0d180471bfa37fc6fb8fab0099068e1338d2a833f170c2b88625017a1744268857b09ee14dc51389e92942292c5328a6103922672083c2330f7208c41148039002600c400280d5068a03f41158821215a000400380a50ba215ec27b81a30466041c10c849b0b86087405e84d10782207c42b853b0afe067c10b8981118251741b6932b047a) (ReplayFast.packedGroup 6 0x150c2c887d7116e22e472188030d4227c45078a8301ca05ac23f850513ce2d8223fc543094216443eb88bb231e22e488986a1100617b40f680e502d61c4c20a8417035211fc90689e7095a1e3a23fcb59169a2cec4be897f0b561484225847f28c61d4c353933e93cf48340f084b313cd283e8c286e3267605ec56885911b06002c6c78a9e93e3150c25085910fae230c43688b92226200c45b88590bda27c491e81c9080645a49f68a8315a20c2c0b393b5037e3ebc8a749f18a8612842c887d7116e390c59f9185156127beaf181be93cb0724a5349cd8392079a4e2c3ed00f1139689088b7111a4e7c2728bba937f1b3c92949a997ce577462f499d884216324cdd60d21dd26661ef9504932f143c61c470f8e1e39b24cac2351351254e2828c5a8e0f113438348d391a6318a4a3c0c31cda2004916800a9273030c4a948d982d241ca40fc32d27850d8e926800a8587200447c885b04d508b62f2876b05850566af088b6809b08b4622881f02b20d8c46c804d11ee299c61383ef1cd20c640e48c6122be1dac05283b691ef0fbc0c68757298e081c331820301ee01a246cc7b7009b309c0268681840e43da026ca670392179c631877121b20c3c876804d0c321bac61c931b0d011fce2d7876303763cec1c9466387de081c244808524a10f0608d861886c708b40058159103e309c1b183c114ce1edc47b88d88783056420c881e86c7002c3fa83b10782299c631877106c50f0630987bd040e0fcca5f8bbe86c707242f3912b128e055c48881e710da1fca04ac0950c5105665ad881f02b2311411689390c1e335c4a785af184e1d5c0c881c90bce18544b088bf08061cac0f3830901b643dc48d81bb130a023c0a284cf0dbe2654000866319a61d8c8a987c508a20e44a58836106c640fc7fd83c0932b2efc1d18b8c82b308b44ca800b132e0d146138b5b001605646304997932e1fd459881591781265e5a18bb1223230a24cac7b71271258640088031c8622e4891495f9006252e432915e92732d6c9148c62926f02446ac493387760db2480cbe1107d1bbe08b8f488d671bbc359865c903f08b440f89011592448445b8e4322c21d5c5ad819907de2f443b587b718c124065648c63233e309a46fc8b711722164401911304d5236e32d876b039206fc1dc95bf05624e2240fc00b103e2b22116c22d163522064d188c28fff081c894472b8c2607ac189c21321ed08b66008313188a1ffc11646818a1a3142116c22d184e1a048998b5a8d031a043a785af0322179c5ad912922760fa492a820707260cdc533873b061e220463088df14ce03842d7819111861fb4a2f8f4f0a2a30e2340cc2716b61dec2ff874f129e16bc0c8861125720764894913b07d2081c1c98a6708420c3c2c68d9f0ef60c5c1f1868104aa0f6415b872a91830f8c340422d845a309c07488c114ce236c53388f7861e179c2018c6110d645b446fd3f50c32561c61c850111bb31443568a1091b7002c46cc5e711aa2e32460d5f116b508b611688c091ab09241ce88d517d9231620c8b369183230461388d911b623145df874b0b5e002c533860f0c260e5c8af8b5b18c221ac0c6924307da45f48b68a491b82561c2c684f518a1236e5df800b18c254f463148d981d21e0446c81d92be20fb43aa8a67062e002c5c6830f1f7123662f38b3716622c9c1cb95e504922356431886b109645b4902861691a71bd462848c1984e1dec2ff83e30f6e23045338bbf18c62d6c0ec800b0e8a0e5c6508dbd237a3142460cbbf118223160dc8b5a91832e341d18f5d040e2d6a3ffc3130ffe31120bbc66d02ed08c62d7911304611ffe30987ff118247f48fd87bc91831ffc6138be528da0c241858a6711632e34439c08f0102192a3ffc5af03d6184c43981910e9e22c43ff48799112084a3ffc87907c61ffa43cc8730e9e06442d781eb0c2621e4458d46307d60e4c34990f7042622be4408889811e491a440cc8b037521e643988790fff1ffc6314879977e309c3bd85ff129e070c2f3861328da22fc2018a6724220c245c689ef011e1b9c34080db0f3a0ba415482b704aa1caa426c399109921ce613886f977e57cc00542319cbe1c4c11847ff8386179c8a2876718c10c4e58d83131801139689088b9100622dc44685e702d20e949c584e503c90c4e56487ff0c260c4c42b91292276085c07b8c272276038489983e910de318ca3186eb18c22efc89088b9100622dc4468169074a232c47b84e58b7615ac2728c5090df20f44cd8bc11332524a42bcac9224222dc721918516b50c4e18981af07d2309c5df883d82d20e947824313a3f6184c10887b7107a30ac1898bc2907b179c42b883d074a47dc59848578bce45ac41ecbb12aee2d0a41dc8b92abd20ae3b386f521da1e8c88d830b121e1c4c546916d21e64fdc55d47ff8ffe20ac56448378e961ed2415c00b103e2c749cc8b049047034c911481f93c2309a408c58911211ffe58d8ac900161ffc404c7b718c51ffe3ea8c268b0f0fb43c081d90b12161c2bd90fd11211fd61cb93ed0802157c2ae8fc910c51fce08d84028fe321cc321426b839206fc2f99279249e39b4909826a8fdf05f43b391270e2e1c6c1d2886310ca219c88f91831c863484889918f0aba1d0c0e581cd2a1a54c48da92010d66013c01688ac8fbf44ac1cf83fe8fbb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22bc0bc821321ee002c3db8662915f020405584ad02f216442f688af112a28cc525880d0e56002a457c7b70b2217b48fe800b26465284a3b88b71c861b8c1878a3282f305e42c885ed0f6e185c461886d080652846c1947c82f316442f68179112b220430b477d8d9e24ca0bcc7b7031a16442d7874b0bda29aca3b88b71172230c42c911310da1df45258403229e0c2c4f78713037605e451f477d87da44cc00591f10efa28fa31bc18d0c1e18dc1c944ad810212b40554843838657d499744e390863012256c9e9095a2f140b987b718ca360c38e85930bd230ec4328407072e0e8c005945f171d12b653485ed095a51b45af44ad93d216bc3a5860f031a12b400584e307da301444a8b8f073a092418b8d9704b63ed244ac7b718ca08d444a44e393d21edc63284e3062e08d43be8c05112b100c431886510b21dfe88989ee8efb06342d7874b0c1e0f7c44a8dd10b19138e256800b031a27a43db8c6514d227dc4fd85af0e96183c7fc8d9f073a16345c78895180a08d427187b50efe1df4a4088f124b9138e0058ff9073a2e3c375869125e21ab461d90d109c63aa44f28c55021e13ac80548958e9645f403c809521a1210e4af9168895b06342d7874b0c1e0fbc1c989e9095a18de31b92cb1302174c3e28e6a8c6f0fbc0c686932822097c10280630baa334a256c74b031a0fbc1c9894f258216bc12a84ad25961dfca88917e895b253c2d792c107de39a4197874b031a0e4c30781830e660d8499f881d28be418c14a8d9a83071d2c3f94081815602040c187b7095a210c2c88a15038616442f686171ac622dc5e48bab1c8621643b5863690871edc42148738c2e22dc4618e4310da1b8caf28b32908716bc3a5884303220faca3183930d2622ba421c00b0cc716449ac8a14895b06e43db95f1040e0f9c47b800b06b715cc7ae839d16cd060e05587b706b610642d7818306e206442c885ed0c2e230c43688b710b2390c0ce84ad03864fa4201838d06160bc45c98a6316ed12b62c885ed0c2e230c43688b92226200c45b885916c22cfc3b5924f290607249f68403076e059cb15435babe247f40c1c00b0b2217b430b88b71186390c43686e323e2100c594830910e502060558183178a1edc0b98081180a27dc4fd85ed18ca52f438e8b5f0372198c5c7800b07460d6a0c1c0ab010216bc3db91f516be3014632876b068a07242f684ad00160644421886310ca390c42c8d951006444c99d81e729061e3c0c184ab11b5210e20193e928890206af88b5f038602045e292151002390c3db933b18ca157c6c14081abe22d7c8fe800b0dc6390c43191f1171e023c04084030c970c2432544ad98ca301437190cd073a203c5c7885b222612b21adc31b118e0d6c421855f0aba3f22447c5c903f920d636b83908f8705d4595452182e64eba055c7b90155138e07384e3111e225442d886d106a06fc1fe8373060d02ae29080ab159a16442f68617118621b4a4484028a4302ac3e187b70a4244849b588c3134628ca290c52116bd1f0e0b582170bda1f0c52c8dbf038207944018865117244844f48402950f040402e839294b3002c0c0839f1f6e4df460247c3842e0fb4894905b02f605ac2ca800b073e06a49be918f13d25132055c7b9015511fe3248700815711fc2f680ab0f8629642c88617116e22e44618859222621b40058a8715621fd42008a9f073a2a3c11a89ef150a2b42543c0ab00161f0c4a0893d0b2217b430b88c310da07643c083ed0f6e2b446c18a9f0eaa47c4547840306120f7c11a857d064e0a9419982b711e12a16397943294c71dac1dc4a5b862a577a52cc47f0f862b32524c0f729fd28460ec905b040215fc27947c382d6165405587fb001514de07b926881571d2c2f6819907de1edc05585370f86164430b8ad113262ac24f3c0a5037d1f0e0558acc8a6f02ac2a191330a6e05cc54f40ab87de1edc3a5854302d602ac29b87c3142244844f388b919d23022508c16b03323194602838f063208f24f3c5ed224222e435080e5082a444c401816b07de066490689ab03c21e3c0e080bd0d9e36fc1028137099d1f0e623899f17f914de1f787b70e960664a63860f03b21e04448905b22fa04a407b813501e603bc09b8069131a0cd40138cf909e6145c38090890d7a0b9c02484ce8a2f1a4c1c944f38c0213ca055c16b0b2a1edc2f68543094218040558517224222e440186a1247a039460489e7095e078228bc16b0b2a1edc2f6854318ca301444b923d0a921c4c401851710ca43cc5c7824387521002055c4a107de1edc3a58199298e183c0ec87811122416c8be87c3025203cc09780ef026e13cc2a08c9b0a6e009c42386bd2c1202ac121804a88ff1edc23f4a0f9bda4824af2447f8f72284423f8a8303862b349da800a88ff11fc5088a8306e217b40e18ad1159a12142c8955f116e22e442c8803222621d40b38a0f15621dac83888db0f1d283e2c8955f116e390c5074a118f7226dc5088b5f001628de0c08d44942326dc2ca8a11142b2d846c18b32942326dc5af912100f622e43898803247a2cfc4f8c74b07d644c419592730d8615e43b1897d85260db2290d57f18c9058e8a9875302c511fe3db847f0a4225f23fdc39f0ff606a2290c47f136e14824bfc6e3001525f63dc8b5e8a431ee456644ad846a27ba23fc4a10bda) (ReplayFast.packedGroup 6 0x5152192c1730de5004e2fb801282f3146c249940d04be1144349928482b7146c94240df80ce2cac002808102b605e406f8325075a1e8468f947c875b02a45994325a482002c054947d2ac9037e04080051656019c0ad946d01020014595806702b605e41ae80df001606443a7832b07220d143b3819d0762169c305897912ea0c3c87684030de21bb44318865226a444c91292490e7e1c4c38c87630c722334aa5868f10a621041928ff31b260eb42c682652ba50d7689981c581be002a0bcc15b240651b45b1415b94da1d9c3038925124e169c2f68539240628cc0e1924d1b964c44321800b0e2624243a781911006444c3e7876313ba122c25586cf14c217dc0bc40eb8b1a1f14ae9406b873a3fe2033cb2b000a02040ad806715a201ac5e480eb16c203061f4883c80d705ac2f6913311e62d82033c5a700ce01ac06080a9153d03068998a8329121e82035c7670e9e17b40b5859511e635542a5871300d6030450a83e903321d8c1c9947d2a963bd2060c5ed0b2a05ac2a5871311e644cc195830f01820da4594406b946644cc52240678bda2b4c5368a0d141205ac2ca81c517961c746d583a521f6228c44e95ab0b7a212403388ff00da01ac1ae8821126a1e420e2d133152d05fe2f6817e82b70ec400280810a7207146348ad1140a280400586070b2a1d145988181073e41843fb87f9231e226c4259135114a1a84433866106f255e4342815b2942539a0adc7090b2a181c2f6853923521c7c3b788e90f4e20e435c832902b622a21fac6070a7206042ca874516621fdc452839f109655e4342906106f21c243fc86a1226a17b459d8b27225507160028081001606145698a6d16620e7c8c7886722b10616aee94892ac905fe3c987fd03d903061d4806d08c5019e3e9880b03ca07840e381c501821f2c0bf8067034d05c60b98afa810b2d8c569936b18cd0016040808502e22cac106800521ee083420c83f5030a3d7c5c9839d0015061610685af1eda08344ca83e6800b05c4595820d21ee0014040808502e22cac20c820d07ea3d7c005924d073a0614594400582e22cac10690f7010205c45958419000a2d8a2b0c7670372002c5bb821f873a44720b8c93b165602140b88ad1010a2cac49d8171043e072491e8771220e1e4c40088051006103442c9135113a21941dc83b7077a1aec38485950bda489420087431229087e0428b2b127630240b8c6070102169c08485ed0a721d9c10f8ab1039202a42b0893f15064c4447e951717b605c40b388f90f9e240425589dc927f39041058ac523362b04316d4050eea24222b0c7670c0e17b429c924d235e2a0c4848e4104161f3c562919b091a2b022a4d25902ce3eba10fc6070bda14e40b585950a961c542b081c9247a441c2a48801101608f420691351206087c94a89dd0c5a1d0c253865c8ac317b42ca816b0a961c4c47995dd0b4e002c59f8e4104162ffc8cd87030dea2ff42b08f6917f60ea48798b76927702046348b2b0b4e021404085ed0a72302c5699415039226dc91e859516c6200440585491c82082c4818c5923361e3c302941d18991ad629494848bf3200440185cf90b244d4432919c8b9b302c633899f15a506162d7800b017e2cda054c5ed0e3a55849b6408581022cac2d389b313721d3c5ef80a9030a06444a79407041a57dc0de91d1010a01f45b081c3189630fc2e78bc907be12468778191065642541c8802719160ad434a85cd07b506160548185136e2b420c2cb2b13722f7c0548b6081d7070c2ca8a9c81532cac4dc80a9041a43da054c9b9165604242f68539169a181c3b385f903864c44abf893f1276190c484890f1006444c3e790e703ca277405486b503e207bc0b88167095603ac0c284908bf31d9c5ef85ed150605ac2ca8a150656152c389836916520ea418585f90ada447a2a5d24b0a952d3659589b917be02045698a97936e2d8a082c7450c0e1b8c0c381049373002c59589b9041a020454b8c690b4e2cec5a692b510c62f248f8899517252d3620c8b60967705cc58949b981022a5c634800b16561d1456889b916622d843fb8e41226a4ac462b4b318b2a34ea54bcb2b010217b454b8363165f1d9c2d3800b2a7a4474597839d041a2cc45948b37932a2cca598c20d1366169c94981b925da03bc5b3898b212a4732597c7672a7a57748d79117223a24244888713073a444c436953108061b3c1848a83153e2a3c10583df046a0da4a148f6c952f020454b8b2f000b002c866839d000a2e52597c081001626e45694a97952e10645b14a9780162a5c5694b2b81021ef2593c76f23512c4e1cb95d495f71c742f449018ed6070c30485ed0a72216c88987cf037e453c05489012b7d2bd6070838c95e3203c3bfc85b0efd1b963728cb48e6f4be42e292fe84af08d418a808f221646c412b86dd05ca0adc39b943295c3144c0618d02953b424c8b292149533146c9324a9782d616543fd4a958332363a40fd4c7071e207c155489b8bda470444d80e49527050c09893b695170f8c15b86dd05d1298e82f833e94b304d410b4933852e231e3ab83ef198922be1ef83268cc73a9c8038fd88a8704a417344c587da07641ee44bb9d623f1c17d8fe2895b12ec26285dc88ff089c110836c81031ee404041798bda150c0f380bd29e62072055c64508fd02060558081095a)) (q (ReplayFast.packedGroup 6 0x3bc24b82b520f5118e231846589421122231c74b0c2214ec8be83ed08c607642fd86c50e021a442c6878100d25804217929688c703dc40885368893013462d44258b421d8a1fcc04d18bd0da620a8368871b223c312410da6221e8408687f107190f868898e7c875b181498943698916132a192c87921ed0c0e06194a6853308fc1b342578dc6203c889885b218a27bc1ce823502e9091e2d793e90426452a119c2f90805087e440905483e3475495841898ece087a054c67f1192062422487c68103497403d4005800a1eec0404085933a44ea040c005010217b404280a920aa22e44018233048e07c41fc934f1ac62eaa0f8c1f1046602a400282470bda1644439800b0322253c2d79055118621b4991915f06120c2c12b817328d206ea12bc74f20aa22e440188cf03c221d438980bd12f62ca43b1875311e21a945454247846607c404080050e5e1a14002872f046602a4040808520aa230c43685910bda4d8c8f89433165108ce0f880a90102001404290550466002c3408257048e0fa42c885ed264651f40b983e31e1d095e3409055035e091e461886d22be473c525423383e202a40408005010a4154461886d167647c41198b670372457c522423383e2001439780a920aa230c43691f10832457ca198a3e83e302a4040800503e2002c1238211046612747668ecb07c60fda119c081000a02a40428233000a1cbc0f8800b07c246da123c08520aa22e435088030b2217b4123849d119e45a4910866104ae2eac2328ab084af44a41f4913b042e04a4097813701ee042473c8e1d1e321c0c01b84af08b63c6c37a8020848f06bc119c5910bda4c8c1858a85053107c60548081000a021482a88c310da22ec8c78b31167647c454f8a85151d02a60408005010a08cc0548bc5048e2d7c0e192151002390c0f8914d0649091e0548bc502e617b40aa82570d0229a4271874f031a07641f4913b0726038412384030ef6218c4188303055a0f8c1ec4257801602a45e28b3b010906f607b876c82ab27a40dc9444815302140aa8b5f01521d3c8fd819107ee30141c78771037902a65af800b0152462c60240a981520f845af800b0dc6390c431872f13ee27ec8f88b8f08c6095c53441558e5e05542d789f713f617b41b4818d08320c3c1d681af0e9e1b8460287630392529c06183e50a92311a1d6c369010a002c3a283ad180a0fd68af9099244d0eb60428369061e002c397840310c6219489a8803225616f46f88424846717b4566816b046623cc5af4233959a16540408005010a17b41d68bc5074a0fd400580c1180a07243b8923d23ca2004401856d10b244d443282330f4d11961d2816b29a610042b685b087eb0e940b58745166206043fb87f9231e212c89a880310ce55e490693a929cd0eb60408005010a2b344fa89f90f120fd400581af180a07243b883ac810b021423280851796319c2e681730b2217b482a88cf1172230c38988030d4221b48b481e12442302c05e84152bca002c3408a6d20e61ae22e6c0850b9a2f2a35cc9051899173656983a52282319a042cc670e5e17345b181c3010a4ed4342c00b0e9e47ec0c883f70fe5173663385cd083229b418785910bda4c8a2e6cc6715a628dc00581af0b990ffe1cb83fe8cf71d3caf645f98e9e06443f9454b8b7a477a2a4c72f0cf61b9c2e987790d1623c4328831704823472268c0eb072112fe04391b0893b05cc0b58a9e88cb319c5b18d631795118e5af92b510c62fb4a198b8e884b430462343f98bda2cfc599817322d10da620c8a6885332ddc5c7919f151d06f618c925882c7063c03e81bc82b7105c25b40a98ef61d2419984be80cf0f9411f836e800b02040028b2b0b4e019c0548c0918d229aca5081c90bda465420194a728da1bd443280c316c2315c4018c4b28f648f41048ad0824b1d3c54840a980ce2cac00280810bda14e4a0a829903920da430380a902c60c3c054c00501022cac033829906d2169c054815b06161e8420195651466219400582090249056e04080051656019c1b4829901520674a0a9203146649340ad436994da0a6405492ad24062d8a14cc0a9149651b49018b3e815350542f6829903920da405483f9061e5204ab28403294e218c43280c310b2200c889916913ba059c46d43f9839228741d6c5f924790da65698a6d12be48f214cd4151816292c4e389c915620c3c0b5817f21da100c38a86f10dda2194401911303c22774061865c82c7465420194a72902218c43280c30e2a216489a886122260ef494a840d0d7227743a1865c82b7372cafc854911f9049692881910e9e216c88981bf24920c6438983910ec60a6436b411f8a02049206fc6e501bd041643f93f281bf133c2688425257901ae43f846480cf2cac002808100ce037c6348a6b00d62f24082884316c104169208b3b001501ae535920316c2070ca50932f01c6204c41983df020a2e4c18b811f00160fe4035411f8b4e182c3a7819106560e4412380eb0606174c2ea91ec820b29ac9018b61038631a4997881310661fac07194a10b4e047c082800a823f42545018a070e9e0644195811f29da0e441b48c4b048e095412987330e4e0c1c18181630dca421401386eb055a1274366410583864cbc40b891110261fac29c874525624d5c62b86eb2ae230fc2c98105087a056c62580c30a22) (ReplayFast.packedGroup 6 0x1eec0f58bdf086e138c20c8ad089c71e7c2f98b2e886f2f7c18287bb03d610dc00587bb073e57747ac84b982ae05a45e444378f3e31142f88437165e2faa21bd5dd18c1030600280c101890c1e2e49176818303048d2925e83ab055c1cf800a831305a41d28157a9860622060c1d50182181c20c8aaf09c62b1c0e48771094217c40ab89cd21b21f5c30c85590aba129445341d598b603048cf8c008313447c200856d0aba482a096c6f51ffa5012060c465188a0624060812d03aa1ffc89d80f712422b0a0eacaa7037a24845f1412d97ce1ffc56340c1825a03048b583a5177d0306096818917ce03045de418983121d142328c4503aa2b240de93ef18a1075656381b9037a1db45c58c4f01c247c418582490dea218c4188306825b04b40ea83ad835e002a0eac419159206263ea8c5a825b119462285f1025a06240ea83ad17d61ffc56543ad875a1ffc89d8ac701ee20ac56143ad8ece2f9c55381bd131e2f8a0eac1d518ba12e45e041d58ece0eb489d80f703aa448445b90a12c0a0e945dd41d5a27603dc0ea8bbc875b26b45f389af292506260968465188a0eb40c48c5d159606f48b88c5283130624a9e8b6503722a6a096c1eb226604b44d688c517d62f9c4d79493154d04b61d6812d08322b2a096c465188a17c43cf812d235e06249aa890f0b2e45b430c850508322b0c546929d15750eb6aee87d518b90d6e0b48b1283ab0e946568c4e825b106489989a9158d03160ea80c50f76390410587b906b631342f8812d086e0f9c68c8c6918160724a27876b075a316224bc3e7073e3d7221bc0c51eb20d6a096c20b28f22f7c7ac800b086e2b4c30885a70f7617d40ec8455041638fca3c853b1c8239149a284f1017204b409c82e688ab14eca5b86be886f31045e5859b141d0d6e00280c5038f1ee463140c5800a03140e391a518c5093e20093ed10ca21b42ac8803222616fca388e6c849b22f430c41c78f7a03163db81d513761d2c00284970b42093c0628047038e0dc447b819907de55bc375824d06b610dc5588ad10392237c2728617158a165c9dd8abc886f184429d81990b1a10f489088b7111a4ba421b8bc902a2302221bd1211172200c0cc899317562ffc46580f725ed0d6e5608bb902a22ff2126cacd07ce2f141d29022838f093c0ea8497018a0f9c0e3824d00160abc0dc820706b509361f385a10a76184456681b9040e4a2479c800b04922e3a0e3c9bb049a118c0e342af953e002c3fa8ab0849b311c4f08b9b02a22f3a062c5a10a761d2c3088735018a06641f792e1298e1634463838f0ec61a5403180eb065e359c354917f08aa4cfcab740c5863a26ec3a580c5049a0abc5588ad10ed610dc432886b1006444c8b689cd0f1e12c430c443780161cd42d0840323e20c2454793e70ec643c411a8555086e3e4c00691b089cb1dac282873d0c32156445b932310b2527c4b7431d831a081c8ec42af88322b02126c41915990316231834513760014623800b180a31944fc89f5073e060420081c90ed6218c432884b10b2200c88981bf07722734a2d878f063e0c8415782b1018a196c39088e90f7e18e4126874706f9093e24b81d5137657c4272831d049e2b343408a9f00160e5caf2886310d6212c8b686170c32165c9028505157a0924562929d151d0c763c081d907da58043a5917d0b4214ec3088199225244ec28b858d01de03dc09a81290e024224868898d0d7a0b9c19a90cb046e03ac463424f88c626ec62381c780162f1463289f913ea0e7c0c081692bca1fec431886510ce15744258803222617a48c78379240a232c0f0920d0e361c5c0d2831d00a2093c0e380c528961e3a2d8c4f900d113963a5917d0f0207641f696012be2168454a873509ca1d5433f86810d0a002c2d88a8e8d0b3694375874b27ce43c44a08abd267e24645624681abe22b0233fca9508c51396af88acd07da2a5427245cd952a1e041f681d90eaa2e3c2d8c24907be3f32272c00b073e0f7c811449783aa0014272874b0a92106424b819907de0e3c18c8ac9224222dc42c8c61037e300224bc419092d15260028c5a89cb31143a595f122fa1bac2a48c5b0b6244ec07080f709ca2b222d8cc5b2be2125a2a4d5f1152a316c24bcac908c7278400541d5860a0752219c39f2745075620c800503aa12843db91a507f1075623187bd094218443a585cd0a761684730842d03aa2b344458047086606641f794c72ade45e43928e17267e16c2219c5a122f21c4c70b849715562a842198aa4892f2ac43fa8a9e892b165c55e41d5894217342fd85a10e96222c24b849503aa45dc85389e10d02002a24ac0470bf6168429d874b0c2246f42ee84950a92448445d918f1172444c2cc85e722f21c4c33f816913c22e8c93c8b968cff200c8b481a90bd22f4a24bc4a10b9a222c2fd85a10e96125c0ea9177214e19fc340c19925a119fe1f3867f00160e7c78146618dbe38da24bc4a10b9a222c02385fb0a761d2c30891bd0bba125424b854983320fbcab785170e01125e30884a10b9a17ec29d888b008e177424b91bd0b421d2c70b842f2a2a1524330867f82d22f12330d58f07ce3b9c77d800b06e63c0a302c5272a89173600284488b63418c463454980d21844111929720c5118e23187bc89c7013456344638942001423185a10891118e231849d81b6))) (q (q (ReplayFast.packedGroup 6 0x2c311912880bf2b24aee800b22662efc0b483a50b4a3c2200dc7b902aa318c536801b268a39141048e3f0bea24c429d9241031a169c308805f20fe147c1879289062e02e47a0405fa68a39141048e3f0bea24c40c6853b24821844297942701f613b41e883c5211e3d147b9874d05fa098c79c401ba68a39141048e3f0bea24c40c6853b03b2169c308842d23c651ec034801b086e1634831805f084215c41e28f391e8a0bf47b941558f722b4c0e38f5902aa1ee463487b90c2206a40d28bcb02d20e941918c4d0016030c3a781992276078447793bb01c2200421e8c59111a5142191cc4d1882030c19141a58f7206a42fa92eb0b4e385c1fa853b085a0fe42f981d90c22002c5058c411796066489d806f0b4a119407081a522ce31643fb85bb111a4aaa1fcc1d90c220e945d289a10e9e066418ec3e908ca001a0d4c39f063a2f2c0b483f9189a030c0f08801100a200c446918f10ca06940d4840717da0194088855b172a5144356921f18b10fe60c0839f189a344c620431d9c2e0c741fac16917950c760c091a30e2617a43fc908b18810c0e2d385250846153c392875d2a8617320aac7b914d902560608005012a4694157815514cd0abe8d28c5a847b166444a41ff86924ca20afc5f303920c3c1fa915f29024654a5387430e7e219437680c30cba572a042c1d90c22021204ad25f0129055618e804c818b1c4c0aa9248812b030400280c5012a469453387b707f2317c60181c9209905564d1890281ab55d482680d5117216f420a9113296a1e3206ac0c32aea413445c85bb110a414204ac0c50c521ef4060809502be05540ff823d03921d2c0c68627008e4b0400583ef1cd255bc18c80d5209a457c4318859037e312a11ec74b031a189c02385a10a7618442c692c10bce0c3c00583ef298e39a4ab7863701aa2ff4061851309be1c2c5ff80e109d64f24045924683ff1d2c0c6862707ce292c00583ef1cd20c6453581c90bce2914811823d06ae4ca20afc74b02aa0634313815f0c4e179c0ff87f528fa2f24a40932311aa1c4c2cb8b6721e22eda0ffc5e7061e2eac60495e5264621ac2cb916d17f6561c9dd8bfe82bf292c3fa8a4482ab13d400584f5014b02944f082ae814b139405285e713c2222c1878ac101862792052c9e1156102560608685012a02943a5818d0c4e011c9608155180a072400583ef1cd255bc18c80d503fe26ec1818c4881ab168429d8611031a163434894c70c4e10b42fd80d50ca21c943f940d582be1b12052c4f5001502563a585a10a76030430880d5031a163431383e702aa02946038bc706360e5ca738863109621641ba83b304920bf417d8b91012a409c8688eac814b1d2c3138c050ed62f14a7380a52375189e2d087350d024afa1fecf930ec5035634280c113d2189c6038acf03920e7c0c083fd10c62194433884b1006463c6f880d5238631245e3896d1879189e2f98c05159a07243b5839f0c4e0ff40618863188e21648dd888b178913d62d0853b0c221d2c0cc858d07de085c55482031c6a13d45434685818229a2340c88b27c518a606280050182299c31485488cff44fcaba4629809a030c2f395751172200c4e68c0083ff279c8af40c58182001406291a503fd02163a780848ac3017c27a857083ff001406081ff0ac117c634585cc8ac303142b087bc8b9b14ec21685fb210a576a2b0c5a10a7618443a589c522fa002c0cc91290b1a085c86888c7012a03aa26fc0e7240d10de3a6918d210a4a9a0ffc005018203142d081ff0be210dc6338a6d018655d445c8803110a444c6f885bb0b7a414420a85550e261e3463444378b4214ec06086110e9627148be80e10dd6137c2b0818d0b1a13d421b85f114ca0936282824d273d158625089c50e9645f49d2821709ca144ca5d44e593c2287226fc74b01822714070917d0b4214ec30884e5031a163421e84f514d2315428389e909bd139606084a1138a1d2c8be93a5042e29a4566839f1ec616942888bc518761cd487885cc83ff03140ff87bc88cb46f43c29085231a53920ffc5a10a760764308874b138a0fb43c0917d01c25804375846503fe0634960858d087a13d434890d1092e311c6258c432b0e14349bd41ff938a085c0ff8c4713c22b02271c42b0aa907fe1f6905b032e07643c096010e9645f473081fe88cb1d2c8be83ed03b21e04b0089c50b4214ec3088465031a4b042c6869121a2298424bc5fb1cc911961f681d90f0258043a5917d138a085c82d819708ca278448b81ff143511961f6905b032e07643c096010e9645f452f892303ff10b42fd81ff1362580a062c809018910de1878938863b2204aba40c594ce119462280c3018a07643088c5b18c62b24289874b138a1e048be93a509e632bc9eb8628818b067410b846518c618443a583ed0f0228448be40c1800a031406085a70f76082c1828437092e138c18e800b0e9e066433f91d915a10c763dd84e5063a2b42272c371235e2424abe85611561138e00280c5018210dc182820b1c821eec2714497886e0c1410587bb0b4e13942fa849700161d3c99b867f097312e41d28bc88cff1844720820b28f214ec0cc90630ece19fc5ff8bfd025a2fea33fd44f10b253340df44979eb2125a272c20b1c82138e3cf8c450e06234c6968c610be2181c3b38c0118a2072424695b0886f) (ReplayFast.packedGroup 6 0xc400d800500d646945ad81c318b6179c06087b7031206445df8c63256e029420083a30dfa2e32035c01b0062001403540c1a34a0abc03587b70bce2d6c8fd8c63269e3002035d1a5055e179c0358b5b038622fc00591f1171901ae15787b7009a179c5ad91f71592002c631954d0a02254c46e8996806301ac00d8031000a061406081c5035251b453541a9a8da1cac0d441c596b62d841098a3321ee179c5998a83243a2364389951516a10616035801b006200140608213030a070c0528095038a51b48fb8a1e838b51b40d4c1c323422872052c0a514cd06160c293e516b506162f38a33047a2a0a060c1c5006251b4534406b800a006c018806b018206140d4946d001657cc52241a98586002c5af8a3316c2179c0238b33072e25dc4bd87f5167e1d2c307853b2bca21cc33f886b0b2e2d448b68b4b0bf6561c22792db2aba2d5a060c0c10352002c0e385e703861b8c407880303ce390c45b83c12ac5071eaf991f7142d06a60e380c196be002c541843302d22cca052d04d009901ae92f801b0062084c002806b012a299c0058b5b2086112204ac5af0e6a222c95f81b512a20ff2035c005014a1ef40358095038d01ae0358ac8814b006c018800516b607145b18219014a002a05cc17d074a460a018c7bd000a006c05c81d503fe00c4127860f0e96030412b81910386179c2d0853b03521bf40758391063222fc200826717260e8c5e442678386179c5f2826707460d5c9948b768183093c0e185e70b42002caf986e3117e21cc72191f10b2e22dc5b38bb70c32024435685010181093e12787bc85872ccc5b18b6104c754f4005424f8bce06745998b6104c6002c0c88257167e237c30b85970dfa2d2c5948e170746093c5a842639666179c1cb88732bca165c431886b1696212c8b68e17240a18645a882490a0a2ca494e8b5680631ef40ea81ff0172168400d8b5f178a57cc005819104ae0f9c37e8b8f288a15cc01881430375095e2d0853b03221d2c30783eb0726222407541ff8f7a006c0ea825704c60b0c0ea801b0172095c13183230386179c8fb8a9f156218544b0916906ae07fa191c1c30bce47dc54f8941127a57cc005946306461c94398933f158a15942478ac10a12385c55e4323a3ee2a7caf9800b28c624f44a081c30bce1d2c2d087532a2a2b042b288bf158a484499f93e7151d098e12b8b6104c62cfc59981511505098e2f3821116662a0c0b483a517d216648908433246a15ac45b88b91186002c032888d100621b4a3188cb03c2101c2dd80bd061253148088b5684af31942f98b5f159a55dc5e241d58172006c0ea82570f7a098c95f87350e96189c0c58d2727ca222c0e185a10ec63e4c20785e700161b8cab190cd101e390c184839d100622dc0f3955f0c3202f42cb8501029e238c191898b170e2e0c2b2892b260e2e22191d0f1217e0a8a131cb6111164afc2d087350e961d8c7c98627031e4f941318b3f00162d44127839d06461f0a127c76b0392179c301824e864743c485f83152361098e3a5800b04c62ca42c1839d04920f7c7e14263a1e242fc1ef836e84af095c3de425dabba2d8a12bc01b03aa02e413182c30172001400d81d504ae168439a910506e2098c12e82110bce47dc558896117ca237c73683092abe186405e85970a02054c2aa84791579095e131825d04ae0b0e8fb8ad084af47dc00582571561097604a87350b42097204ac735012a002c37190cd1c860e7445b8a8f2abe359c24a426384322d8454191211172230c4368b3f08020ea43bf82351651086639a85a104320976882832b07d6518c1c5869312fa097210cc4631505075605c81c503aa1ef439a888b257e4f942d0874b0c4e1d8c0bd818f1f26070c40a864b288907563de8c6503aa2b34602817d22c2227c407877f046a51120eac73513e2071e566806b80d6002a0e2c01b16bd06a643a8e531006157c41d41a5870e0e420afc5f3038657e46e5864306ae46aa05cc0050172006c0c2854902be31840c281a5032216bc3a78b5b10d2318c1f58e6907260cdc39d8219037506965ad8189977e2b240be8be8830b21bc5ad40c5aa2e0b0c5ed40b9800a006c05c80c50a92057e5ad91f7159231840c88371180201342f388df0c32246c4cb40c58f7a001400d80b918b647f442b40c1a5e6121a05cc0b916b6316c5f2830b061222c205ccac916b6316c04ad521001501ae1cf90cc803702543dd80952406006a02fc20921ed006e04a805f003601ac5688f59097101ae3dc8c688037025402f800501821ee400d80c501720614062815f156201ac0c48baa80d71d3c0cc908f087a169c39a8d4f220a105434c846b17f6457c037859b00d6219a0afc15f030b55f44a5415f8f72302a05cc1c5181602e456940c58f7229b43b38a4b039255f42e7944e817355f4432915d0015017e0028c61000a030404a801b0f72299c6318c0113da27ac0af401ba406017c00d80b91eb24bac2fa853b0b4e18440628ad1030a2e8c0b481d4830b0d6c5e44155ab4e417a062c74f03320fa4a6381548173006c02f80b90bea169c0629176817302e43a7819907d2531c97585f50a76169c3088155810a45dc39890850f8a0e4a05cc0b900165774a9e8a16817344cc0c2800a80bf017c00d8c612482299c1ae800b2a7a2efa02fca6700363184564805f2bba)) (q (ReplayFast.packedGroup 6 0x16962d2830b061a294a2d2ca3f061e2dfa2c3c6111369160e94b82048ae715cc75282ef1d4515ce17887688abf0a9434992f0819f010436a40cb808a012426940038196000c06740ff81fe157c86b4075805601d22b2cc19184e304c9848c2c813f026c04f85af2185157e02d80fe8a931eac17982f11d6d08f611e8f708a7b115c22d8c81208114be26f8a268a3f1a244ae44f583f226f2276c473217d13ae4948a6089cb1a74ac544df861e2c1a25fca27161e01bc53e44998b2a424a232c7ef1cbe47a4893446389de4222229c5ab014110ce2f79530838b07141c843698a7203941b485be878314e42f98801100a202c430889d1206122c07293330f1d0e3e0c08ebf034e422c5c08065234e3052118c3c1245505c63b38d54810b169c0cc8bdf010904360028c18818b00145294031818a00c42318005176a00143dd8da9185d00c623187bb018a00145da800502e210bc2108c2f038600c40028c27086612fa018c10d046207ac0188005071e294a018c20d00610e3e3a78191211e17d429d894f0c16335c2d3838f086a451c22991a30e621c94842865109321774a3290ee886b0014610438f800a34e460c410d821a08c600284c517ed04363058cd7129e04342f981910e9e001421a82310dd60d6c4078af52bb106961e183c9071d04362fb874f032216a4305853b021a10b41e183bf060611940d244c5aa2e513a0b8c171085d12fe72d921486c717dc16c82d7153105c60028363185d03160b880c489732fdc6098c1918421dc4922435b8dea30820f0d08506b500360068237097d031606287bd000a2d1c00281e11769123e0028bb483c3078418e842f0ece3554235c005184d07860f0831d800a30ba0f0c42f08d6078424785f5000a0c74ace8a52863b1d9c0028a531832304c720812d184107860cc874f211e1d9c0b4831d03c1125637b95ee83c3042421e85f3000a30644a280c310fa0784403880b110e240c3c687131a9e1054a2b8c210896304c4ff859b22a90c7670b800513a64bac0b4831d17ee530444b446b885e1d9c235848f000a002c5298c191c82082ca3c8c212176304a247c0051322294a235c42f08d600140058c19128a24248d7446b885e1d9c3038169000a27544e8800b03021d1470b8c130b36422c8f387f708d616dc89a88a518421e9c21e851b250d11e62ca8d82863b10b43a781990bea14ec2d3860b03b20c72235c5f30fee1fe489a91130bd225143d3878f0e2e1aca062c0c502e31eec23140c582e20314231c005185903162318421018a001402f8b2c818b06442d4860b000a0f9c02f8b3d16920fdc6e895ef0e9e0c641c98677018a03ac149925c88c71084920844f800a2d1a21ac74f0ece17cc0c885a90c1614ec3d189092226397c3898753060e17c43b1410d8e9e0644847853b0b52182c1c78393066e1f14031810c82e305c43de4433976a1c746134171800a2ed4005842f000a10cc6178005235e24240b88c268867001461785f3235e242488994c11cbd10be0028c308843001455b43fd8eb210d21fcd07527750fd6195899887b3168c43c91da87a30cb493f43c18efe24221c5d33d05d90b2e165882085631dcc15883b8871345e485f4387a192066440f82ab24ee450a1aec41501c90d6e9c883d886471e546cc42c38e664f9a157c60f0b0d099e1f7869a84bb1e042624253805e14f2127c7830cc908f609789da81cb17b407242198272475a0ffc503110507c6322873a83ab568ca9c41c78e9650ba0e2c60b23c651ec83141a99c2638940888e0c8337039c37a830f22be07c487688630ad216e4a214189865649520c2c60d0eb253920abc50d0dea247a09ed49b27d101ae2cb9476806351e4a0385f50f7238fc29d87bb0b4e182c3a7819124a23b840cd84d1027a051c278839307ee0efc1c4401baa2a18d2002c0310b4e182c00d80050a7601ac3a78157038606149f2819103121c4c39687b90352372c5e481c51726134407583a306160e4c6ad83f7079a0efc7ef82fb1f85071639687131b96070cafb917314d506a630587b903224f940ab81c30e9e14ec2d38bcb03522e5426880eb07460c2c1c98d5b07ee0f341df80e101c63c447ae81bb028629b20d4c1c32bee45cc536419b8bea14ec30592170182418a086c5a70c1604320c4c005234600c20c2c01b00620014035815723461c4c39a872d030a1ee45e5818902d22b4a0c2c1c31b960614568418995a631a42f988f2830b02e45e4415f8336094c1c8415782be055c9f28b3323461c4c3dc8b632492240c436915f242228ccafb8b2882bf1eec5b041579506468c39a8b33074a05a43dc815716c504362e6842f21dd03162f9867480d700c400285f5003601ac80180c50016057c3dd810c82bf002c3718817122217d480191af0f7257cc5e540c58bea400c3dc87bb05850306106944880d700c403580c10f76002c3dc80c5021b57cc5e440c58dc6205c48891af15a636a45e540c1800a3d64018406b80621eec018801b0f722d84005825d1505001601887bb000a3184002803100d6006c0608b5b033a0dc40868c010f720314631410d8be606443a785a70f7227b44f58c631b96057c0868713177e299c882832b041a57dc41a40c196b61ee463081c313da27ac5648c630fe248fa035c031003600145ad87b9001631849268c628063) (q (ReplayFast.packedGroup 6 0x1e82118c5a72336184c3dc8785006107ee091808503f6082c38b8ab683f7048c04281fb041a2ada0fdc1230f76021461787b90b4e466c0e2c61300621e142274123810a2c1c0428a530c261ee401883df024505fe389873502fe309a091c7b90f7607ec0428231098a30bc5fb8c31282a17cc0e481c51832048c6f841c5810a1ee461886070f7630bc0cc83630c2600c42fb81c50c460da4233cf59184d07162fb8c2f0e9e184c01885a70d8e478ca3d873d0a02304c61091050b3601bc21f869918e6119c0e2887d06be1dfa39fd35d01c91cf63898361112e07140d08c72898b1cfc0428ab68463184c3dc80310f760d8c04284c5185e2fdc618800b074208c411a8b7e898b1cfc55b41fb810a2c1c3df8085160e07ec04287aa83f702145a383df03f602143dc8bf7098a30c21d5c59502d6405c92741fb8f8a083c3ca808514a61f14107861f0c42188c1b180850f7230c45a3876d07be400c1a2924703f62cf45a18b41166a14e439e41fb838646241d58bcd17b2214c47e95e92a2e20e40b388f903f649223e2c7bb010a1f143ca8ab88f8b1ee404285a718622d1c55b81c323124c7400547c38ee204b2377ce270dde39fa1b1c085160e0d8c3dfc6130f7200c21fcd32507f10d8e04283630f571eec61747a19eb230a23cac7bb010a1ee461985a70e7e2d241ef8bf92316491c5ee47918a52563239ec7670c0e17cc0e4922b1212200c88987cf1cda26fca984369839217cc0b5924f0e7a0b841e04363810a2c1c1b185f70f7230c430387670f222d1c1b48a53280e14a455b87591116309a1b4c0850f7230c43b386070b4e49340058369248e2ada3c8c0850f7230c43b38607160e0d8c182873f14a62adc1b4c5f30bee0f7c5fb81c91116309c0b581e522ce201440583c100de22741708c130a4a0da239ec73d23d50d8e1b18085160e1e1604287b9183230c42b48ab70eda1e44529476d81861c3c232456998620f7c5fb84c5898a26dc6134363810a2c1c5a383630ac702143dc8c3107be12e63b3856300161d147208c211832082c5fb81c9245624243ba846b28f212e22b1ce41184230645ef8bf71eb207243168c2686c7021458380850f722d1c60c8a5318620d8c4a3846587be2fda1b1c767018617cc8998bf7039239b4091c801100e202c3f58903086644d442c8607244e0ee43d1856305e60bfc091886083ff4ab458040858eda00143dc808503fe0d8c5914427884e18721b1c363280e0c141ffc00512b2255457b8a7d017302e456e4363860a501c002878514f907fe04287b90eda001459186b90ece1de42d3873f0d720014297819b21da2c64375947b06c64c6caec84bf03f2391a042c7b90eda1e24042856907ce00144ac895516462bdc58a87670bde1e4c56e846514fa0834928800b017e44ac1ff91171636242448683090e260304a3c88851126353c58c8b0f082a07fa3c9c767000a390410591291632002c05f90bb163651e45874569800a15a453e8791841a06d22b4c005164615a43c2cadd07be1d9c00287838e762c022b4c00516461d9c58a8e41071a002c1cf83df16322c8c1f987030dea40b21c6ce41163212341058b230b4e182c3a781990dea5014096890d161e224c848852b0b860e342c680e12a9d02163dc800516461ae40428a7d0e7e1de2042c76d0f72001459187670d722c5404285a72b9e002c3c1913316023d6458d859522be01b63a7819d0d720014431886510ce44d4889887f231e4a54a2d856d0ad21c4c882869900da0ea457590f3161e12fc288846680db00148e181ad161e01b48788aea8f071ae400287798e162b7224ac52f080502163b6878907ce1ee40028b2315ee1ae43b98add010a29f4920800b085314bc1ff40858eda1e241f3800515ee2c5435c877315ba1ee4591876712b6255c2d3860b033a0e946aa911d1636002c29d85f522520664311849528ce10a48428084892b0fa40cc86b9000a2c3c25f851109291dce3dc80050e162c8a1ffc3ff235d02e623285b501711dbe38586b88edb1eec3b4c00516411d660b585f3038607943a1c80510162274481907906d11cfe10487168e7b2014405889d06d11cee0e788a117b6560442d949e8e63181c3a292c7235d0f3e1e78e5e8e5717bc622471f822a046c705471b823239ba38bc5a925d91c2e8ab886322bd189627e84fb0aea1714312425388be261c1294707800a2c3a37bc4eb14d116c609395ae8a0730dc61d8c470a063152209c15d0675104620884130b611bce00b93748dbf004419d46d785261b5a347c1290d1d1b5e336806380c6321a331c061236115262a486628d1f01740fc94308c6f07e4aa840638d1e0b6c03186368dab010402b80cf1e7a026a260c4c120811b1609a8f708d7f05247b846bb827e3dc235cc0c5144d15ce2b98f108d6701642c3407580a201d234ec5a10b5642f234dc5c721b51a562e392ce8d0b001453e4681821a2c5233fc5c9261919d65bf800515d51996616864b800a2c7a321c5ab2c164454383463780c21f3231ac533278e14d2314c66d10ed17c617d8fe88257017409545e98bd23e541a48edc8bd30d1c1a98efa8b9f1964142928b04a510e629d843889e3167427845cd889656da0d9c1b3036216322dfd48b160d16de3448e10881742fc20590bc861b0c34187830b14450c36572830d1449) (ReplayFast.packedGroup 6 0x3f468141f78b5e1d8c3899392831300f46128b050392106405240eb807a03ac61641218bca43e2075c12101d606245fb83eb0d85068e8998bf681d703ac1ec8ab70242062407581a30b32179430b81f7116e390c26241a38b3217943ab860f0a761cd42d084cb0c2e22dc45c8e43100613147368307017a068c2aa888b08fe45dc21b840f0cd6171419086a3076a11dc328907502f60ae405d80e125422d1a190c66b0c1e42fc357887706da1a2c1c0956e81d704840c488c70c1e1d5c0cc80eb065e2ada075c53b0b4203aa090c03d024230b20c9c03d1859048655b81930242064c2cc846c83272adc1908193160e1d2c0c4842508510c8622a8ab6856307243b588b71172216488981bf0562453c3c783210cb911560c9874b065e109639a842488530f7c5e68b751c722fd20c9c465156e06246178193065f2c1c0fbd1211172200c25c8c2683272c1c3a585a10e6a1dac2f291212966068c45c80bd1006444c927878f0d9e222c8bb85550b8a103c335847f03261ec43bf835f058a42fc3a886cd0d4619420c9cf930cd6103c643853b0c1e1ed4344887708ee11cc1da92970326422483d81f701de0c5c7af81a11c79062601e8c2d031210a41978455156e132c1ef8bf515fe4dac59e44cb8e6a18aa22ac23508aa2ae453b8a810efe203cb114455846a16640909477116e22e472188032226131493c81c908aa12e43898315220a1684052418988521d5c0c484cb17ed1336473802701de085c71a44cb865e10a49698361220a16842c78d67156e132c584899f1851132e01e84cb09421594583816b184d132ea3b88b910062c1c25c804c865f00f41978c2c886f1c9c95d432f87be0cbc356823509962ab455c843714ed132e5fb8599046a0484a3b88b71172390c3bf84c5a2c22b5a090cb0923ee0482197c42925a60cbc463829307de18c40cc83fd12661d5c30786ad0d521d8491c917f11e24b2c35e86f90d92418c2ea8dbf040a00f42a18216885300f42148c2c897307244d5446da8ee22dc7218b0700161b8c5a344558ed607242f39121116e22e442c8803222639b493c878f017a1c4c3be4429960e08d41ef845515722fe43a59121039247dc45c8b49100641bc614888b0a761cd42d08c1b060e1d8c8bb85551be21a942e38f9314aa10a4a544455846a0f7c5fb846d09722ad422a905489731154890446d87be2fdc3a5873521e208d421bc43708ab1dfc45c4437a24251dc2cb8ab2885323b43aa43ff800a457c187886b264645b42f085e327ea2c7458b8e1716210f660908b0923ee2ae212fc757031a183c2d6945f010603ac12f85d30d264b2a09ec5a3046a023c1ec813c879f14e42f587ce878314542898c0c876b167c271438d97ae039c5234379a2ea002a082c69902090c7e3b581c910c108ce5908a7d125a2bda0fdd13b14c506960d28a73072e29d20d5c86d046654320b8c5ef02e106961cf83a515dd05c620b85930e3a492c2a341258ed230ba090cb49000a2b7a04cc5eb0e55021660e922b17a901b63b883b8807b00f40908005010a1ee459187bb164204940368099060a2c543c983df15ed026600287bb16421d9c53e895b12ae573c00581990e9e44cc57b8171163602641da406d824a048400287b916461eec5908767007a29f44aa8959010a0194580806d1c820c1458c8b150bde0e3400591af222e242438991132a621b4c36881a523462c6a0d2c39f0e8a06048d7890b232e0de4190831f231e24243b385390b2a1dd439881ab03a61114223816d115901b609080050f722c8c58087bb07ce2c843b385a7007a29f44aa89590d72573c0058f59163617ac2ca852f22be43b4a40886500da1bc4376871522260f3a092c121000a1ee459187bb164200f453e8add07fe0f7c0028b210ece1e0a01ec121000a00f405fc7bb164100f605f8121000a256c4ab80850f722c8c1b18af7007a2b74104805f1c7e002c9818428807b048400280bf06c62bdc3c483e70f722c8c2fa85a9010a43a429d895b12ae182ca9e800b032242cc3a781a52186009c15a876f0122501c10684f108aa00f471f40bfa406048400287b916462c6c56e812503f6289c10683df15ee02fc1b4d0f7001507ee3b98120824b04843dc800516022b74591918b2bd2002c18c812482431eac5838437156e184c3dc803118620484233859502d60f7c29c8c190ece181c2f981fb17ee12e40e4924f14a6200440580c310c2240c47284a72a61048623381fb060a294c1ef816b0a7217dc3b386070be602140328bf703920da41d5924f0782149428d856d1002201c05e8c13184244d443087eb0242136c3d34437a40607ea181d387001507ee30987b9160e00c40fd87b90ad22d1a0fdc7b906062adc1ef81fa86072d1c005924d186102662fa85a721d214ec0ec860b085a0c0c21b86f30d660262227c59502d6069a1dac60b076a272c23688ee83f71ee40c881fa86c717d480141fb87ee07ea118c4cb05c213320fdc74f0cf60d843f941c59686001456c4123945e00145104085810a2c1c3dd812282ff208c26741238f72048c118820b0c3e188c0fd808502fe0714617417f985e2d1c309803102fe26dc7ac8c2a82ff18243b3875902fe468c61342318f760214617812303f608c42d3919b0c261ee42b1803084631eec30987b9006202145a38231136e))))) (q (q (q (ReplayFast.packedGroup 6 0x69c20a80650c3a540ca5d4015863a00040748327056e15f41998781152a07641f687550762001401d8421001602041b58249046a0c5452d82a3002a01a40a2812f05a5092600280010afa0c643a5917d0dd62dfc2d087350302448445d918f116e212c2cc8005074206b4445917700e21714124837b1832304c48e917b18410dae18e842101d2001454a878103b20fb43aa800b184e060489088bb231e16640b591ff034e0194a55800516fd02061d8800500761e040ec83ed00020c9c309874b22fa18448dc93b70af215fc07b908900d21a24244808106ce1cd444583b50a5a53647b743678c2613cc250804c80f7448445d918f11721a842cc800500f605ac0728713082a0e3a1b2c005185601ec0b5871323fe2e0411a826686c300145fb435fa17e0e2a18ec31d000a46945fb87b708421cbc0008005186200146138771224222e435088030392179c30180050a72155c07287cf017a1054254930118310c760028bf708420c7489088b710b2449489088b9222649e4197c71305110c96389831905110c86000892e863f00044b3430d807a4782183c03d22710b4e20893c8834b00140d2429980020a6215cc5ab0c09033e14880ce856300046e9428980020daa133c00106dd096e0008366849f00041f340b3800202ca126c00125bd092e3a68516848301fc93b423187f6096a114c345045107c63a681f0845f178c126422d85aa0b4a0fbc4b30839078e12788f10ec5071e28c926482eb16442cc8a7a80030f9400041678e72309a054c943039e1dac054408f83922b842c881752726059c38a808e83732d140028ada8327218c95b8e43226a16d42d98d3483131a1455b4175ab2a51da000c00101fb00f43de400181fa00040acc03d0c9504f60a4867f040903f6000817502b2049409e83df000a2c040c18005007a250c07e85be827b0f7c00281831602001401e8943061214bc00585bf027a203458d4183800a2b720bac00102b204941ef800514fa2b74af38b0082b3056400081250bca1d2c0c68627000a106429793230b222c6a0acc00102b200140ba8a7f145216641ff4175807a085c3a580050c1e179407583ef03324b4c55482671b7e080c1b08d6721a217542c6852f0b1e4c8a0acc3df0002001458080010ed200040ac85e5000a05d434285990b7e4c8a0bad2d306be0cb418c83ef0c621dac2f28005062a50b4342859928ee22dc45c88592226256c1d9878f21be2bf20acc00101d71a14056d399001502a60ac9054811f164429c81c90ed617943018617272622dc45c88bb05621c6442c831f1006444c3178747077202b40f1878f015218ea000c03d185a30bc075808f000205d40c1808f01d6183c2d781910eae000401e876306c220748a58e6909a2084c3d8857b0ba202440a18145025e13fca6c8cdb1b460be46ff418382ea1d5c8fe8191007a20748a5821300fa0b6c1c88319031105d601e80fd8b5e0c92078c91b0425023e0c983df0002023c11089a513b225a44e080fd1299023e075800102ea03c4047803d04260fc418b85a51e9505d620789a71386193c4b592bf030503c63a580eb0b5e023c000803d01e21d8c38987270e661cd41b28c2f02ea0fc40dc933f148209a4394814302924bcc1bb902b090e53620dcc60f0f6a174c3b2917f2512048434b844d02c316444c440f1800203c4075808f0eba30bc01e81750d121bac34c8345037218a40b0891b0d6205ec5a38bf70bca180c3b581cf03de203c721881710b6444c45b83b7077a453c3c7947720aa1c2432d85590ab6157439087cf11d2103431c824b0d0d0586120835f0ea21942078c74b01d616bc04780010c1e00f41f88c870f6a071c3ae85c70ba6175c2ed8c2f200605d40dc82dd05a209041af823f058a0b7c85e84d322fe0584345818f004e02ec07894d90a5a40ac7e8826f201506e6a48818997ee1dac5a381cf076e21748b690e70511060e9da89ce811f11941d8800107e2023c07582650002067401e8345042608d404a8f5f1e5a0ebc42a881b1f5208bca678e811eee10ec7bd408f81d6023c11a831505560a8c352943d0df903f65789174800303ac00092d306c20fbc0c6818280030004232403b844e089412e89c0800300f461680eb0e96183c07e803b185e0634313818908322c1c18b85e10b2214e40c681b90572140418b81f7190e180c313881d22964fe423881b30b86174411894770762150429f8343039222dc45c831f1006079c00084a50eee2f520dcc1c90b2207dc3b5818d007a540c9ad8d03116e02f442c83b9045a0ab436782e7103a452c11f862903f2027c04d80010c6a368a01dcc2f01fa03ac0c6874b0c4e06242c881f7190e106418b803b15f22b941868fb88077183c075874b03720ae4280859103ee1a9c2f086030a72189c40e914b27f211c40d985c30ba208c43ae884720aa00ec45b831f0946306215cc1c90b2207dc2f086030a72189c9ad8d03116e02f418f822d0d9e12ac40e847d27f2133c60c41b983921d2c2c881f70ed6178430185390c4e540c9ad8d03116e22e445d80bd10b20c7c401887f249e08b436784ab103a0eec03293f927261a64389854506da11a43148c0d0d2a1ed207ec0eb031a1d2c3138189037230bc11a85910e9603ac0fb86ad2a0608b407e82a1103903f6367876b160e4d6c45b88590392) (ReplayFast.packedGroup 6 0xce40f04173882e14442344161864a49e20adc8c728c6504489d41579646455c56e41558dbe0912086d0fb033e4852083d10115c503ee0c39199235d03e646b8851235d031660882588047008c00b800f003e037a041d0950b4600046938f9f04ce171c207823f018a020c06fc3d327f5035617182ed056e1ba2062c3890aa902de79383491e51023e2cc817d22c50236211854f0572149c39280de810b0064083403f80020cc201dc3551d810096032861c802b106c910400782aa076406a8109002a16bc0c680250c22184c002803f000e35743db874b138a00ec8be843921a21a4424b8c2f018a306201fc15501aa042401280150c26001400387b7138a00ec042874b22fa06346ae8001212a15f41938333011a4f7499f823f007d02362b880551039001e003842e80b305dc01fc73304cd001e00380fb02ae0052003c46b011a035482a88b7226a164401f800702aa00540028059176a05cc9bf80f90b7a44ac005405981aa0234061851320aa22e444288b7226a00fc0aa80fb00b204243098005035e1cbc4eb800b011e1d1491287a523a61bac3678736811f02dc00a408d821a0166003815503b2005400284a1009a415445b913501f61dec2ff92b9007e4c6c375808d221e540201fc5e701aa023c21a400782aa076400a86110bce001406a8007007e168c02c83c10c3222e444280fb0ef617f436d848b02b6030c25b84150aa1056e01f8155000e016408641578e5a154a02cc53b0f3e124c3e8403f800a309c01f8c1300b22ed460c806782e64c2202cc0d502aa0054003803f000a179c02c913b1826184cab481090a6a076407d877b07c6329c0b086171172221445b91350e5e425460c806701860c8c37591370f461d142dc815b17b1016606a8015007e038402c85e7000a058430b88c30fda063460c9067279502de0ec877b07c6329c397909500ce4f7202cc005182500fe00280d5000e055407d85ff0ef6076402c84a1009a179c0b0803f12ca44ec37591370e8a002a01fc77b03b217fc8de8541092602dc95c85e70c2e22e43508015031a230437383e30e26151c20a8ca709a64f7401f81ba80b3184cab44007838e184c06a81090a66001402c81550f3e00540c686110e060d6c6ff85af02ae1d3c1f4800682af00140b080d5021201642f381e502ae0e320f2c00506b6179c30c88b72b0630820e3d1a501f71e7c07440f98b5e063489d874f07d20e4c07d88cf0e2643c416d8762811b112c2ff851920da46f407d80f90a82009c046842682af1d14a6c835b226d0556012836081cf0634103837e81ab0054002841914a503162f380d4814b0fa42fc408f81ce055a042cc27176a148461740698e6a4afc44590bf04cd01665278a4c804b0acc012805903920014062904d00d2029403dce17183101a6034800500f62ed202cc06900b21edc2f380052a06186445c9113100622dc42c80150b5e07241d88613049e0794042904d176a30bc03d914f014a1c4ca8a8555175e14d485f83591f4502160028a43148e295418d81be80d301643db874b039200540c68627014a00145298c2f13a2002c4ea808e80b30054463825f002a179c00295030c3222e488983ef0f6e17e4389927902490096159802501d246940e4800506ce02940b98bb4804b0acc074829f00b21cbc00a85af07620634308881d051253c41b58611002a06342d783b10e5e0a24a788069049a0fcc39c87630e920d0c01281550392179c00280a520aa22dc45c913510060d940f3904d017a021436e85ff038d0dae3ad9256853f016400a86110c260a7c07443678bce079488680a4853f16bc39791050d4e253c66b86a3246e1b840009247051217e423883830dba170c3ce4059802a0ec40c6861100b203a43978267046a0a7a1b2ca572456291a14fc5af103a099c1448041013600641a1853f0e92430a02cc0150b5e184c1b287bd0e5e441402c9247053e099a02cc0150e5e0014a8186130b5e44141e893e5129e1d3c3088cd7248e099c2fc89852b82010431481f9004e027c31a80590ba233f46ff8df709f238042a288d286cb211400a42b3802a16bc8fa801480d31d349354015802a184c034821722520d92124c6b7213a0aca040c53b093501ee0b985e7221a45a2034c069002b00542108599224222ec8c7808080d30d9489d80f700d244a409780f3026e038430981d9002a01ec02392cb07de06643ab94c7049218443db898d066a133421083670b4210e4868842b09061d742aa43678dd60d9c117804d08f204921b3c005184611e460f436584920014210815117ed0c76282896e84930054247407b8842166400a91211176463c03d8081800a2ed46f6800a80f7108400a8005176a30c40a88bf722760fa407b870306b6001400a8bb502d23c6a00ac0150f6e0c7400a8421010206bc89088b9100622dc89a8005234a1cbc4608249184e05ac03d8745244a30642a58a5280f7001403d8a56849300145238bd917aa05ac8394081863a00542109121116e44d44258613000a469439788c1075a0d943a288d7184e1e945bf816b06b64a742b24015863a00040748327056a15f4199878103b20ec4002803b084218443098015042e27143c391b900b615c42b0857902f615fc277808106ce1cd42aa840f252e10c499f4081a24222ec8c788b90d421664002816b01ca)) (q (ReplayFast.packedGroup 6 0x4e3c47d84010aba165c3898863161e212c87891ef0ce9040612b831280fb199458385e506ce0adc2d781eb120e164482a871d0ed64e3c45c8b0100161a84889819121ee03c485985470f1606ec1098b0f082a1b3c0a2807d12e2031458a408b8cca008c3de808b160e2c8c0c991a516360b6c82a408b8046001404591a5184d022e6b18366808f500419f863f0c8a1d2435783808047008c023808b168e029600386648117008c9018b46808f2c1c011c00504122c8c56e802308321ae40c680050f721d2c3138b1f043e2c6a011c7b708321ae4092818d000a0d9c1da8aeb0f7214bc1d9839700160fbc4638023049e40041478676804706341f783fd0e96432402392cb1cd22c7c3078957138a0cd401183a101162072011c0e103b21bac58c81010e0208bc011863d162a09349bb80a4876b1edc1b384190d7204940c6831107460ece00287b90e962c7c203886b22da561c9fa905516322c3c9dd8b1a84130824002884515b906f63a2800524564ac458081bd163108263cf800515ba08241038b1f0f7a1ae444083af800a4154aba93f516362c54aab8b0e81b3036413043ad846a096a1b0c74f059a0e4a159c361056502361b0808c82ef0d840bb40e786c2039a06ec36101b90e861b093dc81bf0d8406f41e386c2078a1ccc36107f10e561b08586871f0d842c1438786c20e1a1c6c36109210e261b086e487070d844cd424186c209021b5c36127850d361b09306868f0d84981432d86c24a5a170c3612a6507561b081d485b30d8486f42cd86c241d2155c36111e10a961b090ee84c30d84244425986c24cfa0eec36122a5076e1b091cc83670d848e4419f86c2239a0bfc361210d03f61b08650804f0d8401340c586c205fa05bc7b10dfd02863cb800880cf1f241cc83a3074e2a8a025d4d91859002600485a106c2012c337800905be0b6415b872500ce1af432886890549019e0258009007a019c3de824f07860f1429d82df05b2183ca31875d018a028466e942125e219d2050c53b097a15343604067849e03f4026c74b2641012e00482df049e00f455f95150b421554338838280130b341278001056e00f407e80670c1e012c02683ed24860974af8818d071a01e40dd874b0ec645f4004836b21a206ca026c361009603f40338001008e0b7c16c824f056e00f402683bf07920e343a587630f6a199c34486bd27fe19443a980a10167084c01dc03b01660d4c39140b39ed60d6479440a186c21a2435e86670ca2002449b80a1037501361b0804b01fa183c03382df059a0b641278001056e00f41a780b32a6a1914a0987490112084c05b84c91cd207040ee81db0eba473415581bb04c205ec0c7872913360134572838b23062b5205bc2d905be03f4033834f01660004a9a941309421d740cf40a1831e0e22044c0a1069a02da025c0fd05be093c000803d0096084404480a102de0d3477c8f2907d60692050cec71d920d1c760408985be093c000803d077e0e34083404b86c2019c07e82df059a093c00082b704ba0e343a5876322fa199c34486bd0ca21d4c0258089034a3dac7948359007502260b7803a80970b34127825d0002011c16f82d905c20adc01e821707da183c3a5917d06c21af40ec87630cce1a24b0480090ca212f424e87530672096435780a1004e0224025425986c2076412c804b0546238c2c1406786c203f416f82d9049e0adc01e85790b5e1d7c3b08abf00ce0aac08391b90482085a083c21100763cb41ac83531ed500ee01d8ed680cf093c16f803d0ebe0d3c1e480fd0aee00040238abf0f6a1d842d7857905b2019c3949411040a0844792406781fa093c01e85ab0b5e041c0ad8aeb009b00f4002804d16fa2dec0338b78820f041c0028a8916fa2dac003832d1649041e5738aed020e29c21c6c66f2aa5067e1278001007a0fac0cf80c5009a0e2c5738ae522822ba2026c03d000a01345be42a58d261ca41528674818b0994062438b87162b941cc8af887170e8c1cb8ae28713330425e86890cce02ac8d891bd0d5e130c841404d800a01346b18b2487071ef43a58846870316bc3b1437fa76244a419f825c86fb0d447b5437b86f60df480a835120650df61bd8357069240821bdcf211dfe0d2c7854297852e018a1bbc3770dee141c2868c4686ef3154275851318850dd607689de86df16641d293ea844f41548c8849884471d5c111822707de06641ca436786ce2ed21b6c86310d6390c8b6961103e50d9e0028af686cb0d84112936e835b16640be839f2a3206b21b0c9d7000a256a194c5e52c2505960278165005a212c0c087cb107e0bd41be83750e820ca2192c5910bc2185c461886d116e44d44258324843b0ea410e41738806219c43f91950de21bb432e88ab02e50cc63b3839f109e0bd46f4406d839e2f6c450958110b60bcc036432d87364eaa192c1810e8a0e7c8ad94a306f90c6e2f2861485b7159c45b42b991024fd2078c19101e243da15bc9d3000a255a159c22527210a7e592800515a9097e0038030807700ec7644259828a04bc20893c2849b14ec2fd91bd06421c02122c5990b2e29e2046c0db0bf602320f8c6a11006155ca6e80e483cf070c971918483cb1c943a940c5818a1ca20f0c66105d9071e0e194ae832b15040ca832d09a106be0c0925a833f0a940f892f082ef4214877802707ae) (ReplayFast.packedGroup 6 0x2c843b3805f0026447400540138026199403e803d0b3a1eec02f8f590e9e001459087670a76042403d8a7d1eba083c0cc852f0336447c58c856d24c23e5c587405f800a01f433280130f762c842fa80650016017c0378367074a29f4920877880df004c7ac866480cb0014a9e839f15ee400c53e405f800a1994009806500be29f41d28f5915ed0196002807d1602042456e852f1141004e332800500ca02fc002806d00fa1d9c03781891aaa0d9c0098b010126002c04580bd15b9024e04c80050bee04248998add041e055c07191e30d8e1fa425f811e802701b43b38d5506ce17ac00281092b9e1f740058aeb0b4e1d3c161852f0336457c8ca8b1910ca1bac98d83e1002501be03e870b04110096332806500da005458380b90062009403e81250ece2c1c01181c3258a002c0c8874f00de2fdc1958391265e205c48887a306b60fd40bc406faa2e57a447c8160804b01f40928767160e17b42fb8607031205ac037802517ee07243a1924e804b04242fb807d024a062403786c7041e2c1c303913300161d140c091af0b2a05ac29c890912161a848c787c701ca422c0d3843d082a0094609406f8b2a2c1c0b585390a02146c2928c211826142c21f8b470126002c0d1806f02d6225c92783ab0e2620142d38105220902e63dd866480cb199403287bb0249026600284de80cb01b4332801500fa026405c8065000a2b7458a80c124060622060c00512b225543b38109033a16546aa8367017a2c04ae787dd00162bac297915f2902219438987190e2a444c8798433161e12fc0b940bd800a0424899800b0a5e1f7a032c01500fa2c1c0188b4700ca008c55b4065960e3064061816b0b2a02f45fb91330016060406087f71132422c0d7844f03da0394609867500ca4b9a060cb071832030c0b58595017a2fdc89989f3001502f63b385390c0e072473688e51002202c4308903094e10ca05cc06d0cca005403e82b7007a169c05c8b071832070c01880c323121c3c0058bf70e9e03c41958ab703220a641c881bb1332015c1c640b980fa1d9c05c836700f635540c440b9807a01f4341800b0e9e00142d381eb0212182c05c867506222284580832b062e038c8fc83a9031206441c884d10ba61754665955107b502e600283f503fd024e30387450302461c845406d88d62c6a00ac6650d7203040c48093000a25544ac8b230f7604943b3801506ce355458d85f501723904182959d16322c5458790bb00162f7c3e18b00802b001459186b90312005403680bd15ba082c720912916321c0c005839f0dea3da205ec7bb024a169c01e817d017a0344045800a81a300140928767056e4a8c58c874f05860cac0af8235062a514c06a872701ae034416c82a5059a15040c282b302fd02f60be87bb024a1d9c00285a70c16022c005832b25462c64291825b047e19d41d4817d0ece001415b85bf01f24a8c202800b16321bac3a78195069a0c8a036c00516461eec092830515ba01b4690958111f216d405e406d800a0c1456e87bb024a01b42da80bd11f2240c72181aa817b1d9cae7800b06560cbc3c6406d8f7604943b395cf00160cac002830515ba05f48c183a9075a2baa00ac1890f7604943b380051602005458a830500d900560c487bb024a00145808767017a0054ace806d8e762b7200ac7bb024a1d9c002895912aa169c30585c30b9217d458d806d15ba082c7208b19091a0054005874f033216340fe843d01c21bd4ad94015891a165429c85ef0ece181c8d791170e62242438c8715088a111c3509113129210cc0e881d30da222b40b68014817b001458787bb024a1d9c0368add1c8204b458c4093818206243328c31160e00c43d58b07017a002c9268b4701260c1460c4093960e49345a38e411842082c3b380f9217646bc33a8c13121251e429580930d42309c1ae9150817b119c58385a701f6082c5a380f1183217dc294817d02d617cc3b392a3230a079c610880f017a124c350873e81f71d9c583919b183203c45a38e41225230845fb81c90c5903c658387670c0e070c0f8880f2309030633285a70f76083409282b701822c1c01883632c0e10646138163168e0da40e18c310ece181ca038c19041a1d140c391af1212243c3ba83cf21ce308424581c70a4618cc07082d90d8e053422886250b92076c70880ba81830014591807b0f760494a038005162a08341b18b1b000a106456e85ef21ee4bec0da800b0cea02448d7839d161e242407d84170b261a8418c832f0a8d022e3b383310fbd01f66188005164501ee1b3802300f6184c3dd87b9024a00c45838b2300fa098c5838b230b5e06443b7820d233603048e88b15163605c4587407d960e2c8c092803d06ce2c64a9e800b0e061c2c37a8a27204e57dc1d1867480f7008c332808b0f6e01ac0e1807d001646fc03e800b00d60014332812506ce070c2428c270b2e304c07886b9209a01ea078c0050b2e304c2ae8367030e070c2428c271c2e30640788c2126920dd2078d29d109a19d203ec06b000a19941b381eb00fa165c0788c1280fb06440028665024a070c2428c270e9616bc0f591db0376084c12b8bf7049e4e4c389822880d7199409285e506ce07ac583807d1636051400581011602073c19486150ed61c4c1a583a3076e2bac42e8d6722da01ac5874145960e17943a58187072e))) (q (q (ReplayFast.packedGroup 6 0x4045834f067a54bc19f809f013a199c1e382e702ba19ac3b0875b2172036432f81ba81b3022c1a783c705ce0004a9783e30022007c15b808b007a036c08387bd0c020abc1ca409f8cda022c334834f02ba004401e83e30f7a183c02687610eb61aa4353809f0376163406c90d112e5027608086690cda18fc0e2809d01c7022c0008abf067a0d3a04ec1c7038a00040dc86690cda18fc045803d07d20fbc12f81bd0d521a9c1a783410032004404e80e314fa055c0388b0d160645045854157807a2ba40ab914115cd071e0e280010372022c354806707de097c53e83a5074e2b920e2c001037219a4336863f011600f415f834f038a07ec1f187bd14b203c20e2c6690cda18fc0458001069e0cf41a0874f2832209c82f41bd8cd619a485c41b98cd219b40d7c08b007a084401d41ab83563d0c74d82fb1e6d06ae79683551e8e3a8417d8f3e834f0adc3a9809901fa15fc19041a5896603320d1d56f0ea9066e17c8eb4832b06541ab83491fe9065677b834b1de1064e0c98e8d06923a420c9c35706a23a2a0c2c3bf0099005600a8a2a83032df40028ae880ef00bc03b940e82ff088411282e482f320742c5838082eb388c1468f3082af055c5be4173802a295a0b8c277051a38b20b6c5e91f3105ae68e81698d921af41724167943200145094163851e0c5a0b0c28d2049057e2cc8cc92a1504ce246850501da04cc0f993db0ad65472043c087048209820acc2b705c1051631883608037168400d40f187da0dfa006c31500190026004808a81df095436a4085a0d60214191405f80be1f040a280f11c29017e02f80ee82af001c5724145828a1b643e041458db21c7a09ec4e7093d04e603d81888267390c45b881311264f7c2ad9282823f070c2f390cf01150416002806b15b902f6082800100f61c4c045803d023e4694099808b031205a405e41339d9219940c481250b820e94583411f823e06240368b0720b22d1a096c0890115047e045803d000a01ac56d8a6f225e0712082c03d04220406000807a81f73fbc74384b31fd903e60cc84128043116401b8657095e0082072c0e5020606a2078c115021e383a02fc11300bd03be755811d0e3503960728a2c818300f4ab3806b018206e2074cad500d62b92072c06b14690286050808a81c738c470d83591cad0366045803d042a00ea066c037098e151443d87e70892033206ac60d28e5034e7c08f6306aa3cba068c0d11dbe3ec41ab8f9a81a3034478f83551e1103461a983592061031613981331165030e2e9952f07b903065198515169502fe01e8a3100d6294205ecadd00d62c1a04cd537072101ae04c80130f6e01aa05cc03d042102660ac8189011616640be83a5271901ae0008005007a01aa046c7b7049d022e000836680bf1b64755810b1d1100fe00980db007e0af416a82d1011608fc3d8822100be0cb4046813d04c1017e077805e8117004c01f831505aa036c86a822d099e052409c87b1040100fe00987b1007e08dc04580070442026458c851d01ee0b4a04cc221007e08dc13082070126004c11a808b000e135c04c806f01723fe475782f51f8a49b41788fe08173022c003803f046a088411b8261040e004c04984d7013201bc13280db02121284097813703d23a3c728902b1f8a000c28480758fc201d204cc0ab01b606643ab83fd25a643248448389033e0ba4077824f066a009a03ec233163501be0d28a7715e60e6c57c403f8126036c009822100de07641f6849d007e02e4267851d015602f4162857d00fa026411f838e817b147405583ed115e09741bf8137013102e616f82c9064d00fe1f6878103b2088402490d5071e00fc45780f306c901be0458007160e0494110808b000e093c06d80b905d21b2415d81d7001e007c073806f0b7e1eca05cc1eb00461b3c04582210172001c58040b9800e01bca7c812480df01bc1224099a276224482f8589067e14dc05540938f6e004a046c08d025204d4174408d81e6088406c82612762012417481390189022e0098221011a0124020808b0cca1ad416a8790811b1ec4130808b8416199203ec0db01de03cc00987b10f5a1ea41108611064e0b24844869100fa0984013832d026e15042c6869d099d01f607982210022012411f80c5026e44b2037c08d02e901961788fe880bf034c0eb9436808b0114020814e80631c341bf402581c60db48af40158f3e004e0098015160e00c40098b07004a30bc03e800710d22d1a012c013160e009455b80b9000e47dc5a3402580f600560098b0700fa00945a380150172070c02f800b19624ed40b38ab680bf48a48fd8bf6802b01f40098c2f004a2d1c583801510d2199200ac0130c260052012c013160e001c33280159eb20092009c07d000a004c35c80150c26017c0328b01011629f42cc806f0c2e230c43687bd000a29f4397824328662baa037c0050bc217940378b208117001420c8add269e177c2f090031635019603e808b0016004c35c805f002a0014049806514fa46941928b1a80cb001439c8b1b0bc20192049c01301d20052045c013002a184c3de91fb00bf004c00a86130f7a004c00a805f000a4504037d1a516350196002859120aa4d8c45b8add226a06f202fc367000a0e9403d8a7c802701f4009915f000a218c435913522da0ebc8ee8b208027001403e86650f76) (ReplayFast.packedGroup 6 0xd4c76840318036040405c803d012600ac18b87bd0202022c03382d105ae006c004803d049e518c018826900670a7c0c080e900d6047c5444031a8220b3c0a6402b806600ac1688009062e00c40a481471ed23d947948e270cfa173a019c317006205247af403181260afc16b801b02020024018803d049e08441d88e7f1eca3d0c7b18655014e12c41244031814200f41088f668057024c01e87b10f7900a613a828302e1006e0498101003600f4332808b03124b74092401b960e00f405240198f5a51ba00bcf5506fa3b22000c23500020c540b48019044a005c899857d0abe0ccc1554017ab12005a00cc31500020c9c17180170252006200bc23500021d2c18a816b002e1edc000816927fe5824a108641016e0e1c9784017846a000418a80db2856078400b800f003e006c463831e803749f41f78199033d006600c8a3903d2006c110823b0f62098200dc001062a0a8c09382e28033088c3db83ef25a60664130824f2762021c10180f70e1a0d0411d831502d2075200ac08b007a02ca008c2f31ed100263ae8011003600241f18018801300a400d815d002a1ab43b0875d00220274127800902b20f1c1e4802b006216142bf82b705ce00e401982d900fe01841514033811600f410980328073022c01e80db095a084c06080d2806300443ae80150d5a00a400d824f001200f43de802b030a0efc1e3809d0116303c18a82130182034c10c81aa80570f1c0ae82b7031a06640cb802b062a00c2015c2e723620b6406e82a6803700a400a86ad0d4a1d6c3b0875d0022027400082b7007a024c1278a3d00121ef41e383bf030a00ac44890d10b1a14fca978259219224cc00d93c105cd00ce060853501a500c6045803d042e00ea015c03d048e06ba014c75d011600441a74015802a055a00cc08b069e000420980f9032206ba00ac0130eb61d74008808b002a2afc99040158f6e1d6c3b0875d0022027401e87b1002a027c052887703b2000434480290186114c12e800901160e2c00c802b05ae0c5caf88a9300624ec409a905e8063076400082b7067e02ac6e180f70d560e3c215807c8057140412e8001056e00f4173802b05b2037403c85cd06ed00ae15b801f0672417c07e801b20b900660ec800101860974307808b00320b9c015815d08f60342015c2b7011600f416c80dd00f24e94068402985660f1c3a8401b81ee422405582e7025203c200cc1d90c1e000415f825d0186234418b8019026a03dc0184019a76e052425d40158eba038c008c001007a49c4015801921aa564400880150ec206ec0da8191031a055419f821307c60efc02380330f79005600a803d00520844000801921aa5644008802b24e2027401e801b02aa0cfc1f183bf0c8a1ef435780338d561c3200dc6110eb61d8401580010032564400883cb001e435416882dd014249c404e803d0332027c3de879907c600e41a0858d0d161924357846f029e07d400d40298eba000400c90d52b2242e400a810900520b4416e82c524e20284045803d00663b247a18e7f1ece3d847b580a7034900ce0198ed71c563d4c0b7828703420014538403386ae39cc7618ed31d9e029c35b84b301921f8c3f390a911c21f9200ac0010032564486a802b05a20b7405082c524e2027415b808b007a085c00a875d0f6e42e4127818510ee115c019806702b60cdc12c929901ca04140d483a7143100ce3778f431cfe3d9c7b08f6b14ce1adc38e81f6802b00f410b800100324354ac8875b0ec2004401582d105ba0284938809d007a1ef43cc83e302aa00e41a086450d5e00cc308819901b211ecb078015099e0ddc2b74033802200041a0864900720f2c0079271007a077c00d8033019614642e580ff035204140b940338a621834b0785dd070a04f42748e988037133c30e858108964e6a00cc013046e0a4c01582d105ba0b140009271013a0adc01986890f5a1ec43ae87610f6e1ab412783c900a2016ca978019067202ac06a84ef09ce02ec013818f00360e3c045803d0422052c0d48a6702ce048c5298227017d0066a97860f056e096419f801902ba4ce202dc6ad0526022c01e88c707260644108801b020a05bc76640518c1e0adc01e805f00a20cdc4638145034e064412c879b0422054c081405182ba16242bf8001056e0cfc02883951b8602aa028c589056e014402d802700e632dc0554073807a03041098f7880bf000404c952f0b1a43444488051829e017c091806b14a500ce0158185011900ae0ab83b10eba0b4416e80a1058a0004938808b020e0dec38880a70d6e3a7c414882d105e42dc85487d9215a238401980511c363c34779802b022e1f940648f07094212c42768f0880a3022c050837b058a1c4435b82dd020e029c168800124e20654028834b0fca3bf486a829312c50146475802b022e032425084b10966244c2768f1c8067022c162871105ba041c05380a106f60b44000927110e200cc0c9819506ae0d24727901d050e045c0d090d500e60a4c0288fc08327022c16e8107006602841bd82c50e22029c168800124e2064c4758fff205e045c06484a1096213b4489419385a2000404583511fe6404c86a829305de1f6a083c19310bd027604e86690cda1aa408341578126093a083c0e3013e004a071c00100f606ba06cc00104be027e0ad808c813b18fc336866901c6)) (q (ReplayFast.packedGroup 6 0x3a5475a8f7102562ce402e882703d24f840f581990056487c310861f0032546a015c0030046085a010c0090072401401b8009007a397401c90050042044475a80470006012481c40218056000c0208009007240140108057052600da02bc0090072401481c8047007a000c154819b00930024347863705d1010651a8005144500f60048039200a00f41798fe8807b0024020803d1f9d01060048021008200e480280031bb637741488057019e4c3c2d682f91d6a0d940c5868c807b00241809039047a3ad201cc021057a00240108fe9007a0a3c02c402b801200ac0108067001200e417f8eb48057002401c802b1d6900e600482650092397402a803920090156132803c8093008402486eb000602bc13280550082026c2d8931b2741012600482650042000c6ed8ddd00be002401080490012000c1328041012e015404d85ad1bb6377480282e906ca062c3468fcf04de409202fce6b01de32aa024c2bd0091016e280830c80b30bf47e7403b801240947d2822b06a63c52010c00900764014010800900a33dc400e903880933f3c17e8fe88077002418482ed004200dc00490390d1e3dc2010c0091d6a0084015c2f9200900860048eb500420b0402c402180123ad47d282ed05d6008401580090006552c024402b80120bb4001802b04ca0c5a015c00900564104824867d1f4a196474a803b1cba1174272403b80120bb4001827b007500f6001831680770024024402b80123e948248e9505da40940158e5d1e2a0a0c01a835303420b2cadd402b8012000c0218475262e0122010c009044a3ad474a86eb0006411408784d90056397401d904900424104021902505060c047e78295010a28ea01dc0090056397475a821b009100ae0048eb5208a136474a86eb0056412401d80091d6a3a54822810f0006410426789fd095e41ac52e403b8cd6002475a8ddb1bba0c0414b8fce8057196433e828508be1392001c00900b6014482480631f4a000c75a803b1cba013c084803d008e0524015904480b70024028904900c63e9401e828500e5014600480631f4a014472e805b0502409202dc00900ca00f4001805b00c6014472e866b2082194c74a8fa5006a3ad402f845b095e5024ac540518012000c75a803d04363f3c028800900ca02dc81c40658012016c03182eb007a376c6ee82971f9e01d482580650b6d01d6004800306023ad2031c063007a01d4147867480eb002403a8fce8077002401d803c80eb002401e80031d6a0af42f84063801200f4031807380763972031c009007a018c033c2bd1fd1018e00480672092000c75a826500c60bec7e74063801219b46ed8ddd00c5019e004816080bf1afc822405b80121aec01e404986023f3a01ec00900063ad4802803d0012016c0248fcf200a017c17492d500cb1ec481c405f8012000c75a82c700c9016e00490051f4a0bb402d904904fe3dc400480031d6a042409d81411cba4114027802a80b700240248fcf05ca0bb406b80db24da4b540b48fa5200a05fc0018eb50212376c6ee851f1cba013c13e80470282411402d95a1208219ac8698c810366018c9dd83990cc5016e004853c809300240018eb505ea4012001c00900be002402381291d2a012409784cf00ce0bb48028009208a41042578e5d08b604246ed8ddd186a3064241800506161b5c00180751f9d01260048047025e04a403382e905da40146ed8ddd00e6012482582f71f9e1b5c81c81f91c664c6c22592670af2016a024c00900e6019c023812905da19e402482e9016a04bc0bf86c9147201e407a844b00fa05dc344960a80fb1ec4870864280f3002403c40738012019c023812905da102c039904b00f3571c81c40738012019c023812905d20bb485f867f0d36102c80286eb05ee3f3c71981f90346004a035c7b90025019e00486c480bf04dc7b8405ba17e4bbc32388ee80b30bfc7f440518602412a023c0091ee100f617c904a8077050c7b84039801209c41458fcf2b8a412201bc2f71f9d00ce0f58022805300a413a803304da38c2019c28504f100c63328007160d00be01b88b52156031a015c02f04a5009e320864d0dd205fa00bc343067e0ad411f8026802300240188149026a04fc15b81910316063c2c58579041a0424af58033002200ac03d828904ce016403483430c520b5415e823f00720ec419184cf004e140c05180171fae3af417d8fee802f005c7388e8705f63a1200bc01701f63bb47f680cd1fe1005e00b8fd305f63aea008c031031e052409a813f056e062c0d885890af21204335801100730b5415e8049004e1e6c8bb90d30cfe50da019c031053a0042018c58b09a900ae31f86450d5d006eb0785d11c95005e01b80a71e6a12cc20f4015a01a116480440119306099c1b34009807a040400d8211011600ac0048ecd1efa0d5c7af4009811600ac00b8015058a0024018803906ae3d247a180330f62004201cc08b0056005c00a82c500123b1476180330f620bcc76a4033877e006c1fb4031811600ac00b83bf002a0b14004801b1ea63d1c1fb87b105e63e0a00bc01700623b5c1a48f5a80630d2c1ab8ec68057006c05e4015802a022c0448093049e0efc766808b06a63d7a00ac12d02ae0efc796400985a2006c0048315017a0052004c02b0062040404582d10036002401e8317028e052401981750506) (q (ReplayFast.packedGroup 6 0x62400a85992a160484461871310da090c879867480031994002801715ba004caf881890b3207643c083ed00061edc70b801d106e049458d88b911861a844368dab06ce0ac4000800d0015005e00180171c2e01b200bc005002e2c04332800320aa22dc45d8e43231e00840058013056e009c1b3807b09320622013c3eb22620ac49398061070500860028187299203848368028802f001400f80171635007e70b8002802f1994002800320aa22dc72191c701c241b49ea4003803e002c33280170026000c0028add00ee165c010801d116e390c0138b0100662c6c01c818923fa01ea01cc17d044e08741b383f50ce900ce00282b7002610b412b81e5031209640be8029aa4a2c6200ec665003a004a013c0130006005c0028add0cca01dc2cb885900f2073c4a1876b061253dc1dc86cf055a036c02f4021803e002c33280170026000c0028add005201dc2cb80210f6e518c30d8125160222dc4a1876b039e216418494f7008e01241dc86cf02820ab402f401f8cca005c0098003000a2b7401480770b2e0adc0c388f5004e147424991f10cea007c0e085b50b7a073c30b8b01116e1e04721808129922c6c07084f90aea15ec8d68125120e0d9ca7e802f8e961be437d81dd03c5007e3328013003e414a013c6650026000c0028add00ee165c58c80730c3622dc721888d20a616ec26e40178cca01dc2cb801300062c1c5a3955f116e390c4bf8017160e199403b85970026000c5a3955f116e223401480271842012ca6d4027960e1994aaf88b91006070c15b80130df21bec0178bf707d61edc092803322620cac0ee80270d3d00ce1b3807b11960622017c6652abe22dc721916100570dc4332955f1172444c40188b710b2070c00987b7024a49e40df826b021a1c4c18c828906cd005e0098003168e00ac00b40298026000c3758029168e005c375802b81c203b4a7f8c2080531bac010866500ee165c0098003000a2b7430d88b71c86006407080ed29fe2c62010c66500ee165c00980030a0201cca7e80e1002e001456e8019003f390c45b801da8ee01e200cc005002653248e3800b28c62c0200bc66500ee165c0098003160e2d1caaf92a1116e061c721800b238e518c5fb400da3e219d2004c7b9000700c4001800d00fa1ee403c800500ee01cc3328b011632165c2f293d10ed622dc45c8859111a444c3c786cf001200cc00a83ef1302003e0428aa8801310fc00286eb09ba4ba42dd8b150772036c01f804080071ee403c807700060c2433285970f65000e03e80f70e9600343dc80790f12000c52489810012003c00a85af031a081c1a381b6802b03ac332400f81ee4f1427e84fb0aea16242bd86cb04620072001c01500061ec401d4003801a001403c878900fa1be400b851d00120084382800f003e075c07380190b7e00041b3806f0676015400780b100c6028c3dc807d0212001416480030cca1ec4028802b228200ba010c51d0df21ec40048043004200a401c404380be00a606b814104c1005e07b819904460fbc10282030bb2075c15d80170282147402f8039004319cc374401781ee417c16993b3008a0b6401c4015801a140403e80f7002a13ec3658020802b01f400280790a021e2400a8019002e16fa00cc7b10079005e15b86f901ee005c06b87b105a5005e01c805f047200fc374401580fa03dc3a5800d044a1b2c38284f9001e15d42c4857b0031003603e874b0f7201e43c4800500ee0fb402d80572be24c84364801720be22440bd8589001a14040398cb705a614dc06b8a7d005201140a7805906d6010c37486670b7e0052014c59b06120c5433a8071075248ca006c01700fe01f400283ed276e1e040148891032e417c032803d001a16fa014c1490075005e03f807d0f7203dc03983ed0e964c8402d80f721121a2402e870d03d203cc02b8781010a4ec40298017000219d401481310189021609b803a80ff0fb43a5932100b601f40cc913b01ee092c844407d8d721ee433282b900ed01e63db81248033183c3d8801901aa0b4a03bc70718250106156804080eb061c2cc839f192501ce0258005161e2c64284866480cf001458c40278af2162c0f140098012009a032c00901bd018e004835e80bf0024174405d801215f202dc009064d016600482ec80af00241e94055801205b2029c00922590146004903480930024823404780123dca020c00905d500f600490008077002481b403980120b8a01bc0091cb100d600490228057002474940218012152200ec0090ae5000e015801d0042000c3dc8a53000a28ac3dd8a292a3e24444368494805700240158f70803b00247b8801d0057000c10b80330425007602d8009003a4014822811b1d2a045475a811d1cba3dc427a9038803b002400e80511d690076004801d1d2a00ac7e7800300a6042c72e803505360c5a01ac0090042412c74a80031f4a0bac01a8055062e0a84824902500762064412825120720dc41b9901b079a437200ec009008e0b047f4802b1f9e40e400e82fb1d6900ae00480212096000c1678e5d0056058c01b8eb502163a547b880090042412c1678e5d0006058c01b8eb5009e3e94aa590490cb20c5c1328039042e067403b845708ba130429a40398a020c1a01bc0090d26278c23182ea80570024010904b059e397434980031bb6377482281190226) (ReplayFast.packedGroup 5 0x358665000a07ac01181890b3200040098003061e1ecc03c40058006024c0358665002a0494012800080072c1c035800300d602940358001031200540478664800701ec002802300261994000810903d6084c04a806d20aa22dc721800317ee20341b44005804607ac0098665000a1edc03d80010212084c092809500da415445b8e43000602a45804003a3fa0c0a000c6b900261edc00987b90016008c0c48015024a1994a8588b7111a00043408013001a0fbc00380e101ee000c246850509c21bac0074007801600540cc801307de008c0c481250cca542c45b874b000e002400086810bde44ec00d820513022c0400181c10dd61dac18e400d8016008c0c480150062049405686648017006400e80170312004c3dc8665001a2c1c0e1801123fa002c9da806d0e6a020a008c00d160e004c3dc8665002e062400c801d00021a0409285ef17ee0044036853920aa164445b88b929f23e9c40184ab1cd90046009874b00d2189c04a873521e202440088675006e00f41438034801b004c3dc8665002e062400e874b00320494002800d00da01a49f2873521e2002c041867516020e7418d400d800a004c3dc8665024a00043409055118621b40548b010042004c00b81890b5e006400e82b723fa0134005802f0019006600e80170312000434081250bde004c3d787b10f72007c332800512aa2564013806d20aa164445b88b91176390c442887f003203840998003288201dc287930912e2105c38987190e2a0e0434c846108d2110c9f88441005a16ec0e581cd115a1b4425a402780261ee433280010d0201a480192bf0c4e1cd421580910b8a16240bc927b09ee00860998002803f2c1c0e180130f621ebc0c480010d021ee4332801f00da01a49f29003257e189c39a842b0122002c2e2858902f249ec82984f71c864d24204401f960e004c3dc8665038616449da800b07d600ac5fb401d8272005e0008681024a17bc00b800512b225540be812500261ee433293bf116e390c8b08b01003a0d140f7950d0382072c0e682b10016057c1cf81ad00ea00b4027816526c9007600987b90cca0dbc1b34017960e004c8c28e43116e1ee400e85990cc900560c18b468003004c3dc80008007019c610400189420004583801f089200540008b0700622d1c0e180030cca0adc00990550b2222dc7218093024a43ec1b3802712fd00560008bf700022c1c0188b470006199425080150b5a024470b844920aa22dc721924706f100565838031168e070c332818902a20f541b3888b00d9000600186650026001400b800116021edc092876b0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34238 : (runProg 6 (evenMask 217) (s34238,get4 s34238 0) p34238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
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
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h56 h64 h74 h78 h86 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R (R Z7652 u30 30) u31 31),(R u1 Z3 1)⟩,⟨Z774,(R (R Z4713 u56 56) u120 120),Z774,Z774⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R Z5739 u56 56) u120 120),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R Z2381 u78 78),Z6666,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z175,Z3656,Z175,Z175⟩,⟨Z1003,(R Z4927 u96 96),Z1003,Z1003⟩,⟨Z1885,Z5984,Z1885,Z1885⟩,⟨(R u49 Z2588 49),(R (R Z6924 u16 16) u31 31),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3878,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1167 23),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2049,(R Z6218 u74 74),Z2049,Z2049⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7246 u74 74),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4252,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1398,(R Z5381 u96 96),Z1398,Z1398⟩,⟨(R u107 Z2235 107),(R Z6418 u31 31),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3147 109),(R Z7386 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z7728,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R (R Z5770 u56 56) u96 96) u120 120),Z1756,Z1756⟩,⟨(R u128 Z2480 128),(R Z6762 u74 74),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z193,Z3713,Z193,Z193⟩,⟨Z1034,Z4991,Z1034,Z1034⟩,⟨Z1943,Z6044,Z1943,Z1943⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7066 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4012 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1267,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1267,Z1267⟩,⟨Z2082,(R (R Z6264 u16 16) u31 31),Z2082,Z2082⟩,⟨(R Z2970 u60 60),(R Z7288 u74 74),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨Z1421,(R (R Z5594 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6464 u31 31),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7453 u30 30) u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3561,(R Z7778 u30 30),(R u65 Z64 65)⟩,⟨(R u86 Z927 86),Z4798,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u43 Z1792 43),(R (R Z5813 u56 56) u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2510 113),Z6801,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z258,Z3763,Z258,Z258⟩,⟨(R u86 Z1124 86),(R (R Z5032 u56 56) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1982,Z6112,Z1982,Z1982⟩,⟨(R u113 Z2713 113),(R (R Z7173 u16 16) u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z394,(R (R Z4108 u56 56) u120 120),Z394,Z394⟩,⟨Z1305,(R Z5269 u96 96),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3015 43),(R Z7320 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z618,(R Z4514 u96 96),Z618,Z618⟩,⟨Z1494,Z5641,Z1494,Z1494⟩,⟨(R u109 Z2313 109),(R (R Z6538 u31 31) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,Z7520,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,(R (R Z4879 u56 56) u120 120),Z986,Z986⟩,⟨Z1858,(R (R Z5858 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z6858 u31 31),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨(R u86 Z1141 86),(R Z5075 u78 78),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2020,Z6154,Z2020,Z2020⟩,⟨Z2777,(R Z7200 u74 74),Z2777,Z2777⟩⟩,⟨⟨(R Z455 u74 74),Z4192,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1340,(R (R Z5308 u56 56) u120 120),Z1340,Z1340⟩,⟨(R u43 Z2216 43),(R Z6362 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7355 u16 16) u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4620,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1552,(R (R Z5683 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u45 Z2330 45),(R Z6592 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,(R (R Z7589 u31 31) u92 92),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R Z7660 u31 31),(R u1 Z12 1)⟩,⟨Z810,(R (R Z4717 u56 56) u120 120),Z810,Z810⟩,⟨Z1678,(R (R Z5748 u56 56) u120 120),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6702,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z180,Z3675,Z180,Z180⟩,⟨Z1007,(R Z4942 u96 96),Z1007,Z1007⟩,⟨Z1889,(R Z5994 u30 30),Z1889,Z1889⟩,⟨(R u113 Z2602 113),Z6976,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,⟨Z1201,(R (R Z5155 u78 78) u96 96),Z1201,Z1201⟩,⟨Z2054,(R Z6236 u16 16),Z2054,Z2054⟩,⟨(R u49 Z2902 49),(R (R Z7251 u74 74) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z532 43),Z4296,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1404,(R (R Z5399 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u107 Z2239 107),Z6430,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3158,Z7405,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3521,(R (R Z7739 u30 30) u92 92),Z35⟩,⟨Z883,(R Z4766 u78 78),Z883,Z883⟩,⟨Z1771,(R Z5777 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2491 49),(R Z6773 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3721,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1040 u92 92),(R (R Z4998 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1950,(R Z6070 u31 31),Z1950,Z1950⟩,⟨(R u124 Z2669 124),(R Z7110 u31 31),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z381,(R (R Z4036 u56 56) u120 120),Z381,Z381⟩,⟨Z1279,(R (R Z5204 u56 56) u120 120),Z1279,Z1279⟩,⟨Z2090,(R Z6274 u16 16),Z2090,Z2090⟩,⟨Z2979,(R (R Z7297 u16 16) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R Z588 u16 16),Z4480,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,Z5603,Z1430,Z1430⟩,⟨(R u107 Z2275 107),Z6480,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3239 128),(R Z7463 u31 31),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R Z7787 u30 30),(R u65 Z71 65)⟩,⟨(R u23 Z941 23),(R (R Z4845 u56 56) u120 120),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z1804 43),Z5830,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2515 113),Z6823,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3769,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1128 86),(R (R Z5043 u56 56) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1988,Z6120,Z1988,Z1988⟩,⟨(R u113 Z2720 113),(R (R (R Z7178 u16 16) u74 74) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z399,(R Z4142 u78 78),Z399,Z399⟩,⟨Z1310,(R Z5275 u96 96),Z1310,Z1310⟩,⟨Z2177,(R Z6320 u31 31),Z2177,Z2177⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7333 u16 16) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4539 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1498,(R (R Z5648 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u109 Z2317 109),(R Z6550 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3324,(R Z7526 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z150,Z3617,Z150,Z150⟩,⟨Z991,(R (R Z4894 u56 56) u120 120),Z991,Z991⟩,⟨Z1863,(R (R Z5871 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z6871,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z315,Z3842,Z315,Z315⟩,⟨(R u86 Z1145 86),(R Z5083 u78 78),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2026,(R (R Z6170 u16 16) u74 74),Z2026,Z2026⟩,⟨(R Z2781 u120 120),(R Z7216 u74 74),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z471,(R Z4214 u96 96),Z471,Z471⟩,⟨(R Z1355 u92 92),Z5352,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2222 43),(R Z6370 u31 31),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3113 45),(R (R Z7359 u16 16) u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4676,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1610,(R (R Z5694 u56 56) u120 120),Z1610,Z1610⟩,⟨(R u45 Z2334 45),(R Z6608 u31 31),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3392,(R Z7601 u30 30),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R (R Z7688 u30 30) u92 92),(R u65 Z21 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4732,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5755 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6725,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z185,Z3683,Z185,Z185⟩,⟨Z1018,Z4951,Z1018,Z1018⟩,⟨Z1913,Z6010,Z1913,Z1913⟩,⟨(R u113 Z2613 113),(R Z6999 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z3886,Z359,Z359⟩,⟨Z1218,(R Z5163 u78 78),Z1218,Z1218⟩,⟨Z2062,(R Z6244 u16 16),Z2062,Z2062⟩,⟨Z2942,(R (R Z7259 u30 30) u74 74),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z548 107),Z4312,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1410 u92 92),Z5410,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2243 43),Z6442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3183 u30 30),Z7429,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R Z7757 u92 92),(R u1 Z39 1)⟩,⟨Z907,Z4779,Z907,Z907⟩,⟨Z1777,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1777,Z1777⟩,⟨(R u49 Z2496 49),(R Z6783 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1057 23),(R (R Z5008 u56 56) u120 120),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1959,Z6080,Z1959,Z1959⟩,⟨Z2681,(R Z7131 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z385,Z4056,Z385,Z385⟩,⟨Z1286,Z5241,Z1286,Z1286⟩,⟨(R Z2099 u120 120),(R Z6284 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z2986 124),(R Z7302 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z596,Z4492,Z596,Z596⟩,⟨Z1466,(R Z5611 u96 96),Z1466,Z1466⟩,⟨(R u45 Z2299 45),Z6506,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3246 128),Z7477,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,(R Z4863 u96 96),Z960,Z960⟩,⟨(R u107 Z1827 107),(R (R Z5839 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R (R Z6840 u31 31) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3793,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1132 86),(R (R Z5052 u56 56) u120 120),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1993,(R Z6134 u30 30),Z1993,Z1993⟩,⟨Z2742,(R (R Z7183 u16 16) u74 74),Z2742,Z2742⟩⟩,⟨⟨Z403,(R Z4168 u78 78),Z403,Z403⟩,⟨Z1317,(R (R Z5288 u56 56) u120 120),Z1317,Z1317⟩,⟨(R Z2203 u74 74),Z6334,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u107 Z3037 107),(R Z7340 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z637 45),(R (R (R Z4573 u56 56) u96 96) u120 120),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1507,(R (R Z5659 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u109 Z2322 109),(R (R Z6570 u30 30) u31 31),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,(R Z7540 u31 31),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨Z995,(R Z4905 u78 78),Z995,Z995⟩,⟨Z1873,(R Z5962 u74 74),Z1873,Z1873⟩,⟨(R u113 Z2554 113),Z6895,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z330,Z3854,Z330,Z330⟩,⟨(R u23 Z1151 23),(R Z5116 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2035,(R Z6186 u74 74),Z2035,Z2035⟩,⟨(R u23 Z2805 23),(R Z7227 u74 74),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z477,Z4232,Z477,Z477⟩,⟨Z1360,(R (R Z5359 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z6386,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3121 45),(R (R Z7366 u16 16) u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4688,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5704 u56 56) u120 120),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u45 Z2338 45),(R Z6616 u31 31),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3417,Z7621,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R (R Z7697 u30 30) u31 31),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4741 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1748,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1748,Z1748⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6748 u16 16) u74 74),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3707,Z189,Z189⟩,⟨Z1025,Z4982,Z1025,Z1025⟩,⟨(R u109 Z1930 109),Z6032,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,(R Z7056 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z366,(R Z3980 u78 78),Z366,Z366⟩,⟨Z1254,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1254,Z1254⟩,⟨Z2076,(R (R Z6257 u16 16) u30 30),Z2076,Z2076⟩,⟨Z2963,(R (R Z7266 u31 31) u74 74),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z557 107),Z4445,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1415,(R Z5588 u96 96),Z1415,Z1415⟩,⟨(R u43 Z2249 43),(R Z6456 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3200 128),(R (R Z7444 u30 30) u92 92),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R (R Z7772 u30 30) u31 31),(R u1 Z43 1)⟩,⟨(R u86 Z922 86),Z4791,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1781,(R (R Z5803 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u49 Z2505 49),Z6794,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1078 86),(R Z5019 u96 96),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z1967,(R Z6102 u74 74),Z1967,Z1967⟩,⟨(R u49 Z2693 49),(R Z7149 u31 31),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z389,Z4104,Z389,Z389⟩,⟨Z1299,(R (R Z5254 u56 56) u120 120),Z1299,Z1299⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6300,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2991,(R (R Z7311 u16 16) u30 30),Z2991,Z2991⟩⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R (R Z4499 u56 56) u120 120),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨(R (R Z1490 u30 30) u31 31),(R (R Z5628 u56 56) u120 120),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u45 Z2309 45),Z6522,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7504 u31 31),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,Z4868,Z982,Z982⟩,⟨Z1849,(R (R Z5849 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R (R Z6848 u30 30) u31 31),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,Z3810,Z286,Z286⟩,⟨(R u86 Z1136 86),(R Z5067 u78 78),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2006,Z6142,Z2006,Z2006⟩,⟨(R Z2759 u22 22),(R Z7191 u74 74),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4175 u56 56) u78 78) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z5296,Z1327,Z1327⟩,⟨(R u43 Z2210 43),Z6352,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3045 107),(R (R Z7345 u16 16) u31 31),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4582 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1516,(R Z5666 u96 96),Z1516,Z1516⟩,⟨(R u109 Z2326 109),(R Z6584 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,(R Z7569 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z166,Z3639,Z166,Z166⟩,⟨Z999,(R Z4912 u78 78),Z999,Z999⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R (R Z6909 u31 31) u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z3873,Z341,Z341⟩,⟨(R u23 Z1158 23),(R (R Z5128 u78 78) u96 96),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2044,(R (R Z6202 u31 31) u74 74),Z2044,Z2044⟩,⟨Z2827,(R (R Z7238 u74 74) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z485,(R (R Z4239 u56 56) u120 120),Z485,Z485⟩,⟨(R Z1383 u31 31),(R Z5373 u96 96),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2230 107),Z6406,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3139 109),(R (R Z7371 u16 16) u31 31),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z758,(R (R Z4695 u56 56) u120 120),Z758,Z758⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5715 u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u109 Z2358 109),Z6638,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3433,(R (R Z7644 u31 31) u92 92),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R Z7654 u30 30),(R u1 Z4 1)⟩,⟨Z775,(R (R Z4714 u56 56) u120 120),Z775,Z775⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z5742,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6678,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z176,Z3658,Z176,Z176⟩,⟨Z1004,(R (R Z4933 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1886,Z5986,Z1886,Z1886⟩,⟨(R u49 Z2590 49),(R Z6926 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3879,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R u23 Z1169 23) u31 31),(R (R Z5148 u78 78) u96 96),(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨Z2050,(R Z6220 u74 74),Z2050,Z2050⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R (R Z7248 u30 30) u74 74) u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z525 43),Z4268,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1399,(R (R Z5386 u56 56) u120 120),Z1399,Z1399⟩,⟨(R u107 Z2236 107),(R Z6420 u31 31),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3150 109),(R Z7395 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R (R (R Z7733 u30 30) u31 31) u92 92),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4752 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R Z5772 u96 96),Z1768,Z1768⟩,⟨(R u128 Z2481 128),(R Z6764 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z194,Z3715,Z194,Z194⟩,⟨(R Z1036 u92 92),(R Z4992 u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1946,Z6048,Z1946,Z1946⟩,⟨(R u124 Z2662 124),(R Z7086 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4032,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1275,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1275,Z1275⟩,⟨Z2084,(R Z6266 u16 16),Z2084,Z2084⟩,⟨(R u124 Z2973 124),(R Z7293 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z581,Z4468,Z581,Z581⟩,⟨Z1424,Z5596,Z1424,Z1424⟩,⟨(R u107 Z2272 107),Z6470,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7455 u30 30),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R Z7782 u30 30),(R u65 Z65 65)⟩,⟨(R u86 Z928 86),(R Z4828 u96 96),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u43 Z1793 43),(R (R Z5819 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2511 113),(R Z6810 u31 31),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3764,Z262,Z262⟩,⟨(R u86 Z1125 86),Z5036,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1983,Z6114,Z1983,Z1983⟩,⟨(R u113 Z2714 113),(R (R Z7175 u16 16) u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z396,Z4116,Z396,Z396⟩,⟨Z1306,(R Z5271 u96 96),Z1306,Z1306⟩,⟨Z2155,(R Z6314 u30 30),Z2155,Z2155⟩,⟨(R u43 Z3016 43),(R (R Z7322 u16 16) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4516 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1495,Z5642,Z1495,Z1495⟩,⟨(R u109 Z2314 109),(R (R Z6540 u31 31) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,(R (R Z7522 u30 30) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z988 u87 87),Z4881,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,(R (R Z5859 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z6863,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3818,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u86 Z1142 86),(R Z5076 u78 78),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2021,Z6158,Z2021,Z2021⟩,⟨(R u86 Z2778 86),(R Z7204 u74 74),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨Z460,Z4204,Z460,Z460⟩,⟨Z1342,(R (R Z5309 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u43 Z2217 43),(R Z6364 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7356 u16 16) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4632,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u86 Z1554 86),Z5687,(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨(R u45 Z2331 45),(R Z6594 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,(R Z7591 u92 92),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z7661 u31 31),(R u1 Z18 1)⟩,⟨Z812,(R (R Z4718 u56 56) u120 120),Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5749 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6713,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z181,Z3677,Z181,Z181⟩,⟨Z1008,Z4944,Z1008,Z1008⟩,⟨Z1890,(R Z5996 u30 30),Z1890,Z1890⟩,⟨(R u113 Z2603 113),(R Z6982 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3883,Z354,Z354⟩,⟨(R u23 Z1206 23),(R Z5159 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2056,(R Z6238 u16 16),Z2056,Z2056⟩,⟨(R u113 Z2928 113),(R (R Z7253 u74 74) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4298 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1407 u92 92),Z5403,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2240 107),Z6434,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7406,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R (R Z7742 u31 31) u92 92),(R u1 Z36 1)⟩,⟨(R Z904 u22 22),(R Z4767 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1772,(R Z5778 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2492 49),(R Z6777 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1041 u92 92),Z5000,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1953,(R Z6072 u31 31),Z1953,Z1953⟩,⟨Z2670,Z7112,Z2670,Z2670⟩⟩,⟨⟨Z382,Z4044,Z382,Z382⟩,⟨Z1281,Z5206,Z1281,Z1281⟩,⟨Z2093,(R Z6278 u16 16),Z2093,Z2093⟩,⟨(R u124 Z2983 124),(R (R Z7298 u16 16) u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z589,Z4484,Z589,Z589⟩,⟨(R Z1436 u60 60),(R (R Z5604 u56 56) u120 120),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6484,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 Z3241 128),Z7468,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3572,(R Z7791 u30 30),(R Z87 u74 74)⟩,⟨(R u23 Z943 23),(R (R Z4855 u56 56) u120 120),(R u23 Z943 23),(R u23 Z943 23)⟩,⟨(R u107 Z1815 107),(R (R Z5833 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),Z6824,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3773,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1129 86),Z5045,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1990,Z6122,Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R (R (R Z7179 u16 16) u30 30) u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z400,(R Z4144 u78 78),Z400,Z400⟩,⟨Z1311,(R (R Z5281 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2178,Z6322,Z2178,Z2178⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7335 u16 16) u31 31),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4540 u56 56) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1499,(R (R Z5649 u56 56) u120 120),Z1499,Z1499⟩,⟨(R u109 Z2319 109),(R Z6552 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,(R Z7528 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨Z992,(R (R Z4899 u56 56) u120 120),Z992,Z992⟩,⟨Z1866,Z5903,Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z6872,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z318,Z3845,Z318,Z318⟩,⟨(R u86 Z1146 86),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2028,(R Z6174 u74 74),Z2028,Z2028⟩,⟨Z2787,(R (R Z7217 u74 74) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z472,(R Z4216 u96 96),Z472,Z472⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5353 u96 96),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u43 Z2223 43),(R Z6372 u31 31),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3115 45),(R (R Z7360 u16 16) u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z724,(R (R Z4677 u56 56) u120 120),Z724,Z724⟩,⟨Z1611,Z5696,Z1611,Z1611⟩,⟨(R u45 Z2335 45),(R Z6610 u31 31),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3395,(R Z7602 u30 30),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R Z7690 u92 92),(R u65 Z22 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4733 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5757 u56 56) u96 96) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,(R Z6732 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z186,Z3684,Z186,Z186⟩,⟨Z1019,Z4979,Z1019,Z1019⟩,⟨(R u109 Z1918 109),Z6012,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),(R (R Z7001 u30 30) u31 31),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3906,Z360,Z360⟩,⟨(R (R Z1227 u22 22) u56 56),(R Z5166 u78 78),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2064,(R Z6248 u16 16),Z2064,Z2064⟩,⟨Z2946,(R (R Z7260 u30 30) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),Z4424,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1411 u92 92),(R (R Z5413 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2244 43),Z6450,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7434 u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R Z7764 u92 92),(R u1 Z40 1)⟩,⟨(R Z908 u22 22),(R (R Z4780 u56 56) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1778,(R Z5788 u96 96),Z1778,Z1778⟩,⟨(R u49 Z2499 49),(R Z6785 u31 31),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3741,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1067 u22 22),(R Z5012 u96 96),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1962,Z6084,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R (R Z7137 u30 30) u31 31),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,⟨Z1287,(R (R Z5243 u56 56) u120 120),Z1287,Z1287⟩,⟨(R Z2100 u120 120),Z6294,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z2987 124),(R Z7305 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z609,Z4496,Z609,Z609⟩,⟨(R (R Z1487 u30 30) u31 31),(R Z5612 u96 96),(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u45 Z2300 45),Z6510,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3255,(R Z7492 u30 30),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z970,(R (R (R Z4864 u56 56) u96 96) u120 120),Z970,Z970⟩,⟨(R u107 Z1828 107),Z5841,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R Z6842 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨(R u86 Z1133 86),(R (R Z5053 u56 56) u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1994,(R Z6136 u30 30),Z1994,Z1994⟩,⟨Z2751,(R (R Z7184 u16 16) u74 74),Z2751,Z2751⟩⟩,⟨⟨Z405,(R Z4172 u78 78),Z405,Z405⟩,⟨Z1321,Z5290,Z1321,Z1321⟩,⟨(R Z2204 u74 74),Z6338,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R u107 Z3041 107),(R Z7341 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z638 45),(R (R (R Z4574 u56 56) u96 96) u120 120),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1513,Z5661,Z1513,Z1513⟩,⟨(R u109 Z2323 109),(R (R Z6572 u30 30) u31 31),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z7546,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z162,Z3633,Z162,Z162⟩,⟨Z996,(R Z4908 u78 78),Z996,Z996⟩,⟨Z1875,(R Z5966 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2555 113),(R (R Z6901 u16 16) u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,⟨(R u23 Z1152 23),(R (R Z5117 u78 78) u96 96),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2038,(R Z6190 u74 74),Z2038,Z2038⟩,⟨(R u23 Z2806 23),(R (R Z7228 u74 74) u92 92),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z478,Z4236,Z478,Z478⟩,⟨Z1362,Z5361,Z1362,Z1362⟩,⟨(R u107 Z2227 107),Z6390,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3125 45),(R (R Z7367 u16 16) u30 30),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4692,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5709 u96 96),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u45 Z2339 45),(R Z6618 u31 31),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3418,(R Z7633 u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7701 u30 30),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4743,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R Z5766 u96 96),Z1749,Z1749⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6754 u74 74) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3708,Z190,Z190⟩,⟨Z1027,Z4985,Z1027,Z1027⟩,⟨(R u109 Z1931 109),(R Z6034 u74 74),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7058 u16 16) u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z369,Z3984,Z369,Z369⟩,⟨Z1255,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1255,Z1255⟩,⟨Z2077,(R (R Z6258 u16 16) u30 30),Z2077,Z2077⟩,⟨Z2964,(R (R Z7269 u31 31) u74 74),Z2964,Z2964⟩⟩,⟨⟨(R u107 Z558 107),Z4447,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1416,Z5590,Z1416,Z1416⟩,⟨(R u43 Z2251 43),(R Z6458 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3202,(R Z7447 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R (R Z7773 u30 30) u31 31),(R u1 Z44 1)⟩,⟨Z923,Z4792,Z923,Z923⟩,⟨Z1782,(R (R Z5807 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2506 113),(R Z6796 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3760,Z244,Z244⟩,⟨(R Z1094 u87 87),Z5023,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1973,(R Z6106 u16 16),Z1973,Z1973⟩,⟨(R u49 Z2700 49),Z7152,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z390,(R (R Z4105 u56 56) u120 120),Z390,Z390⟩,⟨Z1301,Z5256,Z1301,Z1301⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6304,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2997,(R Z7315 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),(R (R Z4500 u56 56) u120 120),(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨(R Z1491 u30 30),Z5632,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2310 45),Z6526,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7506,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z983 u87 87),(R (R Z4872 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,(R (R Z5853 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R Z6850 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3811,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1137 86),(R Z5068 u78 78),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2012,Z6146,Z2012,Z2012⟩,⟨Z2768,(R (R Z7192 u74 74) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1330 u30 30),(R (R Z5299 u56 56) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2212 43),Z6354,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7351 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4600,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1517,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1517,Z1517⟩,⟨(R u109 Z2327 109),(R Z6586 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3357,(R Z7578 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z167,Z3641,Z167,Z167⟩,⟨Z1000,(R Z4915 u78 78),Z1000,Z1000⟩,⟨Z1880,Z5978,Z1880,Z1880⟩,⟨Z2575,(R Z6915 u74 74),Z2575,Z2575⟩⟩,⟨⟨Z344,Z3874,Z344,Z344⟩,⟨(R u23 Z1160 23),(R Z5130 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2046,(R Z6206 u74 74),Z2046,Z2046⟩,⟨Z2830,(R (R Z7239 u30 30) u74 74),Z2830,Z2830⟩⟩,⟨⟨Z512,(R (R Z4240 u56 56) u120 120),Z512,Z512⟩,⟨Z1384,(R Z5376 u96 96),Z1384,Z1384⟩,⟨(R u107 Z2232 107),(R Z6410 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3141 109),(R (R Z7373 u16 16) u31 31),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z764,(R (R Z4696 u56 56) u120 120),Z764,Z764⟩,⟨(R Z1624 u87 87),(R (R Z5721 u56 56) u120 120),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2360 109),Z6642,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3434,(R Z7646 u92 92),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R Z7656 u30 30),(R u1 Z8 1)⟩,⟨Z776,(R (R Z4715 u56 56) u120 120),Z776,Z776⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z5743 u56 56) u120 120),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6690,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z178,Z3670,Z178,Z178⟩,⟨Z1005,Z4939,Z1005,Z1005⟩,⟨Z1887,(R Z5990 u92 92),Z1887,Z1887⟩,⟨(R u49 Z2591 49),Z6953,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3880,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R u23 Z1172 23) u31 31),(R (R Z5151 u78 78) u96 96),(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨Z2051,(R Z6222 u74 74),Z2051,Z2051⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R (R Z7249 u31 31) u74 74) u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z530 43),Z4284,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1400,Z5391,Z1400,Z1400⟩,⟨(R u107 Z2237 107),Z6422,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3151 109),Z7399,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z7737 u30 30) u92 92),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4758 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,(R Z5774 u96 96),Z1769,Z1769⟩,⟨Z2483,(R Z6767 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1037 u92 92),Z4993,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1947,Z6050,Z1947,Z1947⟩,⟨(R u124 Z2663 124),(R Z7098 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4033 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1276,(R Z5198 u96 96),Z1276,Z1276⟩,⟨Z2086,(R Z6270 u16 16),Z2086,Z2086⟩,⟨(R u124 Z2975 124),(R Z7295 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4474 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,Z5597,Z1425,Z1425⟩,⟨(R u107 Z2273 107),Z6476,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3236 u31 31) u64 64),(R Z7457 u30 30),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R Z7783 u30 30),(R u65 Z67 65)⟩,⟨Z933,(R (R Z4834 u56 56) u120 120),Z933,Z933⟩,⟨(R u43 Z1801 43),(R (R Z5824 u56 56) u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2512 113),Z6812,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z265,Z3765,Z265,Z265⟩,⟨(R u86 Z1126 86),(R (R Z5038 u56 56) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1984,Z6116,Z1984,Z1984⟩,⟨(R u113 Z2718 113),(R (R Z7176 u16 16) u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z397,Z4120,Z397,Z397⟩,⟨Z1307,(R Z5272 u96 96),Z1307,Z1307⟩,⟨Z2175,(R Z6316 u30 30),Z2175,Z2175⟩,⟨(R u43 Z3018 43),(R (R Z7323 u16 16) u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4536,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1496,(R (R Z5643 u56 56) u120 120),Z1496,Z1496⟩,⟨(R u109 Z2315 109),(R Z6542 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3322,(R (R Z7523 u31 31) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z989,(R (R Z4885 u56 56) u120 120),Z989,Z989⟩,⟨Z1861,(R (R Z5864 u56 56) u120 120),Z1861,Z1861⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z309,Z3823,Z309,Z309⟩,⟨(R u86 Z1143 86),(R (R Z5078 u78 78) u96 96),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2022,Z6160,Z2022,Z2022⟩,⟨(R u86 Z2779 86),(R (R Z7205 u74 74) u92 92),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z463,Z4206,Z463,Z463⟩,⟨Z1351,Z5346,Z1351,Z1351⟩,⟨(R u43 Z2218 43),(R Z6366 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3105,(R (R Z7357 u16 16) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4636 u56 56) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u86 Z1563 86),(R (R Z5689 u56 56) u120 120),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u45 Z2332 45),(R Z6602 u31 31),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3378,(R Z7595 u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z7662 u31 31),(R u65 Z19 65)⟩,⟨Z821,(R (R Z4719 u56 56) u120 120),Z821,Z821⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5753 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z182,Z3680,Z182,Z182⟩,⟨Z1009,Z4946,Z1009,Z1009⟩,⟨(R u45 Z1892 45),(R Z6000 u31 31),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z6990,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z356,Z3884,Z356,Z356⟩,⟨(R u23 Z1207 23),(R Z5160 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2058,(R Z6240 u16 16),Z2058,Z2058⟩,⟨(R u113 Z2934 113),(R (R Z7255 u74 74) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4300 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1408 u92 92),(R (R Z5404 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2241 107),Z6438,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7424 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R (R Z7745 u31 31) u92 92),(R u1 Z37 1)⟩,⟨(R Z905 u22 22),Z4768,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1774,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2493 49),Z6779,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1042,(R Z5002 u96 96),Z1042,Z1042⟩,⟨Z1955,Z6076,Z1955,Z1955⟩,⟨(R u124 Z2674 124),(R (R Z7128 u30 30) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z383,Z4048,Z383,Z383⟩,⟨Z1283,(R Z5237 u96 96),Z1283,Z1283⟩,⟨(R Z2096 u120 120),(R Z6281 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2984 124),(R (R Z7299 u16 16) u31 31),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4489,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1437 u60 60),(R Z5608 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2277 107),(R Z6494 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3242 128),Z7474,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z7819,Z88⟩,⟨(R u23 Z953 23),(R Z4859 u96 96),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u107 Z1818 107),(R (R Z5834 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),Z6833,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3774,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1130 86),(R (R Z5047 u56 56) u120 120),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1991,Z6126,Z1991,Z1991⟩,⟨Z2731,(R (R (R Z7180 u16 16) u31 31) u74 74),Z2731,Z2731⟩⟩,⟨⟨Z401,(R (R Z4150 u78 78) u96 96),Z401,Z401⟩,⟨Z1315,Z5283,Z1315,Z1315⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7337 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4556 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1503,(R Z5653 u96 96),Z1503,Z1503⟩,⟨(R u109 Z2320 109),(R Z6554 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3326,(R (R Z7531 u30 30) u31 31),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,Z3619,Z158,Z158⟩,⟨Z993,(R (R Z4900 u56 56) u120 120),Z993,Z993⟩,⟨Z1867,Z5956,Z1867,Z1867⟩,⟨(R u113 Z2552 113),(R Z6885 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3847,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u86 Z1147 86),(R Z5086 u78 78),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2029,(R Z6178 u74 74),Z2029,Z2029⟩,⟨(R u23 Z2802 23),(R Z7221 u74 74),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z474,Z4220,Z474,Z474⟩,⟨(R (R Z1357 u74 74) u92 92),Z5355,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u43 Z2224 43),Z6374,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3117 45),(R (R (R Z7362 u16 16) u30 30) u31 31),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4679 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1614,(R (R Z5698 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u45 Z2336 45),(R Z6612 u31 31),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3399,Z7612,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R Z7693 u92 92),(R u65 Z23 65)⟩,⟨(R Z828 u96 96),Z4735,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1731,(R Z5760 u96 96),Z1731,Z1731⟩,⟨(R Z2457 u16 16),Z6736,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z187,Z3688,Z187,Z187⟩,⟨Z1021,Z4980,Z1021,Z1021⟩,⟨(R u109 Z1924 109),Z6014,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R Z7005 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z363,Z3950,Z363,Z363⟩,⟨(R u86 Z1239 86),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2067,(R Z6250 u16 16),Z2067,Z2067⟩,⟨Z2952,(R (R Z7261 u30 30) u74 74),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z554 107),(R Z4430 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,(R (R Z5414 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u43 Z2246 43),Z6452,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3197 128),(R Z7435 u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3543,(R (R Z7769 u30 30) u31 31),(R u1 Z41 1)⟩,⟨(R u86 Z920 86),(R Z4789 u96 96),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1779,(R (R Z5792 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2500 49),Z6787,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1076 86),(R Z5015 u96 96),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1964,Z6088,Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R Z7141 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z387,Z4076,Z387,Z387⟩,⟨Z1292,(R Z5248 u96 96),Z1292,Z1292⟩,⟨(R Z2101 u120 120),Z6296,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z2988 124),(R Z7308 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R Z4497 u56 56) u120 120),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R (R Z1488 u30 30) u31 31),(R (R (R Z5613 u56 56) u96 96) u120 120),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u45 Z2301 45),Z6514,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3263,(R Z7502 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z971,(R Z4866 u96 96),Z971,Z971⟩,⟨Z1833,(R (R Z5843 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z6843 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u86 Z283 86),Z3795,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1134 86),(R Z5057 u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1995,(R Z6138 u31 31),Z1995,Z1995⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R Z7185 u16 16) u74 74),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z406,(R (R (R Z4173 u56 56) u78 78) u120 120),Z406,Z406⟩,⟨Z1322,Z5291,Z1322,Z1322⟩,⟨(R Z2205 u74 74),Z6340,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u107 Z3042 107),(R (R Z7343 u16 16) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4575 u56 56) u96 96) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1514,(R Z5664 u96 96),Z1514,Z1514⟩,⟨(R u109 Z2324 109),(R Z6574 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,Z7552,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z164,Z3635,Z164,Z164⟩,⟨Z997,(R Z4909 u78 78),Z997,Z997⟩,⟨Z1876,Z5972,Z1876,Z1876⟩,⟨(R u113 Z2556 113),(R Z6906 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z333,Z3866,Z333,Z333⟩,⟨(R u23 Z1154 23),(R Z5122 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2041,(R (R Z6194 u74 74) u92 92),Z2041,Z2041⟩,⟨(R u23 Z2807 23),(R (R Z7230 u31 31) u74 74),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z483,(R (R Z4237 u56 56) u120 120),Z483,Z483⟩,⟨(R Z1381 u31 31),(R Z5363 u96 96),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2228 107),Z6394,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3134 109),(R (R Z7368 u16 16) u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z752,(R (R Z4693 u56 56) u120 120),Z752,Z752⟩,⟨(R Z1621 u96 96),(R Z5711 u96 96),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 Z2356 109),(R Z6620 u31 31),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3420,Z7641,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,Z7716,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4747 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z5767 u96 96),Z1754,Z1754⟩,⟨(R u128 Z2475 128),(R (R Z6756 u31 31) u74 74),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z191,Z3710,Z191,Z191⟩,⟨Z1028,Z4986,Z1028,Z1028⟩,⟨(R u109 Z1936 109),(R Z6036 u74 74),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2651 u56 56),(R Z7062 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z372,Z4000,Z372,Z372⟩,⟨Z1257,(R Z5181 u78 78),Z1257,Z1257⟩,⟨Z2079,(R (R Z6260 u16 16) u30 30),Z2079,Z2079⟩,⟨Z2965,(R Z7276 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨Z1418,Z5591,Z1418,Z1418⟩,⟨(R u107 Z2269 107),(R Z6460 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3209,(R Z7448 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R (R Z7774 u30 30) u31 31),(R u1 Z45 1)⟩,⟨Z924,Z4794,Z924,Z924⟩,⟨Z1784,Z5809,Z1784,Z1784⟩,⟨(R u113 Z2507 113),(R Z6798 u31 31),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R u86 Z1122 86),(R (R Z5025 u56 56) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1975,(R Z6108 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z7159,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z392,(R (R Z4106 u56 56) u120 120),Z392,Z392⟩,⟨Z1302,(R Z5258 u96 96),Z1302,Z1302⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6306,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,(R Z7317 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z616 u92 92),Z4508,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1492 u31 31),Z5638,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2311 45),(R (R Z6534 u30 30) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),Z7507,(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z984 u87 87),Z4876,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,Z5855,Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z6852 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3813,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1138 86),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2017,Z6148,Z2017,Z2017⟩,⟨(R u86 Z2769 86),(R (R Z7193 u30 30) u74 74),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4184 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1333 u30 30),Z5302,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2213 43),Z6356,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4608 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1518,(R Z5670 u96 96),Z1518,Z1518⟩,⟨(R u109 Z2328 109),(R Z6588 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,Z7586,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z172,Z3653,Z172,Z172⟩,⟨Z1001,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1001,Z1001⟩,⟨Z1882,Z5980,Z1882,Z1882⟩,⟨(R u49 Z2576 49),(R Z6920 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3875,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1161 23),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2047,(R Z6210 u74 74),Z2047,Z2047⟩,⟨(R Z2834 u120 120),(R Z7241 u74 74),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4246,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1385 u31 31),(R Z5377 u96 96),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2233 107),(R Z6414 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3143 109),(R (R Z7375 u16 16) u31 31),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z772,Z4704,Z772,Z772⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R Z5728 u56 56) u120 120),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u109 Z2361 109),Z6658,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3437,(R Z7647 u92 92),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3455,(R Z7657 u30 30),(R u1 Z9 1)⟩,⟨Z808,(R (R Z4716 u56 56) u120 120),Z808,Z808⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5745,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6694,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z179,Z3672,Z179,Z179⟩,⟨Z1006,Z4940,Z1006,Z1006⟩,⟨Z1888,(R Z5992 u92 92),Z1888,Z1888⟩,⟨Z2600,Z6965,Z2600,Z2600⟩⟩,⟨⟨(R Z352 u87 87),Z3881,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R u23 Z1173 23) u31 31),(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z2053,(R Z6226 u74 74),Z2053,Z2053⟩,⟨(R Z2839 u87 87),(R (R Z7250 u74 74) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4292,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,(R (R Z5393 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u107 Z2238 107),Z6426,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3153,(R Z7401 u92 92),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R (R Z7738 u30 30) u92 92),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1039 u92 92),Z4996,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1949,(R Z6068 u30 30),Z1949,Z1949⟩,⟨(R u124 Z2668 124),(R Z7109 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z380,(R (R Z4035 u56 56) u120 120),Z380,Z380⟩,⟨Z1278,Z5202,Z1278,Z1278⟩,⟨Z2088,(R Z6272 u16 16),Z2088,Z2088⟩,⟨(R u124 Z2976 124),(R Z7296 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4476 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1427,Z5601,Z1427,Z1427⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6478,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R Z3237 u31 31),(R Z7459 u30 30),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R Z7784 u30 30),(R u65 Z68 65)⟩,⟨Z936,(R Z4839 u96 96),Z936,Z936⟩,⟨(R u43 Z1802 43),(R (R Z5828 u56 56) u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2513 113),(R Z6821 u31 31),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3767,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1127 86),Z5042,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1986,Z6118,Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R (R Z7177 u16 16) u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z398,(R Z4124 u78 78),Z398,Z398⟩,⟨Z1309,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1309,Z1309⟩,⟨Z2176,(R Z6318 u31 31),Z2176,Z2176⟩,⟨(R u43 Z3019 43),(R Z7330 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4537 u56 56) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1497,Z5645,Z1497,Z1497⟩,⟨(R u109 Z2316 109),(R Z6546 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,(R Z7525 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z146,Z3616,Z146,Z146⟩,⟨Z990,(R (R Z4890 u56 56) u120 120),Z990,Z990⟩,⟨Z1862,(R (R Z5865 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z6870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3830,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u86 Z1144 86),(R Z5082 u78 78),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2025,Z6162,Z2025,Z2025⟩,⟨(R u86 Z2780 86),(R (R Z7206 u30 30) u74 74),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z466,Z4208,Z466,Z466⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z5348 u56 56) u120 120),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u43 Z2221 43),(R Z6368 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3108 45),(R (R Z7358 u16 16) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4660 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1568 u78 78) u96 96),Z5693,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2333 45),(R Z6606 u31 31),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3380,(R (R Z7597 u30 30) u31 31),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z7673,(R u65 Z20 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4720 u56 56) u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5754 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6719,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z184,Z3682,Z184,Z184⟩,⟨Z1016,(R (R Z4948 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u45 Z1904 45),Z6006,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2605 113),(R (R Z6993 u31 31) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z3885,Z357,Z357⟩,⟨(R u23 Z1209 23),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2060,(R Z6242 u16 16),Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R (R (R Z7257 u30 30) u31 31) u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4308,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1409 u92 92),(R (R Z5408 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,⟨(R (R Z3182 u30 30) u64 64),Z7428,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R Z7752 u92 92),(R u1 Z38 1)⟩,⟨(R Z906 u22 22),(R Z4774 u96 96),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1775,(R (R (R Z5784 u56 56) u96 96) u120 120),Z1775,Z1775⟩,⟨(R u49 Z2495 49),Z6781,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1056 23),Z5006,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1956,Z6078,Z1956,Z1956⟩,⟨(R Z2677 u120 120),(R (R Z7129 u31 31) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z384,(R Z4052 u78 78),Z384,Z384⟩,⟨Z1284,Z5240,Z1284,Z1284⟩,⟨(R Z2098 u120 120),(R Z6282 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z2985 124),(R Z7301 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4491,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1439 u60 60),(R Z5609 u96 96),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6498 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 Z3244 128),Z7475,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z954 23),(R Z4861 u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1819 107),Z5838,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),Z6837,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3792,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u86 Z1131 86),Z5049,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1992,(R Z6130 u92 92),Z1992,Z1992⟩,⟨Z2734,(R (R Z7181 u16 16) u74 74),Z2734,Z2734⟩⟩,⟨⟨Z402,(R Z4166 u78 78),Z402,Z402⟩,⟨Z1316,Z5284,Z1316,Z1316⟩,⟨Z2202,Z6332,Z2202,Z2202⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7338 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4568 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1506,Z5655,Z1506,Z1506⟩,⟨(R u109 Z2321 109),(R Z6558 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,(R Z7535 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z994,(R Z4904 u78 78),Z994,Z994⟩,⟨Z1869,Z5958,Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z6889,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,Z3849,Z328,Z328⟩,⟨(R u23 Z1149 23),(R Z5115 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2032,(R Z6182 u74 74),Z2032,Z2032⟩,⟨Z2804,(R Z7225 u74 74),Z2804,Z2804⟩⟩,⟨⟨Z475,Z4224,Z475,Z475⟩,⟨(R (R Z1359 u74 74) u92 92),Z5357,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u43 Z2225 43),Z6382,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3119 45),(R (R Z7364 u16 16) u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4680 u56 56) u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1617,(R (R Z5703 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u45 Z2337 45),(R Z6614 u31 31),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3412,Z7619,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R Z7695 u92 92),(R u65 Z24 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4738,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1742,(R Z5762 u96 96),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),Z6742,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z188,Z3690,Z188,Z188⟩,⟨Z1022,(R Z4981 u96 96),Z1022,Z1022⟩,⟨(R u109 Z1925 109),Z6018,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,(R Z7054 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z365,Z3976,Z365,Z365⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z5170 u78 78),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R Z2072 u56 56),(R (R Z6254 u16 16) u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2953,(R (R Z7263 u30 30) u74 74),Z2953,Z2953⟩⟩,⟨⟨(R u107 Z556 107),(R Z4432 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1414,Z5587,Z1414,Z1414⟩,⟨(R u43 Z2247 43),(R Z6454 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3199 128),Z7442,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R (R Z7770 u30 30) u31 31),(R u1 Z42 1)⟩,⟨(R u86 Z921 86),Z4790,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1780,(R (R Z5798 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u49 Z2502 49),Z6788,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1077 86),(R (R (R Z5017 u56 56) u96 96) u120 120),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1965,Z6092,Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z7142 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z388,Z4100,Z388,Z388⟩,⟨Z1293,Z5252,Z1293,Z1293⟩,⟨Z2102,Z6298,Z2102,Z2102⟩,⟨Z2990,(R (R Z7310 u16 16) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z613 u74 74),(R (R Z4498 u56 56) u120 120),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1489 u30 30) u31 31),(R (R Z5621 u56 56) u120 120),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u45 Z2308 45),Z6518,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7503 u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z972,(R Z4867 u96 96),Z972,Z972⟩,⟨Z1837,(R (R Z5848 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z6846 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3800,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1135 86),(R (R Z5063 u78 78) u96 96),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1996,(R Z6140 u31 31),Z1996,Z1996⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R Z7186 u16 16) u74 74),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R (R Z5294 u56 56) u120 120),Z1323,Z1323⟩,⟨(R Z2206 u74 74),Z6350,(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u107 Z3044 107),(R (R Z7344 u16 16) u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4576 u56 56) u96 96) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1515,(R Z5665 u96 96),Z1515,Z1515⟩,⟨(R u109 Z2325 109),(R Z6582 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z7553,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z165,Z3637,Z165,Z165⟩,⟨Z998,(R (R Z4911 u78 78) u96 96),Z998,Z998⟩,⟨Z1877,Z5974,Z1877,Z1877⟩,⟨(R u113 Z2557 113),(R (R Z6907 u74 74) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,Z3868,Z335,Z335⟩,⟨(R u23 Z1155 23),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2043,(R (R Z6198 u30 30) u74 74),Z2043,Z2043⟩,⟨(R Z2808 u56 56),(R Z7236 u74 74),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z484,(R (R Z4238 u56 56) u120 120),Z484,Z484⟩,⟨(R Z1382 u31 31),(R (R Z5369 u56 56) u120 120),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2229 107),Z6402,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3137 109),(R (R Z7370 u16 16) u31 31),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z755,(R (R Z4694 u56 56) u120 120),Z755,Z755⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R (R Z5713 u56 56) u96 96) u120 120),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u109 Z2357 109),Z6630,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3432,(R (R Z7643 u30 30) u92 92),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,Z7721,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4749,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R Z5768 u96 96),Z1755,Z1755⟩,⟨(R u128 Z2477 128),(R Z6758 u74 74),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z192,Z3712,Z192,Z192⟩,⟨Z1031,(R (R Z4987 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1939,(R Z6040 u16 16),Z1939,Z1939⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7065 u16 16),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4004,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1266,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1266,Z1266⟩,⟨Z2080,(R (R Z6261 u16 16) u31 31),Z2080,Z2080⟩,⟨(R Z2968 u60 60),(R Z7281 u74 74),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z568,Z4464,Z568,Z568⟩,⟨Z1419,Z5593,Z1419,Z1419⟩,⟨(R u107 Z2270 107),(R Z6462 u31 31),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3211,(R Z7451 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R Z7776 u30 30),(R u65 Z62 65)⟩,⟨(R u86 Z926 86),(R (R Z4795 u56 56) u120 120),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u43 Z1789 43),(R (R Z5812 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),Z6800,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z249,Z3762,Z249,Z249⟩,⟨(R u86 Z1123 86),Z5030,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1981,Z6110,Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z7160,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z393,(R (R Z4107 u56 56) u120 120),Z393,Z393⟩,⟨Z1304,(R (R Z5264 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6310 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3011 43),(R Z7318 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4512,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨Z1493,(R (R Z5639 u56 56) u120 120),Z1493,Z1493⟩,⟨(R u45 Z2312 45),(R (R Z6536 u30 30) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,(R Z7512 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z985 u87 87),Z4878,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1856,Z5856,Z1856,Z1856⟩,⟨(R u49 Z2529 49),(R Z6857 u31 31),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3816,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1139 86),(R Z5071 u78 78),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2018,Z6150,Z2018,Z2018⟩,⟨(R u86 Z2770 86),(R Z7196 u74 74),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4188 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1338,(R (R Z5303 u56 56) u120 120),Z1338,Z1338⟩,⟨(R u43 Z2214 43),Z6358,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R (R Z7354 u16 16) u31 31) u92 92),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z665 u78 78),Z4616,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u86 Z1550 86),(R (R Z5676 u56 56) u120 120),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨Z2329,(R Z6590 u30 30),Z2329,Z2329⟩,⟨Z3372,(R (R Z7588 u30 30) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z173,Z3654,Z173,Z173⟩,⟨Z1002,(R Z4919 u78 78),Z1002,Z1002⟩,⟨Z1884,Z5982,Z1884,Z1884⟩,⟨(R u49 Z2579 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z348,Z3876,Z348,Z348⟩,⟨(R u23 Z1164 23),(R (R Z5138 u78 78) u96 96),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2048,(R Z6214 u74 74),Z2048,Z2048⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7244 u74 74),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4248,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1397,(R (R (R Z5378 u56 56) u96 96) u120 120),Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R Z6416 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3145 109),(R Z7377 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z773,Z4708,Z773,Z773⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R Z5734 u56 56) u120 120),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u109 Z2363 109),Z6662,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3439,(R Z7650 u92 92),Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34238 ok34238)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s32336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 123157382692916) (lf 15637717129) (lf 15637717129)) (node (lf 99135754527527676485861384) (lf 114358336749576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 6936804530807277813808) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 7583834161) (lf 1008919572671741980) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412305) (lf 882793497424855054) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735783) (lf 8560226103384309628990) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015053) (lf 16107462768) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228325427) (lf 9371846808334429126708) (lf 4228325427) (lf 4228325427)) (node (lf 1630359) (lf 96766955749396) (lf 1630359) (lf 1630359)) (lf 139104933028021)) (node (node (lf 10478164998020038557708) (lf 139647641436176) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523341855) (lf 14161313828) (lf 8523341855) (lf 8523341855)) (node (lf 123709622460577) (lf 1071984265401319528) (lf 123709622460577) (lf 123709622460577)) (lf 14020088513050138345532))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 131954818023496) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 720657313635139596) (lf 1925323) (lf 1925323)) (node (lf 9150666052579048063176) (lf 114361021104176) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3557187603) (lf 1144050653250650140) (lf 3557187603) (lf 3557187603)) (node (lf 16174948553) (lf 93468018163726) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913457) (lf 134154378182736) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844690577) (lf 116561319460892) (lf 114910844690577) (lf 114910844690577)) (node (lf 16711622837) (lf 9150485886046581620800) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454554312) (lf 127553281785876) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 991351)) (node (node (lf 8191210140627843072142) (lf 9150395787665754980368) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421857) (lf 14161526846) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990887) (lf 101166076067876) (lf 1990887) (lf 1990887)) (lf 14093884494345342271550))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 136354475212896) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832672909) (lf 7674611223571009454092) (lf 14832672909) (lf 14832672909)) (node (lf 1941613) (lf 134152364916786) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 9664225296) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412501) (lf 9371810767442782191646) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 107761669537806) (lf 1728659) (lf 1728659)) (lf 132507057856689)) (node (node (lf 29139004465157) (lf 1144021519816441908) (lf 29139004465157) (lf 29139004465157)) (node (lf 1126004373065187498) (lf 9298276011418640646208) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728667) (lf 11409817642) (lf 1728667) (lf 1728667)) (lf 136905775554793)) (node (node (lf 1351843) (lf 13825064988) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 7010393326728413020168) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 8707655927592038826022) (lf 7852564517) (lf 7852564517)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 4228259855) (lf 109962706092060) (lf 4228259855) (lf 4228259855)) (node (lf 131405666967755) (lf 114358605185036) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 9002866895261339729980) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1187857) (lf 1409187) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 1144027566593523790) (lf 99517816152213) (lf 99517816152213)) (node (lf 974937) (lf 846764700808478740) (lf 974937) (lf 974937)) (lf 68727329415221)) (node (node (lf 10671546515) (lf 1135030264486920288) (lf 10671546515) (lf 10671546515)) (node (lf 16980091053) (lf 950360686377500692) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 855787294031331388) (lf 16980353237) (lf 16980353237)) (lf 8523833451)) (node (node (lf 126455045701766) (lf 138549069316126) (lf 126455045701766) (lf 126455045701766)) (node (lf 13490512007) (lf 846764700003172360) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 8560136020396645777450) (lf 7047274535) (lf 7047274535)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 15637880969) (lf 139650057355316) (lf 15637880969) (lf 15637880969)) (node (lf 114912455598217) (lf 129751499767816) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 7231970450385677025328) (lf 16175145191) (lf 16175145191))) (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 12953460909) (lf 1080980466318344220) (lf 12953460909) (lf 12953460909)) (node (lf 62127843385361) (lf 6493992582353198022670) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452495) (lf 129755123646526) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114908697059465) (lf 16644595832) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437512784544570687526) (lf 8855446060660679245876) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 6510288981) (lf 97866467393556) (lf 6510288981) (lf 6510288981)) (lf 139104664461525)) (node (node (lf 10551960982613777399822) (lf 1143993478645252112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 14161412144) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714698912) (lf 15973220462) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 139104664395965))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 116562057658446) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027415749) (lf 765699906978791436) (lf 14027415749) (lf 14027415749)) (node (lf 7315742763) (lf 8781713125362212110384) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206980094371930116) (lf 3416479) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16308920467) (lf 1080958479173025822) (lf 16308920467) (lf 16308920467)) (node (lf 16174948497) (lf 8707655914397899292686) (lf 16174948497) (lf 16174948497)) (node (lf 62129722499121) (lf 134155988795496) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674638256168252850312) (lf 138551552344092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819341483) (lf 9371873836529263165504) (lf 12819341483) (lf 12819341483)) (node (lf 761883) (lf 765702107344224292) (lf 761883) (lf 761883)) (lf 16712130791)) (node (node (lf 123708011454623) (lf 8855301925681393827856) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 1062977070374420584) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925315) (lf 7674701308757696561188) (lf 1925315) (lf 1925315)) (lf 1148555360443678942))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 138554572243056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990906280788394124) (lf 7010555458514021908492) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1639371844329750628) (lf 8781496956978144444472) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 113809185431691) (lf 711647910458277904) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638464533) (lf 9371954882630858309662) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 8781695092272004923406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085498367919390896)) (node (node (lf 117110136283283) (lf 1080969471201927232) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372394033306) (lf 9298239993616737894484) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 9224371956932425629850) (lf 1044931881311469616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905641107641)) (node (node (lf 1351717) (lf 16643981340) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 720654014831771656) (lf 15369576645) (lf 15369576645)) (node (lf 15638241477) (lf 8560136018197622521894) (lf 15638241477) (lf 15638241477)) (lf 3195149))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2886000655) (lf 1144013269854748700) (lf 2886000655) (lf 2886000655)) (node (lf 131405532717199) (lf 8781713105571002810380) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676909) (lf 8560226102284798001212) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854089) (lf 13087703092) (lf 26939175854089) (lf 26939175854089)) (node (lf 103916265447573) (lf 1144037462198173792) (lf 103916265447573) (lf 103916265447573)) (node (lf 581655) (lf 10738630676) (lf 581655) (lf 581655)) (lf 66528305913909)) (node (node (lf 2080612379) (lf 9663905808) (lf 2080612379) (lf 2080612379)) (node (lf 139100905971885) (lf 14161182740) (lf 139100905971885) (lf 139100905971885)) (node (lf 1040479) (lf 1098981673909780540) (lf 1040479) (lf 1040479)) (lf 2072827)) (node (node (lf 15637733541) (lf 13423181896) (lf 15637733541) (lf 15637733541)) (node (lf 1646665) (lf 6272640657369000624136) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 107763548586026) (lf 15638257863) (lf 15638257863)) (lf 3473695)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 1044936279761125512) (lf 123158187999296) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8560262142083443769540) (lf 6124958620587021942796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 7674701315354766327856) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 1080987063388209180) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948559) (lf 8707610878401625505806) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788374734) (lf 129755526299716) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 88520417976457) (lf 16913031292) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 9150666023434607001652) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 101165002326036) (lf 8120967257) (lf 8120967257)) (lf 9298276040563618513108)) (node (node (lf 88521357582479) (lf 9297870661063897497616) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356260913) (lf 14161477688) (lf 35738356260913) (lf 35738356260913)) (node (lf 876647) (lf 96768029491236) (lf 876647) (lf 876647)) (lf 1139548161054572732))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 138552290541646) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624713357) (lf 882793497290637324) (lf 13624713357) (lf 13624713357)) (node (lf 15906726091) (lf 6936804531906789441586) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 9150395795362336374814) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353681) (lf 8781478919489890746382) (lf 132506252353681) (lf 132506252353681)) (lf 13577312605488242360368)) (node (node (lf 82814444134824463330082835) (lf 98967590559796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16845873331) (lf 9298113881832055013440) (lf 16845873331) (lf 16845873331)) (node (lf 1007643) (lf 855774099891798052) (lf 1007643) (lf 1007643)) (lf 2039929)) (node (node (lf 123158188531870) (lf 9150666003643397701648) (lf 123158188531870) (lf 123158188531870)) (node (lf 869299194305118368) (lf 15839420524) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 127554355527716) (lf 7315726437) (lf 7315726437)) (lf 9408965512754617893054))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488437388) (lf 139654889193596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472298741900) (lf 8707655913298387664908) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132507057873069) (lf 107764488110136) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124955787) (lf 1008913528579162128) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299813) (lf 954862088592457780) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206549) (lf 130851414065166) (lf 134705007206549) (lf 134705007206549)) (lf 111830139851395719213236274)) (node (node (lf 116560313360530) (lf 954873085252239432) (lf 116560313360530) (lf 116560313360530)) (node (lf 68723839311901) (lf 1098994316682887176) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321693) (lf 828760198708920370) (lf 6510321693) (lf 6510321693)) (lf 9187586568371679461560)) (node (node (lf 10773348927598900822020) (lf 98966650126366) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369674949) (lf 7010402333927667777544) (lf 15369674949) (lf 15369674949)) (node (lf 15906676901) (lf 8707908129171172032550) (lf 15906676901) (lf 15906676901)) (lf 3375377))) (node (node (node (lf 9731907719) (lf 3178861) (lf 9731907719) (lf 9731907719)) (node (lf 4228177935) (lf 1080969471201902620) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297806) (lf 7010429358823966933006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 8707908141265799938108) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361882121) (lf 13826023502) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 7379562419573154644020) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777863) (lf 9002749779680795328532) (lf 1777863) (lf 1777863)) (lf 139104933028083)) (node (node (lf 1302683) (lf 105562780467216) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 116010289201200) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 1071961175657136190) (lf 2089183) (lf 2089183)) (lf 2056435)) (node (node (lf 12416508041) (lf 16107536496) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 6936768480020026228744) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 8781695107665167712298) (lf 16040911015) (lf 16040911015)) (lf 3195173)))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 1342130965958639626) (lf 139650862661696) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262142083443769480) (lf 7674485122781442850828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 107763951239216) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 1117024657037197340) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353743) (lf 7674611224670521081870) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 127557308317776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817677) (lf 17047249022) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524816023605) (lf 7600959383852160712768) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885013) (lf 9002866873271107174420) (lf 16711885013) (lf 16711885013)) (lf 9298262528114529304756)) (node (node (lf 105014031999119) (lf 1080958478233501712) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 12617146428) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 97867541135396) (lf 1990885) (lf 1990885)) (lf 2089087))) (node (node (node (lf 10000343173) (lf 3440975) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 136353669906516) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906611409) (lf 90169349013516) (lf 15906611409) (lf 15906611409)) (node (lf 16040943787) (lf 103366038880306) (lf 16040943787) (lf 16040943787))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834773) (lf 8265006123018195828766) (lf 33538661834773) (lf 33538661834773)) (node (lf 679955) (lf 103363622961166) (lf 679955) (lf 679955)) (lf 132507192107185)) (node (node (lf 12013723795) (lf 139651064365182) (lf 12013723795) (lf 12013723795)) (node (lf 16845889707) (lf 9371954901322555981888) (lf 16845889707) (lf 16845889707)) (node (lf 2056413) (lf 855775199403425830) (lf 2056413) (lf 2056413)) (lf 13872496543863466033208)) (node (node (lf 303139) (lf 1409052) (lf 303139) (lf 303139)) (node (lf 565315) (lf 720652915320127496) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 6494019617145101828134) (lf 7852630117) (lf 7852630117)) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 7449485355) (lf 1080950779503951900) (lf 7449485355) (lf 7449485355)) (node (lf 100948774286038799349235726) (lf 101164465455116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 9003074058645175894072) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927820697673220230) (lf 1597468) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740197) (lf 1144013272942362676) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 765699907515662356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846315699)) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1098994316951322636) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1044936279357980728) (lf 15101305045) (lf 15101305045)) (lf 8523849851)) (node (node (lf 15369347237) (lf 116558836432926) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 78074452492296) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 8560081977201117233194) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277077))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567661961230) (lf 927851479636181020) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 53331750412361) (lf 792721504877281294) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 9003074060844199149628) (lf 8523735143) (lf 8523735143))) (node (node (lf 10035389090457605750792) (lf 15033720928) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9002857885867424759972) (lf 8855301945472603127860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023635) (lf 6567833605142233874452) (lf 2023635) (lf 2023635)) (lf 139104664576181)) (node (node (lf 10478020865789331144716) (lf 123154966773776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823350956063) (lf 127557510103144) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 13154648132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 68726792364093)) (node (node (lf 11879620745) (lf 105565196386356) (lf 11879620745) (lf 11879620745)) (node (lf 99135754527527676485877828) (lf 101164197019656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 6789203556619568693296) (lf 1908841) (lf 1908841)) (lf 3326245))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 90117) (lf 90117)) (node (lf 12416589961) (lf 131953475846196) (lf 12416589961) (lf 12416589961)) (node (lf 128106595147973) (lf 8781695088973470040072) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 7010591507102250238000) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 1080977167783411740) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434513) (lf 1062937482520002574) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192058063) (lf 8781587032269226901566) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114908697059469) (lf 16107044931) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825623079) (lf 8855364995867386429492) (lf 3825623079) (lf 3825623079)) (node (lf 2023575) (lf 6789203541226405904404) (lf 2023575) (lf 2023575)) (lf 136905641205973)) (node (node (lf 1302559) (lf 810727101253779472) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 14966620196) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 15570567272) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 14020088509751603462204))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 136352864600136) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663115) (lf 81373255860236) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 8707908134668730171440) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11289920812058490978322) (lf 810742501530304542) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14027399313) (lf 7231916388498450808846) (lf 14027399313) (lf 14027399313)) (node (lf 62129856716849) (lf 8781713156148537688168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6493974569610265067656) (lf 123156241842204) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711688377) (lf 8265069192104676802624) (lf 16711688377) (lf 16711688377)) (node (lf 761939) (lf 130851816718356) (lf 761939) (lf 761939)) (lf 1040503)) (node (node (lf 8191210140077751713934) (lf 7379562399781945344016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389089) (lf 14966882372) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892547) (lf 8707709969688055742500) (lf 1892547) (lf 1892547)) (lf 115457101795695841518534718))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 138553498501216) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 8560054939110678544396) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930667) (lf 7010609525898806263864) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 13087408144) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286629) (lf 8265096195010743402526) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 8781587005880947834894) (lf 1744981) (lf 1744981)) (lf 132506789224625)) (node (node (lf 46731190509573) (lf 954870336271843392) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004373065187482) (lf 9372081009808703979598) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056395) (lf 828759099197292592) (lf 2056395) (lf 2056395)) (lf 136905775554745)) (node (node (lf 1368227) (lf 14227767324) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 8559919828922833928200) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778560549) (lf 8781442903887011250214) (lf 6778560549) (lf 6778560549)) (lf 3293449))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600049) (lf 116559775957020) (lf 7449600049) (lf 7449600049)) (node (lf 131405666967751) (lf 8707908114877520871436) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 104466221613116) (lf 16175177901) (lf 16175177901))) (node (node (lf 9346855575561) (lf 1409091) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1117009267364134996) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 1044923084413141012) (lf 729111) (lf 729111)) (lf 68727597867093)) (node (node (lf 10671546503) (lf 1144037463741677664) (lf 10671546503) (lf 10671546503)) (node (lf 106115557138605) (lf 950362885400789012) (lf 106115557138605) (lf 106115557138605)) (node (lf 2072797) (lf 882808891795603516) (lf 2072797) (lf 2072797)) (lf 17114833147)) (node (node (lf 11879637157) (lf 139648580960286) (lf 11879637157) (lf 11879637157)) (node (lf 15503843527) (lf 855771899257929736) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 103365502009386) (lf 7449927719) (lf 7449927719)) (lf 3359007)))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 828759099600830600) (lf 109964048269376) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107668906181) (lf 130851011411976) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 8560136023695180660784) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 11879686289) (lf 1117009263874179100) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192721) (lf 8781388847497343172622) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 130854635290686) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97317584773263) (lf 16912449571) (lf 97317584773263) (lf 97317584773263)) (node (lf 11437512784544570687510) (lf 9150593965840568942644) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 5973385289) (lf 6936804515414115024916) (lf 5973385289) (lf 5973385289)) (lf 139104664461493)) (node (node (lf 10551960982613777367054) (lf 6641539514444890226704) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139650863194270) (lf 14966734898) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976446263456) (lf 16375873652) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 139104127525053))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 123159127523406) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906513099) (lf 792721504743063564) (lf 15906513099) (lf 15906513099)) (node (lf 7449960491) (lf 129754184122416) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 1089970077883973778) (lf 1116987276192055326) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132506252353737) (lf 8781442890692871716878) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 130857722298476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638256168252833928) (lf 139651063988252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819341467) (lf 8265096213702441074752) (lf 12819341467) (lf 12819341467)) (node (lf 680011) (lf 792723705108496420) (lf 680011) (lf 680011)) (lf 17114783987)) (node (node (lf 123708011454609) (lf 9298023783451228373008) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 1099005866588143720) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990851) (lf 104464611000356) (lf 1990851) (lf 1990851)) (lf 1148555360443547838))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 139654083887216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963874826322060) (lf 7231916387398939181068) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1639378441600868452) (lf 9002857885863061717048) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 87420906365063) (lf 864780748316999696) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 9372026940224896368670) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 127552879132686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1085498367650955440)) (node (node (lf 117110136283269) (lf 1080971125838446656) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548349) (lf 9372026969911710318676) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1062946279820984368) (lf 1810525) (lf 1810525)) (lf 1121531563521933528)) (node (node (lf 1315079680977813508) (lf 16912449564) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13490495621) (lf 6124958618387998687240) (lf 13490495621) (lf 13490495621)) (node (lf 15638241445) (lf 103365233573926) (lf 15638241445) (lf 15638241445)) (lf 3244301))) (node (node (node (lf 1188989884648439812) (lf 3228009) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7449436199) (lf 927847081589604380) (lf 7449436199) (lf 7449436199)) (node (lf 131405532684431) (lf 129751768203276) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484269) (lf 8707800054874742849596) (lf 16980484269) (lf 16980484269))) (node (node (lf 44531361898505) (lf 12886237248) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859493557) (lf 1117024660526923888) (lf 134702859493557) (lf 134702859493557)) (node (lf 974871) (lf 6567779561946705330196) (lf 974871) (lf 974871)) (lf 68727329169461)) (node (node (lf 1946378259) (lf 86871082516496) (lf 1946378259) (lf 1946378259)) (node (lf 1135012671898681516) (lf 14966489108) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778271) (lf 12617777212) (lf 778271) (lf 778271)) (lf 17114816755)) (node (node (lf 12416589991) (lf 13825835086) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 8781397851398063046664) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 8781587021274110623786) (lf 15638257831) (lf 15638257831)) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 1044936280432230536) (lf 131954281152576) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7969930299079227113608) (lf 6272532573176966791180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145189) (lf 9002866888664269963312) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833297) (lf 1117015860944044060) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448465) (lf 8781397854696597929998) (lf 14027448465) (lf 14027448465)) (node (lf 1144046262788341966) (lf 130855037943876) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 97316510998665) (lf 17046683683) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362543157) (lf 9372026952319524274228) (lf 4362543157) (lf 4362543157)) (node (lf 8120901705) (lf 8781496937186935144468) (lf 8120901705) (lf 8120901705)) (lf 9298276040563618513076)) (node (node (lf 105014166282391) (lf 9371657637358869921808) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356228145) (lf 14966784056) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 6789203550022498926628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1139548160517701820))) (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 139651802185806) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832771269) (lf 1044923083876270092) (lf 14832771269) (lf 14832771269)) (node (lf 15906726059) (lf 9002839868166017318962) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940485) (lf 3408255) (lf 9731940485) (lf 9731940485)) (node (lf 31339638579221) (lf 9297969747952281223198) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906933904) (lf 101164599672846) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13577312604388730732592)) (node (node (lf 10134659219) (lf 123156846370912) (lf 10134659219) (lf 10134659219)) (node (lf 12819259563) (lf 8855446067257749012544) (lf 12819259563) (lf 12819259563)) (node (lf 104576584825608356753915930) (lf 882795697656070180) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528306077753)) (node (node (lf 1008911880453079184) (lf 9298239956233342550032) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194305052832) (lf 16376291444) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852597349) (lf 9003074047650059616292) (lf 7852597349) (lf 7852597349)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 3288686631) (lf 864777994168942620) (lf 3288686631) (lf 3288686631)) (node (lf 1695823) (lf 8781442889593360089100) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 9002947957855609290808) (lf 16980484331) (lf 16980484331))) (node (node (lf 113810124955783) (lf 1080971122617221136) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325524299797) (lf 1008905284121002036) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470204565) (lf 134149948997646) (lf 134704470204565) (lf 134704470204565)) (lf 16577896691)) (node (node (lf 954862087049461892) (lf 1080973874818842696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723570810909) (lf 14161084424) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369941) (lf 11946688562) (lf 8389369941) (lf 8389369941)) (lf 1121531562716496056)) (node (node (lf 10773348927598900822020) (lf 105563719991326) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295801989) (lf 8559928836122088685576) (lf 14295801989) (lf 14295801989)) (node (lf 16443547845) (lf 8781695105466144456742) (lf 16443547845) (lf 16443547845)) (lf 3457297))) (node (node (node (lf 110510650499207) (lf 3195245) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449600039) (lf 1116998268757737500) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125265038) (lf 81373390077966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523751535) (lf 8781695117560772362300) (lf 8523751535) (lf 8523751535))) (node (node (lf 44533509398541) (lf 14228414548) (lf 44533509398541) (lf 44533509398541)) (node (lf 103915996881045) (lf 7600923348458071916596) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023641) (lf 90169885884436) (lf 2023641) (lf 2023641)) (lf 136905641320661)) (node (node (lf 1269907) (lf 109960827043856) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 116010423418930) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 12751994942) (lf 1826975) (lf 1826975)) (lf 2056427)) (node (node (lf 15637880999) (lf 16644407416) (lf 15637880999) (lf 15637880999)) (node (lf 57729259970569) (lf 8707655911099364409352) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8781713122063677227050) (lf 16577781927) (lf 16577781927)) (lf 3227941)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 113263120072776) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 8559928838321111941132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712081641) (lf 8560226095687728234544) (lf 16712081641) (lf 16712081641))) (node (node (lf 15944059559947) (lf 3473785) (lf 15944059559947) (lf 15944059559947)) (node (lf 132504104607889) (lf 1135039055815114780) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573265) (lf 8560054940210190172174) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946257) (lf 8781713142954398154832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97317584773257) (lf 107215269134364) (lf 97317584773257) (lf 97317584773257)) (node (lf 1405189058732695604) (lf 7822320312737077985344) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 15101272265) (lf 104463537258516) (lf 15101272265) (lf 15101272265)) (lf 9298276040562678857908)) (node (node (lf 8191075032088930599054) (lf 1116987275252531216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047702576) (lf 14161510460) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 6936804524210208047140) (lf 1876163) (lf 1876163)) (lf 14093884496544902529118))) (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 130304812916909) (lf 138552693194836) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832771213) (lf 8560036924712169029644) (lf 14832771213) (lf 14832771213)) (node (lf 16846250155) (lf 114361155321906) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 8855301933377975222302) (lf 64325524299827) (lf 64325524299827)) (node (lf 1745107) (lf 7674701296663068655630) (lf 1745107) (lf 1745107)) (lf 132507192074449)) (node (node (lf 7748434236364146507923) (lf 954870335466537012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013887643) (lf 9150666030031676768320) (lf 12013887643) (lf 12013887643)) (node (lf 1810587) (lf 11141382182) (lf 1810587) (lf 1810587)) (lf 113643491687329514818043960)) (node (node (lf 319523) (lf 12080021532) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 6124949611188743929864) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 93469628776486) (lf 7315693637) (lf 7315693637)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 4228259879) (lf 1116979577059786780) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644900102929465358) (lf 103363488743436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 129754720993336) (lf 16175177957) (lf 16175177957))) (node (node (lf 927828394321764490) (lf 10940039198) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101716973740181) (lf 1144024268058640456) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 792721505279934484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056519836713138)) (node (node (lf 188435) (lf 1135023667417153620) (lf 188435) (lf 188435)) (node (lf 16980123837) (lf 14161117196) (lf 16980123837) (lf 16980123837)) (node (lf 1843421) (lf 1062950677867495480) (lf 1843421) (lf 1843421)) (lf 8389615731)) (node (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302198343) (lf 738678308946083848) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 96768432144426) (lf 1892455) (lf 1892455)) (lf 3375389))) (node (node (node (lf 13490004101) (lf 3285391) (lf 13490004101) (lf 13490004101)) (node (lf 11142328850567661928462) (lf 1008916274136809500) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 62127843434569) (lf 828750301896310798) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 129754989428796) (lf 8523735119) (lf 8523735119))) (node (node (lf 10035389090457605734408) (lf 15033172035) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002839869819446395028) (lf 9150449850652492824628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728663) (lf 6789194534027151147028) (lf 1728663) (lf 1728663)) (lf 134706483601589)) (node (node (lf 10478164980977407000588) (lf 131951059927056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516127) (lf 129756533358700) (lf 516127) (lf 516127)) (node (lf 1585320401457348696) (lf 1071971071261786192) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675347548)) (node (node (lf 15637815461) (lf 109963242962996) (lf 15637815461) (lf 15637815461)) (node (lf 99135164195684672269221896) (lf 8781496930589865377800) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642343) (lf 6936777509209513541680) (lf 66528037642343) (lf 66528037642343)) (lf 3162411))))) (node (node (node (node (node (lf 155659) (lf 3211569) (lf 155659) (lf 155659)) (node (lf 15637881009) (lf 136351522422836) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614601) (lf 127552476479496) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 101166881374256) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446929) (lf 1144027563506122780) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 1071944681774759950) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 114361960628286) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417992841) (lf 16107724912) (lf 88520417992841) (lf 88520417992841)) (node (lf 4228325415) (lf 9150512901047276126260) (lf 4228325415) (lf 4228325415)) (node (lf 9076798002143725928598) (lf 6936777493816350752788) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905641205941)) (node (node (lf 10551960965571011592206) (lf 864770297587531792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 14161362986) (lf 17114341567) (lf 17114341567)) (node (lf 8302034753247350751392) (lf 1071986464424575084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 139105067180221))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 138551887888456) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 738678309214519308) (lf 15772278987) (lf 15772278987)) (node (lf 8255283307) (lf 8781695110963702595632) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206980094371930122) (lf 3375485) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12148170899) (lf 900814494077878302) (lf 12148170899) (lf 12148170899)) (node (lf 16175079633) (lf 7674638246268285353998) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 129757942218856) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674566190327676371080) (lf 123158389325852) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 136352328261812) (lf 8855365002464456196160) (lf 136352328261812) (lf 136352328261812)) (node (lf 761931) (lf 134150351650836) (lf 761931) (lf 761931)) (lf 16712130803)) (node (node (lf 106113677910161) (lf 7600923328666862616592) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691323553) (lf 1098994321514725456) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892515) (lf 9002857874867945439268) (lf 1892515) (lf 1892515)) (lf 140204578824383))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884109) (lf 139653010145376) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611341) (lf 8781415867995595816972) (lf 15906611341) (lf 15906611341)) (node (lf 68727060930661) (lf 7674692312553558081592) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301854223) (lf 107212047613968) (lf 5301854223) (lf 5301854223)) (node (lf 33538930286613) (lf 8855392005370522796062) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 114358739402766) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919587504)) (node (node (lf 46732801187861) (lf 1008911880586788928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065121946) (lf 9298167936022699835476) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1663131) (lf 846773497706807344) (lf 1663131) (lf 1663131)) (lf 136905641238745)) (node (node (lf 1400995) (lf 15033171996) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 8707493781512778776584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 96768163708966) (lf 15906709733) (lf 15906709733)) (lf 3326217))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 7449485327) (lf 131952938975260) (lf 7449485327) (lf 7449485327)) (node (lf 114912858267791) (lf 8781695091172493295628) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 8781532987974186729532) (lf 16980484325) (lf 16980484325))) (node (node (lf 26939175854093) (lf 1597612) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573461) (lf 1080987067414872160) (lf 134702322573461) (lf 134702322573461)) (node (lf 778263) (lf 1062937482922655764) (lf 778263) (lf 778263)) (lf 68727597867061)) (node (node (lf 86871553228934) (lf 1144046259834699888) (lf 86871553228934) (lf 86871553228934)) (node (lf 139101174472885) (lf 1062965520469164052) (lf 139101174472885) (lf 139101174472885)) (node (lf 794719) (lf 1044938478381236284) (lf 794719) (lf 794719)) (lf 16980599027)) (node (node (lf 12416508069) (lf 12081004596) (lf 12416508069) (lf 12416508069)) (node (lf 13893165191) (lf 882793497022201864) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 7674701312056231444522) (lf 16040927463) (lf 16040927463)) (lf 3408159)))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 1204357) (lf 1204357)) (node (lf 1044936280432230564) (lf 113262583201856) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595131529) (lf 134149546344456) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 8781496952580097933360) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403045515) (lf 3178869) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 1135023662652096540) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 6494001589552452780046) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788374758) (lf 134153170223166) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114909770817679) (lf 16912769148) (lf 114909770817679) (lf 114909770817679)) (node (lf 11437512781245633052694) (lf 9298167918430513791028) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 8120901717) (lf 7010591491709087449108) (lf 8120901717) (lf 8120901717)) (lf 139104664330421)) (node (node (lf 86441664369572064459407374) (lf 8855148803294062952464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 950362887816708152) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 93469494558756) (lf 843877) (lf 843877)) (lf 1139548161054703836))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 131955220676686) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027415693) (lf 828750301762093068) (lf 14027415693) (lf 14027415693)) (node (lf 16040960235) (lf 130853695766576) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940491) (lf 3506557) (lf 9731940491) (lf 9731940491)) (node (lf 1482805) (lf 1144008873956327454) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 96766553096206) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510992464) (lf 134156391448686) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 927831144039825438) (lf 3422724115) (lf 3422724115)) (node (lf 12685041835) (lf 8855392024062220468288) (lf 12685041835) (lf 12685041835)) (node (lf 1007691) (lf 801730904363253796) (lf 1007691) (lf 1007691)) (lf 17114783975)) (node (node (lf 105563922088080) (lf 8855364976076177129488) (lf 105563922088080) (lf 105563922088080)) (node (lf 7121298999747529801888) (lf 15570985064) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1990819) (lf 8781587017975575740452) (lf 1990819) (lf 1990819)) (lf 1148555359906676926))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 138555109113976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472298791052) (lf 7674638245168773726220) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139104396091627) (lf 103366441533496) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113809185431687) (lf 878307490117713936) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864341) (lf 9372080983420424912926) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 8781713106670514438158) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1085497268139327664)) (node (node (lf 98966046916740) (lf 1135014321366990912) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738221977629) (lf 9298276029010826690656) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321749) (lf 1071953479075741744) (lf 6510321749) (lf 6510321749)) (lf 1121531563521933496)) (node (node (lf 1315106070263537698) (lf 17046683676) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 125908377215173) (lf 6272532570977943535624) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 104464745218086) (lf 16443613413) (lf 16443613413)) (lf 3293453))) (node (node (node (lf 1188989885118226438) (lf 3309929) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7449600043) (lf 954868679756480540) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092566125297862) (lf 130851279847436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167084) (lf 8781587031169715273788) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44533509398543) (lf 13087801408) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973625493) (lf 1144046258291196016) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038938879508502) (lf 6789140490831622602772) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 112434676557187077582389300)) (node (node (lf 10671579283) (lf 11543904272) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 116009483894820) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1044939577892864062) (lf 1843423) (lf 1843423)) (lf 17114816747)) (node (node (lf 11879637129) (lf 14228488276) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 6494019600652427411464) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 114360618450986) (lf 16577847527) (lf 16577847527)) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 1044936280432214152) (lf 136352327729216) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8560226109437932765320) (lf 6493893502061884063756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016101) (lf 104465416306736) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 12953460881) (lf 1135030259721961500) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573321) (lf 91268994875406) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144045712696983758) (lf 8707908152260916215888) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697043081) (lf 17046986878) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639541) (lf 9298276004821570879540) (lf 8120639541) (lf 8120639541)) (node (lf 15101272277) (lf 9002857866071852417044) (lf 15101272277) (lf 15101272277)) (lf 9298276040563618382004)) (node (node (lf 105014166282383) (lf 810742500590780432) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222010417) (lf 1044951124644003900) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 6936777502612443775012) (lf 1892581) (lf 1892581)) (lf 9335178535360133824700))) (node (node (node (lf 4630814725) (lf 3457353) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 123159530176596) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513093) (lf 10738565132) (lf 15906513093) (lf 15906513093)) (node (lf 16846282987) (lf 101167015591986) (lf 16846282987) (lf 16846282987))) (node (node (lf 11611021453) (lf 3441023) (lf 11611021453) (lf 11611021453)) (node (lf 64325255864371) (lf 9371756724247253647390) (lf 64325255864371) (lf 64325255864371)) (node (lf 696403) (lf 8560136005003482988558) (lf 696403) (lf 696403)) (lf 132507192107241)) (node (node (lf 10403094675) (lf 123158389948512) (lf 10403094675) (lf 10403094675)) (node (lf 12819259547) (lf 9150593972437638709312) (lf 12819259547) (lf 12819259547)) (node (lf 1810643) (lf 11007164452) (lf 1810643) (lf 1810643)) (lf 13872496543863466164312)) (node (node (lf 1008911880453079184) (lf 9372026932528314974224) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194036617376) (lf 16376389748) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7047258181) (lf 130852890460196) (lf 7047258181) (lf 7047258181)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 4228259883) (lf 954849988058529820) (lf 4228259883) (lf 4228259883)) (node (lf 61028331806735) (lf 96766418878476) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 114361557975096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 711647915559436422) (lf 1144021517400522768) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987297813) (lf 1080962878159061044) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 738678309751390228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662515)) (node (node (lf 954862087049461892) (lf 1135017070347386952) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1423172670715232284) (lf 116009215295500) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 6241820701) (lf 846777895753318456) (lf 6241820701) (lf 6241820701)) (lf 1121530463204868280)) (node (node (lf 12148121765) (lf 109961766567966) (lf 12148121765) (lf 12148121765)) (node (lf 15369543813) (lf 8707502788712033533960) (lf 15369543813) (lf 15369543813)) (node (lf 16443547813) (lf 8781713119864653971494) (lf 16443547813) (lf 16443547813)) (lf 3522833))) (node (node (node (lf 13490004103) (lf 3244397) (lf 13490004103) (lf 13490004103)) (node (lf 7449403407) (lf 1135012667535654940) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092016033906830) (lf 738678309348737038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 127555966140476) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398537) (lf 14228676692) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 7822284277342989189172) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 9002758786880050085908) (lf 1777815) (lf 1777815)) (lf 136905641320629)) (node (node (lf 1269899) (lf 113259361976336) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 122607493185586) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1044942876427747396) (lf 1843297) (lf 1843297)) (lf 2072701)) (node (node (lf 15637733513) (lf 16912842876) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874249) (lf 8781442887394336833544) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 129753781469226) (lf 15503777959) (lf 15503777959)) (lf 3260709)))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 116561655005256) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 8707502790911056789516) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 8707800048277673082928) (lf 16175145161) (lf 16175145161))) (node (node (lf 15944059559941) (lf 3506553) (lf 15944059559941) (lf 15944059559941)) (node (lf 1080969475564863632) (lf 1144046255204073500) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178595473) (lf 8707628892800135020558) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 129756331606096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114909770817673) (lf 109964249595932) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953526453) (lf 8265042170506912530496) (lf 12953526453) (lf 12953526453)) (node (lf 16711950553) (lf 9002947938064399990804) (lf 16711950553) (lf 16711950553)) (lf 2023543)) (node (node (lf 8191210140627843104918) (lf 7084360451406527102992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047669808) (lf 12617244732) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 8707691955289546227748) (lf 1876131) (lf 1876131)) (lf 14093884496544902398014))) (node (node (node (lf 13221568645) (lf 3490127) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 139652204838996) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906513037) (lf 8781397853597086302220) (lf 15906513037) (lf 15906513037)) (node (lf 15772246187) (lf 127555295051826) (lf 15772246187) (lf 15772246187))) (node (node (lf 43431850270727) (lf 9663963152) (lf 43431850270727) (lf 43431850270727)) (node (lf 29140480991253) (lf 9150449838557864919070) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 8781505941087655018510) (lf 1728707) (lf 1728707)) (lf 132507192074417)) (node (node (lf 1220629) (lf 1116991674574110772) (lf 1220629) (lf 1220629)) (node (lf 16845791403) (lf 9298239982621621616704) (lf 16845791403) (lf 16845791403)) (node (lf 1728715) (lf 855777398426681386) (lf 1728715) (lf 1728715)) (lf 13872496543862660726840)) (node (node (lf 352291) (lf 12885426204) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 6272523563778688778248) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 6789194543922755797030) (lf 7315693605) (lf 7315693605)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 3288653839) (lf 1134993975837704220) (lf 3288653839) (lf 3288653839)) (node (lf 100949364644900102929432590) (lf 7674701295563557027852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 130854232637496) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394321764486) (lf 13087522846) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702591025331) (lf 1080977171810222158) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 801728704534691860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 2080563207) (lf 1144030866671910996) (lf 2080563207) (lf 2080563207)) (node (lf 12685058221) (lf 116009215361044) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1098979474886524984) (lf 16980386013) (lf 16980386013)) (lf 8389615723)) (node (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 792721504474628104) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 97867943788586) (lf 7449944167) (lf 7449944167)) (lf 3391773))) (node (node (node (lf 13490069641) (lf 3375473) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 1117002666804314140) (lf 1450033) (lf 1450033)) (node (lf 44535523123217) (lf 846764700405825550) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735787) (lf 130854501072956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 9298023803242437673012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023647) (lf 6936768486617095995412) (lf 2023647) (lf 2023647)) (lf 139104933028069)) (node (node (lf 10478164998020038606868) (lf 136349106503696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1040447) (lf 1728672) (lf 1040447) (lf 1040447)) (node (lf 1585320401457348688) (lf 13959954512) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347516)) (node (node (lf 12416491657) (lf 113261777895476) (lf 12416491657) (lf 12416491657)) (node (lf 99135754491495030974873608) (lf 103363220307976) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 66528037642341) (lf 7010564485504485965872) (lf 66528037642341) (lf 66528037642341)) (lf 3244331))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815433) (lf 138550545711156) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035269) (lf 8781713103371979554824) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 7010609521500759752752) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667154960) (lf 1008922871206674460) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53331750363153) (lf 10738581518) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 127556100358206) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97316511015049) (lf 16644333688) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228276263) (lf 8265096207105371308084) (lf 4228276263) (lf 4228276263)) (node (lf 1777753) (lf 9002812830075578630164) (lf 1777753) (lf 1777753)) (lf 136905641074869)) (node (node (lf 10551960982613777399830) (lf 1080943082922541072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 1098994319367241776) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 15839002732) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104664527037))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 139651399532616) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893197963) (lf 747685508469276684) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 127555160834096) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206980094170578948) (lf 3391869) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16308936883) (lf 1008900885134966814) (lf 16308936883) (lf 16308936883)) (node (lf 15101206673) (lf 8560081961807954444302) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695729) (lf 130857453863016) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7674638247921714299016) (lf 131954482479132) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12819341491) (lf 9150512907644345892928) (lf 12819341491) (lf 12819341491)) (node (lf 1007709) (lf 747687708834709540) (lf 1007709) (lf 1007709)) (lf 17114800375)) (node (node (lf 123705863954577) (lf 8265006115321614434320) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557171361) (lf 1062977069569114216) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990891) (lf 103365099356196) (lf 1990891) (lf 1990891)) (lf 140204310388927))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 136355548954736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472298791108) (lf 93467883945996) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13429788193594314408036) (lf 8707709980683172020280) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 87420906365067) (lf 711647908310794256) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325524332597) (lf 9150593953745941037086) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632900) (lf 8707908115977032499214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8892402629997261095088)) (node (node (lf 10182836931262867980292) (lf 1008913531800387648) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126003272882405530) (lf 9371954912317672259668) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056347) (lf 855780696961564720) (lf 2056347) (lf 2056347)) (lf 136905641238713)) (node (node (lf 1466531) (lf 16107044892) (lf 1466531) (lf 1466531)) (node (lf 14295834821) (lf 8781280757807751200776) (lf 14295834821) (lf 14295834821)) (node (lf 16443580645) (lf 101166210285606) (lf 16443580645) (lf 16443580645)) (lf 3178765))) (node (node (node (lf 1188959098322862084) (lf 3342691) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228210727) (lf 864790088797028380) (lf 4228210727) (lf 4228210727)) (node (lf 131405666967695) (lf 127552744914956) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 107764756545596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898509) (lf 12080930868) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447589) (lf 1117015864433901664) (lf 103916265447589) (lf 103916265447589)) (node (lf 974919) (lf 1098966279941685268) (lf 974919) (lf 974919)) (lf 66528306045013)) (node (node (lf 1269787) (lf 1144052856904466556) (lf 1269787) (lf 1269787)) (node (lf 139101174472877) (lf 1098994317488193556) (lf 139101174472877) (lf 139101174472877)) (node (lf 778319) (lf 1071960076145508412) (lf 778319) (lf 778319)) (lf 16980599019)) (node (node (lf 11208532105) (lf 12886310976) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 10738532360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 104465013653546) (lf 16577798375) (lf 16577798375)) (lf 3440927)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 1044931881714614408) (lf 116561118134336) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 119311039013001) (lf 720654015100207116) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257865) (lf 103365904662576) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 3195253) (lf 11476787339) (lf 11476787339)) (node (lf 106114751766673) (lf 1144030862041055260) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206735) (lf 8560036925811680657422) (lf 15101206735) (lf 15101206735)) (node (lf 1080995317913796814) (lf 114362363281476) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 114910844559503) (lf 16912449603) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512784544570589206) (lf 9371954894725486215220) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 6510288969) (lf 9002839851673342902292) (lf 6510288969) (lf 6510288969)) (lf 134705544077493)) (node (node (lf 88521357615247) (lf 9150296708473952649232) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356260921) (lf 1098994319904112696) (lf 35738356260921) (lf 35738356260921)) (node (lf 876645) (lf 7010555471708161441828) (lf 876645) (lf 876645)) (lf 1139548161054703804))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884139) (lf 136353267253326) (lf 130304812884139) (lf 130304812884139)) (node (lf 15906463941) (lf 846764700271607820) (lf 15906463941) (lf 15906463941)) (node (lf 16846266603) (lf 134152230699056) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 33538930286643) (lf 8264952079822667284510) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178546321) (lf 6936804512115580141582) (lf 132505178546321) (lf 132505178546321)) (lf 13577312605488510795824)) (node (node (lf 3422740499) (lf 1144021518340046878) (lf 3422740499) (lf 3422740499)) (node (lf 12685041819) (lf 9150539929242110165056) (lf 12685041819) (lf 12685041819)) (node (lf 614427) (lf 828752502127525924) (lf 614427) (lf 614427)) (lf 1144050661371822310)) (node (node (lf 123156108132496) (lf 8855446040869469945872) (lf 123156108132496) (lf 123156108132496)) (node (lf 869299194305118384) (lf 1099008065611399276) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 114360215797796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1148553160883421374))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970471896088716) (lf 8560081960708442816524) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177963) (lf 104465953177656) (lf 16175177963) (lf 16175177963))) (node (node (lf 113810124972175) (lf 900827137522073616) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538661720085) (lf 927840490828185652) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330671253) (lf 129751902421006) (lf 121510330671253) (lf 121510330671253)) (lf 7852679219)) (node (node (lf 116558232961156) (lf 1144021520621748288) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723839311925) (lf 9372063005305799114848) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389402717) (lf 11812470832) (lf 8389402717) (lf 8389402717)) (lf 1121531563521802424)) (node (node (lf 1315106069256880132) (lf 11544018974) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 117111478853765) (lf 6493893499862860808200) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 114360350015526) (lf 15906676933) (lf 15906676933)) (lf 3326221))) (node (node (node (lf 1188989885118226436) (lf 3342697) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7449436175) (lf 1008911876090232860) (lf 7449436175) (lf 7449436175)) (node (lf 8191291231262545068174) (lf 134149814779916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 114361826410556) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 13423370312) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 1144050656337707128) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777875) (lf 6936714443421567451156) (lf 1777875) (lf 1777875)) (lf 112434676543674628493180980)) (node (node (lf 10671579275) (lf 98965710602256) (lf 10671579275) (lf 10671579275)) (node (lf 532543) (lf 122606553661476) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 1062953976402378814) (lf 1827023) (lf 1827023)) (lf 2089211)) (node (node (lf 15637815463) (lf 15033794656) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874309) (lf 8781415865796572561416) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 8707908131370195288106) (lf 16040911047) (lf 16040911047)) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3244349) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 7010402336126691033100) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 8707746005082144538672) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 1144037459110920220) (lf 16174817457) (lf 16174817457)) (node (lf 114912858284177) (lf 6494019603950962294798) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 8781695128555888640080) (lf 1974385) (lf 1974385))) (node (node (lf 97317584773261) (lf 17046683715) (lf 97317584773261) (lf 97317584773261)) (node (lf 8120705081) (lf 9372062981116543303732) (lf 8120705081) (lf 8120705081)) (node (lf 14564368585) (lf 103364025614356) (lf 14564368585) (lf 14564368585)) (lf 9150688575524852891828)) (node (node (lf 105014032031887) (lf 927836090902626320) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806208975238779568176) (lf 1062965523153518652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 9002812838871671652388) (lf 1925349) (lf 1925349)) (lf 1139544861982818492))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 131955623329876) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027366541) (lf 6493992581253686394892) (lf 14027366541) (lf 14027366541)) (node (lf 16040943819) (lf 9002857882564526833714) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988677) (lf 3473791) (lf 11610988677) (lf 11610988677)) (node (lf 33538661834789) (lf 7822284265248361283614) (lf 33538661834789) (lf 33538661834789)) (node (lf 942163) (lf 8781496933888400261134) (lf 942163) (lf 942163)) (lf 132507192107217)) (node (node (lf 12013707411) (lf 131954482970736) (lf 12013707411) (lf 12013707411)) (node (lf 12819194011) (lf 9298167925027583557696) (lf 12819194011) (lf 12819194011)) (node (lf 1810635) (lf 846768000148668454) (lf 1810635) (lf 1810635)) (lf 13872496543863466164280)) (node (node (lf 123158188531856) (lf 10603446300) (lf 123158188531856) (lf 123158188531856)) (node (lf 869298094524989600) (lf 5239505895649074839560) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047258149) (lf 134151425392676) (lf 7047258149) (lf 7047258149)) (lf 3293443))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 3288686607) (lf 1008893184392282140) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644900102929465414) (lf 97865930522636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726061) (lf 127555697705016) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600770206283894702214) (lf 1335324) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447603) (lf 1116991675178090548) (lf 103916265447603) (lf 103916265447603)) (node (lf 8117540287063797563540) (lf 747685509006147604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 116560313360516) (lf 1144024269602144328) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953559221) (lf 1062965519932293132) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 855785095008075832) (lf 8389369885) (lf 8389369885)) (lf 2056315)) (node (node (lf 11611185285) (lf 113260301500446) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 8781289765007005958152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 129753513033766) (lf 15369543845) (lf 15369543845)) (lf 3522835))) (node (node (node (lf 9731907717) (lf 3309933) (lf 9731907717) (lf 9731907717)) (node (lf 7449600015) (lf 1144019866924613660) (lf 7449600015) (lf 7449600015)) (node (lf 1712209) (lf 765699907113009166) (lf 1712209) (lf 1712209)) (node (lf 8523735147) (lf 8781713131959281877052) (lf 8523735147) (lf 8523735147))) (node (node (lf 10035389090457605750796) (lf 15033172003) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 6936804533563976614036) (lf 8265006135112823734324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728711) (lf 93468420816916) (lf 1728711) (lf 1728711)) (lf 139104664576213)) (node (node (lf 33537050976269) (lf 116557896908816) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523358271) (lf 116011631378500) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 1062957274937262148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 68727329366077)) (node (node (lf 12416589989) (lf 17047060606) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745161) (lf 96766150443016) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 134151828045866) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861)))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 123158724870216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695947) (lf 8781289767206029213708) (lf 1695947) (lf 1695947)) (node (lf 16712016073) (lf 8781587024572645507120) (lf 16712016073) (lf 16712016073))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1135043453861691420) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 8781415869095107444750) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 130855843250256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114910844559497) (lf 116559171977244) (lf 114910844559497) (lf 114910844559497)) (node (lf 136902151184565) (lf 8855337980866691924032) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885001) (lf 114359142055956) (lf 16711885001) (lf 16711885001)) (lf 8523817079)) (node (node (lf 8191210140627843104910) (lf 8855247882485865283600) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187618913452080) (lf 14966816828) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925351) (lf 9002839860469435924516) (lf 1925351) (lf 1925351)) (lf 14093884496544365527102))) (node (node (node (lf 10000375941) (lf 3539279) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 131956428636256) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611397) (lf 91268860657676) (lf 15906611397) (lf 15906611397)) (node (lf 9224444023324234301610) (lf 130853829984306) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080514063) (lf 10939924496) (lf 2080514063) (lf 2080514063)) (node (lf 64324987412517) (lf 9298023791147809767454) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 104463134605326) (lf 1990867) (lf 1990867)) (lf 132507191877809)) (node (node (lf 29139004465171) (lf 1135014320561684532) (lf 29139004465171) (lf 29139004465171)) (node (lf 855787295240175770) (lf 9372026958916594040896) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056403) (lf 882798996190953514) (lf 2056403) (lf 2056403)) (lf 13872496542763149099064)) (node (node (lf 417827) (lf 13422362652) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 6493884492663606050824) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 6936768496512700645414) (lf 7852564549) (lf 7852564549)) (lf 3211529))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 7449485351) (lf 1144001175226662940) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644899552838074382) (lf 8781587004781436207116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517101) (lf 134152767569976) (lf 16980517101) (lf 16980517101))) (node (node (lf 927828394254614662) (lf 1409059) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995749) (lf 1117005968829251662) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 828750302298963988) (lf 729159) (lf 729159)) (lf 68727597867123)) (node (node (lf 253975) (lf 1080987068958376032) (lf 253975) (lf 253975)) (node (lf 16980091061) (lf 122606285127700) (lf 16980091061) (lf 16980091061)) (node (lf 1810645) (lf 12349341752) (lf 1810645) (lf 1810645)) (lf 8523833459)) (node (node (lf 15503515783) (lf 136350046027806) (lf 15503515783) (lf 15503515783)) (node (lf 15503794375) (lf 828750301493657608) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 101166478721066) (lf 7047274567) (lf 7047274567)) (lf 3440925))) (node (node (node (lf 900799099506311300) (lf 3408241) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477585) (lf 1144024264971190300) (lf 4362477585) (lf 4362477585)) (node (lf 62128917192783) (lf 855771899660582926) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 134153036005436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520417992845) (lf 16107044899) (lf 88520417992845) (lf 88520417992845)) (node (lf 9002857885867424645268) (lf 9371810779537410097204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2023623) (lf 7010555462912068419604) (lf 2023623) (lf 2023623)) (lf 139104933028053)) (node (node (lf 10478164998020038606860) (lf 138548129792016) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 1826976) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 1062977066146562152) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050675216444)) (node (node (lf 15637880997) (lf 116560312827956) (lf 15637880997) (lf 15637880997)) (node (lf 99135754527527676485877768) (lf 7674701293364533772296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227529) (lf 97868346441776) (lf 62129454227529) (lf 62129454227529)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p32336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeca811c5110aa215ea7c7c56d1f1d40863ce8fb10af50c262588588825f0c24187812f0545407e2b983891d79407628986010e79406e2b483811f3515de28784850aed40660678ecca02f12fc2a45015893a11ca809c7591f4540462b18ff186b63fc27ffc5690e463ffa807c4f5200d403632687670f19401e2b990069fef1d647fb8eb2a017143c2438578a01313f4281900787063af226cc56109b13f3642888b1115e19cc3d04859903a2094458885b0fc621647e68186a00b0de42b4867305020e6c40e88b10fc622bc0c384eb0f41400e33986b09e7312ec79c47ed90521fb2800c55b094e16127ffc37d0f393ff61688d989ff71f9c1858811913220427fcc7290e4a16ba7fbc3411f453d8e7b181869feb1d641a88f9c9fe715747f8c7690f213fbe40e88251162216c3f18859030e14a42bd4f9d86e63e747d24f5f9ebe22ba7f6c571070e06742a387aa9f7f3efc3f14feb88ce1a3a7f4c76d0ed616ba7dbc4bf0ed61b6a3f5c7eb1f6e0e6a7f3c5710ede0e243d84fe5819e11ba7f1c4bb0abe13627f0c4bb09b113561e384d49fbf153c2b2881d10a222941cd857d0d521e027eec8251ee206226abcd57072a351a7edc4bb09a93f6642d88589faf15547ab4fd582c60f842824fd38aba1e427e8c27f07353dd63088f749f9f15ac05f818a9f9b138c2bd4fcb894a160a37ac6f50e0a16ba7e4c28107393f1639385710de21bf43b18fc49ef712d47bd4fc786a235aa7e2c7a91f8719f434085ae9f83159475c885111621f8c7594f858ad23e127dfc8b110a13e162bd885111621f8c4578f849f2f15a47cb4fa18ada3e827dec16f018e066a7ddceb907323ee642c8fb790b620927dac51f0c321d4a7d9c56d0a3a3e3a7d8c8511f5f22c44574fad8eb23ae442888b1115e3e8a7d5c7691f53158c32f87929f4f1d647d2c5690e460dcc3ce4fa38ad21c8c1bf879c9f4314642ac85869f3f1e747cec8af116220741cc4f9b8ce61e7a7ccc3790ad63e5e2a78f5b1f12229c27088a910a615ea7cac72306e63e227c9c7231f113df62b68f7c9f230a041cd4ecf9d9e1dfa455c8a9114d2116455884509953e3e2ad8586908b22644224f8d8aaa3e2e25a850909963b4c75c4f898ad21d647ad879d1f0f229c45488b29f0b061c275879c9f071f8c45888510af53e063b787271eff15c41c287aa9efb14747b64f7b8996211444c87df02f93de62f287a89eef1dfc2bd8ecf9d9e229a7bac7270ae2181c2d7876d0cfa1ea27b9c6dd0efd3dc642d87ea9edf3b440be47dd91521f727b6c55d0b0d3dae03280f89ed31ce47b3c85910b622727b2c3710cce3d8e1cc8f618fc63d7e458881c9ebb15c439387aa9eb71d643bf4f598502353a7abc1690cce05f47aac7e311621f6a77fc56d1dfd3d4e3938f518e0e3d3e28c874e839f00d40e74f4d8abe0f1c26b4f4b81163c0a7a4c5f50be614127a3c6390d193d1679986d5004616ba405c80b0fdd3d0e2e984d30e353d0608080b890f321e43f84f258bd63c9240bc5f10d191fce1aa88170fe511462f8863908a2078279fc5d30e253cf6316824e9ddb13c42798eec903321ec40c4f3b8bca1a3279cc55909b13cde28f861f0ea13cd6047821e878b0ee41e24f33838e0b7436a82aa905f213c4174f31826e00fc0a64f2f88821522323c6990c8d3cb61f080249e5702140534f298106039404f4755808e134c0aa474d8e9a13cc3aa486b912221aa793c17502e60092792c05b03c11f2645187c89e47169c34647b38f66001a790c05b043e167c0f04f1f82e60d0a40bc891102d06660cc80d49e3b224443a488f911e228c4344f1b887e10bc2a4480b9142202a438c5430899191e31185dd0c8e164c43888a110bd1e3e3c785390f2d3c6603085049e2f1f2443cc8a310091eee3dd88789e2b164c3dd88668c6318bc31885489e2718b43464f118daa1c4a787c633043d3c363fd87c69e170eec02485d707ad1fee45087fa88a3004c10f444b88a214dc22547cd909e1f32784c7cb1e0f22444164f0590ea218e44887f283a716f401981d28f6b1ed443185929e0718e410f4f018c921fec45088709dff156428a85849dfb1f4477dc8b10fc503762e7878c81b7036c00980dc9df31b5417187169def39bc1c78e849deb084c10585cb0c413bce36a85c70e213bc638f873d1ddf0e7444b889910413bb62b685810f52150c2364835910a20d2775c56d0a3612b42c24ee993aa277430089de9dcf15b425d85150a093b962b6851d0b0d3b8e2b6848f083e11ba205c08b044a02e2201c40b08061412770c6390d1d18ee31d821e9dbf0d1c76ec7730ee216ba76dcec303463b660b7802488370f7c1f081e0882b106c27884149dab02fc76a4ed78c6e18d42a44ed58186275a769c853108722a4421417b8aaa13240bd884511321f7a768c7dd1d9f22a4429483d8e521c943b385ae8f7b1ef441e44e589d613943ce4ecd8ade0f7420f848d08dd3b2e3b787ac9d9315b424f855b0b053b1e3b487948d27107c22346918d26167c3484ec58f3a0d063f5885b11710cfe1a08547067d3b0e0b0816d03453b062e386209d7f194c33285ae8ccf15ac0b48eba8cab195433385ae9d7b05c40ce4ebb86e23aca738c69f0d3639c275cc5650a1215342bd4eb7942a3ad61898a049d67057c0c34eb1826e0aaa757c1b9039d) (ReplayFast.packedGroup 6 0x10ac2a448a38ab6160a450c61f082922663fb87cd0151225e2ac8586912300e401e84d69117015c282488987a23f6a442c619078e105243dc567219d15962b28fee90b3159442c48738ae63b6a0bdc4b502f521be2a68f8a90cb071c7a2486185a6430a42fc56f202920a62b2900a839f170c0e7479d8aca408a2bfc5731fa911460e28f208547071422841d38372074a0c4c56b031108662b2857e837f06fc15141bd837a08621e1c3b9078507360dc81cc88b3159c22c44cb896a132a263c4b5098d133625a84cc8afb15942be45698ad21e720c6c56b031906162b58184831715ac0c5479f8ad21e7a3cdc5690f351e8e2b487a288bf159c22f445d8ace117222bc56708ad116e2b3845a83a306e40e841cb8372072a098c82902611f0644887c08f73228c3dc482b914620aa3f8c8a30fe1213e45188728fa722143e946d191321b42276c89909d9213644c8896909722c44254533916214ca3ffc8b10ffd206e40d886e9063206c41847c3909e1f0a40ac87b10291f6643d87d88b2722842c947b391421eca368c88b0da1212e44486d08b27217c2c947d790ca164a3dcc8610b2514ce426853289db212c27641318fae04c2003c7b9000d15de2b28576a1af057c0c3c56b030d15e62b2857882730b7436a81390555135628b855f09a91e862b487a09d7715ac75d4f798ae23de2800c56d200143560d5904e9edb15c47b64f2583863c9279ac1c51e693d2e0e28f4a9df3175477c441b8386106a869c5f11dc118ee0e2863a9d9715c476541db8382076a1ebc3bb07ad1b6e25f86da8277130409d41e1838607822c4c56d0b11161e2b685868b0b15b42c245838ada160a26ec4bb09b9135e25d84d689b712ec26d446f8ade11ba2c5c56d0b150f9e1de83e6843f071410f44718ade11c2236c56f08d911ce2b7847288eb15bc23a47b18ae21ec23d4c5710f511eb62b887ac8557071c1554eb1838e3ac20d0c5730341066e2b9819a9d7b15cc75e419d8ae606720cfc573033d1eae2b887aa8f5f15c43d74f1d8a363c727aec7631eb93ede3958fb69d93146c7644ec38ae63b0a0d1c573034543461ef8504a19f06142978458892f0f7424b8418a19b107c22650cb8c321d2a864d0450e713de63968f78a18f1c2437b8fc28c9b193482047978cb21c2c3cb50c58ade0f7428250c3859a0b546cd4fbd8ae63ef27bdc41d01321132422c6eb10893c762b6855b093e1612416c6491e3a20b2440c6eb1ef520ce4408832908b12d42ab83531089430642388aca09b1b743a648458efe0514422473ba09a1cea85fc0c7019600927e5c55b1f953dee2ab83531ef515ee2b2857aa17b05a481450bb8e421ce285cc3811d8942de20f855b091e111a85ac1691fed22a638f87590aae0d4c37288a90efd42ce1be9020a163129c0d650af9ebe0e72856c13d1fc11d9e3b387650b5d42ae44c8832a117422c3a643098aba0c22854c55d2075429e2fc86caa14b1cf444988af916215a4457879ca14715b47b64f9b8ad23e6a7c2cf8509c6138476243098ada069c1844fe58ae60f7424b8fe4a14302cc01244c9896a132284fc56d0b0e160c84ec4b103593f2e2b68fcaa0ab15ac82a47e38ad60e7440e8821116222643f18897030e13ac39e509b8fba207a84cc62d2081425e1ed83fe9103226444044d98a3213627bdc1451ef53e0e2a881691f054256393874e9f0715ac7c18ebaa12705140be509185820aec0be47b7800e213c3db508f90a222c43f186669e070714781508d8b8a16ba845c6b50f1d3ace2b5837f1d65216e2a881690ad6216c844c851210f22c43f190298ad640a242dc5110af5211e42d88468fab20a43ea4837916220da842c76906be1c043c850838ad21c7c8414f0f838a3c3a841c6730d621e84840cfaf10f941fe3a58fb71ee941f6407881ca0f714c4293817c89b312ec26c5079896a14340a286e90aaa132a26ac4bb09a93d3625d8f4ca0ef21747dcc827073d0e5e1b783969b8715948118fb920bd220e44288829b73158c32f878c8c0f1ca4303874a991b36e4646826f1b8541d62b1878ca07f159481f50738ac6152226cc6ff09b1219e40e839c901b158c3c948039052200a097c593025e219c40d880ca07f40fc8114801910a20027b1c56b1ec522a639c88a79152229a7eec56b04fe02fc7ee839a9d8b15a47625071a09a1ce27cfc5691f3d41be36e8790a0d71d64835506d82960524012506b86a61b947bb50698ac21e52833c41f0a9141962a2844ea0c71bdc2d750618a223ae43748f68a0bf0c6482ec34d073140862b2854f0eb2408282dc1450aaa1ba47bd48a9915222523f0c7e110b622b2762cec5030d40ce2b89032a0b314e429d8342a0af12d437184ca9f9b14442b285511f9a15ea82ac1871ec33d841ce505388ce036a828cf5f0735413e2b68308a09b210c44a504b85360eda824c6e90e71411e38f8f889eef1594288854f1eed203e458880ea08b3ebc449504387b62126458884909d94106395872d0b5d40fe7dc839c9f4714c47d1503d8dba1ce281dc56d0956146c2c148279052209a81cc27f073940de45b883b910a20ea81ac6dd1fe140ce3b187aaa0631c342b08790a05f0dbc1cc502d8aba3fc2815c1690ad640aa7fbc56b06fe3fda815c5510af6214445887e320530dec75950278dca1ce2812c38506b6)) (q (ReplayFast.packedGroup 6 0x5a485c4143828627b237ec76306b60e1484c8ff08287279c0a189b90352273c37e89f710f746d47b888b906fe1c8c86d46fd835221ec4e781ab11ca238437e89f30e4214342aa889b13ca0514374831520e1226e390876302d225b42ae83650f221e4c36e86411d9227a424486010e6a224c44d8efb1106435c356836d0cde1eb237ec55d0a3a1bf243dc1a90356273c0b4896d13ea3fdc4fb8ec913d221ec7c089f290f712242b5815f096a143437187210c021cd44498efb106e21240c2887b07b202ec77189ea9f5b22ac3bf4143828627b23aec0410171050e3ae81431372279c7d681a513de27cc4b68eb90e42122c428885310ae3ebc421888320f2279418e838320223b6c4fb501186ca23944708763206640443d6872d0e561c2c2d7862d1019400e1419002a0231d8c1c387ad0cde40428e1c075004911460478450a0231e3c1d7864104fa1aba7d6c9ef1d72214477d90bd139d212e380874c8faf17143c7475d93ce050c4dc91bd13de155475c8853108617ec265814513ca1c0480845fb8dba40420a1d1bd13723eb490389ed13ce27bc4fa8eb910aa213442988ab108621447d78555096a237c47189cf13e61b8c87c91c320f21c8426589f713ca1cd40a183870ede0d5c30085fd0bf605c41a1829f10961d6c3ae87d690971dec42586430fad481e8de89e713de27d47c090b313ed481623384b2a4031d644224fada37a060c0d78fad240227b2901c295075d48064f789f513e61b8c87c8eb90782215442687210e6a17e430089e900fa47fe25184149f5b27b44f389ef1f5a27d28fec51d1f9547ee8a2845ca3f31da41ad8fa8a1171d8c7e287271eba1ea41d183a1211547de045821ea3eb449c42851f3892211c28f8c3bf0a9147be18e8212a3db0a5c1d751eb9fb23ae28f4cf671d713f3e1c08fcea3cf0f6c061845ca3cb15342bc51e38d0a11b28f0cfbf1d71477e1a087a08dfb1d8c3938f5d0f520e8c1d090950ea61e4c37e86f10bca47228eec6150e99476e14180bf01f142ce39190b29f5b3eb47c089f69fff1d647ff476b8f561ebc84a87530eda1dac2f285c70b5d47661bd8fcea3af3fa43d4463d8c7a025410f51d5902620447b88fa3916a3e8a8e9c04103b5474638f8738a39f183c30b85aea1331e4c2e6903321321eb28e6c5cd0e2d472e2e691c98c5a16ba3ebc7d7105e0f0a8e3c617079210428e2c76f0685470e3ac871f0ef61cd434c879aa2d703048b5845aa383187c3a951bf818206128dec9ed0a1227ba8ddc8310ff146e670c84c51a0146de34486870b5d46b63d487ab0cde0db48d6845ca36b05a475951b382d2061a8d8c3e70a0946be0a28d16a35b20fc3f68188a3571664375814523530d4c68a5171a2e206128d3c55d2109469605f818882f715540b484c902f621040718efb0311468e2e38ec123431684389519f8846113a8cec7ed113d3b468c78ed10af5466e44e91999fb215ea8cbcb7f0a09465604480b8a327213439c519187ba11b2811c7670f1940568119014a1770c5485d50e78fba22ac8735023909a42ac811518f82d205f28c6cfd90af9193632c864ca317151422651898ba60f5a8c3c3d70b9e11328c2c05b03c1460e2b1865f22a521ee1ed887aa3031da41af87948d271244349517f87de0fcc600517d8ec645ee39387a8a2f31c8c87551778c2a16ba38ac3db0e2941863909060a2eb0bdc77982fea2e720ec42b517189d211628b7c15f21ed45b6338845d08b613a48b5c52f030945a62528588912f145444b516780aa08328b2c51b0956162a8b1c3c10dba3f6a8b0c61b0e99457e2f2868ea0e341c4265515d88ae40dc3cd515b8a0606728acc61b06421d321fdd0ab07f5455e2a1844ea2ab00f403f51538ed21e328a8c05100fd44ee3ac871f227521ee060887aa29f0e248a3514d80fe452e00a814ca2931c1c190874ea28f1dbc3d5514590761fa28a1c7670a9145063b48548a27f1d643cd513d89d61ce289dc6710f3544e62a1844d226f111c02183d6a26b00fc05c5133884216ba896c8371f5e44b2898d0790dd241c2897cebf0842111a896c457225714b43cd51298a6215a2893cefb1f5e3e8e7d18eb2a24b156c81d484f8c4616c43028649109e21a2891c5f90d8d44863ac911f8e3e1e6a19ec33d0a91447605f838103160d042b4511b807201fa88ccfaf06fa15a288bc01b0299445601b8448a22716843885111811e3c0a887c6410d5d443638f8568a21719ec3d050ad8dba42b2884c71f2041441e1ed84588f73180c3dc8868a20b1734336510388421522880cf71031543fe28e8582a1fb3b8c2788582a1f705c40d150f98a9a1b8c75c8ed3098d1e163c28548a1ef15442bd816921eb214477d8184a1e7197c366449780fa147c30f8496a1e3117481b879e8f7b1ef444350ef82c20092876c71f21d71d642b450e982e2066a873d07b0efd1c6e20f846c8e2b19d422e45998e36166438a50e58a3a162a43cceaf10f20a1a871c52f08b143862db8eae8277058409d50df8be2078286eced70d1d1ede3db87d6a1b719cc3d050d98a36160a811d0230e69433e2ac85150b0542e638f875921713d3628b8f4ca18701242eb81daa047139c1fc501590aa0862805c7630f513fbe86387a89fab187c3a64f8b8a5a1e027a2c4ff0ea53c8620f846e9db719cc1be87a09163) (ReplayFast.packedGroup 6 0x1f5e0a28ce88e2f0c3418e8721246e0c4438b87d70e6f28ec4548a3c8e2f1c8491b83110e2e28d42a8857b0bf7215442685fb0e711c5e3909237062244c2186d25106460c74188830d07560e9c1d181a9112a204438b87370e42482c4ec4737912a1cdc8d4859924223474911ca3b06a639fa68ec7211a39482e28691309d670514838473b8cc21e4a39bc8950e6e1dd437283530b321cec0a28d148e6f1c841c68eb306fe46d43f287e70fda210c42688bb20f228ec2ae92230ed21e4c32f8a370f4248bc39b4eb3a416294238bc81106220c741919251061a0e9c1d188950352493c4db87170eea1b942cc89cd06fe3a3238bc7211d66272c4e189cd0aba143438b8ff09d671b7437492648e2f1da43c985cd0e2e1b541a181671d66464e8c987e6a49f204418e832324a20c341d383a3112a06a48d48599139626dc372837b1d19204618e89bb06220c741919251061a0eac1d383a3112a06ac0d489ff13a225bc25a850d0e42493c9298a03241e1f9c3f4881110023b2c0af866f06f602fc141830b04f20a7c10b833ea4a7057c8ec856b0fce13b41ec925313fa0f6c76489faa4a71264342846d0a861eb2927c15f0ad61c8428684b514120dfc8da87e70fda213440884ed11760c2c14f924f0a1a416481d89fb07b627f424c873d07da3a12927ca0914061cf43d0922f8d423852916c6710f4146a62ae91a8a44b05cc1554895940a0e3444a920b8aba12ac8fdc769239b19ac3c951a9a0661d8c3958791239a1e4a44ad0ef0b32272444a8a38a1df27240a28a38a05b058c877430d863a0c8c928830d205945962ad9252a05b28e450291650dba1bac8168a4ca2cb27245028a39028a1554483890922ca157485186fd09ea141c52790070996482c4ef51659392281451c814524b5225652686eb23510c361868895204b276480384f51f1d39860a285550a1a0c449174d1d8a1a1f5e2aa814524491cee51e8a3b06fe0d4c730430d8e760c343eb8323063a488c44a8a371a3a287430090250aba0d6c92b8ff0a04b166451d83531cfe0d644f64d1d8a36428c9274895861a1f5c0a285550a1a488c188922c8e770c340b487d724a20c8c18e8311052e459491192671a3a1cec812876f070a3b2c44a87ab0cde1a14279858b08ee220450e8a2902be0f6c1bd91faa4cf14342898a1c9a3b488c4548d1ca4471b7481692109a3b060c44a855d06b61da42c490d524421e4c35b80db1a3a25dc51480c10cf6321268ed20b20f122562cc8a3b028a339a39dc72122ca15ac51e8a2702be12d428686e90aaa051483c873b108221241ed83ed1466488424c855d0b323472186cb13061a05640af9007136d0c364e387210fae270c374850d062249644e68739112622544078faf1156499c4db900709ea428c4e5855324463d6c3ac82b90f3615a4139830ca4cf0dfc86d5265a05a2a32931d15b0b0e3fb627984f51fd9456e29d8539070e456c930c3870f55496e2cc8ce68faf2c4c3eb5169870e13cc3d550438ace410a589c55b22d11f5e92d8323063a1f5c2cc8b13140d497e256807d0a361062589c6e31b151f5e2ae921306460c743eb4b0196261804580473b8a1a1cec26547d786b63fc43eb8a0313f649763008d82a4b70c744ff5259870a1dbc3d584f31f1d495e3eb8d82a4ab19843c75253894e16228fdc0c523f60632928c31d02a1493e2cc8d8aa49b3a8471d82bf1b5d492e43187caa49318742578414a48f19841285245826605923ebc7d70c42168438b41db808a17540ed52438ce63a2a841c601210548de2889236a4831984124523f894201fa822c7a1208a1cf291ec5270af548ee3d08fb10af148e60af89dea46f143451a52358bd2179c28252338a9a132a90dc5090a16287a3ebc5c70fad3ff690d92331ffa38e2919c2bb057e369a90dcdb7243639fa457c8af0af148c62e8824303b548be374922d8e4241c2860d0c11eb548ae37290c98eb243242b452298e72489e7b38578a44b41c491186e9140d488e37190708c770d0c31d833ea44312642c4521f84623c3a90ec5290a4e3b1290dc2b71c8148661448250a42f08742d752159e2a1fe2909c51b0b0d484637486e5147531e61f98d789793303c5e480ef18f146f6245857ca2730dc40af8565073112ae25589eca1731eac3d6872b0c9a3f0c845c70b0f1d12ae0a189b913ce155485c81ab035227c44e7921113ea12ac84589f6a15342a42ae84a50cbe44e47d4508ba15227a4285855d0ad6155425a815f236a1c8c3f287e7108613b41ed89eb093243fc4f9907913ca0d948de86dd098e0f0432f8692895715740d489cf035625b447288e10ec6422c4f984ab0dba1ba43c8836513c948464b681690aaa47f44f986e309563fdc4fb44ab8e4214340af856b096a483c3f287e7108613b426383d9078248444f4851b09561874208521187b20f6c4f584990d0a1c6a907c15f23b1482e9058840997f0dec05f8cbea173050c4f390b923f227c2457c8af10a1055e2b1865f088d05460ab800d02a148361c183aea4173bec8da5173a2e611728dec65f0f1d42e68de90b913de42cc4fa52098dc61ce2903c51f0c32104285cd1bd028626e44f389ef13ea27c44fb8f8113e61b8c75c885310aa210c426838520f2279439083570e720c448f64f759eea1d3284cc5eb03c1404614d81ae9137))) (q (q (ReplayFast.packedGroup 6 0x1812970c7fd0b7a218c0e652df8ade15c435a8690a5bb195c2d752db8ade15c496cc63925b1479628491e4a0431c8c2849020a5b317c434a52d78ade15c496ac6970d214b4e01781caa5a3023c02d80dea59f0b141648da4a59b00c41e18f0901414b2e0158eae80c3018402d846ea59318cc1138f34a58f16f42c892c59e0a19227f5c62d0be21adc7f54591805e3aba04ac5f107760714781876701260254839458d8b1a164432452c380d220c43e24d03a586340c1678d92a5870ae415b8ceca58319ec3cf52bf8cea11fc22d52bd8daa0aaa95dc5c70bca18e476086f30b5d4ae66748d350592357a95bcd1f1b5e0b2472a52b58a32158437f8fdaa5671a0c1f1846ca563157c20f84910cb60f4422351438ac6450a957c40d0b9200f41eb52ad8a1e11e42bc52ab8a1e4a22953c50f0431191e2d88646a547127414986c6a25b143c1ed84790cf608648968850a3b313545054d8580b6488a6c0c4df09d215e47df8186926f143c24288ae90cb36146a686a71b01050e1ad81430ec620320a1c563254e4a8c2d4801f0cd6087c335876306b63ea495392a320661d8c1ad87910b52008c2cd872d0e560e3449b91d910ca0aac1d8903102854aa61f48620a54f07141ad81c7067d4a962e785d30f1d4a8e3b1835b2546158c3328792a5470d6c81987630f5a4104316863924de1e4a950c009002a053a94cc18f011a0352901c31d240549b600b80192081492618e922785120eba8f3c7d510b947661ad833e8e13123c2c140dd8ac21c2406e8fdaa3af0afc6925185856234d28b4d2270e79421e2a88169231e421c3ed4d07a2d2341c6cb82cd19d5341e16582c91a0d45a67198d0305aa364a82dc50d20b54466067868ea07b17c48c24181a4963aba0bcc1790a52060237ec30d0abe1bf418e89d1223228241c391d924da40f4503854f06462814390851111d2239c18683112492280c14b92990c26475c2bc885110aa20dc42687390dba479c2e78fdb0ede45a28f3c6c50d9a19bc34289fd095212844b791e713f549262a78511249221544268739203a1b7426a89faa2330c741918a05207a281c39087592542446442852a1863a40f450391d924da153c1918a05253f14442bd5249a49215e281ec30d0ac24764936831d0646281428883111376154481e857aa53b158432c87090f194a6e22d85250af14a6694c87ad0f5e1cb47f452998cfa1a048208fe924c14a5e29584eca52b034c0688024a5271b7426a529183860704107528f808a012426b45ad8b4616a4347459d8b3a003c2d6814d0e263f82945c5e50c424a162cb868ea447078439685f10f611bf618e91d924da1bf42a7928b0a2215ec4288efb250a40a28ebc8e711d2475c4fe8479090227ec4b783c72445475e24891d68dfb0c7450386fd251d48760af87210a220dfc90e90c6a51f0c342b0815f25161c848ec926d0a220c741888a0906fe40f490e857aa07b1c8481e50c7a3ea15ea7f7d0c71fde1b2237ec30d0ac20c7447388e90df94a363c98fef0f2143ce25090f2a07b21547f8884d20794a2e18e832314094a262a78578a3b30c8c18e91d914094a1e0e381c5067d4a0e3f4883b0fce15ac94351d9861a4a0c18e81a913a2433c0d5896f02be1c848ec87e910761f9c2b584771d92123c4fd89fd0a264a1e06083db09da14ac22c528582d226ea941c89706194a062968456a4eb14542ac92730daa3ac493a527fa16a274293ec6d524f7173438952798a2a1564938cfdb24e23f8293bc3a70b0d49d638985d309ad49ce7f08fdb026e49c6023814ca4df14e429d8344a3bf0dfc8ef91b4a4db0c74500526b9e920782439cec324d2068c439854507ca11ba934c50102c611bc213802488e711cc23885010a8a068a624cc4902ee381a932c03f0086135a92dc6011d4d42fe8d490be9fdf1d8c3268feea4af171410750bfa17e3b668d481a1033e058c76c52538cf63a2a928c07700e20092918c041246147a604480d8a3af1a1420f86cb08da182430984ff23ad3dfe3b78f7e8e2f01f409445fb90361fe2186c31d064617ec38b830d0622281450089ff140e48dc39086e323d21ce2924c577091611fc4fd924912dd493e0b490891d7117ee18e83230e2e28141868a0113fe48dc18e8323140a0c442fd5249a03227f22fdc7210bf63ae28f0c15f02d20dfc8f081868e6f069439b522f82e2067a830cefb217921061f280cd08dd1cde1c183b28e2f210438b873706224182911c07d24911c5e38b89c2a39b1c8c81051a982da05840ce51318dd621ba877d1bb078504ee0b6813a9ed30e0c0cf4eb382c2401a420c717061a271238bceb30e6e1c5c1868169146a41e484388409d671c5c2a8830d0e6e48dc0b48e61a11215ea68ec56323991c5e38b8737864628e48779251063a1cdc1ad83230ac61da43c9866b13e51cde2cc8a4d0dd6349238bc311061a1c5c91b87210706276c4ec85510dd23aca38bc71706220c341d38e610e6d225630280690f8621b239bc895246e0d6c39b48958ede1eac80489d8902305b42a44717861a0c8c18e8717102222544548a350aa234742cc92112445347639088f511e60c3451a9237062240cc396872b0caa1e3c2bd86dd1ed122a61c684aa912b20441d9828913d9204638b830d24a20c8c18e8311246e1ba42aa814520e2349438e90330b31) (ReplayFast.packedGroup 6 0x271c4e186e30e420c5c1b882811ddd3bb603e812a879f016c06a404b879e2244932928f00951fae3f5818688db3bb434284990a6e14e423684ff0f51500e13f828112f5500628893eea7ff13dc2a44f2d878e145c209cf2d00e6104a9fec4290a914fee05a812aa7f321647c853478ab6123c9a3871aa7ef14449ee93eea60f0a04983499f850209fc4cf53f5891e16121e8c3d1266d0fee1fd8854a7e30aec409c72102be0c2c4098fd91ee24fc29f9d3c51126227477d8fd927e33aec294857aa7df153c2bd52298a2248a23dec6b10f7a11729f6c375050241529f5c37526a13ee67dc889ea7d34fa4241848914354fa64b9847b12e94f9e5108a2d08fa25ea9a8c34f0dca0c641cc8821109a44f49a885291ec544f6271913ca7cb118c2824f3f89ae3cfc7f053b990a2203c77d93b8a7c71f840bf53e1895e1b3239fc6010a26213439f84e720394f7e0b48fdca7bb214442e8efb101e209c9dcc31727714f6e1a8933ea327199c390831723254ee6390837102be4ee29ecc511062e44e29ebc70b0df216ba9eac6dd0e69125628d84950b053bbe7778738a7a709fc07b53d19dba15227b0c27f062e3d829e7c325196542be13f90aea79b1b8c99d4f398a2a3ce2796c3bd1e59458e3e487be8e7f2134855873f22c60fe29e5c5f904213bb6342849924423bb42c153c99f861ea29e3c49b10814f1639083170e714f0e2e28620a783075492353bf85fe173472c53bd8dc61dfa9ddc38121d94ee60c5830f04ba0e729dbc7630e75018e1f28062a76b01f420c51a18b2a46829d9c31914214ec672582cf1b3d340e6818d9b1c620af468553af8b3616ac38953ad83c20f8c2f884748e5f168c2d5872f12414eae2cd85a30c414ea691a8620a74f082c7928214a65f168c1de85a9077e4cba838c50d20e14e9604493a380a203529d0c30d273f0a241db539da3aa0dfc185539b80fa084a9ccc1d505fd4e5e04480d4a72b459c03a8214a7271b4c38985950e5d4e460e081c5048d4e3e3008e98a71b380415c8df8a6bb0e149ae8586a7170ccc124538983aa48629c3c31514114e1614883b6a7071ddc75253818b2e169c389537f8182116299dc75926754d66106935904294df61418978a6774cec87643e187c21062915c31524554dee14d83b4a6f3086c1a2522b8e3e48aa9bbc49d08e14dd677d920e9f471f9c7d1537386f638529b8c3a31ad54dbe3b18792a6db0e147655167a2ce08529b5c291075d4da632885aea6cf425c0ea9167a2ce01fa9b2c38507614d8e0ea820ca6c30c741d6535f870a0eba8d6c0c123594d762799146a6b71754389535980aa07829abc1c105ed4d5618a8a02a6a714c40c45351869e0e647b1881f0a6222ac1a786e50efd42be1bb90af21d93d860af8f60a69f0a0438f867306ee4c229a6c009001603527b0c0bf06ea3d840c5507d873a41f418551c386f23d8c2988f9ea093146c24a83dd0822106401e91c296632cc437286e315e92cc657e86e9166124861de84bd0a09247e05580b10049131672f8d11098a3942037c50d209101b648f892100490006036800100dd4d2e39582aaa693146c24a8584a68f13c42c24717895e1c5a9a2c49b0b0a13c427a846f264b15140cd4fdd86ea3f72967c3232649425e18e9096a4930d8c9244edb8e463b6a8c7c2cd259d452691b8a38a1f3142487c46d18a32452225cc551231d04c625c8130896f12dc368517786ca367284ac5d322ed1c262ad8708839f147484a41b98372073a98cc6d70b4e168434786d90f61498e28a931885eb06a493141db85ea076a87fc55d21fd4d0e3b4835f20614d061538fb6a67f0c5c7b2533d8ce24a043cf4da3828a368a7c2c75906f23e12839c85711061aca768c72d0e563fa47e187ac9cf311e41ed84569cb30bfc17b86d50e21391e4408531108936ce0b885730ed241ca6d1c54d0a123b426abcd57071e0e446a14d9d8e021e3a49fc93f1b460b1c1688d9c9b47391c73c82cb1b4524fe72c8db3058639e249dd33d12761b8c49f533d8dd21b944ad533b916622ac3bd533991563d6a99bc5150ab23f6a99ac3bb077e156c2538446a6670eec1de851b095a01f42094e97851e0d8c1db4e959d2a386c34e8e96a663341c68782b119e14cbe3468474a65b151c3c9532b8cea19ec4b253298ad24c9e2758186a64b0a5c30d8212a64712a40ab5321866e152298fc7690f254c76248815787760efc0ab51e3893a0efc1de91e2a40f0eec1de9206a637146426b4fd7869a3f5a84bc1d5051208527ebc1451fad20ce1ae81d505f1109e23d909710661aca064c0c9084e11ba98cc55909ad45de26983d68f0718348bb476b8a3a1c9c3b5477d8efa149c3c15317818a02fc4cb53158aa2431a976c16925d94c4e2be8fbf031147d68fa857c81f7019407d53118012002c06f530f95be19ec577530d838e07141a3521f8116487a985c63f0b5d4bce1c692f2a6130e747af87a0a60f15941ce42d985ce0b620dfc6cf037d06d608281b4a60b1f2405153038f861fda16cc2d906854c0615386daa5ff188c32452fd81c6028a97dc0e325f3013403352f790c64b4a97ac0e1035d4bce5bf856d0ae606c2978d0d3041d2c6e2878b1a813f492c04f52ef8aa2143c86352ed8eb23e12975c3f50c094ba638f912ca5cf038406d52e58ade15c434852e38bba)) (q (ReplayFast.packedGroup 6 0x3d342a4841f14354fde2118096a3e312f48f853f38cc6113207dc09901f54d5e36e923293474d5c4d1848b163d4ee6227844b083e12ca9abc487090a26a2409c54f1eb51bbe0e393568d9f124c2efc41f08e1148e335879487db14449f9831706e2204c367815f0aca4fdc390856b277215ec75c82190a52148c75d87e7109a13b439e83ed0b66177c37751f3883e47ca94dc4bb0ade107c24892b3253545c651990678ade419a349c8371df614c429691708cb70f4c26b464f8ade107c24892b30d26196c3279016a8bf1bf48f6516d818245b2a19c41f12e945ae73787771d3921a6a19916a905720ac434516b890245aaa1dc0c12875515e20f848d28221134337910ea87745aca19c4e908b9506e3718734a823107c2469190a7a3107c3449016a6eb15bc9599016a5634dd4428529ba5624f4280bc5af1dba405a844c7e91df620ec428929a822f046408b86cc9fdf0f8c42f43fb88f20fec9564e61890a36e60b48551211215e26c0c4851b012c6623f8b18911f0f8c282460f9f6e3f0a0a4d1650292057444789f91fde05a450885110aa215ec42988550fba210c4269079141e36e4509860f0c021c84730460f91d623b43078a0a9b73057444789f91fde284428885510af6214c4219079141e052447588ed1b7250ea730c73d0e6a0b1c166817c911f45947f7815d111e283c2aa850d02d2398450853998cd602d41b49432a43b003c010814ca33b144498a512f86d24e62891c36913cd413e3b1929d1da13fbe0ae89bc9f5301f414593fa8c1f158c251807d09aa0f1c37b84150c1e44bc8e74ed19da21eaa7acc41f108136e63b182991b71360623c8b2499071c8418b919c943f1b749e248fb9f3e51341cc48f7826e01140aa47e386ea1faa323cfef1abd057618b814902ba3ea490e8169143e144c1ba86470c021f8a323c375209e05a4525871f02be199c8ea90550fda506c187415da43a287c0a480e10c8e180447b831906ea057450088fb051627ba47dd4571fdd05763008d8302d2144c2a8879d090a214442a8d811df62134855818707f20ffc275815d005a1cd403385bf0f7e1fc40e88d3503f63d6247bcd832822357a323c3171f5248740b48a1f0a2605243ba83750e42505c51f88f711f629140af933f0cce475482a82991f463b141a687ed061e21343af8a0113de22ec0ee873d0cc207543d085f904ba448c323820f0212320aa2ec5bd039951667bc93c31d821e327d4c3171f51515e1b489ee9f53287c7d48601243a05a428983750fc70a043f14fa982923ea4827857528b93ea6a2b8a3f062e3ea2a2bd417243942560239094a8a70a044f853dd890a514a90ed21d143e516413e8375062e0e74410884d27ba515c390901ca7bb144c9ee8601138d51768b28a3ea8b721641cd5459a43a3d644e35457a2ca2a42a2ac4850431487618b921c9fdf353c1ca8d6a9b7312a47f78db8a82b224ca0a889ca43b052482789c51f524872a29c851254d3ea60a487310ec6357c7d48324a33b199c8ce901ca7bb1f8c9ee839ca337466441250a58e3e429439e85272335429638f90a4a8a30f6c23d87bca89f144440e8825282b3ebc7ec9414a89b207c3ee907aa7bb20942949198a7670c5c9a7504f8aba413a50fd165143d44f61928d5ea1e73db42799032943f287c87989c506ea05a4a268a012766417c1a688211ec621349ee913ca89b0524a26944513dd51361408a3f095e09f44f7866103aa01f438b861d0d8e40f4107542f850241529eec6dd0dd2135451a50f3943e4f741ba83170a220524879942f02be1592a17c399285e271c1a68a02a7bb4f7450f544784ba34ea891c71f0f421cf43379122a7bb05249ee94469a8b0e3c6a2521da43a27326a2c3931a894fc618c851106e244e49f893f28e2f0a6438b54478f3a3ae4a2389c2a897355c6b0544986be3eaa879c2990c3a43caa23c70d09a94fee25193faa0d31c348344fa99b720bac7d454458516353aa17c3751f91287e50f9417137d223e9a18148906b20d442b4149911e052450b50578d2236220a4d165111e26f40a4850d0aa628449f78e4710a627e4421942f20ae30d40bb8d6b28870d744f354418cc60a4c128543f90823c9a0a4c88f141e223444789bd02d228440a48a0b0a2650da209c381031105262af888f11d623b42518f4d078e3bac28b813d142226f428893ef10a61f74a1784b9284a0d4c21189f90292052c209906ca87b1ea49a08fc2a8774c5450c54398a2250de84493eea86b11ec1ed80c5280d00fe01f814ea86707541458250a86313fc279861d27693c862498f20a85f02d44f35061a7de41844285429a8522272a16c8b52857213439a54299fb25002a13c3d30891509625183c70891508e14783aca41314349045421895204aaa0fc601137d426e1cd909b02fd507601581d0a83722ec12f87a0a82b48f48865187a30e112277fc27f050226ca447c317111e3bfca0a54199a7609746434eff82d23bfc82ac37102be415277fd40516260a04524488d894e3bfa2c9c5931119223ea0c940514851bbe377888f0c095066a0a9417a11e1e72a0ac9cb280b4f6ca0293f71389504e20f84930899504614082051a9d4c1e288831706e2057c983540f871635caa06c35d1ad5502e28694098dc64f12a02cb132809501e33a87bca80b4f6c44b8f1d24ce) (q (ReplayFast.packedGroup 6 0x378ca0ec26b1b95501e2a986e3208d4a5e3f4883b0fce15ac1ed80c5252e117a9bfc6dd1fe50d961b2870d219e4cdc941c4350f1d456638091589fe70d7c7f9505582d24152615c3171f390e5e18983969093071c0e283488acf030ca03452b8ace1c840af90bb112620dc424852b26fd0636941818c936309fc4d84091812203625eecc2b01c62f72784cf09014d39de1f992cc96632cc45a08b2f0dd62bea738c5c1283901be38f806e95bb19cc33d8adc9cdb1d641a88f9e9cd70d7c3264e699cda39c473486991cd539b67368e730d4a39da9d8c5190ac2518a9c1d3831d5138c673f87331ce92186a4488612761364e1688d9285770aec6cb4d9b9b360ad41658d949b37366c15f8e30a9e74b243c754f1870a050a9bcc289212e083402a9222a117009479393788cb3196484554ef869a0c4c7b250938aaa424aa76c483287553ae2b1866b23014f261a685511ead4a762de85909ed306a47b447978ce24a7489d464d8ec615747e987930f2e1be432693c8a7eb156c9fa54e98ac64212a73c7190ea153961b3936a9f371d647cd505d86264172a71c3891eb953863308d9ca2131444884519ba3360e6a8ccc4e12331537e1ba87eaa9bb03140d98c868fd705a41a887eaa9b70d44817c317205d53667e594d789e6453aa6ad1030b5d534e18b8fc8a1070a0484154d18e460dcc47d54cf8e4e453aa66c727291d44a642e88271f91139640e84e510b23ebc27091288acb19cc2b254638f221d343a785e70ecd42a6252865f0aba1e4c3c790a90a86518aa25c55d0cc24c2e3b483610f2535a67ec879c87f7143c1ed83fa9abb17143a64d57815e02dc0124d45a896355c6a28d5499cf12f425f853d0a7e4c2a670cce719c235a41668d5499cf357466f82c719cd357616282d31ab9532e2e483d6a9930fc41e154c7810a531631481bca987198c2254f059e0a0742a60d0e9071552fe34e8d88a97b1a7497f54bb8d364bfaa5cc5c105aa00cc0e854b78b6e07420c5c0c502be062a256c4ad21b152d61c38142a96701448f454b182da066a984c49b26114e76391939ca95f52bc16482bd1c6952be68882b11a110ae667482bd1aa50adea5782b719e60ae46cc42b7859e0adc68454af9b4e345c15e8e38a95b2ff41f98e668e830b9475847138b8e1d0438954ab802a006c06c54a98d421a9c75550f582d243d42be54a782d23f028b4c51122d143de28890f6a62705a498954a586b20eda775c1a71dd5479e8f380f69ee73dcc79c54a3871205c48a38ecb0a0644440d1478b8a2218042bb8f670e691e163c58784a9435284713869f1c41528635186a11d314a7681b845ca0c7158494e90630f19392e026802701c601a271bc5b10bc20fd435286049c67014403f800b01b136969118d8502c6068a025c5170095365e6d28d971c6e0b0c7194da5a94236941588e4aa9430abc15b8d9ea93f020c0514ced99da0b046cf51b19e9246c27e9c7631fa552761c683171d6d0c3e391830e9b3b0da46ce54159d9a02ec142941488af21f444388371fb215f410c852509be115aa4dc5610ec61e32a4ccd251cbe0b246db5497826a0532a4ac4bb097e1c62a49c37721b552461c681489f930dbc7e453458dfa0c92273c45d08b6139c8955309819e4d140d385370a7611bc280819a8f4719ec1bb827f261106260c5818909d213ac297853108be40dc3d1548f8ede1ea2a46c3f3078546368c68edaa91703844d18b1d09122ccaa44cd0b1a1e0b4467654878ac21bfc7f8548586e641447d3548386e2057c0b487eaa0ef0a1483b91bc9f1313847c454818c663cd2a3ec5510af522be2a785110e3e43b4457933b116a1a94a15543b906e3beca1d50898fd2422441d84df08b94d4e2a7857ca1c7438c428935291131c0c28c8888a8630c341925345834e4d12919c50924654b6e25794308b3b00842ce4f858a9e3e1204ad2db01294aee0e292baa50711f4941526982c249a2a32c6ff09a90b8e17194578daa1c62434c38110d13d162788f44a7a315c49e85415a82a03da327c41f0ed24c3432754158132515a9bac5f11e8d193e32f8491282a193c3ca85d326e93f3e0af946490d33bec4348fcea6a70304240947d043214a429284df031245149bf43cf811e0f3a434c0bf26a51ec6060848128fa15f41b688510f623bec41b866f10d151fe24591f4a54f121c953547d890215f48718850a64f198c250844ca47b182c1ef8410a2730c4c89c4fad9ec60e642988fad103d159677d8faf0f3e1e84298932689cb0de440e88250aca3ebc7ec923d09c951ee3ac834f28f30c4c7ce4fcf9f5e3bec1c084e51f9d51de3948752a8eb039c2be4fbfa41e3efc2be547381b632e2a38c5cd0e3151be3b887730f063b743948750994b1d643c04c19983203bc652510187024402a36c6dd1eb551ae26084bf05551bb62b8876f23e2113422485cf202d164e2c986eca67b1e84273933ca8d31c9c30d874aa583031458251018eb24b0488088b909c63f649f75101a58222e40629100a8cf0f8c2374d819dae1a3258ccb191b022c7a58cc485163151963918ec49fc714647f1518da31a22e29abc50926ad518e2e98446a82b1dcc33f93fea1c720dc77d80c10316062427490e2a7ff15bc20f849127fe1c6a9f8c31513f14f4e2889414a60f02fc9e943eda7e24c1c1f654618976) (ReplayFast.packedGroup 6 0xeec4ae92b512cd25661dd8961256a25629bfc3bb0022008c00f801900da4ad44945369877600440119263266e4d86383814ca6631c9c976532d8ed247c298cc8511f5e3e9a976d14f1241055e2528156a5070dcc8e651f18ae605c48f8528186c64e226cfcd0726620acc15e8d9e95db0694576522187024bb2059c0b300f204aa8f5c53b26592ca633a8b28a2e719749b44e71859639c22eac51d0e950b8e2ea82e2a1330ebc1db810520e306549d1505f8d5203cc14350398a161804a0d40e581ca2ee2811d3ef09c243aa7f8c6711b113bd698c82aa9c23082c84c82149907078477a4aef852a4d82576c1710ed2401c1c1835b033e0ec41a1834529e61cda56fd2ad07b645ca41ec2812a891d9e14c870b8c361b32229d1eb11710d964fa836501ba069c80081a7201e279c8798f7d2a864c24184818309ea43a405d845315de2bac56f8e1088a7557c22940dd86ca27d44dc80dd201e279c3b380dd13e625b418b876721e62a942ae89f715da1e8c91089ea81bb1d9c4f9876912da06a44f3855d0ada1c2c25d851501ba433c9a18c8313ca27dc1b9905f091e27aa385c96d0ece06a44f38aa913da3fc4385832513ca054441e470b93da143439087690aba15b47f986dd0e161ce4641889f13ee209c1b990389fe3155439081710ed2279c554855d09822e4419295351fe60d7c36e8f33173641c41a38177243e2d6a641c17123e20e248a787ad10923b5c8204aedaa8625b44f989f72aba27c2554c31713e52a96391872115dd1d9e7be81a913ce157447288e113721d9c4f68aa506220c844f2834d028a538ca6889f6954b27b44dc89e7210a27940a88313107b051468847678a3a43fc2ae87668f1b1da4a8c4767a56a1bfc4448767086a18348114767a56a1bfc44484350e9620f43c6436593ea2a944e78aa9035625b41b289f1071a54dc2554365835615749ea8aed03560d942ae93d5071a12ac95a86ff0ece0e9c9414aed93e63fc4a7889f695532a9455480e103592aa655281ad139e279c4fa89b90cce1f9c42694ef0aba279457689f11552427c4f9850726fe4f12576d4ef13ca157425689e9190642144f94867850a0dcc99e8866954b45944fa90a309e615742c4954307d23df45898aa513ee273c4dc91b50fda22ec76d89f0954b2b848058d8320a62a9464380bf12d92b863b1945888a72bb457082810c02114ca28511f82a23442454c3db08f619c4940911e86cb06b41b288a8a0bf417caad881d028a4cf44f6953713e14f562c490cf11513fc638f855d1d92123c4f489eb0a26180433894ed11264f547f8555b8e3e0c64aad555faabe273c0d39542aac30d04983555f93e2273c841930908f627aaaaec489210516fe3488e2c8b2716fc2c9446388c61a4256fc48908f6266c9848adea1070ddc8414e118ce61a5c3cc955d13ce0ddc140955f034e065414e8e8b29f63842aafcd4f053a4c2408786911af555762ae81a90b1253ec6c4555b869a23eaaacc1a9112d555e0af91beaaab0c4c83b555386de4172aa8c31720a947561a68e42861f057c8ea830eaa8f120caa3554f8a3a1c22aa6c7071e714cf67d788370ce2120c99e554b8eb230aaaa4c37102be1faaaa3c3790ce2139c0608188aa8b41443cf55439e3a27a2aa0c15119d1403e80790a295bb1474800445388a62b7433a8aec955325b44fa84b121fd22a645481ac954b2aa45558601154954c60e181c1041946c60ca80da9e333c648d84f5582d212e47aa81869023130440847418daa1d028e5c7290e4a1b348e586ca8ecf158425d92b50dfe13643a68f4f07761724023921d09fa1ca439294970b5e1d9ca9843b5853606941da514d807245329cdc295273554fe33e863e924300640118165124154f628c875283170dec0c5553b8946113294dc55f253553ce09c94f2834306840cf85030a8e4982a9cc169110154de25290ceaa6b1e4c175878ca13b225c84e90cea51b15843b1928caa671bcc7e155318c621e32a97c30d0746225aa96c5c50d6a19b2014c02900d5349e1348d26a91b13540a841bf805a5232096c12d037d3d060448f40aa57013c41887c500d554a60fb874caa4f0fa403f552582d241b2a2dc16906a21544a2d552384fe3bba273c7ed11761fa441d80c10ce2139a80dd3070682406a8ddd1bb0371548602d80d88e770d9c39d551fa05a14128edc8690fa2476a0c6c15f0e460dfc0c650f187b611f422e507f8cf643c241fc72720fd200e401883eaa3b1864826544f84fe0c5ca27839ca1931b8c38f90c8a2574ab433d8851106e3ebc8958e78aa370c5c1b7827f207d54662b084bb0dfe4ad478d878caa2f06c40a450f3871243caa8ac727228d544e0d58ee4aa2306ac44b550f834a0edaa86c1710a9154261478736867b04f4a84433b86760cf2a85c3c70821012e0a5804aaa131c1c7f154fd8c3e53f2a83c7271e6d54160d490a2aa0715842a44f8582d23e12a80c4e10af553fe2b193e38cd64c2a9bcd3e31eb54c1e05f8412a3cf479c2be4efda0da3bf498351a583aa4de2836c37523493cb6a7f85450a76128c7a69425026a525c0568f2d20d953fe2a2853b09460f2c0598448a9fb147c20c54fb88ce1a42a46c5b5291953e60b8876f07120d12a7bcc0b1d4e0fcc74954f58e3e1e82822c3770cf61c7c82254898abe0f1c22354639cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x4400c807f11ba05c44b0818d123216ac398859b0e2223c41dd85a90b461a5433d8c0b1d5a3a7c74983f112a10ed60c6873111ba15cc39785150a0e05c44b08ebd12220db448c8317219223d210cc75906a230aa036c839116a22a2011c8dd00da08640c685750ae61cc4478801f00320e0c01181a5076a148406c90fb09ae23bc28192e921aa0634976895c89af24a41dac219031a23c42af91f10ede23bc390912d1231008e1c1801f003248bc06c9009031a1cc401184d715da136ca18893b070623c42d485a3229e0ed434a932b1d59136e1c1922f15da0eec1df85a9003e166c1ab83b302020a3c14d821f0cda49bc22744d78b56166c5768710804705c480384f507060eec2d48023003e250c4a6835709ad086610c818d077e12f494988f50dc636cc4884219831a144439888f107760ef449489430a2e253446c855109b6230c24082190e42215442e9229109a1f5418887350bf2105c03285a30032078406180f911ca09f49b144db8e62250c28b894d070605c400f81a509b618ec7a644d789b618ec26b926f20b2087c79994228c770d5c17282f1284618ea26dc357077616a400f84db1fb649bc82c821f05b6508a4a6c3bb0022008c0a693af09b524a61df84bd11b223d46d98911129a06342888e47125223a24a6c3bf097a36cc488818d0e62166c46c855111ea0044011814f071a144447881a51c8e230c474848106ae1c8491483111cb20754255492986ae0e0c00f80192a6a48ba036c8dd11da256c48c806d1252250e2b0932c9253063438f88f1128625344944943831a0ddc884406d92b6063439888f1002216a42d58023003e168c2cd801921aa1c4448c8943221624a44aa806ca2171c7c4a6c79d10a23ebc741494391e206344ad90d5123216ac398859b0e2216a42d18943129a255637186950cf63ab24a8c95512a1438e0db922e92b7442c3b791f10a960634288857b12b6215442690d50022008c00f8019123624a4a05806c92b7438c3b791f10a960634288857b10ba209c86a895b22171dbc2af91f092b7256ca6d8942a1c723b43b791f10a960634288857b10aa213486a9409122143561df84bd1b6532f633d912098e30ddca0349678b52168c347936c895f156c86a941a831b12bc0c688dc929f4cd4a8c955e92570d447ca418d9212438c28e856d125606344b39331129d259e4848f8112320636871855b1212438c28e8583094e0634478892b119a030400c84af003e035c871890923fa1e6447885a90b46252c345867119a1063648490e326d223d446c90e312120634a8988c2831b23c4060816921c63b24477850b031925862b683bf097a15748a049418d1e523a495c8f1018a0e3448490e30b52168c4a0892b0e4e523c8fe868e925700642d1801f095e037c47885a90d2a0e2caad892a928323c4062801f095e006406f8371071a438c48485a90b46199c3f688bb12823e9c4b08695071632f433a938892c32424871851d0ada4cc24a0c90921c614742b684af12824cc400f801901be23c42d485a30d2a0e2caad8966928300642d1801f095e037c871890911e20eec00885a900464ad42ae908502aa442c34a838b2ab631c44b081451281442e871890923fa4f5249ad4ff12691f4624184e6895f12bc3e888fc95bb0dcc1a88fa71176209c7e847d192121f448fe89048fa324249b4910b15ba23c42d485a30d2e533c3458919118619c40088023029e120c1428d2311b20dcc99e881d0fa20e6c061817701ed442e56e90e311da007c00c80d92ab9438e25788fca113069c8004add895e242456e81a711f92b7656e88fc9dcb156c0d38ee487f701941fd504d86ea438a49cc0c50cf60e048448188895f242449c84af11853a0e1b9910a927324242578575077e12f498d88f50a1224e46d989111d0606dc7c090b312313a0e1df84bd1b66244428484af003e006406c8171033e533c1b691cd123124e64788481263623d48f288511df6236446e81692aad153630d904c8827031420944af91b23a0c2ba854d240e23c4257936112ce53fc49c5361a24e21449bf44af9d0615d42a6920711e24404257815f018a43d2741ce8311b94c6e1dd8011004614642af8fdb26c24c662af931aa40f168c2d4876f22f61a3c1dd900b11c93a0e47885a90b46533c34a931912321c8c2ba854d06fa19ec89588ed11de0e0c90384a31d054c662ba854d077e12f46d9891126fe4c6448c55639c5a048474f555f87760efc253855b089132163478c84aabb05c47b4555b8cf60df465e553595de0362a8cc0b50cd9530e2b083bb0022008ca6184d692bb2574371896692ab1b8c4aa4c858cea3212a79c285073953b6240847f11a5530ea618fdaa4c70eec008802324c64cdca61c70d029916b62d690a2a8b3069c8b2500b895202d4a6145ad89e616b4805488d834e22320edd26303b64cdaa0dc3bb00220efc00f855b1f963b242528515230e111c33180b89b3f19ac8bb49658e0e1352257c47908fe255c25789649a0f0e1c1da4ced9b3e341c15a82bf19d94f562d6917ca747143c6c9c4791b7135466cb8d511b26366a6a8cd97058e366a4acc2c91aa115362a689250aae15544ac454d8a9e15329c4d1fd12c94dfe956857d11de481e23b847f240e24122a6c5510a9a4dfa84fc55d0a3a427a257c4af240d31e663c8d8292c3) (ReplayFast.packedGroup 6 0x452a991c663264302d4226531d9b420acc6cc48818a122202989c145141d445e0059116a5f7146497d4475877a00444aa80190d0a11d297dd1050e061d2a976c2671a754ba628886e5285242ea937ce4f074e398a882c5c90b8e3f6a730c50f1cc12496492948909aa02d488252578b92111a414c551105123c62a888f11fa148b60d88d6aa40f0acc68b51fb8a2a3cfa8f1c105041d475e2f783e6a393487415b51c5a38a00540f051c5829a00240f051b980b649aa8d7d03d1b9542b62ab87570a721f74455817d215a1dfa256c4ad035946662e89256a26f123c20f913721993e7e1cc8f9f233220928c7c151235d45be16382c510dd3c162de8f050c91074e2de92c503a545b60ca810d0365450607780a88c6714f429a844e897b071425f84bd0c6544b63bb8baaa11b14f425d85351e16101c22646338c664232885c0ef004e0a1c40390f58f82019a86ac777176543263e680a2a14b16c4324507180aa437a43bc5c103a121b60ca81b08c0b20bc43b886d0b1a181282cc82b0c09413627b84ef082e10dc20c42ed897613041768152a06f16dc2f08604a037047c08a824aa01f17948074ae38dd61b945714ad195ae1b8c568500f897e12f42e291c8a0131ae47f8c62d0d1d365e3c38d969f6300e475d4d9b82d21d6480d4d978b9a525268ac5950b2e1a3200cc019003e0352676c861064e33b2678c39d1ebe1e7a430c86119e2463c67782cb1a290aee15d8d9b1b2d35460c481b285770aec6a84f3d8d1a3d1c79e4cf190c2463c16182c719e13e6e0ca810b074a06b20e5c02b03963e3e981806a8b1f163c0de4f6986724c8276cc02701e201a275dc137029d39b61f788d29c8f05c48e24391872238126e0cfb1224135fe044810308ce5482272c37909c9352e2a890f4915f1d64457464f8ac6193a642c5112149234e01a88d2943f009c97d4967811e41c2059c4a30165258e3b6953e83430e1c0d049618b76532249dc56312750f162e183c492bf06a480745d58e4e1752096c2c102592576316952c92b703f49d24959859e074a389c6d30e25255e99780109113157c4444955a3c600424a9c68727a125462af9460929f1dbca1e494d85124d9a327d31d0c9d252e241916c928f00249ca493b86b647ea49cd3e927cd24d60af939c925302d4a2049278a1e5152492c55f28490bce179804502990f1601a83c4923b1e6c81b90f0923716542d087290c1a54f438c48f1904a23be7ec91bc91bb057c7aa48d5806e4652469c5c321de06e2468c5bd1d5d233e467924b2539233e01780e7014523166c48d870d32360a432c2bd058236da32dc55f0cb521168dc8e2e90733e3c25947978ae6152427d819c8e5f475c67945ad838a002c00f808f1db116ae2de92ca8b4721942d1869d0d4235fa2d1cd4b0d3235222cdc59b1baa0994648459b84be097466644e99b8238a413a8ca889cf0af44ac44db9b1235f434d8d8689af407c2818fe6895f0e0c0c6c0cf245d035e1bb8f9a8047142442240118046244406b88ed031a00449ed88d881af23c40c6801111b2035c47e815f09ad0fb60ea917482af3a6474e86991d3d035e011818d0e6216ac2cd80d70e2254442d580230b36063439880d70e22156428a86dd095e259c2c188d9002205a4011818d11e211dc24f8157119e234c46a85130c0201b438f942a82af2464482891101821e5c27384e9237d035e7648023031a23bc1dd933701ae055c47a41938b52166c4a741578dc6244206bc4af0e624eac48286011d51008e06b802329fe279a011d1f90045035e011815701ad06262ae815d835a162206bc01f0022060c00c802301be23c4991838d03065372011c011031a23c40c4819307da53c4011895f1296057446994ed2099008e1f694f103260624008818d11e2052401189471236233428880c122dd008e1f694f1032600440c18189031a16a40a48019003e035c47885a3004603046424023802223c4468802311890fb60c485a90b460fb20c9c1890b52168c0c983ed8d1624144788ff11231064e2d68189831a00441f681930e5e25840b3872106e23aec18b87e71df6213440e8189124e53cc80e88c5266624720c4c18d0022064c0c483ed0e5e20e44b081671d761f9c42684db267e254c1a58513143e3f4a41cc31712c2059ca17472f92be249431dc16902be0c5c9f64189831224122c0d4ff06c9136e764895e831323c40c6801107da064c2d485a30d1606243388918831306244b18ec90e624eac92d895683131c7c1bc922d11723dc406281888327064c47643ed802206340c983ed1296505c49343ed832600440c6851111e211fc1f68db91235064e008818d11e2136c2c0863b0326249a31dc51102d251f44288efb08251606a78891889b716a42d194f10d16241448c8011030623c400f80190ce224d40d580d719a2030446144d7818a43da0c9c47f1271008e23f8551018a0dd498940118022008c47e401191ba05c400f80190022136c26b88ec8023063446e80110326148627a900089b703647b444d7831a237426d817112c2135a26dc8dd00220ed6281914e8327140c0b8896103260ed48a384d79222246439088d9062e0dcc736401191ba007c00c80110712407c87d81a701b1004646e8011076a401c47643b5835223b2008c18d0e6223742b9872f0a2a146c1da81a70b02)) (q (ReplayFast.packedGroup 6 0x532c2958a3b14723e045a4452b9386540456282cd299614ac5a5ca3b169305a47fb8a3c8a5706ac4bb83850ede1eac76484f324ce28ec451870908ee28a44ff8a1d07b61b942954ac5aa0206a49dd950d158a2d2485a8b4aaa1b0b34a6593bb147654040d589771b3628f29ddc385071a49242555307a60e0d049dd5503aac2436aa80c2cd146953ce1be94eca84b1b34223942508991dae3b580170386003c0e0807f041553b670783a51cc55376338891ca9b718042b3c3db0506159aa65ca35035227627dfc48b1f7d5326079857ca37b15448de54af8a72150c22454a388421a528e8d1d107321b741a58ec6a8bf031438a545b869a0a041bb839b103a20947d78fd92a02436aa2ac6dd282d50de7b393c4a82f0d84a0453ab86ee0d449d548f186de23c2498c37512614f8e35987770e69472e8e5874ca4d30dd4140945aa443214443489768ad3154491042cda4d215a416650a1815a428216cc21305b2083a8bac0b3217d3ec621b82508ad3270c51d8fb1141e45d41a8836f27c628dc14088f1073625dc4128fd90ad14f8e1a893e327560e6c51e8825299e3f643ce8a38a7c709fc4f6897723e70d740ea8928a2eb270c50783510aa215d40d889d90cce0dc40b4945b0fca3bec13e87dd10a205fca3e93530132143c23b80f3143a3bb44bb4fb19476270c9f18a3723e6505c1c1817106ae270c2a8918d147a3e043b78e471b4a27b4186828903aa46948ba8fb104152bbe0d28aeea82f122c23f8977095e28a28f9c9c3147615d44ec816923e628f47c09149286d4f8e1ab82ad27c627641c18357055a517a9f1d0b5147a4e761c2945e859b054493489c3147627fc1668a0f29de2764974947b14724ce6a678a3c8ad34d4c493847f143a406451442cd93fe28ec1668a3d1f024ba451c42cd8eb21c8c1a98551216a27641c1837d0ad2346c93788b3059a4ce29c6c38306fa398a934c56327c627b28f9c723262a477c287866f0ce22874a088a28a3a70dbc72751bb8916463283fc35929453fbea5194f88acb0e042b24fb98ce6477a7c8c37b282d3d6644990ba876b0ed480f4b438506353a571c7211f7124c642c834d1f211b661ed87590702031483f46838ce619d45a144738ab6419a1e2d1bb07890aae4f28661140d04a62b982ab28d61b64a864063893a033c67e84730252018c14c8ae312622b4435a80cf19fa494414c8683041d24c614c81c51eb2044412389309eb30a6494886b523e51a0e341849d1eb20782571c1c124625322568c0cf23e51a0e3418fee80c749a40948473019e33f414c806302224944100825111c1018e14c847300c60f960e081c504922382031c299019e127409392690c2633f41f281e900c6474a1f2d2690c3604a40d28ad10532033c1f24ad18532033c24e812724d2186c2fc8129034a33f4984841f1082247c9c6485f95c62b421f2c68510be0f941928e10a71b279c4f289ef13e627dc18c837719094c96503835113754c4e98989bca4d3127414c86cc8253033c24e9269001e04a2934c473019e33f424e9325273a1404a2a85430a8a4c32239c0cf24d2127423994af025333f414c9251025149a614c938c80c7033c09380b1123e49a4031538d895e11cca5780cf19fa1274a6581111eb20094020849d1eb23844192861b271a083aa65c0cf08e652bc67e849d299349440934473819e1274342838908e552be25788e106c223ac473891528f624329cec0cf21d14c96067802524d24c9442044af834a12ba71ad39d1c6a36641658e40a40f52bc1579206a95f38e41628d08a933362c16a8ce8a73b4e746d082bf1cbd225602785e111294e3686f86caa63f49441074cfd877e33f26f3c53b068d37366f38dcd04aa36ea6f3c25304b6379a8e4c6390d29212e18f884a9bf718242d747658d92179436646f78ac21d9437b879099fb0ef4a2a801099f715841ad931e9263071c8e489308ddf003c010814f0ddd33e667e8cf919f533f69c68cf999f20b141598dfa99f333f41578cf8a8c312eca815455893a11ba9bbc0cf26ed510620f92b29e7718b435a8f3aa87b09546d5531da95e4c74679542b80720532a14d49928520b2c1668cf2a853344416a8da0a84b010ca65542384fa03d40748c18a22716548894891a19e156428a8891093e01faa0bc3851ae5502e2ad8588a5634ac4a00511d8eb2057c88e4f238b423c8aa04c7690a47158c29153ed8abe14647ed53e986fa44229f3c14509953b463b78ed088af115c35653d5834e3df29e8c76f06914eae1cd881d104a408e7d78fd9204541f613f836f20f94e9613f837720a243b27dcc3171f721cf29cec2b1056a36da10fc1511d760be20bac21f0c7a05d42a4539582d2416a865c51f0e4e432a9c4c4f91dae3fe29bfc38306ae0ec2873c55721cd391e1c48e46a6cf0144233810926c14bfe34c92fea6c716ec01883c2909f1a644275361811e03629a4c1f9086a3c2c0fd8418a67b1f0476c46f1938e19d44e046db8de21b6a99ac563089947a608091e8a5bf1d2c3a9832129291e9e2af9066880715749a441998bca18b434687a70f4a4b7c2018199011a3c6a201c5c908061414310851907ae4d340cb8f1aa46f157c866419980b206628a4d149246e14245205333a4e20542937d26f1ae54cc628a9270a65f383c996ccb9265709746e5514b8012) (q (ReplayFast.packedGroup 6 0x1be49a042f18cce2aaa16ec29306d20b7417782f10276490492381c5123d12b614089b088db165430993588727398c1c98e4c88bf0dbc13f919a85570aac22f8a05028a0e34192949d0986447a22fc5470556242448384ad08be39ac526445f8556151c25693d113be0d4433387e910761f943ee816908da28bc062855502fe02642368a2f0ab644947e58a2309e60f6ca47866f08be10749f989f2895b0aac52389071212151c1c6876f2a92277c91c83710cce1fa441d82810fd629342ae835f1fe612b43c986f914463afc396948f0d1228bc23d945eaa930e2450e8a4d06de0d444f9952186ba398aa12c66f0f1d4f46a6c8546a19b453c9e88fc49a1b156c4cfc48f21991db614695208a8f130c2a3815105560e34a4e8325140a05147eb89df06de0e24686454785561db4aa482ab0eda0e24155836f098645242aa8a410af6217441389071212151c3b781711b4a267c7dd8fd1062225f455491eb06ba075410d8e47284a082a4cfc90712120d2c1a890b91499151e2a382ab0edb0dbc52094a713bd151e1c687af02e20e243b7876d05560e342a3949d064a36944cf955f09ae559c3c7555f8556151ca4e838d064a267cab282ab0712151caaf5567820a084aab2cd93229e558606793d18e5a3b822a3c38902e21dbc3b68da505b24f442a384d7020a1e3a9e8c76d071255849e895651dc21cb48a35565819e43ec2808f20aac30e240b8876f1b4a0d146ce82d705be08323b6c38d0f5e1dbc1c487ad0bca0e343b682ab293a0c944cf95611eea3b82ab0c2ab0eda0e24aafc1710ede36941c68325293a3734702499f898605441c681b71a86337c0a2899e8edb1db4aa4c38d0f5f0ed40db810b1b25151e1c681b70f5e140c0ce85470f594f461c6921a8edb0e343b6921b836e0ed23c7c78f1fcd47ae1ae94f8a10b41047f3476d8eda3f161c48eca8edb1db47bac0cf1b27453c3c7c3890a0643ea3b6c5e50f1e1a3c770876d1b260b7c6cec38902e20d226c9c2ab0bca1e3c34785970c4201f43b68ee1071205c46d293d105ae082a3c7c5e51dc253e233ed1eb26190aae6ce91fd05550bee0db8d5e8557367417d8f750cfa1dbc8bd868500220d2c1a683510c9a0aac4738fc50f1d19f61c681830362130c0a887d71b260c44a8a836d0cf9364e3b7917b0d0a1c9c7da921b1fae28044fe8d9313f53dd617d84c302a21c9c1c6914f036233a40a289d08ddf0c4c500467d9f76280217dcd9d210a0bec0c184c3299a19f434084750dea3dd419086ee9eeb0d7447042fb8306130c9a0847506420bec7ba5085a10a367223ac3bf08e93b3e76793ee85f7071c00780210382053c17d50858e4e453c84295492a970d444f055498e4e453c8a3836d2a920c44aa55085a99a1a14008876f0e4e0d7c38090850cb214ec986894eaabb14244ed554b9f76276aaa4d4cd0d0a0044393914f0d0219f430d874d11b61bd29e5c5a12a953e2e384868e9b7f3fa48bd427b8af621744138f8a83bb380470383051b7d03e6061848304f603e435881dd00ca4f2aa92c36f1f7539e60a291309b3b0e3473c8d9d299e06b47d94d9d9cf2533ca0185552a9214242bd885110ba215c77d88271106555ca9289dd0916556c992917d069a19bc4e789d10d5e19046ce555baa7e2782aa4c9db2a9253a491055578cce25aaaa4c97913b628fc52182852a914afe06192beaa97169c347553f86a24c92367c0cf0d9d39e6a678e789e43033c790553d87ea225273cce7915663d741b685552a7a276c284857b10ba209c4e7905d27322742a9ecf5d06da05a4a748fc1244139e655985551cf227844ee89db06a254d6284857b2a5b2174413932585023e2e1b7839a9cf305a473c8f8aa44353bc5004f8b947e0dc47e04e799cf23e0e2848f829cf323cc5214ab38a3a28e625388a293ff19d473c49ed869a0d4455948f5869a0d4458648f385025522326c34d2649034e0698024843328e410c8f8b08b627b451e89d92a0223d4479933f27b653bc1a58a3b0c9a27fa4f6c9d90a5642d451d89ed036228d4a4892210f39258e820821d12c5548632e86130d99086651c8f8b08b60864a8052a38bf24a8a10cc21929b228f210cc219147627b6a2589eca7e712949f955038cc61b1aa17c67521e3030c87852138702540a7bdd4ff053918ee1c490e288b7116c51b44ad895a484a22dc45b2a023e2c51c83170c76276450e934f147928a60b4942e943b05c42ae856d071240cc76584f309f21cb438490dc90470c5c894879c88b7116c51c4521834e148480f445b9f1628dca808a3b06a2116caa58a3c88b728ec9ed89d902e20c5c39088f511e6156c7e48281103a20844118837109a1f4c441901d143a146c24f8eeb12ee03dc514941107ba471c4a940f78cea120c06186af08b603dc3208f7aaa330b345954f8b8a56283a43fc6af10fa21fc41b88ab1f16116aa89cfaf01ad537e14094de884b109431f550d86b24daaa65c61b03aa4d62a51c50f1b7150961529250a77706ac74b51ed861a47b27ffc8511f5e3ffa812c3592a112d2e884826322412d2629b85430f2114ae5a4852b204a54025a4d501169216063ba85809693270ca80852b0ab64d745a5452b859a532c4e195010a56129445184f31efe47e45a54ac58eca1b24a12841f294514ae295838d29fe12aa295c9c3059a) (ReplayFast.packedGroup 6 0xc245178a4d0cf61d64aa2879f04fa22cc45d89f31156209c0ea877f194a0e6436e864106220d74419938b1ac12b461cd897d1d760bc41cd8a4713be0ddc140930915a228ba558c1a7064a337a552d4b100c50bc67bd8ebb15620bc45524ab19ef60bc45588eb910a23ebc1cd82ab069a2c5c1a88b15069605c45758edb0c9e2c42575cd2b16092ac67bd8ab106ee3eec178839b1d692ac6155839b1ef60bc458b83132a492a96284839b1f724c5455842f19d763df47c182f11f4a1da41b442f186ee3e9475c88511f5e3bec1a5839b05560bc45528edb02e21e84575864f261d3e961a88f8d873629327c1c39b1efa0d445a6876906d22b9a7becf7b1d763ae442e882710a61f744288faf0a120e6c2aa8373239a3e948cd8fbb0a6205fc04c8f7d04fa29341af93c115513df69928a469ef70e6c5204ebb85560e6c527445f86ee3eea1cdc39b08be0aac75d8f7d1f060e3484f91591ef53e0e7dc915913a13df64f18fd7289228227bdd1e11fae280275dc2ab0736117c75d8f8323fa291275dc39b08be47f415591251f8135261bb8fd09a571c8c7414c7384fe0dcc568c723121f4144741490b8e521ee614694ca8993142c900445f873647f41cd845f055613243dc944912160514a7f89e492173ae442987dd10a23ebc7c686dd223e44cc1a689e48f7353fc4f744c9a9fe27da22fc45f055613247dc9020899329445228e792041117e264838d036e0e6c34b82ab0aaa117c1b98ad112fe290c487890b04fe142475c919b10a2114c7d7828d0c360c84a6581d51f4a35242ed8d2b0ec21d7c2db87b895a30d447d3948511723f6475c827f12f1117e2aa8a51148a117c4c044c985560e6c264872306e631cc5218eb910a23ebc74187a1146219bc5684c738aaa130c1a8892b1f4e3fd4a4286dd11720c4413e8fd91d72186c4f7835d03aa20cc10a82ff00ee3aea264d1f313ed114e1a889f487370aac1cd845309923dec87f838d1efa06b424d86910242043426191a702a24fd4639510f84ea3232639cd0118e609946914f7b8736114c9ea877511ff53fc06e44c98736114c15584c911fd3afe1a58d1d0cf923fe87f8f7d071a06b424d81210d22469c47f8281120719cc71648ff8986054496e82811a0113261cd845321fe0aac9ea84c9050223fc23b890296d32da4691854908c21a42481c673050215743ba8edb116e0374441910f261523fe96e84c302a24f541c68f7b1a01132622991a70735114e75f82ab0736114c5258eb910a23ebc1bb87750aaa1c8c7dc8fa50f42240c47f8a030ec21d7c33c87010642132409e912f13e13afe2298a3e8ccb1c8c8ef4653a3121c042b191810cca3afc3298ff90c1a1d42229d137055650247dc872306e6280422990daa81315545048a45069a54d289bc39b06be1c0415594151db622e4a049136a82b0d7c380940913ed3d7e76d8f5f264936ce31e8db2a7eb051450151c781c203728c4c7690e4a0a9c36d4f839f06278a89bcfd91d7227ba899d07b1f490f263f4844b089a0f24899509b8ab644da3ebc1450fad4226247871a9a8b09fca4247d7869a42221cdc39b14920e6c3eb8d450556130c528897f050a0dcc3918fb9140e03741ae86731db6477c45b88bb13c21f4c4008883104e05c47e4831103aa03e451881d5121a244428e856d0ab64fd4247909b0912289430f83dd1d9a471ca08819101a24e2486284c12091426e20f82850d5e5054320844d088e02dc8c4821f05fd0e6e6a282ab06a20e6c84d8a4a87370d4441e839aa7e70d4484dd40329090e6e6a282ab06de0d444c082850736207c2c9855513ee28241ae83211cc607541ae83510736207c455891f027a0bfc17b86dd06661df43bf86410a62093c04c909a923f07541ae88ab0fba439c83d81790dba1e0404c88330c820ccc1274593828a247a264ceb910a6210c284886f0b26132296ec14514111f5e6a282ab0fad3f061b989e102d23f045215125a16a557494147d78fae29243eb8a510aaa290c8dd897e8faf0e340db91250fae0c841a8883d25b91f5e26181510fae408296ec38d036e0d446b58d5f24ab0c4c50490c186ba27da7c4c3510aaa1bac7c4920086830de427184e1030e0d04a49508985020ddc96e944d0735132e86084ca9f7305147cec34d27e535161558d4514a2292439182ab24aa3e747dc89e09f3b4c240d386910d0627d4140828b1a99351692a8555211242d46a24f958eb20d4496e4d458eb20d44a3d83731f4e3e547ce88b311761b7418888ab104e32941cd864104fa514ca9f89dd1406069c1ae81d510664e2c6a25089855642241a882ab29060a0452550898a3a42244f15255855649541a88a5114863ae44288faf06e61c8c3d0867314914fce18994d0a7c3292c9348a50a507276c4f1928313c14f4668f8d230d46340241ec67306ee1d6441e50219412281c50083732041495692a9124a76f0d744fa512586de29248928a3ea4ab4edc9e89254a76f4edc9e8d52d1d714ede52292dd8ce60ddc41e525594861d6452251258a124734525511f86c24952782d34b1c8d39ae2b18ebf07aa111a4d8c85d104e554a4b1c61d27c1117e284835108bd247e37590e686d30da468e47eb806a3c123f4c66925b919f61a883648cb3151c1b4876308ea4edc33086590a6e19f47e18963291d1be608c82508a8f)))) (q (q (ReplayFast.packedGroup 6 0x49a4a778a02880705e44ee89ed0aa21dbc2b885db0de60a041b7919b080611622edc9ed0aa20a041b7919b09aa116628789d482f3290c0bc89da86e70dcc2a88007071a06c422c85310b722944524866523ea1a8ca2289f48b730d447c290c11ad514c64f0838d03620d446b5835d139d11660038373013a09ec38383971492199c77d8851124e0c84a838a24872f1c1c1a892690cce3d9477d831110a251f4a83850f144109ee4f0870706420d442a8950713ba09ec4ea437381f20bc6521817991e628fa07cc00713b502f61668ac329de2c1a04ec0d32a0102461a890e6800f034c04880070f1a533c8fe8769147a3afc7af8a36800f034c1788091013a001c05e91fd01f229243268f5e81f347f40b88eff0e0e4da4524837712fe24341b28edb0ce622dc45d87d31002220c4138fc90622075407c8a3109761474444946f08e502f68fe80bc828352ac76140bda7e6001a04ed1fd1476001c7ca8a36800f4ce41b994cf11f62944326800723fa292a003c557299e282448a8913122e15649b484bb02e214742b982851d92289c2448397103a207c04e88370fba22ac20e813d027e050479c86dd0de61df43bf87d70c8a190c29887570eb6176c0bf84731e2a026c5198007017a441a04ed369122a155c7648a27091212ec2ac88890dde282448989170a3a207440f88370fba22ac873841d02f241ec0be87810dba16e4370809d013605ac3218f392662005409985050f2e0f641f38a3308b2176c05e87b691f71c1c2ac9369097605c4a67851d0ae6294448a88890dde242c18888fa9217533c1a889f706ba0c8472648fb8ea251bc30693010fad0dcea6789808123034c048878d2a01024617880d30122254c47d81710ae6242c4bf8373121a244449543738c9a0dcc3918551140e09fc7ce94792336243c09e87570a1e2542495c1710ae61b4439487250fad242e178809101a6254c2a888fb0a320d44a42892b28f61b7413f940312de242c4b64953934225e46a28a4291f70b344bb8add1689223e7d38a3a82f71a148bd409181a605ec3c68090910b1bfc8c1409181220d44a678a508faf12ec444855f0a5f3b74a6a409181a60bc429780908aab1284442452f82f614bc1c681b7299e05c498d888f122a155494d94ab0fae12847a6942b1109223e98d94cf0a3205c48748501122a155494d87d70c321284a8546ef8e523fe476e91028a5f533c522409181a60bc40bd80910ddd107625d852f083a42b42a44797a0ce1dcc76e8ff9111d1bbe1c681b71ad626045228a4b0aa2495483b4091871a18ec0db83891d7a058c0b8876f10921c9c7f3931b1112157c3cb8953012105eea67817a85e33b9417880d32a021e3447d845306a21bbc2a8864d0e0e146419086d10516242c0ea872914924d648c6861f090a289247dc8fb0dde0dcc39185511362281c82e881d104a3ebc7ec8e830af628c42878497144926c61b985511fea24aca3d91cd06221b742878f5f13f6280c96d8f3691f71bbc1bb87070a3223ec18887070a321b444d88f5f1492242c4fa49b186ee1d647d391cd1f5e143c7ef89b112164b6c4f449b19faa288247dc7230aa20e647fa88fb103a209409e8faf1fb23f8474187a10afa14dc518866f08ee033c23846ef8dde26861a88a428ddf268452186ef1fe9268628c87071ebe28fc48589ee81930d7c4d040638192018a4d0c70702e212ec2b987690ac24ad478d8ec69217186c190890b0ea124261348de290d311bc00842f19dca0bc23c6c57302e21e32178c0d305e2533c0bd81710ae6155498d88691e9a291448a929b0fad21a698d88890a32487494d8a450fae13541e3839b0de63b7420147d78aa2289c5198a0913624ab22aad31b02e215cc48a87070abe222428c84bb0c360c84a3787510a9210847fc44cd8aa215ec2878a268807157c444931b0a3212ec7a683c7073648742d78f2d220509ee140850f04f50e6e251923c85e3034c0b894cf02f612ec2af82f10d2229145258a33050211fc33a95631b110bc62b980cf09263c842ef85ef1b010aae1668b4482f70b345a340d393421dd475d82f10736034c3eb8ad106c9034e069839b1409037609e817881a7034c1c682ab01c2060c0d68ebb06f205a4178839b160a471c526944b148e551c1428a2f0806288c28584891fba21a477e867323b621f40bb86b107e605ea069c39b05560374178867d01c22684a2584ad0ed20d2c75d8373120e24244ef8a4703aa05c43398edb116622dc45d88430fa6200444188271f920c4407c8a2f099a04f417b82a5083e11cc335848f266a13dc05b80af01a611ba266c2f10aaa157420f85230cd6123c36e8447078213324d0cfa501bb26843ba82ab01c23aec178839b1ebe2b4406e49a185563aec1cd8d4514990aae75d839b05562ac47dc89a095630e6c1558ebb05e22ac41bc8a051f121f5c4f98a4d15a3512c5234ab187362b44261815105e20e34558839b13bd2ac675b8ab095a3051450242ab87362b444be82f10cfa0d44155944b1f190aae1558ebb073619943398a4685570bc433e835105e20e6c155944b14990aae17882ab1d760e6c14589df148e069c98482810ce61a446a64ad195a23aec1cd8169200a291c17884c315d62c161bc81690eb23f3a575ca4d06be42a2568cebb05e20e6c2aa8ad113be25f41bb81a72612) (ReplayFast.packedGroup 6 0xe340d688968937001c4be849b111a05fa24dc00712fa001c0bf838d213a291c1c6800702fe18444ef94ef213a194c1a5849b0cce1fb445d8edb149d126e28a87631eda433c818849b021a4b0475b93ce8ca7199c77d881d264a181a308c17f071a4274308430f861e415412f86648c23194c00386070c2248e4a6f4653800e277a308c0071499181e0038a468bb74414310414b8296196a2dcc515147114c625385590976107c23993c702e64284a138f2681bb155c3ee88ab01ba3dca212c67b21e10bae33f821d08490ba6932928f04950b9e0b8876f071221244a1904e85bf143c9f742db84ae378a0bfc00702fe0b6c52089df149e3e1452682df29de281216fc0d3000e4d0c10c42db85ce001c16f817f149e0b6c502834d13e60d841bb838d0e463adc192905d1c86355440e8195036e3ebc65782930f42099470042db81a6001c10c856105b50b9e003817f149e0ddc5208551071a29341a887591f2e3e7c36e831113e63adc0ea835d05fe398c8bc813d123e22ca16dc70d0cbe46020bfc2db05be0e3417581b108ea0b9c174829902fd0b9e069800704320d2c1a68351149a4d0c17342eb85be0e341b782eb05af06dc3b7838902e2438c26b901f05ae369434281631a724d841298d3c85d70b7c1b7838d0f5e0baa1cbc35114990bae003838d0ede0e240b88da513e60b6475b83251c9d0b661c4876f02e221244aa835d23d6391c10d821d054a0a9c92882d882ff05fc174c00713be0e5c4be42e7927a4a320bfc551000e277c0b486670fca3bec3ee885102fe15ec2be850f013211dc7768a2285b3212416c86131bf50b5e1c487af1a8d04b67018e0705d60b9c16b82e91c26363c6fe8cff025a202ca5c4459969e2b1c85a8b4c85bf0b7c00382db0aa211644ef8a47140a05a4498445985b60b7c069800708b6277c5239269149a1c34a7589f285bf001c1c682df036e116475b913c88b314c416d800701a6116c9a184588a630e3490d82df85b60b7c2988551000e293c523945b140914c61c6800705be0c9475b838923a513360858dc704b6381216fc0d3000e116c9a182de88b3001c5278a4d148e0a049d542df800e0b7c5278a4d1f2a291a16fc76f076a453c6c98fc50e5a032c067810b020a3b84a7c8d9d05ae0b7c70842db800e2902118c76f071205c42b984bb0ac21c348c0835f0a92391ca7c863d044e08c47018c4905b633fa1a0c6ff068105e639381790de63f0ca6640bd9e4e1f5a04ec8972162433a010c07d1141001e010851d000e0e342ad8a39035a161a010c021017a221404e43418a32181c2b0900d0cbe1da4831427b8566354a05ec0070042034c13d80bd099a14c43b4845909b204f437f93c90682505c56a4341a62a05a41a0445988b2154426c813d0dfe15849e48f5706961e543358ad88a6314c426c813d1f3a1bfca0b8aa28a63116437f94171559133622c84d9027a133422c85db06e2136409e86ff0a620d34a0b8ad28a6305a47ab85271f9d13365578f9d1591116695a83bb09b21bfc2b085190e4e3d748be876329364bec3a587910c5a3de419386db243a16ba05ec0bd04f7116413d84cd06421464a61853110f6240432945318642245432944cd86421464a6188db0ca51166393876304f613647a882e9206109ee166827b148a0bc64ed82ab90f628fa13dc763146a136481882e91ea503e639394cd0556432a010c0d3000e008407c827b2a020bc422c855102d21c5ca8a84cd06da216482e88e688b311644bc44cd8a3215c439394cd28d22484155445991ea4f7a178d50104f60e340d9896b0dc214642b88727299a51a449081790d0a1bcc06d8fc3190e030c49642ab82f254ca13dc64d04f60aac17883978aa205a433387e50fba05fc77d88512992520a178d4ef12dd0aae910827b93b625ac2a889dd2aaa274207cc00701a603e413d83510556552c0b4837902be061c77d87ed10a222ec4478707134215442bd850f09aa2892155c27b06a20aac52887070a320d449798727124205e4486894e85570d44155427b84f61e6417895010e0e0cf426a84cc867b1e6422c42f184f6276438389d90f32276c26a868084f709eca8082f10aa20cf47ab42f1948a1c1c28c92f30e4e24840bc88f9129d09ee4ec89e30e4e1b4207cc0070042034c07c853104f60d44521855112fe51fc524427b871a06cc298827b276e35aa07cc0070042034c07c82f106a2290c2a8897f1f7e2922178c27b02d2057c77f87e284f70bc41c681b30b7254041cb82f081f3001c01080d32a0203e4308835104f6264c4788aca8c2309ec56645dba9de2c3a0bcc5190e0618443a54021800e176c04e802102f11d6e2549322804300843708717a4421c5c7c294ef140d1c5ea778a088dc3278c4f0947b13a1176e04e800702f200842ed86e1099a4b6c36844cd899a29449778a24899b3e1484784cc8dc3008436892db0d03275428792828bb7001c04e81790042276c22cca4307cf05a47fb8a4480430e34a6686810d0a255439385710a3212ec0d894690de61c0c7e18017003a008406f81650a0a1c5c1f34403867e48941a24373a16a2c3a0bcc373000e05e4201855108b205a4370864d0bb62922370cf8527c111664f089ed13ba20f44f14403a442276a0bcc00706e602740bc840308b229240b485510c9a176e1ba93f888b3)) (q (ReplayFast.packedGroup 6 0xb5c1b0805d071a060c0d880d3148a28fc32c8a01069a107216bc0d300ba0e340c181b1280a05a452186d110a2052477d906d12fd061e16b81870da2215442680d30a2251549e241df8222046410786c721be01840ef8694861301740698007071a0c5c192830907121ebc72783911c990c26aa98a0885af061c02e8a45147e276c02e836f000e0e343b18361076a364c88f87af02e20b9c1c4834305ae03fc77c924683b70a4c05a942083270c5c1cc418780ba0e340c383510c9a29444f08a490ede05c41c487af1b4a0dbc16c82d6830f04b40ed8193030e27746c9914f1f8a47ac067872d043a1a3a0c3c05d01a60c240c389da86130a4c3b781710712369416c419380ba034c52281878f3a064c42e412d83b601740698007071a0c5c192812d02e2061c184836d061e1dbc6d284cd1b250c3e5048a5125d22912184c05d0732393c41283891fb21b4452241db80ba0e340db940d00ba0e340db80d3000e061e1c68317227904b64ed89e125d2274202ec187061e061c0ed80d300ba001c0c3812d043214341b084ad06123fca256c0d300ba001c0c3812d0432143445484ad141112c668a909a895b3f4c184c6dd2326034a0edc67d103d061e06983170612076c0c34309830e0c244ee812d030e0c24256437588f60e5a184c375034e4c2418480d327661e64348812d1152280c516835f0cf6359c9cc867c872f18044504375825a0c2402e80070432034c286877506ca505ca01837706e90c2609682a58eea512c1b2418781a60c240c389dd025a001c02e845b0a1a22a44e88ff306de1b7414082a4830f061c0d3812d21e6034c09681870612069c984855d1dd6400427a90e901760e5c5138a330502180433a94508613061c0968309095b512445489d0873f0d8498592870ca90e5e4ee8a1d1495061e09681870eea0d920c3c187025a512ca0143758dba0a9639083171ddd061e1b7812d119e061c3ba836501a60c5c1ce8821109a04b41af80d30a1a1da49e286dd0a45061e45480d3000e0e3418b93451412357c7278389035904b6096830f030e0a94a2c89e0854b061c09682a501a64ecc52442a5854a19f40c3897f00ba001c10c80d304fe04b41bb850d0e3e0c5c1ce87a31de228c440e85f909323ebca7a828d0cde540a152c18712fe2784069812d0e3e0ddc13f8d49121e207461581711f5e1d5c51894f50cde156c9ff4187825a0d44069805d000e31c410c412d873e04b40b482a501a60dd40af81871df6207448894d3149212c446782a514a20dd40b4815f030e3bec40e87e7109a034c286890d205e1c8418b84ad072e4f1433e873d04fa0a7c36e876d0bf2183c365412d825a0a944bf439f854a04b4528897f0a422782152c351073d04b613f84ad119e236c46a89e101c2536477f94d902e21dbc1c48849025a0d2ca7c8e47054a29223ffc48329b50a9614f867d0436085c069850d0c9a0a9418b872112220dbc7e4907d103a20840ac87ff109a43ec39e901d017617e45128279209219d4518412d8712536407080d311520e3418b8a0706de04b4a90829c91ab2354467439f919e034c371850d073d236e4678a5111ab034c28686e30e420c5c1b79522919f001c02e8218915322a43ba80d300ba001c10c8145069a0c6415681512862342c1b083649153034c02e8007043205143748319055a05441c68599064a343a450c6710d6221f441b8faf1151227e14284ac911f485c1a2405d8b020172446c29912c522162d892fe90cf03fc8ca48598106233a427d51b01a5207e99f80d2901740fc06948018ede36723f1c02b21c11ede3b893008f2b03f446a4791820a259a38bc02d12c11c362db85908dc3370c06946db8a5629b2368c79d01a5001e39880068d03043c8294667863a4692329c6ff2761184618e894c8c0f1d8c85c45b9811e4262298c377289d12b6aa880d289371774427405d80ba225a072cbc917ba03a4072441d8e620e3419283171aa90c3e069831706f20c3a1e8c51314490176a9b805c879b32e412e8e0e873f4f1444f8193904e40ba0bfc72b128101760bf805d0325076e9a780d28327064c524819301a63b24867847714a2420c512419381a60d440c993a51495064e1a880d30a2a1c2476490cf08ee0c5c14285590a2a0e7c410873f1436219c513417f871a01742dc81ad12fe25ec0698ec90a2a1c241a88171219e11dc2ac856d12ea26044b986710e3e1d6489d83db22ba10744594091a186076a02ec38d012206b40bf838902e21dbc2ac84bb00ba419c0a0417f871a02440698731035a0e243b781710ada156425d854920ce10840a0933123421a3c7e24091834e034c18b8091149228a44f040918326034c18b876f27b6277446d853113ae556c40f882102fe27547a684d5027a1b74048417f8ab2145423d873e81a705fc069800704310e5e0af8ffb0ccd0c1e38783cd266d05fe183849b02fe1dd407088fe860f001c1cb8007149a001c0bf849b01c2184418381710ca6181ca0d83d1120e4a6a1e8c49b000e28bc6398a4e860f05c42ac851509760e347e5876f071212b48338da50282017475b832524ea391c6ce836b0446380c6de83071bf101762b68559097605c43b785490842108c1c4884923e214540a5902d004a43ec02e8ee724da1c3c1e846538936001c1429485149d184624d817f01c2) (q (ReplayFast.packedGroup 6 0x5a484985650fb50ffe29084d9027a001c59c816909d6449c3ed907a85af0e440038af701ba05a459a82d701ba0e440038b3516722bdc18a800702d213ac89389350a4e1f6c83d9091027a0ffc2898f4d163914860038b37216a2ce21c8c581072113ae1bf8fce87a305a41e8909287ff449c7ac439181ba0e441ff43d1a24e1f6a1c8c3d1072112b685a89f487a342d4332954f23fa1a0c5244391895a0e445038a0507a214ac371838106990f465028a0702d25444983896e872312b40b4839107a214aa1c8c4eb07210f463918169216a29340af837f062a3e8c89389351d8a21343ed852702fa424409e90bb1e9a0f421ffca0901ba1484256851d13ee14c41ff89808a63553c51980c101c2060c1ac94728a43148406e42dd8e420b72290c4ad149e05a4390815f062a0b7429585152a6e292c290870914651486a8889810a2a156424191bf0fce433c39f849f144d12b600384ad15fa42d457f44ad895a14842988324895b14842568531a3fa14c2256c521000e12b485a8b4106fe0c547274531800e42d443d8b3c8a43001c50c44eb8dd6424c3f08368899b1f4433891bf129613ac41d88b7227d13261bf8308895b060c1c544958ce619ec592446d883e5222229c2831205107676e888e87570eac6b543ff835640021d1c6730cf62c0a1b3c3611f550c3e0038a11140227bc1b383a285af416c59540dd81ba0b5c4ed89ef148a001c508836714020d441c1876906ce05c41a185610e7628fc18790071d6613d495e9272861f06949be94f285af1dd41b282d70a3a0c3c1b3950513a20e8ea438350861f001c4e98007143227e487f855d0ada512c3b481710f1a284c0a893130ce62da216bc77505ae0d92036c6010a26122438f94dd00da0f6c1cb90ab01d20ffa16bc00705ae274c1b389e30aba512c98589dd0ce639f43488f3b092a3ba473a42d785ae0d9c18742d7800e28644fc855d0ada512c3b4817106c2284c33983a302a24c4c5b18d1305ae15221d1c36102e21da4a2580070ada518450c8a130ce627e450a8325062a392416bc41f0d21037606e89ef01ba27d416b800713ce27dc4e789e503523e84aa184c90a550b5e4fa89f313ee0b5c4f24391a0b629321b4c5571eb503761b480dd06b229149c689da86d303740038a1086a3463c295434d8aae411a16ec3152415037616e80dd06b20d344ef89e113c6155c391837d1ad643ac73181ab29da22cc1d1896b11560a0c7ad854d13b90d361ac830e81bb0b7400389d3000e285c50a89f914321c8c1be90eb116622dc2c9883b141e0374772897081bb1d6406e80990ab2155c45587810c823d6c36e800723b2267c2128a0c85bb0b741ac830f13c2278c16b89d0861f06a46b543098aae1b947c942dd800e285c4fc8a1905af155c372837d1f2508c63508db483bf076423641939cfa46bc65c41879e1a5312097d27d263904b66ff82bd1b21034e289929680d700ac03593030fc502c61b086611d8d017600880cf19fa255a003c007025a034c1c6805d0362052405889ce800f061c1bb80d30e3e02c402e800713de238c46f8aa9190a144436886e127a64f1440585b310a2203c7d794f5221a19dc33c825f0ebe04ba0c3c0b100ba27bc368885d104e034c0c394d313e1061e05889f700ba27bc1c486d110ba209c47288e101a640bc1a584530c0e0c22096c0b112da213c058805d13dd02c609680b12766034a058c0b100ba0e340d8812d0f320ddca0740b1830e02c4368885d104e215442688511f5e034c288812d06ee4424370819301a604b436888511f5e53d4337910910aa2134288871f1d06077c069812d0da221447d7910d0eae0da20efca4914620a4c18b849d214e1cf20c9c37729ea19bc38f8a03062e281c3308e8323a20c3c4fe41878162061c427897a830f034c09683772212077c37081870da221447d7910d0eae217441381930696001c330906904320c5c06986d110a23ebc1bb94f50cf244343af87610dc22154426880f0a221c7c405873904fe097c37388c1117a04ba0efc53112fd061e298896e8163017451f805d030e0a4c47e88f902e2034c0968007062e3fd4521876906c21984118906922920b5c0ea9241248e086c10e80b1205a077c0cd80cb01fa384416e911e83bf0c5c1bb871f0f3204641a6866f0f4222d4426873d23a217e429b81de869b23f447c86c70bf2182482293d714564604187c53726ed0b5e1bb871f103a20847d7884d29ea3a0c39e866f254628aa118c05d01a60c5c1bb8007071a280416b8325069a4174700841d103a06547d78caf04ca53d20c3c12d00ba05c4069871f12f20c5c3d190af1456290c1b0864e825b061c187812d072205a4069805d071a08c40d89491095a1b444288efb06a112b602e889f12f10e4602e823101a6208c4ed423186c20e240b8876f1b4a0e44723829f01a60174003838d062e1c8414094d306de08c440e88212292203c426873d061617e40ac901f21f607540db810b23c50e46069831705ae44a436842d7800e0e3419280d3062e0174500836f23a904b602e838d030e1a5c16b830f025a0d741c881b11f8e27821c8c3b51b26453c7e291eb2ac206da096c2d70c9a04b2187c05d148a1b4442e882701a6534c0c3c18700ba0e340c181b101a60c3c368885102923bec0b4818306a341b4aab430f830e) (ReplayFast.packedGroup 6 0x97465c810922a1163600083930b1a39f470793670dcf32e40f3932a8b1b0e4c3d18000872700d421a8e67117a0e4c73e8035087a316c21a8e67006200047078f29014e32e404293671bc50e4e01a843d18b610d473380310002383c3d787f70f9a3ca40538cb9010a1cf201ac0011c1e39ec01a858d1cea1a9c1c98e6f0d9a1b9c62d80f303ce372c12e8cb9130e04146b546e79c1e00d400086e70f9e39f21c9ce0f006a00043e78e7d03ce0e4c6e547cf800200d43d1c8c11c1d1b9e0f38dcb04a6378c302c22b1e95163601a83738402000201ace0f1b4e00d4737858d1cea0dcc62d849b81e600bc44c870c86e7383c2c680350d9a39ec73786a90002126c6e5825d197203f44c3827f04b608341b98a708937369c2c680351cf6000402a90df0002383c73a8e6f0d5216f473e94bb0936177443a83e907de218c4358e6703e223443018e4d006638c484a8d168b1b383c2208dcb119e383c000845588aa0824726445584b604567318333060638e201ace7b1c1e369c01a8c5b04a200bc08a8dcb088239d4353870d258e1fdc31186290f9a39f46f180a701023c0a08ac02f1c1e16f400088d10fee1fe43e687bb04a60452220c1f50001045679494bd0dce378a01ace7b1c1e369c2de8001006e10dc08a8e67006a110473a86a711a2234c3fc83e90f7622143248e7d0c52378c9b38cb904ba372c02a807e8883369c01a8e7b1c1e16f40fa8dcb11a21fe43dd94bd1cfa0e4e4679367113d025601380831c96458c050406784be39f4888889e8003019c04a8bfd1c1e0e4c73780f50882316c01380a90f961f0422a8e7507ea000222ac0951c1e208403380951c1e2ff41c9844108aa08b4888860488ab383c73e860f1cfa383c5fe8e6f01ea08b4a408cb9024e177c22a899688832ff41c98e6f0886090c73383f108821054530444183d2372c12f88d51cf90e4e21a843d1cce316c01680ef01521f2c78381bf1cea07a46e5825f1cfa1e8c4104067812a2ff47078e7b0882316c01380ef01521f2c3e7886b1e0e1f043dd87d11bc60e4c73786a90b1a019c73a85b125d5019e62d802701de02a43e587c103d2372c02780668fa318a43e88e750d4e42921c9c3931cfa2e6c5cf87a31cea06fc7338429086620ac6e5882d84b62282415d03d143e32e23d1c6bb0bca19e4302ccb903d24caa1c9c25f110a0e4a228c451197116eea5681bf1056213a220ce7b1c1e110473786a90b76299436486cd012a236c70745bb9c1e2ff42208e6f01ea39ec3548095016a08ac4c38de30f461b32220ce7b012a2ff470784371cce16ec41684411cea1a9ca568605037d11067078e7b088239f446dc1e91b9623567a588cf84a6378a416c4371cce16ec04a8bfd1c1e08ac6f18629119e39d4353882d037d233e04a822b1bc61e8e70787d10129110621b8e670b7652f443a8f0704be06fc1c9cdcb032707a473a409597fa383c6d3802b0726110462d87a301de399c054843f085e173c3e588630e1a4b2c9698e750b8239fc46a88cf1cfa25740c98b9b2222025499648cf84b2233c6f148d5855a10bc21f83bb1c1e11046d39391048e19ac4678e7d0bca1fa436a8e39056e0ac47a187471c99233e5cd8b9f04c622867b48e628883369c21e84431cde399c1f888d287272ff47078da7005639ec46887f70f9a0e4c8a08c5a8727383c73d8da70b7a2ff401588d10ff21eeca5e8e7d0fee20bc5cd8b9f119e39bc35480f50e2e192443c8e670c5211042188de31e963da405a8e630726261c12d88a10d99233e7078e7b1b4e16f45fe802b11a21fe43dd94bd1cfa233c46a8cb904ae3d2c6f148d59c1e44446bf888f911e378a467ce0f1cf6369c2de802b11a21fe43dd94bd1cfa1fdc41784371cce06fc73a85e5119e1f0c1248679197203a497c48cf8d2e1aec32486231cf923060f38660917b1f2c43187ae8e7b378c39e8d6a915300ac04f87e2914307cc6e5410b821635aa44fc25d197114de29b8e0e911f094c6e5484f8d324b8a413c25303ce372a411d0370bf64a72410c7d11bc5207e1109110901700c478483c28fc3221473e47d184a607a46e547af8372369a3d1cc5b004e383c0778da70b860604054479987de16d496647818b6239da341c08501061a0c6f1476181fe35aa3afc2651cf91cfe0908d6a8e7b1e441318e628327064c6f146e79cfa4d9c65c46e184d232e2368c271197119360fc81fb0c991a0e9648cb88cfb1c8c8e1467988ce3b8233bcf9b1ad519960ca8d6a8cc3097c6e5465984ea39f232ac0c314d51936a568e748c630a0c14089848b6719cc2d9460f84b2378a303d41f139116ce54e86751509064e129825704b2064a2c9c673139914de12c8e7c8a6305a426645218aae4de2275c03722cd13262af927087ff1344318436786ce2aba1c8d4ed1ad50cf61be8e14861f124c20f943f20cd0c26375921114990b5e4e8920113c10aae1bd83d081bb03741c882ab148a0c3c19e42ab85ae0e4406e82ab15d22b9c569837f062a0c244fa835b07a30dcc72642ab85ae0aac295839101ba0ffc58583d1169d0ffe3909395161e0dfc8da83670fda47e445d90db16110dce9b88e6286cf0dcc58642ab85ae0e4406e8a4506ce15843b4873b05550d9e5208a010992290a16bc39101ba001c4f382d707fe14840038b39000e0d9c5998b2b15ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39bc35d87ae8877372c0dd8001000e39ec5cc8b9d03f6081c6d38bfd009e040462d929d13ce1fdc146828b049e1f0c21d8441197214cc73787af101739f413987d19cc6189e8b68d6a8a6703c476c8485134d110694e87f70f9a00ac3e7443ba53a1fbc015800712921afc59d87a30aa21444078809b0af202843d988510c4e18940b585328203372c22086970fa2040421d8de3044a0a7221dcdcb08761f463e88cb8888302646e5827d0002001c4058cb90202208435f87a30aa211048f3948b0902504459248218002001c14689e69017372c3e8c4410cb11d760fe85b887ef022c115875c874b0e941c183850f4a19344d78987112a263423b83f71b711f3e04192fc8f8b1d8c68e47af8bca19e23d2cc2f01c631f23d1c987000e26a23ccc25b04ba398c65c838312b51e5633c889e8f27097c73e478180a6222a39ec6e70f25193631e86911e8e444432647178a7221c2373c53922ad1b8600389c68d8714ec8c546bf9666001c5484677836e35aa336c4311e5d198631a868c8c9b17bc2374061883e0182324cf4529f918c602d91e88c0717ec6ca82b319dd17ee15882c91a0917862f085b70c0617ec2c8460f8c72457a01ac631006916ae91b8f0a89d71bcc7a7427f92361d320cbc5732a3d035681681a2815313ac10a40a5a11213c43844003814a000c05440b9804e01a2050c5bd258a16aa049c0ff076d020607080d4806b261c13f8a70805b03a443c4001800200d404081fb1cea07e45fe802d18b61a0c01381e31b96013c04984351cde03c41fa80a122c601a2049c001017200d4040823703f21ae42e8862d0cda07ec73a81e31b9600b462d8683173e2e6c2b181751bc609f473394ad0b6a4b3413380e107220a72016c1f917fa110c0fd8e671cea078c326802d037e54ac6e540819b4e00d4000809317fa065c73780811bc6183c62d802f09361f2c4318eaf0b6e081c73a460f83da372c370823d0f29020601a80b900022e6c5cf82272592487c78781751972316c0408563087e039c4ae8e670f3239d20cbc035017200045cd8b9f086a10f421c8e6718b605d46f1849b249606e20bac62d0d72089c0ba87690ede34543364093800201940cb8dcb0126378c04ac269087632e2049c035017200045cd8b9f038a089c964921f1e1e18f465c8c5b003e024c04a85c50bca450c4ae419780ca02e401a80010be2402420f819700c207820cbc001006a02e421e8feb18b632e40f78094806b183c0008677000202e473d80351cea073462d85b1004e19246e581971cde1a94078953c832f00d473a86491b96000405c8e7b039a316c5cd8b9f032e32e404180e30f02399c214843304d209c44508de2832f000405c86bf1cf600d473a81cd18b6009c3078b9b173e1a04a7d881f1bc63cac3e58f07037e099c7338e63085210cc0cb87a50a91192600081e30c1f369c00080b91cf600d473a81cd18b600bc94e87f70f9a126c05380a91bc6020c65c85a91cde03c45fe8d6b03da3e6c6e582031cc60c1472645a98d7e1a0433c94fb0bda453a0e6c1cd1b4e08d402081e31b960e4c6f182691e8232e20e6c3931bc618a42cb8bfd03da372c2f083931bc618a42d88269197201448f484671cde1a94324887510c621ac0e68603062a080c72645978b621f8c3fb87f9105e1eec0df86491cce1a9421b8e6e806b000401a81fb1b4d00d600080b9006a372c2208c5b0bca1af473d802f253a1fdc3e6849b0152029c6f180831dc232e423392371cde112c07892af17f911061c98de30dc20e4c6f1843b9ad63e6c1338e62872718e41c940b9800239f422080b91b960dce13a8cb92592518a0c0c5dd17fa10f42218e6f1cce52b434f85b520b206fa05cc00103c602e204ace7517fa038c04a83f5295a10d473740b99b4e11041b98e750b6e02e46f1818118b60ec624d924b0b21060621e84430cc239ba05ccda706e602e42208da71cea16dc90f8f0f18b602040178181014d02e62208001047a089c62d8de309361f2c431946303de1c3473a4029973e2e6c1d88101011602e401443b180863d02014ce6f1cf6399c38b83f1106244d43e280291a2d02e679a85a90b4e167c2cb863d0202071404586c308760a747b4852f076202e400492988b772ff42dd8e66888339ec00083731cea1104307867783f22ff2307c4411cfa221443a8f0710d62e6c5cf81bf1cce183c6e58e371cde518c139842908662282307c1e30001110673e888510ea218c0008da70fc62ff42208de303da507224dc02f1e551106442887510c6369c3f18bfd000211046e5929d04ea316c65c82250f2911066d387e317fa07b40004393844a47da1b9ce7d06e600d46e54373800209d41398cb90cee398a01ac1ef0003383c1c98373006a0004220822d22221b9a220c8271bc50e4e6d38e0f088239d41c98e6f093600d2220cda71c1e00040fa8dcb119e0dcc1c98e6f006a0004707921f18b600bc07980a90f96218c2208cb903ea4caa220c1c517362e7c0288f3b0ede06e473383bb007a3c9c78d43739c1e39f430783931cfa11041b986cb006a39bc70786a3045a2992220c3931cde00d47078da7088239d424dc49b18b6110c330ce6d1ccd11067078e7d088219822c6c27519710e4e01a8393000200ec21e8c5b086a399c70782011cea16d42c68de3010a202c1f481e71b96) (ReplayFast.packedGroup 6 0x1eac1b683d08637383c01482db8f2618b4233915e84e3372c65c932f05120b6c18d827104d2398c6f183850c990c6e32c8cb885b732e46e586591b964cbc65c8b9f173600a4151c43902ea2422150c22d290109ce3168816822b0454491426d9676001c54c41bfa58606fa0e6c0fd2965064e2b88f6882b716dc0158878827f1464379874a822b001c4a24101877a0efc434409ba3de48c2016c5cd1ab900a601480011cf6001c080802d03c6383c0f481e71cea2ff4353809b0c0a316c0778287100a1f2481e8cb9004e383c077949e813739ec016802903d239d42d8810103c6383c35381e717fa079400080071cfa04541db83af04ca32e404d80e1021a0a1c737880707ea21ac4274115805a00a40f48e751cfa39ec08081e30d8a383c35381e51c9a00040038b33022a32e41318e63066638e409f81d515f20acc46e8665157504fe000800713cd045673e81e301ff0994707402d820200a408a813f01fe17c40168f4705460e143b78f7f24920ebc91186fd002a452c9a582b6805b00b46d340ff827e04547078101005239f40ad921904c609947318cb90666016c07f83b727420c8c18e86fd19f607848d08ffc82b7045401481011c1e39f41328450827f369c08a8101005204fc2f8802d1e8e40f46c9922c805b39ec70785bd0002001c34b903d197241c4016413f822a00040038e0f13ce09440148e7d04c609947318cb901fe35aa016cbfd005600b208acda71cf6040409f839318b600a40f6811517f904fe01481ef1cea39ec73e86230d3204fa080ce7b005204040ad81cd1c1e1a9c0c941cd82b6078c014415b820239ec014815b1c1e1a9c73a816b1e4a32e20adcda7020239ec01481ef03da39d45fe86991cfa073462d81158882056a080cde30002001c014811504da078c0f381e51c1e2ff41db83af02d632e407f8c5b010a03bc0138287260a201207fc0ff020109b673d8de30c5200a46d3813f1c1e096473e816b02b740f465c413f83da02845fe413184da53b208acde30002001c014811503c607a40f38e0f17fa279c0b5824d197214dc6bf86cd1cde03d43b089a8822b39ec6f186290002001c0148da713ce093c12481ef03da39d42cb8bfc82071b4c9ad410180b606549cb409b832a0f3a049c7a517c1019e4d6867b136900a673d8dcb00ce00a4707809b0126316c0818e750b621a9c12e8cb902021d740ad41039cf6383c62d8001000e097465c8101040207fc5fe83af04be03bc73e85e50c720e147a386950d2e187435d82871cde16ac4038e671e0e0fc49b141019c1e094409840939c1e372c049825d197204fc7078dcb0f32083a049ce0f1cf6024c34b869d0d5239f473785e50cf20f32049ce0f04ba32e40498da70f5e2ff410485b881270fdc0ff8092813700a44478e0e8053019c6e58e7b04fa00a473a80951bc6026c34c86a51cfa39bc2d48cb904e20e4204dc289052a026c62d85b1052e09f40808da703f2040c40f8e7d04e60e42081cc5b17fa009c65c827504e239f41d28e6282034a744118ae513321fe41f484870f7639bc6b58885096653b473e84670da1026e2d88f4b081639f402180370b7502566e5827d04ce0e42014c0670512372c73d81fb040e08146d38bfd1c9a02546f1802918b6110465c91111cfa09cc08a4029809e3d2c73e80290b19019e00080071b9639ec04d8e750b62040470786a700ce316c12e89e719720944126815b0206284a0adcb9f17362ff40778027112a0fa4a5683f51e1639bc2af84291059019e03381011c1e372c12e8cb901fa19da081c6cd26ce1b12033c09b0202383c6e5820f104208ac03341019cf6026c73a8dcb0002001c0808c5b020607e41018da71c9a279c146824f02b61a643528e7d1cde4d9c65c82710229056e94e87f90f7616c42f086bf0e664b1c32586251eed040e0808c5b1b96026c73a8e7b17fa040c0ad86970d321a9473e8e6f0542378c1348cb90d0253e4a7d42a19cea39ec3528e6f0d2e088439f829c82b72ff4000800702b6378c11089e682b7000400389e704d20a341458cb90f46099c0788e630c4e39ba081c10118b6026c73a8001000e372c73d8da7253a279c3fc824f0f76206c2208e37197239bc2d487e0813700040038dcb1cf610ec30d860d0136383c0ad869d0d5239f4737810313ce1e5412641039cf6026c707815b0d5239bc34e8e7d0876187c30d88270c0a05ac65c8103240905ae16d8e0e82b7026c7078001000e372c22a8c5b13ce09441008bfd009e442a09fc22b026344443c9409b8876187c306861b0e62372c0dd8001000e39ec0fd8207040a04046d38bfd1c9a316c94e802f009e279c3f787f50fee0a2c12788150f86110465c809b0a6639bc33c880a8137001c4a486bf0f462c7c04d92a70f66217418d816b027e0a840ad8130887700040038dcb1cf610ec707882b18b6279c128824d04022ff4077825f1cfa1794418880720be0a1c73786970f2920c600080070876383c6e5882b18b6279c128820117fa009c077804f21e920ae21d8e0f1b9639ec22a86970d3a1aa473e8e6f0bca097465c8679119d209e2f28e0f0002001c6e589e70f2a092222ace0f1b96097465c845510421d841fb4821919e383a22ace7b1b96383c12e8cb90002001c6d389e704921ebc22a8bfc8f5f16f400080070056097c43c8e7d01ea)) (q (ReplayFast.packedGroup 6 0x15d41a580dd23fa26f44e589cd107a271a048c06d234e01b48fe834b0122001ca214091937a272c4e68969138e0a14a42406d8ab605ac036848f0e12162486784f30a0e06a41ad852b06c6024405c89c9140a277ca9c8a4c86c70e848a340b980da05ac24790cf0a560d6c052866f0aea0d2c04880dd139627343ac80b92241024638484f11dc6156c24785890352433c20f8ec906c64d34433918680db01b40b5855b1d920e0486788970a2a12941d383a906b60e841b983570ede1eac396872b0bb647ec8a68359012208521c0c16b07220e021cbd3f526aa343a1c8c38d0ab60d64255935c870301b40b583738aea0d2c16dc35701b901b676489bf139205ac4b489c100da273415287ff138d0a967e5818989e63dfa036c35b1d9226fc23e89c913961d6403689c71f96129428a852b0dc63a841ab859882d7156c764856d02d60a940c480a5091e107c3848589219e354427784f109e63b8c0ca818f20661e14258418982d63b242ba82db000e0dcc0c481ad08ee428c2798971141628344e9838107b605a43b191ac8703001c1a5912301b90dce1b9816b05b615d41a5835f01b90b6e16d89bc86e705ac1528a1c85b70a9476482db08ee271c4b489bf1382181c2b342db854a05ac2ad8ec91392271c4b489bf138224e430382851d320e5c57089cc854b0a940b5c55b05b60dcc1c083911d9225c40b58a1286e7123c38483730b110e4600389c90702001c4b4834b1d92001c4e389bf0c0e0a142898ae287030b6c5898fcb06e7535c0d642db85b615d41a589bd2886037218dc00713990b6e00389cd000e272c3ac834b18560a82151d15522290a8600389c8853b001c4e1405780ae3b8a13ac07f00a7014c02b8ee684e3454406a4263a1de0742130cab7000e295212fd0a1089507ce9f88eb6837f274c0a48a1482d705ac50a4199892a2ca20c0cbdf185a038c63d416b94161ffc506415ba3421a3a098c2a9069104961bf922a81d328641c080e88137154c265406f8eb201bc453809a821703b40798bb681ff03c460a40e99432285ca038a0e81733e1c04dc55327790256137827517d1019e0338c1f01e2330a034c0851151019e07580e318bd00a60148c4101d6304a014c0e301e23262000c00101c2019c33b4001812a019c5fe8029000207bc0f18e751b4e00ac074829d047a1f8c62d87f70d064322000c095005201a49648dcb28c6026c7378bfd009e01a404a80670052000473a83f502160a7411e8c5b0d06009c051916301710006014862d0002001c5cd85c503f6179479d8da70d1e11ac07488cd1352232c4d390411fd212143d588d30332399a074c001000e0a2c4f3409b812a00a403492c91bc6019c0008007021e269c2a8809b04d639f204dc10f135211dc05d827d0c8219bc233829d134a19ac43f89aa80d3025404d8dcb03de39d40f18da70b6e2ff401581eb1c9a32e402680e91cde0fd403487bf0fe252dc73882c9056239fc68b87411c7103a60f98bfc813732e432c8cb9012a019c014809b04d2378c11383930c9a0a740928d930361026e65c809500522e7c5cd8275054639f204ace0f17fa00a40c080e9013639bc70780951cea1aac5fe8001000e03fc0f2815a81ff025404d8e6f1c1e39d435580670002001c5fe83f5163e10541e08b330052192413683c708b6279c87c866b1679025604a8f2501d3025470780671b96096c731886d1ad5026e04a802901363fac73e8e0f00ce098c3e8409b812a383c0148dcb0136083c15088ce8137372c014809505b6383a04accb91c1e1d7c7078bfd197203a40338001000e00a41e68dcb012a39bc0b590d3243e049c4d38ecd134502560148e0f173605ac9ba90d308c2098473184390325019e04d8297013609f404a802900ce4b246f1903d1cfa04c46b5406797fa00a465c806701d6038c07f406799722ff404a809b03c6369c01581ef1cea0a2414a825f1cfa09bc6f1863d26da06fc73784710d3e019a0dfcbfd1972013401484351cce52b40df425f9972026c04a81ef1cea078c6d385b717fa00a431685f10d1e07cc030c06103c107ce0158029087a316c2c887f70f9a1f3a04dce0f17fa00a404d818181de03d407fcc5b087a39ba04dc1811cfa03fc04d86971c1e2ff40008007005207cc1388e74830303fc81e809481ff026c7078bfd19721d7c65c8e0f01d203fc73a86970002001c01486b71cde0fd40c08de3243e316c72587c310120a1a0c0ccb904ae383a07fc0290d6a097a04dc029012a03fc81e8e7d1c1e2ff404d8e75063603bc0c08c5a8637383c014903d1cfa1a84000800704e309646f182a102b7056c6d340ff9c1e32e43af8e0f19720254014862d0be209841c8868c8137025404d80ff03e702540f481f3274d03fe73e80ff1971097e07f8e7c813700a40f983af070a3cea04ac0291b96025412f86b90135097e6e58e0f0f26372c5fe80951c1e09c473a8697009e000400380290d6e39bc07a83f5050e094c4038de30f82487c12f427180521ad43c9409b86e639f204ac271013600a496480951bc5097e76c8c5a81372ff46e5804f0002001c0148e0f063639bc07a825f1cfa0e9473a820f0d560fd404d828718b64cf440343a59c1e00a479d825b07230e14731431b8052466470782711b960c6c948821306221e4c014862d08ce0044a7d90410ede) (q (ReplayFast.packedGroup 6 0x18e00389f880bb02cc14b805d00c640944fb4063834a401c27a8eb307060324031829b23f21544234872306fa125433d912b0f4222cc42188ab08a213244869175144913261a98f5b0dba132224aca3120d628ba234c1a507060c8c9bd4063893a11a4280816100c511a60678fbd154911462a885750a56452418493e6816703244738a0911d20a5c14d81a50aa21c8c1c184af217e27f489580b313f50d8e2b18f2109ee419a14bc007052e284c50c80c913f215442288edb116622e44558fd906c615dc2888a0b142a11a4a328a1688d3001c1a98f5b08371b748ec42d9890a18048b44297870640942578691052e292c220925314590a5e34889f706fa490a13bca5106a628220a1c61f00fa53f420d939a81930a5c0a1816b0aea001c47588ed04ee06dc16c80c929f218ec2a384d7203e086c02c936108d2119c8db84f120590326003814305b2032450a879d10a23ebc390817102d64d0c50c845106fa164216cc143000e03242ba8277036e0ed450b8a150a22178213bc297273205c414b816b04ee0e243b794f91b4a087424a829305b112568a78d931f8a1cb488c42778286001c50b80c9142a0a5c50c87590e3e500488488511f5e1e6c65e8b4b0ce609dc50685bb074903260a180070192285ca678a19092a283c38390b30a1e476224ac143000e0324284849481930a5c0a194e10192538c22845e1a16628622ddc293019e32b22d5c32105fd115605a845486c715dc1b145918f4219ec3278a0c892b42cc50b44518aa2001c5098a0f1432142476d837d0e4619cc45c923b1fb212141b14297800e279c0a1c16b02860a5c18e920c852b3d9c9044271a80221544268853115614442a886e30ef6221439a4143855a1bf424a82950b2203843b7838702e205ac72382a729f24a1c7c08143120a3fbc333821d043609c42284495852a05ac2c8848b0b5616ec14481d5237a217442b87d5110612522ddc2ad0df916e688d8e10892b0a0c07d4271a39e09c48f5821d02d6391c15391cf03aa0bfc1f6870f2576421207dc0fb092a50921d5c3ab1c1d16ae14a816b1fdd164614a85b90b560e1c0b5831d03aa16444be88c3117e14443ce817123d61dbc72384510e42215410e821b0cce0a9c42691cf0bf21cd436e82ff04e300e413845b9852a0e1c2c8896c8b570e1ca8a41998d2e066213fc60d04fd0c26261830889cb13e42724101820221ca074c00701d107cea4e81f28b2f0b0c2fd451f82d60372175c77305d50e6e28f839a8b2305ac577458d80224e122c3c16b240509862958260827f1c9409f44eb8e4a13aa17ec16b05f90bfe0b582fe85f305ac17c42f782d60bda1b5c16b06d516060b58d968acf0a5c4f345378ade1e5a07bc28301ed14ce27c86ee89e3165473543ed82d60fb2272c4ef25bd133627e93888997128c49244b182d64efa256c16b1cb1118648d91a088ab1fa4128429588aa292c14a816b06fa12b41c181710ed22e846d9834488ab0a54266845508c212b44fb44618e3e1184924836d1f991186288871f0aa205ac1c181710ed20d148dd846088ab133414a8455149e12c44c0884b22ee122c8de85f90c8241ca22ac5510996367c22a44cd95da0a52265c551237625f2230c67306fa48ec23b847f090a19344ba941112e50a5614a84ad13e10a5614a84cb095a1182265c27d02d61cda258c28313011186141896c852b0a54524829508c112b61c1924888c3292c22090b3221214242878a470a5625945104295852a27d421d81a5051e353a14ac29508c20e0c256924913ed12b63398723227e22e47ec9401237a25f2230c29502d60c7c1c18461075e0a244fb4451870607541448e11274e114224ac0bb1ed64e9a07dc6b10d5e17e4320821501f60942230c5510eb20df4859918d0e4624dc284848b12e625942954455a37625b2228c16321f50a5615686fd02d6069414a83b688830df4525443b8aa225fc8dd8a5088270c7c9bf440b8a12270a13cc279100611721d4c37907510fde33180b509521b0a1faca5f000e2b021e7c00713710f36452902311590efe55c800714ad0ef629d9064875320742728efb1f5e14a42939328874b1b8450943a18a1242ca1b1c36314150e460d88d7286af0c8438291dc82d70d5c003816a8703142458d43738a9e3b3a1b1d1bd0af225c423f901914190d5e1ab944286bf00440d8435d94de501452b42db8306545a10cc2030ea503a618989ba81a704f426c931280df10948a28412802300448b28a390356147403789c9000e2852037c011147214748b281a70356129c867834b01a601bc003821913a64e544fc406f81a6004451c84f322ca069c0d584a7219e26dc4e18581137a26ec18c834b13964d44037836d228e2732069c011147213cc2779165034e06ac25390cf0ab63b241af816b000e274c505816901d21dbc8a3948f06da0cac337815f0e42435c0699067141903a6003834b01d105ae1ae89b881832a7c0038b4081232cf40038a9a80db2afc0038a5c8023156c764806d0a3a47f42c187090b0e11dc008809124ee06a41d4835b07421dac060897512e625ac4bf86d9130103061a5851d08ee00443b580c10aea0b6a060c9b7139a27044df89c7139619c43ac80c12876247426688a50e3a14a4a36874e817312b456d40918ab601b428e8587035a533c2c0809100da) (ReplayFast.packedGroup 6 0x1ba44ef40bd831a0a5c0c68151052a0d6c295814506a20c8c05e42978046274214acf81031a14ac284802305ae008c96e8ab522622b320c6c30502d60ab49ce852b249e14ac14b8305052a05ac011898f132606347d58990831b008c46488c703190a56182829705b247e414d816b0a5614242a8834126be3dfc188871d05f615ec14a8308831b44243ac871f0a1215442bd818d1b810d068fc852b0a12008c13882fa860b14ac182924f004625aa182c297060a14ac927802313ba14ac28480230aa20c2439089e329e2278437190f90af61e2c1e0885513aa213403e87350bf247fa184c02313bd0c1618291e10a550c1629585090aa215ec4288faf00460c0676d89dc85f7008c4f042e79f6a18648e542978a56493c14b42d9a49e14aa14bc297004653a44f042978a5614247c0802304e342cc4f141dd82a206bc67441618e4240e2069d1851aa503266af8d53060634ea058c6991c3d018e4ca835313e9017639490d0804703240318023064a07cc02e857505f5018ea6780d300c6058400380230192286450a851120d61e7438f8a1710a62154421884d20f2283c2b081f30e721b7405889e681a7018c0b0857500ba001c01181b7019228640ee8a1701a61e34aa041dd8046001c0b0817100ba25c447688eb0aea06dc0648e7906a6283c28c81dd0abe4a6c506848126a621444298faf21ce45e436e836d235249c20eec023000e058402e8e79141e25c409e81dd1ffe4d4a0eec4871e9a282a031c05d000e008c4b88a1900c6284a0b0c023000e03244fc414197ce353c0778c3480e70e1c93087ad0d0a05049a5807282b713cc3958f3e817b45bc68840798c523c040de4073900241fc723402381920e0c01194b50ede01740398079017a056c72394f902c249843d68d9326961a1400a936082c34ba4524415b804602f403c94b506b203ea05ec0c900ba008c1c1951500e61dbc52392610f5a1a144f9814106b23c1203cc0c900ba008c1c180730ede280c93087ad0d0a05049a589e506b2391a039c1710192008c3b783832a2a52d402e869700e6122c05e807902b6391c0b081a189761e9a0b0c1411de9056e1ac89f301f74ba44fa40bd80e646f442b888310ba1f5442a884d091605c406480230ede0e0c6d288492a2a52d44748a07140a4d142888721050627941ac828929f203ec0ee821b03ae4f8c06a85f901763dac1094073870603240119515296a01744bf896f25d225f2011c171019215cc05e802306b61da40398a09149e0b74288879d0a562154a30884d21761b745a4407380e602f401180c900c6056c288879d10a2214c42a8faf108621340b090790a56158481a90ba82c30e0c0b8835b0ed20d142b993451406539431e946102c1056e8fc8a4680e702f4391838302e2008c1ad8769068a017406485730aa225bc4be851105ba14ac2b094610c7a0df439d897b0ce648ec23f9432804702f4039802314a24ba4527402380e602f40b88723004629340ad8a4905ba14ac526879d10a23ebc488890d06fa1e8433d929b0929008e1a98759004614ac835837d21660f3428783692526288a0c6c79d10aa213442988ab0a22154487c86e324121cd43bd8271060217742da862310ea12dc3da40bd8192001c05e94870a5605440c6814510de33a436e94170955063605e835b290e14ac0648a091d7221447d7816187063b6c8f68a02817b02f40ad8a49034227d20adc05d087502f60398353017a39e4295815b02c206840c689f683430e0c1ac832326d506361a9838306fa0f347318d7306d20e9c2a641619496110485983cd0a1e0da49498a2082b746f442988ab10a23ebc41b84bb070605c402e80c90aa23b6c48a855f02b61b743bf852d0eae4afc8b8415b8a3212ec0b8855f11124c6c93881610a6e050205ec07306a60e0c02e89810eb2008c29580bd12f642cc1be850f079a49bc4b983690622547205ec05d13021c8c3ac855106fa3b6c49b88b312e622ac949836880e705c402e80c912de28245038073017a280c7ff88e911ce4d4c240929b13f902f6064805d00c625ba039c3a10a55018e2a891ba80bb01747ba805d00e6001c03180bd142a0b74507815b074a0b9c9748a1682b701cc0038a0d00c602f450a82dd141e1c8406481f30aa20b6423f8a0b252648a2031c0c900e6018a05ed4cf00b901ce064805d00e602ce1c39515034a46a4a5a876f12aa0a6c683915b24c206847f694310e56031c6c292710b3a4d6c389931e80e701cc064805d070e54540d291a9296a1dbc2b9818d02e2135c80f8da509ea13ec059852b02a21664a1881450612343c68c830519e902ce2af8ed702b649c203cc52b08a23b4c8f24073819201741c3951500e6280c9a28d0680e7032402e83872a2a281428881a50aa2135c257922f0cde27f405d847f0af2214441b845d07b627ec7d489e480bb01cc0b8876906c601cc02e8007143203244fc8297141a001c39185510cf60df489587a1116622d4421884d00f2285428882dd2176106c50740798cbe1da400388ed11d60d04069907526ae283a039c0b300ba05c414b800711d623b450c8a170eb2008c507906b142a01cc94d8a0c80e7017400380b3142e28643ac8023141e23b447582970ae611a4505855509aa0f1c03980790de60e6c05e4469800e017450c87230aa244aa059c0c900ba)))) (q (q (ReplayFast.packedGroup 6 0x1e7a13ac0dd11723dc414a834083bf271c4c1845314d1052e2ad80110ada4d6430a814b04a2091c25e842b1ed1052e2ad80110ada10f42168249038a087419b9016824b33e49038cb304ae377a029c073035e0a2402981d5015302a40ef8ec92a6e049425640a983aa0a240398ec9015214542ac814b0c22176c2f385eb04ea082a054c1d5051201cc1559097128e02a488d84b125010aae0ea83ed024b4a842dc405f858a3492029c1af00a654dc02981af00220a24039935f04ed014e20d81af076606a4039801105124d7c2b6831d08760db41e481d7024a12ec28a83d123424e4c201805304261c2402f8f18824b14ac2cc81511e16154c09282ab140a211426286e3072e4e1c75486a726750f2621d836d063a106c0d7807300220a249af820d26b208544a380a90be617d4230911b04a20f2467686410a5611445028553279a2c0218ec41b035e0ecc0d4807300220a249af85f9234610ec1b6844103b218842f385e9079214ac09282ab0639110621d841b234617e40d783b3035201cc008828926be156c2288515088111461b6852b02a233b418eca09063a2812220c56d097649e479c91052752005492243e180ea0f8221dc1af00e6004491343439dba3c9c1a18024824b27244dd850d024a26da20dcec9035d0d0e1a182a90839100e03f8c8287a3145425d856d24f23ce400a8133229a49ac10943c9a4f23ce40998ee6863b499c18e43b380e606bc008939e8757143418e4341a17a0d021d3d3e913910cf617f813705f106be0d7828900e60d6490641af851206bc19e42e7870a01cc1734295852a03721bec37d06f6278a1d0d3530916271a1cfc6732006420489f429586a6280c6cd8294870f01cc522814313c50da603983b686c700441db43518696147a1a0c99106a6262a19ec07329490c7638f86e3285a43b216cc51105b242ea0a5c51502950c362a2853b0892090c223430598da05dc691430188de11c41f18f4685b335a444e42ab8a5605448d5429593a20d4c4f042779d921294331855b1589077621a8fb0834b41048a3418d98d61ddc637410381ba290c1a98a0081670d4c06e401f803e004c005801b05b101ce1ac830d063a1bf414484bb020615b428a85592a2254bc039876924c6257c13b4073820654bc186807305120c74191835924ea0cfc10e80b32ab22724a8885151f961c840c68989153a297c1419372831b25a44db911d1395040ea7f8102831327142888125939a04944e5410382060c8c03989c8820701cc37e810300e62712081d2e9139501ce18684bb05121bf418e835900e615843b481030ada1454931951112be54bc13b41038312040c0c6838313b5063603994f102060c342b087690e76062414489db15da28fc522937d067901ce0c4810300e60e0ca9789da80e70d640c4810305121bf418e830d064601cc93a833f043a02cc06e8353076606a44f040b38a2a15641ac82f50ede063418287ad23423e2a039c1030dfa0c740ee831d0ede06940c680b300e506963b7818902061bf41ac89db148628fc0b88da506a60c441d583d104b64df40d28d36831353fc0c44277860a1bdc985839f080608b413b8343056e05cc8a5942b248a49ac91a820e84ef14542b684bb1e6604e400a8f49246a2244107418982061bf418e8189070a54bc0eec1dd01b901be528897f144a01bc5184189861a060c0c4818d02061bf418e80dd2a6e07761a98a42831b0d6494384751da20a54252876c8313040c37e831d031203741a9827710f629220c4c1030dfa0c341ac8311031215640c641898ede060c081830d0dfa0c741918359062206249c091a1031a544486787ad228e414c34784ff1dc506365218353055506263b7831d03120c32081c6fd064607740818385031a0d02081c1030abe0c320c6c1690dfa0c8c188818c852b11d414a410383ba1bf4191810306810a561448ed107661db432e81d90df206ba081c1dd063a0c8c18091a1275e0d6494380230aea0a2437e8311052a0ecc8a381af0e56040c22a430183ba1bf419183010683008c184c9e125d2277a180c35903ba1bf418e830d06460c4414a876f03130624182429582d206360c68511149a3fdc527418d8aa251f442a884d031a0a54390902683bb0c34191856129e21da439d8301004607743ce89de83bb008c0ee4305a4e63c7c9384301861a15843b4873b29e20c8c8158511148e21ec52740198032255a173c359075d0a461ac829102860d641c2922682870c04173856925d2050c52742e785ae05a47fb8a0885af0c7416b816b004615d417382fb26be40449b242e785ae05ac148c29126be05a42b489152052246477d885128024d4c9f78a4f08ee143c1738a2685af15d401182d7035e3e44180c5510ad226047df8a4a85f742d44fb42d7863a0b5a16cd28721150b5e0b482d70b0e0e142b49439149d0b5e7c0814382d215442b4902914963bec428857726a6289c23b814285671bec9a0418582d215443ac88130a420dcc45288ad09c63bec7ec947503090a6e69682b31a5d0a5e1e384d50736128c37983c883bb21447d7830113c502f6011852b052e051415680bd01c2077214bc2d9004627442ba8023017a03840d7816b052e0c749cf42978046273a0eec57503b90a568638a4e831b4c5452840bd8a56493c05e818d0a56008c14b814510de) (ReplayFast.packedGroup 6 0x4ad44fa89f71372008c06d415993ee036e85a89ce817327d403189b901662b4a031c0fb1372001c4f3857506ca05647d095110352553c8fe80b9266e060c3838062817326e400389e701f63b248fe954f02b2433c23b8fa1035254441b28575078210d40c18063063e5534383813d0e9a17e44e785570eea05a405c80db02fa1f6c3ef8efb215627ac1ed83f909c646fc4b640db81b64c5c13fccd30eee333a031c77501ba02cc0318aa315b22b542988ace830726e400389e71f0203ea0acc9b9000e03ec2558fb281f726e416b80fb02b20a3c4fa818301662b5c1488ad883070a3c0ac82d71372001c4f382ab05b2130ca88827f0306266a16cc00713ea12ac2cc885f1b150aae07d89ee851f03ec3ba836513dd056607d82d71372001c4f3828f02b20b641558ae685b30a3c4dc800713ce0b5c07d815905b20b7413f89ee85b32b4c17a8aa282b327d41a880b315a6056456b428f81f61dd41b2828f154d03ee16b89b9000e279c01180bd13e60b9c55180fb0ac21da41ad906f05b10b9e4dc885b13e50b5e17389ef1372008c17d82d7139d0bee00389e7268602f216bc00713ce0b5c4fa42f1954e42d457442e7937227cc0b581588523057c44d4159800e09fc26184ab2a860d94371850d13ce1c840ac81610e720a444f8415985ce1c84003827f098612acaa1850d096a0d944f388931f5e404c89089cf0cde401c9a38159208627aa173c00704fe130c25589e724b227da155c2f515550a5e0d88d5e85230c442b383b6851f26e401189ee84ff09d413f83cf13ce54444b6427f84fe273c1e7955913cd09fe4dc827f05f60d9213fcf610307279c1c2936d0a2a03842ac85830306414c65f42758a56279c0038a62829709f40a5818884e3071490b41aba94238b475386ab1d3d02c60588e1b1c461a6c71240b181621a9434f8e28816302c470e41899d2a1a8c3548ea282971a843558e9a8207008c06e40a98596362a039c50f137d00861d089688033008403991f3003101ce05481ab138a02a40d58019004247e4147807306b24d7c081411787ee4a6a054c02123f2045c0a580230151052e4dd8117803200848fc828f00e606240a5861b04fe045ca988271017a13ac4889172829709c41ac807300320a3c010935f029606ac8fc82e7149909c601091f9139506261ac814b00e60064147802126be47e40c4861b22c209fca8695310dba0db408b864104ea09c405e829109d624bc8b942758a9e1d641e6877a822f01cc01083590032412c30d828f26be1d9c08b86c5023a127412692d9259d09c600c828f00e60d649af89cc831306241ac80730042052c8fc8291061106261ac814b136e0e9c1ac807300320a3c010935f23f206ac0c48aa08357008400c807303561632010c93b0041052ea848018828702d42af829680430d6400c828f00e6543c010801904ea06ac521814b1f02006413a802105e206ac1f389da80430bc41558019029602f4010814314a229244f08a250aca4f720a1c07302862754287827080430f1c251802085e3006413a81ab138a0aac00c814b136e27344e389cb0aca153c8808851138215dc24b89be85573e040a54295878e0e6a144c70727d909d600c828f06d106be091812b08ca037a0a5c2ab052a052c00c81af0a56544414441af85560a540d7814b098602f413a845885570aac13a814a855700641478073035e0ebc1b6829505560b9e5218a51233a2782155c38722120bc214ac9c9003201cc14a81ab1d2e052a14ac9c5035e00641478073075e0db44e5910913990a265208a4d05ae277a13ac01900e64eea0a5c019051e01cc1db81ab029606bc4dd80a906cd052e0a581af1392293403980b30522277a0a5c019051e01cc1d7836d076e06ac0d782750512052c521428980e60d4c05986e5069a0a444f14275939600641478073075e0db41db81ab0dca062452c8a5f115e295a0d7c019051e0b9a0a5c07306120a4442d8a4c815301cc503829113a101be6818597058a0abc6754053891a11b200cd4ff00de014c0ea828900e63e0400c81ae80df06bc02981d5051201cc05440198296147400c924880a706bc14480730296014c4f0806f035e01cc14482750022014c9af8a510e4647f44bf816924262922037c053140e014c0d7807300220a249af814b04ea294452689e1002205a40af83af06da46cc3f287ed108622ec83c852b0ab2433c14a903b093201ba14acedb149109d602989ca829700440d48383075904962d0860d0e52539a029c1af00220a24039935f00a60d8c28e81a9075e04940ea801983be1ee400c851d03be052c45141df8c1a51da092c1af00a647f40d7805300e609fc1448363035200449af8019024a01cc27590cf051200441d7935f0ada553c444814b0d2207043eb87e91dba16bc2a283370c7d049613a8073051206bc0298011075e09fc9af83630352006428e88a3029607640e0954f23621a442ad81510ada15d414a824d0856195c80b8335024a077a14ac27500e6014c0d7828900220ebc9af83632a9e46c434881510aea0ccc14a81df83be037418283a314110a5667c92071966099472e4275851206bc008807300a60ebc13f935f06c606a400c851d1146052c0ec81c11dba156c2b682432a9e1a441158ce7085a152419a91b102a20db42ba812503be28243ac82750746)) (q (ReplayFast.packedGroup 6 0x18a0c1c18300c5045e08b80628287050c03143e7a64e018a1a1c34300c50c36186806286f30de4031427784ee018a1e8c75b00c507760ee8062803f007c03143cf8f8a018a175c2eb00c50d9e1b3806283b7076c03142e985d2018a1b1c36300c50f363b680628793347403143bb9e7a018a1dbd01b00c50ece8058062875f4c2c03143ad9252018a1d4c83300c50e9e32b80628483090403142438486018a11bc23700c5075e0eb8062847708ec03142338466018a122c24500c508fe11f806286c30d84031422b8456018a11ac23500c508e611c8062847b08f403140b7816e018a117c22f00c508b61168062845308a403142218442018a113c22700c508961128062843b087403142238446018a057c0af00c507560ea80628747194403142938526018a146c28d00c5094612880628497092c03143a18cd2018a0ecc1d900c5091e123806285170a2c03140ab8156018a10dc21b00c50e6e2918062872f19ac03143879512001c59640b5816a018a1c1c2cd06561d421c0c9bb140e2824011927e84e318e40974183830609c208bc183022d050e0c181428687060c1a143798306355a1b5c183252906960c181a4861f060c18741978306065a06ac18301a90da60c18dbe86cf060c20e4365830614ba07cc18301f105e60c1817886c7060c3f44359830614ca1a0c1830fad0cde0c18536866b060c850432b83063fe218fc18309990c760c18ed08613060c7964305830640b217dc183107d0bc60c1901685bb060c94d42d783064122166c1830f050b2e0c18f268537060c8e74297830646da136c1830de909860c1904084bf060c76e417f83063b7a097c1830b5d00960c1802481bb060c12f409b96322c74591847b166500b604d80dd005a00641b5824102d604ba0b9c4bb1e35026e04d84bb005a00641b58241263a0cbc19893191e362e4c5c182c916d505360a684e70535053666e8cdf0562335206ec02d00320dac1209428813700b400c836b048205aca14931d01231734a2b402d82d605440c180910a32026c00c836b048208bc11d816b05221d3409f802d0ea613f47fc8eb10c5a05cc182409180320dac120816b012249ec7588e34812300641b58657048209142d0877101ba05fc00c836b048a090400886570ee203742d0855f013608bc11d86410d1609840a686dd0daa134c1ac82fb089215141a4836d05e20244a5082dd056238fa048c6bf012209b42a7831926762cfa0a6c26100320dac32b82410cd2157c04d816b052238d41978137052e10bc184814d1cae394419a803922fd0a5e0c187710b42405c1658b9284c3168400c836b0cae091412080110ee20374345855f045e08ec0b5842b086a098471a8309026e04a414b42618ee212ec36a82fb0a9205ce1ac832b063d03762af816b0022107c0d0832f02e605c471a87550892124c0d983411abd026e0c1809b0bca18b406e82910b8a3c8c2d740dd8306026c2f2816b0522171431685af1dba1cac06e87ab27960cac19381a10b323eda06ec183013617940b582910b8a18b42d7872b05ae060c04d85e502d60a442e2862d0b5e1bcc0a8409b82d60cdc389948f063a0cdc36a801906d6090411d816b06960d6404d8103006a0d8c38984bf0b423b042cc807d0a2e15fc708409b82d600641b5823b04820c7419b80110daa1b742d0813d0c82026c7608f4307d20cd41a0807d03624fea04dc16b00220d2c275861f04c2037454a8a97150e29ec285809a84c30b341b2826110de2a32130c77d115a211c9198a8f1f3209821b2c6db070229dc04d8a74859b001c1668da307022afc90083f486c713ac0a843599b2238141588dfe863f0c7c1a6ce4f04aa377a18fc31f056238fc12c8ddc868306cc0694337863a168400c836b048205ac71a86d705ae52349e143359b42234c728431f9b1a09646da431d80320dac120816b1d6238d40c1801906d605ac14884610fd10c267ed851903e50c160b5858107fe51c217dcb9317060ac45c542cb85f615245d982cb17010bee5c182cb17690bd66d782cb1d410bc66ef82591cb90b9e6c88e05059638ba054cd5f015234d216ecb811b2236c42a486ab085636ba16cc55f263249ec26e42d79e9e0542148c2910573006447542ab9a6a354c15f8d8a8523001c46b428fa9fe018a144c8650e5d01be037860284eb4e4403142498492018a127c595250905260a48afa849b198c03141a997e60fcc70b4183803223b400388d882fb093403140198032018a0acc24f00c505161b88fac81f71444a1b940081b70ea41bc839881730ae469a406380c603ec06d8159126605140be818302e202e456983bb1ea213ac27e87290fad060e0318159137203ec0be80db1266060c1a8814503520bc44fa41a987764a94329417d80c6056405c8ad31372001c25589b9028a018c0ac818315d2001c4f3937f02f902e60ac8183137203ec00389e7055a02e20a2c159030626e407d800713ce0c7c05cc0b9290e05120acc9b9000e279c07d80bd290e27d47c0802302b1036e07d89b9000e279c7c080db0352051603189b9000e279c05e827515a60514aa089b9000e12aa0d4c9b9000e036c25580db1372001c4f380bd00c62ba40be841301f505f603189b9000e279c55390b50e460dfc8da89f50fda47e445d90db15c9036e07d92b501b60a2405c40db81f6) (q (ReplayFast.packedGroup 6 0xd401681490d46027c0348db4813f18b4346869107c63c82034d3d1057a38fa016c24100ba02f40a280e1047604b41a5816b020600b4117824500d21d1c09a8139013e34843508d22827308c46d8413588c63c84348409f80660af46ee8c571c7a021404f870c81230c9c008801902f606dc09f8573005a08ec0b581350f0e173409c8091065e3c440d18331299e1d1c0868105019e05cc1d2841529421a44187413580ba08bc120823b017a04d40b382551b1a067467b417b827e01740168241017a05ec0ad419d85aa37da0bdc139065e0c9c0ce413f80ba090405e816b002200640d88b7f017233a469a82d51b161e1c04886d5065e0cc40b982d8826b364468082d51c5d026e6a082551a9d01a617d802c80bb0e5c0b5802d02a2006419285190136452c148801100ba14ec09a82cb02e24ccc01c81b100d1026e0a887410abe49ca02ec01902d600b40a884c3064a08bc120824504760a44008834b00ba076c0d881b7299e040c1d2809b09a613441c182590d9e0f142d98db481370d2c0b58019299e040c1178241048a08ec05e809b024e124c1d28691027d026e1d28011032a0434067834902f6150c31784cb0135076e12080bd00d20aaa09fc5b31b6a38fc15f8eac80d300640b5802d02a20c9428c84bb0986452c1178241048a08ec1a5874309a61d1c10781e10be2523c0ed926b248a040c034405d82d6054400c802d064a146425d911722960a4400880390412009409f8133053206dc8a68b7f00ba0d8a14cc16b005a0064192864100220d2c03e830b0362533c08182988617090405e82ab02d60544269830a861f026c74f430b8986090414f40699a822f9c61a8d351a9e360c0778068805b02f41b0802c8603001ca8c42fb82d60064192429f9a6a0a261e28d7884b338646f482591d25076e5c183c51745062e2b793e4831310e4458412d825a34020c2cd891a8209ac69d417ba49a02f20a2c2891b32051472041679d1a36ac16a8d1a82b7526469a41499b5e347c15e8e3a828b0b54684409b8136001c0c441438de6135208bcb6d16ba0af45b940db96de2d7c15e8b7480e702e405e4021869602f4189807301b6008418d4073804202f4189815f000e00441a5867d152d008600380bd002200840398a9327d60d8454a407386c20d2c9ec8021017a0c4c0af8371000e0e34060854f22723eec0a2850f15161b7426a8a7c8043001c0108011017a0dc4189815f06c22a541a58f630a5205143758a870732207477d81670ede06840c58a8080430dc405e831302be0d841a58399104a3f6440e880f000e0a4489c850709c20c2c14f81170286272c0398020822f0dc405e831306963eec14e40bd817a05ac0088a00817b02f41a9816b02f602f40b5835314ce02f40b5835306c22bf42a7814915f6056c57f8117133a0d2c0c281690dba076c57a84d51fc62bc409e8f6f105105ee1f6830082b705ac1a980bd022e267419a830102b62bec1b092b115f9056e1a980bd02d6056c1b08afc82b71c9c1a980bd02d6045c4ce833506021dbc2a787b115e605ec7df8a028293056c011885b0601045e05e815b004600440d88116828705e417d411782b6008c180816b06a602f408b924f15e9045e0ad8023060202f41a9816b02920d6c0ad8023060202f41a9816b0696045c0a19086822f154408b4143827a02f40ad816b06a6008c180851909761dbc14881430abe196c1878af11632528a1adc15b00460c0405e835302d60d2c57f8381070a0d6c26c813d06fe23721c2c15b00460c0405e835302d605221adc353017a05ac57a8aff02b6076e2848023262a0c0208bc291022e0ecc0a181db15e60f041fd8af082b70f4405ec16b13760cd418080bd07ea3e041ad816b06962814503940110a61f7425c813d070a3e040b5855f02b6451a1fac35b070305ac1c043ed8046299a1e8c35302d6299a1a9c16b06a3001c4dd4335804605ac4dd430182d62742074d4231832038c62640cb94d60a0454140c781d226f2039c51107da01ca056c0c701960d4424980cf083e3c844208fe507c60c0434680ad0c5a18d419a855f1e1602d422543518196031c34840cb8032516406383a507a2001c0118b3907ea0d440658e7d06a6075457b43f58cde19c43678b2287a3031c1d283d10cde1b3c2d943d1818e0e94a2c801907a22a5c53b828107ea124c20f8fe514fe12141458e2087eb0e941408691150a38b423f8e9f024236221e8c019137a032c06381c107a20e94a8988510a9e15dc4df93ef253e0fb6205814313910f46a2c89c48197516400c828f0196272a1c1c6911e463c84a0983e306c50c7600c89bc83130624540847b14f50626242847f14f105be00389c4829713bc25f8382816302c40a586a70311031e25480c70526093405a812704021b32056c0ad02de4fda14cc9c500e6272c9f7854f10a622ac65289cc8263001c06ec0231421031e12680c68197001c0118b36818f031c2af83b3111a3c2a063c0c7019612a40e0824d0262009402480dc82630704126829909520c7436386090b960f44210812f0a8a150c10080c7019600340ed819502610c76254824d05321d9412684a907da076414c80cf03821a54366831d040206540ed4131868608a409843ed818e032c31b8635066b15cc40881c1004a0cd40248448874b00641d24063a642) (ReplayFast.packedGroup 6 0x4b2a0d1cecb0f5618b4130406f80de0bdc0bd417784c21ea20a9c2f902f504967c0851d0e120492037c06f1a05049600883cf0e4e04f40928ab30ede45ec12793cb02a6533c0d641538a3a225c2c5871910720c848e04133840e0862092c1cf0baa0a44008812503fe183430a8369026618e4316824882670a442ea860d0c2a0da409e851d1f1504960e782050ba901d600c807512e1036e028802480eb001c4b4406380ea07dc0ea80db0462175c03a801900c61dd425d853d097e13dc29a84ef0e3207fc0fe8259209a10641f38435093e2e2409281330dd62ebc5ac8b51175603bc35387a28267150429a80bd1406068c09986a702ed04964bb8387050a546206dc23100920bb403ac0630eea08c425d85d7097e13dc2778075269207ec0fc84190942127c11981d50e32000486a8bb080eb078c11881c101b608fc0168075211a084a06dc1250032078c03187750462012425d85d7038212fc26084f903aa1c6479b80750426101c0a780db16622e1c5d78ba50d52187450940758a7a130429a840900ea0de422641258032018c3ba8231009212ec2eb81c10a7a12fc260853509de110c21a81d507ce0e9c1b18719053604940a980db16622e1c5d58ba50d56284a0f1c01909ee13bc0f481e70832127c12c81e3036e08c427b84ef0832128421a8b7116f22dec35383a480c7018c1b0823100c608fc29e8535005a1134204908d2a760f9c119827680c712ec11885d7038214f425f853509de090413d840700320a54388860b11460d8c031823a852b14fc1e4427b838214f426084ef052a09ec1cb933507c20de213dc4ef048209ec11884bb0bae12fc27c8296852b090413d84bb0462175c25f84f909de0a5414bc7530e210a5611884350a7e203213dc2310bae14fc27b84ef03fa0bbc0ff8419292a10d44064241848207fc120853f073607f429e8535209a0f9c11884f709de10642518435209a07dc13bcbad17622e245a98b5b0d4e03bc4d94271827a0e9212cc4f709de128c9da4245835a497c0d8424184820754a3542418a8214fc1208b91046214fc1cd8019048a14f429a82592a7611341f38409093e00045a98b5b072a03bc4d542598a7e150412c42458a7e15041228b8884b308ac1a3424584420d1a120c22d068d05de5ab8b9702ee2d9204bc0970049036e1a880db171a09045b382c5171d090616382d316c108c600c8231093e128c11dc1b716f908c629e8535088e090c224422f8a560a74507422383c20cf409b82bb02f50836a0c8d4e83c30bfc430817a83b7327c64d869f1931071e75e85ad0609068e1a88a66833b13041b5418b86a227e20bdc351003227e20bcc389245d05ce43e8887106e3f644ff85250aed052e148814a821711dc085406981d601a20b4c47b0e2904d60e181348237071408d416787460baa0b2c1c70daa04ba0aed28706cd053627e8358828b16cc1d241438a72379a09ec28d027a1294867827680af107c2ad805681670ab4059413f803206b209ec13d1f9613cc2ad84a5054a453c0ae413d8022156c81d84a5219e0ecc78583ac826714fc29e8133225a2e5202ecbfd181a1ddc604403580ba00d209ac08900b60092099cba9174e1522085d4230215046e2f28270822f0a540a183090681037e00389b681b7001c18c89c880ff00440db405780ae0a8c03f405780a2015a029c0bd00324ba40298a730046418406d4053803202f4974850f16421424597802d14e6037c0298b2681bf006405e802301b605a4440834b06f6057c9748f55165e04f47a693a31641036e9748abc80f3046c088824a801b05240088019142200644e9800d074a0c7409f8135005a02f41a58d831b0e368c34c8a0f1b121bcc37f80790022284436e8291017a0d2c2a883a513a6285c6d18a0f0e060a5c506847f018a15f46a5885109c61a4c1b9409b93a601e650c8569142d0036006823f0452006434b813f026a00b40b58291017a026c0bc815102924c4c66c8ce319ca30842d8808500f1026e0068135051a08a400c838b0022026a006c28d027e04d401681450e921d0c36686c501b6005400680df051a00b436286cd017a437c1078117065a02e208bc3b7247d037e260800d0036005400c816b052204dc0a8949702661bcc0bc87030316037ca6081170bde465a08bc25f03060d2206dc28d027e00b40a286c50d9a1d0c3a4813502d64af406d820f0be2471405e816b257a04d405c40db817a05aca1580db022e1e040b28505080a062c8eb4145827e0a34106802d0d8a17c41469358827f187c30d8145051600440fd813504721d1c01680bd02ce04fc0a684d109a64ee20b3c011028a04d40f7822300320c9c6a092ed0721051609a81450022006419683270135034e0698d5e828b051430d860d0e8a185409a802d02d60a440b381510de61344166818305d2525c1d28d4f16fe361c76b94be82cf1d1c09a80bd029a08a40f4816704f6357a0b3ccdb19ae094c66c4149800e00844db41458c2a05ac1b09494827f02f40b58151029904e609c86a30d523aaa09cce9d0d3a3a7a09ac01906bd026e04d8390825b272c05e947b139903fe130948e81d338d405e409f9c320fbc7104091a63a02f2034c0ed01ce2efa02ec0eb01d100d660c80f501fd00b61268091027e01741178241047602f40b5834b003220041d28103025a))))) (q (q (q (ReplayFast.packedGroup 6 0x576006815c85470034903421f801a087a14fc00d26dd0a7600683ba82fb00340be429b801a391a14cc00d19c10a5e0068e688513003415b4251801a094213bc00d1f55099e006916a84c300349434255801a4c32125c00d127d091e00682468493003477b417f801a05fa11fc00d1b9108ee0068e66847300347044233801a358a118c00d1cc908a60068e0c843300345fd41f3801a39ca0f8c00d1cf907960068cb682b300340ac41b5801a09220d9c00d1a2d06be0068344830f0034705416b801a2f820aac00d1c89054e0068bf08293003465a4131801a0d1a08fc00d067d044e0068de08223003462d4107801a39ba081c00d1ce903f60068e4c81f7003473f40ef801a32e206dc00d1ad503561ef819681a7107ca3340c1801a091c21e82488003003400040bd801a53e2054c00d17f9028e0068e0e813700346d3407f8c4601fa048c38901a90226006821d00a6391a03fc5bd258a5172039c00d0be235fc33c815880db0fa484a40538b8e0592016c00d1cf500860068d648023003415d8152801b00441198019036605ac010800d029207cc1a68e04801b00840088233001a00640d9816b005a07cc7028ddf04ae32cc0ca8d5e805b003400c802c8043003400c816b00420c94016c3890205008600c816b01110046006801900a600b400c816b017a00441188325004100460068019002204c2016c06d02d60064192802c80db003400c8053a99e040a016c07304fa024410a4021805a038403981b317f2377c7028239046631640488da1010a22a472b400d803200b4039816b0022008404d8727036215c45be800d19d2054488b914b0a324914282828b03ca08fc0d7400d8032004401081b102920c9c6a980bd058200346c5402186c2006402989c9017a0084529806d0dca03ea010c01900a600841b0821880a701fc02980070032004401682db1571014e003801900a6028c1b0806c8147216c03fc00700320d840604079860a43a2016c01900fe01e40d98c351a82028c69a802d1b0e531c3fe88632539028e03c8c3500e62f9c03a80ef0466353a03cc019002206dc03c823f017a05ac95c80b9064e02260a4832480f300440db80bd02d6054479884c3047e34d415583c509a635e2039c0bd02d601cc00c8079036a02240838f3101a5022605e81b500e64c74044807300f208e470281b31bbe0c9c12a8e4e811302f40da8073263a01e411c81b3011236346c883272879022603c8239017a0b2468081b319ee06d4039931d064e095468d407980f206cc623808903f2315412981e7187d022603c807318b202f40b58c3905920ac46118c57026e50aa039c019015201cc088811301fa321c6a781f1288d01ce0d9807f00e60c9c10181f11b9a353a039c07f03fa028c0394037806e022406d40a381460bea083c11100fd02a60d9820303fa047a051c1fd064605ac0a8810302920e240f24079836602640da802d0496080c00c8079036a02f4051807f01a5028e00c8079002206dc05181b502d602a401c81370eaa0554261829e81534ae405e40a38366026401681b50496080c00c8079036a02f403f80a880f3028c03c81b5013206cc016824b020e333c0f682691bad047e016824a814701e40d9802d1be901e60da8099036619041258107023e01e46c68ca110b237b203cc085030e06d40d9864100f20384051802f1a6906d60fc81b303ce06d46ed8dbb04ba32846a08105003201fa0dac1f903ce08a46e28269195a099c70a81b51a9d08a612981e70366095c6e68c951a7606d600c8011032a06d20d9c36100320ca40a4816b017a08a419681b3064a4c720d9c16b00320ca40a48325065200640a4822902d606cc2cc84d3098608ea12dc6a91a9d04b60968ea71d4a1a7471341b38652052411481b2815b06c405681b683670cb405e8e3502d60c920d2c63903490526a8a8102825b52a471586990d4e38b2081c09b02061e340964103813605ac008834b020606cc0a48311138a270c22f89cc829305ac0a881490696026c08180c71a2106ce04d801101b9052605e931302d60d2c04d8103002227144e189cd018e0d2c22f409b817a05ac00881b1013605440d98ce88137026c0a489bc83cb00440d880bd03ca00340ad41e5802206c469a8519098602f40b5825a813714642618011036202f40b5809b03ca34d412dc2610511079600881b105e604dc6a9800d017a362c13b82b51a9e357c0f28d3b04b6503a04dc4d9000e004404d8a10852b330c7cd8d7a84f71edc09741e39cbe0b4c68841e183c6078213bc1fb2a51098626984cf24e60aaa12cc59b09d1090617088f6825b0d2c0b58103025a26f20d9c149262503a63488e9e81bb03744de409186c2004400c80e9017a090471a8327065a0244016816b069609640d981030462377c727826103de099c6e34261817a0954173425985163cc412541b3836602a2120c09102d63d0c2cc84c3003205ac11dc1f31b420f1472840e9812205ac3b7823b003202f400880e90e26453c0d880d281d302443b780e9047705ac09b832726961eaa048c0bd2852171c016816b01223c443c483ae84630c4c18a8a7281f70044003802114b60efc07d806c84330044537805314e903060088b3500a60302109c76920e904e609c8e2b1c5a1a6c71041e3a85202f20e7c3c9072e1b9a0d6c02b1f1e) (ReplayFast.packedGroup 6 0x1de03b8074834f069c03a428b851601d2038c07100e903360668074819f033c03a40ab815601d2082c10500e90a4e1498074812305c40484089811202f20c6c18d0221068e13081a2838f07140e340638a6a018a163c3e909650ae61f483d68567106416742a588220b3a0dfc48d059d064620382ce830f10241674161878e0b3a0afc3cb059d045e20282ce81f7187416740f98c320b3a03ec07d059d01ee03d82ce81ef185c16740df881a0b3a06ec40f059d03561ef82ce81a3037c16240078612001c4e040bf86360be2059d2e521b902761638c0080af051482b404b8d2207c201fc61f059d008e7648e9f08f60b3a00fc01f074a008c003813d01b9008e00f82710046007c0038331048a0e940c382cd05720dec85a90bd294e0be477d822f10a203e416f82ce8047007c1d2813d004601d41a280bf0542001c0af90f70599008e150800700460b6c0c3402384e2007e0038697003e00fc02b82a108b61c8425a850d0046012c12286e3058a06fc2b5815f217a1f9c42684ed02c21cd41ec80fb059d008e01f869700ae116c00f8023027e0274122804b800e0b1485e82a5009502761508007058a42f43f3884d1e3a05841674057803e001c1628023024a0d0a025c7ed11763b6c17c403f8046027400fc023022e01d400f82451d92157414182cf091200fc76d8673116e220c3578641075d00fe02b8340803f1dd40118697000e00fc0598057024a146c22d84bb0ab20ae40688307009605c41c4876f0566057400f872d01a903460929275053502ce01f811700ea0a0c0118697000e02cc150845b0a2a3b2438482f9059e0dd418440b3804615d4059803f022e01d41418007045e0be415c817b0e0e3b6c339830f116e122441d88830d5e1094320832f061100fe08b807500461a5c00383010542049428e803f059e156c78e849f05f20ae476d88b710761f4c44180f706123b34a0880d10322063c68a831f218a187c26082d6807f045c03a802306020a8426183470dba156c2448575024a02cc141800705f205ec76d8673116e20ec44181d5084a1abc19082ff067a0c24320803f133d0d1e285802306020a840928557022e01d400382f91db61d6445988b7108622ac41d84c70ef610941e08641216e0c22180c11700ea001c3908301059e015c2448601073e0be2180cec90045045ea2c8023822e008c1a54117868a0dec1a381170602529c1a5411786920a8415282450aae15c4148834b1f7e398403a8117059d0d2e00382cc8693001c85e8efb10a21e74166434786860d1600382c4868721ec1a0c00705f10c2e1858bc101ce2f42185c0eb01e2305a164ccbb18ba038c5ff4127824e01d20a2c1450749018e29e8063088d0b1e74c83f31d1d09ee7528c0907e63a42131c30b08fe0bca122c9cb000e0b2207dc5f90489026e04d82c701f5096e136832b04f508e663c8be68467353c6be86ab1b05054e6be825b1b0d00b60a9802c835306a4711423197b233041f98cca805700ac2e183f104c5066625182ce828b051400381988453105c16741f385f6001c540418781ba0b120b5c4a1059d054e11882290d4e07ca010c16b00420fcc119412382a608e40c340e58246039403a423987e608e2118c69d0d32061a10cc21904620fcc0f942d185a221da19fc23708950cde1ee82ce866b0494150433184ee0e92197c88902e214542ac84bb1a1a0cdc93280af06090cb628d82ce8653436416742b180a200f41584327874a496c15040ad8c461faa00cc01901590c0600c830081bb006406e424580320912192c0190ca90c8e00c83be8197006406540c78032031a08ac01902290c6600c8390862b00641ae42db80320b6a0dfc019037d066600c8198862700648b6430f803247620d8c01903610c2e00c8a6a8613006450642fb80322c8a17cc01914310bce00c8a6e858b00644e942af80320e2a133c2671d41018e25d80631e15062e00c8a7700462ce2022c0191abe036c0228d350586062a022c01901b60114162818a808b006406d829119d2452c88b8045004a04dc6a982af03150bbe20a82ce85db11e456f42e781761e3a150c2a105cd0bae78e82ce85d3127c16742e780322852170cec9059d0b6620f9191059d0b4e00c831701b906de86680bc80af0b4c0db914f071209840d281d9017a3f1427c850321f615c427991b905b20b84107936700ad0b861c48261034a3f1427c812502e21dbc309847325150b667e283890a0643ec27980bd0b52228a16ac489271d015e10780571c6506de8a780190712140c0db8ebc85a7364c169838904c20ed40d2810d07990b4e1c482611d96364c0d280cf049d01ce7f58072859f0b3c00c8a0a813b006404e42cf800e26fa0d9c019036d05960b2817e81f703ec0d942c7859e026a07dc2d501f508ee00c80e1036e05020f1c23b01520fc4083405f83c60b1c02f42cf85a20b3c692409b9b6e026c1698cf2859b006450842c98032285a160c1d50b550afe14283770ce60e7467888250a4e23ba10fc2ff27da087a15ec0d31e26177a0d2cfc50712069405e42bb805a040c34c81f083471dbc0d1400d801a1cf215bc00d0c8d0ad600683e484470034111406f801a01ba0e7c00d039d0176006805c828700340a14275801a09d2158c00d0685077600681dc803f003400f4093801a024a152c00d079d)) (q (ReplayFast.packedGroup 6 0x54c00383db0ffe030c1508279024a03f61bb80be80930a3c12280fd0092082409e82d7091e0e9408580070ffe50bc150883b024a22dc06b80be84b305ec119c34f0215082602482e901f9012607e85d7009202c445140fd83aa0a3c122817b009208cc14580b504b208040fe8209018e395407e8e5718b23814355834f00063c5c143420980e201f4104804484b3075411980b505160a3c122817b0bae0704131819905b60b3c1d28001069e0b34184854f0cea0bb405d80c501ca09641624263838201d40d88259834a0062119c13f008a00ac0fb81fd086e08ea096c3a50d2204b2104c0e10239060e275818283eb0ff426f840083d310cc9fe41e58162160a0edc1b10055072e245848303e507263e587c710c61fec2c781d0835706ac1d2401f803e098a0ddc01f0649032e00f80ca818f007c06341ad803e0c520bac01f0935059e00f859282a7007c3784147803e051a053c01f014d000e00f80028287007c5434115803e2712085c01f063903e600f8a9681e7396c72b86991cb903c662a80f117ed03b614681d904a103ae02c808081cf153c17640df840a0a2c24482f51ca502c619685150571025623e80f880d3122403692b680cf04fc015404f86d60b1a01ac5851afa12241964029874a12240148069047a089411a803500ce081c0f78205012a02c40f28c93191632c402782c3039502c634d8c9d04d6324204ac14317ad00d61d2802900d2089411e80eb006a0254058869b0d3e09bc6f740b1980e1a94601409583de02545f7826917d501a61d28283005201a4075803517ea1a6c5f9921f04de2fb2034c3a509120a0c014806719561a6c654921f192e09ac64681e91912234c2218ca280cf00a41d280670d461a6c34f8ca7047a331a033c029074a332435586a5195608f46664035805203b401a80671c5a0e940f6823d044a01a43528dd304d237c2034cdd504d237ca033c20701da38b201ac0ed005211dc1d2869b0d3e00d490f823d00ce07d48874067a43e09bc6ec4035806a02c40fa8258806b07b410382251ba209a46f74029874a12240148069006a03b407380670d361a7c06f8c63040e314206fc0f3189e037c1008c4b11a630da079c1ed044e081c61d82691885019e07380ed074a314c0f68207187a3194352826918d2089c622403588ee0e9400f802900d200d460f80f3195607e41038c8b19921a942db8ccd0762089c0ed4035874a1a6c66783a50d3e1a8c23b8489005201a401a8ca701be080465188d3191100d61d281ed044e081c0ed826b191d00a61d2847701e203ac01a80670d361a7c60e8c1b044e07bc014826b182101a61d281530d361a7c08580e700d22f145e1822703de04541348bba82170e9434f869b02162f3c5ea8bd3044e07bc08a826b1795054e5e380e717ad050e34d8bd4822b2ef40738bcc81f70c2c16440f9890e07ca06ac0d5056503d609e813e80870fcc619402b808600ac07a83a501f6050a045c07d00e900ae045802b21ca0b341458043005635f424580f8811700ac021808b01f30e9407c8142811735f407a808b09160a2a07ac043005600fc119408b805643940b74043805643946be8043074a1224242801f05e60a041458d4e808700ac8728277048a036c6be824d1b0e1ddc6c58043052611f4243811503e6107c0b3801f256609b4179834f02f5010e385802b82a600ac1d28175011634d4021824d1b0d022e6a78d7d04022f9c07a830e808705d432082b502a600ac1d280fb0c120f346a780db1afa07240da8251008635e41f88be70412357c15b82c3003e0cc2021c08b16fe2df46be80430572157c05a843101ea03b45f38c871ed20ac20bac02b05bd054e0158143874a093414686cc80570a3c1508245028605d401584db1b0e054c2f2864505f207ec10381ef1a6a2f9c69d804f035900ae150814302ea35f40158d4f0d4636242f282f9037634d44698d790886037c1a241bb8402090c1a2402b85a206ec6bc80db03f6081c1028d3517ce357c161802a85a3122414541bb888630d406f8be701e20a2a0bacb7f16fa35f41198d830d4a1a7c30085fd1b0e36240ba8d410376110c61a8237068234d20ddcd7905de07e41a34143854235f40a182331b061a9430085fd1b0e360c222843f186a35e41778031078607e44178d350fee1c320a1c24501b60a846be81431b12136c3518d4f03de34ec0dd85e30abe111421f8c351af20ee40188349222608dc1138d8b1a6a35042e082d10dbe18ac90a434985f207ec1a3c8d31a69050e2f282f90abe050c222843f1af2234c69a81fb04020d160a080748287091406d8d7d1b0e054c3bb82070516362c5f38ef301e2050c1c98c34863f036c2e285c7063d0be634b8d7d09124aa42e285c905f2361a1a1c1b50886091a1a0c01f07610cf600f835486631fcca2e432f8d9a0e92194c0fb07490c7e6c387771b1502c605886c707490c6e1748328858f107c16342f98c820be2187c0b500e90c1e12683a48603174c15c42f9816a112a16fc28d07490a9606a82a4858f0cdc23740e181c2549a0d9c0e1058d036607080d8827f03840d9412b81c204fa03ac12b00e906660cc807480fb01f403a40b5816a01d216dc4a900e90b5e2538074859f124c03a410d821a01d208cc11900e904860908074821f043c03a4109821201d208ec11d00e9) (q (ReplayFast.packedGroup 6 0xe9400f823104ca53da035c24502f60d3c023830908ae0b32025c2450c02012c150832104b1012e09186a10431000600182cf05b6000432083a50bf20b5c23b8199072e091408d801f00464aac42b88830d5a19d4065402385020b3200fc2450d6621f444388371f5e3f6495582cd03e650d406b816906460b9c07c4001851602d412881d500060b6c16780b502fa183c128801f00121b9c16b8199051e008c98c8251040205ec0be860f03fe45ec000805f028a0b8c1518e5c804709140bd85cb05424aa43728f7903fe01aa00fc003001202d437382cf05b606641478245003e172c0ff828b02fa183c011817b00960a8495486e51ef201ae23081451d59012e30681ff0b96060c0a8402383aa007e05a82aa80070a2c05a807d013e000c011855b0b12043c00f869104e63cec15e8049020a083a00fc003016a008c08785cf0146228c86780a5018602c4957801e8047000c024807503b5000e03e80b5013e112c1d380230096000c348868d01a6033c1be83188007027c03e804b00460e94001837d00d5012e011807d016a027c2ad80a308920df420f8691028a3a2a011c0b5029e01f404f83a50096091c045856d0ab63da420f8691028a38b401180ca8117012c03e82af00eb027c03e80b500061a4414e80cf01a5000e04f807d000601d406785de80eb0e940a28e2d02763a7a025c0b50896012c122809f00fa000c11680cd01160abc1008074819b01f405182ae813f02d404e407d80fa0e2405a809e8147069ca05409f821e0e840d1407d813e02d408783a100fa068a04fc13d03b50276126810e80fb01f40ed408b80920e9404f80a303aa05ec1a782cd090a37b404e825303ce373a03ec0b5021e0e841d383a504ea000c451812509de0a84300807d048e012418694af08e6022c0bb407d80060e9409282a10c02228c27780b50ab6043c03e8193085e107c045c103013e3a6423d80ca80fb02d413a810f07420e9c07f404b872e043a00fd311024d000e05a828b021e022c21f831b00061dbc00180b50516043c03e83a1074e09d40bb40038116012403e82d9016a0a2c087824d074a0e5c1228145009631b474f8db5003e0d3c001408b80fa0b6405a828b021e09341d283a1074e09d4a5782e102ee051404580e90502007a03ac127032a01d2045c07d05b202d4145810f049a0514716407d816a0a2c087824d0116156c196807d029e11242a2841f0166040c152407d81160cb405a828b021e09340668ff1020601f406a40cd816a0a2c087842f02be022c19682eb0ab6093497283a1074e09d41638337019a041415982cb0bca0bc2045c0b50516043c126815b058e033c0d8808a82b70a2c05a810300fa0bbc02492f106850536024833e823717947f84103849e4f2c2f2811b1fe2053422540a38146040c3558106829f14d429e8448821f043c225414d8092056209dc47b090a0a0417d409f813e389a088c24d0d91043e0248250812f086c04b400380064bdc3e540ef85b207ca04bc2cb012d030e36581aa80d73a2c70a86a31d09013607780e30221011e33a83088013011c00482e8808f042c0878009030e064402480c30422011c09f8435042e0a341d2813b17c635bc6b68d310d3235c40398c7f009a01aa09dc009008e085c14683a508ee05bc09d885123ca0584117413b9df63ebc9078edb01a20e2405f410f86de042a075c2d30541030e085804701860dbc09f8d72818704541b68311008e10d410b828d074a09f423b810b073a20947ec82bf26a615f405f82450a960a7a05cc30501d502ae19981b480bb01740c680e304fd026e97a8184811b023400a816d0101024e7438e8b0d323a22023c1990013012400480470232048421a8250808f0024061813e801301240498009008e030c02481dd022a10d415083a50c02144c23b83c10156084c04d824500ca4a2441a81f48157144c1e086dd2029026e15083a50c02084c122800101364e0c0bd820505fd00260248009086a10dc0ac4009829e08740e280ab008e030c024813b001200f4087842903ba0f541e9828b036602040a680b90642096c3068286817305ec1479457017105361608292821f01240a6815b021e07720adc1710ae643a40cf84fb067207a20a6c1710ae604ec10e81c5008e030c02481b3086610a40ee83d505e205341f1815b08ce43a40cf84fb1ed1056e30685730bee07ac95c817b05fe1c0417b84e5067504ee02480470276056c0ce817a82b7056c144419d808e09bc160415b855a4af40ad413b82760674199951504f1067605c817b04de0bf209dc1c7066604ea055c049086a067405582ab851609420cec00b086a004c024843702b2023c0ce429382b605ea143c049275a08420cec0e103390a1692e82a0833b321c5f380e31869053e0248093851a0772023c049086a10cc023843704360562023c06d008e10d40618049086e10a40ee828b051a05640e281b30ade024c0e38079033a3da2049c1b30ade05640498467010200540a78f691d9609e61be8d72829f12ec0a740938ade05648a9809316fa0cea049c3a5048a0aac0bd83a9040608141908093054218049c1427798ce332c0718c048187030c138426f8e0e0c02135c08f04c7014406c421780920772061c10b05ae012421a843702b2085c2478477018508260178153a496029a061c2850d2e) (ReplayFast.packedGroup 6 0x361c69a807f1b1101760058001027e02dc16f804300ab038402a80510419001e05f8375000d016604e83a480af04441d2404ba8820e92014c6970051011e34b8144808705ac1d2403b8d2e1982018c6971a2900b634b8f22804b0b741d240238d2e3b8200fc6bd0749007635d83a480371ad41d240198cfe0e9200bc6970d19004e36483a4801f184c1d2400d8d820e92005c00d00160e84076400d801a002c1d08595000207640ac8679001e0ba40df92e71f8a01aa007c00b001e171c00683a103b205642ca867900120004009826b25ce53dc7e281448027002c00785c7001a0e840ec81590b2a19e400481cf048a1b9c000848f00263b2c8bd83130031004e1d282bb02b2094423b8013040603cc462879100e20e3c0494013874a0024a7b827b0d3204fc6c1400f801600341d081d902b209442ca86790012073c12280010bb2081c07b831f1f363b2c007848f027d003e23b8056801b002400583a10c660ef4000800d04a2004c007855b05d2123c0e782450b2a02cc00b85c7040e01740114017848a0e9415d804b1daa06ec3c7834f028a05ec1ab8326801f000409f800e8027003c07a8000801f00240068d79005a30d2006c1d900170004032800d001606fc009400b8036002c0068065001e0024000801f08ce020400b805100b6050400e80250dce056410e817704720df41028d7306660322012c0010282089c04d401f803612441d28065001200ec00e8047044e016400f8c0f185209a461381ed03de010c5dc401f800200946948c75003e07b469340258062170c0dc83410fee31dc3e6802480b300046408c311a6634fc071834117ca17fc1038d74808f006c248803b003a01940048c35008e32046bb8d330106082494e404780ca00b60188d35190e011c0dc401d801208dc11086e7077a016200dc00d00ca0004009d2e71daa321a005c00d0002004c005801b003a108c01692e7012d00b600e800b0026019400484910596086c01d80590dce08dc6bc8c351a6a00b46a04059892215bc01d807500ca0684098805902b207dc0ea82e304820a640bd405980ca002411b818916aa2ddc5c2802d16d900ee0398000801b00ec0328059001a00ec2488001074a019461a8be701c6321c23381671b11003601d849100ee0e940df8065001207e41038d79186a00346c18d350062089c3868d870fee1a643e68d89014e119c0418c8680ef000401d849100e70e9414180651a9d01660bc846709ad00ee032800100760e941418d4f007601cc02c8159017a07dc0ea81450d22031c72e40598002003c032803b00ee0884047805900d501ce0398227017901de03b8001001e019401d81b3001243a427a85010452081401f80eb030101de000800f00ca00ec0d9800901ba045c03d81f900ee01f41de863302b2066c0e285030436065a03ec06503f201dc0bc807280ef00041358159017a01ca01dc065001200040b5824d077a0a34128817d028209ac01d819b02c60382039c00f000209341d2806b050608dc03940758012073a02cd01f02f2016406c4073828a16fa038d2f5059a062c2a7918c80d70024000814503661a4474988d31b690196007813f0001003e0048477000204f4174848f074a003c02b81250542180403282772552167c2d285e501fd019609e82e9000211dc004848f001e015c0db92e680af0e9414181450d2231b4a7b8c0b1d26038c2fc83eb0f7a001a026c7ff000d003e02b83a70c82019409e83a5091e0ba40008283001e013415085130c02109c003405785d20004035855b0012113c210919f027a123c02b406b8402081c1284057801e0e941418263009606ec02682a10c02389c10183171cad0136092851d0656051434881331c59012e1d28ccb0096180419a86908097333c665869919a1003e00b800f01c1011e0418152805b170c1a040258106029a011c04d0151007e5ed8c7501c63092006cd831a6a350461a80038bfe0d02000c00300020e5c2b180b50012003200cc2850749000600c800305b60b3c02b801f00060b3c16d828b018207142b88019000202d4128876f0436008c072820f00e6135c9684023800601c403b82cb004a13040c4401f8032000400182db074a0664142828b03aa091400c800100060b6c1d282d7059e066400f80b5005a039405d80470cde353c06580e70045011e2d183a4805b007c00182db074a006400081fd018e350c6ac86a71ab5007e3b781c10ae20064001843d0ba2007c07281fd007601c41d3802d05960622016d4950295007e0018109086a0064000823903310066000800305b60b5c16781990232047408681210012007c01681d703aa0a3c023822d003202f40d84019803e000c16b8018808f09140bd8275074a05f4023812303520d3c34c877904360c2416682ed00ea04b2023c3a50d4e09ea016c01f0006002408c812104ea043408e800105b60e9416b82cf033211dc0168047045a012c147824503aa05ec035834f04361a743bc8309059a04b417681d700eb031404882c48097000c00081211c4d011e001819905b60b3c16b80010242389c090811902fa19041d284770502032c011804702e61ab2016c123029200b412b8112805b0e94116802d21a6097411f401f80060b5c0cc82db074a000408e810d024200240608215059e083c869811904a20e5c025864108ee)))) (q (q (ReplayFast.packedGroup 5 0x2400091c90d2a05fc0da85a700c60d9412280950abe0b8c1334021800a0ca2005c00900ad001600080050912002400582c705c2072a005c0210016000401192d5017a4b9a011c00100420a4400580050912122c011800102e214ec002848900120c6c0ed4023a5ae179400480230062005c79d802d007605740d0802f1dae018c0da8f9b16f900be1b6828f048a17e42ad814301f20eac01f82a08047107c0048001017a1dbc34380230ab64bd401540238bca00242a482f1201e495a010c00500021224245848300120082005c001000a1224241848b0012002c010c2e101dd002e010800b00120124116844a8017000400284890bca008c20f821d002e008410d81c5001200bc0b8808900161bb40f0815f0ab600e42258227047500be0008283051e09142448009058e122c0408051005e089c686803f25ea06b4150402f81e20002010c21b043a071400080050912002405b8225243e08ac010802f0bca005c01182c70016020402d820a8017000400284890012002c027402f801204e2010c001000a1224004802105b207340144021845608740e28001000a122400485e5002e008c163803712b6002e14d8089026e0782002c043005e002c1478021046a009c0bd8225047a09140048e9d1b5e37b4133864305ca347c01989590fde1fd43fd87d9037a00140a340438042002472a8e3b060607bc6e7402f8012041a013c009020e002472a8009058636ba010c009003a0002005c0090002002c00ec2831c41002e0058009029a089c0048c611b5e37b40838e5502ea021401782c30391002e004810f0002112c0248159043a172438b86c304aa0a3c122800b007e183412d817b00d2037c12582f50eee0552005c28f048a0024133800908960124147800b02f63d0c95b400b851e0914004810f0002112c0248207055a3a746308c011b5e041c6be8e550c8a009c07181d1198a1fd47cd881904920cf2004c0090542007413882e9091e013400040078506001c1504009803a09c4247800b051e10f421680b70012000428e81250506011c96a8e2d044a08d401083210522087c38281df04da097c31f4021a5aa011c122817b02160d3c0f8401d800204fc000800b00420074147843d048a036c6c38779022a3efc06840218522002c000802104fa0a3c1228099016e02bc23b81150a9e479c05d8078804300745a18000803b002c02182df016e000409f8055000204fc02e80430012007411c81ff008900760058001027e10f4010801d1b0e34d46c48be70c460282010c001027e01740bd8043051e0914004823300410176005843d0086002400082ad03aa04fc02e8239003a) (ReplayFast.packedGroup 4 0x502c00a818f1f36156c05e811f035e001c2a183210251001e138855b0002001c18d4019801a156c11e80af016e002400090b7003216542d283e30162007438d8585098217b40cb812a8033003400c84c10522007200cc00d0012006400e940b1f36098200ec55b016e0024000836b0256162200cc00d000208f485b856d011a19b400c82710ab6001400480010076006e09282a105aa0c6a00cc0a50019004e006823d015e02dc0048001038618c409a80b9216e1304030856d0b2a02c47a4400b827e002a008c00104e2019a007c12b00690016002800d0ab6081418d827100120004244801c801b0024033800080170024015400580160014138800903b5002e00282df000a0c1c0028009002605c4006800b03820014004804b0b96097c03180250ae60064097800f008219b4302813102ca090415382a902f60804027805f03c5003e004805880170014004800d009605c40008307056a0944012800b003202dc007805300de0184194820b25420382007c2b50022088c055836b0201002e002800a801b00140078021001609c414780090002003400d8049048a025474e8daf1d3e009c133862300da074c68f401b84e2000404a8009001a07ec74e8daf1d3e3a3c01380ac801f0014010800f003e006c2f28271056a06940b88573051e)) (q (ReplayFast.packedGroup 3 0xe0038005001200042448e8118ba37940018da8801f001c68683a7002e005411380bd001d005600480070ab6107c2248049000a01841074007801200140038015060e0cba00ac0010506001c00280090002389c71086a5091238ac12184431b22234c70c4007801a156c004800721fa0034007800704e2089411e8235002a00640048005052e0a3c1228001017a00a402382951b5a37ac74d81bb010e190c1a792e103790066006800f000e02bc05b90fb04c20c1200ac0130019003e138855b0012003c000401384e2156c00280090002006c96a4007801a089411a80af000a002400080130032098c97391e90422) (q (ReplayFast.packedGroup 2 0x53411385ff1b5e0d046f640038002002c009855b000e34340018009083e112401e83a103c9000e00480070ab6107c2248049000a003c2f880d30b12083c7cd80071a1a0014004855b083e1124024800f0be2083c1138689000603f408540038012001c2ad841f08920124002800101f6000c235832d0565) (ReplayFast.packedGroup 0 0x48011000600342ad831b0002122400380050012030c0ab8c611d32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32336 : (runProg 6 (evenMask 217) (s32336,get4 s32336 0) p32336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h23 h27 h64 h76 h78 h84 h87 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),(R (R Z4986 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,(R (R Z6873 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2645,Z7643,Z2645,Z2645⟩⟩,⟨⟨Z194,Z3828,Z194,Z194⟩,⟨(R u23 Z1210 23),(R Z5173 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2058,(R Z7061 u16 16),Z2058,Z2058⟩,⟨Z2818,Z7803,Z2818,Z2818⟩⟩,⟨⟨Z382,(R (R Z4106 u12 12) u76 76),Z382,Z382⟩,⟨(R u27 Z1361 27),Z5624,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2239 107),(R (R Z7237 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2985⟩,⟨⟨(R Z697 u16 16),(R (R Z4750 u12 12) u76 76),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u23 Z1592 23),(R (R Z6346 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2479,(R Z7389 u16 16),Z2479,Z2479⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1122,(R (R Z5025 u12 12) u76 76),Z1122,Z1122⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6901 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2675,(R (R Z7677 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R Z269 u38 38),Z3866,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u27 Z1257 27),(R Z5191 u78 78),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u102 Z2087 102),(R (R Z7106 u64 64) u128 128),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2847,(R (R Z7842 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z399,(R Z4168 u78 78),Z399,Z399⟩,⟨(R u84 Z1454 84),Z5758,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2294 u76 76),(R (R Z7286 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z775,Z4835,Z775,Z775⟩,⟨Z1654,(R (R Z6626 u64 64) u128 128),Z1654,Z1654⟩,⟨(R u113 Z2512 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,(R (R Z5048 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u102 Z1987 102),Z6965,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2734,(R (R Z7732 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z309,(R (R Z3975 u12 12) u76 76),Z309,Z309⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7157 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2879⟩,⟨⟨Z476,Z4468,Z476,Z476⟩,⟨(R u93 Z1514 93),Z5786,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3080⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z6723,Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z7508,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1156 23),(R (R Z5093 u22 22) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2025,(R (R Z7026 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2775,Z7774,Z2775,Z2775⟩⟩,⟨⟨Z353,(R (R (R Z4062 u12 12) u22 22) u76 76),Z353,Z353⟩,⟨Z1341,(R Z5493 u22 22),Z1341,Z1341⟩,⟨(R u43 Z2213 43),(R Z7179 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2953⟩,⟨⟨(R u107 Z551 107),Z4704,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1554 93),Z6194,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2361 109),(R Z7362 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z4935 u12 12) u76 76),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u107 Z1819 107),(R Z6770 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z7600,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1035 84),(R (R Z4990 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1876,(R (R Z6880 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u84 Z2661 84),Z7653,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3833,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1238 84),(R Z5179 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2068,Z7070,Z2068,Z2068⟩,⟨Z2830,(R (R Z7814 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z386,(R (R Z4112 u12 12) u76 76),Z386,Z386⟩,⟨(R u27 Z1382 27),Z5643,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u43 Z2243 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2989⟩,⟨⟨(R Z748 u16 16),(R Z4767 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1614 93),(R (R Z6490 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2485 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R (R Z5036 u12 12) u76 76),Z1126,Z1126⟩,⟨(R u102 Z1970 102),(R Z6919 u16 16),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2688 49),Z7682,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3875,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u93 Z1299 93),(R Z5218 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u102 Z2091 102),Z7114,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2856,(R (R Z7848 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z404,(R Z4184 u78 78),Z404,Z404⟩,⟨(R u93 Z1494 93),Z5773,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2301 45),(R Z7294 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z813,Z4864,Z813,Z813⟩,⟨Z1665,Z6676,Z1665,Z1665⟩,⟨(R u113 Z2516 113),Z7462,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,(R (R Z5052 u12 12) u76 76),Z1143,Z1143⟩,⟨(R u102 Z1991 102),Z6974,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R (R Z2757 u22 22) u38 38),Z7738,(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨Z330,Z3983,Z330,Z330⟩,⟨Z1321,Z5306,Z1321,Z1321⟩,⟨Z2177,Z7164,Z2177,Z2177⟩,(R Z2890 u128 128)⟩,⟨⟨Z495,Z4575,Z495,Z495⟩,⟨(R u93 Z1518 93),Z5858,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2328 109),(R Z7338 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3094⟩,⟨⟨Z883,(R (R (R Z4918 u12 12) u76 76) u78 78),Z883,Z883⟩,⟨(R u102 Z1769 102),(R Z6732 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2551 113),Z7534,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3373⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1160 23),(R Z5126 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2038,Z7031,Z2038,Z2038⟩,⟨(R u102 Z2779 102),Z7782,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z359,(R (R Z4072 u12 12) u76 76),Z359,Z359⟩,⟨Z1345,(R Z5502 u22 22),Z1345,Z1345⟩,⟨(R u43 Z2223 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2962⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1563,(R (R Z6230 u64 64) u128 128),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7368 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4957 u12 12) u22 22) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,Z6793,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1039 84),(R (R Z5016 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1884,Z6887,Z1884,Z1884⟩,⟨Z2665,Z7661,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1242,(R Z5183 u78 78),Z1242,Z1242⟩,⟨(R u102 Z2078 102),Z7091,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R Z2837 u87 87),(R (R Z7829 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z390,(R (R Z4116 u12 12) u76 76),Z390,Z390⟩,⟨Z1413,Z5647,Z1413,Z1413⟩,⟨(R u43 Z2248 43),(R (R Z7256 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2993⟩,⟨⟨Z755,Z4782,Z755,Z755⟩,⟨Z1627,(R (R Z6566 u64 64) u128 128),Z1627,Z1627⟩,⟨(R u49 Z2495 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,(R (R Z5040 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u102 Z1976 102),(R Z6925 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2713 113),Z7688,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨Z1309,Z5244,Z1309,Z1309⟩,⟨Z2095,Z7134,Z2095,Z2095⟩,(R Z2865 u64 64)⟩,⟨⟨Z429,(R Z4318 u22 22),Z429,Z429⟩,⟨(R u93 Z1499 93),Z5777,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2311 45),(R Z7299 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3052⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4898,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R Z1674 u128 128),(R (R Z6698 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2523 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1147,(R (R Z5056 u12 12) u76 76),Z1147,Z1147⟩,⟨(R u102 Z1995 102),Z6978,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2764,(R (R Z7753 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z341,Z4032,Z341,Z341⟩,⟨Z1325,(R Z5437 u22 22),Z1325,Z1325⟩,⟨Z2200,(R (R Z7171 u64 64) u128 128),Z2200,Z2200⟩,Z2916⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4600,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1535,Z6022,Z1535,Z1535⟩,⟨(R u45 Z2333 45),(R Z7343 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3102⟩,⟨⟨(R Z907 u20 20),(R (R Z4924 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u102 Z1774 102),Z6740,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2555 113),Z7557,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3810,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u23 Z1165 23),(R Z5153 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2046,Z7045,Z2046,Z2046⟩,⟨Z2795,Z7787,Z2795,Z2795⟩⟩,⟨⟨Z366,(R (R Z4096 u12 12) u76 76),Z366,Z366⟩,⟨Z1349,Z5608,Z1349,Z1349⟩,⟨(R u107 Z2228 107),Z7200,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2973⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4741 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u27 Z1578 27),(R Z6246 u16 16),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7374 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z4962 u12 12) u22 22) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1850,Z6820,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z7624,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z5020 u12 12) u76 76),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1888,Z6895,Z1888,Z1888⟩,⟨Z2671,(R (R Z7672 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u84 Z1246 84),(R Z5187 u78 78),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2083,Z7101,Z2083,Z2083⟩,⟨Z2841,(R (R Z7836 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z394,(R (R Z4120 u12 12) u76 76),Z394,Z394⟩,⟨Z1426,Z5754,Z1426,Z1426⟩,⟨(R u107 Z2271 107),Z7270,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2997⟩,⟨⟨Z767,(R Z4809 u22 22),Z767,Z767⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6597 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1135,(R (R Z5044 u12 12) u76 76),Z1135,Z1135⟩,⟨(R u102 Z1983 102),(R (R Z6945 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2720 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3885,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1313,Z5272,Z1313,Z1313⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7144 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2870⟩,⟨⟨(R u65 Z446 65),(R Z4368 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1507 93),Z5782,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2316 109),(R Z7312 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4906 u12 12) u22 22) u76 76) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6715 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),Z7489,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1152 23),(R Z5069 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2018,(R (R Z7000 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2771,Z7764,Z2771,Z2771⟩⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4052 u12 12) u76 76) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1335,(R Z5442 u22 22),Z1335,Z1335⟩,⟨Z2204,(R Z7175 u16 16),Z2204,Z2204⟩,(R u113 Z2937 113)⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨(R u93 Z1547 93),Z6094,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2356 109),(R Z7357 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u84 Z922 84),(R (R Z4931 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1784,(R (R Z6747 u64 64) u128 128),Z1784,Z1784⟩,⟨Z2574,Z7573,Z2574,Z2574⟩,Z3417⟩⟩,⟨⟨⟨Z180,Z3817,Z180,Z180⟩,⟨(R u23 Z1172 23),(R Z5158 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2054,(R Z7056 u16 16),Z2054,Z2054⟩,⟨(R u23 Z2805 23),Z7792,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4102 u12 12) u76 76),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1355,Z5613,Z1355,Z1355⟩,⟨(R u107 Z2233 107),Z7227,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2979⟩,⟨⟨(R Z692 u16 16),(R (R Z4746 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1582,(R Z6274 u16 16),Z1582,Z1582⟩,⟨(R Z2457 u16 16),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3178⟩,⟨⟨(R u84 Z1027 84),(R (R Z4981 u12 12) u76 76),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1858,(R (R Z6847 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2628,Z7633,Z2628,Z2628⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1032 84),(R (R Z4987 u12 12) u76 76),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1866,Z6875,Z1866,Z1866⟩,⟨(R Z2650 u20 20),Z7644,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1211 23),(R Z5174 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2059,(R Z7064 u16 16),Z2059,Z2059⟩,⟨Z2819,Z7805,Z2819,Z2819⟩⟩,⟨⟨Z383,(R (R Z4107 u12 12) u76 76),Z383,Z383⟩,⟨(R u27 Z1362 27),Z5634,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2240 107),Z7238,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2986⟩,⟨⟨Z724,(R Z4755 u78 78),Z724,Z724⟩,⟨(R u93 Z1601 93),(R (R Z6348 u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2482 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R (R Z5026 u12 12) u76 76),Z1123,Z1123⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u49 Z2682 49),Z7678,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3868,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1279 u29 29),(R Z5209 u22 22),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u102 Z2088 102),Z7111,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2850,Z7843,Z2850,Z2850⟩⟩,⟨⟨Z400,(R Z4170 u78 78),Z400,Z400⟩,⟨(R u84 Z1457 84),Z5769,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2298 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z776,Z4859,Z776,Z776⟩,⟨Z1657,(R (R Z6652 u64 64) u128 128),Z1657,Z1657⟩,⟨(R u113 Z2513 113),Z7457,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R (R Z5049 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u102 Z1988 102),Z6966,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2736,Z7733,Z2736,Z2736⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z3976 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1318,Z5298,Z1318,Z1318⟩,⟨Z2155,Z7160,Z2155,Z2155⟩,Z2885⟩,⟨⟨Z477,Z4568,Z477,Z477⟩,⟨(R u93 Z1515 93),Z5852,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2325 109),(R Z7333 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3082⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1754 u38 38),Z6726,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2532 49),Z7509,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3357⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,⟨(R u23 Z1157 23),(R (R Z5096 u22 22) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2028,Z7027,Z2028,Z2028⟩,⟨(R u102 Z2776 102),(R (R Z7775 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z354,(R (R (R Z4063 u12 12) u22 22) u76 76),Z354,Z354⟩,⟨Z1342,(R Z5496 u22 22),Z1342,Z1342⟩,⟨(R u43 Z2214 43),(R Z7183 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2958⟩,⟨⟨(R u107 Z556 107),Z4708,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1556,Z6198,Z1556,Z1556⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7363 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u84 Z1016 84),(R (R Z4936 u12 12) u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u107 Z1827 107),(R Z6771 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1036 84),(R (R Z5012 u12 12) u76 76),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1877,(R (R Z6882 u64 64) u128 128),Z1877,Z1877⟩,⟨Z2662,Z7655,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z226 65),Z3837,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1239 84),(R Z5180 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2069,Z7079,Z2069,Z2069⟩,⟨Z2834,(R (R Z7816 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z387,(R (R Z4113 u12 12) u76 76),Z387,Z387⟩,⟨(R u27 Z1383 27),Z5644,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2244 43),Z7248,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2990⟩,⟨⟨(R Z749 u16 16),Z4771,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z6532 u64 64) u128 128),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R Z2486 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3204⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z5037 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u102 Z1972 102),(R Z6920 u16 16),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2694 49),(R (R Z7684 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨(R Z1304 u91 91),(R Z5219 u22 22),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2092,Z7115,Z2092,Z2092⟩,⟨Z2859,(R (R Z7850 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z405,(R Z4188 u78 78),Z405,Z405⟩,⟨(R u93 Z1495 93),Z5774,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),(R Z7295 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z823,Z4866,Z823,Z823⟩,⟨Z1668,Z6682,Z1668,Z1668⟩,⟨(R u113 Z2518 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨Z1144,(R (R Z5053 u12 12) u76 76),Z1144,Z1144⟩,⟨(R u102 Z1992 102),Z6975,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R (R Z2760 u22 22) u38 38),Z7739,(R (R Z2760 u22 22) u38 38),(R (R Z2760 u22 22) u38 38)⟩⟩,⟨⟨Z331,Z4010,Z331,Z331⟩,⟨Z1322,Z5309,Z1322,Z1322⟩,⟨Z2178,(R (R Z7166 u64 64) u128 128),Z2178,Z2178⟩,(R Z2891 u128 128)⟩,⟨⟨Z505,Z4576,Z505,Z505⟩,⟨Z1519,Z5859,Z1519,Z1519⟩,⟨Z2329,(R Z7339 u16 16),Z2329,Z2329⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R (R Z4919 u12 12) u76 76) u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u102 Z1770 102),Z6734,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2552 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3795,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u23 Z1161 23),(R Z5150 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2041,(R (R Z7033 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u102 Z2780 102),Z7783,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z360,(R (R Z4082 u12 12) u76 76),Z360,Z360⟩,⟨Z1346,(R Z5503 u22 22),Z1346,Z1346⟩,⟨(R u43 Z2224 43),Z7191,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2965⟩,⟨⟨(R u45 Z625 45),(R (R Z4734 u12 12) u76 76),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1571 u78 78),(R (R Z6232 u64 64) u128 128),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z4959 u12 12) u22 22) u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1841,Z6803,Z1841,Z1841⟩,⟨(R u113 Z2605 113),Z7620,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1040 84),(R (R Z5017 u12 12) u76 76),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1885,Z6888,Z1885,Z1885⟩,⟨(R u84 Z2667 84),Z7665,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1243,(R Z5184 u78 78),Z1243,Z1243⟩,⟨(R u102 Z2079 102),Z7092,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R Z2838 u87 87),(R (R Z7831 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z391,(R (R Z4117 u12 12) u76 76),Z391,Z391⟩,⟨(R u27 Z1414 27),Z5649,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2250 43),Z7262,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2994⟩,⟨⟨Z756,Z4783,Z756,Z756⟩,⟨Z1630,(R (R Z6568 u64 64) u128 128),Z1630,Z1630⟩,⟨(R u49 Z2505 49),Z7434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,(R (R Z5041 u12 12) u76 76),Z1132,Z1132⟩,⟨(R u102 Z1980 102),(R Z6927 u16 16),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u113 Z2714 113),Z7695,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3882,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1310,Z5245,Z1310,Z1310⟩,⟨Z2100,(R (R Z7136 u64 64) u128 128),Z2100,Z2100⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4350 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1503 93),Z5779,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2312 45),(R Z7300 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3067⟩,⟨⟨(R Z827 u78 78),Z4899,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1675 u128 128),(R (R Z6710 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2524 49),Z7484,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1149 23),(R Z5063 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1996,Z6979,Z1996,Z1996⟩,⟨(R u102 Z2768 102),Z7757,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z344,Z4036,Z344,Z344⟩,⟨Z1326,(R Z5438 u22 22),Z1326,Z1326⟩,⟨Z2201,(R (R Z7172 u64 64) u128 128),Z2201,Z2201⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z509 u76 76),Z4608,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1538,(R (R Z6026 u64 64) u128 128),Z1538,Z1538⟩,⟨(R u45 Z2335 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z908 u22 22),(R (R Z4927 u12 12) u76 76),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u102 Z1775 102),Z6743,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2556 113),Z7558,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩⟩,⟨⟨⟨Z174,Z3811,Z174,Z174⟩,⟨(R u23 Z1166 23),(R Z5154 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2047,(R (R Z7052 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u23 Z2796 23),Z7788,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z369,(R (R Z4098 u12 12) u76 76),Z369,Z369⟩,⟨Z1350,Z5610,Z1350,Z1350⟩,⟨(R u107 Z2229 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2975⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4742 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u27 Z1579 27),(R Z6250 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z4963 u12 12) u22 22) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1853,Z6825,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7627,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1889,Z6896,Z1889,Z1889⟩,⟨(R u84 Z2672 84),Z7673,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z249,Z3862,Z249,Z249⟩,⟨Z1247,(R Z5188 u78 78),Z1247,Z1247⟩,⟨Z2084,Z7102,Z2084,Z2084⟩,⟨Z2843,Z7837,Z2843,Z2843⟩⟩,⟨⟨Z396,(R Z4152 u78 78),Z396,Z396⟩,⟨(R (R Z1439 u12 12) u20 20),Z5755,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u107 Z2273 107),(R (R Z7271 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2998⟩,⟨⟨Z772,(R Z4810 u22 22),Z772,Z772⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6598 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z7444,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1136,(R (R Z5045 u12 12) u76 76),Z1136,Z1136⟩,⟨(R u102 Z1984 102),Z6954,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2725 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1314,Z5273,Z1314,Z1314⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7146,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2872⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨(R u93 Z1509 93),Z5783,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3076⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6717,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1153 23),(R Z5070 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2020,(R (R Z7008 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u102 Z2772 102),(R (R Z7765 u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4054 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1336,(R Z5480 u22 22),Z1336,Z1336⟩,⟨Z2205,(R Z7176 u16 16),Z2205,Z2205⟩,Z2942⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4688,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1549 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7358 u16 16),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z934,(R (R Z4932 u12 12) u76 76),Z934,Z934⟩,⟨(R u43 Z1789 43),(R Z6764 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R (R Z7577 u64 64) u128 128),Z2575,Z2575⟩,Z3451⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3823,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u23 Z1173 23),(R Z5160 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2055,(R Z7058 u16 16),Z2055,Z2055⟩,⟨(R u23 Z2807 23),(R (R Z7793 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4103 u12 12) u76 76),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1357,Z5614,Z1357,Z1357⟩,⟨(R u107 Z2234 107),Z7228,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2982⟩,⟨⟨(R Z693 u16 16),(R (R Z4747 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z6278 u16 16),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7385 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1028 84),(R (R Z4982 u12 12) u76 76),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1859,Z6853,Z1859,Z1859⟩,⟨Z2633,Z7634,Z2633,Z2633⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1033 84),(R (R Z4988 u12 12) u76 76),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1870,(R (R Z6877 u64 64) u128 128),Z1870,Z1870⟩,⟨(R Z2651 u20 20),(R (R Z7651 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1221,(R Z5177 u78 78),Z1221,Z1221⟩,⟨Z2066,(R Z7065 u16 16),Z2066,Z2066⟩,⟨Z2821,(R (R Z7807 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z384,(R (R Z4108 u12 12) u76 76),Z384,Z384⟩,⟨(R u27 Z1365 27),Z5635,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2241 107),Z7239,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2987⟩,⟨⟨(R Z746 u16 16),(R Z4758 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1602 93),(R (R Z6446 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2483,(R Z7392 u16 16),Z2483,Z2483⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,(R (R Z5027 u12 12) u76 76),Z1124,Z1124⟩,⟨(R u109 Z1930 109),(R Z6917 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2686 49),Z7679,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3873,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u93 Z1286 93),(R Z5213 u22 22),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2089 102),Z7112,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2852,(R (R Z7845 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z401,(R Z4172 u78 78),Z401,Z401⟩,⟨(R (R Z1462 u76 76) u91 91),Z5770,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 Z2299 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z811,Z4861,Z811,Z811⟩,⟨Z1659,Z6666,Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z7459,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1141,(R (R Z5050 u12 12) u76 76),Z1141,Z1141⟩,⟨(R u102 Z1989 102),Z6968,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2745,Z7735,Z2745,Z2745⟩⟩,⟨⟨(R u23 Z320 23),(R Z3980 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1319,Z5299,Z1319,Z1319⟩,⟨Z2175,(R (R Z7162 u64 64) u128 128),Z2175,Z2175⟩,(R Z2888 u128 128)⟩,⟨⟨Z478,Z4570,Z478,Z478⟩,⟨(R u93 Z1516 93),Z5855,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2326 109),(R Z7334 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3092⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1756 u38 38),Z6727,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2549 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3359⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R u23 Z1158 23),(R (R Z5098 u22 22) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2029,Z7028,Z2029,Z2029⟩,⟨(R u102 Z2777 102),Z7779,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z356,(R (R (R Z4064 u12 12) u22 22) u76 76),Z356,Z356⟩,⟨Z1343,(R Z5499 u22 22),Z1343,Z1343⟩,⟨(R u43 Z2221 43),(R Z7184 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2959⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4720,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1558,Z6218,Z1558,Z1558⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7365 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4953 u12 12) u22 22) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1828 107),(R Z6772 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z7606,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1037 84),(R (R Z5014 u12 12) u76 76),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1879,(R (R Z6883 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u84 Z2663 84),Z7657,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z231 65),Z3842,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1240 84),(R Z5181 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u102 Z2076 102),Z7083,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2835 u87 87),(R (R Z7817 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z388,(R (R Z4114 u12 12) u76 76),Z388,Z388⟩,⟨(R u27 Z1384 27),Z5645,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2245 43),Z7249,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2991⟩,⟨⟨Z750,Z4780,Z750,Z750⟩,⟨Z1625,Z6534,Z1625,Z1625⟩,⟨(R u49 Z2490 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R (R Z5038 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u102 Z1973 102),(R Z6922 u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2708 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3878,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1307,(R Z5221 u22 22),Z1307,Z1307⟩,⟨Z2093,(R (R Z7117 u64 64) u128 128),Z2093,Z2093⟩,⟨(R Z2861 u64 64),(R (R Z7852 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4226,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1497 93),Z5775,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2309 45),(R Z7296 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4885,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1672,(R (R Z6686 u64 64) u128 128),Z1672,Z1672⟩,⟨(R u113 Z2519 113),Z7476,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1145,(R (R Z5054 u12 12) u76 76),Z1145,Z1145⟩,⟨(R u102 Z1993 102),Z6976,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2762,(R (R Z7740 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z333,Z4012,Z333,Z333⟩,⟨Z1323,Z5312,Z1323,Z1323⟩,⟨Z2180,Z7167,Z2180,Z2180⟩,(R Z2892 u128 128)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4584,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1531,Z5866,Z1531,Z1531⟩,⟨(R u45 Z2330 45),(R Z7340 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R (R Z4920 u12 12) u76 76) u78 78),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1771,Z6735,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3799,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u23 Z1163 23),(R Z5151 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2043,(R (R Z7035 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2782,Z7784,Z2782,Z2782⟩⟩,⟨⟨Z363,(R (R Z4084 u12 12) u76 76),Z363,Z363⟩,⟨Z1347,(R Z5505 u22 22),Z1347,Z1347⟩,⟨(R u43 Z2225 43),Z7192,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2968⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4736 u12 12) u22 22) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,(R Z6234 u16 16),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7372 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z4960 u12 12) u22 22) u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1843,Z6806,Z1843,Z1843⟩,⟨(R u113 Z2612 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1041 84),(R (R Z5018 u12 12) u76 76),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1886,Z6889,Z1886,Z1886⟩,⟨(R u84 Z2669 84),(R (R Z7666 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1244 84),(R Z5185 u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2080,(R (R Z7094 u64 64) u128 128),Z2080,Z2080⟩,⟨(R Z2839 u87 87),Z7833,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z392,(R (R Z4118 u12 12) u76 76),Z392,Z392⟩,⟨(R u27 Z1417 27),Z5650,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2269 107),Z7263,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2995⟩,⟨⟨Z758,(R Z4800 u22 22),Z758,Z758⟩,⟨Z1636,Z6582,Z1636,Z1636⟩,⟨(R u113 Z2506 113),Z7435,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1133,(R (R Z5042 u12 12) u76 76),Z1133,Z1133⟩,⟨(R u102 Z1981 102),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2718 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3883,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1311,Z5246,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7140,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2867⟩,⟨⟨(R u65 Z437 65),(R Z4352 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1504 93),Z5780,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z828 u76 76),Z4900,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R Z1676 u128 128),(R (R Z6712 u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2525 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1150 23),(R Z5067 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2006,(R (R Z6981 u64 64) u128 128),Z2006,Z2006⟩,⟨Z2769,(R (R Z7758 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z347 u87 87),Z4048,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1327,(R Z5439 u22 22),Z1327,Z1327⟩,⟨Z2202,(R Z7173 u16 16),Z2202,Z2202⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z510 u78 78),Z4616,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1540 u22 22) u29 29),(R Z6038 u16 16),(R (R Z1540 u22 22) u29 29),(R (R Z1540 u22 22) u29 29)⟩,⟨(R u45 Z2336 45),(R Z7353 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u84 Z920 84),(R (R Z4928 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u102 Z1776 102),Z6744,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2557 113),Z7561,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3813,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u23 Z1167 23),(R Z5155 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2048,(R Z7053 u16 16),Z2048,Z2048⟩,⟨(R u23 Z2797 23),(R (R Z7790 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z372,(R (R Z4100 u12 12) u76 76),Z372,Z372⟩,⟨Z1353,Z5611,Z1353,Z1353⟩,⟨(R u107 Z2230 107),Z7213,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2976⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4744 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u23 Z1580 23),(R Z6252 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2435,(R Z7378 u16 16),Z2435,Z2435⟩,Z3158⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z4964 u12 12) u22 22) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,Z6826,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1890,Z6897,Z1890,Z1890⟩,⟨(R u84 Z2673 84),Z7674,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z258,Z3863,Z258,Z258⟩,⟨(R Z1251 u87 87),(R Z5189 u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2085,Z7103,Z2085,Z2085⟩,⟨Z2844,(R (R Z7839 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z397,(R Z4156 u78 78),Z397,Z397⟩,⟨(R u84 Z1450 84),Z5756,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2274 107),Z7281,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2999⟩,⟨⟨Z773,Z4828,Z773,Z773⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6599 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z7449,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3686,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,(R (R Z5046 u12 12) u76 76),Z1137,Z1137⟩,⟨(R u102 Z1985 102),Z6956,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2726 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z307,(R (R Z3973 u12 12) u76 76),Z307,Z307⟩,⟨Z1315,Z5274,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7149,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2873⟩,⟨⟨Z459,Z4458,Z459,Z459⟩,⟨(R u93 Z1510 93),Z5784,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2322 109),(R Z7324 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6718,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z7502,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1154 23),(R Z5071 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2021,Z7010,Z2021,Z2021⟩,⟨Z2773,(R (R Z7767 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4056 u12 12) u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1337,(R Z5490 u22 22),Z1337,Z1337⟩,⟨Z2206,(R Z7177 u16 16),Z2206,Z2206⟩,Z2946⟩,⟨⟨(R u43 Z530 43),Z4692,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1550 93),(R Z6170 u16 16),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2358 109),(R Z7360 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z936,(R (R Z4933 u12 12) u76 76),Z936,Z936⟩,⟨(R u107 Z1815 107),(R Z6767 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3826,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1201,(R Z5162 u78 78),Z1201,Z1201⟩,⟨Z2056,(R Z7059 u16 16),Z2056,Z2056⟩,⟨Z2815,(R (R Z7795 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z380,(R (R Z4104 u12 12) u76 76),Z380,Z380⟩,⟨Z1358,Z5615,Z1358,Z1358⟩,⟨(R u107 Z2236 107),Z7229,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2983⟩,⟨⟨(R Z694 u16 16),(R (R Z4748 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z1029 84),(R (R Z4984 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1860,(R (R Z6855 u64 64) u128 128),Z1860,Z1860⟩,⟨Z2639,Z7635,Z2639,Z2639⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1034 84),(R (R Z4989 u12 12) u76 76),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1875,Z6878,Z1875,Z1875⟩,⟨Z2659,Z7652,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z5178 u78 78),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2067,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2067,Z2067⟩,⟨Z2827,(R (R Z7811 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z385,(R (R Z4110 u12 12) u76 76),Z385,Z385⟩,⟨(R u27 Z1371 27),Z5638,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2242,Z7246,Z2242,Z2242⟩,Z2988⟩,⟨⟨(R Z747 u16 16),(R Z4764 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,Z6486,Z1608,Z1608⟩,⟨(R Z2484 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R (R Z5028 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u109 Z1931 109),(R Z6918 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2687 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3874,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u93 Z1287 93),(R Z5217 u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2090 102),Z7113,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2853,(R (R Z7847 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z402,(R Z4176 u78 78),Z402,Z402⟩,⟨(R u93 Z1493 93),Z5771,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),(R Z7293 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z812,Z4863,Z812,Z812⟩,⟨Z1663,Z6674,Z1663,Z1663⟩,⟨(R u113 Z2515 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,(R (R Z5051 u12 12) u76 76),Z1142,Z1142⟩,⟨(R u102 Z1990 102),(R (R Z6970 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R Z2756 u22 22),Z7737,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z328,Z3981,Z328,Z328⟩,⟨Z1320,Z5304,Z1320,Z1320⟩,⟨Z2176,Z7163,Z2176,Z2176⟩,Z2889⟩,⟨⟨(R Z480 u12 12),Z4572,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1517 93),Z5856,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2327 109),(R Z7335 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3093⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1768 102),Z6728,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2550 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3774,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u23 Z1159 23),(R Z5117 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2032,(R (R Z7030 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2778,(R (R Z7781 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z357,(R (R Z4070 u12 12) u76 76),Z357,Z357⟩,⟨Z1344,(R Z5500 u22 22),Z1344,Z1344⟩,⟨(R u43 Z2222 43),(R Z7186 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2960⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨Z1560,Z6226,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7367 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4956 u12 12) u22 22) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1833,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1038 84),(R (R Z5015 u12 12) u76 76),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1881,(R Z6885 u16 16),Z1881,Z1881⟩,⟨(R u84 Z2664 84),(R (R Z7659 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1241,(R Z5182 u78 78),Z1241,Z1241⟩,⟨(R u102 Z2077 102),Z7090,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2836 u87 87),(R (R Z7822 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z389,(R (R Z4115 u12 12) u76 76),Z389,Z389⟩,⟨(R u27 Z1385 27),Z5646,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2247 43),Z7255,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2992⟩,⟨⟨Z752,Z4781,Z752,Z752⟩,⟨Z1626,Z6562,Z1626,Z1626⟩,⟨(R u49 Z2491 49),Z7426,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1130,(R (R Z5039 u12 12) u76 76),Z1130,Z1130⟩,⟨(R u102 Z1975 102),(R Z6923 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2712 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3880,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1308,Z5242,Z1308,Z1308⟩,⟨Z2094,Z7128,Z2094,Z2094⟩,(R Z2864 u64 64)⟩,⟨⟨(R u1 Z420 1),Z4252,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1498 93),Z5776,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2310 45),(R Z7297 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3047 u91 91)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4894,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R Z1673 u128 128),Z6694,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2521 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,(R (R Z5055 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u102 Z1994 102),Z6977,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2763 102),(R (R Z7747 u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z335,Z4016,Z335,Z335⟩,⟨Z1324,(R Z5436 u22 22),Z1324,Z1324⟩,⟨Z2199,(R (R Z7169 u64 64) u128 128),Z2199,Z2199⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4588,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1532,Z5867,Z1532,Z1532⟩,⟨(R u45 Z2332 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R (R Z4922 u12 12) u22 22) u76 76),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1772,Z6736,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3800,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u23 Z1164 23),(R Z5152 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2044,(R (R Z7036 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2787,(R (R Z7786 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z365,(R (R Z4088 u12 12) u76 76),Z365,Z365⟩,⟨Z1348,(R Z5507 u22 22),Z1348,Z1348⟩,⟨(R u107 Z2226 107),Z7193,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2971⟩,⟨⟨(R u109 Z659 109),(R (R Z4738 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z6236 u16 16),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7373 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z4961 u12 12) u22 22) u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1849,Z6815,Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z7623,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3601,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z5019 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1887,Z6893,Z1887,Z1887⟩,⟨(R u84 Z2670 84),Z7669,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨(R u84 Z1245 84),(R Z5186 u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2082,Z7095,Z2082,Z2082⟩,⟨Z2840,Z7834,Z2840,Z2840⟩⟩,⟨⟨Z393,(R (R Z4119 u12 12) u76 76),Z393,Z393⟩,⟨(R u27 Z1420 27),Z5651,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2270 107),(R (R Z7264 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2996⟩,⟨⟨Z764,(R Z4806 u22 22),Z764,Z764⟩,⟨(R Z1646 u16 16),Z6586,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2507 113),Z7442,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1134,(R (R Z5043 u12 12) u76 76),Z1134,Z1134⟩,⟨(R u102 Z1982 102),Z6934,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2719 113),Z7703,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3884,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1312,Z5271,Z1312,Z1312⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7142,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2869⟩,⟨⟨(R u65 Z440 65),(R Z4356 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1506 93),Z5781,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2315 109),(R Z7311 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R (R Z4904 u12 12) u76 76) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R Z1677 u128 128),Z6713,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2526 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1151 23),(R Z5068 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2017,(R (R Z6991 u64 64) u128 128),Z2017,Z2017⟩,⟨(R u102 Z2770 102),(R (R Z7762 u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z348,(R (R (R Z4050 u12 12) u76 76) u78 78),Z348,Z348⟩,⟨Z1334,(R Z5440 u22 22),Z1334,Z1334⟩,⟨Z2203,(R Z7174 u16 16),Z2203,Z2203⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4620,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1546 93),Z6086,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2339 45),(R Z7354 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3105⟩,⟨⟨(R u84 Z921 84),(R (R Z4930 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1781,Z6745,Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3410⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3816,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u23 Z1168 23),(R Z5156 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2049,(R Z7055 u16 16),Z2049,Z2049⟩,⟨(R u23 Z2802 23),Z7791,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4101 u12 12) u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1354,Z5612,Z1354,Z1354⟩,⟨(R u107 Z2232 107),(R (R Z7226 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2978⟩,⟨⟨Z688,(R (R Z4745 u12 12) u76 76),Z688,Z688⟩,⟨(R u23 Z1581 23),(R Z6266 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2456 u64 64),(R Z7379 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3176⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z4965 u12 12) u22 22) u76 76),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1857,(R (R Z6828 u64 64) u128 128),Z1857,Z1857⟩,⟨Z2626,(R (R Z7632 u64 64) u128 128),Z2626,Z2626⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),(R (R Z5024 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6898,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u84 Z2674 84),Z7675,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z268 u22 22),Z3864,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1254,(R Z5190 u78 78),Z1254,Z1254⟩,⟨(R u102 Z2086 102),Z7104,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2846,(R (R Z7841 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z398,(R Z4166 u78 78),Z398,Z398⟩,⟨Z1452,Z5757,Z1452,Z1452⟩,⟨(R u107 Z2276 107),(R (R Z7282 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z774,Z4834,Z774,Z774⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6600 u64 64) u128 128),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z7451,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,(R (R Z5047 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u102 Z1986 102),(R (R Z6958 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2731,(R (R Z7731 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z3974 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7151 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2876⟩,⟨⟨Z465,Z4464,Z465,Z465⟩,⟨(R u93 Z1513 93),Z5785,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2323 109),(R Z7325 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6719,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z7503,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1155 23),(R Z5072 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2022,Z7024,Z2022,Z2022⟩,⟨(R u102 Z2774 102),(R (R Z7768 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4061 u12 12) u22 22) u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1338,(R Z5491 u22 22),Z1338,Z1338⟩,⟨(R u43 Z2212 43),(R Z7178 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2947⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4696,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1552 93),(R Z6172 u16 16),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u84 Z972 84),(R (R Z4934 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u107 Z1818 107),(R Z6769 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2578 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3454⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3827,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1209 23),(R Z5164 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2057,(R Z7060 u16 16),Z2057,Z2057⟩,⟨Z2816,(R (R Z7796 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z381,(R (R Z4105 u12 12) u76 76),Z381,Z381⟩,⟨Z1359,Z5616,Z1359,Z1359⟩,⟨(R u107 Z2238 107),Z7230,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2984⟩,⟨⟨(R Z695 u16 16),(R (R Z4749 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1591 27),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7388 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1030 84),(R (R Z4985 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1862,Z6857,Z1862,Z1862⟩,⟨Z2640,(R (R Z7642 u64 64) u128 128),Z2640,Z2640⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32336 ok32336)

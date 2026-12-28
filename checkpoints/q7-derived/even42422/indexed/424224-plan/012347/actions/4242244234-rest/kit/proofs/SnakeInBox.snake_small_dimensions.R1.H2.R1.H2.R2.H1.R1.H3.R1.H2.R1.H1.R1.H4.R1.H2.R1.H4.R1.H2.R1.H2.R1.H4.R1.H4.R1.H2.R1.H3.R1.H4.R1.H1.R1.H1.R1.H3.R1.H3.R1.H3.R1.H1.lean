import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s29548 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197931) (lf 17617465145392) (lf 3589)) (node (lf 6415535501558918) (lf 8948394743058448) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 32801341) (lf 14042172251180) (lf 32801341) (lf 32801341)) (node (lf 128715) (lf 8175436989231112) (lf 128715) (lf 128715))) (node (node (lf 22722974343) (lf 218023) (lf 34423797820) (lf 22722974343)) (node (lf 6588487181) (lf 14040019516440) (lf 6588487181) (lf 6588487181)) (node (lf 17618139969712) (lf 7050093003833398) (lf 17618139969712) (lf 17618139969712)) (node (lf 60132005) (lf 13080339177484) (lf 60132005) (lf 60132005))) (node (node (lf 4464141) (lf 13424767036446) (lf 4464141) (lf 4464141)) (node (lf 25681546895) (lf 7895888303269912) (lf 25681546895) (lf 25681546895)) (node (lf 54368971) (lf 15421670473812) (lf 54368971) (lf 54368971)) (node (lf 34288291535) (lf 16789602846740) (lf 34288291535) (lf 34288291535))) (node (node (lf 29165431433) (lf 27432945224) (lf 29165431433) (lf 29165431433)) (node (lf 8470160935) (lf 17482168990750) (lf 8470160935) (lf 8470160935)) (node (lf 124627) (lf 32810051176) (lf 124627) (lf 124627)) (node (lf 26130210404412) (lf 8388196248887332) (lf 26130210404412) (lf 26130210404412)))) (node (node (node (lf 83595) (lf 210231) (lf 17623907620912) (lf 83595)) (node (lf 7663276581) (lf 7893275889392656) (lf 7663276581) (lf 7663276581)) (node (lf 17062194719) (lf 7261197895761964) (lf 17062194719) (lf 17062194719)) (node (lf 115423) (lf 8388192490790920) (lf 115423) (lf 115423))) (node (node (lf 71179) (lf 217469) (lf 16798745415760) (lf 71179)) (node (lf 14641547789) (lf 8948395816800280) (lf 14641547789) (lf 14641547789)) (node (lf 30788651653) (lf 27428190262) (lf 30788651653) (lf 30788651653)) (node (lf 31773257) (lf 14318905096204) (lf 31773257) (lf 31773257))) (node (node (lf 21242377) (lf 27431620648) (lf 21242377) (lf 21242377)) (node (lf 12869137) (lf 7470652983365662) (lf 12869137) (lf 12869137)) (node (lf 16247378252996) (lf 30097338464) (lf 16247378252996) (lf 16247378252996)) (node (lf 28627537) (lf 34423777300) (lf 28627537) (lf 28627537))) (node (node (lf 16530959) (lf 17482438736974) (lf 16530959) (lf 16530959)) (node (lf 6697699689188502) (lf 7048716735240232) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 60951) (lf 5780013451320328) (lf 60951) (lf 60951)) (node (lf 9024756338244798) (lf 17615851905062) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 51712645) (lf 214345) (lf 8316455798995000) (lf 51712645)) (node (lf 24874667657) (lf 7472300371771408) (lf 24874667657) (lf 24874667657)) (node (lf 66944695) (lf 17482172660780) (lf 66944695) (lf 66944695)) (node (lf 118501) (lf 16236883745804) (lf 118501) (lf 118501))) (node (node (lf 10611335695) (lf 12526289710096) (lf 10611335695) (lf 10611335695)) (node (lf 89647) (lf 6767926803721240) (lf 89647) (lf 89647)) (node (lf 10890808901) (lf 14595959859264) (lf 10890808901) (lf 10890808901)) (node (lf 29152811) (lf 32811046924) (lf 29152811) (lf 29152811))) (node (node (lf 11415071251) (lf 23128242220) (lf 11415071251) (lf 11415071251)) (node (lf 23801975441) (lf 6767377853209630) (lf 23801975441) (lf 23801975441)) (node (lf 8389164252630158) (lf 14526155098132) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349412) (lf 6486041118662692) (lf 64349412) (lf 64349412))) (node (node (lf 18979) (lf 6414020422152208) (lf 18979) (lf 18979)) (node (lf 17068569) (lf 7049403930012712) (lf 17068569) (lf 17068569)) (node (lf 111193) (lf 8385168833792008) (lf 111193) (lf 111193)) (node (lf 220075) (lf 8390120662685734) (lf 220075) (lf 220075)))) (node (node (node (lf 43855495) (lf 207763) (lf 17623909718072) (lf 43855495)) (node (lf 8175442375036040) (lf 7473262444452880) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 17070649) (lf 13217524908078) (lf 17070649) (lf 17070649)) (node (lf 117349) (lf 12116920650764) (lf 117349) (lf 117349))) (node (node (lf 27824824975) (lf 13426107645976) (lf 27824824975) (lf 27824824975)) (node (lf 14914706959) (lf 7261744967225368) (lf 14914706959) (lf 14914706959)) (node (lf 31325523593) (lf 14183645092936) (lf 31325523593) (lf 31325523593)) (node (lf 31871060172) (lf 16791211892750) (lf 31871060172) (lf 31871060172))) (node (node (lf 40185479) (lf 15417633194038) (lf 40185479) (lf 40185479)) (node (lf 14968357) (lf 7472302250819614) (lf 14968357) (lf 14968357)) (node (lf 30253883081) (lf 14526162962482) (lf 30253883081) (lf 30253883081)) (node (lf 25854794584152) (lf 17616925126692) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 15691170269858) (lf 14040017419280) (lf 15691170269858) (lf 15691170269858)) (node (lf 25818386584) (lf 15420587294760) (lf 25818386584) (lf 25818386584)) (node (lf 56988313) (lf 6486037360566280) (lf 56988313) (lf 56988313)) (node (lf 213273) (lf 17624174484522) (lf 213273) (lf 213273))))) (node (node (node (node (lf 34315) (lf 208171) (lf 8176266991667248) (lf 34315)) (node (lf 8104935922943110) (lf 7048713514014736) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 99005) (lf 11980305882156) (lf 99005) (lf 99005)) (node (lf 32817757) (lf 17616917786632) (lf 32817757) (lf 32817757))) (node (node (lf 22720877189) (lf 213369) (lf 8390123883911230) (lf 22720877189)) (node (lf 14641550885) (lf 10878109891608) (lf 14641550885) (lf 14641550885)) (node (lf 101059) (lf 7894517940256822) (lf 101059) (lf 101059)) (node (lf 27577895) (lf 16378886643724) (lf 27577895) (lf 27577895))) (node (node (lf 6581132809) (lf 14182426123294) (lf 6581132809) (lf 6581132809)) (node (lf 6697148857535630) (lf 15413595389976) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 8247326714725514) (lf 30118309984) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17486886587598) (lf 17615847186452) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14868143221908) (lf 28507735636) (lf 14868143221908) (lf 14868143221908)) (node (lf 25684176563) (lf 14589766969374) (lf 25684176563) (lf 25684176563)) (node (lf 11969020535546900) (lf 34421718636) (lf 11969020535546900) (lf 11969020535546900)) (node (lf 13449173917031518) (lf 17623367602212) (lf 13449173917031518) (lf 13449173917031518)))) (node (node (node (lf 6836920372497540) (lf 203071) (lf 16792295075890) (lf 6836920372497540)) (node (lf 14107824677) (lf 6767925729979408) (lf 14107824677) (lf 14107824677)) (node (lf 50691767) (lf 13217257521196) (lf 50691767) (lf 50691767)) (node (lf 115297) (lf 16798726541320) (lf 115297) (lf 115297))) (node (node (lf 44899979) (lf 213375) (lf 17623922301032) (lf 44899979)) (node (lf 31856089771) (lf 7048714587756568) (lf 31856089771) (lf 31856089771)) (node (lf 8036082504795268) (lf 15417621921846) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 6489412817325690920) (lf 34409052172) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 28097979023) (lf 13423696960556) (lf 28097979023) (lf 28097979023)) (node (lf 12868113) (lf 8948396622106654) (lf 12868113) (lf 12868113)) (node (lf 6020121941324106766) (lf 14523736024072) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 25303559753808) (lf 6696460157996068) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 15281266961550) (lf 30107562080) (lf 15281266961550) (lf 15281266961550)) (node (lf 8668436978551958) (lf 7893141671663656) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111303) (lf 7328125834763272) (lf 111303) (lf 111303)) (node (lf 67501248) (lf 8175441015762982) (lf 67501248) (lf 67501248)))) (node (node (node (lf 13491068014725) (lf 216399) (lf 16793101958200) (lf 13491068014725)) (node (lf 31319216805) (lf 8950044010512400) (lf 31319216805) (lf 31319216805)) (node (lf 25683648159) (lf 14591647066156) (lf 25683648159) (lf 25683648159)) (node (lf 117411) (lf 34398545932) (lf 117411) (lf 117411))) (node (node (lf 4866634042318787590) (lf 27431608336) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 14911036971) (lf 12527377345560) (lf 14911036971) (lf 14911036971)) (node (lf 14114132549) (lf 17482177903680) (lf 14114132549) (lf 14114132549)) (node (lf 62248619) (lf 67233804) (lf 62248619) (lf 62248619))) (node (node (lf 55913107) (lf 12530341407790) (lf 55913107) (lf 55913107)) (node (lf 13217941772456) (lf 11978427882526) (lf 13217941772456) (lf 13217941772456)) (node (lf 21274185) (lf 16246159497252) (lf 21274185) (lf 21274185)) (node (lf 64342228) (lf 8174890991509540) (lf 64342228) (lf 64342228))) (node (node (lf 84643) (lf 7258445358575632) (lf 84643) (lf 84643)) (node (lf 31748633) (lf 12529524829224) (lf 31748633) (lf 31748633)) (node (lf 23374361) (lf 6485350165793800) (lf 23374361) (lf 23374361)) (node (lf 201993) (lf 6626779413372970) (lf 201993) (lf 201993)))) (node (node (node (lf 5509489161) (lf 217441) (lf 17617736727612) (lf 5509489161)) (node (lf 10492233332577826) (lf 14587887921168) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 25954187961) (lf 7895066622332974) (lf 25954187961) (lf 25954187961)) (node (lf 28625477) (lf 16240104983564) (lf 28625477) (lf 28625477))) (node (node (lf 27829018251) (lf 21917397016) (lf 27829018251) (lf 27829018251)) (node (lf 32124526251) (lf 13764328984600) (lf 32124526251) (lf 32124526251)) (node (lf 31329718981) (lf 27432908872) (lf 31329718981) (lf 31329718981)) (node (lf 16317982808236) (lf 17616919359502) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 48053911) (lf 27430831680) (lf 48053911) (lf 48053911)) (node (lf 13388309) (lf 14045658255390) (lf 13388309) (lf 13388309)) (node (lf 28105347729) (lf 14526164535352) (lf 28105347729) (lf 28105347729)) (node (lf 13237654827085880) (lf 8175715625236516) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 7394316839) (lf 10877036149776) (lf 7394316839) (lf 7394316839)) (node (lf 49637035) (lf 14178792283176) (lf 49637035) (lf 49637035)) (node (lf 63069) (lf 7330462296989704) (lf 63069) (lf 63069)) (node (lf 200993) (lf 6627329974497328) (lf 200993) (lf 200993))))) (node (node (node (node (lf 75397) (lf 207153) (lf 8317829114798128) (lf 75397)) (node (lf 5513169417) (lf 7893138450438160) (lf 5513169417) (lf 5513169417)) (node (lf 8740695599) (lf 14043245997100) (lf 8740695599) (lf 8740695599)) (node (lf 115421) (lf 17617454659592) (lf 115421) (lf 115421))) (node (node (lf 27022140041) (lf 219513) (lf 16795521032260) (lf 27022140041)) (node (lf 8200149541) (lf 6133646028722200) (lf 8200149541) (lf 8200149541)) (node (lf 13578310213) (lf 14045664546870) (lf 13578310213) (lf 13578310213)) (node (lf 61198023) (lf 34406425612) (lf 61198023) (lf 61198023))) (node (node (lf 10884489743) (lf 26213937182) (lf 10884489743) (lf 10884489743)) (node (lf 8386960790473870) (lf 17475181277208) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 29717011141) (lf 34144844920) (lf 29717011141) (lf 29717011141)) (node (lf 17486885526702) (lf 17616920932372) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 58030741) (lf 53577336) (lf 58030741) (lf 58030741)) (node (lf 25684176551) (lf 15414401744926) (lf 25684176551) (lf 25684176551)) (node (lf 32939281045) (lf 11288257239048) (lf 32939281045) (lf 32939281045)) (node (lf 34560931575) (lf 16799539190820) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 18092549) (lf 215361) (lf 16795516313650) (lf 18092549)) (node (lf 14105727497) (lf 7471613176998928) (lf 14105727497) (lf 14105727497)) (node (lf 25954184879) (lf 13767012290604) (lf 25954184879) (lf 25954184879)) (node (lf 15491736383696) (lf 17623897135112) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 9432437527680004) (lf 221567) (lf 17624191786092) (lf 9432437527680004)) (node (lf 31856089765) (lf 7893139524179992) (lf 31856089765) (lf 31856089765)) (node (lf 20746823) (lf 14045667168320) (lf 20746823) (lf 20746823)) (node (lf 31333140648) (lf 32800540684) (lf 31333140648) (lf 31333140648))) (node (node (lf 14317311564936) (lf 27425588780) (lf 14317311564936) (lf 14317311564936)) (node (lf 5478632320136138768) (lf 7048715393062942) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 32132931271) (lf 28362950668) (lf 32132931271) (lf 32132931271)) (node (lf 124531) (lf 8314941286140964) (lf 124531) (lf 124531))) (node (node (lf 17055249) (lf 17484854656096) (lf 17055249) (lf 17055249)) (node (lf 14970409) (lf 6415535471877160) (lf 14970409) (lf 14970409)) (node (lf 126675) (lf 7328538151626760) (lf 126675) (lf 126675)) (node (lf 67485888) (lf 8175715893671974) (lf 67485888) (lf 67485888)))) (node (node (node (lf 10231303) (lf 214357) (lf 8177092699136056) (lf 10231303)) (node (lf 24876765833) (lf 13763254194192) (lf 24876765833) (lf 24876765833)) (node (lf 8950050333482142) (lf 23118016556) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 118435) (lf 12666410125324) (lf 118435) (lf 118435))) (node (node (lf 4866635143709463558) (lf 21915301904) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8468585999) (lf 14044582936600) (lf 8468585999) (lf 8468585999)) (node (lf 5912387943877872708) (lf 8951012525644864) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65918635) (lf 6625951021549582) (lf 65918635) (lf 65918635))) (node (node (lf 55913093) (lf 27431623726) (lf 55913093) (lf 55913093)) (node (lf 13217941246096) (lf 7260508821941278) (lf 13217941246096) (lf 13217941246096)) (node (lf 21274129) (lf 32804525098) (lf 21274129) (lf 21274129)) (node (lf 31254071) (lf 16791486096420) (lf 31254071) (lf 31254071))) (node (node (lf 84517) (lf 10464720334864) (lf 84517) (lf 84517)) (node (lf 25952612009) (lf 7472303592996904) (lf 25952612009) (lf 25952612009)) (node (lf 31765065) (lf 8314937528044552) (lf 31765065) (lf 31765065)) (node (lf 199949) (lf 8316179042037802) (lf 199949) (lf 199949)))) (node (node (node (lf 4757210232804084740) (lf 207203) (lf 17620152655932) (lf 4757210232804084740)) (node (lf 45963947) (lf 15412522696720) (lf 45963947) (lf 45963947)) (node (lf 34544647865) (lf 7895478939196462) (lf 34544647865) (lf 34544647865)) (node (lf 64344805) (lf 12942094390284) (lf 64344805) (lf 64344805))) (node (node (lf 6132957785691270) (lf 17476664491032) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25682075279) (lf 15420583100440) (lf 25682075279) (lf 25682075279)) (node (lf 31327621769) (lf 15420037840968) (lf 31327621769) (lf 31327621769)) (node (lf 33349199) (lf 8316999917668366) (lf 33349199) (lf 33349199))) (node (node (lf 6565385) (lf 15418975371328) (lf 6565385) (lf 6565385)) (node (lf 16009749) (lf 13765133242398) (lf 16009749) (lf 16009749)) (node (lf 14390073069712) (lf 32804532280) (lf 14390073069712) (lf 14390073069712)) (node (lf 32831091) (lf 7331428127767588) (lf 32831091) (lf 32831091))) (node (node (lf 5299825134215644166) (lf 6133644954980368) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 65896107) (lf 15415742873640) (lf 65896107) (lf 65896107)) (node (lf 114397) (lf 17615844040712) (lf 114397) (lf 114397)) (node (lf 202021) (lf 8316179847344176) (lf 202021) (lf 202021))))) (node (node (node (node (lf 75399) (lf 211253) (lf 16798737027120) (lf 75399)) (node (lf 14105727527) (lf 6415532250651664) (lf 14105727527) (lf 14105727527)) (node (lf 17062723119) (lf 12530062748716) (lf 17062723119) (lf 17062723119)) (node (lf 49759) (lf 7331836686534664) (lf 49759) (lf 49759))) (node (node (lf 7048438653193348) (lf 211325) (lf 16799279142980) (lf 7048438653193348)) (node (lf 14645748269) (lf 14041361698840) (lf 14645748269) (lf 14645748269)) (node (lf 5840189336398889988) (lf 14183640374326) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64868007) (lf 32797388812) (lf 64868007) (lf 64868007))) (node (node (lf 12853773) (lf 17480961031198) (lf 12853773) (lf 12853773)) (node (lf 8737021481) (lf 6415121812836382) (lf 8737021481) (lf 8737021481)) (node (lf 8318658068976836) (lf 15421648453716) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29153841) (lf 17623363407892) (lf 29153841) (lf 29153841))) (node (node (lf 112828) (lf 14596229081166) (lf 112828) (lf 112828)) (node (lf 25683650215) (lf 17475986585630) (lf 25683650215) (lf 25683650215)) (node (lf 48729) (lf 13487288883208) (lf 48729) (lf 48729)) (node (lf 34560929471) (lf 6486041387098150) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 9710085) (lf 200005) (lf 17624176581682) (lf 9710085)) (node (lf 31317118629) (lf 8949356815739920) (lf 31317118629) (lf 31317118629)) (node (lf 34276212399) (lf 14595954616364) (lf 34276212399) (lf 34276212399)) (node (lf 52837) (lf 12113699413004) (lf 52837) (lf 52837))) (node (node (lf 18422728758276) (lf 13421542128656) (lf 18422728758276) (lf 18422728758276)) (node (lf 16241464267940) (lf 6767377047903256) (lf 16241464267940) (lf 16241464267940)) (node (lf 54365831) (lf 13769696645184) (lf 54365831) (lf 54365831)) (node (lf 31332602024) (lf 34414305292) (lf 31332602024) (lf 31332602024))) (node (node (lf 39660179) (lf 14594746656812) (lf 39660179) (lf 39660179)) (node (lf 25950510761) (lf 7893140329486366) (lf 25950510761) (lf 25950510761)) (node (lf 32132402831) (lf 67216908) (lf 32132402831) (lf 32132402831)) (node (lf 64874163) (lf 6626366291203108) (lf 64874163) (lf 64874163))) (node (node (lf 25440785) (lf 5569595485728784) (lf 25440785) (lf 25440785)) (node (lf 7664849433) (lf 11979769011240) (lf 7664849433) (lf 7664849433)) (node (lf 114327) (lf 6625950216243208) (lf 114327) (lf 114327)) (node (lf 203659) (lf 17617730960422) (lf 203659) (lf 203659)))) (node (node (node (lf 52236935) (lf 210263) (lf 16798739124280) (lf 52236935)) (node (lf 6486041818646664) (lf 15420581003280) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8740696625) (lf 7893829671742510) (lf 8740696625) (lf 8740696625)) (node (lf 124611) (lf 15964957591564) (lf 124611) (lf 124611))) (node (node (lf 21378702983) (lf 11841667356696) (lf 21378702983) (lf 21378702983)) (node (lf 14914706987) (lf 13214572118040) (lf 14914706987) (lf 14914706987)) (node (lf 31325523653) (lf 15418964099136) (lf 31325523653) (lf 31325523653)) (node (lf 32823909) (lf 8385169639098382) (lf 32823909) (lf 32823909))) (node (node (lf 14430743) (lf 26218133550) (lf 14430743) (lf 14430743)) (node (lf 63794867) (lf 8949358694788126) (lf 63794867) (lf 63794867)) (node (lf 25469457) (lf 32804528176) (lf 25469457) (lf 25469457)) (node (lf 66973415) (lf 8175440747327524) (lf 66973415) (lf 66973415))) (node (node (lf 23264053893) (lf 6132957760207888) (lf 23264053893) (lf 23264053893)) (node (lf 25818393768) (lf 8950047231737896) (lf 25818393768) (lf 25818393768)) (node (lf 56994505) (lf 6696731277808648) (lf 56994505) (lf 56994505)) (node (lf 197903) (lf 16793098288170) (lf 197903) (lf 197903)))) (node (node (node (lf 4758337233298133510) (lf 211313) (lf 8390123615475772) (lf 4758337233298133510)) (node (lf 8245123388097674) (lf 5921852599843864) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34544646833) (lf 15416549228590) (lf 34544646833) (lf 34544646833)) (node (lf 62245573) (lf 34404324364) (lf 62245573) (lf 62245573))) (node (node (lf 7259959083474566) (lf 13423424854046) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 23533014671) (lf 7473263518194712) (lf 23533014671) (lf 23533014671)) (node (lf 8177644761352328) (lf 15420865167438) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6597710727469374510) (lf 8390117441460238) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 5047131659050690568) (lf 25812596800) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 93751) (lf 14595950946334) (lf 93751) (lf 93751)) (node (lf 108115) (lf 34418292796) (lf 108115) (lf 108115)) (node (lf 128755) (lf 8317002870458404) (lf 128755) (lf 128755))) (node (node (lf 23532490375) (lf 14041359601680) (lf 23532490375) (lf 23532490375)) (node (lf 33604335786) (lf 17477328760872) (lf 33604335786) (lf 33604335786)) (node (lf 114379) (lf 6627324605788168) (lf 114379) (lf 114379)) (node (lf 200999) (lf 6909079831214128) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 5637) (lf 199979) (lf 16793099861040) (lf 5637)) (node (lf 8104935923207842) (lf 6133919832889360) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 16794286637) (lf 7259960945171500) (lf 16794286637) (lf 16794286637)) (node (lf 17209723299018) (lf 8316174478635016) (lf 17209723299018) (lf 17209723299018))) (node (node (lf 27017941639) (lf 219505) (lf 8177093504442430) (lf 27017941639)) (node (lf 14642600491) (lf 7258858749180952) (lf 14642600491) (lf 14642600491)) (node (lf 17618139967664) (lf 14044590800950) (lf 17618139967664) (lf 17618139967664)) (node (lf 8601235784829092) (lf 13492657610764) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 6581132813) (lf 13216058474526) (lf 6581132813) (lf 6581132813)) (node (lf 32128196263) (lf 14588961663000) (lf 32128196263) (lf 32128196263)) (node (lf 61709003) (lf 28507697236) (lf 61709003) (lf 61709003)) (node (lf 34288291503) (lf 17614236567572) (lf 34288291503) (lf 34288291503))) (node (node (lf 29173822101) (lf 15420057501768) (lf 29173822101) (lf 29173822101)) (node (lf 5588619561984091158) (lf 14177450105886) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108179) (lf 34420609107) (lf 108179) (lf 108179)) (node (lf 13378667731269692) (lf 16795512643620) (lf 13378667731269692) (lf 13378667731269692)))) (node (node (node (lf 99979) (lf 213303) (lf 16799542336560) (lf 99979)) (node (lf 6587435529) (lf 11976547785744) (lf 6587435529) (lf 6587435529)) (node (lf 17062190623) (lf 7472304129867820) (lf 17062190623) (lf 17062190623)) (node (lf 114383) (lf 16795505303560) (lf 114383) (lf 114383))) (node (node (lf 3938827) (lf 219517) (lf 17623379136592) (lf 3938827)) (node (lf 14645746189) (lf 6133920906631192) (lf 14645746189) (lf 14645746189)) (node (lf 28642216581) (lf 17482175282230) (lf 28642216581) (lf 28642216581)) (node (lf 31773225) (lf 15968178829324) (lf 31773225) (lf 31773225))) (node (node (lf 10884489737) (lf 22591369256) (lf 10884489737) (lf 10884489737)) (node (lf 8737020457) (lf 7892865451577374) (lf 8737020457) (lf 8737020457)) (node (lf 16247379040964) (lf 17484844953696) (lf 16247379040964) (lf 16247379040964)) (node (lf 28627505) (lf 6203878945082404) (lf 28627505) (lf 28627505))) (node (node (lf 29838093454) (lf 17482447125582) (lf 29838093454) (lf 29838093454)) (node (lf 8668436978558118) (lf 14041902766120) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6165082517612825622) (lf 6202225919532040) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 8989227831901374) (lf 8315766188303398) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 43330181) (lf 216393) (lf 16792833521720) (lf 43330181)) (node (lf 31321313959) (lf 7894512839983120) (lf 31321313959) (lf 31321313959)) (node (lf 50159263) (lf 14179330202668) (lf 50159263) (lf 50159263)) (node (lf 120549) (lf 32786357260) (lf 120549) (lf 120549))) (node (node (lf 10615529999) (lf 13216054804496) (lf 10615529999) (lf 10615529999)) (node (lf 6589011495) (lf 14043240754200) (lf 6589011495) (lf 6589011495)) (node (lf 14112034373) (lf 15420593586240) (lf 14112034373) (lf 14112034373)) (node (lf 62773995) (lf 34421659660) (lf 62773995) (lf 62773995))) (node (node (lf 22293011) (lf 26217609260) (lf 22293011) (lf 22293011)) (node (lf 25950509713) (lf 14042168581150) (lf 25950509713) (lf 25950509713)) (node (lf 8389164117101710) (lf 15971277393940) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64349396) (lf 6626778608066596) (lf 64349396) (lf 64349396))) (node (node (lf 20003) (lf 6765864145661968) (lf 20003) (lf 20003)) (node (lf 31752761) (lf 14043244948520) (lf 31752761) (lf 31752761)) (node (lf 25473621) (lf 17614233421832) (lf 25473621) (lf 25473621)) (node (lf 222127) (lf 17623904999462) (lf 222127) (lf 222127)))) (node (node (node (lf 52252295) (lf 211297) (lf 17624178154552) (lf 52252295)) (node (lf 8175442375035016) (lf 14175571057680) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 17070641) (lf 13217525956654) (lf 17070641) (lf 17070641)) (node (lf 28627557) (lf 12941557517324) (lf 28627557) (lf 28627557))) (node (node (lf 27829019279) (lf 27431612440) (lf 27829019279) (lf 27829019279)) (node (lf 23802500775) (lf 7472851201331224) (lf 23802500775) (lf 23802500775)) (node (lf 29180138181) (lf 14595961956424) (lf 29180138181) (lf 29180138181)) (node (lf 31871060140) (lf 17615845613582) (lf 31871060140) (lf 31871060140))) (node (node (lf 48050839) (lf 15419383005238) (lf 48050839) (lf 48050839)) (node (lf 14968341) (lf 7894514719031326) (lf 14968341) (lf 14968341)) (node (lf 28105872017) (lf 15971285258290) (lf 28105872017) (lf 28105872017)) (node (lf 25854794584120) (lf 6697971986495524) (lf 25854794584120) (lf 25854794584120))) (node (node (lf 8033879178167428) (lf 7258857675439120) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 50166451) (lf 27424518184) (lf 50166451) (lf 50166451)) (node (lf 48733) (lf 6626774849970184) (lf 48733) (lf 48733)) (node (lf 217369) (lf 34423788586) (lf 217369) (lf 217369))))) (node (node (node (node (lf 4650039322884967428) (lf 198961) (lf 8317004481071152) (lf 4650039322884967428)) (node (lf 86569) (lf 14041896474640) (lf 86569) (lf 86569)) (node (lf 96941) (lf 11980306930732) (lf 96941) (lf 96941)) (node (lf 32815701) (lf 6909074462504968) (lf 32815701) (lf 32815701))) (node (node (lf 27022135941) (lf 214393) (lf 17623911290942) (lf 27022135941)) (node (lf 8199099917) (lf 10878110940184) (lf 8199099917) (lf 8199099917)) (node (lf 102083) (lf 13218598649910) (lf 102083) (lf 102083)) (node (lf 29150759) (lf 32795287564) (lf 29150759) (lf 29150759))) (node (node (lf 10876100105) (lf 14594742986782) (lf 10876100105) (lf 10876100105)) (node (lf 8386960926004390) (lf 15413596438552) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 28105348805) (lf 30118312032) (lf 28105348805) (lf 28105348805)) (node (lf 17486886587566) (lf 16791481902100) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 7612489329617032) (lf 30118348384) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 24878343847) (lf 14589768017950) (lf 24878343847) (lf 24878343847)) (node (lf 11968745254193172) (lf 67234003) (lf 11968745254193172) (lf 11968745254193172)) (node (lf 13449173917023294) (lf 8390120394250276) (lf 13449173917023294) (lf 13449173917023294)))) (node (node (node (lf 68101) (lf 209815) (lf 17616928796722) (lf 68101)) (node (lf 14103628297) (lf 7049400708787216) (lf 14103628297) (lf 14103628297)) (node (lf 50691759) (lf 8950047768608812) (lf 50691759) (lf 50691759)) (node (lf 12391577405141072) (lf 17623360262152) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 53288587) (lf 215423) (lf 17624190737512) (lf 53288587)) (node (lf 25412589221) (lf 14041898571800) (lf 25412589221) (lf 25412589221)) (node (lf 8036632260609156) (lf 15417622970422) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31333388969) (lf 32798964748) (lf 31333388969) (lf 31333388969))) (node (node (lf 28097979017) (lf 12530072972332) (lf 28097979017) (lf 28097979017)) (node (lf 17064489) (lf 6133921711937566) (lf 17064489) (lf 17064489)) (node (lf 6020685853485732878) (lf 14524541333512) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 25303559741488) (lf 6907566392101924) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 8139281) (lf 30115950688) (lf 8139281) (lf 8139281)) (node (lf 8668436843023510) (lf 11842330056744) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126681) (lf 8172550771186696) (lf 126681) (lf 126681)) (node (lf 34560655552) (lf 8316178505166886) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 69127) (lf 218447) (lf 17617735679032) (lf 69127)) (node (lf 24874666633) (lf 14045654585360) (lf 24874666633) (lf 24874666633)) (node (lf 34275684015) (lf 15416279744556) (lf 34275684015) (lf 34275684015)) (node (lf 120551) (lf 11429454825484) (lf 120551) (lf 120551))) (node (node (lf 4866635141830415366) (lf 14182422453264) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468586023) (lf 12527378394136) (lf 8468586023) (lf 8468586023)) (node (lf 10890807817) (lf 7473268886903872) (lf 10890807817) (lf 10890807817)) (node (lf 65920747) (lf 8313701382760462) (lf 65920747) (lf 65920747))) (node (node (lf 40184453) (lf 13424771230766) (lf 40184453) (lf 40184453)) (node (lf 12186746441872) (lf 6767927609027614) (lf 12186746441872) (lf 12186746441872)) (node (lf 10892382737) (lf 34415134756) (lf 10892382737) (lf 10892382737)) (node (lf 126583) (lf 8315628480913444) (lf 126583) (lf 126583))) (node (node (lf 85667) (lf 7469551592681488) (lf 85667) (lf 85667)) (node (lf 8739115545) (lf 12529525877800) (lf 8739115545) (lf 8739115545)) (node (lf 25473609) (lf 6696456399899656) (lf 25473609) (lf 25473609)) (node (lf 206089) (lf 8315629286219818) (lf 206089) (lf 206089)))) (node (node (node (lf 9804456457) (lf 218465) (lf 17618542037052) (lf 9804456457)) (node (lf 5372023466279846922) (lf 14587888969744) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25954187953) (lf 13767281774638) (lf 25954187953) (lf 25954187953)) (node (lf 28625445) (lf 34403273740) (lf 28625445) (lf 28625445))) (node (node (lf 27824823943) (lf 26212364312) (lf 27824823943) (lf 27824823943)) (node (lf 25682075303) (lf 8950594840072216) (lf 25682075303) (lf 25682075303)) (node (lf 29178038921) (lf 17482180000840) (lf 29178038921) (lf 29178038921)) (node (lf 31869474988) (lf 16792822511630) (lf 31869474988) (lf 31869474988))) (node (node (lf 48049799) (lf 27431632960) (lf 48049799) (lf 48049799)) (node (lf 16020005) (lf 7261745772531742) (lf 16020005) (lf 16020005)) (node (lf 30253882001) (lf 15971286831160) (lf 30253882001) (lf 30253882001)) (node (lf 25854790905912) (lf 8316453114640420) (lf 25854790905912) (lf 25854790905912))) (node (node (lf 7394315783) (lf 10877037198352) (lf 7394315783) (lf 7394315783)) (node (lf 65895091) (lf 7895890450753576) (lf 65895091) (lf 65895091)) (node (lf 42571) (lf 8174887233413128) (lf 42571) (lf 42571)) (node (lf 203041) (lf 6697698719199280) (lf 203041) (lf 203041))))) (node (node (node (node (lf 83589) (lf 199987) (lf 8388197859500080) (lf 83589)) (node (lf 14103629349) (lf 11839108831248) (lf 14103629349) (lf 14103629349)) (node (lf 8740695583) (lf 7260510700989484) (lf 8740695583) (lf 8740695583)) (node (lf 58043085) (lf 7331424369671176) (lf 58043085) (lf 58043085))) (node (node (lf 27022144137) (lf 221561) (lf 17620154753092) (lf 27022144137)) (node (lf 6588484109) (lf 6415121007530008) (lf 6588484109) (lf 6588484109)) (node (lf 11427678725) (lf 7472855227863094) (lf 11427678725) (lf 11427678725)) (node (lf 61197991) (lf 12943973445644) (lf 61197991) (lf 61197991))) (node (node (lf 4463113) (lf 21918971934) (lf 4463113) (lf 4463113)) (node (lf 90673) (lf 17475181279256) (lf 90673) (lf 90673)) (node (lf 31864494789) (lf 34144844924) (lf 31864494789) (lf 31864494789)) (node (lf 8953285932850350) (lf 16792824084500) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 96404) (lf 53577340) (lf 96404) (lf 96404)) (node (lf 33201943223) (lf 8952244912832542) (lf 33201943223) (lf 33201943223)) (node (lf 8600134121530564) (lf 12112894105608) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34560931567) (lf 17624172911652) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 5511685) (lf 220481) (lf 8390122273298482) (lf 5511685)) (node (lf 14107824649) (lf 7893825645210640) (lf 14107824649) (lf 14107824649)) (node (lf 25954184863) (lf 13767013339180) (lf 25954184863) (lf 25954184863)) (node (lf 17622443342040) (lf 17624165571592) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 18418970661892) (lf 11221713563664) (lf 34423822444) (lf 18418970661892)) (node (lf 31859237549) (lf 11840182573080) (lf 31859237549) (lf 31859237549)) (node (lf 54366919) (lf 7261750335934528) (lf 54366919) (lf 54366919)) (node (lf 16042568028328) (lf 34411153420) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 27963499150) (lf 27431622700) (lf 27963499150) (lf 27963499150)) (node (lf 23802501801) (lf 14041900144670) (lf 23802501801) (lf 23802501801)) (node (lf 28105870991) (lf 28368203788) (lf 28105870991) (lf 28105870991)) (node (lf 64875251) (lf 17614509198372) (lf 64875251) (lf 64875251))) (node (node (lf 25443857) (lf 17484863044704) (lf 25443857) (lf 25443857)) (node (lf 14970393) (lf 6767379195386920) (lf 14970393) (lf 14970393)) (node (lf 108183) (lf 5851894024521736) (lf 108183) (lf 108183)) (node (lf 197891) (lf 8316453383075878) (lf 197891) (lf 197891)))) (node (node (node (lf 37556871) (lf 217429) (lf 8317830188539960) (lf 37556871)) (node (lf 31321318057) (lf 13763255242768) (lf 31321318057) (lf 31321318057)) (node (lf 98881) (lf 17477865631788) (lf 98881) (lf 98881)) (node (lf 124651) (lf 12941289080844) (lf 124651) (lf 124651))) (node (node (lf 21378702987) (lf 17476662393872) (lf 21378702987) (lf 21378702987)) (node (lf 8468059687) (lf 7261195211407384) (lf 8468059687) (lf 8468059687)) (node (lf 5912387943877872648) (lf 7895893671979072) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61707947) (lf 6696319766251534) (lf 61707947) (lf 61707947))) (node (node (lf 14588969297028) (lf 14182430317614) (lf 14588969297028) (lf 14588969297028)) (node (lf 91699) (lf 7893827524258846) (lf 91699) (lf 91699)) (node (lf 25469513) (lf 34418283562) (lf 25469513) (lf 25469513)) (node (lf 33353271) (lf 17616119817252) (lf 33353271) (lf 33353271))) (node (node (lf 11817509) (lf 8947295231422480) (lf 11817509) (lf 11817509)) (node (lf 25952611993) (lf 7894516061208616) (lf 25952611993) (lf 25952611993)) (node (lf 23368217) (lf 17614501858312) (lf 23368217) (lf 23368217)) (node (lf 203021) (lf 17616926699562) (lf 203021) (lf 203021)))) (node (node (node (lf 4758336132710927364) (lf 201065) (lf 8319479992864828) (lf 4758336132710927364)) (node (lf 45438603) (lf 8952243033784336) (lf 45438603) (lf 45438603)) (node (lf 34544647857) (lf 14179598638126) (lf 34544647857) (lf 34544647857)) (node (lf 61196997) (lf 15965762901004) (lf 61196997) (lf 61196997))) (node (node (lf 7258857692533894) (lf 17480959458328) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32128197295) (lf 27420323864) (lf 32128197295) (lf 32128197295)) (node (lf 8177645701663940) (lf 15420038889544) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33349167) (lf 8177087061991438) (lf 33349167) (lf 33349167))) (node (node (lf 6564361) (lf 15419385626688) (lf 6564361) (lf 6564361)) (node (lf 21173666604068) (lf 13765134290974) (lf 21173666604068) (lf 21173666604068)) (node (lf 15421268400272) (lf 32797408824) (lf 15421268400272) (lf 15421268400272)) (node (lf 66975475) (lf 8316590553594916) (lf 66975475) (lf 66975475))) (node (node (lf 5299825683971458054) (lf 6415119933788176) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 65889963) (lf 15415743922216) (lf 65889963) (lf 65889963)) (node (lf 113363) (lf 6486174799520776) (lf 113363) (lf 113363)) (node (lf 207141) (lf 16792294551600) (lf 207141) (lf 207141))))) (node (node (node (node (lf 83591) (lf 212277) (lf 17623370747952) (lf 83591)) (node (lf 7661178377) (lf 6767375974161424) (lf 7661178377) (lf 7661178377)) (node (lf 17062723103) (lf 8949360573836332) (lf 17062723103) (lf 17062723103)) (node (lf 48719) (lf 8316999112361992) (lf 48719) (lf 48719))) (node (node (lf 7048439726935172) (lf 212349) (lf 17623912863812) (lf 7048439726935172)) (node (lf 14642600461) (lf 7470652178059288) (lf 14642600461) (lf 14642600461)) (node (lf 11406619796866052) (lf 14595957237814) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 60657319) (lf 34408001548) (lf 60657319) (lf 60657319))) (node (node (lf 21242381) (lf 11842341328936) (lf 21242381) (lf 21242381)) (node (lf 6589010449) (lf 6766965536346142) (lf 6589010449) (lf 6589010449)) (node (lf 15146256012484) (lf 15421649502292) (lf 15146256012484) (lf 15146256012484)) (node (lf 29151825) (lf 8390118246766612) (lf 29151825) (lf 29151825))) (node (node (lf 57768084) (lf 15420862808142) (lf 57768084) (lf 57768084)) (node (lf 33199842983) (lf 6133923054114856) (lf 33199842983) (lf 33199842983)) (node (lf 61017) (lf 14311925749768) (lf 61017) (lf 61017)) (node (lf 34560925375) (lf 6697147621204006) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 18106885) (lf 202053) (lf 34423792690) (lf 18106885)) (node (lf 24876765863) (lf 7050087903559696) (lf 24876765863) (lf 24876765863)) (node (lf 34276212383) (lf 15420588343340) (lf 34276212383) (lf 34276212383)) (node (lf 54885) (lf 12663457324044) (lf 54885) (lf 54885))) (node (node (lf 18422729546244) (lf 11979104214032) (lf 18422729546244) (lf 18422729546244)) (node (lf 16243075668650) (lf 7048852026711064) (lf 16243075668650) (lf 16243075668650)) (node (lf 60657287) (lf 13769697693760) (lf 60657287) (lf 60657287)) (node (lf 120427) (lf 16248963387404) (lf 120427) (lf 120427))) (node (node (lf 47000211) (lf 15416291016748) (lf 47000211) (lf 47000211)) (node (lf 23802499729) (lf 11840987879454) (lf 23802499729) (lf 23802499729)) (node (lf 8389164252632262) (lf 67223052) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65922739) (lf 8174478674646052) (lf 65922739) (lf 65922739))) (node (node (lf 25461273) (lf 5921439209238544) (lf 25461273) (lf 25461273)) (node (lf 16255315497) (lf 11979770059816) (lf 16255315497) (lf 16255315497)) (node (lf 102039) (lf 6907425195051016) (lf 102039) (lf 102039)) (node (lf 205711) (lf 8317003138893862) (lf 205711) (lf 205711)))) (node (node (node (lf 39657095) (lf 213335) (lf 17623372845112) (lf 39657095)) (node (lf 8175442375036068) (lf 27418226704) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 17071673) (lf 14044588703790) (lf 17071673) (lf 17071673)) (node (lf 124579) (lf 16239836547084) (lf 124579) (lf 124579))) (node (node (lf 23526186631) (lf 13423423281176) (lf 23526186631) (lf 23526186631)) (node (lf 14910510607) (lf 13214573166616) (lf 14910510607) (lf 14910510607)) (node (lf 27030030985) (lf 15418965147712) (lf 27030030985) (lf 27030030985)) (node (lf 32823853) (lf 17614234994702) (lf 32823853) (lf 32823853))) (node (node (lf 14433815) (lf 17478143769646) (lf 14433815) (lf 14433815)) (node (lf 63792787) (lf 7050089782607902) (lf 63792787) (lf 63792787)) (node (lf 28105874121) (lf 32795311664) (lf 28105874121) (lf 28105874121)) (node (lf 66973367) (lf 8316178236731428) (lf 66973367) (lf 66973367))) (node (node (lf 30781297317) (lf 6414432739015696) (lf 30781297317) (lf 30781297317)) (node (lf 25818393752) (lf 14045660876840) (lf 25818393752) (lf 25818393752)) (node (lf 56994457) (lf 7330049980126216) (lf 56994457) (lf 56994457)) (node (lf 200975) (lf 17618537318442) (lf 200975) (lf 200975)))) (node (node (node (lf 4758337233298133508) (lf 213361) (lf 16799277045820) (lf 4758337233298133508)) (node (lf 88621) (lf 6062590089247768) (lf 88621) (lf 88621)) (node (lf 34544644785) (lf 8952247060316206) (lf 34544644785) (lf 34544644785)) (node (lf 62245541) (lf 12255702310924) (lf 62245541) (lf 62245541))) (node (node (lf 7259959083209862) (lf 11979107884062) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32123999911) (lf 14176644799512) (lf 32123999911) (lf 32123999911)) (node (lf 8177645701663880) (lf 27702390862) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34288293583) (lf 16799264987150) (lf 34288293583) (lf 34288293583))) (node (node (lf 20574972553) (lf 26222852160) (lf 20574972553) (lf 20574972553)) (node (lf 8470687283) (lf 15420584673310) (lf 8470687283) (lf 8470687283)) (node (lf 43603) (lf 32804535358) (lf 43603) (lf 43603)) (node (lf 128747) (lf 8387371615160356) (lf 128747) (lf 128747))) (node (node (lf 24606232199) (lf 7892863572529168) (lf 24606232199) (lf 24606232199)) (node (lf 33603806378) (lf 6415536008748076) (lf 33603806378) (lf 33603806378)) (node (lf 128735) (lf 6697693350490120) (lf 128735) (lf 128735)) (node (lf 202023) (lf 8175717235849264) (lf 202023) (lf 202023)))))) (node (node (node (node (node (lf 5639) (lf 203051) (lf 17617733581872) (lf 5639)) (node (lf 8104385361822854) (lf 6415394811697168) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 32799277) (lf 7471067179277356) (lf 32799277) (lf 32799277)) (node (lf 113245) (lf 8386543223336968) (lf 113245) (lf 113245))) (node (node (lf 27022135943) (lf 203659) (lf 16798740697150) (lf 27022135943)) (node (lf 8199099941) (lf 7469964983286808) (lf 8199099941) (lf 8199099941)) (node (lf 17618139443376) (lf 7261199237939254) (lf 17618139443376) (lf 17618139443376)) (node (lf 118375) (lf 14317294477324) (lf 118375) (lf 118375))) (node (node (lf 10876100109) (lf 13426109218846) (lf 10876100109) (lf 10876100109)) (node (lf 32123997839) (lf 14588962711576) (lf 32123997839) (lf 32123997839)) (node (lf 53843595) (lf 28507699284) (lf 53843595) (lf 53843595)) (node (lf 32138698415) (lf 17615041877012) (lf 32138698415) (lf 32138698415))) (node (node (lf 12664958429320) (lf 27702429262) (lf 12664958429320) (lf 12664958429320)) (node (lf 5588619149531696150) (lf 14177451154462) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 109141) (lf 32811099756) (lf 109141) (lf 109141)) (node (lf 26130206734396) (lf 17620146364452) (lf 26130206734396) (lf 26130206734396)))) (node (node (node (lf 83603) (lf 214327) (lf 17624176057392) (lf 83603)) (node (lf 14105727525) (lf 11976548834320) (lf 14105727525) (lf 14105727525)) (node (lf 11197297584794670) (lf 7894516598079532) (lf 11197297584794670) (lf 11197297584794670)) (node (lf 130783) (lf 17620139024392) (lf 130783) (lf 130783))) (node (node (lf 11278859) (lf 210303) (lf 16799282288720) (lf 11278859)) (node (lf 23801976485) (lf 6415395885439000) (lf 23801976485) (lf 23801976485)) (node (lf 8036632798268098) (lf 7895892329801782) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27562537) (lf 16243057784844) (lf 27562537) (lf 27562537))) (node (node (lf 23794622089) (lf 26216558632) (lf 23794622089) (lf 23794622089)) (node (lf 12868137) (lf 11566109970462) (lf 12868137) (lf 12868137)) (node (lf 106063) (lf 17484844955744) (lf 106063) (lf 106063)) (node (lf 28615217) (lf 6485353923890212) (lf 28615217) (lf 28615217))) (node (node (lf 29846224534) (lf 15421668114516) (lf 29846224534) (lf 29846224534)) (node (lf 8668436978558102) (lf 7259822969346088) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111315) (lf 6483700898339848) (lf 111315) (lf 111315)) (node (lf 34560918209) (lf 6627328632320038) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 51718789) (lf 210255) (lf 17617467242552) (lf 51718789)) (node (lf 24876765861) (lf 13213498376208) (lf 24876765861) (lf 24876765861)) (node (lf 66944687) (lf 7895890987624492) (lf 66944687) (lf 66944687)) (node (lf 124645) (lf 34396969996) (lf 124645) (lf 124645))) (node (node (lf 10611334667) (lf 13426105548816) (lf 10611334667) (lf 10611334667)) (node (lf 8468586027) (lf 7471614250740760) (lf 8468586027) (lf 8468586027)) (node (lf 9816541705) (lf 27430809664) (lf 9816541705) (lf 9816541705)) (node (lf 65919723) (lf 32811572236) (lf 65919723) (lf 65919723))) (node (node (lf 22295061) (lf 17477875334188) (lf 22295061) (lf 22295061)) (node (lf 25950507665) (lf 7893277768440862) (lf 25950507665) (lf 25950507665)) (node (lf 107089) (lf 16246155302932) (lf 107089) (lf 107089)) (node (lf 32946899156) (lf 6908253586874404) (lf 32946899156) (lf 32946899156))) (node (node (lf 22051) (lf 7047339124469776) (lf 22051) (lf 22051)) (node (lf 14963225) (lf 7471616398224424) (lf 14963225) (lf 14963225)) (node (lf 23374409) (lf 5992768952880136) (lf 23374409) (lf 23374409)) (node (lf 198921) (lf 34423786534) (lf 198921) (lf 198921)))) (node (node (node (lf 6977933276680327) (lf 213345) (lf 34423795768) (lf 6977933276680327)) (node (lf 87595) (lf 14175572106256) (lf 87595) (lf 87595)) (node (lf 17068593) (lf 8950048037044270) (lf 17068593) (lf 17068593)) (node (lf 27576901) (lf 13078996995084) (lf 27576901) (lf 27576901))) (node (node (lf 23529856651) (lf 14182424550424) (lf 23529856651) (lf 23529856651)) (node (lf 25682075307) (lf 7895063669542936) (lf 25682075307) (lf 25682075307)) (node (lf 31327621829) (lf 15420595683400) (lf 31327621829) (lf 31327621829)) (node (lf 16317982808236) (lf 16791480329230) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 41758355) (lf 24470419510) (lf 41758355) (lf 41758355)) (node (lf 16016933) (lf 13215377424414) (lf 16016933) (lf 16016933)) (node (lf 30253883025) (lf 16246163167282) (lf 30253883025) (lf 30253883025)) (node (lf 25854794575928) (lf 6909078220601380) (lf 25854794575928) (lf 25854794575928))) (node (node (lf 15690632610948) (lf 7469963909544976) (lf 15690632610948) (lf 15690632610948)) (node (lf 50166443) (lf 27424520232) (lf 50166443) (lf 50166443)) (node (lf 47699) (lf 6697143594672136) (lf 47699) (lf 47699)) (node (lf 218393) (lf 6908392636441648) (lf 218393) (lf 218393))))) (node (node (node (node (lf 69253) (lf 201009) (lf 16793905170480) (lf 69253)) (node (lf 6587436581) (lf 7259819748120592) (lf 6587436581) (lf 6587436581)) (node (lf 50690733) (lf 8948810818018348) (lf 50690733) (lf 50690733)) (node (lf 59095765) (lf 7331286930716680) (lf 59095765) (lf 59095765))) (node (node (lf 22722978441) (lf 215971) (lf 17624179727422) (lf 22722978441)) (node (lf 14645746219) (lf 8947708622027800) (lf 14645746219) (lf 14645746219)) (node (lf 104131) (lf 13218599698486) (lf 104131) (lf 104131)) (node (lf 62771943) (lf 34405900300) (lf 62771943) (lf 62771943))) (node (node (lf 12853775) (lf 15415081746462) (lf 12853775) (lf 12853775)) (node (lf 8386960926004366) (lf 8952244107526168) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31864494795) (lf 17484865404000) (lf 31864494795) (lf 31864494795)) (node (lf 16455422287022) (lf 17616115622932) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 14868143221896) (lf 53538851) (lf 14868143221896) (lf 14868143221896)) (node (lf 24878343831) (lf 8951420279105566) (lf 24878343831) (lf 24878343831)) (node (lf 32940337813) (lf 67234015) (lf 32940337813) (lf 32940337813)) (node (lf 13449173914926142) (lf 16799270754340) (lf 13449173914926142) (lf 13449173914926142)))) (node (node (node (lf 3412485) (lf 211265) (lf 16792831948850) (lf 3412485)) (node (lf 7663276553) (lf 14043238657040) (lf 7663276553) (lf 7663276553)) (node (lf 50691743) (lf 14045661925420) (lf 50691743) (lf 50691743)) (node (lf 34553049809) (lf 8390116636153864) (lf 34553049809) (lf 34553049809))) (node (node (lf 53302923) (lf 217471) (lf 34423820392) (lf 53302923)) (node (lf 31855040165) (lf 7259820821862424) (lf 31855040165) (lf 31855040165)) (node (lf 8036632797480068) (lf 8952248134058038) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 31332864681) (lf 34409577484) (lf 31332864681) (lf 31332864681))) (node (node (lf 23660403848) (lf 13217267744812) (lf 23660403848) (lf 23660403848)) (node (lf 12866065) (lf 6415396690745374) (lf 12866065) (lf 12866065)) (node (lf 6020685853485730830) (lf 14527762571272) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 25303558692912) (lf 7329778860313636) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 17055257) (lf 30107564128) (lf 17055257) (lf 17055257)) (node (lf 94777) (lf 11842331105320) (lf 94777) (lf 94777)) (node (lf 111255) (lf 16786646899720) (lf 111255) (lf 111255)) (node (lf 34560655552) (lf 16792291930150) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 3936775) (lf 211285) (lf 16793907267640) (lf 3936775)) (node (lf 31321313957) (lf 7472850127589392) (lf 31321313957) (lf 31321313957)) (node (lf 34275683999) (lf 15416280793132) (lf 34275683999) (lf 34275683999)) (node (lf 124647) (lf 11704333781004) (lf 124647) (lf 124647))) (node (node (lf 4866635143709728266) (lf 15419373043728) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 6589009423) (lf 8949357889481752) (lf 6589009423) (lf 6589009423)) (node (lf 14112033289) (lf 7895481355115584) (lf 14112033289) (lf 14112033289)) (node (lf 62772939) (lf 16787453782030) (lf 62772939) (lf 62772939))) (node (node (lf 55915157) (lf 13426113413166) (lf 55915157) (lf 55915157)) (node (lf 13217941772432) (lf 7049402587835422) (lf 13217941772432) (lf 13217941772432)) (node (lf 25469519) (lf 34418280484) (lf 25469519) (lf 25469519)) (node (lf 33354359) (lf 16791217659940) (lf 33354359) (lf 33354359))) (node (node (lf 87715) (lf 7891764060893200) (lf 87715) (lf 87715)) (node (lf 16257413657) (lf 8949360036965416) (lf 16257413657) (lf 16257413657)) (node (lf 31769177) (lf 7329775102217224) (lf 31769177) (lf 31769177)) (node (lf 208137) (lf 17615852953642) (lf 208137) (lf 208137)))) (node (node (node (lf 9808650761) (lf 220075) (lf 8317830725410876) (lf 9808650761)) (node (lf 10492233063875594) (lf 8951418400057360) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 34544647869) (lf 14595955140654) (lf 34544647869) (lf 34544647869)) (node (lf 26511909) (lf 12117457523724) (lf 26511909) (lf 26511909))) (node (node (lf 27829018247) (lf 21917399064) (lf 27829018247) (lf 27829018247)) (node (lf 23802498703) (lf 14183632509976) (lf 23802498703) (lf 23802498703)) (node (lf 31325522569) (lf 7895894745720904) (lf 31325522569) (lf 31325522569)) (node (lf 122479) (lf 17617456232462) (lf 122479) (lf 122479))) (node (node (lf 6414433838244998) (lf 14182435036224) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16019989) (lf 7472852006637598) (lf 16019989) (lf 16019989)) (node (lf 30253879953) (lf 16246164740152) (lf 30253879953) (lf 30253879953)) (node (lf 128635) (lf 16792828278820) (lf 128635) (lf 128635))) (node (node (lf 5298136284355380230) (lf 8947707548285968) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 65895083) (lf 14591109146664) (lf 65895083) (lf 65895083)) (node (lf 63059) (lf 8315624722817032) (lf 63059) (lf 63059)) (node (lf 198949) (lf 7331017421516848) (lf 198949) (lf 198949))))) (node (node (node (node (lf 99973) (lf 202035) (lf 16795515789360) (lf 99973)) (node (lf 7663276583) (lf 11839109879824) (lf 7663276583) (lf 7663276583)) (node (lf 17062723127) (lf 7893829403307052) (lf 17062723127) (lf 17062723127)) (node (lf 113365) (lf 16793089375240) (lf 113365) (lf 113365))) (node (node (lf 5921439234722948) (lf 199555) (lf 16798742270020) (lf 5921439234722948)) (node (lf 14642600485) (lf 6766964731039768) (lf 14642600485) (lf 14642600485)) (node (lf 11405518674625540) (lf 7895067696074806) (lf 11405518674625540) (lf 11405518674625540)) (node (lf 62770887) (lf 15967641956364) (lf 62770887) (lf 62770887))) (node (node (lf 6581131785) (lf 26213939230) (lf 6581131785) (lf 6581131785)) (node (lf 8737021485) (lf 6063278089326622) (lf 8737021485) (lf 8737021485)) (node (lf 31867642573) (lf 8952251355283534) (lf 31867642573) (lf 31867642573)) (node (lf 29153897) (lf 17617457805332) (lf 29153897) (lf 29153897))) (node (node (lf 112788) (lf 34144863870) (lf 112788) (lf 112788)) (node (lf 24878337687) (lf 21238968350) (lf 24878337687) (lf 24878337687)) (node (lf 7755433910044820) (lf 12662652016648) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34560931519) (lf 34423785508) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 9705989) (lf 222127) (lf 16799274424370) (lf 9705989)) (node (lf 23800925861) (lf 12526303603728) (lf 23800925861) (lf 23800925861)) (node (lf 34276212407) (lf 8950597524426796) (lf 34276212407) (lf 34276212407)) (node (lf 17622443342032) (lf 34423771144) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 9432437527680004) (lf 13420736819216) (lf 34423823470) (lf 9432437527680004)) (node (lf 31859235493) (lf 11840183621656) (lf 31859235493) (lf 31859235493)) (node (lf 52792967) (lf 7472856570040384) (lf 52792967) (lf 52792967)) (node (lf 16042568028328) (lf 16245742149644) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 27963499144) (lf 14182429793324) (lf 27963499144) (lf 27963499144)) (node (lf 25950510765) (lf 7259821627168798) (lf 25950510765) (lf 25950510765)) (node (lf 32132931215) (lf 31730751500) (lf 32132931215) (lf 32132931215)) (node (lf 65923827) (lf 6204153822991396) (lf 65923827) (lf 65923827))) (node (node (lf 25461279) (lf 51181688) (lf 25461279) (lf 25461279)) (node (lf 31748663) (lf 7471066642406440) (lf 31748663) (lf 31748663)) (node (lf 114375) (lf 6203737748031496) (lf 114375) (lf 114375)) (node (lf 199555) (lf 17617462523942) (lf 199555) (lf 199555)))) (node (node (node (lf 39654023) (lf 218453) (lf 16795517886520) (lf 39654023)) (node (lf 31319216777) (lf 14183630412816) (lf 31319216777) (lf 31319216777)) (node (lf 8740698673) (lf 17477865633836) (lf 8740698673) (lf 8740698673)) (node (lf 120515) (lf 13491046991884) (lf 120515) (lf 120515))) (node (node (lf 23526186635) (lf 11222520970264) (lf 23526186635) (lf 23526186635)) (node (lf 6319525391) (lf 7472301445513240) (lf 6319525391) (lf 6319525391)) (node (lf 5912387943877871624) (lf 14594330372160) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 121453) (lf 6907426000357390) (lf 121453) (lf 121453))) (node (node (lf 77335) (lf 15419380908078) (lf 77335) (lf 77335)) (node (lf 10774259140674578) (lf 12528182651934) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 13040390673) (lf 14524551819312) (lf 13040390673) (lf 13040390673)) (node (lf 66973427) (lf 6627328363884580) (lf 66973427) (lf 66973427))) (node (node (lf 26497573) (lf 5921851526102032) (lf 26497573) (lf 26497573)) (node (lf 24878338713) (lf 13216719601704) (lf 24878338713) (lf 24878338713)) (node (lf 31765017) (lf 6204150064894984) (lf 31765017) (lf 31765017)) (node (lf 206093) (lf 8316453919946794) (lf 206093) (lf 206093)))) (node (node (node (lf 4758337232222555140) (lf 203117) (lf 16798740172860) (lf 4758337232222555140)) (node (lf 61692587) (lf 19359920144) (lf 61692587) (lf 61692587)) (node (lf 25953661617) (lf 14591914453038) (lf 25953661617) (lf 25953661617)) (node (lf 61196965) (lf 16240641856524) (lf 61196965) (lf 61196965))) (node (node (lf 7259957204161670) (lf 11566791020574) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32124526223) (lf 27420325912) (lf 32124526223) (lf 32124526223)) (node (lf 7614145052117128) (lf 8952250549977160) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29138479) (lf 16795506876430) (lf 29138479) (lf 29138479))) (node (node (lf 7656974857) (lf 25812594752) (lf 7656974857) (lf 7656974857)) (node (lf 21173666604052) (lf 8950595645378590) (lf 21173666604052) (lf 21173666604052)) (node (lf 15421268398224) (lf 16246165788732) (lf 15421268398224) (lf 15421268398224)) (node (lf 66975467) (lf 17617730436132) (lf 66975467) (lf 66975467))) (node (node (lf 5299825684776764422) (lf 6766963657297936) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25550742698) (lf 8952246255009832) (lf 25550742698) (lf 25550742698)) (node (lf 113355) (lf 7330599735944200) (lf 113355) (lf 113355)) (node (lf 208165) (lf 17616928272432) (lf 208165) (lf 208165))))) (node (node (node (node (lf 99975) (lf 214325) (lf 8390122004863024) (lf 99975)) (node (lf 14107824679) (lf 14042164911120) (lf 14107824679) (lf 14107824679)) (node (lf 8470158879) (lf 7050091661656108) (lf 8470158879) (lf 8470158879)) (node (lf 65119) (lf 8177086256685064) (lf 65119) (lf 65119))) (node (node (lf 7048439728771718) (lf 213919) (lf 34423801924) (lf 7048439728771718)) (node (lf 8199096845) (lf 7892864646271000) (lf 8199096845) (lf 8199096845)) (node (lf 28642218693) (lf 15420590964790) (lf 28642218693) (lf 28642218693)) (node (lf 119401) (lf 13081949796364) (lf 119401) (lf 119401))) (node (node (lf 10884489741) (lf 13423427475496) (lf 10884489741) (lf 10884489741)) (node (lf 12869161) (lf 7048440515153950) (lf 12869161) (lf 12869161)) (node (lf 16245767640260) (lf 8952252160589908) (lf 16245767640260) (lf 16245767640260)) (node (lf 29151793) (lf 16799266560020) (lf 29151793) (lf 29151793))) (node (node (lf 57768084) (lf 27700031566) (lf 57768084) (lf 57768084)) (node (lf 25683644055) (lf 6415398032922664) (lf 25683644055) (lf 25683644055)) (node (lf 60999) (lf 16236078438408) (lf 60999) (lf 60999)) (node (lf 9024756340350174) (lf 8174891259944998) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 39129733) (lf 209221) (lf 6697974670850104) (lf 39129733)) (node (lf 23800925833) (lf 14044580839440) (lf 23800925833) (lf 23800925833)) (node (lf 50163375) (lf 27425566764) (lf 50163375) (lf 50163375)) (node (lf 54887) (lf 13075775757324) (lf 54887) (lf 54887))) (node (node (lf 73231) (lf 13423689620496) (lf 73231) (lf 73231)) (node (lf 16243074880676) (lf 14042167008280) (lf 16243074880676) (lf 16243074880676)) (node (lf 8106588688450694) (lf 8950600208781376) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29153899) (lf 34420609036) (lf 29153899) (lf 29153899))) (node (node (lf 14455020267667) (lf 15419380383788) (lf 14455020267667) (lf 14455020267667)) (node (lf 25950510737) (lf 11840988928030) (lf 25950510737) (lf 25950510737)) (node (lf 7825252091006094) (lf 14522128550932) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8813030826419378) (lf 8315216164049956) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 25461265) (lf 6062176698642448) (lf 25461265) (lf 25461265)) (node (lf 16255315481) (lf 8948810281147432) (lf 16255315481) (lf 16255315481)) (node (lf 126615) (lf 7329637663262728) (lf 126615) (lf 126615)) (node (lf 206083) (lf 8177090283216934) (lf 206083) (lf 206083)))) (node (node (node (lf 43851399) (lf 214359) (lf 8390123078604856) (lf 43851399)) (node (lf 8174891678910600) (lf 27418228752) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17071665) (lf 7261198164197422) (lf 17071665) (lf 17071665)) (node (lf 100003) (lf 16377276024844) (lf 100003) (lf 100003))) (node (node (lf 27821153927) (lf 13423691717656) (lf 27821153927) (lf 27821153927)) (node (lf 8468057615) (lf 8950045084254232) (lf 8468057615) (lf 8468057615)) (node (lf 31327621831) (lf 8952249476235328) (lf 31327621831) (lf 31327621831)) (node (lf 12815647313020972) (lf 7330463102296078) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 40185491) (lf 27431627830) (lf 40185491) (lf 40185491)) (node (lf 16654588003474) (lf 14044584509470) (lf 16654588003474) (lf 16654588003474)) (node (lf 30253883085) (lf 34405918256) (lf 30253883085) (lf 30253883085)) (node (lf 64868023) (lf 8386546981433380) (lf 64868023) (lf 64868023))) (node (node (lf 30780246661) (lf 6766276462525456) (lf 30780246661) (lf 30780246661)) (node (lf 24878076056) (lf 13766475419688) (lf 24878076056) (lf 24878076056)) (node (lf 59093705) (lf 17615038731272) (lf 59093705) (lf 59093705)) (node (lf 206095) (lf 17623369175082) (lf 206095) (lf 206095)))) (node (node (node (lf 20573393543) (lf 215409) (lf 17623910766652) (lf 20573393543)) (node (lf 6588487205) (lf 6766277536267288) (lf 6588487205) (lf 6588487205)) (node (lf 13288409755824) (lf 23386452014) (lf 13288409755824) (lf 13288409755824)) (node (lf 64342725) (lf 12668020744204) (lf 64342725) (lf 64342725))) (node (node (lf 74257) (lf 13423693290526) (lf 74257) (lf 74257)) (node (lf 32128196267) (lf 14176645848088) (lf 32128196267) (lf 32128196267)) (node (lf 8177645701662856) (lf 27702392910) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 34288293551) (lf 16799533423630) (lf 34288293551) (lf 34288293551))) (node (node (lf 24870465173) (lf 17480559688768) (lf 24870465173) (lf 24870465173)) (node (lf 7664854567) (lf 27421896734) (lf 7664854567) (lf 7664854567)) (node (lf 109267) (lf 32804538436) (lf 109267) (lf 109267)) (node (lf 26130210412636) (lf 8177090014781476) (lf 26130210412636) (lf 26130210412636))) (node (node (lf 31052357287) (lf 11564230922256) (lf 31052357287) (lf 31052357287)) (node (lf 33604330666) (lf 6767379732257836) (lf 33604330666) (lf 33604330666)) (node (lf 108235) (lf 6908799584595976) (lf 108235) (lf 108235)) (node (lf 204071) (lf 8316454725253168) (lf 204071) (lf 204071)))))) (node (node (node (node (node (lf 9735) (lf 207147) (lf 7331842055243824) (lf 9735)) (node (lf 8104935117636742) (lf 6767238535206928) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 50690733) (lf 7893279647489068) (lf 50690733) (lf 50690733)) (node (lf 25475669) (lf 16792284065800) (lf 25475669) (lf 25475669))) (node (node (lf 20573393541) (lf 211321) (lf 17623374417982) (lf 20573393541)) (node (lf 6051088909) (lf 7892177451498520) (lf 6051088909) (lf 6051088909)) (node (lf 35395) (lf 7472305472045110) (lf 35395) (lf 35395)) (node (lf 29151847) (lf 16241447165964) (lf 29151847) (lf 29151847))) (node (node (lf 4464137) (lf 27431615518) (lf 4464137) (lf 4464137)) (node (lf 32128196239) (lf 8951419473799192) (lf 32128196239) (lf 32128196239)) (node (lf 54367883) (lf 17483254791252) (lf 54367883) (lf 54367883)) (node (lf 34288279215) (lf 16791213465620) (lf 34288279215) (lf 34288279215))) (node (node (lf 14863981684872) (lf 28507719252) (lf 14863981684872) (lf 14863981684872)) (node (lf 5588619561984085014) (lf 7895889108576286) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 11969020535546948) (lf 34421659731) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 130687) (lf 8319476771639332) (lf 130687) (lf 130687)))) (node (node (node (lf 99987) (lf 197951) (lf 34423791664) (lf 99987)) (node (lf 7661177353) (lf 8948807059921936) (lf 7661177353) (lf 7661177353)) (node (lf 11197297448213534) (lf 13217256472620) (lf 11197297448213534) (lf 11197297448213534)) (node (lf 114335) (lf 8389841758244872) (lf 114335) (lf 114335))) (node (node (lf 11279883) (lf 211867) (lf 34423808080) (lf 11279883)) (node (lf 25413638827) (lf 6767239608948760) (lf 25413638827) (lf 25413638827)) (node (lf 7473132551373956) (lf 8951423500331062) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 16267907625) (lf 16380497262604) (lf 16267907625) (lf 16267907625))) (node (node (lf 28089589385) (lf 11980317154348) (lf 28089589385) (lf 28089589385)) (node (lf 17064493) (lf 11566111019038) (lf 17064493) (lf 17064493)) (node (lf 6020685853485732934) (lf 14519709476872) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 27566641) (lf 6626091413294116) (lf 27566641) (lf 27566641))) (node (node (lf 29846224526) (lf 28505337940) (lf 29846224526) (lf 29846224526)) (node (lf 8668024526163094) (lf 7470929203451944) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 114393) (lf 6694807132445704) (lf 114393) (lf 114393)) (node (lf 67501280) (lf 6697697377021990) (lf 67501280) (lf 67501280)))) (node (node (node (lf 51726981) (lf 215375) (lf 8175855748545592) (lf 51726981)) (node (lf 23800924809) (lf 13213499424784) (lf 23800924809) (lf 23800924809)) (node (lf 66944671) (lf 14591646017580) (lf 66944671) (lf 66944671)) (node (lf 117443) (lf 32787933196) (lf 117443) (lf 117443))) (node (node (lf 10615537167) (lf 13770105589776) (lf 10615537167) (lf 10615537167)) (node (lf 6589011471) (lf 7893826718952472) (lf 6589011471) (lf 6589011471)) (node (lf 14112034313) (lf 27430811712) (lf 14112034313) (lf 14112034313)) (node (lf 62248651) (lf 34422184972) (lf 62248651) (lf 62248651))) (node (node (lf 40184467) (lf 17480964701228) (lf 40184467) (lf 40184467)) (node (lf 6767586187497616) (lf 11978426833950) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 13040393801) (lf 34418272276) (lf 13040393801) (lf 13040393801)) (node (lf 32946899156) (lf 7330466055086116) (lf 32946899156) (lf 32946899156))) (node (node (lf 26147) (lf 14039212109840) (lf 26147) (lf 26147)) (node (lf 31748649) (lf 7893828866436136) (lf 31748649) (lf 31748649)) (node (lf 31765077) (lf 6203875186985992) (lf 31765077) (lf 31765077)) (node (lf 200969) (lf 6486041923969066) (lf 200969) (lf 200969)))) (node (node (node (lf 70153) (lf 215393) (lf 16793103006780) (lf 70153)) (node (lf 10488109895271434) (lf 7895887229528080) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 11263474171670576) (lf 14045662449710) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 27576869) (lf 15965226028044) (lf 27576869) (lf 27576869))) (node (node (lf 27824823947) (lf 15419375140888) (lf 27824823947) (lf 27824823947)) (node (lf 23802500751) (lf 13764327936024) (lf 23802500751) (lf 23802500751)) (node (lf 28104297097) (lf 27432906824) (lf 28104297097) (lf 28104297097)) (node (lf 31871047852) (lf 16792285638670) (lf 31871047852) (lf 31871047852))) (node (node (lf 41758343) (lf 13770118172736) (lf 41758343) (lf 41758343)) (node (lf 16016917) (lf 13215378472990) (lf 16016917) (lf 16016917)) (node (lf 30253882057) (lf 34418287666) (lf 30253882057) (lf 30253882057)) (node (lf 13237654827085880) (lf 7331290688813092) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 15691169481860) (lf 7892176377756688) (lf 15691169481860) (lf 15691169481860)) (node (lf 65896125) (lf 17482171612200) (lf 65896125) (lf 65896125)) (node (lf 47691) (lf 6908249828777992) (lf 47691) (lf 47691)) (node (lf 220441) (lf 16791489242160) (lf 220441) (lf 220441))))) (node (node (node (node (lf 71301) (lf 203057) (lf 8177091625394224) (lf 71301)) (node (lf 7661178405) (lf 7470925982226448) (lf 7661178405) (lf 7661178405)) (node (lf 97855) (lf 6767929488075820) (lf 97855) (lf 97855)) (node (lf 59095757) (lf 8175711867140104) (lf 59095757) (lf 59095757))) (node (node (lf 27017945737) (lf 217465) (lf 34423798846) (lf 27017945737)) (node (lf 14641550861) (lf 6063277284020248) (lf 14641550861) (lf 14641550861)) (node (lf 100933) (lf 8950049110786102) (lf 100933) (lf 100933)) (node (lf 64869095) (lf 32795812876) (lf 64869095) (lf 64869095))) (node (node (lf 21242383) (lf 15419376713758) (lf 21242383) (lf 21242383)) (node (lf 8386960926002318) (lf 20433661976) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31863445189) (lf 53540984) (lf 31863445189) (lf 31863445189)) (node (lf 17486886575278) (lf 16792287211540) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 14868143220872) (lf 53538883) (lf 14868143220872) (lf 14868143220872)) (node (lf 33200369331) (lf 15414400696350) (lf 33200369331) (lf 33200369331)) (node (lf 32941386389) (lf 9776422983688) (lf 32941386389) (lf 32941386389)) (node (lf 13449173378055230) (lf 17623904475172) (lf 13449173378055230) (lf 13449173378055230)))) (node (node (node (lf 9703941) (lf 213313) (lf 17617465669682) (lf 9703941)) (node (lf 14107828777) (lf 7260506942893072) (lf 14107828777) (lf 14107828777)) (node (lf 66945727) (lf 7472853885685804) (lf 66945727) (lf 66945727)) (node (lf 9022690991124688) (lf 16799263414280) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 27156618379) (lf 219519) (lf 16799558065260) (lf 27156618379)) (node (lf 25413638821) (lf 7470927055968280) (lf 25413638821) (lf 25413638821)) (node (lf 101959) (lf 17479207811126) (lf 101959) (lf 101959)) (node (lf 31333140680) (lf 16244131530764) (lf 31333140680) (lf 31333140680))) (node (node (lf 27955371144) (lf 13426112888876) (lf 27955371144) (lf 27955371144)) (node (lf 17064465) (lf 6767240414255134) (lf 17064465) (lf 17064465)) (node (lf 28105873039) (lf 15352396292104) (lf 28105873039) (lf 28105873039)) (node (lf 25303290257456) (lf 8174203796737060) (lf 25303290257456) (lf 25303290257456))) (node (node (lf 25443865) (lf 30115952736) (lf 25443865) (lf 25443865)) (node (lf 17068599) (lf 8948672842192936) (lf 17068599) (lf 17068599)) (node (lf 108231) (lf 6202638236395528) (lf 108231) (lf 108231)) (node (lf 34560655552) (lf 17616925650982) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 10228231) (lf 212309) (lf 17618540988472) (lf 10228231)) (node (lf 31317117577) (lf 7895062595801104) (lf 31317117577) (lf 31317117577)) (node (lf 34275679903) (lf 8952246791880748) (lf 34275679903) (lf 34275679903)) (node (lf 118467) (lf 12116652214284) (lf 118467) (lf 118467))) (node (node (lf 4866635143709728262) (lf 21915299856) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 14911036967) (lf 7050088977301528) (lf 14911036967) (lf 14911036967)) (node (lf 14114132489) (lf 14182014557248) (lf 14114132489) (lf 14114132489)) (node (lf 62772907) (lf 5851894829828110) (lf 62772907) (lf 62772907))) (node (node (lf 28628560517) (lf 13770113454126) (lf 28628560517) (lf 28628560517)) (node (lf 13217941770384) (lf 14043242327070) (lf 13217941770384) (lf 13217941770384)) (node (lf 13040393745) (lf 16246160021542) (lf 13040393745) (lf 13040393745)) (node (lf 31780407) (lf 17615851380772) (lf 31780407) (lf 31780407))) (node (node (lf 91811) (lf 10464719286288) (lf 91811) (lf 91811)) (node (lf 16255308313) (lf 14044587130920) (lf 16255308313) (lf 16255308313)) (node (lf 25473561) (lf 8174200038640648) (lf 25473561) (lf 25473561)) (node (lf 198925) (lf 6627329169190954) (lf 198925) (lf 198925)))) (node (node (node (lf 9808654857) (lf 197987) (lf 16795518935100) (lf 9808654857)) (node (lf 10492233332311050) (lf 15412521648144) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 25954185905) (lf 15420588867630) (lf 25954185905) (lf 25954185905)) (node (lf 62247653) (lf 12667215434764) (lf 62247653) (lf 62247653))) (node (node (lf 27829026447) (lf 26212366360) (lf 27829026447) (lf 27829026447)) (node (lf 32124526247) (lf 14595949373464) (lf 32124526247) (lf 32124526247)) (node (lf 31329723081) (lf 8951425916250184) (lf 31329723081) (lf 31329723081)) (node (lf 29150799) (lf 16793090948110) (lf 29150799) (lf 29150799))) (node (node (lf 78361) (lf 14594341644352) (lf 78361) (lf 78361)) (node (lf 14961173) (lf 7895064474849310) (lf 14961173) (lf 14961173)) (node (lf 15421268400328) (lf 32797402680) (lf 15421268400328) (lf 15421268400328)) (node (lf 33356411) (lf 17617461999652) (lf 33356411) (lf 33356411))) (node (node (lf 5299825684777029154) (lf 6063276210278416) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50161323) (lf 14591110195240) (lf 50161323) (lf 50161323)) (node (lf 63051) (lf 16791210319880) (lf 63051) (lf 63051)) (node (lf 199973) (lf 8175442357940272) (lf 199973) (lf 199973))))) (node (node (node (node (lf 71303) (lf 205107) (lf 8319478382252080) (lf 71303)) (node (lf 6587436553) (lf 8948669620967440) (lf 6587436553) (lf 6587436553)) (node (lf 8740691487) (lf 12530061700140) (lf 8740691487) (lf 8740691487)) (node (lf 113357) (lf 17617723096072) (lf 113357) (lf 113357))) (node (node (lf 7047339141565572) (lf 201607) (lf 8390124689217604) (lf 7047339141565572)) (node (lf 8200149517) (lf 7048439709847576) (lf 8200149517) (lf 8200149517)) (node (lf 11406618186253316) (lf 8950598866604086) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 62770855) (lf 16242520911884) (lf 62770855) (lf 62770855))) (node (node (lf 10876099081) (lf 17476666063902) (lf 10876099081) (lf 10876099081)) (node (lf 12869165) (lf 6133646834028574) (lf 12869165) (lf 12869165)) (node (lf 31867640517) (lf 17482429036622) (lf 31867640517) (lf 31867640517)) (node (lf 29153873) (lf 16795508449300) (lf 29153873) (lf 29153873))) (node (node (lf 57768084) (lf 34144880254) (lf 57768084) (lf 57768084)) (node (lf 33200369319) (lf 17475986583582) (lf 33200369319) (lf 33200369319)) (node (lf 8600134121530516) (lf 13074970449928) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34560929519) (lf 17615046595622) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 18094597) (lf 198981) (lf 17623908145202) (lf 18094597)) (node (lf 24874667685) (lf 12526304652304) (lf 24874667685) (lf 24874667685)) (node (lf 25954180767) (lf 14183637752876) (lf 25954180767) (lf 25954180767)) (node (lf 17622443339984) (lf 11289062546444) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 18422729546250) (lf 11222518873104) (lf 18422729546250) (lf 18422729546250)) (node (lf 12942929384612) (lf 8948670694709272) (lf 12942929384612) (lf 12942929384612)) (node (lf 60661447) (lf 7895069038252096) (lf 60661447) (lf 60661447)) (node (lf 31333126312) (lf 32803692556) (lf 31333126312) (lf 31333126312))) (node (node (lf 13380115) (lf 14591657289772) (lf 13380115) (lf 13380115)) (node (lf 23802501777) (lf 7470927861274654) (lf 23802501777) (lf 23802501777)) (node (lf 32132404879) (lf 64071180) (lf 32132404879) (lf 32132404879)) (node (lf 64349875) (lf 6485628801799204) (lf 64349875) (lf 64349875))) (node (node (lf 17052177) (lf 34134097020) (lf 17052177) (lf 17052177)) (node (lf 16257413687) (lf 7893279110618152) (lf 16257413687) (lf 16257413687)) (node (lf 126687) (lf 6485212726839304) (lf 126687) (lf 126687)) (node (lf 201607) (lf 16793097239590) (lf 201607) (lf 201607)))) (node (node (node (lf 43848327) (lf 221525) (lf 8319479455993912) (lf 43848327)) (node (lf 31321313929) (lf 14595947276304) (lf 31321313929) (lf 31321313929)) (node (lf 17071677) (lf 6767929756511278) (lf 17071677) (lf 17071677)) (node (lf 120483) (lf 14315683858444) (lf 120483) (lf 120483))) (node (node (lf 27821153931) (lf 13421544225816) (lf 27821153931) (lf 27821153931)) (node (lf 14910510631) (lf 7894513913724952) (lf 14910510631) (lf 14910510631)) (node (lf 28104298181) (lf 14594331420736) (lf 28104298181) (lf 28104298181)) (node (lf 32823915) (lf 7329638468569102) (lf 32823915) (lf 32823915))) (node (node (lf 8139287) (lf 23396677678) (lf 8139287) (lf 8139287)) (node (lf 48064147) (lf 12528183700510) (lf 48064147) (lf 48064147)) (node (lf 21271057) (lf 32795305520) (lf 21271057) (lf 21271057)) (node (lf 64874167) (lf 7331015810904100) (lf 64874167) (lf 64874167))) (node (node (lf 5263725831013024772) (lf 6062589015505936) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25952604825) (lf 13216720650280) (lf 25952604825) (lf 25952604825)) (node (lf 59093717) (lf 6485625043702792) (lf 59093717) (lf 59093717)) (node (lf 208141) (lf 17617463572522) (lf 208141) (lf 208141)))) (node (node (node (lf 4758337233296296964) (lf 209263) (lf 17623373893692) (lf 4758337233296296964)) (node (lf 45962891) (lf 17474107535376) (lf 45962891) (lf 45962891)) (node (lf 34544646841) (lf 15416548180014) (lf 34544646841) (lf 34544646841)) (node (lf 64346853) (lf 32793711628) (lf 64346853) (lf 64346853))) (node (node (lf 7259959083474570) (lf 11841668929566) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 25681548967) (lf 17482167417880) (lf 25681548967) (lf 25681548967)) (node (lf 8177095005538440) (lf 14596231440462) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17074789935) (lf 16798728114190) (lf 17074789935) (lf 17074789935))) (node (node (lf 14955017) (lf 26222850112) (lf 14955017) (lf 14955017)) (node (lf 21173666596884) (lf 14183634082846) (lf 21173666596884) (lf 21173666596884)) (node (lf 15421267873936) (lf 34415147068) (lf 15421267873936) (lf 15421267873936)) (node (lf 130811) (lf 7331840444631076) (lf 130811) (lf 130811))) (node (node (lf 24607806119) (lf 7048438636105744) (lf 24607806119) (lf 24607806119)) (node (lf 33604335794) (lf 22581145640) (lf 33604335794) (lf 33604335794)) (node (lf 128733) (lf 8315762161771528) (lf 128733) (lf 128733)) (node (lf 197927) (lf 6697973597108272) (lf 197927) (lf 197927))))) (node (node (node (node (lf 75403) (lf 219445) (lf 16799273900080) (lf 75403)) (node (lf 14103629321) (lf 7471063421180944) (lf 14103629321) (lf 14103629321)) (node (lf 17062194735) (lf 14044588179500) (lf 17062194735) (lf 17062194735)) (node (lf 48671) (lf 8317823746088968) (lf 48671) (lf 48671))) (node (node (lf 7048439728771716) (lf 215421) (lf 8389851421921360) (lf 7048439728771716)) (node (lf 14645746213) (lf 11565304664088) (lf 14645746213) (lf 14645746213)) (node (lf 30789702341) (lf 27428188214) (lf 30789702341) (lf 30789702341)) (node (lf 31773287) (lf 13494268229644) (lf 31773287) (lf 31773287))) (node (node (lf 12853769) (lf 13770111881256) (lf 12853769) (lf 12853769)) (node (lf 17064495) (lf 14041363271710) (lf 17064495) (lf 17064495)) (node (lf 16247379040970) (lf 28486725716) (lf 16247379040970) (lf 16247379040970)) (node (lf 29139505) (lf 17623900280852) (lf 29139505) (lf 29139505))) (node (node (lf 81439) (lf 27700033614) (lf 81439) (lf 81439)) (node (lf 33201942183) (lf 6767241756432424) (lf 33201942183) (lf 33201942183)) (node (lf 36375) (lf 34395396104) (lf 36375) (lf 36375)) (node (lf 9024756340341950) (lf 16791218184230) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 43324037) (lf 213321) (lf 8175718309591096) (lf 43324037)) (node (lf 31319216807) (lf 7261194137665552) (lf 31319216807) (lf 31319216807)) (node (lf 50163359) (lf 27425568812) (lf 50163359) (lf 50163359)) (node (lf 6381115388755739682) (lf 14312731057164) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 6316368399) (lf 12526286292496) (lf 6316368399) (lf 6316368399)) (node (lf 16243075668644) (lf 7893276963134488) (lf 16243075668644) (lf 16243075668644)) (node (lf 102985) (lf 14183642995776) (lf 102985) (lf 102985)) (node (lf 28628523) (lf 16386939738124) (lf 28628523) (lf 28628523))) (node (node (lf 76309) (lf 26217607212) (lf 76309) (lf 76309)) (node (lf 25950509737) (lf 8948671500015646) (lf 25950509737) (lf 25950509737)) (node (lf 8389164252632206) (lf 14524544479252) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32946899156) (lf 17615046071332) (lf 32946899156) (lf 32946899156))) (node (node (lf 19804102078480) (lf 6132545443344400) (lf 19804102078480) (lf 19804102078480)) (node (lf 17068585) (lf 6767928951204904) (lf 17068585) (lf 17068585)) (node (lf 8670640303869078) (lf 8174062599686152) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 218023) (lf 17623368126502) (lf 218023) (lf 218023)))) (node (node (node (lf 52240007) (lf 218455) (lf 16799275997240) (lf 52240007)) (node (lf 8175441434724488) (lf 17482165320720) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 8740172337) (lf 7894516866514990) (lf 8740172337) (lf 8740172337)) (node (lf 8530729332999330) (lf 34402748428) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23529857679) (lf 13216056901656) (lf 23529857679) (lf 23529857679)) (node (lf 14914706983) (lf 14045656682520) (lf 14914706983) (lf 14914706983)) (node (lf 28104298121) (lf 25802371136) (lf 28104298121) (lf 28104298121)) (node (lf 31871310509) (lf 8315625528123406) (lf 31871310509) (lf 31871310509))) (node (node (lf 41759383) (lf 14182432414774) (lf 41759383) (lf 41759383)) (node (lf 16020019) (lf 7261196016713758) (lf 16020019) (lf 16020019)) (node (lf 28105874065) (lf 34415140912) (lf 28105874065) (lf 28105874065)) (node (lf 17487962426550) (lf 16792291405860) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 11842341913732) (lf 7047751441333264) (lf 11842341913732) (lf 11842341913732)) (node (lf 13219017609368) (lf 14595953567784) (lf 13219017609368) (lf 13219017609368)) (node (lf 59093657) (lf 6274931126460424) (lf 59093657) (lf 59093657)) (node (lf 211225) (lf 17623906048042) (lf 211225) (lf 211225)))) (node (node (node (lf 22720877191) (lf 216433) (lf 17624179203132) (lf 22720877191)) (node (lf 8200149547) (lf 7047752515075096) (lf 8200149547) (lf 8200149547)) (node (lf 17618139969720) (lf 17478134069294) (lf 17618139969720) (lf 17618139969720)) (node (lf 64342693) (lf 12942899699724) (lf 64342693) (lf 64342693))) (node (node (lf 2285640201) (lf 12528863702046) (lf 2285640201) (lf 2285640201)) (node (lf 32123999887) (lf 8951007156935704) (lf 32123999887) (lf 32123999887)) (node (lf 104011) (lf 17482449484878) (lf 104011) (lf 104011)) (node (lf 32139746991) (lf 34423774222) (lf 32139746991) (lf 32139746991))) (node (node (lf 24870464137) (lf 17480969944128) (lf 24870464137) (lf 24870464137)) (node (lf 8470687271) (lf 27421898782) (lf 8470687271) (lf 8470687271)) (node (lf 108227) (lf 16386402865235) (lf 108227) (lf 108227)) (node (lf 26130210412604) (lf 8317827504185380) (lf 26130210412604) (lf 26130210412604))) (node (node (lf 31052353159) (lf 11564231970832) (lf 31052353159) (lf 31052353159)) (node (lf 96829) (lf 7048854711065644) (lf 96829) (lf 96829)) (node (lf 128723) (lf 7331012052807688) (lf 128723) (lf 128723)) (node (lf 207143) (lf 16792831424560) (lf 207143) (lf 207143)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c9bd21269c3a09b83ce156a2290f3c46e6e6849a70e8d12105a2ca6eda2b24018f6e3fc83e200280024008f6a3e78f760eec1726cd426f3dd849a70e846e6e6a2ca88f9bea10583ce015808e0ee80866cd9b621b39c1a711826e8909bb509bc26e70c8cca2438d121f29c261c083de3fb8ff23da8f6e41b902624d86aa2c28e623a243cf3dd849a0f39c393fecf723fd43cf0e483ce3408cf688c9bd228ea22d3dde2326f48f7689c9bb53ddc4f60e4a2521269c3a11b9b9a344a2ca88f9bea105a2326f483ba0219b366d8852e09b9c1a71187ca70987023a083de3988ffa3dd86a98b3c3921b1a2578959b618b2e23e6faa2326f483928b2a1fe11b84726ff9c3a1af86c67069b62711808633f83ce15aa2298b2c58288c9bd20e4a2be6ff846e1269b9a167859a7109b52367815213c855a70ea22a6f462bf0e486be1b19c1a6d89c46155808633f83cd29cc91602f8a7234a897988fe2326f4839288f9b62021a2be0f38cea33da22a70e625b8969bb58b1cd7e13462bf88f9b620e4a2be8b0e2aa85c62bf0ed86b23a09c458aecdc28adcd8a3638c058ace2328979bd18abc32230162ab39b9c4525dcfee44a90150ffc39285c9c2609d80866969a5e25d83fe2468c062c78e8d0ffccbe01483fe32f80523ae82d61d449770e4a17209d808688c9bd26969a5e11b87a21c6871e1ea9b9a0a985962c6929a2df8cbe25d805188fe23e6eda24f893827e1f49c468a9e22630a833589cc5026cd623f88f86f289c9c460e48cfe39b83ce00886b988fe23e89cc3b689bdc4689ace6e3a0623f89a9bfe1b69c1a88f9c4589ac4ca105a2326f4846e1269b9a87f9c3a34483de3fc8f6e401a25f6cda24b0528502133623f88c9bd20e48cfe0f380566cd87c60528502709858a88f62330e4a26e89a9bfe89c9b621b1a24a1b6a25e6fa9bb67069c46105846a1248e6e0e28cfe6e69c3a0f38d1200886ba6cd87c61bc9c2640b83de88ca2a33fc912e401628311a8392171a2a20f18c82321a2818a8c01a007840a32584f1897e26e897623305284de35d8d7e3719c3d40bc5a688c9bb53ddcf7640b623316085be16ea2318a7c3920f3629b8a18f9d8a5c9120238d022544f5f3cd8f5d8a3c9120238d02255628b0e48cea0f0628744a90018a0c40a00b84f189cc08689b83928944a472d6875128eca462fa8a3989bc392158855e1529c3e7069b366eda27289b9c322448d020f2848a1249bfe8a09b628a3a292255a2868a262932c89c458a2c9128a289598a3c2761af9be98a2c05230b8a0a28f628700c896a0a98bc227d62836ff86da706627f4308fa989ecc2a2cb62773e99077442907589bdb3601b85621529bb605284f689b8f6a88d626f70f9b360528d7e0e2a26d89cc14a35f838a13d805605c8f9e3daa26f40084d989ac48a897c39289743bf0e483bd899c3920238d020f162634428fe1892e2566d8a24a6ff848a897e24e0f0625b1f49c19892c6da1b1a249895c086894c3ce893ccfe711624b70687d26fa622f498a22e0f3624738e9c41890c14a88fe23688ecf6a40084cd88dcf9e05c62336d49c420548d9e13c622f33da22b3919c3d375cc1a2eb8c61373cdce3218dd507cc38a02885aa0f841ef07b802e07c622739b8e89888db7a70686e26d85bcb8888aae6f262236f28aa26705bab6eaa1596f2d4aa2a494956ecc09e34483e16eae16638aa1696e5c39e01482760ca5b8b6e59b8a6ea85966ec5b976f29b961629b8d6f2c5a61619bc9887c4c212c8cea357621b35784923378579885c15a301621339b8ce239f620f2d38b4a882c156301563b445911a4184f835518f7f0a2980935ccd7258e8d465b84b3f44791223df8f824218fca2698b3e0bc6207447a203440908587fdb9a6f485866ed61fb3108bba2b68c6187dd4fe350951187cc1b20d14d733528d425924d6f35c8c8235b61ef3108afa2eb8b7d87ac4321069b7d879c2a60ca61e33108aba2808a7986acc4686a49d317da1dd26cc9d226c8b7d877cd9e38661db36884f1875e1d63938e4a82b61d77f78e427f861d31fd8ef73bd8ef232f49fb34483e527bc9fa2d489ed873c9122c88cfa25661cb0e48d020f34d973668d9630161c72f08315870cbc20c661bf432a1bb44e909d86dca0e2a161b30e4839612f4f233128b7e3c88c05425cf8242561af31189662808ab629e61ab2598a813d0ceee3d061a73108ace3078c5d868c7ae5924e236e39bc210e9bd5387ce223258e1d0c7c4f23688da6301430b0c78b5a0c2619f0b28351866c60a10461973388d5d864c12627c618f2ea877a3b2618b0c3831204687b166cd9b2860971e0d894dd860c36a0de93d166cd6ca66c83665224bc72f196ca66c835e56c4bc7860971e0d696112cccaf62cc8bc62c4618786187821d99915861d5b21d79591860c3760da951185fdc4270f8e326f4617b32b8c8685dc0860f345b30e285b2134617309d86b985bc3820eb5cab72a806a0179b3172adcaa0169b75) (ReplayFast.packedGroup 6 0x14f8faa3f68fe244a910a3fb900243a8fa62569bb6413902e0ee8a3a600983e17488027108d7a36e43bb40b800e6de9b3601a9c1a70f853e1bc8912022a2920ee82a613b81521ea825e1a3504f70f800e6de838201c86f205a9c1a14f8faa3f6912a40087166e687127098fee2569bb613880126cd8fe24428fa60039b7a01a838205c817600281fa41383e6105869d413cd1270e84a61a743bb0039b7a0e0808a01480960ee83ea3398d1270e4fab0039b7a413816a706800e6de853e33580721ac83826969a5e0eb89fa1059c3a7118ce28908e8b3a28d6235b8b1a34889e924dc90e24d4ebb3758e8505ac0721c59b9a1c49c26004839e1f49bb6169a25a05a9c3e6cd800e6de83827099b9a169a2c6400912a3ae416b23a800e6de83821599b3601aa2ce133900e4308faa05aa245896e25a6cd62db0e78e6e1ae62d70e78e761ae625b0039b7a143853a89662cf050814a0519bb66d48552364a27317384f101cc0720e7a2718aaccde37062570ed8fd926cc9b26cd49fb0039b7a333838227e62470039b7a0e086a21a68416129858270e84ce333900a89883ad88ecbea0cc4e630e78c8a1ae49fb0eba23288e40730039b7a01c8e6270687d26ed850e6cd40730038276888800e6de82766d880721ad8032004839e0e0a2561f487c623a9bb670989fa7118f7270fa2c6402910a3f883ae10587b188ec4266e64f7333b8e8127ec5821699b9a11d840126cc14a05843bb0039b7a0e09a5a697895626c9c3a10989fa00283b9398c00e6de853a6cd495b16984d21338c7a00283e9212c96a01440136f4800e6de80121069b9a10587160e7844a70e8d2610380c203180326969a5e1ae8c8a39c8b7e1ee8bc235a40136f4839e0039b7a0e0884a1c5a246160895a6ed84fa8aaa2ce10384868959c3a88e8e628b48fda44a90024378f72004814e710860a6d462d30039b7a0e0a2c988ec00e6de84fa160839e0e0a1728b49b62710807218283ae6d48fda053a2398b3c00e6de8c9a34b8d267109c3a333a2d18aae2aa8b3495b6f4884a89185f6710a17e38e9c3a337848625662471c5839e8aaa2ce10084121218d2e8919c398b4c39e0039b7a0e084fa1648d82134900a4428fe20eb807285c9b618b3c7168afc39e00c86b987fc14e3dc40133608d0e00445b336085b1212dbd26e6884a87f85961f79c25212dbd20039b7a0e0884a44a8fda8afa2568b2d04e0eb626b0039b7a413c06a6cd484b6e69bd2212a2693dbc1460818161212d04e4008fee0039b7a0e086f23db87120f68d0a31e8d16709800a0289c426d4a2be1359bb636785fe1f49c1a22a884a3c38e158afc00e6dea2b31499b3589ac39e89aa2738aa86b989bd0023fb84d21338c7a00283e189ad0026f4827689b800e6dea26a14884fa896626b0039b7a0e084d289a626f0039b7a09d90023fb9b9a6f4838231e83e20028f7289adbb61f4a2213dcc38213e84cd3dbc00e6de83821bc87166e6841a0f74933052800e6de838213389326e690063db8ff23f684ca0039b7a01a9c263dc9c3e15c857a335a16e1079bfe3aec8ea3ae9c45890cce61ec87c21c6871e0c189b22df8d2235a4ebb6e6800e6de8fda01a8cd685b842670e841e6ff841633887b21f082c68909bea1d586d23ae8eae6d8a2723a28b2270c6243338a2693dcc00e6de83827118cee890a16e31c83de1c08f71890ccee0039b7a6969a5e105841a10784266f49bfe70e8566706a2223588d6e1b28c9a3288d223479bea85c8e8a1c68bb22df49338909c3a34989326faa25689b9c3289cc90e0039b7a3f6806a85b841641b892e711897e3388d6589bdc46339a269895ccc289b49338909c3a349906e0039b7a1b086d26ff9b6271184863388d6a25f8932894dc32893cb223a449330039b7a01a890e33689322c28e91890cfda3e7814a0039b7a01a8cce85b841611284526f49bfe88c856623a9c3e38a9c42177869e05ac1fa05a623f022a1cd88cc3960039b7a706a2221b29bea711871639ba171004c4d60048c7d88bc2326cd4fa344b8fa188ad14e44341f34028ffa07c61773609c4140acca63854f673d98015409c20619843ff34683fd405cfee44a90161984fcf33d8dc528bc39285d4a1f28b8a1e3014f873e18fcd0f2c39233a83c93ddccf63dac3920f2495b3498d6122fc91225643ff3cd8e150f3c0ba10243c333f838f0e483c1003c38e00343b744a8fed0e3e2326f483860e2838e6e69bb66fa83ce11b9bfe3da83b61559c1a1b688be6d89c4639b84e613a84e21f787e60ff4f6b0e39bea0e29bb60e4a24e89543cf0e29bb60e483ce33d855a0f0400f00383923da8cf60f083ca15a80867069b621b39c463dce26a6fa4f6b00383cf0f39c451aac3920238d020f243cf88c8cfe70f9bd2391a17e70e826f3468d61003e23e6faa2ca09b9bfe1afa2be8b39c1a7119bb60ed856a8ac9c3e401900a3db8f723fc902a105a2326f48e4670e84723a09b9a39886fa1aa800e0f6426f)) (q (ReplayFast.packedGroup 6 0x27ecd1a3ce49b343590da448497745390591d2c2c63ad8749234cede3c047cf0af83491cbcc4237543af01d83ad1c0cc2624e8b291a3c0ea16fcfee44a8f89162cd3634c8b7d13bcd9e38544df3bb8eb63cf43df0e587b21cb8b7e34d85bd07cc00e6de83de6f4a2b207c43fb44883ab4368fc907cc1f20f7a22e6f441f30f79bd207c9c2622e83de6f481f270985820049bea0039b7a0e083fa6d483aa6e6860a17c9c426ed8d82134900644b901a198841611287cd0eac7021068662407910a0ea868d0fec3de6f481f270985820049bea0039b7a0e083fa6e6870210680a219889760f643fb13784ee6ff83de6f480126fa800e6de8382234910a3f886d26d89c462569c3233680760eb841611287b270e83fa162495b33ea24d162c48616248d30f79bd2160800e6de900a407a1fe1989bb6105844a17d87cf70ea17e34985ef3378d6113bc0126fa800e1b09b79137c0126fa800e6de86ca1b09c1a6ff88ee71243df1379c450eacc720e08ff60ea83dd137c4de07c9c2616080126fa800e6de838235d8c7a13b9b9a1c087ce71085d217a85ee6ed9b5270f80a20538cee0fa8ff244b9006133884f13d8dc51f3cd763608d7a6ed9c3e15486f733b8dc513bc5c6177a1766ed44df07c9c260049bea13b8d0a13787021bd9b9a6ff85de11d9c42343858a70e44df34285820039b7a0e087ce71085d217785ea6ed9b9a6d48d12028814e70e84de338900a4428ff60f6841635847cf3428d163439b9a70e847e162cce235844ef1629c3e17b84ee71045ef07c9c2616080126fa800e6de838217485de17a9bb66e69b521f38702028900a3fe83e913bc58a70f81f270985820049bea0039b7a0e084ee44b90061f39bb617385c66d49b9a02887020fa8ff6442905271280126fa81f270985c66e687021739b52160800e6de9a5e1b29c1a17b8f0e0d0884d1f3c382144a2c513bcff207c9c260039b7a1f39c3a33888d26ff84ee43a9b99234cce21298d621f5cc9a3a047cf1628e2a70f45ef23c8f5617b8c8a3ae45ef3758e91162c5ee1629c1917bccee1598dc6153cca63a041f3160800e6de838207c84161539bb617b84fa1429bd270685d617885e62359b9a6d49c4210780a20538d823459bfe137900a4428ff61f383e917bc1f20039b7a0e085ee442900a26c9bd21069b9a181860241345ef07c8416160800e6de83823fd85ee17585e21799b9a6d49c4210780a23459bfe0fa88de1f3c6f21ec45ef07c84160039b7a6f484421069bfe6e6872288c88d21ec41f30049bea0039b7a0e081f26e685d617b86061809bd26ed9c426d484fa3ea900a4428fe21b49b62711a2d23308cda894468f0e08fe23fd83ae00083d907cc54e6ed85820039b7a0e0868e13e9bd217885e66d49c420538d8234581f2137468f1629c1a1f3854e6ed85820049bea0039b7a0e0a26e1b4912a6d89c463f68dba8b2458b0049bea00386ca6de454f0049bea0039b7a1b287ca70640130049bfe0039b7a153868e6ed44ef1bf8d1613b454f25689fa709854e6f4858a1f5854e6f4800e6de84fa0049bfe11083821b79b62711a26a36e83ae3f6912a400a25d36ec00e6de9a5a697a1cd153c0126ff800e6de854e1b58db926cc5e685d800e6de838216085e2135814e6d4454f89680126ff800e6de854e1b58812706454f26c9c2615380126ff88b65cf878e61349b3709854e0049bfe0e7800e6de83826969a5e105a2426ed89b26e6902e89b912a3f686de1b59b627119c1a89a87d60eba1cf3368cd670c9c3e0228a1e87349b310580126ff839e0039b7a11f89b20fb86de8b09b6126cc00e6de9c3a333a2426ed854e0e0a26a0eb8fe24428fa61a681fa26c62430049bfe0039b7a1a3c7d21a362233298dc56cdccde43acd2611f8d61413dc426d48fab36085b605384d53a2c5da349847e0f349fb27e8dbb1f19c1927ec0126ff800e1b59b79256c0126ff800e1a39b7924cc0b62df454f0049bfe0039b7a1539c3e159868d153c00e1538daa20585791f9cc1a2cb454f0049bfe0039b7a153868f1b59c1916fc0c610244ef0e0841e16f83dd0eec2a601ccc2a0cc4013004807223d9c4905ac15289c407305a8072003a22101cc0721c59b9a1c49c261bc80120039b7a0e083ba13b84f61549bb66cd85a6256912a24c44ef0ee816a706800e6de9a5a69784ee70c868e6ed850a6979a5a004816a0ee84ee70c868e6ed80721c59b9a1c49c261bc800e6de8382256912a3f6a26a27e9c3a129a2411a3ccf21f98d922878dd113bc3ba05a9c1a01c87166e6871270986b21bc800e6de83822478cda01d84ee6ed850a1a38fda44a895b3fb9002256468f0039b7a0e083ae27e841670e9c463378e8913bc39e01c87166e6871205a86f2004a25a709902e70684ee5fe880260544ef0039b7a01d8cda0e085d21739c426d48d1602883ea3fb912a3f683ae105825e1a843bb05a9c1a01c87166e6871270986ae1c7871a1bc80120e7800e6de838270f8cd6) (ReplayFast.packedGroup 6 0x225a3026158a828bca13d8ddcc4285f983d8dcc27e0ca636f0b488920d4cc4e0d4636b207a25d8d9c27e8d8cc2e0ca630b2a6a30a3de635f00c82a58d6c35e597635769680514f7c1be221834f313834d2c4c7c22c4509f5cd8ec90d2cc4a0d24b132bc954e613879e612a3566148f563048c4a2c498462be8c2a0d78372597940e69780728d287fe4f7909e88a53df312925a4978eda301a24e22382ca0d381560144b13312879e2bd93de2c463572bc984e1e78b9e30c98523048d4682da0ca3b58ce24458d624468c9634690ce371a0c63158e2e83063533268d618d3cc123b78e9a88a53df30b983d2c4c35e5978c122e78b1261593de44e91123b2909f3a7981e0d2c2d222683492c4cc123b78e9a88a8eca1ff91120cb913a09f909e2c449fb3ac89f98d2cc2a0a883298d1cc462598b7d696cc4e696634336a8a398cccc428cc633f42a91458ceccea3594fc30f49f692d0d09e2d0913a3f082f18cde2c23b341b306981b201463333078ace318622b2e6a2298cbc7763a78ec9453c7463c0514b3108f5231951373a68ede30e8af62e38ec24439112453913a452909e44d8f122c38efa378891e36a984260f8a028cacc1e8c9caba28c622b87c8f0158ed63a233497725d88cd422e22a422508344690818c8c2be047830d8c7ced2443a31b4538c3a4528f158c5ceb63128dda37a8f4622597f970ccc4e2598ac670c63131dda30f3a78ed18c2c1c261063073108c658c0c5e61a462ff25889a58bed842878983d8bdd11644690f98bccde26104f7b2a98a9a60f983a86b9841005c0164308f79137cc4a13762ef1199b858bace963a78b7e0b1981d8b9c30a0c382c61ec62e327a8b760c34fc78808fc5440d10244750ab43690a98b7cc422ef8c658b2caf204ea2ca6f862d345390898b3cd1a38462cb03480da554504f0e6904d8b1c83e1c347032be8701440ce5a43fd10243f47cf2238c4a1f3629331387cd897cc4e0d24e237ce8466388470f0f4870d87cceca1d1c74644d5b533ae905d5d7e2c23b2575b31382d20d457572808c055d4cc165d0574f0fe8ec91d1d13a44447431d08b7a1d157433b78e9a2bd8b8e8b2573f87c8ec158ac29a0b18bb60c4551f2fb87ed48ecaf62c444df22084dd41fc11e8704af35d5a29258a8af2547835e2ea975248e8bae5d38af65d68c1641f913a4f7d09e0a28b1141fd7568a4962a2bc951e0d797526d483564f7a1fa5d0835a5cf8d423108baa444907e3b08ed62ce8e9a0bb975e2698f4a2a28c6948ee29258a8af2547835e5d49b520d593de310923a3184af36d4a29258a8c3e2bc97560b1a25e5d48c422ef8c668b1973e1e98f4a0c4975a5d7827e0a68e9a3b7974e2bd8b8e305a2cb2c4909e42a913a436911245491463b08f1238a8ef98b1e25e5d48c426d48bbe318a29258a836248e93dd8b0e1ba444625f8a4962a0daa25e5cf62b320483318a4caf234dcc4e34d627b313834669781a60938fca0c362733a68d0989bcede3fb626b2bd8b8e3058b111c1d73a1c1504345390412bccaf2897c8126d48331896cc2231382be2ef834a31988da0cc4ff330a8ff15d2ceca5cee22a4105737401910d42cd14e42c8b4548dceaa3ac8cbd435cc4a71088762de8f3d41acafa89e506741a9065421c7fe09f832d2bcd73a5d5973e1db8e9e435962a30f82b60d683620da951e4f797522ef8c423088c6287e8a8a2b297425d28ba235089623b4910e447914e44090b24218b462688af62bc891e5d3829a2ca50d75cf90d65d492365cd93de0db951e0afa2538938f515d1d15a424d10242457373088c4e5d5973a3a7a1fa5d08ba248e872e318974e2d68bbe2bd834654781c20ac974a30d89622d190b2453910e863523b2b5974548dd0d65d48c22313973a5d5973e1db8c6631a8b5a2ef834654787be0db93de06f82525cd863e7fa50d7313973a5d5973e1db8e9e48d923a30c8b9a0dd837a54793de0af9a5e0d181a6070974a8948bb62f0974e5d08c0e2a38c5643590da4488ec9894cfca1ec8311893cc4e2238349891cba23508ed1343cc3a2118d0d890c85220488f988ccb962a98c5588bcb0230161ff3498d65072c1ca01461f32ce89a5873cc4e8734b6f2db8b7a873c85a0d247e72be87e585fcc1e2b58c6185dc24e0c65c471c1904b446904925dc9764525c4331288760d25c3f3128eee2238f4570cc1c229e4b2f2be8b2d709cc2e2af8a0228d5bb73378dc52c9cafa2c95b9b43690d504fc96a2df413b04e801a04f5b633468cde3594e0737e8e0632f4d0f3798f19219cc4e2198d0d6d4cc2e5d15a5f0b3a1f1696c1a60d150a3308832d414c8022344c7331c909d413cd9213c502f43190074539149400cc3a3a9882a3c54ff7313834a1fb82ca0b486b93fcc29a0cb4fef30e8ea62108f153f8cea620a8d093f2c2960a380513aed13a44d4dd74288f02446913d36ed09e44e907d35ed11a4284d3721f8d0f0b48349342cc3a3b788d23c58c7b44d8c7344e9151))) (q (q (ReplayFast.packedGroup 6 0x8fdcbe60cb63f32de83193ded8466128f7a5038ab23038b8631590ca86e954e8f4e36260f627b0b09be1841d0068b48ede3788f122ce8a593dec2e62f0811e3dea106613525f0afa279496cd863724f7b0b9925a4978a9a3de984260f81ba06ba2eb3f2a361841cc0e2e182e6315a382433827e430830e0c28b662dc8b761d6a2ea3b2554f09f923944dc7923b251075d792390b9e3d255382e62e9a10660e42e70b9940e55383726128c2244d98462eba306841983a035984e3d48d42441911e88089aa2478b2a09f87922cf63eb0ac87660bc61070b9940e553837284198498f9ce7685c513755382e650383726129852305a3ea60e984e35091368f998558fbcc3a0ac8ea642f915e3c463eb55382e650383726128c226148bba8c1984e3d4a3e7441911286ea3c9441d54e0b9940e0d5965e441a18e897889a60763d32a282e65038ab22ab984a8f498398f8ca4e5d18f118f7cc220cc63db454a1ba48e63d72dea25d8f4cc222ee8c618f3c08a0ca63cb305828a48e63c7029812d8f0cede8ebce9a8eb63bf223a3bb3bb8f3d04fc0b604f63b73798f198eccede3c463af3788f118eacbde3c44c5f2eb8c5d8e9cede8e8ce9a3c44fef3fb973686350b72bd89f627b895e24790b686e8b0d8e3c07a04b635b3bb8c0529bcd9629b8a118c3c77a8c363572598a79441c2d2441630b020894d5cfcd425cf42e70b9983d878cc2287e42e787882e685f8a8a3078c6a2d48b4a8bc983a3108a926108a0229d8f523c98c05878d54e61282e68c2a3590b9c2e6878a35531fcc7e3e76357553984a0d7965e8e3984e6148b9e496925e304a3823159846433a34a8de90c20a4a356441e18e607509742591058e7cc220ca639b0b280518e5ce9a8e4cede3c5635769782d28d5624b2d6834542eccfa25442e755382e61e4984d0b9d54e0b9984e89282e6553872e42e638b8b08b0d892e24a614637f2808a75892c72e6118b92305923a86e9112308a1fa89298393a4cdea2964e873a48c8a3a14b133088c610b9cb12553925a497984a61382e68e3a37e5979a5e8e498468dea34a8e282926ff805204881a660e826612a8d4282863932e7a3818e3d54e09fa37a42ec28a61142e761280ce0b998468df965e497925a42e983d8e2da5e0a8829201487b60b49a598e1ccce85b42e7612954e2e782e68e0cc0e315a1be48e42e70b9954d8dfc35e553637b30a832909ec2ca09e637734b841142ee34a697a36209782920698051005c01642e63333ad8f3d8c8cce625463030fb87518b1e2c63b061cb023a1c98b1cb3a268624b3508ed53c1cbde3c1622b0228951886ca0229e61eb379883e3c7619b0fb87416ecca1a3014d0f3b78d0d44ecfe689f817544bc07a0208b2944ac2d602c8b7d317cc1a317511b8868d6d445cc1288a4b3f2e98b3d0c7c39a0c7510b3a9a2c50ebccda0eb4937334893543bc42e87a50e310f9bb1437c38a89243db0e183d9436c39686643e30e183e10fac3860fa44d70e284d5133c38a13344db0e284d9134c38a134492f243892d24ac90e24a4b172bd8b15294cc362944b0f2bd8b0d315cc323154f1730e8f153c6cc3a3c64f1330e8f11296cc362964a4f30d8a4d295cc3629550bf43690bd3e4d10a3e4507344b90713f7d12e3f74b474468b45430d11a445503b446903940dd13a40d505741590ed41ed05641e4fbb4308fb93e5d0c23e54c7f44a8c7d3d9d12a3d94fb344a8fb131fd0de31f50bb4388c7d2d1d0ba2d150bf42f8b4542dd0b62d143e70e183e588ccc3288c4f1f30e8f1d863ce9e86349fb31289f985fcc4285f62fb2f0a3213eac38a3ea416b0e681690f3c3960f35a5f3139a5d274cd2e27461db0e6a1d93d0cc4a3d061b7311a1b5252c9122524957244895539ecb0239e427b2c182790f1c3920f1440f0e5840d104c3961044c6b3108c69318cc423184c5f3108c5d102c39610244070e58405100c3961004b2b2be8b29284c91a284494f244894d254c9122544a7b3118a7931bcc4231b497b245897913cc39a13c4a7f3118a7d29dcc4629d4a833118a812a1cc462a14f473128f453cecc4a3ce5b7b0039b796fac0126fa46bb0e786b985cc39e85c434731383453cfcc4a3cf62f32eea3318b2c87e5d64e8b0e58e898a0c54a8a061a72eea1a5867cc4e8675be30148fca0ae830d2c4dbe22c45de73088c673108bba3195be36138c22310954e2bc8d46779a2f250386a2034865a8b29be280d8bba2788c5d8bccc223108c6a878cad660f5de76138af2351954e779940e1a880d2196a10604e8d6e6f561072eea33260f5de76138af2351954e1e78c2287e983a35b80de8dd8b522d68bae316a10677987be7f7a0a27008a92092a2f9841cc2287e983a2bc862618e97fa8418a9260f9842071a1e1841d54e2bc983a0379c3a60f8266029813601ea361779cc2287e983a310925e7798a9260f98428789c2628081c628f869233c9bd60208955779dc3a80786920929de60d1965e0d0a106) (ReplayFast.packedGroup 6 0x6e3657795d9b69962de9e14e9d1904dc07a04d6583962a58273885127296583147a581962dd4a7b5850e7ea53574d5851614e9e794d5dcea1429cb54c1d3563509305961c5f610165831509e7195fcfee1ee657b7a79cbe14d9f1d95dc43e791657312383bd95be0527a886de785656b33d838d436cd2e43665673068bae8c165633248cb63a0487721d81b1957c1d60738051956c3960e484b9955c0860238b29954cc86386654f0448269952cc2a2c965472a28269950cc2a935653f2f78a4d94ece6e3dc41cb942a37a897834e0a882ce07265373a08cfa2ca65332fb87f194bcede94aceca5cd8f111c0cbb21c0433b30a82a20ce41b394281b18f9c7f28f987e9949ccde12e41b306c834d948c1aa06d8051947cad209a651b2048901945c85a24065132d68b7627c6257333a16e89583e1943ce9a923650b0b2a25d3facfea24b4fef3fba5072048325940c85a0d364ff0b2a1cd93ececa1d18f098f5ceee8f564f729a8ae58e6c2ce8e664f306f834d938cc1e93864ef2b28c69571cb8e2e895c5435cf4a435a3062d69c4193acbba2b689f5435cbee43563d78f588763cf64e72ee8ada31b63372e3a33648e64e32b58c69937c1de0d3575f5d78b0d936ca1230164d7204832d934c3724f564cf3a7a45d932cbee0cc503f48e903e1ba64c71499f29930e2623e9595f3a78e9a657635f8d7a4c69309f9214e9cd9931c4fa149852273864c3142850e73f635f8d79e86727851679a635f8d79c9a14b9e7192fc4fa14a85227ea64bb14285127fe635f14084fe7295cef13e852673b42db09c82d9580c01a8d7502f0218fbf33fa29d3b3d61a5c9835653949df007803e0a9498f2e689dd261caf6261909a42ba1ba42c8f8644482f22638ecd2ccc08a22f49872bd8b322c5902e0bc8fbe3e190b2449898540bc98a26690bd348d02e31549df2e38baa58049bb27789ba2df4d1f3488d1e2df64b7303923992ccb862e48b8a57264af8b0923992ad676929c35e55964a32ad8a35927c50a1489f9991bdf2a91ba1018c6e31a315649356396a60d59465923cc0e4416483923a481921c2760a963db813821a77f594f8cf88d15cbc35652e560f3059a053fbe4861eb881209f87a21d683322fb8c0a3088fee54787f285c827632982a6007960e19f867213c560f1d687a21eb827e92188120cc8c0a3088fee92889013fbc81e2168fee583972e69096126549a465c78b92653572f2e1972e58796225649512653e3da89b572f2e1835e5cb96aa5ca8ede3a9a3ca31c8f15583d60668c835e5c44fef924994e3fb8b9a5834fef5809a3a68d994a5c38ede3fb560f583960a0d79715583e49e0d7909e583649f5c6909f3b7909e3c5594f3a68e9e65364932e3a49e4418e9a3a7a4920d796b1927cb8e92764a32048332308a4863d3649f9229105926ceca925c9b231564933a68e9e566648b3a68e9e65664871eb881209f87a21d6885e3bb98461fca17209d8e723228ca60a98f3e3d1801e01e808623d8f4a0cc8c0a30b8dc215f84f217f825a0d3a486922a48f92395120d99611923c3720d5971d922e48a2ea83720d596a65c38e9e441648b5788b9a0d9950a2aca381921d4b24e3835e4f064834e793d20d794dd91fce7285c647b39ba171876c7ee87687e991dc14e16384cd91cd61e0d7972991bc6ca81d646b13887f1919cc2e0cc646313a8cbd917cb8e916cc16441503f42a903d711cea67119155915cbee0ca645304987aa0b1a1c1913e286135631b8c690c590fc01e04b642b3798f1d8f4c6423798e598c5c152014610736785f613c4fcf3648fcd615caaa61658532468c05261c9863b3584f2478a35356ce9a3b24d573558d5a32f58473bb87ed610c60a3864efb3b78e9a3be8ec238a8f1160fe27624b583b30b8c053fad07a3fa4e032ef97f937dce0237d8cbd3a4ccf225442e70b98e920a6a3d1607c97a2df57fb308a3053a4ce9260f565f2c3940f8b08ec13ded0c24208b463b489a60aa875a90a4e933dea2f260e98462e29852305a43e09f940e597923a426a2d20b982be3dea2f260e8bbe3078c622ae98422588a8a8a48346221817a3a497f9503e43e61198523de82e62ef8c1e3188aba610a17e5038182305a2f260e896230d8b8a2a28af6553909a35ea2d2841913e2968a526158bde3be984e38aa44e3bba316607644f1daa44b0ada4473a790bf3b590be44864430ada26e3a98b46455643f3de8c1e0ca619733887d6865643b2828a413decf7a0b9a4370a6a37990cc76a3b2642f3bb8f4590ac0ce0c664272598a75908c2c60c6641f351878e3b5641b17fa1dd904c11e0c2584b2d58b7a0c34f7b3de984a904a3d1905c1ba014641309f983a6118c0e2e182e648ea1ba4328c562a28aaa2a3940e610983e0a58a3f30b9c26280895633c8a3d436c0ba436640f353a311902cc2e0cd64070468309696c2be6969a5e3f24e7b04683191acc6b239e64033a9a3915cfd082430973d8ffcd0222f63fb0af8345)) (q (ReplayFast.packedGroup 6 0x42151032e386563519102907638b8e28ed5043d7429cc810e42e63030b1811a1ea8319480c8963ad82c61eaa30147fd1fe48080519d0d22648a80519cfc2c2041830d9cec29a0ca67375b6836252667330a690699cbc886897672b2b1a3559c9ceb63aa86b9421cb8e93e9086917672354583624e862072d48c61268e6862478ed688189a1224c2d2224a25d9c7d37a0d894f5892caca8928c61384cca20e5839a32b8e12185552f3518d4254b671b9c683620da93999c6d50e0de9371875c67606d80fe0965fdb8759fd994bce9a94b650f2e6a50d29bcbea29b6693364a691161c50216165b32a6a5b197bc45297b61eb3a9a1e99c5c2ca0d163d7223a3d592ec4fa92e630f2eaa30d93bcc2293b668b303a6899c4cede400659334685ed961cd2e961473b030873995ccd9e96463cb01fa571571cbaa57143af2e4a3c90e0c3820eb493701b89359c3ce723298c9a3868e763d1670b30e97519c1c2be87366872eba68596ec7a60b1a5b99c0cde294f8f193c5ce9a3c566ff88c8aa6434a6f743f8e5d9baca8e9b9c96229366e33018a6f0558a6d87cce9a87c88d19b6c0b226d89799b4c91232c8c8e30aa6e19b2c686206857597cc26609681222b752431a1857d374cdd24908cb232a804e011a5f219e84f2204a6ca1aea4ca1fd66cb37488129abc85223f65f3374881224265bf2d5874d490c81a9ab4dd3374881a1a188fa21783323088f4d374cc8e00a8c9e00ea29e374811a1a284b28908812104885623e4dd38ca89125d0a33e4c88c8e00aa29e8ca8caa3748cb23a3924223ca58e77e9325963e0be7c686d683d52434908c8e00aa29e1e3a5f18cfcc9e3238d618caccaa3238dc66f2613f8cf9239375cdd648e5dfb36d92656f2cc2e9b45aff204885e611574330aa58d0b8ccb23238e820b84c5b3ae88d10b8cc2201182e20cf803a31681e632a8c9e5d0a2f2319930a4648f4a060932e3848de277e574330882e2316a6da244891a29080460cf803a0798ae26f2930a464818277a4c5b9b68c9e3238c5a357a13e4c997426bf613f244891a8ca5743244a6fa00a804e011803a30f8c2284fa5be4c08c16350a15a3d2932e5d0a32709fa4d584fc912246a3256bfc912246a32a4c84c5b2ee8ac22c442e39b6a6e63d28c9e32aa6ca384a6f6323a6ea3578c3e4c993224c0932e4c28d423a68ba22a48de2258a3c26bfa13e4558c5a4208f7a2d1a2fe0b891c59becbae3068b259b2c91a32a89163278aca9b28a799bdc9122468c1e2b58a319bcc9129bbccb23238bae306a6e19bac9122458c9e3238bba2b689e627a812235866e732c8c9e323a566938a4e639f8d5e4c89302350a1599b8ce822c966df8cf8efd9b6cc8e32a8dc6370a6d7206a4659b4c9122468a419b3c1269ad66cb0718e1629d66c71b3a0859b0e56e78786c278066bf3858a859aec48e0f1669b9a6919a0d591cd9a6c35e0d9916943bdb8e9a690ee79784466e766b724489162f089f19ace51287066af1a189099aac3a2960853e4d566a74c28a8e4c0658f2eda58d9a8c912245811e2f089e99a7dcfa74b8506737669b6e39bd67a484227ce51d70d791d59a5c36646266931548dc99a3c856240668b2e18c559a1cc1a2ca6683222a3b93c2c65299f4eff3bf8bd23c2667f36d8e5599ecb9a8e065d70548d9e97566770d783664de66730dc93ad1c2cbaa3a782b28c3877a44390421c252b30d993854abd2ae4ac8cbd99bd9b65b3835e56d666b0d79529438c39e0e687f50e1c38643866670dd94f1998c37653d5aa76a9850e69d665f0d6836a558665b1c8a65734984056c4c5426c4665333a849e01f83c5993c0ea992cf963f966473258dc92fdcbf691a664321888f998fc0ae10358e737898e598ecd2e101644f36085ae913663702e840198cc07a04c662f02b840998ac0ae10066273498409988c1fe02680e1987e61e594883a5e6661f211883e58c661b25f8add930e4c2058661789f8161981c09e981661334b8409983c09e0f9660b36084d5981cd160f8660334483e14ddd37659194f20dc93a94dde6020d783664dd660354e83564fd65ff34b83cd97ec0ba07d65f71b686de7b665f37afa0b21129fe597bc44a1159bc197ac15217c84f1979c06e24ba27605965e3017a16d977cd921548169610cd8634b8a6a61065db01aa16d975c5fe13c65d341e8f99161c14a16184d5973c86e93c65cb2efa17d971cdea2a68a55970c35e0da95a996fd3124c3805196ecbbe0c465b719e88f91cecb7a3ce8f3e34b86061ce841196cca9267259c32a68aa667065af3618dc196ac24e2bb65a72e58a8e315429f3048c55043cbb6043829e0c360a773f9e861509ff9276c08233989da2545fdb8299fda391a0a1968cd9233d855a372659f1d8876654f659b0f4883e7d365971e3876a1e4952594ace9a94a659317484f1963c29a2ca657795d9eb279784366df657795d841e1139b9d95ddc021089f516e3db8e11284321189b656e3e5761158426) (ReplayFast.packedGroup 6 0xd68882576a0926bd8dfa55e98ce1ea8d4235ba10937ec8823ad8eee3d18c4a37e8e0e936a96e1eaa7729e064dba4c8c2293655db0d8835a2208eb63bb8f4622988ba5768bbea5b943a633a302a4e8d4235b869280c696f4808d6ea4997b73518d425ed692777b85ea80c55db376957a56f8e0e350a9ae576637f20087860d68362a49a96e418a37e20b863e233696f430a92aa5295bea5b97b58dfceee3ad88823d18bae1cb8afa8df8a62a6669271cb8ada90d938d8dfc72e2a28bae1bc87862b8a9260b1810d881cc1e2aea2068df69b72ae8c61a6ccada1cb69af3b18a92258910e444911e8b48eba43f8a4e3968bde2f388aa3c069ab2f78bce9e269a7304a49b2e6a499a60cba230f94d651b94ca2bd8e9e0ada981425ce5a4258a59a68ca8a2208eb6298a42e2b88dda8c08e5a19597c9570e9a22a88aae57069a34e28a924e4699f0fb86761d5826a01e9b95a34d38a4de8d4236da8d1a49ceee56195be55ea93aa4aa92655590fa376a67f193a67d298cc4a3ad82c690b8a622df699b2ae8e0e55e699743f9141a4acd422e8a929a52c78ea5269930a6a39d507c65e18f864e50fa772507698f5d090ba0a680820c2698b1a7a7721a869871da9451a60c96242f697f1da9919a51e946301697b0b9a9772058335a5cceb6220a42da5bcc2a2ed829a42e912ea5a494b33c89498b1cba28b1696b0b187aa0c569673a7a4f9a58c8ba7f9695f2058325a56c9662b1a751a55c7fe23369531eaa4059e6c2c69e6565f2e3965da53cffa3e962c72c390a686ea202444a2c5a52cd463b169473bba7aa1fc8a133698a11a50c8368e5693f2008efd8c3cd428c3693b308a791a4dc71a2df47e72eb87e5212c9162126933277a39da4bcfa23e3692b4308ed5a49ceb62258f45a48cd42397691f25889a1a46caca1cb506b3dc8b2641aa9170228e91a44c28a375690f13e9edda42cf529596217885831da41ce9e1db8ec9a40ccde35768ff20d882665643870e1809e1a368fb18f864e60368f720d882e63d68f30fc84b9a3bceb23d168eb1939b51a39c82e20998b1a38e7920b968df3d884dda36ceb69a068d72b1a1a9a34cec68bd8e511f5cc821f568cf0d69619a32e0861b89ebda31c41225b8d2e2a1682f320a82d3afcc9e32c8ebe9da68c33248ca235768bf3238c9e3574a0f2468a0e3f266bf327891632a891a9af68bb3248ca20e5839235784b5a2dcb8e44168b30b18751a2bc55237368ab02981e1a29c29a9505acf6a69a8e1b49acda0ecfeea0e68a327389ca131a3ff023a3fda27c94e02283251c2c3d21c2689b3218c9635868970218f69a24c9e235b688f021a801a22c5267526887204a86125cc9722df574f2ea974ea1c40c310084060308589a20e322865a6f9a1fc8f20c9687b273912e2546877443900687a68732ea82ae0bc5def842834277b686f0e4839a15b67cb3d2885e9f2a305a1acf4a9f668679bd9141a18c90a23e885e3d3685f24288fa21a8f4d8c8c9ca8c8685b308a2b1a15c67223e68532e39239a13ccdea0b85eda12ceee1fc5543500835655068472978c05a0fccf2a0f8dc23628c05a10e0920d09dcda0fccf23638dc1a0ec67e24268373648dc1a0cccde357a82f3258dc1a0ac0860a9664319aa641153cc861536827308a8232068331a07c1822944f73a038f71a06c0a604a63333d2886a8cc68173a78e9a5e668131588dcd2d3cb4e301680f3228ca6370678f350a78d915e4563d1680b2e38ba267668072048071a00ccf68a7641706ba4159ffc4e61fc67fb33f8f69427ce9a42767f733b8e7d9fcdfae7e6852279f67ef30a8c05186c4e218667eb0d594e19f9cc2a94de53641a67e32178f419f7c81a0c952432069241291cb5629167db21788fd9f5c85e8ee62fb696a2f99f4c1c20d167cf070834d9f2cb568ee64333a78b9a90c67c733c8b319f0e7a691767bf3a7a4319eec0ae04c67b730aa7919ecca7e2a189662bb67af0e99ed59eacc4a3bba2161fc67a709f83259e8ca8a9d467332eda7319e7c7a21a2a2419e6c29a42e912e0c36797195865e4ff679320583319e3c7463b153ef3508d464fb678b2008f016d4c8ce6d48efd9e1c01a00781e19e0c6561938af19dfc2920a880519dec3565ad67777a5a4ba7e567732228eee91a676f5b395b60d5948d91ac81691a56bf56983565af676b2458afe2df676700f8b0693667633248ca2357a5598e2cb8e8e2675f17b8cde991675b5c5836a68d571b68e836a5c650bb5d08bb642ea73189ecb5a89e409312689ca024618b2d58b7a3ada1899d5c2c203265bf358a5117fbc2c696f8319232dfee23088ca8005fef7fa88c68225fd77f588c222d88ca7fb5fd79d59fd6231a0799d5c8ba22b9fd19adc96a032633f047a33e9ad675327d89ea9d3cce622f66833d8a6819d2e74a0da837a4ed674b51983625a967470da837a4f540f703d83620de970d03dd3ca0da94cd03ccb8e3b2400303c800203d4ec73b18b363b550873a7876e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f2cbca2008926005833e0da835a9c6961aa5086a24548ba23ae95ca3bf893a2b4a3412f2c9260da835a578492700588a62f28c1e36e8ee2249833e0d6a7213b8c92600588a62f28c1e36e88a6a42a2f257186a20d8835a4e94bcb24980162298c222f28dbb2ef91492f2c3620d6938d249c78600588a6a4289262f2a2f297295c60d696265828e9a20d8bcf03c910e4018f162f4a3664414bcb24988a6005835a29495e9249c8a600589263d4a4e11a8c7861a8492722980162498a533d48e01249c8a6005a90a1e1a1e2571835a57b86a320d909d063ce9e1db90bd062cc162588ba20628ec61d683120c6827e033a85236e89a5062cc162e89112447a1ba880a8528bf827e033830d005c35a0da8786005818a685961630ba4363a19a362e3818e6558826a4191124499036419a792919a36262687fe09f88ce1bb852673b87ca755418f1a8818b00587860d68362229818a3a18c2206394ba53593a28bc8b8e2ef94a63188a8a2ae94ca35089623b1a982443911244782c68b4a1ba880a2fe033831a0c387aa09fa79635b923a80c8bce1a78a522258342842418f0d8835a0058c221e1818a3a188a687e818e2b5a5ca93895d23508ec644790fe24987b6565a0aa2098a9282495fa3cda205249e17e2d58b4a0d68c2287ea5ca574a5ca3088c4a3bb8882a4e8c0690b956a2808dda19395fa2a48e59063c3620d68c2287e87860628c3e57a9a0a6748bbe2bd8b8e3508c622b299fa258818e9129941063c7860d68c2287e99d23508ec644790fe57a8bbe318a30235b9b02a68418b1cb8a8a06394ba4e8a2f22ae829a529818a532418f1cb8a8a3068bae85fa1fa2b295ea67499fa0a6818b2e88d42a474017005818e20087860da8362229833e3d8818a3a1a102249a74a03d8e9e2e38c1693e8db62059421249c36a1e18802063801606289222298f623a1a0ca1ec87b68409b160da8c4a3bb8c2e2058c068d8a32a282827e2498e9e209a45e6228db6a3a49274b0982a3f28db6193a1d6a399b51248d93a6808e9e2e38c16441a4fa09fa95e099cdb661d418b0da835a005818a30988a63d8818e90d82650a1c93a27b426720087860d6836a22987b6563a08a209a09674d888a1f2a792a3e9fa6366a65d062e436578401706382662f28bbe20087860d88c3e0cf906a8bc8c1e9728c622a28aba0058e9e20982b60628ba2350a24644491263ae90663bf88ce36d941e2bd8c1644190be09f89624288816506418b3a7a7362e38c16441908609f8db6428881650440172008786518945e460917e5158b8e3058d42258a38a3b18926248910e444911e8b4a1ba3aea202a14a9aa3bfa78a8bf82862948a4e36b8ee2026818a377801541acbbe1e183623088c6241a94ae5168b8e3058e9e421910636d827e5058816428506b2a28c222008786a4ea1e22b2906a3a78826440a2464439112449a2d23ae9066a6a8efe2338db638ca6e661b5103671985a3058db6421506b64898223508db637ecec634fc7463bf4bcba64826706388021e18bca3a188a61eda0860d683620cf8d3e8bc95c609993824e58e9e305881693e8db69c742670d68d3e3078eee22987b66b88c4a0cfa17e2b58b5682aa93a8d88c0627796022808dfa07d8266773825e189869212a83426d48e4282c4dfb222a42e824a84217aa96134fd5865778e9e2e38c16a4ea4fa36d95552f2c8a61ed87860d6836234f872e1e1835a0d88c3e8bc8ad62ae93824e293923a782b62e88d42258a92a42f913e2f68bca9e24d3f3068bae1cb957a41aa79256f95568d28d4236da88282b4a7304789ed063c18e1a8c8a6a3745bfa6a8a51063c18e3a186a2307a2f21e18c4a229833e22085be2efa5ca0b18c622a28aba29c858220b81ee8249af677787aa0f7869e7db859a8014a732208eb63bb8f4637687860d8833e29c943e07b9102a1087aa4f84a730d8920235b93ee84288baa4945bf2208e861bc835a0d888a629c882e82487c2105863e80184a612884768429c2a7db8d4234f800216fa60d366c51e6d44a732208eb63bb8f46376a2f20d683623668a724df8e0e5704d9b229835a8bc8e863ad88823668eee3d18c1e312833e85f8ad62d28b5aa4ea3623658c068ca89de5808a02a67957638681f63508d1a77b4d9b1f0952e25ecd6e82c418f1a8a2f21e1835a0d8872e2b58aba1cb8a8a3ad8eee2208f46376897a4e2939229ca92a06389624238a5925ec8823ad8eee3d18bae2be8c4a0b1a1ee34a897a44a829a0c34a734dfa46aa3446a320087868df8e863ad835a0d88c4a3bb88823d186a2160882e8249af68338a722ee957a0b18b7e8d18d2a3868d9a3088c0529cdaf616088a637e8bbe0b187aa0f78b7e1d59f6e29c87d277785aa7ec4dfb22995be1f0863e350a006129a1091a8c8823bb8e860d683622298dfa55ea45250e95da91aa1e29e086a280155db0d8835a55e88a622e95d950ee1e250e55db914a46a8788dce1a8941636da03d55ee1e24e34dfb) (ReplayFast.packedGroup 6 0x94784a642d4ed706280160ea95b63b5906b972998d3b5c3aa005818a56d8c1a66b99b63038f623b599763508aa63a1a67a856827ea548d6d3b5c2c666b8b8e0478bc2914907e0c397ae1d6827e351a4ae3b14c1b0ea8016062a43656d49a34438ec106bcb8e2bd8ec2597910e44890b26e68982315418b00589a22e38c16062906a06b49a306289a297281ad268c18a0ea801656a8bce06b418b0ea801630f81ae26895a26608bbe2bd8b8e8789962350818a64182b63a78ec244390b2258997e2b28b11062cd422ef82c62c48bbe2a28aca062997d2c5c11e2b68b8e2bd8bbe30f82b63a790b63068d3a2c54d3f3ad888290b875627487f9306c11e3b28ec21d68d3a41f8b7693a49a306b83aa005872e2a28ada2b295a2658997e3508ba22588c1a641876a0a689a1306c72e2b68c1a2eba7992c5d65e443891e42c895e27a470f0ad883a1c3489733c8cee2c943ab005833e0ab835e22599b634f87928bc9976350a17e2eb99ae2b58baa0b78e86a4c828a3b59112448a1ba0ea8b160bc891e03380de2659c2609a825e5eb9e2e19d960207d511f37a90953f1c2f23f1a2fd34fc016663889722581ae2ea801634f8c1641ae93a0b9a3629198db609f87fe9b7923934fc1ae225a17e2eba2f22ea801665a8d421e4a93a0b98d3e3b54bcb33c8dc5225c01606ba1e26588d4222599822ea897a44487923b5497b86e83ad225c1ae1cb8ada00599621e4a92a44fa93a225a3dd24ecbaa1dea445248cabe88642870d795a106bc93a441893a06b828625ea436248a41241f827e0b1906a1da9939248e4361d687a641a827e0c987fe248497b24e81ae0a199ca2f2a98e3a18d42204945ea18993a1a2876a25e4bcb2e8893a06b828630f875a1e987ae64e97c23a782b636e8d4e44790fe90d9a0241a8af6305975e09f90be9f7898261d8db61928e5d24ec01606b8286661a4366698c2e8d8827e89a8d7a44fa792919889722582e51a8cc9637141af06b910606b828690d86a22f0811e24e938a0478bc2204875a1e9914a3a7832609f829699ea95a2a6993124ec2861a8811e2f0a43606b881230483260a5a95a67b893a41f8b760b1a75264d8a8a3a7876a926493b304875a1e999363a78a9a92646a30a1a4363a181ae2048c122e6893a515945e1a8992250e8c5699e90ce09f90c29018bca5e146a33a7876a1a8a45e821827e202a7de616545f204a79e890868635b97b683aa0b2202878e2bc54572048c122e687a61eb9456648978650ea4962f254571d6943f3a7a7c150ecaa6648493b0a1a43606b8812a278e863048b9a30f99c650e943e64d8e9e1da82b69efa49a6b7893a826543f6718c129e7a24218986865eda6fe36d987150ecc121d687a664d8e9e2a9a4994e2e41241f827e0a58b769e8a679452cbc23048b9a917975e926827e2478a8a8b846a32bd8c122e68c3e45241af0a180164e28c2e50e827e9e4a4660b987fe06ba26a35e913e1a841af30ba7928caa4363a192de50f811e2b4825e3d8a14e2a6999606b81ba3f2543f91987fe30ba7920b9a4363048b9a50f8c564328eba1a8543f2a9996950ee3624e2541f6e690aa3158b0e2a2984d4e2c286005938a09f829a0a5998299e941e2f0811ea568a9a65f541f2a999612f2c78e2f2538b0a18016a5782e690d8e863d88dce36da165452ce9e1da82b69efa49a5d7893b443898242c4287005893a0a195ae5789107204a4650a1c93a0a1881291987924419a020a283ae41aa1ba9e79112a5297c1441e8060a1cbaa005893a661a4668d887921ff827e0a199a6305910687c8e9e66ea8de6444287005893a6618c2e9e482e68d8827e91987fe1e482861a8493b30f8b9a0d7893a204a4664e2827e50795de89a975286e95ee444885e907914a23e8fee54c541fa01893931ce39631ca2694e2c35e24e8812919a7de9508e8637395562028db683d493b0d78c122e680164e2827e5688c2e919a7921ff82e636d8efe4519b9a42a8c5688ca26a2a6959e24ea5c14e2e36256851833058dd534fc80a36d8d3d45fdb9a969514b1a2a41e54c512b36aa69e14785367e34dfb3508df9449c80a1a8493b5698a0224e5103305a9110a1d14644f83aa430a8723b180ce34e8d4265b8ad20a1493b2b4893a28d493302f8931421cf4e23f506b64ea4ce6804ee3a198efd36ecba29034d9b138856d2f3cad61cb498f376a971249c27e91748971ff86a336d8efd0fbc3ee3ad88961d44017005833e1e1892626386a20da9a4a685a4363a688369d68b8e2f34bcb3538ec51a8c98e24987860cf88020d8836a2f28836a5086a24588b8e2e89066233862636680f652c949e24e9741366cb8e90da80a680811e9474bcb0da8362200898e00588a62498f561e1833e68694e64d8936690d8e865c6a0ca2f28d9a1eaa48a8d9a45d366dd9230b97ea847a1029e487ca6279fc61918d992f2c36a0d0a8f677f81b606aa2e9263c926263836a0d69615263c0162498bca26386a20daa8cd)) (q (ReplayFast.packedGroup 6 0x491953e0dd97aa204924654f83765ea835e59288661ee979296797ee0dc93fa2e780725f68e860a283ae42ba1ba8218f86432880a8faa68a2bc80ce2a2868609a524749297e2491964a0da97f35ea97d344197c55eee68a432832686e827e3ab524749297e249193fa0de97b9491d24a5f892465eee7065ea554f401a2d23788b3a0d08f1d492cbbe5fb8c228b78c624928a8a592a1624fe83625eaa4363d297da5fc8af630597c68bc8aba5ee97d22588b8a0608de22ce9c7e4269792553a5b9858e5ca5f1605709fa39d492c2be897a2de49288e23d4834a1ec524b0af83462ef8c620c6831249280a698ca2f25f1524b0af831a0938345491d24a491837654f9a5a8d897c5788caca8805e1b3f28329773e7325d08cfa0a68c2a2ed830aa1e872d1b7ddce1b786d28155dcf78886c278652b30b9836e0dd9421490e71a53e92b256b4d9b366924278186ce7a952431b886ca7864d9b7b79e2a1b4a05d2b6dc22266a0d5212ce3a391a1610aec11e2f08686947a4369368ada1eba70620382ba24088560969242366801a02f82c2212a84e42d89f1490c01e49042bb0ae880e2b688e2547a7910aec80e2b687ae1e9a43604786869478bc29509dce0c382ba1ae8c8a326a4b61aa88be306801e93a6543047868690da4da2b687ae8cf87a69478bc285c8c8a3268d622cc89f225aa5415f3d7ca5f197be9c297cd8b8c8568b84adb047868609a8ada92365431a1825a9f7881a0a592426f865070a5a7dd93ac11e9c18d99490c1526bd484b0478bc20c38686490a6ca0a3825a925815221264db1a183920e6881a15b64b7047a5bd92be64a0e0649b3a7a9a5925c6aa3da8cea27c648f203a861912c0ae1044003332899a000a443974892d825cf7615d83bd70bdc2e23aa0d17cdc63a7cd600b2e6a0957bac2be7105c2f8029f7210c842e106a10e70b9eea909c07e0f264133d18f4d829c09a01681fe03a5adf8299add903ceee70fa5d61fc4f7f435981a814980a3dfa70a60560539598f0ea168f511afc6be7a8a05a1b5a0511afc6be7b686c282146bf1af86ca7af56b35ac836651c64070c68b662dc8c058fccc4e5d463e30a583252cee2d24018b398e2c7a658a637f34b86861a2a5728d1c02e1026343112a5d90f8c0a216683e17a0de827ac8432792631f1e2878e55960a78c7a0a6148a889829e31e743853a829631f14f854214a9cfd6b7e31e6b79c9e151a0a56b7c5326b7631f7a59cb614b9ed5607c58a60762eb229878686162e319a880e23e62c32be8b023a3624b20ca42988dc8a6062622f3a787761c3621b3ad8f452ceca5a2958b3a8ea43b31ab871601483b212e6203070a24a2fa8a7a87ecb760d161b31e9907d3ceceee3ce610b0168cc683ac99a24b44cf05384cd1ccc73243660cf156a801826c0b602f8b7e0c187b57ecc1fa5978aae65b4d0b0db82e52cdcdd62cd8d09369cda613c5f7b7de835e5515f7b7ec9f7a5fd8e9e2048ff2602a09a09fa0af1da9ced826e5067ecc36a0b95f7b0b79f7a6068e9a1e9962a6028b8e30e980e3039fb25ffa09788c8d4243390c23b05fb30b1907e0d994057e3c27e9415f7b55187a63ad886a3bba3323d1980e7dea292595962a3a188121fca0ce97583427755f7b1ff886a1e9a2920c9965658a827e60294560d98af29e794055cdd7369c44c3b60498163b78c3a2ef8e9a7de980a1cb8a8a600a2f22ae97fe6018d42378a3c225891563dee3e22f58f797ded8169c28b8e09fa5ba5fd9f7a9c196557dece9a89b915643098023b0a2f235097fd3e0c2de6028f829c25efb00d80420785ddf95f87b53abcb8692d46b33ab86b1773cbc29cf4f7b2e88f79261cba6261573f2e2973d76ec06e88d5cef2e3a48d71fcc3a9104ff70ea8ff52f2cbca28d5c3b205a40970ac7821d999196c0c88a90b5af715d8f7615b5adf14d9ca5316cc5a43259fb013802a0a959b709da829669ccea28b59971f1875164cc4e219b8575633dc7e08a9db962fcb062c086b93c7cf1e2cea701614cb9a92d57870499785613c7921da95815e1cbc294483155d5c8468e557532bf98515c6c5167e6565f2a98ab251d562734a8e19394cd42394560b2908a3a2808ae9576de7e7c7851e72f55d330488d155ec7863b24b2b3119755251c9462ca557736d865239741f303581f154bca022ada425532ccbe3bda22d529e2c23b1549f70e9efa1089f79517c6769488259503d40e48e54572e68c0e92ba94950ecb568fc538b21198bd452e8c286c50b733c88bd0fdc7921e39529032c3f6032461b21e861941ace9a8c74ed702183bd28fcabe28f4d9b096826a2b181f5306c66e3664b1710ba6050eac39e0e687e906bc0869fe418b00583aa06295b641a80160628b1665d8d423b5991a3a782b630699ae30f99b630381ad2c5c0160628ed66468c1a66b83aa56d90b687e8c0a2c550b70ea801606295b62f0811e3b5991a3a782b630699ae2e38c3e66d8f623038e86a5fa49a832998e2a287b2) (ReplayFast.packedGroup 6 0x22dce866f79d16016a30207e99ce662993e4c7931a6879a0667d8b8a1d7880225896fa6ab9ab620982b680188ce6d48f364168dae36d8db281190b205d8dde3a88c7d187e3ce253461704c8e8610582de1878f8235c9d166f78146016809a18580e1187c96a380800204f8b122b88a6a2978a661878e863d288b651e8bbe3a18c2238087867f989ba2b082fa3c84ac3612a45526ece023088c4a3ca8c0525ac0023a188b652d495774382266f6413f05581321058b1225fa1e22b0896a3e0813e00e8046079413f04c8416055897e8788b122b0896a3e0861e0008c2204f82c231281e625580420ca8eea3b982fa355a8a29ac413f2ef81328788b122b0897e05580021058e02308896a3e08eee04f496b3a18d727459bde051805a82986173e38fa2059413f1878c4a07b895600b813e25a83f23cc8f2e1858a123c8495788281e5055c00204c8e023d28bbe3088b12312a2920af83460ca834a2278f323ca831a9da89568788ac2187a09a301815607a49570af83469d8925e187a8462b840032c48ace0008956865a731255cb122b38002a2f81329d88bbe3088c4a3a19d166f788b60ca8296255831a89e8a0a3bba405255c05a6ac84160b782fa121849a3479f3e7a6a902027a03e038a64a530400304c8b122b384160b7a39e0a5829a0008e8622ddd160899bdd000ce86745a0326f7805a000a01a289895680f8d027a6854244e94c104cc1323808f4a22d8bbe1ec831a0afa2e60a68e860a582de7459fe66f7822626e86aa3dda01a5a0a03d26edd166f7822626e9e9a878a2f211393f15a0c05a3349682979892e002907a3e680e55a0c97e2668d6e80c54a389d817135cc20e0809b2522dcbbe3808f4a04ca2e60a588b6a4e83bd26fc99a97948b72ef8e023d281328b9829a3a188b60d289bb35b9d1680c9e9a6f78d7208984562e7818a4fb48b78bca1e23ad82c62ef8e023d281328b9829a3a18b12312861e26e9d1680c9e9a6f7845608993f1187ce866ac4133308a37204c45c335294a104ce9923a185c26008f822c48e02a248f4a2ef8c4a6aca03278382960bd82fe0d19fe635c83428018f322df80b204c818a2b28b9e607843a7cf45c32ef8b12273974226f98023e08e023d28c220ca8e860bd82fe1f38c4a6ac9fe63c88b7e3008f323ad8f2e801861e811834222d85c25a058032c48e022ef8c22029824e60089be2738ac25d08e860ca82f61f381e60559ab23c85803029a6320ca4d331479e691a8cc821a8461f3d1861e34ca63d589e9923a14d976d1822671c4a6331282c63ad8882a5c8a622df8d965894f83308832a0a68e867704f7f0a382960bf8126040a8ba0148a0e2828ae130ec0164eb497b6038c3a551980225ea4e25018f7e604497b604980230e95466058f823d282e625e980a2f398b125ecc3a551879a600a2f25ff8d423b1897a4444f836058c3a551981a8148f8162cd4063dfc36e0d582e63df965530ed8123088bbe8c18c3a0b98f5200587ce5954c3b30e8f4a606557f55fa4be92e9f9155fde867b5850679c508b42298ed536e08a7b7841e7da508b422885e63d508b3a6908a55f8baa858881e3b2910e401a39663c508b42288d63fc8e85422c8d623794da4229fee62c98d3a329e1d62cdfee536908a63b88d623988de1da879297d878e62c957e5dba4520c298d212a8d4278c5fef536908a63b88de7fb87921e3957e5db848e0c25fef23788e683254db63b88e623794da7fb957e885c7928325fef832876a1e398b25db846a1239fed536c8d623786bd422d08a5366203124a289422e216603a202422621763b8c9a32288e6237867e5db8d62351878e82d620320298f1422d8ee422a163214876a62c508b18988e6235881e42254db214a171534e7fe01454cf1f6a2150e3c48a0e3472b157a3c90f7c0c21ca83dd530ccd6150a5d952bcdda9f85483307a9b5319cc66520a2b230b94ad526c7a6890546321688fd4f2c47e98953973b7a3b5422e08a80088de8344c6742294da31994ce03d8d36858508b42293ca31994ce1f39395319cc664f2908b00594d1319d4d234d94623a7876e319949a891908a5304c673088c428bc8c662298f52893888e3bb94d72d98b7a0d3a6e23d154c35348c2234d94623a7876e310a246443900653594da52ba24e2238eee2d68b662de834e3d18b2a3018c6205e8dda53089fe2a28a55535c82a90094d5031c0c61024b132ef8b11858cc5253594ce518882a900915643094d22e6a9052cecb3a431605b21fa2917b6c2d28975ea30b0810687053970dd9395785c99624b4dcb13d8dc90e3c55e0e35c7f35f84d95f6c55a99457d30bf83251b3c6ce5f497da1b29e151b3de027b686ce7a857db78997d31b886d281653579609356151851a72657c7018a4ae03a524b0538faa0658fba403524721ba4dd2e7d24654f8b9e4fe836e5fc4b9f5f18b9e5f8924654f97d25ea835a592a1e26978ad685fa3622d681360d1826a06f86922e7a93a5f84b9f))) (q (q (ReplayFast.packedGroup 6 0x3e1cf860bc513b0dc9425447cc2231a50a7177a611425d43aa2c4b272ed8b250f9c09e344843e0f9447f11fa1fd40cd07a3e680ed3f5e44203b4fd301fa6b93e0cca633b8e8e30aa2b53dfc05a2854f3336d9b5116fda2616f9a1a8e7827e1e18f7d16fcf823cc9a0e00597020af834605e8c164cb932a0de94be8be81c267599fe96989622a390c6432a2d23ae85bd3e0d5ee1e683766868c228dc8f7f3cc9a0e0059702305a8b63a78d366514f332298f32a429a193ccc37690d95ed3cbd0ba2534f238e383293bac1be8db4ee78e68b7d3a8c7a63ad87512a5c9622a58a592cecb3a9a24e770d18c4e00e80463af889207a4ddf9698dee431a2d24018dd78eaa6e936bcc162e28dd535fe17e9388b5a8944d7b9598d1f3a1a0c9341ce020008f5131fdf922399fad30ee27a0c64b6b30b9a5a0ca4ac329a8e1d299cc2e9e44a6394c8331297d3e25db83660dc962e8a49521285ccca83a4a073bb888e1fc49c3089816126ecb6a2d48b762d78d1e12a89c235943a30e89e5a10f949d0e8c3a2115949d262c06272a48b7101a63aa3b46eb83f9fae16b9f69185cc1689c43ef62fa17239d8c05063c0ba17c8401043c792a2d4003063800204387ce5be410f00089ba0638c222c48ace589a7321f3a7920ca96e25c4967609f8b8a305a13e449400304c818e04380020d894b5000cc223128eee5d480023808f4a043a98a04c89ba200818e2c48a8a2ef8ace2ae96269e4832a1a6827e0a5888a48083ee25a88b626289fe2818a162868a0a3f28616040831a1d6848a341923690b8b7e37685d225787fa1a986ea40ca2d2293836253149bb063810e04c89ba1f3972926ec36253a48b73128eee2628c050fbc9ba35b418f2ef8e022c48c223d2800204c810e06383ee2b38aba22d49bba3084a612a831a9018a0a89e498f35f814a05ca29a13548b79e4a98a1a6920290d8e860ca898a1e188b5262c88a3bb8b6262fa42e17487f922dceee222896a09f8c4a5d4a7921f38a8a30189fe2818a162868a0a0cc87fe18588b6129848a341923690b8b7e37685d225787fa1a986ea40c90368b491122938ec635096d525ac39e0e687f922dc28e0a5a0be0c681023f2a74236d91ed185c2960be82f6452a2790fbc18e04381320008e023d28bbe3088b1218587cea6296fe200a73a1f396fe3a196f22e38c160fb969e3a7a45e93e827e36da97659943ef0b187aa0fb9ae229846171e18131075e1ba89a418f005813104fe9560cc410f04c80022c48e023d28bbe3088252095a5ca8788aca8fe810e0aa82c690d813e06296d25bb96f25a78ba2350896230d8af6063413f90d8c22972a1e281581d5043c10e0c3831a09f875a04f81d76739a1e681960e2e2923a35e913e9e4912661e413f06296fe5b496f235094a689a41330008b123808f4a04c8252972a3fa15c413304c8e023d2a2f28e7827e0a6813e662998e6608d462e3a26a5e7a1ba91491129ef990504fd98a0a6827e6608b8e6638c1689a940e86e8e9e4449906907a4525e741332ef8e023d280021898b122a28c2204c8ae24b481d66629962350813e2e8827e0a699826638c1689a940e4298e9e43f99062638e5904fcbbe3088e023d28b122a2998a6588d42000a9923a199822bd8b8e66396ba3058c3e8b1813e18580ce5cf913e449a979185dc520c2830e8b9a96a262875a0aaa446641413f35b84a612a830904cce023d28c2204c99be65ca99266a8c162e2832a09f923a35e913e04f41333808f4a2c48aba0008c2222d8a8a04c86169e48699185d202a62415702ba63104cc626055991a52399766678d42258862e06196ce04c98c5055c6261859452640990a350896206198ae25a888a26e8e960558ec126ec6262588d424258dda90b496b05e81828fe9695061c18644748b72e38ba2a649969185e7be055d1123ae813f449a8e1000c13e18581560008e023d2a2f222d413f18581560008e023d28c2204f462f30d8e9e0ada7be443a2d242c8bd6a07413f25a89baa38862e04f8652480943526ee7920b986525239476a61a78e449496b522865219082e69dc98c122dd47a19486420b9a77262d41d7312a2920af83460738f32075a76a78646170558e023d28bbe3088b1297292d222da5ca15cd98a06ac18a5ae4157185815632483920e68cae06aa5ca370857249841ab0558002197863e4679176005813245b41571f38002055865e18581aa30e942506ac65e18f81aa9dc80164ec41ab18f865e9dc9445055cc522ef8c2238080021858b1222d896aa4e81569e0811a875825a06a837e6f8496b9e4863e25e48b7312a2924978f2a5d4461719380010dfc2960ca415749f801647c413f19286524fa4133227a291000ce022ef8c22000a39e0bd81322458afe2468f2104cc132000a39ea648e860468c222c48c4a3df9ab28d64003308a73a00081322c48e023d28bbe314815604f86162b281fa3a184160b79d166f7805a22d818a0df8fd63f48f923e880e20028165) (ReplayFast.packedGroup 6 0x348931a38991ce4d78eda219a1ce4b18b5a3a7877a9b4934a2498d223b688122168cb29358bee3fd4edb389886e348935e4c68dee4738baa4b9879a3b692c63a7916a4d2828a916516b4d78c2a8fc8eeea4197364d94edb34d8d21389cdee9bc802a0138c228794def3488c4e0af8dee3b68bbe3894edb37b8d229c182be21b8c4e4c692e64d98d368a492c63af881e1db8b82427935d37bc7ce3484bb34239156268486f348886e9c1a1ce2d6a6d22ec4a9f2a791912eccbb24c291c5377e7a699e4bb345a931a20488663038b9a9e9923a86e9112863930a4ae486f348931a201923237b886e4bf8e9a4bd8c129b48b5a2ec92ce377a72e4a64e2734d8ebd21bcdee244974221b888693c92a521bcdee9b48bb22d6923230a89125d091e68fc8eda4c68b9a2018e9a4778c12389886e8daa319389cdde4c0a7928ca4def48c8c523d58e264cd8dee4c2932537bccb23238e7e37b516b4c2931137bcc1237b837a0dd8d3645a933e4a5516b221a4f252991694cdce2632c8c8e39f8c5248c8f5637b929a221a4f28a491c1389d2324bf931a4c285bd37bc80632a8c9e1608dee389a16948ccc5248ae24e2de8f628ef520b4829c3d485e3be482cb7a89350534cd9209348c806414921e2a6931a2e6921648c922a3048d228f0542b39fa1654d5df8e99e52172bf920d414d22a9bc931a4d5920a4858c162348eee48c8e9a1e180f24448eba41453574c6a6f23089216935a7ca48a827e9c292314d1cc164cfc8023f8533b215881296d53370dd91ad375cea63788dd54ccc9122468ad63078a354c6d3224c2ccaa3239bca2998dc52bfceee312891a2bf983948fcd42351923d4b6c37248752a70dd92a54afe68a4c452a70de91692a3ca8e473493b0ac893949adf1e761850e7ef51df0dd91dd479c3764795213207a291470d1c246251cb9a1902e9be489b2269759470c372470486319e8861465e6aa4d54e770de8c652a3c36e4664807201934639d8eee234cc423089751201d33e2a391ca4a992da4849332201913e43091964ce48074a992da39d88d2201a93a49a48d3484933230588d1484c9129bb8e772a391ca4a98e764b651971e68e9a03c4e770dd93352a3d2a64b68a8e484933a06283624654a8f4c6930a4cd8bbe31082be9da942a4af9eda0d18e761c98a8d50ad30a4cd8c422ef82be4c686f23af531b4c280024cd530b4cf933a24497424cc8b864a992da00592128a4881e4c2934642788c2185530b4a992da005888e48452a7204a4664c2529f95ba6c21b186d27af5287127a4254a0ca8a9a8a6a5494d9a237a98c9493c55e0f0514b33fa22537ccd8237c50670dc8c65400cb8e9ef4b8b2e28d423b04b6f01b81712a3cbbe85d8b1123bc2be9f4486f4a78a8e4a94773216886e1dc93de49481b2007a50a1bc881223b890787684f232986b923bc812298486f9c18af21bc85820f4885a452876221b87ba7d3486f2bc885a1bc8772160914a1d8a50a0f4883e21b88ee4a381b20078812876a2da7d648ef94286f20d381c22db9c3e3bba5d61fea70e1ae486f9c186f21ee4773216886e4938af29c191b21dc839a0e5839e1fe89060ea8eee23ba59a4a2486f0e6839606f886e19e8611241caf29c191b21dc80420e5839e4f7a3d62168b6e493a1da4a2a59a23a83962bc93de8ef885a945924e4a289061ff883e70b4b3b2a68de22ce4bdb3509069268c9622a48de294fa3a104fc41e7f7413304f983204c8d3659e413304c89a255a413f04c956a04f967a268c35a583413f268989a6288e9e04f8ba204c956a0ac92864a095ee0b9836e50a9e226218c362589066443900642c8af62f69892400a34a62a888e06c506704c956a8c398a1268c13255a837658341334c6967a41989a250a81320de98994c6c132626931a268c9a2583c2e657bd10661f554f3a7a0ad458c7a690850679c182e5268d2864a089a259e8b6a61f49a304c836a62641333418bbe458906650a813e2ab98a23508ba2229813289698aa59e8e9a61f8aba621954e26851633188c1e61f5067972987d3c7cc2e8c94d7f401a2d23788aa23c74d0b17a869904fcd7e8bc8d0a00098828bc95ee0b9960e04f8d36419413f0b9865e41994a604f9821419c362599413f3a982e620a8c22314897a8929162419875e04f560f8bca1e250555ef8bc8002308a4d6a29827e61f988261ea70a61c54a70afa72d35fd8623428002308986a35f82e6619a992617a3269c24d7f2298d06342cd0a554a85a0b994a6342a85a61698620628d7e59854c7227a4f1529c36e5044d0b34294a5530cb8ea5954a78bc9555342e85a342549f17a85e60d34d0b878a2f2342941550dc01653d4e7b44198591cece7a1cea21d503e5563ef53b359d8d42598532f6159415498cc16498486321889054cac146270531f99da67253d531b0d99429285c06228552d37d4844a7cc527f09a825a29a81f5498cb8a48e5203181a639467c07a0a951770c182fa2df514b98d834d)) (q (ReplayFast.packedGroup 4 0xb18ea145ac81251851373349e15429c67a8df4feb149a3413f3c55a3f3498b0338989121c4869964fc79af818129bcbfa29b4a130568a11369c15a3694f1317c83ce325a5e93b6cb865074d3f2e98fc512bceee34f409312b8091389cb8e5d74e232ea91350fdc7860fd4a973c497462a54def1e988f91accef21ac48bf30b8c2a22f4c273368fea0e0494702b90a5182c60a97f46d37ac843e792445f1b49f29110cc26251442b10a8442388845e1169b9d110c42a6e49f321189f5110ac42a110842e10c9c01110c42a6f0843e7f7442b10a843a10d9bd504fc44204f9e8210a843a7a4444337b92d211084527ce4def7929e461179e5d04fc41a109813d377cc4e3018b668974dd3054834d348df1e78f86d281b4a9f335a5e1249cfb23e748d3322a35121bc85a9f3480720c93950b8c812611418306082e2204802a01383ba0c942e30b891064c5a8a64c688063748fee8cf875a44192824af90ce430923e3b14807441a8a60b8881221b931a20188d24668c662a78ddd234c3664c5418321b833e4c6880632c8046323803a2498d224b988d29bc8eee39f818a079918a0608f5277f4d2321b80164c649274c6886e062836a9a542e30b8886f37b886e) (ReplayFast.packedGroup 1 0xdc836646ea70647e52334aa917a0de929916dc5b649251e7223a40d477df7a25e4e273058e25309c07630951cf016a621462c85a9464ea3))))) (ReplayFast.packedGroup 0 0x47ed1fa060891270992a147ed2aa45e9232))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,66962073),(3,14315832778760),(4,14317711826952),(5,31752735),(28,109244),(36,4204722223965350021),(48,4006810749039628455),(49,15832234676391),(50,3573301278731210887),(60,25854794574392),(61,7895889121159233),(67,4265430291329556),(76,45152300),(77,7048439730082438),(78,13766483845257),(79,8175442374248489),(85,7048441743351945),(90,16104159270543),(96,105667),(97,1876317632999742993),(98,25807876639),(99,12529940123279),(106,7190827290128960),(107,32927468181),(108,6838846670840452),(114,7507628380734623),(117,28672830777876),(123,14179607584911),(124,3753161511693201937),(153,7895341239425632),(155,32139233448),(158,23932512403),(161,7190826472210463),(167,24206058500176),(174,13838564274833),(182,6414433838246534),(184,34276211890),(185,25814925356),(194,24736245896),(199,4006951485453719178),(206,55933061),(209,41757838),(210,66940575),(211,49888910),(212,25543126158),(223,57750149),(224,20075359784997),(225,969752721797568008708),(227,15693456433829),(232,2143575159334315774473),(234,49903779),(235,45666839065),(236,147288078162496458352154133467270),(237,199463),(238,12939701855364),(239,23129574020),(240,32928518309),(241,15691170269828),(242,31316855428),(243,15828877659791),(246,10347922430381574),(247,2051487104196962504871),(248,10351221367918095),(249,20217633197577),(250,10351222040579590),(251,7826076048385685),(253,13216728019513),(254,193305),(255,9058839049895598),(256,12530342776454),(257,15829952975015),(258,15828877659782),(259,15829951401606),(260,15829952974470),(266,8175442374234153),(272,14872049166469),(279,17624978187797),(287,16042292241063),(289,16037322251431),(299,17551163483286),(307,20484589639183),(308,20492643227691),(309,10492233332577802),(310,20492642702858),(311,67239607),(315,17486885510315),(316,16103756617354),(339,125675),(348,14044584550976),(353,10492233734966797),(354,8142874722520726),(364,20493318772779),(365,2002345645007969798),(367,17482160599617),(368,7046786156089872),(379,31870799016),(386,32122162831),(389,4477021452532796),(390,8386479889668750),(391,15146792620229),(395,1117616103716277730833),(419,5316783586016496644),(424,62246572),(426,51728549),(428,64087735),(430,32528492178),(431,16792833582244),(435,16792832002196),(436,2143142813759340562441),(439,17616928843813),(442,4620072841106716719),(445,32945591468),(448,28642218644),(449,6795584262119384086),(450,2183405180639007257),(451,5588619149530911263),(458,25413634697),(459,59091664),(460,16449637535375),(462,162575557090281091461987382403720),(464,13081444705446),(465,195449),(466,8985096327357593),(476,3482842190580051500),(499,66928281),(501,125671),(505,32808217236),(513,26267918565935),(530,17624191783473),(531,31871060013),(536,9020486857875089),(537,50687647),(539,27833745041),(541,4600510672747176580),(548,48062111),(549,16317309628629),(550,34273574542),(557,4602480794114019495),(559,30659676804),(562,17617467301953),(564,63820456),(571,27824829073),(577,1755833809458229486730),(584,14252498297486),(585,139021),(586,22276403661316),(587,22278551144964),(588,8670640303840903),(589,22279762250253),(590,2183407864999603737),(593,16447755603593),(594,16315023724741),(595,14595962014340),(596,15695473642116),(597,8315624722817041),(598,64326293),(602,65633443),(604,4439367835583327367),(605,13480089613266992),(606,11980299590700),(609,572496398676731497819156),(610,26349670917),(611,3838263570471428),(616,13463399520575049),(620,193377),(622,16042291978889),(623,1895035024499282953),(624,9432437124239876),(628,32132126375),(630,31326309001),(631,28494080651),(635,15970888681608),(638,17626477220583),(641,34274890911),(643,7297136859622022),(644,27702433451),(645,43514104329),(647,8812409389685445),(651,30646815381),(654,31730014916),(655,7473339381654148),(657,14937676148390),(659,11759150178276422),(660,34150383769),(661,11759150178276366),(662,11759150178274318),(663,4041922276596145192),(664,49903786),(665,105133),(667,16453804856975),(668,8177095004992145),(669,16383207118022),(670,14321487285390),(671,16383207117966),(672,16383207115918),(673,16383071587470),(675,7894720084754497),(677,1173570164624384598542),(679,10281332988987913),(688,17486880005263),(694,4618595092899598908),(700,23129511976),(703,66951875),(707,23376993233476),(708,59089049),(709,10351839844781577),(713,16797136160921),(714,17209452240589),(715,16797136956052),(716,15696548432533),(717,1173624347321253263380),(718,8740414987790),(719,3479087575113048270856),(720,6147102886848636936),(721,7588219999861902358),(723,17209454077130),(730,7226149641728657),(731,18426092329482),(738,25854794574409),(743,44101672),(748,28879257640521),(753,15418974089336),(754,4277660736072029356),(755,30254930577),(758,2292129430986062904),(765,15349994053293),(774,12942795163793),(777,4957074903077),(782,1995749638349062213764),(789,24202299093072),(790,24275053754428),(791,34418830032),(792,30256771280),(793,28491950096),(794,34418833616),(795,34418831568),(796,4477021452532756),(798,196477),(799,3483512069493383210),(833,59080857),(834,8422282870464655),(835,26267918556703),(839,34415407160),(840,9023440985073772),(844,1626381703966952278029),(845,93855),(847,491865409691184547768328),(853,4367733621030212258),(854,25855600668728),(859,61182120),(860,12112894108175),(862,34418815032),(863,28398210284561),(869,6202225919533582),(870,17617465723028),(873,27291900075),(875,4406441714939924),(878,25854782762537),(882,16317982808109),(883,62232748),(884,25546276491),(885,6893260551313199671),(887,17209450134687),(891,6803665794719897),(892,6597710726926195755),(893,4602202692574348450),(894,4406376082470968),(896,67224217),(897,4602202692570930850),(900,8951012270366371),(903,34154060974),(904,50497645593),(905,4406377427798072),(916,12956178777677897),(920,30783661714),(925,14587881891905),(926,13769844494380),(929,125652),(930,31319215759),(932,16313948932740),(936,8985303291088025),(939,45659499028),(942,213885),(943,8952115276639382),(945,50497638456),(947,4583549398872554592),(949,23129574037),(950,7735931637057501269),(952,4405482194237488),(953,595841864647958121852769412),(954,24607800977),(957,17279518606498),(958,3530186827580215441496),(959,51035559996),(961,13378665848018492),(962,12956453648226833),(964,11842745355919),(965,26267917808190),(966,26267917802558),(967,53838357),(968,7754326193803910),(971,14045668520580),(972,2254091066546348077),(974,34426711278),(975,17626477227198),(976,34426707134),(977,17557085609150),(983,17693042376895),(985,7009925527627107332),(986,30645766788),(987,9432784883685892),(988,64346828),(989,31853726340),(990,70020816418556270830014064233373536838),(991,22279221418505),(992,16868143119570),(993,7803334631001434120),(996,203529),(997,207625),(1000,201485),(1002,20493313791503),(1004,199439),(1006,207631),(1007,32928516740),(1008,4618312095880732201),(1009,34142510222),(1010,6836921314907270),(1011,62215845),(1012,15691842407049),(1013,923636670851837070340),(1015,201509),(1016,4477017554974775),(1018,10281065629633037),(1019,28504847017),(1020,55933081),(1021,17212399777951),(1022,203559),(1024,50497628727),(1025,211839),(1029,5316502733550800912),(1033,2805059747909703048717),(1034,17487424769198),(1035,32928516757),(1036,5857215542374697988),(1037,213813),(1038,215861),(1039,1660426736839451668),(1040,211767),(1042,215863),(1043,16309915047562),(1044,6874167943152158),(1045,208751),(1049,14587881891865),(1050,2292129433137478712),(1052,201541),(1053,203589),(1054,208709),(1055,13837351070865),(1056,215881),(1057,8952249627277496),(1058,4042028999159365678),(1060,217935),(1061,6697699686036104),(1063,4477021453319224),(1064,59078804),(1065,8422351589691025),(1066,219989),(1068,7444104811786046486),(1069,16315023723140),(1070,14664681468548),(1071,572496579138410235064342),(1072,215929),(1077,34284602015),(1078,32125832847),(1079,20484992816653),(1080,65632419),(1082,31332590247),(1083,8174891275718697),(1087,217969),(1088,4406442120738841),(1089,105153),(1090,5588935808879710742),(1093,2256100637999921208),(1094,4205461027464501930),(1095,67224272),(1097,99678765),(1098,6486041937866797),(1099,15147331818117),(1101,11407237869474308),(1102,6061623735506969),(1106,32939009701),(1107,25924051974204),(1112,14869359047304),(1114,34410426527),(1117,4439367421650088597),(1119,29493698797129),(1120,4406442120738836),(1122,34410422431),(1125,16243074091053),(1127,14588969297033),(1136,6874167135748672),(1138,15490522110117),(1139,9291426235685385),(1141,13420730565151),(1143,6133916745881631),(1145,8988945152032399),(1150,30115978286),(1151,1681505132091699915806),(1152,16449638322343),(1154,66968735),(1156,41759295),(1157,67239583),(1162,34284339359),(1165,8989020060222626),(1166,23376993233428),(1167,13770111906409),(1168,7894514733752344),(1169,27833753247),(1171,16861685436581),(1172,4582918419585228352),(1174,16455824414892),(1175,3898476965178192529),(1176,23381421625876),(1178,9023439911311405),(1183,2207562583903878844550),(1185,61164169),(1191,16792295131284),(1193,13420736856641),(1195,4367733418490394670),(1196,7894516610652185),(1206,7894720860140049),(1217,15420057506400),(1218,105155),(1223,6062590115496492),(1226,9432437393461764),(1227,3681986009454912044),(1228,30252828305),(1230,25952345745),(1231,8744174912055),(1233,8744173077047),(1237,13279124826704),(1245,7892865466310696),(1250,2069500231590309035551),(1260,7048715401713694),(1266,16035440316038),(1271,45956753),(1275,7048438648984080),(1283,8635318493599909),(1290,9023861103372396),(1293,3104046136038807576),(1294,33200091784),(1295,6623268149948471),(1301,8328098107924),(1303,1792492652200057966724),(1312,30255718093),(1318,25952084121),(1319,32124526239),(1320,22339738932228),(1321,45956761),(1323,34426684015),(1328,1155105053072296013879),(1329,34271477393),(1330,2162420405603339437218),(1331,4006951487467509931),(1332,1182384384254850135297156),(1333,2356471295101657235095),(1334,4618313347086972969),(1351,29712021682),(1355,31998188233),(1360,4581578660640215071),(1363,8328098115092),(1373,12956452842920465),(1374,25854794575937),(1375,4258024827678390317),(1392,7261744984531480),(1393,14595412521561),(1396,26130479628860),(1398,9023439911279140),(1408,28494080647),(1410,4259294493437692048),(1418,28636704409),(1422,13268983380734000),(1431,7050087910122048),(1452,4582071654166348342),(1455,3717732370493243409),(1478,4617890158425954829),(1483,14038133128729),(1486,193335),(1488,55937177),(1490,21388028588088),(1491,2183897828011812872),(1492,33612740803),(1493,13449174320438815),(1505,4186426006747558548),(1517,14045660901993),(1518,25258404432),(1521,665327331016819347974),(1523,8951426464108564),(1524,25281507977),(1526,16317833628297),(1532,22580068392),(1534,67224280),(1551,18498979924484),(1552,16455819415183),(1553,34275424434),(1554,33191962760),(1555,6767926818668601),(1556,23380887906836),(1583,55405747),(1587,3753197108367465481),(1588,8597930790430776),(1593,7259954917465646),(1612,16243075406481),(1619,23450420033596),(1623,17479207285367),(1637,4438204548649929878),(1641,31317904021),(1644,15418974085240),(1645,14592597373077),(1648,14183645102673),(1662,28505354389),(1686,6836922121267857),(1687,41755271),(1705,17622161185317),(1715,17622163343508),(1719,16243075663917),(1725,6626779844923524),(1727,66945714),(1728,34290130095),(1732,9023446993619469),(1741,31870771879),(1748,2255604200974086192),(1752,16455825723560),(1758,14311925762056),(1762,3428939870916075016),(1763,6203878968185385),(1765,7753917499247748),(1766,220001),(1770,17624997681384),(1772,4511953608862442189),(1773,31871062700),(1778,61971139),(1786,14311925769224),(1801,27836909713),(1802,13218599694873),(1803,1210709359674134952966185),(1804,14252096437905),(1806,53828244),(1808,34276195990),(1809,6903987312525075478),(1823,20493045356042),(1851,4265430962434068),(1902,26672429537802),(1907,15490524213401),(1911,28502748312),(1913,67224265),(1915,8600955246923807),(1918,14044990863981),(1928,30253334161),(1960,27026076295),(1974,49901215),(1978,34276195993),(1982,11979107934351),(1997,3428939582056190502),(2019,98837),(2028,7895069034315793),(2037,13081981837377),(2038,8319482697179192),(2050,8330919852105),(2070,48053913),(2085,6626779441744516),(2089,9293627406424585),(2099,31854512772),(2113,16447085301386),(2114,11407241090701833),(2139,10280714513697284),(2140,32528492181),(2142,31586339477),(2143,30255717009),(2144,10877036184129),(2145,13218607067193),(2146,8989014403393681),(2147,50497613337),(2148,4186954117812408985),(2150,6697699689193129),(2151,25543124622),(2152,3483298899410571294),(2153,34418825929),(2154,16383207117454),(2155,27836912270),(2156,7085346250894481),(2157,16383070510219),(2158,213845),(2159,181077),(2160,13837351070856),(2161,7084723748284552),(2162,51730597),(2163,50675350),(2164,4151347050875278498),(2167,16454879108267),(2168,59085457),(2170,51304492591),(2171,16935246204054),(2172,2292234984643131448),(2173,7047752523725848),(2174,52248206),(2175,16042292236455),(2176,31319218341),(2177,32002907853),(2179,17209454042763),(2180,32944531635),(2181,17624983466521),(2182,17557083487415),(2184,32677152940),(2186,15695473642133),(2187,10915477798539807),(2188,47270115401),(2189,19493323295),(2190,104124),(2191,32936921749),(2192,25952349872),(2193,25854794568248),(2195,66928278),(2197,496790094862269765913604),(2199,49888918),(2200,203557),(2201,26486067365),(2202,23381431069204),(2203,26267918560799),(2207,207629),(2208,23801450149),(2209,199467),(2210,31317905573),(2211,28506688165),(2212,49888921),(2213,27432946341),(2215,30646815364),(2216,153383),(2217,16866922817172),(2218,31871062732),(2219,8811376984816277),(2220,112833),(2221,16318115461330),(2222,8354394079864012),(2223,32528492167),(2224,64342227),(2225,2183407727965934148),(2226,48053902),(2227,17486886589134),(2228,211791),(2229,33736451730),(2230,32931145362),(2231,34418833561),(2232,25952345773),(2233,7613041099483272),(2234,24467505721),(2235,4617465615406617124),(2236,59087561),(2237,193393),(2238,7085412153373329),(2239,5912387943879447048),(2242,14595962014345),(2244,13237652943826473),(2245,3500820990655270020),(2246,1173570163732780195902),(2247,11840166058025),(2248,16039743163012),(2250,53839532),(2251,25854786694697),(2252,17557080081079),(2253,2183901134749724692),(2254,16042560671909),(2257,15828877659787),(2258,109189),(2259,4477021455677496),(2261,14321487286926),(2262,17553320682698),(2263,12942928594989),(2264,105108),(2265,104981),(2269,16448428265094),(2270,109204),(2272,6677622726676),(2273,10281058111080964),(2274,28639063705),(2276,26267918593086),(2277,26267918594622),(2278,6836922120737924),(2279,115348),(2281,26267918594670),(2283,26267917808207),(2284,26267918593134),(2286,34426711230),(2287,34426711199),(2288,26267918594639),(2289,7047339143139972),(2290,23801711241),(2292,12956590281874961),(2294,17624981380113),(2295,115388),(2296,49361541),(2297,13081981310101),(2299,1173569881637981285913),(2301,55408788),(2302,41759374),(2303,28507736741),(2304,26267918564407),(2305,4511355059797308040),(2306,53835924),(2308,9059596576080062),(2309,3735817411837107844),(2310,16454879106703),(2312,14868151087752),(2314,26267916729391),(2315,34290130110),(2316,50497634871),(2317,109209),(2318,16247378249867),(2319,7047339142091398),(2322,15829952974473),(2323,13694354521345546),(2324,27025822361),(2327,4406377427791892),(2328,4367592538999445154),(2329,105148),(2330,33604329133),(2331,17624984544420),(2332,10878110986337),(2333,20484992292367),(2334,32931145365),(2335,33199580821),(2336,15414409109624),(2337,14592593963652),(2338,8952248132759136),(2339,15419115135149),(2340,4041639699960348726),(2341,3898195765886259332),(2342,4406374607908919),(2343,9019316715674149),(2344,7754814358917828),(2345,6062173491320863),(2346,6062590109205036),(2348,15420046226005),(2351,8316453904472613),(2352,10312046829900804),(2353,9023988831640077),(2354,128700),(2355,4406372991004180),(2356,5569043063127065),(2357,57770644),(2360,34418825873),(2361,34418823825),(2363,34418826897),(2364,25547325073),(2365,8424486197076111),(2366,1155105406016475396152),(2367,50675347),(2368,50675342),(2369,25949450885),(2371,4476743353397268),(2372,15969947823752),(2375,14114516705928),(2376,3500961728144154244),(2377,4277481785309874312),(2378,4476815300669496),(2379,4477021459099704),(2380,29712021674),(2381,16659698002580),(2382,64346803),(2385,23660400721),(2386,32805857988),(2387,14317317857925),(2388,16454885153966),(2390,15966585308808),(2391,3735817413582200452),(2392,125603),(2393,67224277),(2394,31854776485),(2396,16447756654218),(2397,4185825808144715817),(2398,9023440716585508),(2401,16448427479207),(2402,9019315910369325),(2403,8601229867436140),(2404,32140284584),(2405,12529533252153),(2408,31863166629),(2409,24202299088457),(2410,7895689151454857),(2411,32140282060),(2412,15420595675727),(2417,11758256689536526),(2418,30252806801),(2419,25949978257),(2421,32123213455),(2422,10280714513697293),(2423,31856088719),(2424,10280714513697289),(2425,3523394276432394),(2427,6486037373407781),(2428,4042487289214214798),(2429,16792828277269),(2430,7259960295104138),(2432,10351427123695110),(2433,10351839440555529),(2434,10492576929961482),(2436,16447352950406),(2437,14252696503849988),(2438,15421268400201),(2439,4582072343223623208),(2442,12530342776457),(2443,15828877659785),(2445,12530342776463),(2446,16448428265639),(2448,6803527818895021),(2449,16317580155052),(2451,5280754788997532676),(2452,31317904009),(2453,16036111405223),(2455,7893139516053535),(2456,3104046132817582110),(2457,3031988538779652126),(2458,3464685946727845919),(2459,7894514733742144),(2462,8328098127892),(2463,12956453648237101),(2464,17556542947503),(2465,30254925972),(2466,47270111824),(2467,17618139439279),(2468,16317171196587),(2470,15419375165471),(2471,4257884090161715724),(2475,17618139443383),(2477,7083486392946823),(2481,8597930762069525),(2483,15969947570841),(2484,56732355),(2485,53838509),(2486,15833180768905),(2490,11759152459977801),(2492,59091651),(2493,29220300431408),(2494,32808217284),(2497,50675353),(2498,8744182524436),(2499,8988741414250158),(2500,26267918565943),(2501,41756302),(2504,5569595510391320),(2505,34290362002),(2506,14252096430734),(2507,45956758),(2508,64072345),(2513,10877037232705),(2515,16040145816196),(2517,6977933679333511),(2519,16317842282664),(2521,4511848055745124499),(2522,16934844335766),(2523,6766277557286976),(2524,66936493),(2525,2180108711771348426797),(2526,3609645968695243281),(2527,7507624615810182),(2529,11978433175173),(2530,26130210404417),(2532,112813),(2535,25952080529),(2538,8987161403160715),(2539,4258023994695899689),(2540,4295322396969738382),(2541,109229),(2542,7048441742037636),(2543,50497630263),(2545,16315023723157),(2547,27832958609),(2548,27824827537),(2549,34426711233),(2550,17626462255288),(2551,50682516),(2553,32537422484),(2554,7891211620728345),(2555,17209721464010),(2556,4618312797868022314),(2557,32946903764),(2558,32927468164),(2559,17205419924107),(2560,31854774916),(2561,109249),(2563,63822540),(2564,31863169701),(2565,8949360035687976),(2566,5921439236297348),(2568,57770669),(2569,59081389),(2571,62246604),(2572,31870785736),(2573,31869474987),(2574,9021793737202345),(2575,8353981491943621),(2578,34275424426),(2581,6803665794981545),(2582,115393),(2583,7894587488169648),(2584,15419116187824),(2586,17553716246712),(2587,25279158947),(2589,50633403951),(2591,34544640660),(2593,30115459248),(2595,31854774933),(2597,30645766805),(2598,61723304),(2599,14595962014396),(2601,55935641),(2602,6132957785691273),(2603,31863169707),(2605,4265430291345428),(2606,13768637633187),(2609,3736100264967216262),(2613,16383071298190),(2614,17553581764271),(2615,34284339383),(2617,4041640791935057439),(2620,4185544952321740935),(2621,4583550490847247903),(2623,4583551040603061791),(2625,25854786699831),(2627,4618311958440204843),(2629,16313948932757),(2630,30254931601),(2632,12956178501898800),(2635,137993),(2637,2272956331817464852147),(2638,115373),(2639,51035560001),(2641,1206513303092462980529340),(2643,151309),(2646,1996074709655453241476),(2647,88724),(2652,66968759),(2653,57760404),(2661,195441),(2665,4406377430949944),(2668,30254928529)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29548,get4 s29548 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29548 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d29a0e3b7881223e881e41a877a21499353bada063a1a215294c88e3bb8c4e30894d689748932248a5263648933ba8c660d888925bc4eeb3ba8f19294ca523c6d6f22e9c0166814a532e995de3c388a62968c660de8a526804ba70db835a31996f2296cde6296915e6804a5b4c4930e29695de2ef925e2c44a5b78899ee87899c62588f1a45690923b78ba62968a8a6894f1b3b7a7123c699362079ed9457cede4c4930e304837657782be484a2fa9f48f1a67199ee45f915d296ca4e2968bd605ea3ee0d182d264d5a273c38c2222998a167fcdb65f259f767d99fe7b4854672c59ff14f854275159f775d9f0e14ea0e563fc4266e44f7b2ec8de22588f79639d8e668b8dea63f58e737998e5284ca123014f732eb8f722259865675cc1e2ca46cf0e783921b359a37089ede115a0ed651dd5283e851e7eb590b202a7ad640c07a09758f3703843e7d6553f0fd87821df953d634c3f686157530608c465d4585f81d985e83258cb98da62a09658c76319fae14b9cf1631c50213f9d5155fe7f255fa90e800557f92784fe7a752f7245891a29d81814b4d57e4b492f613f853279e52f77a5851a79a52d355fa4be14fa7754afd2be962852214b9cbd4afdd527b7852680045074b485064af85024bd52bf1419faa14b9ce9141c53214d85067384d334af8d314b1cb9a315512b44a92c561fc4fa1499cf15d7de9e7e6850e7464d3361f975e1508d315d7dc9e1449cd91b7c6de5d79e05630dcbe7a7850279f58af14d9aa95f3c4728a2577b01f83bd5dcc502724576302aa1ed594c6260918212633563f189a57a14a8526761553729788f93acc85e358826e3aca42d53ccd2698b94f13a8c86a3a855232ae8c6953cc2c68708d6d4f8cbfe8864e5f2ac8e5d2b8dde62b850a3594964e9c29641297c68619f95222978a664fc963e0d997c1297d0a2217885254888e62078a5e19a868619f8b9e95993e253c96420d58e0254d54f32e7a8165d894f28e4a42a5dd54f3959979a3a194f15d8cb8e45590c29ef8e025d853e34f893e65008c66a1d900154cc1ce86d552321690a140acc9a40a50a35dc952223c8a5e1a1867e29993f258f83560d995325f09dce428a86a09f97cd5dcd52223c868619fa2920cca6d630893f25f0837254c576b1faa2d61fc45a754783310f6c5a6133a2a20f655432ac93f1548ca5e20688fd53ce0ca1da8b9d297c8f6297a56653c88ea1d6866a1a1867e3809dde62b95225da8d36550576b21197725da8d36590576b2e78b8e5da577334d964d5dacde694b552354897725de97765da828a9c258af932a331297d4f223788f619a868619f8a5e62b875a2e787ba8a496269f58e9663198c24ea883a4f958c7591883a5e358c30d998c162ccab2a6958af1e98d364dd54f31a1867e53c87a662b88664dd58af23d88de9598e868475543550965153cc8de19f94f28a487b953cc75a1a1867e62b96324ea98aa53ca1a23a798b259198c32aca9a659358b362b867e62a94f223d8e0162bc67e1ee88f638098ae0d98a665f058af19f868629993f162ac2de1ee57634f995260d59631589e61e5899761628cf5231a589b8d281b1624c28a5534bd32f4a529621ceee1fe587f4af9e967e5850e743514f3058ede1e68e9a45380f1617c6c27ca5243490985e61f83720d596c561fd2420db985d61ae7aa13c46331df863223358679bea22a1f9585f490985e0dd835a4f3585f521835e4ee58472239845615c5fe0298a6a093983160eccd201b892d60cc15207a581f333845685b581b320a64547ec14a108850e47e58176168db6674580f3128c4638743870168385359ccea1248d65602ccea1248d61600dd720899c495e7c472182456b33d856a28b576f17c82595d7dec21b19ea55d6cf4a8b757472e68b8668f573f2ac946d5cdc2c686c56d72eba5355a0cbb694d567b33da5252f2cbca373562f25da401589d77a210962d0f8c4320f8560f10ca94e0f855ef166901512dc4b604f8af1270e27e270556b164a6164034593164a609518d07a3eb8175507c49a0f253970c682a50f8cd120f8536702090b54d7c0ea2c5c00a058459f1678b154d2cafa3a19aa14cdcd86386531b2f983294c0c09a08480e94bfcbe60cc43db02885ba0f64b4f2d28b4d3ffcffe3ee81954bdc4fe75252d34b492f6736851a73f52f7151851e7e452d37439f961459ff944ad12a9a785027e852c744a9fe14afd2be14985361409e794afd2be72d84fa73a52bf141852a726524b49299914aeccee8b052ab3208c8638552a32bea7ed4a6df8a856843e71a529700e804607852835258ab2672524b16f9a2148cc15207845af63485ae97d9e25360c03200f81e116bd8d297d86d678044d336085ae13440e303b8aae03851fb36085ae981a2a213547e31f88c05251c05a08b80e911ec47a25151bb197863e510517b06091fa48c92a22ae8c1e31a8c623d28bbe4cc929a46e836e45e523306091fa245891a32a8c9e3858a762ae92a1) (ReplayFast.packedGroup 6 0x214908a3b3a49237983d283f92027da49a7532a8a6a0e89a680094b219697c1269d4caa29a83a5fa8fc2776963a360a8a6a0e88fe1e9a6365da9f6a1398bdaa2a9d522698226708563b214a636394ce527da4fc358e8fc2503563b83488fe0d087a65a296a620f97253f0c85242288de7a886963f08402297963a7da83d25a957eb9f584de6bf8eaa85c83254fdc7861df97e13f0d4664fd84023f057bf0809d515d6e5b267c49270588926064515f387a0fe5d68de6457575b68a8dea63d56f30d5948958ec342834821a05f908a80055df4ef8d424f4556b1eda08954fc50e75454d75a286424f354cf52c836266154cb373826683e54c352c835657854af2bba0e1526d4b22b999f22a8a0e1503d4b22bb99ca2aba0e14dcd3c20db95014cec35a0d893133de939d4c3d5a24adc35651e42670999a15497cdce13da5a233d9fae96b814a55aa0fd48ece4683b5213322a221479d9be06296cd472c18a53e517f7499eaa150a081225c89637d517b3b78b91457cde26384c7b5de83be02183092edcc7a9004b272eda1ca5038b25442c83e90050f736d95e93c6cdb66634b2f2ed8f1a2cb506b3798de262e504b3bd90f52ecd1564129109269c68629788f6519944220f9069192cd422e88aae3a6864a2ec8962268908208489a544dc8e22399fd1440c5428104c6ba3d8c6a5c950fb18f98dd3f1c1820708fc5268cd422684bd72e38bd53b8ca92a484e5b1db963aa4141872a88d420614a333508aae8b1891e28c8daa3b849a33788e5a43ca2d240189a143de4621fc50d7229953d42fc25293d50932e3909d1feceee1fe508f017981d3fac06244d4bf33338fe929bcbf229b43b395683b141ac41670b4edb3038ed9418cc16530503b20594cd0e8c0ce0e84b932e49101043c28a0434f7b00593713c6ce6e5a04f0728294c93bae1ca4724ed3245891a1864aab1a0825907ccaaa07c4eb340e9061395cafa225a2b9394d8de64e83d25f04e0729e818137de2b63714d3f1e0951131bc1829484c6b20c88365a24c3f4ad917a0144bdb65697ea0f498f5162c83218fa1ea1d78975031cb7e16280c52f5d94e48e4ba702697c526acd4a26a48b383488b28224b47092834d2b8d8c680043538ef888e2de83511fec88e1fe4ac31d7958d2a5ce0e0608e05296cdf607b465719786564fd49230708921295c7b644a49fb8938b5a85f489339590f243da2d23ae8f06295418725881851e6cbc2047a9591cec3d27db470b9ec8ae51b6cd461c2464b3788a95061c642061463b1b68d59186ca8606042e33fba85506ec61a680863a06e861a0b896f234da706216881277790850b8c61a68082e20d98c650b8c2e268181ba683864a214a79e1e997365ef933a35b878e63688465eda08d192c61a6809a062e681ba6839936210876a4279a090b8c61a0b89a0118ed98239d8ba65bc81ba68393de6368a5a68241bb1869a021ce96f206e82e30d795dd06ec1ba1ce96f22e99982681885e1869a020d98c662048e860b888fa821868a1e397bd0b8c73a5bc8ba666088128408fee23d97be7ff863a19298da9dc987106ec73a5bc8ba66609a0a2178eee1869a024c4930e1ff836631982e21fc880a61ca46a1a1a95e139a86252682fe85c8fca09681ba9c3473b1ce87ce577473b223861a68093124c382de681873a710886620482e26828b5a2dd8b7a0b2834e64d8a0630491e60548e9e1dea39a77786ba0c9a9a6a188c8a022a00a2a2867e3ac89e6671473b1869a020dd9981186c73a1868a525bc473b1cea85a660473b2298f526828e02577873a6609a062ea879a27e9a0e3b7889264d9de620a8bda67149fb18692165bc473b18696f21ce8c6e2d6a1cd1cec61a5bc873a636885a0d381be0778ae11cec61a5bca50218696f24359a0e37985822b08d36216993620fa119186c61a5778e0227e8ba66609a063d29a0e1ce8c6618695de3a18b462f5949a64d88421daa0062389fe52f5da0e2398a5e23d866a1e398da211a0912d1c65a19097be6368fee8b849fb2e999821ce8c6668298723738db61949a0a3a1880a80f88f283d473b2e9998218695de2ef8c3e6829a0631a9a0e5d68f4a2fb8c6e939a3322a28aca671993667b82b61ce908e43e89fa61c8db652b8e5127ed9c62589a063a78d422e8868627e876a42f49fb2f59b066ae8a4ea0c8e326c3473b67189626818e9e3508ba243090822d1a312891a2fe6c197be1d680ce27e868a1ce4c6b681861a5778bbe30f9a0a3b78e9a8788b126718a8a2b28d423de99ed186da063ba97be0d58c66186a4e667180de3538c2235b8d3e31a82567154d3f2e999820d58c66186a4e66718eea5ef8d4e1e780de0ab8d6e80d864a61ca7de308a4ee09f8c6a67b8a8a34f461b3ba97be2e999820d58c666828f4a6839a063b78e9a2ea879e351906a3b48846210910e44498da64d90063ae867a8e9a3c237699ee44981c618698713bacba666083563199a0a3fb868a8789a066718d422ea8eea)) (q (ReplayFast.packedGroup 6 0x7b79c2201b983a1508c2641e99a21088fae7da932a3a29dd9039dd52039a0020648196835a2968c280822769ede4af90ba83b806a2fc8fe689f8f6e0c79dda838824e8f1428313da801084c1460f880a23ff41970849d5201b8192039a0020198c520a0a5a27eb98c6065a0e22bb81fa4974197052806e08e831e0748f9e83ba286065859283f4283754806e80080663149ede4af82823f9a27e3db9dda0c7a5aa838431f08e81750a0c3822fc8416106a0ee7da8cde87f4213084a0e2754a0fa33480e6800853601b81920198c522bb81fa093817677683263e9814609f907697989362e5a381065cd1a065421383e80e6392a001065c49e8ce4193064a0d60a09c22039a002064a0d68a59ede11192be2448212754805a08a9aee6bca0fa15f8a9e3f9a27e3db816277681420529fae0c9a89e0e6808a30a8292948831d064dd52039a002708838a064a0fa838805a08a80663148ade29283ea9689fae631814a0588f9e8a18fb2164a0fe29a9dda026858e06543eb2479d52708805a800822a7b792be1118cda85b8fe689f8f96058800a05280ea7eb8ada364a2aa83b4193838805a08a8066314853605d8fa63e790763e48fb22858e3283ba0fe2b78a4a29a9dda02681460648196160859a1689f6a8348486822845a0d791cd0e2c212039a545084dd5270883ea01941d326481d1039c0e67548066314838a83899c20848ab283e83da041824a0c9a81201e9ede3a4a0d6336a5e6264a0ee12a8cde6d889ba2a0438b0958aed084c0e675484760198ab20f6824a7768146276a0d63348aa697941d3332a5e5059ccc626f40e77089d520198c5207480e683b81668388aee09481fa0c99dda0268212a45a0d5084e812708899a7089ede08497c60cec4f6373416775481d204180e683b9c2208b805a0598e363e9a0fe89890763dfa0d68a58cf27b7925a13d908d041c14a05181067eb40e7708805a0198c52337a69211f9fae7da814a02780e68388aee2b7825207e8a4a77685aa0658fb63e8932a13d850e6068d667b740e7708822e337847e7da809e9a49fae052838a01681663e98f9e41d8f92039a0d60a0c94a0ce8e91039dc22243899624a8f6603a80e60a0821278aa102158902d074dc22754806631483ea07e81d28388ade0948a4a77684ce83b8146708809a01680660598fa63e790763e48fb22858192835835e8a599a247344cf0199c220fa82527768c522b78a4a0519c2202681fa01680660598fa63e78f923ec81920d791ce1058d6d074e0fa0748477390a0ed074e0fa01981d22a99815074e0fa01983ea07e805a13d81d205d854a3e99ede8989076335a5da3fa84228359f6a339847d0facc522bba0e208b83db2a994950f5e0fe47e9f69084dc227b799a21088cde11f9f69074dfae83e84f6052857a71fa296403a0d689f8b6d068ceeea5140ef1e18d3d019e3de01940e31d1a789019c06634d94ca13d80660cf80e207e9a5e485a7924f79d524578bea30a8a4a0709c32a279ddaa31a0d60519f6a637993a01b83d624940e3532949a038888607784e28679769038c21253284f606883da46ea00207482de038a08a1d7878665440e310584a212284a611d9c227b7a0ee7da809e017908e3f98f9603b80e225f94ad074c1d255a43db0849985068c69e068a001084d4ca219916a462867e9c187b9074c7822b0414f3b58325041e5de77640676bc94ca13d810607e9d52053a002074858213899323069fae33d814a437900e89f81620158066016806e78a9c22835a22a9f189d622f8e55074c14e041a00207490fa66141db29aa419074d4ca24083322148c2aa0e98ca394414f04194ca19b868631a814e0629a11053c81e19b86821a186265a296c6591814e1379726379a0fe4aa902a074950e1e588ce41690062019721074e4363a3a101053d6465a29aee6bc88a25a983d27da92020308b563ce410753289a69dc8106800814e49081a207481da83485b61ea88b266141db80081a253284e27eb84f60769dda183860283f9f6a134900a3fe859e38f8bd9076e00206894b208882122f641d34f3865e5b141a3068865e19697a5068c656521414f041a68e269410753289a61389fae160949a29284f619a9242041a0d20eaa53205381d207685ea176a0fe7da8d1616c90124158df2068883666141a34878fca0cd414f532810691a8c0213887ea834866a1999fae9dc85825268a4a13d9dda9ec814e13385de382900a4039f6a3fe8fba02881a216d86f20f683ea344a0ee35b82c66bb9af22598bc22df8d621c78cea53645b7a3f99ba2109911041d4ca1389fae5268a4a13d85e217985d6776a0fe9ec9f6a30080a243885b62fa949a0cb820e2839c22041940d31ae0d23608ece1378c6a4e299b93b3e8e66614d835a296c631a882213796a5269c9a653396f52f6e0e270881262bb49a753289a62f6a00253094d52f6c67e2978bda8348d82776a786a069c2253093ce034950d360c3425ef93cd2f6c85e) (ReplayFast.packedGroup 6 0x223920a3778a6e0d34ac32298ac2331c18a5bf4a830db8a8117acc76229878620581322868cc617a4a1b3bb8c1e27e888e0d28a9e0d38dde48287b6286a5d6342912917aceee3078ac285f8ad6097a3622d28b56883826a58099d607dc1f617a9b01331cbae85f8ac131dc8a63d44c6b210876a4274c4f29d8bc92cdcede2cd40e33b78e9a0389579306c61606e4c036f0822673e4ac32b08a812fcc22208e9b1d08bc22e71c4bdb211909d29dce9a29da3952f2d5ba56d861656a4b9721fa2e92dbc35a5ca4adb2078e5a21f95992b0c36e9c84a9f308a25e2d68c612a0d3d60d693a129dd1564308e21283ca0e0db83625444a0f4e7835a4f449e30d689db4f6914e4f549c3266a12126fcc162e3a1f126ec05e115899e993908d05dcd9215485c605d8dc5195cd2e17d8655269cc2e2f2495333d8dc1252d9c25d6494701f8f69245c9162468e0524dc01e833492f30ba4d524ac02e90f43172d98315249c02601282a514ac07a14a490f34b85f613b44871219e866f184567fd465719584ed102cd2e8d1a10505dcc82321817610248b32a7809e993479725f8aed1e2cd1a29aa1dd1d1c07e9fe44d702784d5177cda638784ee97585dd1aac66a19c814d195c4de961447332c891a2a58471186df66107a081180c9964a045e37e7a0821449ea9177cd2a29e45b32ab928107bc1ee16ca07e1079ed116cc5b207b45db7b49b721199ea916dc3f6435878a56c45b310e84267aa41ef7d89e4e1149f49078cda605481e202d80be29da1ce07b45ab8369ece1509d41078d8320788a762dda1cd059c14607f8165167cc4e3b9458f8e68345161d7a60d9963505dc02e13c416f3e8800705b800605d44ab12684a914ad60204a44d701680e912ae8960c9449f14aa0e5121c4866dc84627b44487112844670744771c5a2d911cc916186445b25f89510fac1fa07843db25f8d69019e46601943d71509d510f3c05e930908d065ccd29794107272a295039cab20f64067041a0d6039806601c9365039c10683580660f3808e0f5a00283398c675480e6019810683583ce023a0ce7eb814a70883d6800822a016897e0faa0e2272a0ee05881963e943eb01983ce041a0d602383d6800845a0fa8e4e83b445b1058f750fadc2275483d6800822a041a0d60f3808e0168066039897e05d8fa63e489460278f7611c9f690f5c10683583ce019856287243cf041a0d60198cf2840a23e8a98d990e2d32aa4b9301019c10683580e683e806627389da11da0e1064c48e1aa406783e810683580e6019a002064a0e22729239064dc2275480e6041a0d683e8192019a00214d83ce776822a340808e22fa3fe0e4805a244897e05d8fa63e48f6a872841615d894605480969df8335019c0e6041a0d67548192019826f13da1c9019c1068359d5203981927088066314838a83889ca83b826e0f3c1068358d020239d5201680e625f932a3e98f9282984163da438b041a0d675480e60648d020239c22016897e08b81763e98f923da841611a89460279f69064dc22016897e7b78542064a00208a84462a78fe689f8f964d741937b78542708805a0198c52064a0e2272a0ee4238fe689f932a09bddda42f83e9064dede1508cd6708805a08b8e2e05da0fe3e9a26285b84166688ce609b41070399d52064810601f84aa800838a83e8282039819225f810612a9d52800838a83e83ce278a0ee0198c529689fae127806e3db8f9e8a1a4750f3e002754a0e20f5823a01b848605d8c763328f9e83ba2865f683ce7eb438b25f8cd214d838a121847e081a0e20529dda1169fad12ac10606484aa83e84cf33d85623f444ab0418192039897e75484aa83889e283b84ce134c4f68f244cf3348066314847e38a814683f90be77644ab12a84f61478fd29949fae321a0ee05a9dda074c14607444ab334847e38b814a051a0fe7eb9dda152a5d5041c192754806e039897e0198c527b78cda041a0024af848683889e283b8bf23f9a27e3db849f38e9dda83f824e93d448701b823a05cd83e05d410775480e6064817283e9ede041850ea2b9fad074c20a074410775480e6064817283e81067b78cda25f847f01b94a224b41737b7806e25f983a150907a3eb817605c814a0519fae776845a08da0e1116c9e2615a0ee0face2a83f43d79688ae1065c4623e48e3a03a930283f809e77698427da419375480e6064a00225f9c22065822a0e2a0fa01b925d0f3c14a16184d67da85821638d2611c83ce776438b01b85365189839065dd52800822a01b9ede4af84460e097c63f9800a9854193064a8120649c22754806e039897e83e983a41e8fae3e6819613d851e7eba2827da838a83b843e8299dda38aa5d683f438b33a84920f1831f0218325065c22605d41937089d5201b80e625f9ede336819283e8106065a0e20ce81060c7a0ee42389c23f9431f04180663148cde9a49fae0c781623e9a26297884226cd9f690c7c1fa07f8ae67768a6a3a283d5065c22e9794193))) (q (q (ReplayFast.packedGroup 6 0x20480aa0ab80b20cf857102cc2ae02aa1e230881e604da91a1cb8f7209580b104dc81203b8d260ab80aa87882de30881e631096ba1f59e220d28f2a22587b60ca81360928a810abcd2602aa1e20b282de03b881207980ce85f8bce2d68b828d8827e01ea48628f844206282ae65c99aa49884ae42b88963e1444302a8bce20480ee349a1e2079a36201e8a3e0b7a48609fa17e2d680ce205a24e12b895618789fa5a540b303b8c22204881602c82e502ac0ee20480aa4ad80aa03b881234996ba30880aa29b412f30581b902ac2de03b8c2220481e60338f52110892a2eb912e8bc812e02a8e963ad8eaa225a7e65bc827e5d3492b0b282de03b881207980ce24a948a319871a043492b0d5844307982de00e82ca03b881203396ca4ee861e04396c28bc96b62ab8d423b18b3e09f8441043cbaa305810d0b2c2ca03b881266342cb03b881207982ca8788bce2b5a36201e8a3e8788c22628997666b99be479999e2588d422bd834a30d893a64642cb07982de00e80ee20489fd00ecc228bc803903bc2ca24a80ee2048d06284864d0b2c81234180ee24a8a123d481e68788c2285f8ad64cc8bce8d88b5a3a189de01e96026e58a3e12b87b68ba82ca5738b4257d42cb878818a53f8b4254141370b2834503bcc2224a80ee2f381e6878872e0958f72a468a120d6881602c966503bc2de284835a03b88122868f5224aa1e20798e862a4a39e01e960292182a604d82722058dce25aa0be1ed84823ad88821d54a93284835a3a182de03b88123d4892a87881e6033a17e2b5a3622d6827e01ea48628f84ae1ed8b4682a89fa5b88a925c14b471ed96a25a68b432a4a0a92a0da5e04da8ba01e818227782a61638b069d9824e3218c968ad8d5e7f649fb0ac8baa27e4a1b0d682de24a81e628480ee5bf972a87896e635080ce2f3a36209f807a3b18a3e2cf8a925c24a1324a81e61f588122238f5127ec2f20fec3fa9ef492b349800224a89fa4c48d26000892a2a08d1633649fb349800224a8cda24a8d26000836e339836e24a8d26000a72124acd260008c22079803a8bc8a6d043c28a0eb8b4204340b33108afa3ba8a1234c40ab02a80b287b42cb0ca82ca467403b24a803a3c8492b3c8892a0068036029858d257cbaa3a68bd204349570b992ea5b292ee22389fa48281b22d1834e373a5d601f8d311f9e36689a47d70d3824e2a745eb1e48955110e2f23078bae11087e69a196d6520812e1f5a6da399976107dd99245e81b9079c1f6257881207985ea3418f52225834a15c41f7257881230881e617a8ad69728a1a628825e34f81f51c6c71a4e14d3f0d2889534adc2a56d4b4f56e8a4f1d9991d257c81617a88120b9895e07987fe341879219449ff52383565b346534e195b61948db635c495f20481e617a948a3418f5222595b20d2835618749571da9595225d84e861471b1e49489187c7925b241e70798d26308861e27e8a6d187c5ea20481e615c81e634980022048d2912dd1ca56c41e70798d26000881212d41e717a881220582e634980021ffa76e36d81e6522947a8bc8dfa51d41e717a881220582e634980029db8db63bb8c2231081e62be8bae1cb88964a88a8a255861e27f869a1ed888a3ada9723768e0e1748f0a62196be43c871a8b48b7e2578a4d079cc220ca85ea20488160b9865234980029db8db61ff8d7227796023bf914243f8d3e0798b4e3604d3f34f8d961eda972376821e3c24d973a19b5a0899c85360c3565ae4d7356c95a28bc8efe56791422ab8d429bd423f08f8d72365423f08f821a08c9b1d255c6522554d6b41a9251359c15217ca5f92e4d4922e4948d083c20e6cb82026d3420f089820e71e4d3f3598d3d300cc0208c823e6ca4b933b78b91359c2260839c75358d30e5ae4d3f6ca82026d248972be88952e4cc662e49385349c8123d44a53482888e1fe8a33975834d061c18655c4a1b2b58269282cc1628c496b36d9666005987907dcbce07da17d17ac8a617a896a3d489fa294496b17a88a63d48d060d2a2ea12d461f701822674b44b70d287b630888163bb8a6e482a24e223975225a8dde8bc8a1a0b382ca0d38a0a4368d0a014832a02184b235b84b517ac8a634185ea2298d263d4861e34ae17e2b58bce097826a07dcb563088eee2d3832a883960207d461f187864f229950206295e5187e1e23088816373835a5998db6193872e3a1861e7179126852a132451899642a83ae5b6464f8788aca1938db65be96d25bb8ee2a659125284c7da2844d2733685ea3498ce74c4a2f222988162d38ce6570933a03b951287d8ec68bd9575349ccda17a8d171e0a2f222988162d3836e0d693ae4f495de4ef93c61938db63b1a2f63b84ce750d9565336d33a4dc4b4f3088a022ae948288198a23c98b4d335cc162cd4c77222988517ac5ea2298d052dbc35a5be45eb3358c2222985ea20581321e08c762868a6d17accd617a8b6d335c5ea5874ac334d87b517ac8a63d48c2217a8ac229bceee) (ReplayFast.packedGroup 6 0x9f783ba006807a49f48e30d9938d03bc0ee0b7884325787b91cec35e93440ef21080ee299994103bc8421d6873a238a7de9e4827e30a80ee5cc9716943972903be79230aa7de09f895e03b97ee55397dd03bc95e1eea79230a97463028be62f88686203a86e9f7895e1d6a3e20ae82fa0bf83066bd826a0968ebe1398a8a3f28c5602f90c64338b7e41090c23a5870e03b98f9238c8421ce88e229996fd238c95e258875a1eea8a65d188e20d989e353a995e5d2a22d1cec95e2039afe1ce8686919a7de85c8c8aa25893926ac366545473b2178eee25788b61ce93d65a4951659383d2a2989aa3a188f67e2473b257873a258c3664ff473b2178eee22d87baa29873a238c366512473b3a1883a1ce4843210895e030c7ba29788f6237895e203a8a63a1a7de0bf83060a39b1a0cc8be654780c21ae88d24a6484325788e21eea79230a8be62f8a7de203a86e919895e1d6a3e20ae82fa0bf83060a39af609a825a1398a8a2588ebe3f280be2df8e96210a9a664f4843210a9a62e748439269a225be8ede3048842261a31a2e198e9258dafe9c98ade9daa415238c9623c3895e1d687baa298a66238962627e89e25e449fb9009156430a43259283664fe48e31d688e227896aa0d99469278cb9a356910e401a39627883665a749e350c88464ed48e31d689fa27f89e218dce8620f863680188e281349ff51189864f449fb2e689fa356910e401a26e5a149fb20f909d276cc66424884220f9685258c95e1d687baa298a662588c122e78b9a5508c5643390c29ef96320d993e5258ca6625896b226c83665c049b34f694ee5138c6688b973a40049632998c12203885e3bb88b6258945a2ac89b20d996a926ccb9a3518c5626c8ec5258c96227689aa278c3665a349db3a798b126ace860f486367cf4963319943e51189624f449a30ad8842711a26d261c2b62eca26d25acb9a2f6464f20e83d2193896320e83d27cd495f9ed8fed1c1ce9e9ef883a1c140c70b18c4a3ad80c63a849570ea94d124ec56e15f84ea370447306081c611c492b3a78b8903cc77603c44733238471248cd3a5e1461f187a089241c0da26a48db2ac9479170d3ee170489738aa0251f5db3e74d846675e478b13997691cbc9065da46532238649193c8f67dc464b4828a32281410f1e4810d16dc41616d4213081821118be2ea22545b307e85b10b5c5fe1e240cb0b580c9187c8da44d457300e8f61102c5f610244b70108f0512bd4f299544434ae8f810e1c43e0e142cb1a1868a1dc42b30d696f50abc1c287e892107dc36a99841e758fa57a4409d1906ad75e61f98c1061dcf21509e7d04dc366461412f0e7839a1fe40ef5dd8dba63540b30dd951502add367fa8536830403b204803a02c998a00e80aa380813604b864e04b80b200e8b6d02cc12e04d803a06a80aa03b8e8638080b21e1a0ca13787b504dc12e02a8e0200e8d6202a8e0200e8cd904bcc2202c803a29b40d71099ba502cc0aa1ff803a02ca566204924a04b80d606e412f38095e5035d17a68740b320480aa959803a49280d602a8e0202c803a1ff813687881aa5718cc604b80e104dd38e31989e22e440d700e924a02a97fa2d6a25e2078bae380803a1ff80d6313998d035c0aa5fe8b5a035a25e2078bae00e87fe30680aa44797fa2d68346094a25e380803a1e1881634d87ca04c8dce29540d702a97fa2d6a25e207803a2eb80b21ff8c6652e861649240b320480aa38080b200e95a202a80b2959803a1ff81f666340b307e80aa0dba56602c8a0e588960634d961e4d1959102cc0aa959803a77995c657a812e03885bd00ec0aa307a2de02aa4e220480b200e948e52280aa86994764e187fe03b8e861c68c66305828a2f5949213794521ed82b23a79ae626140b300e80d64e780b23de40d7035803a02c80aa95987fe319835a27693d102cc0aa5fe8b5a8978d362e587b635e403b00e80b204d818653e81e656980aa869959e2ab80aa869959e25895b22e884de18b9581061c13602aa1a600e80b256795b244797fa2ae8b5a89795a6227818504dc0b200e95b256e80aa869959e56d8ede19281e656940b302c80d702a84de03b8e8604d40b3197803a02aa1a61ff80b20ab80d60d88c1e54495165418aba2808c5e28295090abc65e02aa1a62a880d60d8951a2689511035c36253f40b300e8c1e02a87fe44797fa2ae8b5a2e08bae897881e02c95f657e95fe18595f102cc7fe207865e02c88ce0ca878609f961e5888cd658140b3207865e4168d7e2b6962100ec36e00e80b20358aae03b83565b296c21878d420a28b3e3b140b302aa1a69de403b02a97fa2eb803a02c80d63a19c6902cc0aa5fe8bae4478aba0dba1a665c996665a80b24859979079cc1e02a952104dc7b68baa0c903bc0aa95940b31e48de225740ab02c80aa03b8812349800256840b302a80ee20481e61ff80b2972a17e2f38b5a56c84b61f5881e8938bc902cc0aa20480ee34980021ff881619482e502ac0ee)) (q (ReplayFast.packedGroup 6 0xe833103dc0f60b9852a13a80f703d966e9c1955e41980f659b885a0d3881293f88664f781a61cb452b0dd955d13ac2e639d80f659b927249b8b6a06e40f762380f644181b903dc33e31482e606280f5113dc561089f7d10cc4323908e3680e4433225a02110bdb3e72f845675e441b6a99a990f4db1269d43037269cde1149ce5075c546810417f1479f99055c5d21738ed103bdf2a859854276440df7d69fe6106842e10c9ebe703928682c40132068011036c1c631b40c32449c2606040130048686030a93aa1840d36f986ca6db40c77be92962964013206a3de03180d200488665c793d22aca482219971e206a38a5ee9711031c1d60d581d603780d2004881a030961299098ee05f80ee004881a030a6420348eb621a8ea20c98dee0c0867e3bb80c605584ae3d199e218280da3529b55075c0de03494dd037c1d603740ef21480ed075c35e0348366206801221a8eb6030939e8e28ea237ba6420c08e863bb867e3d180c612b860a1709ded037cf4e1e88011034ca6620680c20348aee0378f4e24281d619f8d4635ba146039c5b203994b1037ca660348aee004881a030886a23e830219f8d4635b844e04e83d21e7a0a270080de4a0444f35b80122bba5063cba38a3a88e869eea14284a860271440d300480d23d387a1034ca66004881a030a642219886a23e830219f80c60f48072113837228280d1113d4b20d789fd0f4c0122998866578938e0d995010eac392958929d004e82600443030309535075c0c22978909043df5e6e9844e79940130048c2aa0840ef0309085004c0ee20680c200481d619a8f4e23f916a04341d7004881a0308f4e242410f2078a660439a1a0c0a481043c10e91c85ea075836654096ae6249715075c4ea0d793d5043c1d6043401320680c29f6878a239867e19a80ee2068326580840214a99fa2778a5e0308a666bf8eee0eaa84a1a9a17209d805215288d239ca70e0228f460f4834e8938a6a944801203985b21b643d33a1a48296598f282c43a321c8f4d0c0c30268540ef20680c203b867ea1843038e59156430993a40081b9075c3665c096fa2e6a39645590c2356876a5a7410f3198e8604393b64f493da1da89d9043cb8604394b631a9459043cb8651c94ee51382b6553876a9b1870503bc0c28b8a706a298a66206878a29781d63d388fe20780ee0c083660439a150c0ce86832878e1d896a903bd4b203b8635075ca5e030a2e29c18a66941881a3129afe3bb885e0e798be28187f29f7854a0a3a1729c98c8a3268cb2234a42e075883a7a883022bb8012039883e0f482360909b29004c3a200446374ff94ea53893d651b944a1dd8b9a27840ef31980ee2e186b645590c24fc94b68cb9459043d7c220f863604398dd20fc78e1d899511ade4028e5946903bc0ee50041d70758ef601487ee1ad904920ec7f21fb83aa412a1de1ad89560b089711b6c6da51943d34f383d2537480f1079b851eedf1282d844e71547a3030880e9ab478b030a48d1b6d4de51086da4e640c73a89ea22f0a6124f880c50f4d46651087760f4883a7d3473b2d48b760c6470f1c3873a27e470f4e889aa58546af1ab87a21eb958d1abd53a1e9978d13bca7a29f896e13b464f3a6a45d030e82603044eb4e8883e4e74307289857d0aed2368ee41d700f878903bc9b251c40c31ab895e203884203b895e20380c21a1a4669f7a79207588521e9951e94c82761c584ea0ee97c201e808615fa2aa43b41d725780ee030880e91981d65f0a79230a8c0a2f98be29f7827e1a1a86e1d687ba8f882ba0a382fa0bf83066bd825a3af84e601480be2df8e9691f951e2078636637810e6909a366798d4e8cd41d79f7880e91986862579afe85c87ba322a3e23da8939030c0c22378852217a82230b80ee257880e075832518dd71e5c99722424970d043da1a261864d030c95e03087a64dd80c21e9a82230b8c2a03b95e228380d35c793ce5c8970e034810d030e82230b80ee25797c225780eea08880e54786a618d870e03089011c3cc2a1d688f61c3968a4f389625c9470f30b8c2a6379a1a2119a16268864f65490926524637a088c2e2fb80ee25788b65bd993a19398dd075d7c262a81d6543968a4f397265a9a8a618d41d709f875a63781d609f875a1eea8a668598de261896a65441d7692961a6569a46a298e9e1c39a3a0759045283c0ee2998a0b0d594b1281c4061008c9a8af49fb9fa972125ae48a91781b9258c6365a940ef203895e03b8843138866a215a532210a975238e40a210daf6021856d03bc6ae03b483f4e093a64df8c6620f90911abc8669c1884103bc8e220380ee214896a1ab89fa29989fd1abc96a23880ee1e988522038eee6bf84dea5ca7fe1ab88f6299896227fc3724f0496b0d788e303b87a62388a6657a48e303b88e21e98a6654048e320380ee21487a61d688e20d9896a27ec6863d3890125ad3a64e7896a4df48e3299880e03b88521e98eee6bf84dea5ca7fe1ab88f62388963) (ReplayFast.packedGroup 6 0xbc81f20da83660b99426a2980f604c81f60ad940907dc0da03c80ce07c836650b836a0b9885e2048eee1fc82f2a2980f65098ea2a5c8326102827e919a4524cba67907cd67607c965a3a7876a03380da4eb98b204c41f303380da4eb837a0b996760bca38a03d8ab24d540db036a43603381f20aa81f60b942aba0180d907cc0da30a81f28ac82e507cc0da03c80ce0dd956e46d91b22239899036c0ce04c8c1203d81f20b983760da88020aa80da53d834a55282ae09fa36255542af1d780ce0da837653d8b8640f86a629440db0ab80f604c80ce07c82e60da88022e1811e0d591f247b837e8d88ad209f828e0a5825e3ab918205e80da905909a2f7965659aa2d2971437f03383560da96650d5c0ce0dd836a1f382a90abc0ce07c82e60dd836a0aa82ae59887ce55442af03d813203381f20b983760da82aa200835653d95568d8827e3ab8dae48282ae4268bde376955a8b4a6e90d5c13203d80ce07c82e60dd836a0aa8c120d58c2e1f3a3620df827e28f8eae59aa1ba432a5a50d5c7ce59942ab03c928e4a2956e59f8b6a62041f307c80f2441988107cc1f20aa8ea221a8812a12a9729e784090aac1f204c80f60aa81fa441987a60882b70ad80ce2e18af630c876a90c8e9e4439122a698e2642c9b9a26086010aadeea0d541f303d80f203381f255b98a60d7828a59f954e0aa41f304c83ae77781f20e789260ea43af219910615041f303d80ce07c954a0d7965a0b2c81219441f307c910618541f303381f29a28a8a0b285ea7e3954d0b2c7720b2a54d07cd0ca433a1ba43083ae07c4617499887615045eb92a80cd150c0ce555835e59942ab219983504ec79244540f304e82e603c854104ec0f203d80ce0dd836a17a813a0aa45eb17a8d3653d45eb03ca43603d42ab90d954904ec0ce04c8c124cf40f303380f20b982aa04e8d360dd85ea552413b0aa813a03c82e699880cd0aac1320aa813a59d80f20b980ce14acb8630380e10b8c61623090910aac1320aa8d3603c82e603393460de94090aad4a634d80f20b981324d18f0e3f192562da982106cc2e603383760de937904ec0f20b9836a03340f306c852a04e80ce03c836650440f304e81b203c827e8d8985903cc1b204e986203c80ce515a79e2bc41b314a80f203381b21e982c69148bc25cd83122bc827e0d994263a6878e73b41b314a80ce0d782aa14a80f20338b0a204885204c85b25d581b20b88af28c7864e09f892e55545b33b78b863039152455a1ba3ae90c2614863a3c042ab0aa852b03c88660d5d10659940f30d58ea614a90c640185b203c813289b910a8ec8dda18d8de259aa5ce601463721ba8d6071965503cc52a43190060d58636190852a43390c243190060d58ea62048b0a04ca402442881e59582e22bc80f259d464304ca70614a90c640183563a9910a8ec864255192463789559190c35614a90ce430a18e44e80cd16cc13a03385b25048366598a7060dc955116cc52a43190060d5813a16c966218de26e04c45b3973813244297fd14ad106033852a0dc9416033852a0d7a68a2a6966621b986d14ac0ce9a2813a14a85b2180c0ce9a28a9a39e88122c29106505986e8f8879916cd106555452b2ac80cd0fed0ce43090ca3ae90c64018ef90d5d10660841f3400956504ec5b20d580ce303a23243190068b4897e2c28c52204813218083fa18d82e22bc864289b8dd614aa706491813a2ba955a07c9419190c0ce16c835650286420d99659190c0ce303a23243190060d585b204c83fa18d86020d3924605e8b3a60943fb033a1ea0fe940a9c18372552463703397f6501a26e595a7060dc9545180c81e216885690083fa5fd45b316c80ce303a232432a1ba0d586025058f1e3ab46030d980cd16cc0ce303a232219835643490fe2a9897e2c293ae14a8af23fba24219c96564eca3d114ad3ae0338c0e88c90d243f90ce4208aa625f8b86314865a3528906397891e36a966630b96090fecd0e87a96590d5c1320d580ce303a23243190060fe982e87aa26e604a5ce59d43fb0338c523c38f4e04c8356303a232431900621996760aa8d0e1e9886260443570338c0e88c90ce4308e9a2e242f34c780cd0aae4a603341b34779811069c80282240cf13a860262580ce59ca65e16c82e5033c63618095621e4864206980ce09f8baa0aa82d20bc83fa60a41a718d852a0b4982a18095621e4864209f81a603da4ce04c41a71ff82d260a927649e8356508860255886426978baa8d2a77e06c81a6207825a18988d639682e5190e36261d463704ca25e20786025588a76893989d180c356508927649e86022da9875180d6720d5942262585b206245eb4d181310d5c5b20d545c33a88f4d16cc81214ae46661d43570b9852a0d59562529897a19087ce627a292207a05a60a82e61d78132200962d0d5c1fa4ac881216c989e2178356192967116cc1fa4ac98963a681326258e22444a1ba0eb8543a0180f514ac36259c40f703d988a13acc22)))) (q (q (q (ReplayFast.packedGroup 6 0xe889090fbe3e20ef43676b781310b6c7621e399150aec5ae1af8b7288e83ee30886be16b81f203687de006a17232982ba0d982da11780123d6847318ba0c9117c0da0339ade05a834d0d9c5ae0a581f10aec02a16b81f2036801e1afa1723bc8b7a1f78f460d980120098ca63228f620ae436703380da95c9add0bdc53e1519ca10b0e0de1b59f0507cc5ae1af82760ee85ae1afa17209d81f200a80260b080523298c9a3228b72a03802a30b84b507ce73200a802616b86be85c8ef209d82c2014845e96382f60af827e3088c2e03684e603080ce09982ca0d981f20978a8a03d81b907cc0ce07c826616b827e319954e36d94e9117cb722d98c0605680d90fdc3f643597a9108d65e7ec94850f5cf5a61743af4d29abe1409a710eadf2a1439d91017c05e10888b1043c10e0ea843620343ab70484227b0437f23988d600481320df83970e5850a54f43977b7851672f43570d59ede72f85467c743570d583d683e435714f83550dfc8e62358626004813273c9e7e14e8c7d0d5c53a76142e77bf853a75a42cb36d96fd0adc99a0e142ab82f9e3a1b1a06907ccdb665041838de8e8504dc1362a68aa252c413752a812f2ac99f1012dfa6830851e74d4027060802601292e903de68a86f8ead038cbb6574404b060802601291be1e481f231483920e792f2958835e481812e3d592fa91b87fe8d3404b060802607c8cb6324804a3a0a292207a7324b792f2038812e4be40e316ca395012c182009920607c818a04d40433048b9a038403729980cd009c1f20da82aa03d88020e6804a00980420e780360ad87fa0b9988647d8816207888218f80ce47f8db61d79b510adc1f20de837606082aa03d88023048c5232b839a0128026010839632880363d68e160ad922e47891a630fa3fa23b863e1ba817a4d088162a68dea0338db622442b707c82aa03d880230482b60b291f634d8fe24a442cb18f883225d880503dc1f203d83560de91a60da93de48b40f706081f231483563d682aa0da82ca2008c12012802601080360de916e03d887a3f891fd03dc35632b839a0e48c920e787ea20580f60338dc619d8db647a83a67c742cb221a29293c83760b242b732d8392324839e1d687821e1985e1b78e8e2c8974247442ab07c81820aa82b50d5c39a0e78c750aacc5232d8cae0e683923288c920e787fa0aa8f5a0d592ae3858832379a0727c9a11a1b2887e16292c90d5c8868a4a4f2476837246842f30b187550b2c37a45942b70da92250aac39a0e787fa4db41f30e6839e07c82ca0aa82b61fe92190adc0164d442ab07c803a00082ca06083920e7a5620ad86be1ed80020bc835a0aa42f30008c920d291aa0db916ea6c8bce61942e73bb90e10b2c18213a92e10adccb63248e8e24986cd0aac01647441f313a81824b893620ad93620aa862606092e207c935a2008ede233905a4018f164d442b720d882a4868d364b042ab06c804606082aa0e683923d581a90abc45e79042ab00e81b107cc7864d441b30e68392a1ba35e03340f70e6839603d4183204839a0e787ea06081b1071e35e04c4183071801204c8cb60e48c920e788e623781821af880a3a3935aa29916a476835e48941c732d8392324839e06c88de1af8e8e239a56506cc01204c8cae0e683923248dc64b4418300481320e683920e79ede8179fae55f86c213e88de18740f738481c618440c7320a551030c02a0e6a315013e56a03c404720580cd00ac04e011802a24497429bc80c22a392e5030c02a244974201392a600a89125d0804e01191c1013d30a011802a06089125d0a6d29bc8b5a9f482b5011e80600ac4ea00a804601392d5011c04e01180c200581820de8376483919223b91c5030d322013ccaa3239bca3718daa011802a06089122469c2630b82aa013934e4da92ee3b69146a4f404f32c8c8e39f8c9e357802a3d8a15a764923e105891284e8cca13d8d424b3918e11f8c26197814a7caa04e1529fc5011d3166f2802a011919a4b9865e32c8c8e39f8f62813931632a8c9e371855215982aa44693068564047030931500ac0120b2802a8ca9df900ac04e0048caa3238dc600a8cba01182e63d3847213c81b21a288f20ab404f0048caa3238dc60b2804e3d3a32a77e82e5013cafe0048caa3238dc60b28cb232e9dfa0b9804e24592f62a580c69758f3606c88f2192404f004804632a8c8e3718cb2060804e03d81b213c8e0e6bfa9721ae40f72bb801232a8c8e371802a0b29dfa0b9891232788e623c80f60f1980a3f4a5129b3a25e07c42e732c8c8e50a42cb0048caa3238dc66f293250add3160ad818a41442b74759221055c1562b842af0f180f50aac182244891a30ba4a107dc85a94c41f39a691724b691ad06cc01204c802a323a29e34c4157631971a74640f70338caa01180da6b7815613c40f3141857603340db15e9196033c0ce04c82e60de80da03d80f250b87ce06c413303d80da03c80ce04c942e0dca70655b41330b280f703680ce) (ReplayFast.packedGroup 6 0x190820a6d141ff07f822d190c642594800d1c1daca1b19a89153c57a06044f315384f11bdc7fe1bd803a1cb875e34a8b4e56a870656b472f00e87fe562959a56395961c1cc0e316a6891bdc7661e09c2a293917a64346f369998ae6b643172d283151bbe4363a146435948bf116dc49619043f716d83f51bac71a1e1939d091def62669b81088cb1a3a1421708a8161082c2220829b2507fc21607f422f633824608b46df1b793a91b9e4c285b46df0cf93e91b6ca2a6ec46cf8a19db91adc33e99a42af0aba0751abc4221ab86a254b88d91abd98654b86a11a9c03a591833e5e946a31a8999a2a894851a8cab22a6947d1a2c03a5bd833e661464700e93ce0cf948518cc5ce172834d0a1c286661445f3c6833e0b2440b51a837a654433f00e836a11793f61a2836a11780460cf88a600e87fe00597e20e986466918882a36840a63b86a620b86323ac86e5191c0460da803a11780165f886460e987fe20d88ce4179036684a3661bb440ba5c8eb61029885117c68a0cf88a600e87aaa37836a0cf868a229803a1ff8f5658a8e8634787866909a4668c8836117a11e1b187c681d469b665874d0cfc33e00e836a00599511a5c29a5a0468b00e836a0d6801658443678ad8cf2372433f011836a229868a005833e00e836669193462f1a43668c4367229868a005875e20986f20cf803a2f199b20d998ee18a87fe3cc4367009a4363a1803a9a0888a862a0920a382961ec82fe0d9469304683651a2c03a0d894e288d9a411a1c26e290440b0b1874a1d587aa10241ff59498ce07f9d091a0e92e135467f1878329012c62e0124653077813513dc4f619440cf23880cd0c1c306033442f10b80cd19bc4f631e401300480cd19ac4f61cb45df13d85dd102c4f610241e313d81e1099c4f6099466713d9211197c4f62c9465b2aa80cd193c4f637d464b13d904d190c4f65de463f13d99a518ec4f65f3463713d9869189c4f66ed461f13d8ed5185c4f68a2461313d8d09180c4f688043c313d83c10dfc37e03345ef13d8da517ac4f63ef45db13d86f516cdc3a03345afa5d80cd16ac4f6a23459f2fd80cd163c4f695c457f13da5d515ec4f640b457713d8a2d05ac4f605a456f13da265159cdbe033456313da179157c562033455b13da29d155c55e033455315680cd152c556033454315280cd14cc55203343c713d83c5148c4f61a4451313d8695141c4f61a644fb19b80cd13cc4f613c44ef15f80cd139c56e03344e31a080cd12dc66603344af13880cd127c4e6033445f30588362cd44377089bba1459b3d00ac02a957442f00a8955101c02a16743bf00a858d0ecc02a30e439700aa3990dfc02a0ec436700a945d072c02a072431300a8d550c0c02a69641a300a8fc9061c02a48d417700a8ef504fc02a874413b00a8cbd014c02a014413349a95da1448185013ce9a3b7880a04e400300087ae05d4003000804e2e7400301382de004813290d813e05d875a1e9978a5e58b8e202912630589be451913e5e69b9a42a90c20008b0e3b186ae2478d3a350a68a5e08a8a29c413f013a436068801204c813e5f5876a5f9880a36d906104fc01204c803a2efa1e297297fa8f8817635b8dce23d83be5ed813d068c01204c81a201391065f241a32e6876a3a7880a36d8c1293e4177204a8a644184eaa218e86004868a31e8dce013813267fa58d013c812013817606888f601941a305d8312204804e19e8416004813231e836606883a6176417710183020c48812013801204c839605d88f6239943a0e9a43629891060cc84ea3738f4e3a18bee3d1a58e42982f6151837d0e5c416053c0120534177105842e0e5835614e9b8679f843e05d9e65101c81201384160048132880a89a0689bb60d541a31058d6e5cda1e2a2688d201380128808312204867a04c88f6239830a41fa1722d98b72101919605a8da6097a72a5478ad20688f4d101c0126ed43030c488120138416004813210188f631e99f60c0851614e9e766df9eb205d84367974407004813275e854614ea15295a9f110c4c8125f480120c49106373437f10e9c950c0c4167519cb274a850a107830205d9ccd0c4c04e0958b12204a4660048132204804e09584060b9867a4658da60df88e6092811e105894a13b8a7e29e90a63c98b522dd85c235b831267d87ee91e8e4296342e70b985a9101c04e004a3c90dfc04e204801204c837e8f283550dfc04e095881223f801213383ee10189a6364837d101c81288e43ef0048dcd0b9c2e614f854672b4367105810e12b81c71ee81c6114845670441c78bb9ec1013c81210580120138d6e04781c6947a75d071c41601380128a28365013c41600483ee013413f04f9ed21279ff504fc13e148853e80b413f7c385327a4404f013813e10580125f490ee3c48259013c416004804e071413f105801231e813d0e8cf364aa413f204801204c9ade204841600486a2373a5ca0e8845e04fa85e101445f1a885ed0e8c012373a5ca20488fa)) (q (ReplayFast.packedGroup 6 0x37898a200d8a8a99f414f30888a62ae98a1050d38e05093a6013a465050c142053938620481f5053c1424df888e4e793a222988021ba834a4e087b6208a07a00e80464e6862a2e68e59050d3124e18137204a4664e3412723f800223e40e303880424e740e3038a05a0da80424f440e30138ff23198c52010934610240cf1db9091013c81203380e20499386011948e0139489049c0ce038837604940e31ff813603881424f5a05a0af946e9cb858a512414303881360338042050a05a4f4414303387fe0388c123f8804251a40e304d881203387fe4ee948e816a292514881e038413720480ce1ff833e52395d24519b9a44c900603388120cf948e00e948a2e6a3a60a78dda1ab41274e880ce4e780424e140cf0338c6600e94e22049486191934634d9465033c03a538a4364e68812521864634d946620a8a76537409304980ce2be8bfa2f980928a38a4206e41270499319033d31a033812716a855d033cafa2c181368fd814203381262c08b062d88b6615587d21f186ba4d28752147846a0f09a6d050c0ce2be914a6c2413702182a64bf81262d98b4a1ca8319033c12604d9ada03385561c1857a6c240cf04d8be66ba81424d28336150857a03341432ff84ca1fd41372ff813611aa2824d287f6155924e1479a6d04dc14204d80860498afa2c18b662d29395050c136123861e1ca8bfe15087f504dcbe604d8bfa2f98afa024a28e29081e204983162d88b661d38afa024a28e18081426b49a5669f9ad6266828a56f4143050876605386c61be9a79053cafa024a28e6b09a526b1899a56f41430508afa024a28e6a09a86693899a64841430a29585049d2fe12285562f9867d039c26e15540cf69b85466c2409302480ce09b8045033c0922bea4668ff4093053809201f812617a82826c2814269b40932d28b5e27c8cea27a80e605380ce2d88b662f98336049855a185863a024a1c620481ee1bc869a18b41ef204a5a215c83ad050c5366ac41272f985ae039cbfe2fe8afa2c18b5e2f98b4a02182a603989f2507a405039cb062be80860a9897e0e481260bf861e1d18f6a0398cc20509afa11f9a6d053cbe6053872a0cc414f05380862d78b4a27c8492925414f2d78b4a05389f218081e3155a3f5053cbe604dc72a0cd40cf03381362b38bfa2d78be62d28a420a085aa01f89f2180a3f62048fce3d883ad033c3922fe8be629080461548566157a40a021a40a2c08afa2c18b5e2d280ce0a9831286441372fe8be628d41176a59a9a301403f9319d91000c00223988f623c85e1000c03e13a814e07b88f21338eee00484f617b8c4a00091060ce92a20458e861e341170b290f60d7826500fc8f2919803d039dea2068403f0fb801207b851205388e623d88f203685ee039803e13aa4660c98ae62bb870a259816a0cc85a63218da230a82f62cc811627ca2123d384f604d878a1e34117054839a04583c6a2a41372bb870a7a8923100fc8f2004814e03681ee0cc8c2a03984ea9198aee0c9858e00f801e23d83ba004801e1448126870a4523a181f1039c01207b88f205380da17b82e6078857e1778f4a91980e68d58135078c14e23c81ee00482e603684ea91981e207f45772668a160189031053e87e053846a12388e623d801215e808615d87422918276458826e95282a515dc57623988f200487561fa457723988f215d800217045778a081ee23988f623c8012144848e0c9861a170828e15d8e6216945c30c985c2169461b1d08a4645885c302182760ee441f17b864a1a143c78978dd20e542f72d5a41107fca8a04da1aa03941ef07f88e61e881ee19e88f20d3a46619441ff07b87a22a288e62a741ef13a87a219c867a23c81ee91995425f041ef1e981ee1e886aa19e88e623d88f200483c617082f638b8db610783a61d881fe1749eb90bdc2f67ad9ee679886261bf841f5cf99550bdc61a14e841e0bd46272029ed50f1c70e36d990907bc3c607b88e623c80121898d921eb41ef19e86aa23d88f2004879a07b47a323c879e1e847af36287f1199cd9221344cf23c88e629843c700488f619c83c623c83260a684ea1aa8666170a7f685c86bd0f1c4ce0f183091e8c7a21e9c672053c8f205347a323ca46613a87a223c85ce174867a00482e688e87091e8c8f203646ab1e888f217186aa03643c733d80860f147a323c879f004a4660ce479b202870d0bdc2f645f441f72d841e734479375fa0f214e9f151e3df1a760853a83d478b0b28db65cb90f51e0daea69a853a6a4477717b87e11dccd9233d8dc90bdc2f674b853a7ad451b1469d851d5c576322a171192c93619241d780081d6746466b00485aa0c941f793f8866004a2b221681f63748669117c812117474b122814d1cbe09613942131668211176c5da01144e78d784e5190c71e91f439f0e78e6e04e41e30788011178c4ea42144ef6b784ed08bcbee1fd420b009a3fa27783bd07fc5e207f9e6e14f9fa107fc50a1469eb5029c0a6030400f07f800e) (ReplayFast.packedGroup 6 0x1f82f200e8046012841a04c83223628d8e8ad81164d2850e69c404b01f804a011803a0bc9e0a781850e724407f01f804a011803a0bc80e67829c926a380921479e3e33d83c619340e701f80460bc857a15a861e85980ee050822603940ef0bc9d9101fc046059807e15a80ed01fc04a011803a0bc9e0a5dc9e11012c04a09f80460f18329012c27e01f8812012a3620ea404b011827e01f881200e82f234d87b6012407f011803a0bc807e3a18afa30a97421a5865e2cb8e6a6b3836604c407f00e82f27f1804601f830a0569d92140851e813a16633d838d05ac46685440e7039803a0bc85561479fb61809fba842907a3e6899a105846a1359f2d050c07e00e82f26ee851e718407f01f814205a82f274d803a72f86c27649d2294e8132011416b050816a0bc8182764416700e82f2059416b00e82f20bf816a1f0801223a85b606a416b00e82f21288496059c1aa01141430508045056c03a0bc8291050c2f201f803a04c841a0b281421439f29050c03a0bc9fc501fc72a01f80460a080ed040c49625140ef00e82f20c4a04205f9d1900ec03a01140b3051803d02ac4ce855a15238ca03500fc06a1b9403b204803a36485da00f403b02a814203b8102204803a18c815a0a780b24908db619d8335056c0ee040863205087d28d88421050c2f21f280ee04085d23d085ce20487d200e826e493857a123860219d848a86681fe8de830a1bd8165040c10217a801e13c41031f685ee0bc8e8630a92a20f4843903bc0aa15382f211781e502ac81200fc0260bc803e152826e03b815a18f861e15a8c2e107a43a02a82de068809604083f20a240ab00f854a05680ee0bc856a30b841e1f28562187863e1f48142866816a18b80a9050c2f21228141056e36203bc03e15287d21dc80ee062815a19b830a12382a9056c03e1f480ee1f282f2056a2821d08471062c0ee00f854a1dc863e158818a056816b152826e1f487ca0bc872a8a0816a1d0862e059e0b6827a0c27749d360599c11062c02600f854a15880ee1f682f205680921caa28205a873a9d581a26c68409056c03e15287720bc814103bc03e15287720bc80ee0d881430c4a04d03bc03e15287720bc9d9200f854a16d87d21f282f20bda04e8a0848a050403f01182f200f84de1f482ae09f985e34d80ee1ea82fe90d9c6a7649f2a08983a61b78b9e06290a103bc03e1f482f20ab8d360c89b1a617803a1f092427649f2a6c5852640e8676813403f1f287d20bc985e1ed82ae8a482fa0bf87b200f80466c59b1a1f680260c8a2ae0a5828e40e815a1a48052764a15a71a80eea3c83f2089a5de0a9a6b6577403f0bc80461ec84a600fa04d133c84a8108e2a391a049117ccee19941d70c481d5110c5f698443370bc83367c7443b01182f26a69a9640e8131108c2f21178d21102c15a8ab419f0cf8f55066c19a002819d0cfc2f20cf800213b840a004861e0bc8325102c2f210280723fb440b0bc800213aa8610fecd9e0ff43df3cd8e1d0cfc2f21e740b300ea66e0cf80b25c843c730b83390eac03a0ea43af2f88be60f741ff2a28a3a07f412733281250eac2861a2833e0dd95010dcc3720de952904de57611481350d9ca1e0d94363122861d0d7c5c65db434b027868e0f943370e986a61ada66658d431b0c68e4238d9f150c6defe38a9f010c5c89a8dd42f320485710b6c642612421701682150aac2aa0b685360bc9fe50b6c2da723431358f82f61539d910bdc536153a1650bcde0e1b19fcd0b6dd1e1b19d310b2c44217641272668d120498d510a9c33e01342870a196b90a8c00a5f142930ea9fc5013c4ea52282a63a18f62521948e3048c2a0a4829a01394523a7a00a51d870251e429330a8f62521948e00d82920a89452013c4de013832d0a8cc123a7877a802a9a651d870223642930a88292490921601383b90a9c2ca319a7320a942cb3d89b1a6c594865238c122e682ca09f82f2315947a30b82d90bcd0ca43383fa86e90c25248b0e137891e5148e9e863a32e24a8eca3b080364fa94761d689210b6db1652186a210886ae236a1ae16c8b2a15f86123bb9fc6813804e13fa1010b2d48699ea70a1a888da5248a0230ba3590a9cf621c6a0ca2b092410a7c29a3a1428b4a69c6a84e857685642676ca85166eb41f7830854674d41f30de837603841ef11584266e841e30d8837a59141cb072877e1e1875e5e441cb0b697aa1da977d053df12799843e6e141430508b568b987c1013c04e52441431ec82f21f0413710e84666d941274399072285403704d93864e8939e00d93a605091664c4834a2279382072a25e1db8e9e3198b7a305a8b609fa39e9a0403700d938600493a220280364e180124e88db605381e24e4913240193a24e7a3a637681264e6a2064e3412705080364e188564e8804e04941e3053913240181e1049e34e1d68125078d3a23b7a3ae4e7414f3bf93a100dc0364e08d364c440374e8a71245690fe4e380e24e68c222298f0e0539392))) (q (q (ReplayFast.packedGroup 6 0x6883f5006c01a0fe823e06c807e01c80ee03781a2054842103bcc02004826a2a284ea01f827e03b8e867039fe67af8446167853e99e97f1037c07e0ee8276119401b01f801a00c83ba300801208f81b602e802e00683fa06c807e0ec82227d69fe6037a092165850d08fc25a08f432f0cb88c67a7435f0d785f208fc23e0044373344842689542b31c9829d0a1c372167836e54e41f30ac8559078cc520dd8285038c99a0cd404f078858500dd5020da8525004c0360b781f213a801100dc04e07c85c20eb80e216d8035038c0e20da93d90ebc3ae106804d16fc216a0d812516dc3ae07c85b24f38016013410b042804107cc1f2013454f2c1840507cc5be170854e07c813252f454f15385c216d882a176a43600d8a760eb45db4d18c6516dc4ea539454f1708d3615385b60dd81f200d87ce51c45b734d85b5170c13252e45bf10683ad128c966010441b10680360dd84ea00584a24f3441b90d85b21f38e86106880205f82a516dc4ea51945572ee80410ebc4ea0eb94de155a1820dd87ce00d43af537855653b81f253a42f76de82f61b29be9000c0020eb43730008371072c0020724587000858516cc00234142870008285013c00201343f700083f50f5c0020f545af0008d6916ac0023d745a70009249167c0025e945230008521162c0021a74507000850515dc0026644573000997d15ac0025ae45670009989158c002641455b0009985155c002522454f0009451152c002663453f00097a114dc0025eb452b00097b1149c002568451b00087c1145c0022f1451300098b5143c0025d944ff00096c913dc0021ef44f300088a113bc00266e44e70009911135c0021ed44d31c5a6390a2dd92151a165057c052127815d047c11e010415727b8041045c0023d881560a28fce04542e303c895204940cf5318eee223841e9f3a70e0f040670008f5a019404313a80ce01082e1033c00204c9961010c0ce0da813201099d10b8c13267340cf000996e03382e25b740cf12880cd133c002a3740cf0338d3664a40cf00099ea65b882a67999ea03384d267840cf00099e265b99e613396de816a4368a4992a1f399da20780cd133c00265b82e300599e1010c4ea01096de2e682e25b684ce5a6a906444a1ba1f996d1133c00201084ea5b784cea3796e90b8c04213a82e25b744cf14a96da0b8c37690d94fd010c4ea13382e201099ea134881e20a9eda64a44d329d95c9010c4ce13a82e2010837657542e3816a292207a4360b8992a67680cf03399e90b8e292207a4360b884d201099dd134c76e8a4881e933909209fa36216f42e364b82e264944cf13a84a112ac0023d88065128c00248a433f0cf9f29103c7168af840d106e74653843ef10880ee04943cb03b83c90cfc6e2790430b00098d10a7c0021ec41d75e581d613a978d075c0025df87b220081d6072a4363a18309075c0025df837654940632fb831d004d242000c33e000801206081320fb4003075800200484d2019860209b829e10684ca018441b069841a00488521d5807d069c22e0c7403b00e81a5121c03a1e4447300e97d108bc03a08b446700e85a50b9c03a0b942bb00e82b90b0c03a0b041b300e81b1117c03a88e430700e830510bc03a10b443b00e8485055c03a055443700e8635108c03a1cb441f00e9845106c03a298440b00e90e10fec03a7f543f300e859d0f9c03a8f943d300ea5310f1c03a91b43c300e8ff50eec03a0ee413f00e813d0eac03a73143a700e9e4d0e3c03a837436700e9d390d8c03a74f435700e9c150cdc03a7fc433300e9d4d0cbc03a7b7432b00e9ca50c9c03a7b2432300e9ec5036c03a036431f00e83310c4c03a7fd430b00ea0850bfc03a75042fb00e9ecd0bdc03a70642f300e9cfd0bbc03a6f142eb00e9dd50b2c03a76842af00e9bf10aac03a75442a700ea101075c03a00481d60a7c03a19a41d70cf81d5039c03a039994507dc03a1fc412700e84e5019c03a019411700e92bd018c12600480628a08115018c03a1d2806105adc62854843e7e1406300481f601887d6151816a7184063004829e01885460f0a165049c012105849211a848a04981f60a780621519c6284da1527e1809e15d40637599d8675e9b3e7358cd226680620278fd50a7c0120a785460bb9b3d0a7dc6285982ea15e9e3d049c01233d866600e84367ed9fa67cb829e285809e049906e15d83b61de83e50a7dfba1459d790a4c03a0c983322f991750a2c03a07542830cf8f5106ac4ea06a40f300e80f1089c03a33a84a9085c03a13b41ff17e83f9079cce20e741ab05f803a83e419b01ca3fd05bc16e3e3418b0d08199060c03a0d5417f0cf8f61059c03a232407300e8071056c03a1e0853e1519a61050c03a1af413700e832d04cc03a91940e703981177ef854673c40ef00e831d039c516146407f00e8325012c13695d804a63f9b6d012c4561b44047052821500ec03a0bc804601f81320128cee056404b01280460bc803a01f884e04c404b) (ReplayFast.packedGroup 6 0xc08086361855e6ca9b6e052806a0588fa68989c0e33ba592700a3860128d2e072408770280866ff812a38b8e367019c02157810504ac0866ff9c0a38f9bc1021dc0a0219bc26ca814a04a8591021c4ca09480866ca812b403a27e001410704182ae6db850a132812a6ca80da0528cde05890ea3e7a44e6e4412b1328125041db6e01a9b2903bcd1a36780d20799c0d015dbc26ca80ee70180f208580563929bfd015ccea0ab852e34681da6d282060519c1207f9bf622a85a204a8056041a27e6fe9022065902610583d904ac20609a80060f6a27e105902240940ef6f082ae6ca852e3468d8603b81ea6d28a6a0b581823869bae0498a26183814a6fe86ce04a41eb03b8d863379bc20ab9b2a14b8d1a081800689f9022060826a0c483da386a2ce105858270490263cd88aa6fd4183337a5ad015c2ae14b80c23db9bfa015a32103bdbc20ab9b2a14b9bfe08e80066f09b2a6ff823a0609c1236180ee3378d1a3e7a28604a81cb703839e034412b6f082ae14b979e1549bae6e290dd03bc60e0ff40c301b8f6d021db4a6eb8faa702407b0d3812a13a807a89782ce0b482728a4806603081de04c806211981ca02280860f0a47a05f8c8a2dd8b5a03ba80e16f834a12982b904bc17e0f1412b89782d20f9407b89782ce09ca292019807a0d381ea00783b901ec06604c84ea0d5812e04aa25e0b3a29201e84ea019817e600412b04a8126021a25e09ca2920ee412b89782ce0b482728a480660d3815203081ca07a80860b685ce00684d612c407b01e812a12384b60ce82e504bcaa204b40b702d83e90f5c54e01441fb359823d043dc5a3909c4d03bc0ee2ab81fa04343cb17983a10eccc221558c610ebcc8a320840d0ddc36e019430f02082bd0a7c1f2047830d010c0429d3829d0d7c4a229e41fb07e879504ac1fa04a435707e8ae507ac1fa07a434b07e8589097c1fa1414013097801109ac26a00442630988011048c122004411f04780110d1c4fa00443132af80110c2caca00442530948011093c24e00442570958011044c1120044303138801103fc0fe004424b0928011019c06600441d70758355037cc4a03740d303482ad0b8c43e0d24267147898d063c26606342db171835d011c50201142bf25f894d010c9f601042b327980410a7c9ea01042932ad80410a3c9ca010428b273804109acad201042632b18041096c9b6010420b26b8041048c12201041e324f8041070c94201041bf271804106dc9d6010414f00983b1043c10e71240d7053844e11580d506cc02a0d1411b0468011069e23e04d400f00381830988011059c71ea4d415f27b8042057816606d9bd1059c9922679bcd057c9ee010a01e6f58996804415b28990b5043e146266a125039dc62266a135024c09205640cf72c9c6e0f89c95019c0ce4f784ea039831e30a81c20198e86387819e16ba169039c31e30a807e0698062102834e20783460b4a3fa9c584ea067806601f827e0c78c2a302845e697813207e8182057828e01e808a2a2823e196829e10084f625f810e14f825a14d40670c78c2a13a845e04c80669f481c29f38b760b482be2a1819e03992aa40aa5ae05981b206080da13887de3a384f60f541b301981c20c78c2a01f81a70218209059c132006823e059849616f40e717e8dfe52782e1019c06693c81be13a813206781a613e85ca0ce80e5069c4ea04ca5f2006406701981b209a8d3613a819e0788165019c4ea01f81320678066a0481a6150857a0a284a9069c07e0c78c2a0e4830266d81a5019c13213a819e06084e2387807e0188d36102830201984f60c2a0c620098e50a3e716640815d06cc31e30a84ea01f80621179a5e04c81fa0a3804206781b209582520d1a7168b2a3fa1028292060815e138808a0a7c4f6010a5124f2810e0c29dd27049ec22e9a09d060c33a0604293021a3fe057a512124852106cc07e0a3804200681220a4808613a819e05981b250783020c78c2a66d8e1e0698fce02a42930069a5e04c821616fa82e59e8d36104428f13a8132986425b010a4b2498909a86e90064328c5613ba40213942230cf82a507ccbc201041e30a7811a13541d76cc854670d41cb01f807a0ee40fb31280f906de00e266a01d063c4ea12a4117289a7c601f40ef27c804100dc0ee078803503eceee1b640e30bb80e20c440df1dd8435006c3ee01f801a01e84ea06c845e05f8116037828e0a680a63a1a3da00480fa05740df03783f601c8d1d050c21633b85bd03bc1f257840df00680bf11c8519006c01a037823e01f828e0a583ee03080be0c78be20a482da0ac8465037c51a006c3ee006831e1f78c2a3a180de0f28141037c31e30b8c2a00683ee1f7823e13a807e09f81b203780ee1078882063842a5f081d62e7836a553964103bc19e05940df3a1815209f80de10a80ba06381a222083f6067a0c9037c81e14d859e14f97f25538c72075888214a401b006823e03780ba07290960fd40df08f83ee054801a06c807e)) (q (ReplayFast.packedGroup 6 0x7f2400f393805e390800e034a015003c00e0178e420e6854200485d2367801e2ab82360d282420879d5e7619b3a7208082042825a06d81520fa802a022a25e0f28055007c05e00385420048e420079d5e7bc8cce00b824a11e9de27dd8146109803d00bce422a28d3a05c9c35007c00e0c0805e1508012390801e72d802e6ce89ba025809e1109cd100bc00e150805e00485d22a28082092831e1178c2a22f81de0d780c5007c00e0c0805e1508012174980e39081aa00781460168cce0f3803e352842611486ca023847a09681b60479a9e7d5802e7d1408f11481ee70184d26fb405b01f800e1508e422569f19007c00e1508e4200780727c7401f003830201785420048e4206a8cce1b8801e092860a07b803e01f800a25689ba717401f765895a77d401338d8e422a2a12e0c681aa1b89e36256a15d003c00e38d8e420798e4238d805e003801e004857e121826e84b401f007858e121808e84b4013003805e38d8e4234e80121219df284b9d7e0648d0215b846a122810e04c9f8282e838601685ba0b8a1121be87de81940130038e4206a80920178a8a34e85d2367852217780de0049d5e14e9ef212381d605cc99e05540131488a8a004812230a81cd003c05e3938e422a28432805857e0859d0e340808e15b800e08d8132048405f3938e422a2805e05c81e210c857e76f81d274341e305c805e38d8e4207881e709782361749d7d078cd3a2478a8a264815605c805e38d8e42092812214885d277c81d275f41730178a8a2648cca390817276183b205f405f2648cca3938e36071853205c805e744417308d806e05c405f0718fce364853234e891e2a289920558e4e06981ba12b92aa4cd84a201784ce05fa44a7d09e9e1098c25059ccf2069414f05385b2059413304c8459077c1320af41cf04c830d050c132050403704c8035072c13225441c704c8339070c13216941bf04ca2a906ec132a0b41b304ca80d06bc13296b41a704c8dc1068c13215d419f04c95e1066c132684419704c8571063c132686418704c81b9060c1325bd417704c95e5059c132561416304c8565056c132158414f04c993904ec132156413704c854904bc132149411704c95e9041c13254040fb04c8511035c1325bf40cb20281a9010c13212881f20a7811e0a5804102dc132685408b0f583e9021c2c27ab407313a817d017c5560ac404b0129dc60809d19012c2320869c8900cc99a6cf402f05984d5000c4ea000402b0e580b5000c072041802a000829201240030008356288831d00acc8a0c78106000802e01a8032085834a07080da082828a2f98bee01f802a017846609d842e032a171017c06a00c80da3a187de017402b04181e200083563118e8600a802e0a3828a06f806a05483ea02e893212f8642017c06a04b404f1c4a17100ac00200a81320d5402b0418292012810632481c200a8b662c181b100ac17e04181c233e828a00c802e000828e08281be01a802a01383524aa404f01a810606f828a082828e000802e00c817e33e81c200a8c9254c83bd00acc923228a6a00a81ce02a84060d2804e088a1720f1404f01784be1cf8736013405f1c78726013c07a09e404b2cc807d00cc072045402f12b806a00b805e04985e601a80320008086041828a083402f01a802e000808a12d80d6012804d035c106082806a00c800202283562a18bea00b84b604d80d606980f904dc1361888106000808a00b84b60a38cf233e9baa067889e0134137041808a017828e175813633c817e843a11a38aa11504dc106082806a00c800202283562a1802e12d80d690d8285035cbea2cc8135022c06a049405f20781f62ff83d20fc806a00ca83e036402f00b807d012c5ce07780320d5402f00b8416041828e0a2806a05f851a071403328980d900bc08a0a6815a00b8416000806a00c830603685c60d240330a6802e10581060a3828a01aa23e2cc817e07183ae0f1402f041828e0a2806a05f80d5000c106098826a0a281be01a806601f808a88f804a000830207e8125000c01a0d1800200ba4220fd817e832402f01f840200b803205383b9000c0020c7404b041807e0a3820a0a2806a04a8302094817e04e80da05d81620fda0c20129ec20179f5d05dc39a9d5849e0684163041828e01a828a04a8302146413b01f808a33c88be0c7412b12e8019041c07e022831e2888c2a0af40fb9cc8285034c06a085408729a835501ac13206640570618281012c04a0159bc1012c06a0129bae0ab854203487de6fd80866ff82520d39b4a0d088ae03bc13215a40870129bae01a8532701854238b8e4270280ee700405738c8e467028056700406b6ca804a6eb82ae14e85466db8fce701404b132818e01a84ca0128086049839269580f23618cf6019810634b813a04f817607d86b2181873213c800e03ea5ad041c04a0218056130801901ac4ca012808601581260e48cfe01a84c234b80f2361839e04f406b006804b012830213280da01f81ae703404b) (ReplayFast.packedGroup 6 0x800616ca436061819a0058182002a05a053400b8a4881e16c80061db90921f3818d000c0060de8c5205f8006019801200086ee002800d004c006041801605d400f00e8005002c8c20a9400701f8006002812d001c27e001815a16ca43604e81865538161001c006002812e16ca4360b1813a061807e09f80f62a28aa62a68042065400b13a800601982de00d400713a813a2ac8c12058817e2e692c643190ca43390063ae90c290c8efa05684de070400301c800200181c603240070008012001a16606c853201f801e0c74007000801285980060088012049800e002a159003c012008a04e003801a393a14d006dd7a08da145003c012008a04e003823275e400f0018126004a04e06e8e3a0069d8e00381da722401b00482328134007008801285680120088002009800633d8fce07281ae0408d768138e3a7639fc2719814a0118f9e8a184d9001c02601a800603984960064007764806a84d806e009a04e00a8416125846e71a9f8608a8682001402b76480f202aa04e19580be05a9f8671a809e08a816e03a4027157a165000c0220048db636ca15a3908e46853a04e00080261228542764a13a01b9fc6099814a160847e0d2899a0959c69008c226008802736a8012036807e01883c619087de01e8f3e0a98db6200a11e12b80ee03e88460684023004a1660a981ba06c81be3378d92362802604f81f61c4a1721ae833e008849a3da401f0f4804e08b401301f8e862c7831d003c17a00281c614c8049002c1c6003800a38e8012333844a00780b212b802e00f9d72763800275983823f68fde0ed901a0f8802a7359d5a274890e34b8882098a44a00c403f007801200281c63f385320508052015800200f405700381c614c8fce00280120078142333844a02c9d6d014c1c6333844a02c8e3a762403f07185323f3814200b84ae0048cce002844a00780b2364803e75883823f68fde0ed901a0f8802a0169cc900fc1c614c8fce050802e0048cce002844a00780b22438f367588cce11280b20e08fde406802a755402f0718012333800a112801e02c8e3a00383320bf82aa00083620e08fda0ed8fb20f883aa274890e2928f360d985a2062402b22a85a2198401f00a81c614c801e004801a04480fe0938fce0e6849e014802e05082e900bc1421b886ca7668276772402b071853208f81c614c8d3a00681c63f3853212e82da02e84c605481ba10487220df8465007cd9234e802a00781c614c8fce003802e05089c20bd402f364816500ac1c63f38532003802e044802a02980120718fce14c800e00f81420e3403f0718fce14c86e21b28142818827678b402b0509de9004c01200a812200bc1c614c801900acd9200481660028e3a0718fce003802a7c09cae7bb802e796805600f9dad015c00e3f3802a00280123529f0a38e9f0200b9e5a36481667bb81c672b806e0be85fe23180561659ee2016c3a2069402f3f381c614c814202b8442120808500ac00a38e81c63f3853200a81427c8402b004824e3528d92059800a3f381c600a802e0c99e5676a88c616690160f8402f352802a00b80120938d42002805a20788ba0d0834e13f405b00b800a0718fce14c805a231832e0c8832a0e985fa0f78a4a084405b00b8012093800a0718fce34e805a72595ee033405b00b800a3f381c60308fa689f8ffa40883e24099e66794858201683dd00bcfce0718012093800a76d82ca71b9d9e231806e015859600b9da6016c30a16a4057198901e4068ffa3e88b16980402b00481c614c801a03f811a0938d42274890e17d830a0c58515004c00a38e81c63f3853234e801200a8002091823e610812900ac0123f38d920039b7a26681667bb40133648d3a004801f0598155004c00a0718fce14c8d3a000826200780122749b8e00a9b426dd9b226d9803f01b960e3db402b34e898a00a9db671b9d9e00b82b676a402f16085960f79da500ad3023e28f8e0ed8fa23db80cd004ce3a7bd9b8276c9cba01b84620e2400b0718fce14c800e34e800a7a380027a280126da899a098823e007c1c63f3853201540130718532006811a01984ea00d400b071800a14c800e74280126c9824e71c800274180760bc801a007848273080a20dc85ba74087de1b29cf5007c2f21b59cf9004c1c614c800a0039d0a0009d06266845609897c6027809a730802e71c400b0718d9214c8d3a007800a059815d002c01e3338fce071853234e800200a800a3338d3a0f3803e43ba5ee1b886ca6d79bbe6f7827611d400b07185320078002051805a0028011016cfce071853234e84161158d4a43b9b4609885f298d8d36359400b051800a34e81c614c8fce007805a26681426f7405b0718fce14c82625f19b46015c01a12e802f0198d6500ac43a0bb80e20cd82a200f401f0718fce14c814233381c614c801e051803e1058d4a114811e1469fe5007c00e071853277081c614c824e80a400f393805e00381c614c8d923f381667a280130cd86ca806a53a))))) (ReplayFast.packedGroup 2 0x8136000800a001837a02d40070198005002c006000806616c836e045400700080d600180020d680b600085b20454007000836a035400300082de13a80360018376000c00200284ea067400b))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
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
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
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
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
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
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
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
  have Z1870:=zu 35 1 [34,39,3] (by decide)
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
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3470:=zb 15 1 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  intro h16 h26 h38 h56 h58 h64 h70 h78 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29548 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 0 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.1.2.1⟩,⟨Z983,(zp true [7,19,62] [] 0 0 (by decide)),Z983,Z983⟩,⟨(R u26 Z1532 26),(R (zp true [21,22,37] [] 0 0 (by decide)) u38 38),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk109.1.2.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z175,(m.conC 9 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z175⟩,⟨Z1098,(R (zp true [11,14,37] [] 0 0 (by decide)) u38 38),Z1098,Z1098⟩,⟨(R Z1675 u80 80),(zp true [26,31,35] [] 0 0 (by decide)),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1191,(zp true [11,41,47] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨bk109.1.1.2.1.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u38 38),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2830,(R (zp false [9,17,57] [] 0 0 (by decide)) u58 58),Z2830,Z2830⟩⟩,⟨⟨Z606,(R (zp true [35,37] [32] 0 1 (by decide)) u38 38),Z606,Z606⟩,⟨Z1371,(R (zp true [14,37,62] [] 0 0 (by decide)) u38 38),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [51,57] [40] 1 0 (by decide)) u58 58),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R Z3181 u58 58) u64 64),(zp false [17,39,54] [] 0 0 (by decide)),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 0 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.1⟩,⟨Z1000,(zp true [7,22,47] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1591,(zp true [21,31,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,39,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z194,(zb 61 3 (by decide)),(R (zp false [39,51,57] [] 0 0 (by decide)) u58 58),Z194⟩,⟨Z1114,(zp true [11,19,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1773,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1773,Z1773⟩,⟨(R u56 Z2645 56),(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [19,37] [32] 0 1 (by decide)) u38 38),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1211 56),(zp true [14,19,41] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z1994 u70 70),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2852 56),(R (R (zp false [9,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [38,62] [16] 1 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1407,(zp true [19,21,35] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,6,17] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3261,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 2 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1023,(zp true [7,31,41] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨(R u93 Z1611 93),(R (zp true [21,37,62] [] 0 0 (by decide)) u38 38),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z309,(zp true [7,26] [32] 0 0 (by decide)),Z309,Z309⟩,⟨Z1148,(zp true [11,26,31] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1838,(R (zp true [31,37,41] [] 0 0 (by decide)) u38 38),Z1838,Z1838⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u58 58) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z463,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z463,Z463⟩,⟨Z1239,(zp true [14,22,31] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2047,(zp false [9,33] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [17,23,27] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,11,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u26 Z1425 26),(zp true [19,26,35] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2242,(zp false [3,17,54] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3337,(zp false [18,53,54] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 4 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.1⟩,⟨Z1040,(zp true [7,38,41] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨(R u16 Z1637 16),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2522,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩⟩,⟨⟨Z335,(zp true [11,31] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1168,(zp true [11,35,38] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1873,(R (zp true [35,37,38] [] 0 0 (by decide)) u38 38),Z1873,Z1873⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [6,23,57] [] 0 0 (by decide)) u58 58),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,47] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1309 26),(zp true [14,31,41] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2080,(zp false [24,33] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨(R (R Z3073 u58 58) u64 64),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [7,14,37] [] 0 0 (by decide)) u38 38),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [19,37,47] [] 0 0 (by decide)) u38 38),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3433,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 20 5 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z988,(zp true [7,21,35] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u93 (R u78 Z1548 78) 93),(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨Z179,(zb 59 1 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z179⟩,⟨Z1102,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1102,Z1102⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,31,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z359,(zp true [14,38] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1195,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1195,Z1195⟩,⟨Z1939,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u38 38) u124 124),Z1939,Z1939⟩,⟨(R Z2834 u120 120),(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [37,41] [32] 0 1 (by decide)) u38 38),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1387,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1387,Z1387⟩,⟨(R Z2178 u58 58),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R Z3232 u64 64),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 30 2 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u58 58),(R u65 Z34 65)⟩,⟨Z1004,(zp true [7,26,31] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R u93 Z1599 93),(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2435,(R (zp false [3,51,57] [] 0 0 (by decide)) u58 58),Z2435,Z2435⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.2.2⟩,⟨Z1125,(zp true [11,21,35] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1780,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,⟨Z2652,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),Z2652,Z2652⟩⟩,⟨⟨Z389,(zp true [21,22] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R u56 Z1217 56),(zp true [14,19,62] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2018,(zp false [3,24] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R (R u56 Z2861 56) u64 64),(zp false [17,18,30] [] 0 0 (by decide)),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z776 u77 77),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1411,(zp true [19,21,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(zp false [18,27,51] [] 0 0 (by decide)),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 38 3 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u58 58),(R Z87 u70 70)⟩,⟨Z1028,(zp true [7,31,62] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1615,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1615,Z1615⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z322,(R (zp true [7,37] [32] 0 1 (by decide)) u38 38),Z322,Z322⟩,⟨Z1152,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1152,Z1152⟩,⟨Z1849,(R (zp true [31,37,62] [] 0 0 (by decide)) u38 38),Z1849,Z1849⟩,⟨bk113.2.2.1.1.1,(R (R (R (zp false [5,57,63] [] 0 0 (by decide)) u58 58) u64 64) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z492 78),(zp true [22,26] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1249 u120 120),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2055 56),(zp false [17,53] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [17,23,51] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,11,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u26 Z1429 26),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk43.2.1.2.1.1,(zp false [3,18,27] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3353,(zp false [20,23,29] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z158,(zb 47 3 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),Z158⟩,⟨(R Z1064 u29 29),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1652,(zp true [22,35,47] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z342,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z342,Z342⟩,⟨Z1178,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1178,Z1178⟩,⟨Z1877,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1877,Z1877⟩,⟨(R Z2785 u126 126),(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [31,37] [16] 1 0 (by decide)) u38 38),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1315 26),(R (zp true [14,35,37] [] 0 0 (by decide)) u38 38),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2088,(zp false [27,33] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨(R Z3077 u64 64),(zp false [17,29,51] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z941,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z941,Z941⟩,⟨(R u93 Z1497 93),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk45.2.1.1.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3470,(zp false [23,27,29] [] 0 0 (by decide)),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 4 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z992,(zp true [7,21,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1577,(R (zp true [21,26,37] [] 0 0 (by decide)) u38 38),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z186,(zb 59 4 (by decide)),(R (zp false [33,39,57] [] 0 0 (by decide)) u58 58),Z186⟩,⟨Z1106,(zp true [11,19,22] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1745,(R (zp true [26,35,37] [] 0 0 (by decide)) u38 38),Z1745,Z1745⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z363,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z363,Z363⟩,⟨Z1200,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1200,Z1200⟩,⟨Z1980,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u38 38) u124 124),Z1980,Z1980⟩,⟨(R Z2838 u120 120),(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [37,59] [32] 0 1 (by decide)) u38 38) u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1391,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1391,Z1391⟩,⟨Z2201,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2201,Z2201⟩,⟨Z3238,(R (zp false [17,54,57] [] 0 0 (by decide)) u58 58),Z3238,Z3238⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 2 (by decide)),(R (zp false [24,39,57] [] 0 0 (by decide)) u58 58),bk1.1.2.1.2.1.1⟩,⟨Z1008,(zp true [7,26,41] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1603,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1603,Z1603⟩,⟨(R Z2483 u80 80),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z268 u14 14),(zb 62 5 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R Z268 u14 14)⟩,⟨Z1134,(zp true [11,21,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u38 38),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (zp false [5,33,57] [] 0 0 (by decide)) u58 58) u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z402 u70 70),(R (zp true [21,37] [16] 1 0 (by decide)) u38 38),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1222,(zp true [14,21,35] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2028,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z2028,Z2028⟩,⟨Z2893,(zp false [17,18,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z785 16),(zp true [47,62] [16] 1 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u26 Z1415 26),(zp true [19,22,26] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(zp false [18,29,51] [] 0 0 (by decide)),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 2 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1032,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z1032,Z1032⟩,⟨Z1623,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1623,Z1623⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z326,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),Z326,Z326⟩,⟨Z1156,(R (zp true [11,31,37] [] 0 0 (by decide)) u38 38),Z1156,Z1156⟩,⟨Z1858,(zp true [31,38,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [22,37] [32] 0 1 (by decide)) u38 38),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1253 u120 120),(zp true [14,26,38] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2059 56),(R (zp false [20,57] [40] 1 0 (by decide)) u58 58),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z883,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z883,Z883⟩,⟨Z1444,(zp true [19,31,41] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3373,(zp false [20,27,53] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z162,(zb 48 4 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z162⟩,⟨(R u93 Z1070 93),(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1658,(zp true [22,38,47] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z347,(zp true [11,62] [16] 1 0 (by decide)),Z347,Z347⟩,⟨Z1182,(R (zp true [11,37,47] [] 0 0 (by decide)) u38 38),Z1182,Z1182⟩,⟨Z1882,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨(R u56 Z2795 56),(zp false [6,33,53] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z570 16),(zp true [31,47] [16] 1 0 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u26 Z1324 26),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2098 u120 120),(R (zp false [27,57] [40] 1 0 (by decide)) u58 58),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk45.2.2.2.1.2.2,(zp false [17,30,39] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z959,(zp true [7,19,22] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u93 Z1507 93),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3491,(zp false [23,27,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 25 0 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u58 58),bk65.1.1.2.1.2.2⟩,⟨Z996,(zp true [7,22,26] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1581,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,33,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z190,(zb 61 0 (by decide)),(R (zp false [33,53,57] [] 0 0 (by decide)) u58 58),Z190⟩,⟨Z1110,(R (zp true [11,19,37] [] 0 0 (by decide)) u38 38),Z1110,Z1110⟩,⟨Z1755,(R (zp true [26,37,38] [] 0 0 (by decide)) u38 38),Z1755,Z1755⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z367 16),(zp true [14,62] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1206,(zp true [14,19,26] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1990,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1990,Z1990⟩,⟨(R u56 Z2844 56),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(zp true [38,41] [32] 0 1 (by decide)),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨Z1397,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1397,Z1397⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3244,(zp false [18,23,27] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 1 (by decide)),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.2⟩,⟨Z1019,(zp true [7,26,62] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1607,(R (zp true [21,37,41] [] 0 0 (by decide)) u38 38),Z1607,Z1607⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(zp true [7,14] [32] 0 1 (by decide)),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1144 u70 70),(zp true [11,22,31] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [21,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1232,(zp true [14,21,47] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2041,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),Z2041,Z2041⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z795 16),(zp true [7,11,14] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1421,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1421,Z1421⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3322,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 0 (by decide)),(R (zp false [27,51,57] [] 0 0 (by decide)) u58 58),bk65.2.1.2.1.2.1⟩,⟨Z1036,(R (zp true [7,37,47] [] 0 0 (by decide)) u38 38),Z1036,Z1036⟩,⟨Z1630,(zp true [22,26,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z331,(zp true [11,21] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1163,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1163,Z1163⟩,⟨Z1866,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1866,Z1866⟩,⟨(R u56 Z2745 56),(zp false [6,17,54] [] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1293 93),(zp true [14,26,62] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2069 56),(R (zp false [23,57] [40] 1 0 (by decide)) u58 58),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,27,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z921,(zp true [7,14,22] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [19,31,62] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3382,(R (zp false [20,30,57] [] 0 0 (by decide)) u58 58),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z166,(zb 55 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z166⟩,⟨Z1091,(zp true [11,14,19] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1666,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1666,Z1666⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z351,(zp true [14,21] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1186,(zp true [11,38,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1887,(R (zp true [37,38,47] [] 0 0 (by decide)) u38 38),Z1887,Z1887⟩,⟨Z2813,(zp false [6,53,54] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨Z589,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z589,Z589⟩,⟨Z1360,(R (zp true [14,37,41] [] 0 0 (by decide)) u38 38),Z1360,Z1360⟩,⟨Z2102,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z2102,Z2102⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [17,33,53] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z968,(R (zp true [7,19,37] [] 0 0 (by decide)) u38 38),Z968,Z968⟩,⟨(R u93 (R Z1516 u77 77) 93),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨bk109.2.1.1.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3500,(zp false [23,29,33] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 1 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u58 58),bk1.1.1.1.2.1⟩,⟨Z984,(zp true [7,21,22] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1534,(zp true [21,22,38] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u109 (R Z2328 u77 77) 109),(zp false [3,27,53] [] 0 0 (by decide)),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨Z176,(zb 55 4 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z176⟩,⟨Z1099,(zp true [11,14,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R Z1676 u80 80),(R (zp true [26,31,37] [] 0 0 (by decide)) u38 38),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2574,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2574,Z2574⟩⟩,⟨⟨Z356,(zp true [14,31] [16] 1 0 (by decide)),Z356,Z356⟩,⟨Z1192,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1192,Z1192⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [37,41,59] [] 0 0 (by decide)) u38 38) u124 124),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2831,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2831,Z2831⟩⟩,⟨⟨Z607,(zp true [35,47] [32] 0 1 (by decide)),Z607,Z607⟩,⟨Z1383,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [51,63] [40] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3182 u64 64),(R (zp false [17,39,57] [] 0 0 (by decide)) u58 58),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 1 (by decide)),(R (zp false [23,54,57] [] 0 0 (by decide)) u58 58),bk65.1.1.2.2.1.2⟩,⟨Z1001,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z1001,Z1001⟩,⟨Z1592,(zp true [21,31,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 61 4 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.2.1.2⟩,⟨Z1115,(zp true [11,21,22] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1775,(R (zp true [26,37,62] [] 0 0 (by decide)) u38 38),Z1775,Z1775⟩,⟨(R u56 Z2646 56),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z372,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),Z372,Z372⟩,⟨Z1212,(zp true [14,19,47] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨(R Z1995 u70 70),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2853 56),(zp false [17,18,23] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(zp true [38,62] [32] 0 1 (by decide)),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1408,(R (zp true [19,21,37] [] 0 0 (by decide)) u38 38),Z1408,Z1408⟩,⟨(R u43 Z2225 43),(zp false [3,6,23] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3263,(zp false [18,24,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 35 3 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u58 58),bk65.1.2.2.1.2.2⟩,⟨Z1024,(zp true [7,31,47] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨(R u93 Z1612 93),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [5,6,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z310,(zp true [7,31] [16] 1 0 (by decide)),Z310,Z310⟩,⟨Z1149,(R (zp true [11,26,37] [] 0 0 (by decide)) u38 38),Z1149,Z1149⟩,⟨Z1840,(R (zp true [31,37,47] [] 0 0 (by decide)) u38 38),Z1840,Z1840⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u26 Z469 26),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1241,(R (zp true [14,22,37] [] 0 0 (by decide)) u38 38),Z1241,Z1241⟩,⟨Z2048,(zp false [9,51] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [17,23,29] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,11,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u26 Z1426 26),(R (zp true [19,26,37] [] 0 0 (by decide)) u38 38),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3339,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 0 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.2⟩,⟨Z1041,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z1041,Z1041⟩,⟨(R u16 Z1639 16),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z336,(R (zp true [11,37] [32] 0 1 (by decide)) u38 38),Z336,Z336⟩,⟨Z1175,(zp true [11,35,41] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1874,(R (zp true [35,37,41] [] 0 0 (by decide)) u38 38),Z1874,Z1874⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [26,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1310 26),(zp true [14,31,47] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2082,(zp false [24,51] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨(R (R Z3074 u58 58) u64 64),(zp false [17,29,30] [] 0 0 (by decide)),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z932,(zp true [7,14,38] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u93 Z1493 93),(R (R (zp true [19,37,59] [] 0 0 (by decide)) u38 38) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3436,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 23 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z989,(R (zp true [7,21,37] [] 0 0 (by decide)) u38 38),Z989,Z989⟩,⟨(R u93 (R u78 Z1553 78) 93),(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z183,(zb 59 2 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z183⟩,⟨Z1103,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1103,Z1103⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u58 58) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z360,(zp true [14,41] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1196,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1196,Z1196⟩,⟨Z1970,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u38 38) u126 126),Z1970,Z1970⟩,⟨(R Z2835 u120 120),(R (zp false [9,24,57] [] 0 0 (by decide)) u58 58),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z615,(R (zp true [37,47] [32] 0 1 (by decide)) u38 38),Z615,Z615⟩,⟨Z1388,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1388,Z1388⟩,⟨(R Z2179 u58 58),(R (R (zp false [57,63] [40] 1 0 (by decide)) u58 58) u64 64),(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨(R Z3234 u64 64),(zp false [17,53,54] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 5 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),Z35⟩,⟨Z1005,(zp true [7,26,35] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u93 Z1600 93),(zp true [21,31,62] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R Z2456 u64 64),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 2 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.1.1⟩,⟨Z1126,(R (zp true [11,21,37] [] 0 0 (by decide)) u38 38),Z1126,Z1126⟩,⟨Z1781,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨Z2664,(R (R (zp false [5,30,57] [] 0 0 (by decide)) u58 58) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z398,(zp true [21,26] [16] 1 0 (by decide)),Z398,Z398⟩,⟨(R u56 Z1219 56),(zp true [14,21,22] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2020,(zp false [3,27] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R (R u56 Z2864 56) u64 64),(zp false [17,18,33] [] 0 0 (by decide)),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1412,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨bk107.2.1.1.1.1,(zp false [3,6,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [18,27,53] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z88,(zb 38 4 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),Z88⟩,⟨Z1029,(R (zp true [7,35,37] [] 0 0 (by decide)) u38 38),Z1029,Z1029⟩,⟨Z1616,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1616,Z1616⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z323,(zp true [7,38] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1153,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1153,Z1153⟩,⟨Z1850,(zp true [31,38,41] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.2.1.1,(zp false [6,9,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z496 78),(zp true [22,26] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1250 u120 120),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2056,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z2056,Z2056⟩,⟨Z2999,(zp false [17,23,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,11,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1430,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1430,Z1430⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3357,(zp false [20,23,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,(zb 47 4 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z159⟩,⟨Z1065,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨Z1653,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),Z1653,Z1653⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z344,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z344,Z344⟩,⟨Z1179,(zp true [11,35,62] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1878,(R (zp true [35,37,62] [] 0 0 (by decide)) u38 38),Z1878,Z1878⟩,⟨(R (R Z2786 u120 120) u126 126),(R (zp false [6,29,57] [] 0 0 (by decide)) u58 58),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u38 38),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1318 26),(zp true [14,35,38] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2090,(zp false [27,51] [40] 1 0 (by decide)),Z2090,Z2090⟩,⟨(R (R Z3078 u58 58) u64 64),(zp false [17,29,53] [] 0 0 (by decide)),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z953,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z953,Z953⟩,⟨(R u93 Z1499 93),(zp true [19,41,47] [] 0 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk45.1.2.2.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3471,(zp false [23,27,30] [] 0 0 (by decide)),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 24 1 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z993,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z993,Z993⟩,⟨Z1578,(zp true [21,26,38] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.1.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z187,(zb 59 5 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z187⟩,⟨Z1107,(zp true [11,19,26] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1746,(zp true [26,35,41] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1201,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z1981,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u38 38) u126 126),Z1981,Z1981⟩,⟨Z2839,(R (zp false [9,29,57] [] 0 0 (by decide)) u58 58),Z2839,Z2839⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R (zp true [37,61] [32] 0 1 (by decide)) u38 38) u126 126),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1393,(zp true [14,47,62] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2202,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨Z3239,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 31 5 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1009,(zp true [7,26,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1604,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1604,Z1604⟩,⟨(R Z2484 u80 80),(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(zp true [7,11] [16] 1 0 (by decide)),(R (R (zp false [53,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R (R Z269 u14 14) u38 38)⟩,⟨Z1136,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1136,Z1136⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,35,38] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2677 u120 120),(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (zp true [21,37] [32] 0 1 (by decide)) u38 38),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1228,(R (zp true [14,21,37] [] 0 0 (by decide)) u38 38),Z1228,Z1228⟩,⟨Z2029,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z2029,Z2029⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z786 16),(zp true [47,62] [32] 0 1 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u26 Z1416 26),(zp true [19,22,31] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3317,(zp false [18,29,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 3 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1033,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z1033,Z1033⟩,⟨Z1625,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1625,Z1625⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z328,(zp true [7,62] [16] 1 0 (by decide)),Z328,Z328⟩,⟨Z1159,(zp true [11,31,38] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1862,(zp true [31,41,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,17,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z509 u90 90),(zp true [22,38] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1254,(zp true [14,26,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u56 Z2066 56),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u26 Z894 26),(zp true [7,11,62] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1445,(zp true [19,31,47] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3375,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z163,(zb 51 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z163⟩,⟨(R u93 Z1076 93),(zp true [7,47,62] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1660,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1660,Z1660⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z348,(zp true [11,62] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1183,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u38 38) u124 124),Z1183,Z1183⟩,⟨Z1884,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z1884,Z1884⟩,⟨(R u56 Z2796 56),(zp false [6,39,51] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [31,47] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R u26 Z1329 26) u58 58),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R Z2099 u120 120),(R (zp false [27,57] [46] 0 0 (by decide)) u58 58),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z960,(zp true [7,19,26] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u93 Z1510 93),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,24,27] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3495,(R (zp false [23,27,57] [] 0 0 (by decide)) u58 58),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 25 1 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.2.2⟩,⟨Z997,(zp true [7,22,31] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1582,(zp true [21,26,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,33,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z191,(zb 61 1 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z191⟩,⟨Z1111,(zp true [11,19,41] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R Z1756 u38 38),(R (zp true [26,37,41] [] 0 0 (by decide)) u38 38),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z368 16),(zp true [19,21] [16] 1 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1207,(zp true [14,19,31] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨(R Z1991 u70 70),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2846 56),(zp false [9,53,54] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(zp true [38,47] [32] 0 1 (by decide)),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1401,(zp true [19,21,22] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3246,(zp false [18,23,30] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 2 (by decide)),(R (R (zp false [24,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk1.1.2.1.1.2.1⟩,⟨Z1020,(zp true [7,31,35] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1608,(R (zp true [21,37,47] [] 0 0 (by decide)) u38 38),Z1608,Z1608⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),(zp true [7,22] [16] 1 0 (by decide)),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨(R Z1145 u70 70),(zp true [11,22,35] [] 0 0 (by decide)),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨bk107.1.2.1.1.1,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2681,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,47] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1233,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1233,Z1233⟩,⟨Z2043,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),Z2043,Z2043⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z796 16),(zp true [7,11,19] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1422,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3324,(zp false [18,33,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 1 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.1.1⟩,⟨Z1037,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u38 38) u124 124),Z1037,Z1037⟩,⟨(R u16 Z1631 16),(R (zp true [22,31,37] [] 0 0 (by decide)) u38 38),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z332,(zp true [11,21] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1164,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1164,Z1164⟩,⟨Z1867,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1867,Z1867⟩,⟨(R u56 Z2749 56),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [22,62] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1299 93),(zp true [14,31,35] [] 0 0 (by decide)),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2076,(R (zp false [23,57] [46] 0 0 (by decide)) u58 58),Z2076,Z2076⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z922,(zp true [7,14,26] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp true [19,35,37] [] 0 0 (by decide)) u38 38),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk107.2.1.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3384,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z167,(zb 55 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u58 58),Z167⟩,⟨Z1095,(zp true [11,14,21] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1669,(zp true [22,47,62] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z352,(zp true [14,22] [16] 1 0 (by decide)),Z352,Z352⟩,⟨Z1187,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨Z1888,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u38 38) u124 124),Z1888,Z1888⟩,⟨Z2827,(R (zp false [6,53,57] [] 0 0 (by decide)) u58 58),Z2827,Z2827⟩⟩,⟨⟨Z593,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z593,Z593⟩,⟨Z1361,(R (zp true [14,37,47] [] 0 0 (by decide)) u38 38),Z1361,Z1361⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [30,57] [40] 1 0 (by decide)) u58 58),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [17,33,54] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z970,(zp true [7,19,47] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R u93 (R Z1517 u77 77) 93),(zp true [21,22,26] [] 0 0 (by decide)),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,27,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3501,(zp false [23,29,51] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 2 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.1.2.1⟩,⟨Z985,(zp true [7,21,26] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u26 Z1537 26),(zp true [21,22,41] [] 0 0 (by decide)),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨Z2329,(zp false [3,27,54] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z177,(m.conC 2 (by decide)),(R (zp false [30,51,57] [] 0 0 (by decide)) u58 58),Z177⟩,⟨Z1100,(zp true [11,14,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R Z1677 u80 80),(zp true [26,31,38] [] 0 0 (by decide)),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2575,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2575,Z2575⟩⟩,⟨⟨Z357,(zp true [14,31] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1193,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1193,Z1193⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u38 38) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2832,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2832,Z2832⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [37,38] [32] 0 1 (by decide)) u38 38),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1384,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1384,Z1384⟩,⟨Z2155,(R (zp false [53,57] [40] 1 0 (by decide)) u58 58),Z2155,Z2155⟩,⟨(R (R Z3184 u58 58) u64 64),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 26 2 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.2⟩,⟨Z1002,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1002,Z1002⟩,⟨(R Z1594 u29 29),(zp true [21,31,47] [] 0 0 (by decide)),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 0 (by decide)),(R (zp false [39,53,57] [] 0 0 (by decide)) u58 58),bk1.2.2.1.1.2.2⟩,⟨Z1122,(zp true [11,21,26] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1778,(zp true [26,41,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u56 Z2647 56),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z385,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z385,Z385⟩,⟨(R u56 Z1214 56),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1996,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1996,Z1996⟩,⟨(R u56 Z2856 56),(zp false [17,18,27] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(zp true [41,47] [32] 0 1 (by decide)),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1409,(zp true [19,21,38] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,6,27] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3300,(zp false [18,27,29] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 0 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.2.1.1⟩,⟨Z1026,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1026,Z1026⟩,⟨(R u93 Z1613 93),(zp true [21,41,47] [] 0 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z315,(zp true [7,31] [32] 0 1 (by decide)),Z315,Z315⟩,⟨Z1150,(zp true [11,26,41] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1841,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u38 38) u124 124),Z1841,Z1841⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [5,54,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u26 Z475 26),(zp true [21,62] [16] 1 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1244,(zp true [14,22,47] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2049,(zp false [9,53] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [17,23,33] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,11,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u26 Z1427 26),(zp true [19,26,41] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3351,(R (R (zp false [18,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,(zb 47 1 (by decide)),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z139⟩,⟨Z1042,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z1042,Z1042⟩,⟨(R u16 Z1642 16),(zp true [22,31,62] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z340,(zp true [11,38] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1176,(zp true [11,35,47] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1875,(R (zp true [35,37,47] [] 0 0 (by decide)) u38 38),Z1875,Z1875⟩,⟨(R Z2783 u120 120),(R (zp false [6,24,57] [] 0 0 (by decide)) u58 58),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1312 26),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2084,(zp false [24,53] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨(R (R Z3075 u58 58) u64 64),(zp false [17,29,33] [] 0 0 (by decide)),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(zp true [7,14,41] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1494 93),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u38 38) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3437,(zp false [23,24,33] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 23 1 (by decide)),(R (zp false [23,33,57] [] 0 0 (by decide)) u58 58),bk65.1.1.1.1.2.1⟩,⟨Z990,(zp true [7,21,38] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u78 Z1559 78),(zp true [21,22,62] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.2.2.1.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z184,(m.conC 8 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z184⟩,⟨Z1104,(zp true [11,14,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zp true [14,47] [16] 1 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1198,(zp true [11,47,62] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1972,(R (zp true [37,47,62] [] 0 0 (by decide)) u38 38),Z1972,Z1972⟩,⟨(R Z2836 u120 120),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [37,59] [16] 0 0 (by decide)) u38 38) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1389,(zp true [14,41,62] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2197,(R (R (zp false [57,63] [46] 0 1 (by decide)) u58 58) u64 64),Z2197,Z2197⟩,⟨(R Z3235 u64 64),(R (zp false [17,53,57] [] 0 0 (by decide)) u58 58),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 31 0 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u58 58),bk1.1.2.1.2.1.2⟩,⟨Z1006,(R (zp true [7,26,37] [] 0 0 (by decide)) u38 38),Z1006,Z1006⟩,⟨(R u93 Z1601 93),(R (zp true [21,35,37] [] 0 0 (by decide)) u38 38),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2478,(zp false [3,53,54] [] 0 0 (by decide)),Z2478,Z2478⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 62 3 (by decide)),(R (R (zp false [51,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk65.2.2.1.1.1⟩,⟨Z1128,(zp true [11,21,38] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1782,(zp true [26,47,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2670,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),Z2670,Z2670⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zp true [21,31] [16] 1 0 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u56 Z1220 56),(zp true [14,21,26] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2021,(zp false [3,39] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R (R u56 Z2865 56) u64 64),(zp false [17,18,39] [] 0 0 (by decide)),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1413,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1413,Z1413⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,6,57] [] 0 0 (by decide)) u58 58),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3314 u120 120) u126 126),(R (zp false [18,27,57] [] 0 0 (by decide)) u58 58),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 0 (by decide)),(R (zp false [27,33,57] [] 0 0 (by decide)) u58 58),bk1.2.1.2.1.2.2⟩,⟨Z1030,(zp true [7,35,41] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1617,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z324,(zp true [7,47] [32] 0 1 (by decide)),Z324,Z324⟩,⟨Z1154,(zp true [11,26,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1853,(zp true [31,38,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,9,57] [] 0 0 (by decide)) u58 58),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z498 78),(zp true [22,31] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1251 u120 120),(zp true [14,26,35] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2057 56),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,23,57] [] 0 0 (by decide)) u58 58),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,11,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1432,(zp true [19,26,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3359,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,(m.conC 10 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z160⟩,⟨(R Z1067 u29 29),(zp true [7,41,62] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1655,(R (zp true [22,37,41] [] 0 0 (by decide)) u38 38),Z1655,Z1655⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z345,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),Z345,Z345⟩,⟨Z1180,(R (zp true [11,37,38] [] 0 0 (by decide)) u38 38),Z1180,Z1180⟩,⟨Z1879,(zp true [35,41,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2787,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z559,(zp true [31,38] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u26 Z1319 26),(zp true [14,35,41] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2093,(zp false [27,53] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨Z3105,(R (zp false [17,29,57] [] 0 0 (by decide)) u58 58),Z3105,Z3105⟩⟩,⟨⟨Z957,(zp true [7,14,62] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u93 Z1501 93),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3488,(zp false [23,27,39] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 24 2 (by decide)),(R (zp false [23,39,57] [] 0 0 (by decide)) u58 58),bk65.1.1.1.1.2.2⟩,⟨Z994,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z994,Z994⟩,⟨Z1579,(zp true [21,26,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [3,30,57] [] 0 0 (by decide)) u58 58),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z188,(m.conC 0 (by decide)),(R (zp false [33,51,57] [] 0 0 (by decide)) u58 58),Z188⟩,⟨Z1108,(zp true [11,19,31] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R Z1753 u38 38),(zp true [26,35,47] [] 0 0 (by decide)),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z365,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z365,Z365⟩,⟨Z1203,(zp true [14,19,21] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1983,(zp true [38,47,62] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u56 Z2841 56),(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (zp true [37,62] [16] 1 0 (by decide)) u38 38),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1394,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1394,Z1394⟩,⟨Z2203,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨Z3241,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 11 (by decide)),(R (zp false [24,53,57] [] 0 0 (by decide)) u58 58),bk1.1.2.1.2.2.2⟩,⟨Z1016,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z1016,Z1016⟩,⟨Z1605,(zp true [21,35,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R Z2485 u80 80),(R (R (zp false [3,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z270 u38 38),(zp true [7,11] [32] 0 1 (by decide)),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R Z270 u38 38)⟩,⟨Z1139,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1139,Z1139⟩,⟨bk107.1.1.2.2.1.1,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2678 u124 124),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zp true [21,38] [32] 0 1 (by decide)),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1229,(zp true [14,21,38] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2032,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u26 Z1417 26),(zp true [19,22,41] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3318,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 4 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u58 58),bk65.2.1.1.2.2.2⟩,⟨Z1034,(R (zp true [7,37,38] [] 0 0 (by decide)) u38 38),Z1034,Z1034⟩,⟨Z1627,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1627,Z1627⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z329,(zp true [11,14] [16] 1 0 (by decide)),Z329,Z329⟩,⟨Z1160,(zp true [11,31,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1863,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1863,Z1863⟩,⟨Z2734,(zp false [6,17,33] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z512,(zp true [22,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R Z1280 u29 29),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2067,(zp false [23,27] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨bk107.2.2.2.1.1,(zp false [17,27,29] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u26 Z898 26),(zp true [7,14,19] [] 0 0 (by decide)),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1447,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1447,Z1447⟩,⟨bk43.2.2.1.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3378,(zp false [20,29,53] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,(zb 53 2 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u58 58),Z164⟩,⟨(R u93 Z1077 93),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1662,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1662,Z1662⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z349,(zp true [14,19] [16] 1 0 (by decide)),Z349,Z349⟩,⟨Z1184,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1184,Z1184⟩,⟨Z1885,(zp true [35,47,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2797 56),(R (zp false [6,39,57] [] 0 0 (by decide)) u58 58),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z579,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),Z579,Z579⟩,⟨(R (R u26 Z1330 26) u58 58),(zp true [14,35,62] [] 0 0 (by decide)),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨(R Z2100 u120 120),(zp false [29,53] [40] 1 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z962,(zp true [7,19,31] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u93 (R Z1513 u77 77) 93),(zp true [19,47,62] [] 0 0 (by decide)),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨bk109.1.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3496,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 25 2 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z998,(R (zp true [7,22,37] [] 0 0 (by decide)) u38 38),Z998,Z998⟩,⟨Z1589,(zp true [21,31,35] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,39,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z192,(m.conC 7 (by decide)),(R (R (zp false [33,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z192⟩,⟨Z1112,(zp true [11,19,47] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1768,(R (zp true [26,37,47] [] 0 0 (by decide)) u38 38),Z1768,Z1768⟩,⟨Z2628,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨Z369,(zp true [19,21] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R u56 Z1208 56),(zp true [14,19,35] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1992 u70 70),(zp true [41,47,62] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2847 56),(R (zp false [9,53,57] [] 0 0 (by decide)) u58 58),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1403,(zp true [19,21,26] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3258,(zp false [18,23,51] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 5 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1021,(R (zp true [7,31,37] [] 0 0 (by decide)) u38 38),Z1021,Z1021⟩,⟨(R u93 Z1609 93),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u38 38) u124 124),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z300,(zp true [7,22] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R Z1146 u70 70),(R (zp true [11,22,37] [] 0 0 (by decide)) u38 38),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1833,(zp true [31,35,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z455 u77 77),(zp true [21,47] [32] 0 1 (by decide)),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1235,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1235,Z1235⟩,⟨Z2044,(zp false [9,18] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2942,(zp false [17,20,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z797 16),(zp true [7,11,21] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1423,(zp true [19,22,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3325,(zp false [18,39,51] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 2 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1038,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1038,Z1038⟩,⟨(R u16 Z1633 16),(zp true [22,31,38] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z333,(zp true [11,22] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1165,(zp true [11,31,62] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1869,(zp true [31,47,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R Z2759 u38 38),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [26,37] [32] 0 1 (by decide)) u38 38),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1304 u90 90),(R (zp true [14,31,37] [] 0 0 (by decide)) u38 38),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,(R (zp false [23,63] [40] 0 0 (by decide)) u64 64),Z2077,Z2077⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z925,(zp true [7,14,31] [] 0 0 (by decide)),Z925,Z925⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3388,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z172,(zb 55 2 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z172⟩,⟨Z1096,(zp true [11,14,31] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R Z1672 u80 80),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z353,(zp true [14,22] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1189,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1189,Z1189⟩,⟨Z1889,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u38 38) u126 126),Z1889,Z1889⟩,⟨Z2828,(R (zp false [6,54,57] [] 0 0 (by decide)) u58 58),Z2828,Z2828⟩⟩,⟨⟨Z594,(zp true [31,62] [16] 1 0 (by decide)),Z594,Z594⟩,⟨Z1362,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u38 38) u124 124),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [33,57] [40] 1 0 (by decide)) u58 58),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R Z3179 u58 58) u64 64),(zp false [17,39,51] [] 0 0 (by decide)),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z980,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z980,Z980⟩,⟨(R u93 (R Z1518 u77 77) 93),(zp true [21,22,31] [] 0 0 (by decide)),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,27,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3503,(zp false [23,29,53] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 4 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z986,(zp true [7,21,31] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u93 Z1547 93),(zp true [21,22,47] [] 0 0 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u58 58),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z178,(zb 59 0 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z178⟩,⟨Z1101,(zp true [11,14,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,31,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [14,37] [32] 0 1 (by decide)) u38 38),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1194,(zp true [11,41,62] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [37,41,62] [] 0 0 (by decide)) u38 38),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2833,(R (zp false [9,23,57] [] 0 0 (by decide)) u58 58),Z2833,Z2833⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [37,41] [16] 1 0 (by decide)) u38 38),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1385,(zp true [14,41,47] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R Z2176 u58 58),(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3211,(zp false [17,51,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 30 0 (by decide)),(R (R (zp false [23,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk65.1.2.1.1.1⟩,⟨Z1003,(zp true [7,22,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R Z1598 u29 29),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R Z1598 u29 29),(R Z1598 u29 29)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,51,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 6 (by decide)),(R (R (zp false [39,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk1.2.2.1.2.2.2⟩,⟨Z1123,(zp true [11,21,31] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z1779,(zp true [26,41,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2648,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨Z386,(zp true [21,22] [16] 1 0 (by decide)),Z386,Z386⟩,⟨(R u56 Z1216 56),(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2017,(zp false [3,9] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2859 56),(zp false [17,18,29] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1410,(zp true [19,21,41] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,6,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(zp false [18,27,30] [] 0 0 (by decide)),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 2 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1027,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z1027,Z1027⟩,⟨(R u93 Z1614 93),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [5,9,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z320,(zp true [7,35] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1151,(zp true [11,26,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1847,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1847,Z1847⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z486 78),(zp true [21,62] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1248,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1248,Z1248⟩,⟨Z2054,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z2054,Z2054⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,23,39] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,37] [] 0 0 (by decide)) u38 38),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u26 Z1428 26),(zp true [19,26,47] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,18,23] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3352,(zp false [20,23,27] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,(zb 47 2 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u58 58),Z141⟩,⟨(R Z1063 u29 29),(zp true [7,41,47] [] 0 0 (by decide)),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R Z1647 u64 64),(R (zp true [22,35,37] [] 0 0 (by decide)) u38 38),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z341,(zp true [11,47] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1177,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1177,Z1177⟩,⟨Z1876,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u38 38) u124 124),Z1876,Z1876⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [6,27,57] [] 0 0 (by decide)) u58 58),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1313 26),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2086,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z2086,Z2086⟩,⟨(R Z3076 u58 58),(zp false [17,29,39] [] 0 0 (by decide)),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R Z934 u90 90),(zp true [7,14,47] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 Z1496 93),(R (zp true [19,37,62] [] 0 0 (by decide)) u38 38),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk45.1.2.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3439,(R (zp false [23,24,57] [] 0 0 (by decide)) u58 58),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 23 2 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z991,(zp true [7,21,41] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1572,(zp true [21,26,31] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z185,(zb 59 3 (by decide)),(R (R (zp false [30,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z185⟩,⟨Z1105,(zp true [11,19,21] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1731,(zp true [26,31,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [5,24,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z362 16),(zp true [14,47] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1199,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1199,Z1199⟩,⟨Z1975,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u38 38) u124 124) u126 126),Z1975,Z1975⟩,⟨(R Z2837 u120 120),(R (zp false [9,27,57] [] 0 0 (by decide)) u58 58),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [37,59] [32] 0 0 (by decide)) u38 38) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1390,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨Z2200,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2200,Z2200⟩,⟨(R Z3236 u64 64),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 1 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.2⟩,⟨Z1007,(zp true [7,26,38] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R u93 Z1602 93),(zp true [21,35,41] [] 0 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2482,(R (zp false [3,53,57] [] 0 0 (by decide)) u58 58),Z2482,Z2482⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(zb 62 4 (by decide)),(R (zp false [53,54,57] [] 0 0 (by decide)) u58 58),(R (R Z244 u70 70) u77 77)⟩,⟨Z1132,(zp true [11,21,41] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1784,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [21,31] [32] 0 1 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u56 Z1221 56),(zp true [14,21,31] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2026,(zp false [3,39] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R (R u56 Z2866 56) u64 64),(zp false [17,18,51] [] 0 0 (by decide)),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u26 Z1414 26),(zp true [19,21,62] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,9,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z3315 u120 120) u124 124),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 1 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.1⟩,⟨Z1031,(zp true [7,35,47] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1618,(zp true [21,47,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z325,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),Z325,Z325⟩,⟨Z1155,(zp true [11,31,35] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1856,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z1856,Z1856⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z500,(zp true [22,35] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R Z1252 u120 120),(R (zp true [14,26,37] [] 0 0 (by decide)) u38 38),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2058,(zp false [18,53] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1433,(R (zp true [19,31,37] [] 0 0 (by decide)) u38 38),Z1433,Z1433⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,18,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3372,(zp false [20,27,29] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,(zb 48 0 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u58 58),Z161⟩,⟨(R Z1068 u29 29),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1656,(R (zp true [22,37,47] [] 0 0 (by decide)) u38 38),Z1656,Z1656⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z346,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z346,Z346⟩,⟨Z1181,(R (zp true [11,37,41] [] 0 0 (by decide)) u38 38),Z1181,Z1181⟩,⟨Z1880,(zp true [35,41,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2793 56),(R (zp false [6,30,57] [] 0 0 (by decide)) u58 58),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z565,(zp true [31,41] [16] 1 0 (by decide)),Z565,Z565⟩,⟨(R u26 Z1321 26),(zp true [14,35,47] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2096 u120 120),(R (zp false [27,57] [40] 0 0 (by decide)) u58 58),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z958,(zp true [7,19,21] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u93 Z1503 93),(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,23,57] [] 0 0 (by decide)) u58 58),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3489,(zp false [23,27,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 3 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z995,(zp true [7,21,62] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1580,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z189,(m.conC 1 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),Z189⟩,⟨Z1109,(zp true [11,19,35] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R Z1754 u38 38),(zp true [26,35,62] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z366,(zp true [14,62] [16] 1 0 (by decide)),Z366,Z366⟩,⟨(R u56 Z1205 56),(zp true [14,19,22] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1986,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1986,Z1986⟩,⟨(R u56 Z2843 56),(R (zp false [9,39,57] [] 0 0 (by decide)) u58 58),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (zp true [37,62] [32] 0 1 (by decide)) u38 38),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1395,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1395,Z1395⟩,⟨Z2204,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨Z3242,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 0 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.1⟩,⟨Z1017,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z1017,Z1017⟩,⟨Z1606,(R (zp true [21,37,38] [] 0 0 (by decide)) u38 38),Z1606,Z1606⟩,⟨(R Z2486 u80 80),(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(zp true [7,14] [16] 1 0 (by decide)),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R Z1142 u70 70),(zp true [11,21,62] [] 0 0 (by decide)),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (zp false [5,39,57] [] 0 0 (by decide)) u58 58) u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [21,41] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1230,(zp true [14,21,41] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z2038,(R (R (zp false [5,57] [40] 1 0 (by decide)) u58 58) u70 70),Z2038,Z2038⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1420,(zp true [19,22,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,17,27] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3320,(R (zp false [18,30,57] [] 0 0 (by decide)) u58 58),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 5 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1035,(R (zp true [7,37,41] [] 0 0 (by decide)) u38 38),Z1035,Z1035⟩,⟨(R u16 Z1628 16),(zp true [22,26,31] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z330,(zp true [11,14] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1161,(zp true [11,31,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1864,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1864,Z1864⟩,⟨(R u56 Z2736 56),(zp false [6,17,39] [] 0 0 (by decide)),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u93 Z1292 93),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2068 56),(R (zp false [23,57] [40] 0 0 (by decide)) u58 58),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z906,(zp true [7,14,21] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1456,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1456,Z1456⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3380,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z165,(zb 54 5 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z165⟩,⟨(R u93 Z1082 93),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1664,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1664,Z1664⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [5,20,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z350,(zp true [14,21] [16] 1 0 (by decide)),Z350,Z350⟩,⟨Z1185,(R (zp true [11,37,62] [] 0 0 (by decide)) u38 38),Z1185,Z1185⟩,⟨Z1886,(R (zp true [37,38,41] [] 0 0 (by decide)) u38 38),Z1886,Z1886⟩,⟨Z2807,(R (zp false [6,51,57] [] 0 0 (by decide)) u58 58),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R u26 Z1333 26) u58 58),(R (zp true [14,37,38] [] 0 0 (by decide)) u38 38),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R Z2101 u120 120),(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [17,33,39] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z967,(zp true [7,19,35] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u93 (R Z1515 u77 77) 93),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨bk109.2.1.1.1.1,(zp false [3,24,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3498,(zp false [23,29,30] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 25 4 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u58 58),bk65.1.1.2.2.2.1⟩,⟨Z999,(zp true [7,22,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1590,(R (zp true [21,31,37] [] 0 0 (by decide)) u38 38),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,39,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z193,(zb 61 2 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z193⟩,⟨Z1113,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1113,Z1113⟩,⟨Z1769,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u38 38) u124 124),Z1769,Z1769⟩,⟨(R u56 Z2633 56),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u16 Z370 16),(zp true [19,35] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1210 56),(R (zp true [14,19,37] [] 0 0 (by decide)) u38 38),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1993 u70 70),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2850 56),(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z724,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z724,Z724⟩,⟨Z1404,(zp true [19,21,31] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3260,(R (zp false [18,23,57] [] 0 0 (by decide)) u58 58),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 35 1 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1022,(zp true [7,31,38] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R u93 Z1610 93),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u38 38) u126 126),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2505 49),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z308,(zp true [7,26] [16] 0 0 (by decide)),Z308,Z308⟩,⟨(R Z1147 u70 70),(zp true [11,22,47] [] 0 0 (by decide)),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1837,(R (zp true [31,37,38] [] 0 0 (by decide)) u38 38),Z1837,Z1837⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z459,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z459,Z459⟩,⟨Z1238,(zp true [14,21,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2046,(zp false [9,27] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(zp true [7,11,22] [] 0 0 (by decide)),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u26 Z1424 26),(zp true [19,26,31] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2241 107),(zp false [3,17,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3335,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 4 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u58 58),bk65.2.1.1.2.2.1⟩,⟨Z1039,(R (zp true [7,37,62] [] 0 0 (by decide)) u38 38),Z1039,Z1039⟩,⟨Z1636,(zp true [22,31,47] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,(zp true [11,31] [16] 1 0 (by decide)),Z334,Z334⟩,⟨Z1166,(R (zp true [11,35,37] [] 0 0 (by decide)) u38 38),Z1166,Z1166⟩,⟨Z1870,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1870,Z1870⟩,⟨Z2770,(zp false [6,23,53] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [26,38] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1308 26),(zp true [14,31,38] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2079,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z2079,Z2079⟩,⟨(R Z3047 u124 124),(R (zp false [17,27,57] [] 0 0 (by decide)) u58 58),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z930 u90 90),(zp true [7,14,35] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1464 u124 124),(R (zp true [19,37,41] [] 0 0 (by decide)) u38 38),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,23,24] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3432,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z173,(zb 55 3 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z173⟩,⟨Z1097,(zp true [11,14,35] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R Z1674 u80 80),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z354,(zp true [14,26] [16] 1 0 (by decide)),Z354,Z354⟩,⟨Z1190,(zp true [11,38,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1890,(R (zp true [37,38,62] [] 0 0 (by decide)) u38 38),Z1890,Z1890⟩,⟨Z2829,(R (R (zp false [6,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z2829,Z2829⟩⟩,⟨⟨Z605,(zp true [31,62] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1365,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [51,54] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R (R Z3180 u58 58) u64 64),(zp false [17,39,53] [] 0 0 (by decide)),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z982,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z982,Z982⟩,⟨Z1519,(zp true [21,22,35] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.2.1.1,(zp false [3,27,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3505,(R (zp false [23,29,57] [] 0 0 (by decide)) u58 58),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

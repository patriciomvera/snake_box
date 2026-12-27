import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s21554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954876383787122766) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 9371783754641110941742) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 8781442890692871716878) (lf 1630279) (lf 1630279)) (lf 16577781943)) (node (node (lf 1006739467) (lf 7084387473004291375120) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 1144024268729729078) (lf 105015105904783) (lf 105015105904783)) (node (lf 1990867) (lf 801734196187250730) (lf 1990867) (lf 1990867)) (lf 3211535)) (node (node (lf 3288473615) (lf 900819991635869726) (lf 3288473615) (lf 3288473615)) (node (lf 11363716799950764670996) (lf 950340894765252622) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 1925315) (lf 3408207)) (node (node (lf 253969) (lf 954868679756480552) (lf 253969) (lf 253969)) (node (lf 35738356244535) (lf 9002758780282980319240) (lf 35738356244535) (lf 35738356244535)) (lf 110016824868412175078228012) (lf 918813493921603600))) (node (node (node (lf 1597587) (lf 774698303698042896) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 7084369478396991160372) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012041) (lf 801722101559345172) (lf 15638012041) (lf 15638012041)) (lf 16980598971)) (node (node (lf 5167521805) (lf 1144024266179592208) (lf 5167521805) (lf 5167521805)) (node (lf 26941189333009) (lf 1135017069743407162) (lf 26941189333009) (lf 26941189333009)) (node (lf 729111) (lf 1098975073886765104) (lf 729111) (lf 729111)) (lf 3227941)) (node (node (lf 3422740499) (lf 7822284265248361283614) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503480342) (lf 950356289807319082) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16443613413) (lf 3342691)) (node (node (lf 88255274414894044026257412) (lf 900818893063749676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216672815) (lf 639588116927201292) (lf 69823216672815) (lf 69823216672815)) (lf 140203773452463) (lf 1135014319085289502))) (node (node (node (lf 13221601413) (lf 900814493138124816) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 7600923348458071916596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980237) (lf 792723698397610020) (lf 13758980237) (lf 13758980237)) (lf 16980549869)) (node (node (lf 1171471) (lf 918821190502776862) (lf 1171471) (lf 1171471)) (node (lf 106114751783057) (lf 9371864829330008408128) (lf 106114751783057) (lf 106114751783057)) (node (lf 614427) (lf 8781505960878864318514) (lf 614427) (lf 614427)) (lf 3178801)) (node (node (lf 1237127) (lf 819749693805658152) (lf 1237127) (lf 1237127)) (node (lf 33539064487979) (lf 116011630624828) (lf 33539064487979) (lf 33539064487979)) (lf 16040911015) (lf 3187075)) (node (node (lf 819750800901554310) (lf 7600923344060025405484) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140200551833759) (lf 6494019602851450667020) (lf 140200551833759) (lf 140200551833759)) (lf 16577896691) (lf 864790095440904244))) (node (node (node (lf 13356032135) (lf 6862999522521609830416) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 9372080995515052818484) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 765703200144965670) (lf 131405532684431) (lf 131405532684431)) (lf 2089213)) (node (node (lf 96217938911371) (lf 900815593589293086) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929061901273753084066) (lf 9298113888429124780108) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 778319) (lf 3162431)) (node (node (lf 12550627475) (lf 109963242799144) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 5239505895649074839560) (lf 35738222026797) (lf 35738222026797)) (lf 8255266859) (lf 711647908310794256)) (node (node (lf 10920940892388331913224) (lf 7084360467899201519662) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1614019) (lf 882782497342455820) (lf 1614019) (lf 1614019)) (lf 139104664461525) (lf 109964048228416)))) (node (node (node (node (lf 1138821) (lf 6346391609265000529936) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 7822284274044454305838) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503794375) (lf 8781695092272004923406) (lf 15503794375) (lf 15503794375)) (lf 206716105818200)) (node (node (lf 9597722763) (lf 7822257235954015617040) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 9298113876334496874550) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135043605) (lf 1062942977796046890) (lf 64327135043605) (lf 64327135043605)) (lf 3490065)) (node (node (lf 3288473609) (lf 9297978755151535980574) (lf 3288473609) (lf 3288473609)) (node (lf 134702322573477) (lf 950352989795991572) (lf 134702322573477) (lf 134702322573477)) (lf 8929278100447367282850) (lf 3375445)) (node (node (lf 303139) (lf 113263120072744) (lf 303139) (lf 303139)) (node (lf 35738356211759) (lf 7010555456314998652936) (lf 35738356211759) (lf 35738356211759)) (lf 1135037413930598604) (lf 1134996725959720976))) (node (node (node (lf 2483101701) (lf 837748699420753936) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723149) (lf 7822239241346715402292) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772262603) (lf 1062930883168141332) (lf 15772262603) (lf 15772262603)) (lf 9372081034555501134010)) (node (node (lf 112709673787531) (lf 7822347307946563190800) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719377) (lf 7822347331036307374138) (lf 3288719377) (lf 3288719377)) (node (lf 1728711) (lf 8781505959779352690736) (lf 1728711) (lf 1728711)) (lf 3211559)) (node (node (lf 1220629) (lf 927851485004939294) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 950367284923760682) (lf 12819292327) (lf 12819292327)) (lf 16443547813) (lf 3441009)) (node (node (lf 1026919682631049378) (lf 7084369473998944649260) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691405487) (lf 666609714691473420) (lf 106115691405487) (lf 106115691405487)) (lf 1076488969238724782) (lf 102265520603176))) (node (node (node (lf 7231862348606289805445) (lf 9297933711458680799248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 918844287226576948) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 9002803831672416895012) (lf 15906480269) (lf 15906480269)) (lf 14093884496544902398014)) (node (node (lf 43432789794823) (lf 6641602572536254922782) (lf 43432789794823) (lf 43432789794823)) (node (lf 105564995960976) (lf 9298113881832055013440) (lf 105564995960976) (lf 105564995960976)) (node (lf 2056403) (lf 1098982770468175932) (lf 2056403) (lf 2056403)) (lf 3391797)) (node (node (lf 12282224791) (lf 954857684640038952) (lf 12282224791) (lf 12282224791)) (node (lf 94905178115550791936065562) (lf 129749620613180) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 860263) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 927851485944463404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588483047582) (lf 7231889365801174908940) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16846315699) (lf 1144021519816441908))) (node (node (node (lf 9740061023700435124228) (lf 7600869285471334072336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015240155307) (lf 7822257256844736544822) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695945) (lf 855775192826740774) (lf 1695945) (lf 1695945)) (lf 17047716032)) (node (node (lf 113811198828687) (lf 9371729702649489375262) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661834789) (lf 9372081013107238862932) (lf 33538661834789) (lf 33538661834789)) (lf 876647) (lf 3440961)) (node (node (lf 499733) (lf 837769590141796392) (lf 499733) (lf 499733)) (node (lf 4094124085) (lf 7010393326728413020168) (lf 4094124085) (lf 4094124085)) (lf 15906726091) (lf 107212047712272)) (node (node (lf 90067113590792198824411146) (lf 6863008546213539004462) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734412128261) (lf 1098955282677465100) (lf 46734412128261) (lf 46734412128261)) (lf 1135041812513980596) (lf 927848738507571264)))) (node (node (node (node (lf 1138823) (lf 6862900443329807499280) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 1144024268192858158) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503777927) (lf 9002749779680795328532) (lf 15503777927) (lf 15503777927)) (lf 2056315)) (node (node (lf 10403045515) (lf 7527136352371890192400) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 7527136375461634375738) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154714497220) (lf 8781505956480817807402) (lf 134154714497220) (lf 134154714497220)) (lf 3473693)) (node (node (lf 9731956873) (lf 7527109338470707314718) (lf 9731956873) (lf 9731956873)) (node (lf 16443154581) (lf 1062965520469164052) (lf 16443154581) (lf 16443154581)) (lf 7315693605) (lf 3490133)) (node (node (lf 1351843) (lf 954875276826345512) (lf 1351843) (lf 1351843)) (node (lf 69823350956079) (lf 855758700152324104) (lf 69823350956079) (lf 69823350956079)) (lf 1135037413527748780) (lf 1144021517400522768))) (node (node (node (lf 4630683653) (lf 927820693310341136) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 900822192135553076) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 6494001601647080685604) (lf 59928551710733) (lf 59928551710733)) (lf 14020088513050675347516)) (node (node (lf 112711552868493) (lf 9372080975723843518480) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477613) (lf 9372080998813587701818) (lf 4362477613) (lf 4362477613)) (node (lf 1630359) (lf 8781695110963702595632) (lf 1630359) (lf 1630359)) (lf 3457321)) (node (node (lf 12147925125) (lf 7822338308443889827870) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 1098994318964588586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047274535) (lf 3539313)) (node (node (lf 1368103) (lf 7084387488397454164012) (lf 1368103) (lf 1368103)) (node (lf 105015911309487) (lf 6493992581253686394892) (lf 105015911309487) (lf 105015911309487)) (lf 7449976881) (lf 837765199141748782))) (node (node (node (lf 4765048839) (lf 6862972500923845558288) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 1144024268595511348) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339946054) (lf 1044925280483246116) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 17114816759)) (node (node (lf 81605370723245044590043142) (lf 7600833264370896437278) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 63225610018867) (lf 1135019269706186828) (lf 63225610018867) (lf 63225610018867)) (node (lf 2056347) (lf 1071984262045827132) (lf 2056347) (lf 2056347)) (lf 3359031)) (node (node (lf 10067542152) (lf 864786790262095912) (lf 10067542152) (lf 10067542152)) (node (lf 102816351084699) (lf 1044951124778221630) (lf 102816351084699) (lf 102816351084699)) (lf 15638249700) (lf 3539325)) (node (node (lf 26940786663433) (lf 7600977387255553949740) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362575921) (lf 7010555458514021908492) (lf 4362575921) (lf 4362575921)) (lf 7852679221) (lf 1144014371850010678))) (node (node (node (lf 1188972292932182020) (lf 6863008529720864587792) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 97318524477583) (lf 7527136373262611120182) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758963857) (lf 9002866883166711824422) (lf 13758963857) (lf 13758963857)) (lf 3293443)) (node (node (lf 7600842271574581174410) (lf 900818892124225566) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64324987412517) (lf 950340894631034892) (lf 64324987412517) (lf 64324987412517)) (lf 1990885) (lf 3178821)) (node (node (lf 4228112399) (lf 1144014369366392872) (lf 4228112399) (lf 4228112399)) (node (lf 4362575925) (lf 639585917903945736) (lf 4362575925) (lf 4362575925)) (lf 16040943787) (lf 878304191582781456)) (node (node (lf 102815948431499) (lf 9297978763947629002798) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377215173) (lf 8707601871202370748430) (lf 125908377215173) (lf 125908377215173)) (lf 2023543) (lf 1135014321366990912)))) (node (node (node (node (lf 1204363) (lf 7600770206279531741200) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 9298113871936450363438) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 792714902304587796) (lf 13490512009) (lf 13490512009)) (lf 8523833451)) (node (node (lf 13624500363) (lf 9371810759746200797200) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 9371810782835944980538) (lf 1450033) (lf 1450033)) (node (lf 729171) (lf 882802288551755824) (lf 729171) (lf 729171)) (lf 3490079)) (node (node (lf 11879456909) (lf 9371783745845017919518) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 116009483075620) (lf 34638307680295) (lf 34638307680295)) (lf 15906709733) (lf 3490139)) (node (node (lf 1351717) (lf 1135023662652096552) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 1098953083654209544) (lf 69823216705591) (lf 69823216705591)) (lf 7449731119) (lf 109964250300446))) (node (node (node (lf 11074084997) (lf 6420241635954756255760) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 9297996781644673400884) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285601153036) (lf 6567806592340562624548) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 14020088509751603462204)) (node (node (lf 7527046280383705464964) (lf 819741997224230942) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 1135017070146060352) (lf 4362477585) (lf 4362477585)) (node (lf 761931) (lf 1062947375842558002) (lf 761931) (lf 761931)) (lf 3309867)) (node (node (lf 3691241495) (lf 9298113863140357341214) (lf 3691241495) (lf 3691241495)) (node (lf 12886393012) (lf 1098994319367241776) (lf 12886393012) (lf 12886393012)) (lf 15638257863) (lf 3408249)) (node (node (lf 88859811120682653817520134) (lf 9297996777246626889772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 8707601870102859120652) (lf 140200551866543) (lf 140200551866543)) (lf 202317522370608) (lf 918829992434565166))) (node (node (node (lf 10134610055) (lf 7822203192758487072784) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 9371864822732938641460) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893165199) (lf 8707718976887310499876) (lf 13893165199) (lf 13893165199)) (lf 17114783935)) (node (node (lf 96216999387271) (lf 6641611579735509680158) (lf 96216999387271) (lf 96216999387271)) (node (lf 133603213615283) (lf 1135023667752697940) (lf 133603213615283) (lf 133603213615283)) (node (lf 761941) (lf 8707908142365311565886) (lf 761941) (lf 761941)) (lf 3391803)) (node (node (lf 3959676955) (lf 1144009971319816232) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078618) (lf 1062977069569114216) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15638233288) (lf 3441023)) (node (node (lf 57727649128485) (lf 9298113870836938735660) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575601) (lf 8781442889593360089100) (lf 12953575601) (lf 12953575601)) (lf 7852433461) (lf 1135009371618508858))) (node (node (node (lf 9731907717) (lf 7600878292670588829712) (lf 9731907717) (lf 9731907717)) (node (lf 131403519221903) (lf 9371810780636921724982) (lf 131403519221903) (lf 131403519221903)) (node (lf 696403) (lf 7231916403891613597738) (lf 696403) (lf 696403)) (lf 3211529)) (node (node (lf 1140973581) (lf 9297969747952281223198) (lf 1140973581) (lf 1140973581)) (node (lf 64325524299797) (lf 116007872462860) (lf 64325524299797) (lf 64325524299797)) (lf 1990887) (lf 3391821)) (node (node (lf 104464276209814) (lf 1135009369000722472) (lf 104464276209814) (lf 104464276209814)) (node (lf 68723570810925) (lf 738665109706276872) (lf 68723570810925) (lf 68723570810925)) (lf 1941613) (lf 878307490117713936)) (node (node (lf 8633913991695816810658) (lf 7527109347266800336942) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8412670172896167502018) (lf 792711603769704462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17114783987) (lf 113263121031246))))) (node (node (node (node (node (lf 90119) (lf 1135020368882270286) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 900825490267832366) (lf 26941055131685) (lf 26941055131685)) (node (lf 6912860231) (lf 1062927584633257998) (lf 6912860231) (lf 6912860231)) (lf 1144050111280365750)) (node (node (lf 2885787659) (lf 900822189719633936) (lf 2885787659) (lf 2885787659)) (node (lf 131404458746027) (lf 7822338321638029361206) (lf 131404458746027) (lf 131404458746027)) (node (lf 1728659) (lf 8707664936990316838954) (lf 1728659) (lf 1728659)) (lf 3244303)) (node (node (lf 1140957193) (lf 7527091324072197799966) (lf 1140957193) (lf 1140957193)) (node (lf 12148170917) (lf 950352989393338382) (lf 12148170917) (lf 12148170917)) (lf 1925283) (lf 3440975)) (node (node (lf 532511) (lf 1135012667535654952) (lf 532511) (lf 532511)) (node (lf 35738356244527) (lf 6494019600652427411464) (lf 35738356244527) (lf 35738356244527)) (lf 139104127639725) (lf 918841536031588368))) (node (node (node (lf 7158066364012550996100) (lf 783705503087001616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 900819993112264756) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044945627757707400) (lf 9002812830075578630164) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17114816755)) (node (node (lf 42334217707533) (lf 7822338300747308433424) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719401) (lf 1144024268998164538) (lf 3288719401) (lf 3288719401)) (node (lf 680007) (lf 7231979457584931782704) (lf 680007) (lf 680007)) (lf 3309861)) (node (node (lf 12013707411) (lf 9298023791147809767454) (lf 12013707411) (lf 12013707411)) (node (lf 12819292339) (lf 950357389318963242) (lf 12819292339) (lf 12819292339)) (lf 15906676933) (lf 3244397)) (node (node (lf 99517413499013) (lf 7527082324569524437036) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823216672799) (lf 6124985642184786214924) (lf 69823216672799) (lf 69823216672799)) (lf 140203773255855) (lf 1144001175226703902))) (node (node (node (lf 11074183301) (lf 7527046280379342618640) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 7822284277342989189172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871693) (lf 7010555471708161441828) (lf 130305886871693) (lf 130305886871693)) (lf 139105000128748)) (node (node (lf 25840603766799) (lf 954849988058611742) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751766673) (lf 7822347334334842257472) (lf 106114751766673) (lf 106114751766673)) (node (lf 1007643) (lf 882809985133166652) (lf 1007643) (lf 1007643)) (lf 3211569)) (node (node (lf 1499287) (lf 837764092583575592) (lf 1499287) (lf 1499287)) (node (lf 34638576115755) (lf 127557509644348) (lf 34638576115755) (lf 34638576115755)) (lf 16577781927) (lf 3219847)) (node (node (lf 1035927981531652258) (lf 9298023798844391161900) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 140200551768223) (lf 6567806579146423091212) (lf 140200551768223) (lf 140200551768223)) (lf 16846332147) (lf 927848737702264884))) (node (node (node (lf 7305658333200028598407) (lf 7084360451406527102992) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 7084387493895012302902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 792724797909237798) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114833089)) (node (node (lf 113810124955787) (lf 7527055295275178770462) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929043885775664726162) (lf 9371900864724097204300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1040479) (lf 3350935)) (node (node (lf 12550627467) (lf 927840484519739432) (lf 12550627467) (lf 12550627467)) (node (lf 4362575931) (lf 6124949611188743929864) (lf 4362575931) (lf 4362575931)) (lf 7181262891) (lf 711647910458277904)) (node (node (lf 1400875) (lf 7822230230848925761582) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 1044912086343712780) (lf 1630403) (lf 1630403)) (lf 139104664461493) (lf 109964250579008)))) (node (node (node (node (lf 1204357) (lf 6420178585559972954128) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 9298023799943902789678) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512007) (lf 9003056021156922195982) (lf 13490512007) (lf 13490512007)) (lf 1693418338862825560)) (node (node (lf 10403029131) (lf 9297996761853464100880) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 9371900852629469298742) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 1071950177185005610) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3375389)) (node (node (lf 10035244958226898321416) (lf 9371765731446508404766) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322573461) (lf 950356288330924052) (lf 134702322573461) (lf 134702322573461)) (lf 1876069) (lf 3391829)) (node (node (lf 319523) (lf 116561655005224) (lf 319523) (lf 319523)) (node (lf 35738356211743) (lf 8560081958509419560968) (lf 35738356211743) (lf 35738356211743)) (lf 1135037413930598572) (lf 1134986279256612880))) (node (node (node (lf 4630585349) (lf 864770297587630096) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 9297978767246163886132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634004080183119200394) (lf 1071938082557100052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2072701)) (node (node (lf 112711552835723) (lf 9371873810140984098832) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055115281) (lf 9371873833230728282170) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023635) (lf 9002866888664269963312) (lf 2023635) (lf 2023635)) (lf 3227943)) (node (node (lf 5704687637) (lf 954873082769211422) (lf 5704687637) (lf 5704687637)) (node (lf 16577454263) (lf 1044951123436044330) (lf 16577454263) (lf 16577454263)) (lf 15369543845) (lf 3457393)) (node (node (lf 1026915284114751620) (lf 900819992575393836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405471) (lf 8707529812508821061644) (lf 106115691405471) (lf 106115691405471)) (lf 1144045712696787118) (lf 105564055535656))) (node (node (node (lf 1006706695) (lf 9371720687753653223440) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349391) (lf 927851486481334324) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 801730897652367396) (lf 130305886822541) (lf 130305886822541)) (lf 14093884496544365527102)) (node (node (lf 43433863667727) (lf 7084324430306089467934) (lf 43433863667727) (lf 43433863667727)) (node (lf 105564995944592) (lf 9371900858127027437632) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728667) (lf 1062957271447273532) (lf 1728667) (lf 1728667)) (lf 3424565)) (node (node (lf 1237141) (lf 1135001672419213352) (lf 1237141) (lf 1237141)) (node (lf 94905178124557991190806554) (lf 130849266360380) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 860261) (lf 3441021)) (node (node (lf 26940786663461) (lf 954873083708735532) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581121) (lf 8707628891700623392780) (lf 1581121) (lf 1581121)) (lf 9224480056519836713138) (lf 837769597188259894))) (node (node (node (lf 1188959098322862084) (lf 7822230214356251344912) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318524510351) (lf 9297996782744185028662) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893181585) (lf 1044926379994873894) (lf 13893181585) (lf 13893181585)) (lf 3162371)) (node (node (lf 6420178585566483398790) (lf 6715425577628246376478) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661834773) (lf 950340894362599432) (lf 33538661834773) (lf 33538661834773)) (lf 106994141370981130044981282) (lf 3473729)) (node (node (lf 499725) (lf 864791188308672552) (lf 499725) (lf 499725)) (node (lf 68723570860085) (lf 8559919828922833928200) (lf 68723570860085) (lf 68723570860085)) (lf 15906726059) (lf 810737552788455440)) (node (node (lf 90068884478223274941366282) (lf 7084369475098456277038) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953940561512599404548) (lf 8707745985290935238668) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1135041812513849524) (lf 954868685058244672)))) (node (node (node (node (lf 1204359) (lf 7084261372214724771856) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 9371864819434403758126) (lf 59927477723179) (lf 59927477723179)) (node (lf 8486430125394151096454) (lf 6494019607249497178132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523849851)) (node (node (lf 11476787339) (lf 7600923328666862616592) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 7600923351756606799930) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 117112082825364) (lf 9003074050948594499626) (lf 117112082825364) (lf 117112082825364)) (lf 3490077)) (node (node (lf 11879456911) (lf 7600896314765679738910) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 1098994317488193556) (lf 134702322458773) (lf 134702322458773)) (lf 7852564549) (lf 3539285)) (node (node (lf 1368227) (lf 1135019264605519912) (lf 1368227) (lf 1368227)) (node (lf 69823350956063) (lf 1044909887320457224) (lf 69823350956063) (lf 69823350956063)) (lf 1957999) (lf 810737553727979550))) (node (node (node (lf 4630814725) (lf 954842291477217296) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 7527109350565335220276) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 747687702123823140) (lf 59928551661581) (lf 59928551661581)) (lf 14020088513050675216444)) (node (node (lf 112711552835717) (lf 774706000279437342) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 918844288031883328) (lf 3288702993) (lf 3288702993)) (node (lf 2023575) (lf 9003056039848619868208) (lf 2023575) (lf 2023575)) (lf 3162411)) (node (node (lf 14295408773) (lf 9298077834343338311710) (lf 14295408773) (lf 14295408773)) (node (lf 1499317) (lf 116010288382000) (lf 1499317) (lf 1499317)) (lf 7449927719) (lf 3359091)) (node (node (lf 30239724216359) (lf 900822191598682156) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911309471) (lf 6567779557548658819084) (lf 105015911309471) (lf 105015911309471)) (lf 7449944113) (lf 837765192699297838))) (node (node (node (lf 9597689991) (lf 7084333429808762830864) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 7600977391653600460852) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879339945998) (lf 1062939679261163556) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 17114816751)) (node (node (lf 87420906365067) (lf 7822194193255813709854) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031319405306755432466) (lf 1144026468960944204) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 137453047988378) (lf 1099005860212703292) (lf 137453047988378) (lf 137453047988378)) (lf 3408183)) (node (node (lf 1269787) (lf 109962840096808) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1044951125180874820) (lf 138001260109995) (lf 138001260109995)) (lf 128108541542600) (lf 3359103)) (node (node (lf 57727649128487) (lf 9298077842039919706156) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047702576) (lf 7231916387398939181068) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 8389566549) (lf 864793393975787578))) (node (node (node (lf 9731907719) (lf 7084369458605781860368) (lf 9731907719) (lf 9731907719)) (node (lf 131403519221927) (lf 7600923349557583544374) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679505) (lf 8781695105466144456742) (lf 1679505) (lf 1679505)) (lf 3350935)) (node (node (lf 7600842271574581174406) (lf 7527082316872943042590) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64324987412501) (lf 950349690724188172) (lf 64324987412501) (lf 64324987412501)) (lf 1876163) (lf 3227973)) (node (node (lf 86441664369572064459407374) (lf 864793387331960872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723839311925) (lf 6125057697579801018376) (lf 68723839311925) (lf 68723839311925)) (lf 16846250155) (lf 864770297587589136)) (node (node (lf 129205167038635) (lf 9371765740242601426990) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111478853765) (lf 6494019603950962294798) (lf 117111478853765) (lf 117111478853765)) (lf 1040503) (lf 1144019869408149568)))) (node (node (node (node (lf 1335435) (lf 7822131135164449013776) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 9371900848231422787630) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012101) (lf 7010555462912068419604) (lf 15638012101) (lf 15638012101)) (lf 8523833403)) (node (node (lf 7453250302387237781643) (lf 927851484065415184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 918844287629230138) (lf 26941189365777) (lf 26941189365777)) (node (lf 778329) (lf 1044931877553012784) (lf 778329) (lf 778329)) (lf 3244321)) (node (node (lf 11879456905) (lf 900825489194090526) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 950352991003951142) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16443580645) (lf 3318163)) (node (node (lf 29140078370853) (lf 1144030862041055272) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705583) (lf 8707908112678497615880) (lf 69823216705583) (lf 69823216705583)) (lf 69826438094895) (lf 954870333990141982))) (node (node (node (lf 13221568645) (lf 6715389541134645952528) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 9371783757939645825076) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601103884) (lf 765702100633337892) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16980599029)) (node (node (lf 918828891648401546) (lf 837756396002148382) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 91880723694654925561987088) (lf 1144024269400817728) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1007709) (lf 1071954575231516722) (lf 1007709) (lf 1007709)) (lf 3326251)) (node (node (lf 3691175943) (lf 9371900839435329765406) (lf 3691175943) (lf 3691175943)) (node (lf 1531963) (lf 97862105399346) (lf 1531963) (lf 1531963)) (lf 15638257831) (lf 3424633)) (node (node (lf 88859811120685952352403462) (lf 9371783753541599313964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551866527) (lf 9002749775282748817420) (lf 140200551866527) (lf 140200551866527)) (lf 202317522337840) (lf 1144009973803499566))) (node (node (node (lf 11208351879) (lf 9297942718657935556624) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585067) (lf 9371873829932193398836) (lf 61027123585067) (lf 61027123585067)) (node (lf 16040714383) (lf 8707908128071660404772) (lf 16040714383) (lf 16040714383)) (lf 17114718399)) (node (node (lf 96217938927759) (lf 6715398556030482104350) (lf 96217938927759) (lf 96217938927759)) (node (lf 102816619585683) (lf 1144030867007455316) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369933) (lf 9003056047545201262654) (lf 8389369933) (lf 8389369933)) (lf 3440955)) (node (node (lf 10671579283) (lf 819754091852234792) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998013082) (lf 1071984268823871592) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1925227) (lf 3473791)) (node (node (lf 57727112224777) (lf 9372080991117006307372) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581233) (lf 9002803818478277361676) (lf 1581233) (lf 1581233)) (lf 68727329169461) (lf 1135014320964337722))) (node (node (node (lf 13490004101) (lf 7822239221555506102288) (lf 13490004101) (lf 13490004101)) (node (lf 105015105904807) (lf 918844287360794678) (lf 105015105904807) (lf 105015105904807)) (node (lf 942163) (lf 8560081977201117233194) (lf 942163) (lf 942163)) (lf 3227913)) (node (node (lf 26939175854093) (lf 9371756724247253647390) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 950367282910494732) (lf 64324987297813) (lf 64324987297813)) (lf 1892547) (lf 3457357)) (node (node (lf 104464276209806) (lf 109964048203816) (lf 104464276209806) (lf 104464276209806)) (node (lf 8389107765) (lf 8560027915313891016712) (lf 8389107765) (lf 8389107765)) (lf 8389501005) (lf 109962102702096)) (node (node (lf 8633859947400709554314) (lf 7600896323561772761134) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 7010555459613533536270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577880247) (lf 116561655914580))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052854756982908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 7527136368864564609070) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302181895) (lf 1071934784022216718) (lf 5302181895) (lf 5302181895)) (lf 1693418338862825560)) (node (node (lf 2885804043) (lf 7527109330774125920272) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 9371864823832450269238) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 855777391849996330) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 26939175837705) (lf 7600878300367170224158) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170901) (lf 1098994317085540366) (lf 12148170901) (lf 12148170901)) (lf 1990851) (lf 3457359)) (node (node (lf 532497) (lf 1144019866924613672) (lf 532497) (lf 532497)) (node (lf 35738356244511) (lf 8707628889501600137224) (lf 35738356244511) (lf 35738356244511)) (lf 139104127590573) (lf 927848735286345744))) (node (node (node (lf 872488965) (lf 810727101253877776) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 7527091336166825705524) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 855765297222090772) (lf 1663051) (lf 1663051)) (lf 17114816699)) (node (node (lf 5167751181) (lf 9298077826646756917264) (lf 5167751181) (lf 5167751181)) (node (lf 35737416622097) (lf 7822338323837052616762) (lf 35737416622097) (lf 35737416622097)) (node (lf 974919) (lf 8560145030894435418160) (lf 974919) (lf 974919)) (lf 3326245)) (node (node (lf 12013756563) (lf 9371810767442782191646) (lf 12013756563) (lf 12013756563)) (node (lf 12282388647) (lf 116009885728810) (lf 12282388647) (lf 12282388647)) (lf 15906676901) (lf 3375473)) (node (node (lf 125905692565637) (lf 9297969755648862617644) (lf 125905692565637) (lf 125905692565637)) (node (lf 69823216607263) (lf 6272559594774731063308) (lf 69823216607263) (lf 69823216607263)) (lf 1144045712696983758) (lf 1144001175226966046))) (node (node (node (lf 13221666949) (lf 7600833256674315042832) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 9298023803242437673012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480325) (lf 8560081973902582349860) (lf 15906480325) (lf 15906480325)) (lf 2089087)) (node (node (lf 43432789811215) (lf 1134993975837786142) (lf 43432789811215) (lf 43432789811215)) (node (lf 105564995961004) (lf 9298086860234290741312) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608356753915930) (lf 1044939574134423612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244337)) (node (node (lf 10671546515) (lf 864785690750451752) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 129749620514876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15503777959) (lf 3375485)) (node (node (lf 1035923583015338118) (lf 9371810775139363586092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9371810785588751548590) (lf 765688906493804556) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16443662515) (lf 1135006073083625524))) (node (node (node (lf 1122313) (lf 900818891184701456) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 7527109351664846848054) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695949) (lf 7010555472807673069606) (lf 1695949) (lf 1695949)) (lf 2089153)) (node (node (lf 96217938911367) (lf 7822203200455068467230) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929061900174174208146) (lf 9372081008709192351820) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 778271) (lf 3375425)) (node (node (lf 837756402512576650) (lf 1135006070465789992) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723839311931) (lf 6272523563778688778248) (lf 68723839311931) (lf 68723839311931)) (lf 16040960235) (lf 878288798419763216)) (node (node (lf 32438747504683) (lf 9297969756748374245422) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663171) (lf 1062926485121630220) (lf 1663171) (lf 1663171)) (lf 139104664330421) (lf 918841539252813888)))) (node (node (node (node (lf 1335429) (lf 6641539514444890226704) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 9371810776238875213870) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503843527) (lf 6567779561946705330196) (lf 15503843527) (lf 15503843527)) (lf 206716105719896)) (node (node (lf 11476770955) (lf 9371783738148436525072) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 9372080996614564446262) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762089264516544363790356) (lf 1098971775351881770) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3391773)) (node (node (lf 79724190736521) (lf 7084387480700872769566) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148056213) (lf 116008409333780) (lf 12148056213) (lf 12148056213)) (lf 7047258181) (lf 3424597)) (node (node (lf 352291) (lf 138551887888424) (lf 352291) (lf 352291)) (node (lf 69823350956087) (lf 8707655911099364409352) (lf 69823350956087) (lf 69823350956087)) (lf 1067481769849749676) (lf 1135014318145765392))) (node (node (node (lf 2483134469) (lf 109960826781712) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 9371765743541136310324) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1098959680723976212) (lf 1679437) (lf 1679437)) (lf 68727329366077)) (node (node (lf 95117487743109) (lf 9298113855443775946768) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703017) (lf 9298113878533520130106) (lf 3288703017) (lf 3288703017)) (node (lf 1728663) (lf 8707746005082144538672) (lf 1728663) (lf 1728663)) (lf 3309863)) (node (node (lf 12147925139) (lf 1135017067864358942) (lf 12147925139) (lf 12147925139)) (node (lf 12282290327) (lf 1062965521945559082) (lf 12282290327) (lf 12282290327)) (lf 1892455) (lf 3482023)) (node (node (lf 1026919682161262724) (lf 7527091331768779194412) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691307167) (lf 9002677717688710758412) (lf 106115691307167) (lf 106115691307167)) (lf 1144045712428351662) (lf 13423370280))) (node (node (node (lf 2617319431) (lf 6641611572038928285712) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060971) (lf 954873084245606452) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062962225558880396) (lf 9002812838871671652388) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 14093884494345342271550)) (node (node (lf 81604190059559036492267526) (lf 900814494077648926) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 927853686846767180) (lf 1466419) (lf 1466419)) (node (lf 2056395) (lf 1071964470836232252) (lf 2056395) (lf 2056395)) (lf 3506485)) (node (node (lf 1237129) (lf 1144008871808172072) (lf 1237129) (lf 1237129)) (node (lf 105015911211163) (lf 130856044576828) (lf 105015911211163) (lf 105015911211163)) (lf 860201) (lf 3473789)) (node (node (lf 22542605918217) (lf 1135017068803883052) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592317) (lf 9002776796880513089548) (lf 4362592317) (lf 4362592317)) (lf 2007157) (lf 864791194952532022))) (node (node (node (lf 9740061023700435124228) (lf 9297969740255699828752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403519221931) (lf 9371783759039157452854) (lf 131403519221931) (lf 131403519221931)) (node (lf 1695889) (lf 1062940778772791334) (lf 1695889) (lf 1695889)) (lf 3227907)) (node (node (lf 7600770206283894702214) (lf 6862999530218191224862) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325524299827) (lf 950352988990685192) (lf 64325524299827) (lf 64325524299827)) (lf 1892581) (lf 3522881)) (node (node (lf 4093812749) (lf 109963377033256) (lf 4093812749) (lf 4093812749)) (node (lf 4094124077) (lf 8707493781512778776584) (lf 4094124077) (lf 4094124077)) (lf 16846282987) (lf 878301992559493136)) (node (node (lf 90068884532267569981440010) (lf 7600878309163263246382) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 11953940565910645915652) (lf 8781695091172493295628) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1103514964915290292) (lf 954870336271843392)))) (node (node (node (node (lf 1335431) (lf 900806796556615696) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 7822347324439237607470) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512069) (lf 765693304540315668) (lf 13490512069) (lf 13490512069)) (lf 8389615675)) (node (node (lf 13624270987) (lf 7822284257551779889168) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 7822284280641524072506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134154714497172) (lf 801737494722134064) (lf 134154714497172) (lf 134154714497172)) (lf 3522845)) (node (node (lf 97316510998665) (lf 7822257243650597011486) (lf 97316510998665) (lf 97316510998665)) (node (lf 1098977826827436180) (lf 950352990869733412) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7852564517) (lf 3359067)) (node (node (lf 1400995) (lf 1144026463994478632) (lf 1400995) (lf 1400995)) (node (lf 34638576148527) (lf 1062924286098374664) (lf 34638576148527) (lf 34638576148527)) (lf 8523735119) (lf 864780749256523806))) (node (node (node (lf 9463472261) (lf 1134986279256391696) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 7600896326860307644468) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153092) (lf 8560036937906308562980) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 14020088513050138345532)) (node (node (lf 774698310208405636) (lf 783713199668396062) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477609) (lf 927851487286640704) (lf 4362477609) (lf 4362477609)) (node (lf 135254024700054) (lf 9003074054247129382960) (lf 135254024700054) (lf 135254024700054)) (lf 3195179)) (node (node (lf 14295670933) (lf 9371864810638310735902) (lf 14295670933) (lf 14295670933)) (node (lf 1581239) (lf 950367285326413872) (lf 1581239) (lf 1581239)) (lf 16040927463) (lf 3252619)) (node (node (lf 88859811120685952419553314) (lf 7527109346167288709164) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551866551) (lf 738667308729532428) (lf 140200551866551) (lf 140200551866551)) (lf 7315726385) (lf 864786796906020910))) (node (node (node (lf 11208302727) (lf 900815592649768976) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 7822338320538517733428) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879339913230) (lf 1071946878650122276) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 17114816703)) (node (node (lf 96216999387275) (lf 9297933719155262193694) (lf 96216999387275) (lf 96216999387275)) (node (lf 102816619602099) (lf 1135020369217814606) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241820749) (lf 1071986461069115452) (lf 6241820749) (lf 6241820749)) (lf 3424567)) (node (node (lf 253979) (lf 954858784151683112) (lf 253979) (lf 253979)) (node (lf 855786745484361882) (lf 1062965523690389572) (lf 855786745484361882) (lf 855786745484361882)) (lf 128108541542600) (lf 3383707)) (node (node (lf 57727112241161) (lf 9371864818334892130348) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575601) (lf 8560081960708442816524) (lf 12953575601) (lf 12953575601)) (lf 8389566517) (lf 878307492936286266))) (node (node (node (lf 110510650499207) (lf 900819990696345616) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015240155279) (lf 7822284278442500816950) (lf 105015240155279) (lf 105015240155279)) (node (lf 1646737) (lf 792726996932493354) (lf 1646737) (lf 1646737)) (lf 3514795)) (node (node (lf 1187857) (lf 7600869293167915466782) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 950352989259120652) (lf 33538661720085) (lf 33538661720085)) (lf 1876131) (lf 3342661)) (node (node (lf 105014032031887) (lf 109963645501480) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389140541) (lf 6272631650169745866760) (lf 8389140541) (lf 8389140541)) (lf 15772246187) (lf 864780748316999696)) (node (node (lf 129205167055019) (lf 7084387489496965791790) (lf 129205167055019) (lf 129205167055019)) (node (lf 125908377247941) (lf 765690006005432334) (lf 125908377247941) (lf 125908377247941)) (lf 974903) (lf 1144021520621748288)))) (node (node (node (node (lf 1597579) (lf 9297870661063897497616) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 9372080992216517935150) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 8707655917696434176020) (lf 13490495625) (lf 13490495625)) (lf 8255266875)) (node (node (lf 1155085) (lf 954873081829687312) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 927851486883987514) (lf 3288719405) (lf 3288719405)) (node (lf 729159) (lf 1062946276330930224) (lf 729159) (lf 729159)) (lf 3178789)) (node (node (lf 792713258540826760) (lf 7527136360068471586846) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11437512784544503578646) (lf 950356289538883622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15638241477) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 1144052852273938472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705567) (lf 6272532573176966791180) (lf 69823216705567) (lf 69823216705567)) (lf 140203773485231) (lf 1134993975837745182))) (node (node (node (lf 10000375941) (lf 6862963493724590800912) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 900825490670485556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980293) (lf 8560054952304818077732) (lf 13758980293) (lf 13758980293)) (lf 16980599021)) (node (node (lf 918828891447050372) (lf 864777994169024542) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751783085) (lf 7822338327135587500096) (lf 106114751783085) (lf 106114751783085)) (node (lf 761883) (lf 1098976173398392882) (lf 761883) (lf 761883)) (lf 3457325)) (node (node (lf 1237139) (lf 9372080983420424912926) (lf 1237139) (lf 1237139)) (node (lf 34638710399027) (lf 97862910705714) (lf 34638710399027) (lf 34638710399027)) (lf 16577847527) (lf 3449251)) (node (node (lf 100617059360903) (lf 900825490133614636) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015642808479) (lf 6494001588452941152268) (lf 105015642808479) (lf 105015642808479)) (lf 202317388120112) (lf 837768497676632116))) (node (node (node (lf 13355835527) (lf 9371729694952907980816) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 9298113875234985246772) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 9003074047650059616292) (lf 113813078204559) (lf 113813078204559)) (lf 140204310388927)) (node (node (lf 113810124972175) (lf 6862972508620426952734) (lf 113810124972175) (lf 113810124972175)) (node (lf 133603213631667) (lf 1144052857240010876) (lf 133603213631667) (lf 133603213631667)) (node (lf 761933) (lf 9003074085033454960744) (lf 761933) (lf 761933)) (lf 3506491)) (node (node (lf 10671579275) (lf 837768490630152232) (lf 10671579275) (lf 10671579275)) (node (lf 1126002723126591642) (lf 1099005866588143720) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7315742763) (lf 3506559)) (node (node (lf 57727649128457) (lf 6715425586424339398702) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 801717703512834060) (lf 565315) (lf 565315)) (lf 139104664576213) (lf 109964048203811))) (node (node (node (lf 13490069641) (lf 9297978747454954586128) (lf 13490069641) (lf 13490069641)) (node (lf 96218744414351) (lf 927851486615552054) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745107) (lf 8707655929791062081578) (lf 1745107) (lf 1745107)) (lf 3293449)) (node (node (lf 1140973577) (lf 6863008537417445982238) (lf 1140973577) (lf 1140973577)) (node (lf 11363716799950764785700) (lf 1071933684510777356) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1892515) (lf 3490125)) (node (node (lf 104464276177038) (lf 918839882200645672) (lf 104464276177038) (lf 104464276177038)) (node (lf 8389107757) (lf 6494001586253917896712) (lf 8389107757) (lf 8389107757)) (lf 8389500973) (lf 109960827002896)) (node (node (lf 8633913990596238000266) (lf 7822257252446690033710) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412634141899923931268) (lf 8560081961807954444302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114783975) (lf 138551888470140))))) (node (node (node (node (node (lf 1106053) (lf 711647908646338576) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 7600923345159537033262) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893181639) (lf 8781505941087655018510) (lf 13893181639) (lf 13893181639)) (lf 206716105818216)) (node (node (lf 5033517067) (lf 7600896307069098344464) (lf 5033517067) (lf 5033517067)) (node (lf 105015105872015) (lf 7822347328837284118582) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610181) (lf 1044928579018129450) (lf 64327403610181) (lf 64327403610181)) (lf 3457297)) (node (node (lf 3288473613) (lf 7822239229252087496734) (lf 3288473613) (lf 3288473613)) (node (lf 16443154611) (lf 950350790772703252) (lf 16443154611) (lf 16443154611)) (lf 1990819) (lf 3490127)) (node (node (lf 158333969612816) (lf 112163608428584) (lf 158333969612816) (lf 158333969612816)) (node (lf 69823350956091) (lf 792708305234821128) (lf 69823350956091) (lf 69823350956091)) (lf 139104127393965) (lf 954870333050617872))) (node (node (node (lf 1409359877) (lf 819734300642836496) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 7600878312461798129716) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 1044916484390223892) (lf 5302231115) (lf 5302231115)) (lf 16846315707)) (node (node (lf 95117487743115) (lf 9371864802941729341456) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477615) (lf 9371864826031473524794) (lf 4362477615) (lf 4362477615)) (node (lf 974871) (lf 8707718983484380266544) (lf 974871) (lf 974871)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 918844285750181918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388723) (lf 950363986388828202) (lf 16577388723) (lf 16577388723)) (lf 16443547845) (lf 3408241)) (node (node (lf 810742502000967812) (lf 6863008545114027376684) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 96114251527134608856825886) (lf 6493920523659648335884) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1144045712696983726) (lf 1144021518340046878))) (node (node (node (lf 13221798021) (lf 7822194185559232315408) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 9371810779537410097204) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758931085) (lf 8707655926492527198244) (lf 13758931085) (lf 13758931085)) (lf 14093884496544902529118)) (node (node (lf 43433863553039) (lf 1144001175226744862) (lf 43433863553039) (lf 43433863553039)) (node (lf 864788446912544912) (lf 9371873836529263165504) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728715) (lf 1062953972912341052) (lf 1728715) (lf 1728715)) (lf 3309875)) (node (node (lf 10671546503) (lf 109962705862696) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550600218) (lf 129756532932668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9076870068535266164902) (lf 3391869)) (node (node (lf 1035927981061849222) (lf 918844286689706028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9371810785588751548574) (lf 7010528436916257636364) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16577880243) (lf 1144013272338382900))) (node (node (node (lf 22541129293831) (lf 7527082309176361648144) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318524510375) (lf 7600896327959819272246) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893214353) (lf 8560081975002093977638) (lf 13893214353) (lf 13893214353)) (lf 2072769)) (node (node (lf 113810124955783) (lf 9297942726354516951070) (lf 113810124955783) (lf 113810124955783)) (node (lf 1482805) (lf 9371900865823608832078) (lf 1482805) (lf 1482805)) (lf 843877) (lf 3408193)) (node (node (lf 172045) (lf 1144013269854748712) (lf 172045) (lf 172045)) (node (lf 33539064504365) (lf 6493884492663606050824) (lf 33539064504365) (lf 33539064504365)) (lf 16846266603) (lf 89619861667856)) (node (node (lf 58827831894059) (lf 9371756733043346669614) (lf 58827831894059) (lf 58827831894059)) (node (lf 1613893) (lf 1071933684510588940) (lf 1613893) (lf 1613893)) (lf 1135041812513980628) (lf 927847087293972544)))) (node (node (node (node (lf 1597573) (lf 6715326490739862650896) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 954873083842953262) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893165191) (lf 738671706776043540) (lf 13893165191) (lf 13893165191)) (lf 206715971502168)) (node (node (lf 13624254603) (lf 900825488254566416) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 900825491073138746) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632852) (lf 8707718980185845383210) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3440925)) (node (node (lf 9731956877) (lf 900822190659158046) (lf 9731956877) (lf 9731956877)) (node (lf 16443154597) (lf 1044951121959649300) (lf 16443154597) (lf 16443154597)) (lf 7047258149) (lf 3473749)) (node (node (lf 417827) (lf 139651399532584) (lf 417827) (lf 417827)) (node (lf 35738356146207) (lf 8781442887394336833544) (lf 35738356146207) (lf 35738356146207)) (lf 1135037413930401964) (lf 1144003925214478352))) (node (node (node (lf 2483200005) (lf 918813493921382416) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 7084387492795500675124) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 6272640672762163413028) (lf 59928551710789) (lf 59928551710789)) (lf 14020088513050675347548)) (node (node (lf 112709673787525) (lf 9371900831738748370960) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 9371900854828492554298) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023623) (lf 8707908134668730171440) (lf 2023623) (lf 2023623)) (lf 3326247)) (node (node (lf 14295408787) (lf 1144024267119116318) (lf 14295408787) (lf 14295408787)) (node (lf 16577388711) (lf 1071972721200316458) (lf 16577388711) (lf 16577388711)) (lf 7449944167) (lf 3506545)) (node (node (lf 8412526040113556504708) (lf 9297978762848117375020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117023) (lf 6272631652368769122316) (lf 140200686117023) (lf 140200686117023)) (lf 7449976937) (lf 810743601377476654))) (node (node (node (lf 2617368583) (lf 6715398548333900709904) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994343) (lf 1135017069340753972) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 855774093315112996) (lf 1695823) (lf 1695823)) (lf 115457101795695841518534718)) (node (node (lf 81605370723237347941498886) (lf 7527046288075924013086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 32439284441139) (lf 954875284611039308) (lf 32439284441139) (lf 32439284441139)) (node (lf 1663131) (lf 1062977062656868412) (lf 1663131) (lf 1663131)) (lf 3522869)) (node (node (lf 1220745) (lf 819750793317302312) (lf 1220745) (lf 1220745)) (node (lf 138001528610987) (lf 134154579509308) (lf 138001528610987) (lf 138001528610987)) (lf 128108541542600) (lf 3506557)) (node (node (lf 57727112241189) (lf 1144024268058640428) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592305) (lf 792710504258076684) (lf 4362592305) (lf 4362592305)) (lf 7852679253) (lf 109964250497078))) (node (node (node (lf 1188972292932182022) (lf 9371756716550672252944) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 105015240155303) (lf 900825490804703286) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679561) (lf 1098969576328626214) (lf 1679561) (lf 1679561)) (lf 3252619)) (node (node (lf 7600842263877932630150) (lf 7084360459103108497438) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 1098994316682887176) (lf 29140480991253) (lf 29140480991253)) (lf 1925349) (lf 3547567)) (node (node (lf 10478164998019837231116) (lf 1135007169977434152) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 8389107771) (lf 6493893499862860808200) (lf 8389107771) (lf 8389107771)) (lf 16040943819) (lf 837759150552727568)) (node (node (lf 102816082665643) (lf 7822239238048180518958) (lf 102816082665643) (lf 102816082665643)) (node (lf 117111747322053) (lf 9003074034455920082956) (lf 117111747322053) (lf 117111747322053)) (lf 1135041811574325428) (lf 1135012670153392192)))) (node (node (node (node (lf 1597575) (lf 7526983229984559317008) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 9371873826633658515502) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 8707628896098669903892) (lf 15638012103) (lf 15638012103)) (lf 8523833459)) (node (node (lf 11476885643) (lf 9298023783451228373008) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9298023806540972556346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 855780690384879664) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473695)) (node (node (lf 9731940489) (lf 9297996769550045495326) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 950356289404665892) (lf 1499191) (lf 1499191)) (lf 6778560549) (lf 3391835)) (node (node (lf 1466531) (lf 954876376337989672) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 1071931485487333384) (lf 34638576148511) (lf 34638576148511)) (lf 8523735087) (lf 878307491057238046))) (node (node (node (lf 10000343173) (lf 1143993478645350416) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 7822257255745224917044) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 6494019616045590200356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 114852565098911132447113276)) (node (node (lf 918813498284261508) (lf 810734797835272222) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288670225) (lf 954873085050912832) (lf 3288670225) (lf 3288670225)) (node (lf 729173) (lf 855781789896507442) (lf 729173) (lf 729173)) (lf 3244331)) (node (node (lf 954862087049461892) (lf 7822347315643144585246) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581237) (lf 1062965522348212272) (lf 1581237) (lf 1581237)) (lf 16577798375) (lf 3375481)) (node (node (lf 88859811084653856798556166) (lf 7600896322462261133356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911243935) (lf 8560027917512914272268) (lf 105015911243935) (lf 105015911243935)) (lf 202317522370664) (lf 109964250431534))) (node (node (node (lf 13355786375) (lf 7600842263873569800208) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 9298077846437966217268) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197967) (lf 1098968476816998436) (lf 13893197967) (lf 13893197967)) (lf 17114783983)) (node (node (lf 87420906365063) (lf 9371720695450234617886) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816485367955) (lf 1144027568472571982) (lf 102816485367955) (lf 102816485367955)) (node (lf 8389369941) (lf 1099008059235991612) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 483355) (lf 1135002771930857512) (lf 483355) (lf 483355)) (node (lf 1126004372998078634) (lf 1098994320709419076) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15638249672) (lf 3408255)) (node (node (lf 26940786647049) (lf 9298086849239174463532) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581247) (lf 8707655913298387664908) (lf 1581247) (lf 1581247)) (lf 7852564533) (lf 109964250529850))) (node (node (node (lf 13490004103) (lf 7527091316375616405520) (lf 13490004103) (lf 13490004103)) (node (lf 131404458762415) (lf 9298023804341949300790) (lf 131404458762415) (lf 131404458762415)) (node (lf 113263389507728) (lf 7010555475006696325162) (lf 113263389507728) (lf 113263389507728)) (lf 3178761)) (node (node (lf 9346855575561) (lf 7822230222052832739358) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299813) (lf 950356287794053132) (lf 64325524299813) (lf 64325524299813)) (lf 1925351) (lf 3375437)) (node (node (lf 87421510402190) (lf 954865381221548072) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094074925) (lf 6493992579054663139336) (lf 4094074925) (lf 4094074925)) (lf 9224444023324234301610) (lf 864770297789153296)) (node (node (lf 6862972516324592599178) (lf 900822191732899886) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117111747289221) (lf 8707628892800135020558) (lf 117111747289221) (lf 117111747289221)) (lf 8523800631) (lf 112163609403468)))) (node (node (node (node (lf 1335443) (lf 9371657637358869921808) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 6863008549512073887796) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595131529) (lf 8781442893991406600212) (lf 128106595131529) (lf 128106595131529)) (lf 17114833147)) (node (node (lf 3020038157) (lf 1135017066924834832) (lf 3020038157) (lf 3020038157)) (node (lf 35737416622121) (lf 954873084648259642) (lf 35737416622121) (lf 35737416622121)) (node (lf 974937) (lf 1071953475719888944) (lf 974937) (lf 974937)) (lf 3195173)) (node (node (lf 3422724115) (lf 7600923336363444011038) (lf 3422724115) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 1098994318696153126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15638241445) (lf 3195235)) (node (node (lf 88255274378863047984037892) (lf 7084333445201925619756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638307647519) (lf 6493893502061884063756) (lf 34638307647519) (lf 34638307647519)) (lf 131407411798191) (lf 1134996726899245086))) (node (node (node (lf 11074117765) (lf 7084324422609508073488) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 7527136372163099492404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906480331) (lf 8707628904894762926116) (lf 15906480331) (lf 15906480331)) (lf 139105067245805)) (node (node (lf 918828891648401540) (lf 109961766305822) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526737) (lf 9298077853035035983936) (lf 97318524526737) (lf 97318524526737)) (node (lf 1007691) (lf 8707718984583891894322) (lf 1007691) (lf 1007691)) (lf 3457327)) (node (node (lf 1302679) (lf 810742494416699432) (lf 1302679) (lf 1302679)) (node (lf 34638710399019) (lf 1098994319501459506) (lf 34638710399019) (lf 34638710399019)) (lf 16040911047) (lf 3473785)) (node (node (lf 127005338427527) (lf 7527136367765052981292) (lf 127005338427527) (lf 127005338427527)) (node (lf 140200551833775) (lf 8560036924712169029644) (lf 140200551833775) (lf 140200551833775)) (lf 111830139851395719213236274) (lf 878304193998700596))) (node (node (node (lf 11208417415) (lf 6715425569931664982032) (lf 11208417415) (lf 11208417415)) (node (lf 34637770711055) (lf 9371900851529957670964) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717199) (lf 6494019617145101828134) (lf 131405532717199) (lf 131405532717199)) (lf 1148555360443678910)) (node (node (lf 113811198713999) (lf 7084333437505344225310) (lf 113811198713999) (lf 113811198713999)) (node (lf 6863008549520194945170) (lf 7822347340931912024140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1024093) (lf 9003083094431732973676) (lf 1024093) (lf 1024093)) (lf 3522875)) (node (node (lf 12550660251) (lf 864790088797028392) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 1099008065611399276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7449960491) (lf 3539327)) (node (node (lf 10920940892388331929608) (lf 6862999539014284247086) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 614467) (lf 855760899175579660) (lf 614467) (lf 614467)) (lf 139104664576181) (lf 109964049014848))) (node (node (node (lf 900799099506311300) (lf 9371765723749927010320) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971431) (lf 1135017069474971702) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728707) (lf 9002803834970951778346) (lf 1728707) (lf 1728707)) (lf 3162383)) (node (node (lf 26939175854089) (lf 7084369466302363254814) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716799950764785684) (lf 1098994316951322636) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1990891) (lf 3359055)) (node (node (lf 855771350710796430) (lf 927847081589604392) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 8560036922513145774088) (lf 1564735) (lf 1564735)) (lf 7315497005) (lf 109964250185744)) (node (node (lf 8633913991695749628042) (lf 9297996778346138517550) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8412670172895966150788) (lf 8707655914397899292686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17114783927) (lf 139651400097918))))))
set_option maxRecDepth 524288 in
private def p21554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15343a389b106de26f441f82cb056e326c465846f0aad26fe23a8556919720fc4e189bf0b1e02ec2bd80a117ad1d1e3a38dab119537162fa86088e8f20e4334470b8e721812169c5f30c2612dc2e986090e721d24385874705a5370e67f83d2933f06cc63148398cc2267c41c8363104206146e1875308ea212a6b2cd6507a5370e4cf883906c620843a989ce9b830ef40be47538c360e1c6dc87530eaa1b946dfc2b507a536e627185f30c9120e64cf8839030a20f423a89b29b4b134432146958dde1a526b3c13f00fa05425fec60d0e6e1d5427187530c91271630d84e3073217dc32446d99ace1b621abc61b07320d5a4cfc99f119736e4465499f933e19844e249c18bea18324cfc13f107226c441085f30a9a26f441f82cb056e36943a987550e4a16ec2cb8595133e270423480e908ca155c5fe80bb01f22f526d2c61b09c61924323837f073616540be8da5133d02be0578022891b11e424648399072060c6dc88389b7b16f46ddc73b0e7a1ca26dcc181137a20fa338c0050e3619c22f2c5e51b2136de0a88143067136d62588150907320e44658db5030a20226dac47511991cae30685950e561cfa388c71d0e2135de02e80ee8dff1d5437f42d58c420b524d4c035016920e64d4815f104204fc6b0866102ee0dfc1db82b51aee061441c4d779ada35dc19c4839907215344258db389c617cc6d94d77827e057c310811101a6054418883050c860d740ca8d76935326a441049bd88ea26f24d4cd6d1ac219844d4837f076e27142fa899f09c60a8c2a68db38b2e16ec3268db19aea1c926d7c4a1093e0c826d6c479096e04ac2ec84d9091d357623e8d5c8e5716ec248c72d0e550fc61f884909b570eec6b04da983660c826d3c75b0d7f1cb435f4da581d227026d1c6091b3b36743a34da1928e18226cfc12f004516be26b85ae9b3b1d2439c4d9b8d261c743a745af8c2617cc23c84b70ba616ba6ccc6150baa365e1b586329b2b11e42e9848e892b11f42f2849499cf116c07845af891e1c2c38887490e3a1ce43ab874f0c0a191c2d7862e928f1c1c39c494580f201cc01148219042251c19a8944929b0c74369c3450da6252e3a486d89293184c6b94943806a02e2368c7550da124fe6ba87368ddb1bbc37648b38eb61c163968704904324fc41088b2928317d467348218302208218dc4b705a7137c23c85d30c6605a4247412186360c8409082d2927f25046ca893f0cca253249fc5f509c6199c4a5861309be04fc6c6894307320dbc32487530eae1d543a487450db218cc1ab85cd0ba6252449f4357859e0d5a6cac945128f0614410c9471041364e1dd8ce8929325246c8c47d026a12524a3c475128d363e04780229b1b0eac67446d58e7a1b526b2cd650ea5362e24086230b95154e28c85529b1318941dd865e9b0f11f424a4d858a32162a6c1c47d092136060a3840b096916762ce85a10a1135fe30a83650c6535f61678cb685ab0b541ac4d7b82ba034c0bb4d79827a05040114d778ad607ea6bac7550ea535ce27185f7074619226b8c7490e8d35be3a5848f0e1b1cf43864d6d876605246744d6b89c6184c6b186491ad31d1c6b3c7490ead1a6638e86988d1b1d243464d658eaa1b926b1c6130c65358609f8ce89abf05740bc419f8066067a6aec3ef09251a9e03686a70e8219da2a2c5450a8612d26adc5710b4d34b60c985451a5935260c98339065e12d42a28d489ab30c442f44d57811a02d26aac56b011a08d40fe40bf812e134a05dc0bb001202fa6a9c5270bd135462b282449a9f157c12e808503d53536138853b1a31352e042825703d5352603081c49a8f0f2c19c4d458a321aaa6a1cd150d39350628c858d09ee154269fc4f109fe1632221c0bd0886134a69ec3d504ea0b2269dc3d5059134e627c84f10aa134de1ee848907d934d628c8d209a67196c3344d318a321542697c51b0aa134b603081c69a57058c0b080229a531adc33780f28cd719ac00241c984fa016c0fd84f70391346e29a8d1a9a4f1a9c3a086c105753496292858a9a4715cc2694d218a76154268fc05d09690ffe1f083fe9a3b018425a4d1b8cb6169a68cc05b0389345e0e081c3002213dc0ff471f8a52064418781a889d713ac35487430e3d34563a086a69a270644023852b03591aae29a85508cdf19bc35547218d7619ce27586730e4134461f1805d08c214fc20945698b12159e2b3856909a51ad63a186b49a1706441338d11035613b42778d0a9a23001c00481c509ee07ea687c3e1008e14ac1fe46b38e821aca686c56b0b19342e0e2801103f51bce39a86f29a130644023852b0355341e01f80b48d431cd435045918aea02640fe458f8b1e13bc2c840f3831a013c12b81b681e303c400880f29a0b013429881b69a0702642694d01812615ac0ff4cff8e761cf437445598a9a22fa2abc55909da155a67ec47d09692dee0e981cb16f533ee13f8cf98ae216a267bc57303f533d62b685a499db33b40bf856f82ba008a2b6c56f0ada134a383c7490e151a3e386873d0d1d19d633a870699e71884678c1ef06b533be31086428b5b15c40ff45ab8b5a13dc2d5435782ae0da41a2435586ae13441aa4ced828a056c0bf4ceb8a36153a2c1c5830b0a1422674c15f02f1339e167831c811f022c04784d299cb048c1714ce38312067a670c03d016d) (ReplayFast.packedGroup 6 0x3a960478e8301693a8e2a6860a9d4317643054e9f8a4a06a274ec03d026d3a6e26e80a502dd14de29b860296f717cc5bd40e381ce038c0114e9980823a5e04480b69d2b023405b4e938086011c2494a5789de16a24d2c9a50afa15ec4d149a594ae15fc4d24e8d832e06541aa87bc944b136c7464451897e1142511ca2508de288a748c47514a13a3e23288689d1b184c2bd84271bda1d5c37c8d71086a37fc3174e1b884e165421c8e1b0c8d3a2e2e28e898a4217a2743c1ef047d3a1600380b69d0700f402084928adf39dc2b74df786b637dc1aa456f81a6051e73b817d02f6051c2b740d581aa03640114e49807e3922740c6150c6539fe04480ee9cfb057c0bd4e7b80160b8a73cc4ff0bd939de0ad814502f10c76176831c9ceb1a941f54d0582b63412369c203192905660ac836b0c2a1b4a739c1451b1918263048d9d0c711b362ec8dad02560da416786cc9ce30d5c36c89c49cdf00d405b4e6d884e114a735c1ef06a925062e482e28da70b3c1cb86d312812b9e5738599143539a62cb85951429399e1238d010479399627184e11155398e1d6817c8c1712dc305848e9cc3185472fc57b0c69250609c839712813976262874e8d9b1b3417f4e5b8bea17cc5464da38baa368a72ace551cba396c63a8223178139761018219042e2f1272dc20b041a2f3a72ace5518822ec41088c369cab39545d7821d18753966101821b042e322272bc20b041e327272ac207040a2ed2729cca117b6084463f4e51808606be29481ae9c9f393c1d2839b11f9393e46d839d13d13936725839907462372725c39f072a0e8448c4417882e12d229cc5390a6e12d2387c4d508721c3c2474e498a4a08ec0d74e478be617d443f4e458bb213546fc4e439196358a720c5d910d935be3098d6f0c9138fe2f985f5151538f61ac8cf706a938ee00481fa9c7307cc2844e37896e174c26b8df88d9b1c443664e358ba628aa6d1cda31b3138ce4368475149d38c62e986089c5f165c3264e2d8552165c2dd41c981260722715c57b087134962b58d249c53186c1cd86489c4f02340fd4e2587ca134a6f5c39b1bd50b560af82d49c4717cc3044d978c2a365a371c53b000e071a352c6e30d49388629183fc9c3f057407181769c0716543098d751c06192c060837f02f9387620984b49c371bf43ae4e198bb6385e095837b185933ae28d8ceb1c2b13e42f446df868a1b7c3a84e138b8617a2708c0890169383e312865e9c1b12fc21c4e0b850a33e2704c4b302a1381e07080e50045172e16e85ca9b9f17dc6e74e058a560ffa701cd750dfe184c2ca8647094a1152700c5650b1937fe1f385cd1b0537f61e081789bf71c143ad864c9bf336842474df78b9233926f1cde30eb537d622888b30c8d37ce04480b89be313342264def8bfe0f0432f4ded8c2637a62f98de88d2f1c1434b4deb8b2e192a253c4a70c1137a62ca86469bcf00f405a4de5897e191a6f1c70508a53786309856d8be6191a22fc56d08be10aa6efc03b07f53776290858a9bb7010405e4dd98e2a1832387c6fb0e1d375e36889409bab1154459864a9ba711442db86758cea1cba6e8c5f31b9f184c3244dcd899e118a6e5c17702be0f126a5c57b0b7117be29383fc8bd717bc27885ea9a2f143c6714d05828a049a5bdc61b0c911d5628e83fc8e93137c30a836f0c651d0e023852b035d1d0621384508e7b1bfc228473b808a0ff239ac59707421932399c43f09a51cb601b803b09251c7602b84b4833f145c0cf471b832a345a0e4c19503911c660c58d4a8e2f07445bd46ef83aa34120dbc18b036d06ee0c581ba836b062c0da41eb831a07aa0f4c18d03d107b60c681ec87d70f741f543ed87ba0fb20d0c1890341123e23c848e891711e4245464989c619220b9c4e502e5192e271864a8c8f138c323464f89c6193a22ac4e108a91146270845088a71384229419d8312067236fc6ef0dbd1b3e37786ce898b1c7426246898e3a1a22349c71d0d25001639a80048cf71cd433d469f8e861a7a37dc72d0df51af639686bc8d0f1cb434346b18e5a1ac238ac73d0e751b2e39e86ca8cdb1d2433646f98e921be2364c7490d9116fe3aa85be8deb1d5438a46d78eaa1b5a371c6e30de91a1638d86848cfb1c6c33e466b8e8219aa370c7410dc119fe3a0867e8b7f1ccc2df44c58e32131238ac715098919b638b84c4800b19b400241b98a62062c0dc4d8b827e05e2326c4e30c99353e0c68d4e9a33064c68c4d01832a340267dc54119f533de0ca8cf68b5b06542d641af832206ba0d6c19103590fe61f083f88b9712042e541278906049a0d4c191035106ae0c881aa834f06440d341c78326071a0fbc19503ed07160c981c48387064c0e141c183260702249c47d0925125e23e849688570f9421543fb87c20fea1fec3e107f9104e1f1841283ff06540ff41f9832a07e20fec19503f907ee0ca81fa85cb065c17242e3832e0b8a16fc19705bd0b860cb82e099cb065c67245f98bf2362a6aac1951aa935360c98d4c8b2306542c84d0b845a342a6e4c13d02a1102620484b49b8f036c0af83b702f535be49f860887e311f42f083f09387122459c483f8bb620fa4dec2b70b7526c63a786fd8e3a1bf241fc47909be0dec41f48cb8e221d3a41fc633025635ba305c9470c15034e06980d700451d1e41c89c31042)) (q (ReplayFast.packedGroup 6 0x335c65a821718b917be6c385ef0925028e2bf82b301462f5a605c09903fd12e666d8171181510ee0c88195047910de21b84b908753d962a685bc9ec715344c54c35986a1d327b0c54d12c11d5620d87549ebf266c15b88ae9b2b12dc6ca4f5d8a323d546984f5b88ae134a7acc52503593d5e2b585889eab13dc2c44f5388da10aa7a8cf491d113c1e783839d074621c27a7c5f50be625c27a6c4ef09fe179a7a5c2ad195d3d2627884ff0b113d1e2b581f89e8b07c41ad4f438a5206b2148c1ef052128a62e985d51451122e1ce8b7a885f35c438384db096e174c245842f09a93d0629485e89e7f0d5419282909e7b1894681835a885f10bc3174e7989de39e279dc5cd0c853ce639681509e6f0ad415c88349e6b367424f4f33854e0e0c2cc83d30b761bae24886ea9e6315344164edb87160e14536473d9db61cf448c4f2f86e617543194f2d8b3239b433a8d4a9cdb16647364f2b800e002407542af856a0abc4104dbd9b7a1832706c2b50562208225dc4bb0c69192639287271aea1be432484bb89763832794c5d51e4f15ec3184f258b7a1cbe37e872e8c0b18146ce862e997f311c6fe8c7c991f17d42f98a7897ef2fdc2ea85d314852fde52285d915912fc66018bf104162fda641cc83191e32fc1a08cc699073c94644833d19053c961a1833f197102b61f1847f0969029e05380ad004537260978dc89e4709cc137865e9e430b5c78d4f1f895a05425edcbdb09122e9a78dc13d024d395e0a080629947328c1e783cd1957326465084891831328e61283d11956306c2448ca2984b3094661848919911cf61c28e568e57014c01a807e8c1f1d5c4a5834489ab11e426a866c8c0f165403785bb093a1cf439240719cda19d42dd406f8be61caa000c06f000201c224fc607093e183a78cc5f31167165432688b31cd93c5e0a0807702a1244e2ca89129db30edc6744eb38be6186c2ca8df486c30d8415883d29b8305246e044eb89d606da730c4fd0326065428185a50521395e1c083871215329e7598ca69ca3136c73041bf832606fa727c38d1db1393628d86aa8e6b17dc39a4145828a05da6fec2031cad16fe72786451c9911ee23d85be96ef02345bb4da18072069a16ac1491bf9067e1d982d4831306240cf45af89c616ba6c6c13f1b19192e1898e508bf3186c1c38db885b30b642fc44518b2a11443254c35892216f25c5c5d31b42122a22fc4d3012a117a3fbc15f02ed1e1e1b28e608ed3199c1f0850509e63c7c3fb87690302199c78b878707c2360c27287851716199461a4b8b89be2e2c6f6816919bf1d5c6b88d628ed311943fb84690cce3c5c78c87f70ed21e1e1f08d830ba606043c3476989e613ec2a7857b0ed233743d6c54d0f591fde3b486670cca11b423984751e361fdc1f08cdf1e42360c3fd4f2189e60f842828f1f8bce17a478ec1350925337e28284f3090a179c2bd84fb0a0216943ff87f90ba6165466f4f1b88ea1ff278cc1810f053c5e0c0878c9e2b0f8428284f30926360c09a85e88ed313cc27d86670a021624237854f001e005c23983371e2a0f6c19a81ad038e1c5c0c087689e2b003c00b807e986b06043c84b8b8b5e1e1a5bfc5a708c51c5e5b98b8b0e2e30d40eb8b7e9e27066475882251d710d361a684d29e231a540b746d38da6312a787c47f07c63c362ff8f0c97172dcc5c58c45039a319a786c14309690c260f7823f06120d5231cc2b31e1918c631884bb0c713c362be85b89d83024c2b88ec09e17004405a4f099302174c4c14f07911a0e5c43f4f05832e06541ae4f038aee1422377c18b0ddd3c060ca81fd0a02008a75ac03f1d693bfe28f8efd807e06aa77dc3290a76070a77cc51f1def00e40d54ef580da19f43514ef389ee1632778c541038d3bbe210807e837f13ec0df80229ddb14ec0e34eeb83022262769ced312493ba61ce8a629dcf01540e34ee58aba07aa771c54103853b8602d81c0818b281c06288529dbf01540e24edd80aa070231bc637118e0e7c4b84637874a0e8445c45618ac2158c72e86369db70e4c1c6838711f93b661d1839912193b5e0b880cc9dab01347674ed3872e2a62768c0f5016d098602782611d9f14cc0db4ecd811203b2765c98306de25ca764c05301d93b1e2a08d189d8b024c13e81fa9d8700b46714ec1850a07ea75fc5c505c53a5e01a810d1d2d3af62b285889bd7186c6f549ed93da27144fd4ebb80f204cc0a84ea7979e31041138c9c98f700ec28e841f07f92df62b58525046616325bbc231007e02f25b9cb7703b2074c0ee8b7296ef2ddc0ed81cf16f92dde7538b76987b31241118bda987330e46438c510406326a61ccc39040a085c61e4c39988a082c63d4bc38ae2389a5dbcbb718a22f8c10c8c9a976f2f0c5ea8217176d2f0e111821d18892ece5d98c391902088c5e14c39841608345ee4bb39872312c1088bb29d633aec7588bc5041e2ed2758c2151d613aee5f28c53041a322275cceb90422088c61f4eb99796082c5dc4eb7839e074c6204ca7907a02844da4c4398ee310c1058c9698b3329c75b8c59043e313a75bc2170436331a653cc43194e089464b4eb58a4a06aa4adc54d12b53ace052809f11091b3e2ec86ce9d63089c61d4eaf807e069a756c34317bd3aae00680b48d9f36b409587130d9e0c02754c26d0ae207e2753c1d51861) (q (ReplayFast.packedGroup 6 0x157617582f918990bee6068c0f05da304217ac2ef18420bc461642ef85f60bd41778cbc8a2314440d0869d0d66157438c46bb9d623ae41148213175d1abe35786bb000706dc00181eaa03314742aa50179aea1bfc2ca845502e2114280ac7571ae23942809c0531cfd4046088815b02ed403e0a080d702ed02e600e800f01710c2e1858ce4a01b0adc15a8852a00f00248034f11800e004c09b8f168e273c44389500b9eba091a804c59508a93976728842708f23972803c0931fbd4016462857b1181400e1bd8e36a003344c7ffc1ad0a3e108a71bc5d51c6d3ff61518c649ff71d24718c74b0e2a38c27d8c1911f6206b27fcc0391fef147c0d64ff5812607da7f9c48308fa04da79cc1331e713dce1898f729fbb012c01280f700d93a9e7538fdc9fe30e645fe4fef8ae607f222ac6ff1aea11527f6c1b304c93fae1878f429fd3013c12881b69d4f3fa4753821704322f92753cfe917ae088c7534fe9844a089c10d8bce9fbb3fa47ee8bb104523a9a7eec21f1fb93fa66238bb9043a314a7f3c5451c393f962fb83209fc70e447174dcb827e372c7f04de58bea36a222ac45508a612946f24fe1827e05f2752c00b000e0b8c27c81c6850f0ca414341e9810a07a2143c287038115d62ba81fa8e7b165454c45dd8bba1cf2743c1611d0d1cae086872a828b056c0a24c0b8aea302a2b0c55d0ac11e1e23e8ea48aef136c3c34429885215da1c7c38f109d383e1dc8e0e9fbf090c7ac823c9fbb08845da4fdb8bb60de27ecc1ef057e090a7ebc48309020b8a228c64d094a11427eac57d0c693f4e29e86029fa32a446cc8a3e9e7717644f24e2588fe389274dccd7191a08246504e8785b63c6a722c8970bca22526c7c5870c8525be5148a890bb228aa1fbc3f709251f862a6896e873b11cc1ce47dd8bb236b43838739093d10162e68cee873b0e740c184bf0cc211d455d8ab3156e11b42f984b7156a16542028a6f074619343ac8715138225ea30bc4ad0282363a202c4b70be60ccc7228a3c873b0e7425f81831fa213943308475191e2aec55987dd0fc229bc23683a302722ad46fd8f1902aa13742ca8427093a128c2018405019619343ab87590cda1c5436a86190c2e37144e083210bae13aa6e9c2a31b651ca615f8e86881b103425a470386ee3a6a1cec1431d7612fc0c185e50cc211d455d8ab312f611b42f9854d156a1654213839d093a1d046fa8dd30e0618442bc87151e763e721cec97b0a9a181c1518a03055a1d1c14c8595073a1ca454785790c4207bc3218f43047d3f462f28475147937ee2ca8dfb0e8139160958e449f9f0afc3a34fcd94820da45494faf86da1d1a4e0c54d1381148e09e812d02a10ffe29183fe87170e2c7d74bfd8be62ff2790c12d1e413f2e15f8fc983de0a3a024c13300913ede15f8fb69f8f065c0c983309db709e47c845dd87263b6a2e5c5dd0b953f160e88ed49ea70ad42a68f52928f065c0ca8354897f060c25f860988ea2ae225fc473030612fc23a8ab286371d5c3838d71063512fe23a84bf128e060c2bd860914dd12fe25f81831f1b11d455b4e379c6e3e724a3c1831f1a11d42e9897b066628f46d689471f393e3625f8183130215341998bf71486127c1bd8e378e7235c479444bf830611d455984750306136c71b857b1f1a28f41bd84bf0e723e744bd4f8d88ea11b455a8427026a25ec249854d093e0f9c7c64e378b9a17546c38135147918262fa84b70ba6137c30481691c6d3f0e14a805b038d3f066e480229b5304e41cf8da89f7f148c2908d829f7b17546e246058c2617cc3024fbb89ee162a34ac4f50b150de61bc86949f73014c0114d7f896e135c2e98dc51b3a35fa7dbc1ef04793c860b08f209f6b0a9c15c885a9f67174c6bf4fb189e6008a7d7c38f13d13eb61dc8e6a9c6312dc71846958afa18c2348ce83016d01261f9872d1d063a4c02444bb8d221a5437d8751097516762ce8f909b2b135c6ca4f539b86127a4c3c54d130d0fd61fa8d828ceb16ec33a84549bff11cc7a94d538926354c6c344bf8df235c425f8dff0c6112fe26d8635097e10d27d5c4910e99129e25084a69f5304a40a84ee987463ba27d3c54d12f53e962a689749f470dcc79444098c0210227d0c5ff076a383a7cfc5f50c11178e2f185df0a11098e6d382629f2f343c7cb83fc9f3b153424f4f9b8aea10aa253c715094d3e662bd857f1091278e2ea85d313c53e5e291823e9ef317547bc4f9587ce10da7c9ce830bdd3e462ff83bf0cbd3e3e251866c9f1b1ce437c84349f17046408782948d4f1bbc2f0c04d0d4d16162f085850c8537662a687288d2f032c0b986971cd91ca62db8dd30e5212946ec4dbb893e36ec2db4f89884e1bfc37a8f8789461d027c2c4f50a0e17a27c1c45b02393e0601f8f429c2b13b470a46df8dbe365a7bfc4f30a0a17a27bec545038d3d562768f549ef713ec28286030159153e27984fb0a9d3de62e98a5e96ff13ec1f1850107ca2dfa6fcc4b71bf13dde0448e0496f70dfc5bd4e0580a603aa023c0471c09135621384d50ead0e762f9861b073a2ff27bac30d1ee7010c0d6434b8842155a0c7c18d031e0d2a680c2811a013dc604480ea9edf13bc27886288247048c1724f6d8c0217ec2c14f6b89ea140c2c64f699a1e360a2e0c5c10bd213b43014f678382070c02f854499b7) (ReplayFast.packedGroup 6 0xd5c41e8747030a20f43a38183108a36ac6b087f71ada0dfc060847508de210c425883b0bee22cc36c483d9b1a20f4420884588ea2022420c46f1b1a20f4467866711aa11a433288d1094a235a41ec4e50cce11bc23a81811086212426e81550cca212c36c86df8c2617cc2138ded0b2a272c6fa4357885e0d5c42044a58c26136c2bd84270b2a1b7c25281070dee10e21abc665107a11bc23a80bb0cce0d5c4dd89b9136a329c26f857b0c260cd44d384690bee386c4db43578302199c237884508d223344e989d5119e274409f83350b2a380c4d6874507320d5c3a489a30b9a3642466c46902ae11bc333858f09ba23344ed89d71357138c30d89a1884e16544e6856c908b055c23786670b1e11a442284dd119a276c4eb89d909c6186c2138479066a13144d7875d13892336050857b06de2f92422c46f13aa274419a8595135a0e641ab8337134520f623a883d08d2199c23788cd08ea210c4258849144a2112466c1570cce11bc23a8843109621244228e6502a6137430d836f1cb9210621784750e8e11bc0c28843107a13740ab8c21119a1984420884a919b20f442188490b1e3e64728861516922d143a784c5084e1b62420cc210e8e17e43ab8d711ca220e4424442f885e1d1c4d089cf09c626ac4e384dd030a210423688cd139226cc21385f90c36055c4e6ceb313973e3c3ab48cd8be60e744668d610fee11b41bf80c1116627224d5c42f13561d1a4d0c42f0e8e26844e389ab88e626aa4d0c661139a10bc3a38183119a36ac4d989a10e8a18540ab837509be10b42bd858f16922d1437a8185084e210423689c893570614420442f8cce273421788cd0cca36344e789b313421d146ba89c5066a26aa4d0c4df0e9236642e685d3134236444e5442f885e19944e7442f8cce27347a2842f13913d162368f44885f184c0aa84e51bda1d5c0c0884108e6271c2178a251395347625b85d31f3d1b662348844835f3a4c0d7464f9a3a3f9a1abc5f70c360d5c36c864e861717141854fbb811233821f5c02b07d50fee02283fa9f5f04fc7318f391ef6381a7b9c01d004205947124f5b8bea3a827a6c18102a53d160c088409d4304ac26c8ea09afb0e046be4755888e1d5279dc4b5065e3df269bc119059519ae0c68085009619aa676c0311a6d2b4e7038cec88f72b4c79d42d18bea1744168847a95a711d45694f3b830a229a352c51707da1a940c44f0385aa13446f74dd581b637022cdc59b1ba93b6e36a8dae9adf174c2f98d6e9d732ccc3168b3888bf0edc6b0417b9b260eec31284b308be05ea4d8c9b10c693ac6260870e9b37366c0b74e63827e398a74cc13f1af640444a24e41888e3a62706c45b0b5537f62948f7287d714341f5465f82be18941dd835a800714cc2af8259000503ce68a86b301e613a438c44b1878603a432f84cd09a2118c258817e9baf3f5c2694da99caa08f43a34d779c0e0a0473b4cf380b609f40e045918bb237e205fc5910ad602fc0fe49bd8a9a26f24a6c08b016d1b6e46d8cf2897b04fc0bb44a78306203a1a2c6150baa0dcc16785f5068a12f47978da30e8a12846eb43458bea0d144a684a70db535ae7068747055a0acc4154cf399e623e25c7cbd902062e3a6a4c09501dd236e2ea85d912710e2e1c58d4911fa0e0c46d4d4987020e2446e4d2981fa03e45b34cf38ba623da488c57b12211c760a0871c87170e141c54b6f842a30da4f5c4ed1f75278e7a68ddc913b22740a948cb8832015c20948af96de040c5cf48ad8ba6175447b48a993c63cec50c48a393ea237c1cb89ea8c2f04f430b489d8ba6390244ac1751eb521ee0608dca90d721ac72c8dfd18e921ae6208c53041230ea42cc5d30e92232c6ca484782ba05da419c0231a563d12230c46101e1206e7b3832d1a911fde09f87f68dbf16543098d4b0e4a129637f8d750e821294323415390d621ec0a988950dbe363440d8667115a199445789490eba1a643ac86d50eae35c430983a3027217d40aa81730182222442388331b523f9442c81b107520af47e4488989be0df47ea46df82a6225419b86df10d7054c19a88948dbf21ac4448153112a21ec0ab83690cce199445688af0c2a183e1cc82cf0c1e27121b2c15f19e5054e0a981831035054e1b288af0dbe21ec1c684e30bea2274694815302be22242fc861b0eba11bc23488a3115213742138dfb09461312694c6df10f60e3444e846f08d204fc45188a902ee030478c4cf3876e33ca1b2c6df0cc222b41b28dab1111117e22f865e8dbf35b444483630dbe22b433088af0bf20e1c694875e8dbf35b44448363029218ac36f8859077a37040bc84d1066621ac2f585d519920e1c1e788af1db6328236fc4df1ada22241b182490706116445785f31ad61754199886a88b305242ff83c105aa3f846af84cb096a11646bb436590f60e041b286df114615dc3a88d298dda0f4c15a88328dbf11bc44e436b8c2a0b3c1b586de8ce319c435c472d8e5a17ba626c6130c8d308e05580b3004530861b18fae982334a438c4c0d84fa14ec68c4bb588fe120426384c91e051636100858c8abb105c2ab4511865a017a20fc1430811017e69681c700be12d217bc41f20310bd6107851085e702d4045817685df0044004807e85d30bcc17782f505ee0ba461142fb82ce05a45da42f385f6157462b82f31895)))) (q (q (ReplayFast.packedGroup 6 0xffe5888b5f09122d521fcc5e108350cf63168b5c85db074c1fc42eb848e0d5a0dac24306ad06660b58198833b14cc0da419982ce2c32082c105162a0664186819c8473106c12981d11a4d066611c8af5020a2c5401f8ff703322c840828b151c922cb42da8b2a8517122452e4239813a06640828b150472010c7ef876884730a2c5924199820a2c5426584c90902120c0cc830305ca0b8c191835a8333041458a8199164a08dc57a8239061a0a2e0b68b088473041458a8199164a2c8c14584c909960d7411c8b2d046e2bd42638d13165211342198a3306c60cf451f83d5164d0a2e0828b1505d60bb45848dfd166106660cc81050ed22c520cccf1f020a2c5401c84cb099211f47f58b31029e2c240cc8ef71b423424292830316522cb43218b2506ba12243168aad06da0d5a0ccc105162a053c5848237051504160cc8b09029e04121fcc5311fd100ee01d83fe8517059c57a419d961206660b48b24820b2bb41fc8b210052075c0ce86a30cfa26e40cc89b71606041411e810f021220b2082c3f916422bb40eb8029033a1a8c33e89b716060a2c25484230ff600a459081d7033a1a8c33e8af5020a0002145cb21137206641458b2f090e11a423a823d0052075c0ce869d1a2a0a2c597841b163614ec351867d136e2c0c02d81c70652132c256808902f203b2243c48716410a2e0eb8029033a1a8c33e89b716060a2c58d804d021201b2243c02903ae067434e8d1508362c6c29d85530b622cb220dc2531f890fe61ed829915da132c26484c708fa12a425584ad07f20b2439181db039a2cac58d81930a763534791827304de155c69a8bb5160605dc2318b270836146c07e817116522cc40a9881f1032121c03747238052067434e86a31a2a19f44dd8b03009603f4034419d93720804671819d0a2a143c1738b310e462caa4ddc24904f209c45978ed516350fe607a8aed022611d42398b0300960fe40ed855716550fe601489b9040211f44dd86a319c6062428583f9165126ee33e8068937326ec4dc8357138e34dc57a49c784462c924ddc3db13711c8e240847d0e4526e65908b25042e0d5a4dbc04b01fe01b24dac03d1fe512c612884b088ff00d423f848301123ee24d9c6ad0d0a033a4d7c20517c926b64d689af1782084c5e749af8452085463a49ad97ae31f41088c9c934f269c10c8221040e30fa4d3c9a71772080c5e549a78412086c5d749a39a1e37f46c148d7830224e223dc47b1581005e00b801d01d5228e290824488bb12a422e84d29007169c6ad8d508e47146c2f6434f8cde1c8a1a6c34f06991ede5ed8bd28a23008423487b6896712cc28848018716228a3ffc089200d1e6615487988f2f135c3cb45178066145a36cc28d0db11a9601986a48ecb08243b247fd846634923fdc10f1c81189e0868f768a27144c67645cb8c4e172a3fccb7f00411fc623680208faf00e47f547d5846e3bfa3d6c23b1d69026604c8f9a8aeb02642ba42a588ca008214dc2a505361d1a3d3c27d1a3213dc76244e189c23e223cdc3b11e7d1e660638f2c8f2f12dc5c545fb82c63cf22e5c5fb0b950e4e1c98ee88f0704fc75d856e8edb00d470845178a2e39d40c4476980860c340d3428b85163b1a3b2c24b010a3b9236cc65b1c19139e0ca8e7709aa3c040fb801701ca051a26ac195001200740498146897f01ec0a844b18396040415d86c50d4219bc67184e71fd112be73b817f808604dc6898feb1b0502b62d1813f078603a4258817f095e3732010c02109aa02b40c18181097e1de2282c5cd0ba61b640a944d589aa008433387f889ab060c01040ad8ed20086010813f015a1d940108dab015b008426a80ad0faa1f5c23a81850ee102b609f80ad0a0a13ec33283350c050c4e6c1831309251d966b68f7a87c336242598d92804300843cb81850eca11d43cc40218042199c3d0402180421e6c1f08d8309261414279862b1ab1008633387a1004219943d3831b8c260c6c6f6456d8c3637a226ac4d50a0a199c19d8501066a19943148f7b027e3dca2a7ce311f6513562a784750a9e15b401087ad02ae06143b684e10f2211bc30d85f909aa1e0a3b6cf0f0cc21db46bf878c8f5b15b43d687cf830a054a3d6cf150a9e055c2b683630042138428084fb030a198423785a50f221e0c30d85f90b2a109c26e8757169619b22a7c56d0a9e198478a83e308fe3c3433087fd0f9e35fc3fd454f8ada140427d85a50a9e00843ff859506c61eb4668456d900215b409f80ad0cc217c43f88f150fda1f0e2e98ffa8adb1f0c2b6877890031e5c3fcc7c303021de23f4c4930c96360a3e1c4750fc51c2e3198d710e1515b601087f50b2a186c2b687e30eae140427d85a501ea1384007801d02ae11bc3f280b7084e028426e8afd0cd91aee78986ba8f0b18842f3402180421fa40c287f908ea1e122f3c15f1c49008601086671005008619b862b1e2a141427985e71002174c00780210f8604dc70b48d5899212d2468cac70b322832397c2711a311c062bd84db084e1cbc22987010dfe1be43928439020e16e2397c57b09b603e40808d4b0e5e10e2466c447016d21261b78e50908b2e1c421c10116e121060448e851cfd20f671e81fb09fe0b8a375c6eb0b7120ee09584d90be6164236cc135092d11461e180db81b63f82217cd750dfe16542284357885e) (q (ReplayFast.packedGroup 6 0x293c57e8729144a2922394c96314a615ec584462f88ea11cc17387830e521d1c3338ad115da11b4317898706f6333a317c5d50c26136c512862f0e961c547ce89888f0711d4239846d0e8e1ca42bd89870af61754309849f0e6e35d46f48acc8e8f0cd4332847508e60b9c57e866715a21ca457a8aed0fe211f41ed8783139a2c442bd874713aa2a1449a8717047e05647b381ef154d2c464c78b098a9a32bc5cd81d718b527562be857b13a92c0e197832d0c9d2b4667582e10c450c7630985f702720e8c6b987570eb235c436a862f063a18d2394c4730cce11d43948ad095bb026426947298cce11d44c6847508e60b9c57e85570cce2b745508aed0a9a1ca458183570afe066c62d4b0388ea155c23e82c3048e045c19a8f670e2d2bf674989a31e86361a394c4750aae11cc1608afd06ae3f6439489a31f252bf62bf8f4a95bb0cec23a866708e619942368add15412bd627a8f850c451e0e1eb878295bb055c56e8ad115aa2686271861b09ba2682576cf511f7e188a22ec05d0952134c22e8d48946706540cb83a906a9276e4ed87d906ea1f4a4edc36f06c61fba4e8c9d313a1276617182e893af00fc7fb49d386ea0d8c51c49d1945e0dbc52249b193623a724e7c9cf13a2085c10c8be893a330f465049cf98ae312410e8bba939b053c39641c7838e001c00880bc939718841ae486b90d6272c4e68205043e30fa4e6cc47042630da4e5c86b1cb2089465f49c9811a07f24e3cc2f18620814619420b841631841018c628417085c1058c5e9377394c4dd8be9040e32324ddc21d040a2f324dcc9b903a607445b549b996c607745df49af96ce2ef40ea8bd4935b26b44dc89bb040e26ba4ddc9b9191208745e549b9843e08841048bc49363006400580bc934f11f42694703801a007c09b468f825636b43478702932b165c64849418026001c09b47138e2636b23a1ce07028d0bce01a876d05e5083e4d3820e83ef07dc7fa809702ed15d61cc83a311d9089e3a181af1b05083e2ba820f044e2dba107cbb1041e2f02221c44313be0e644ee444387360e8450f41258016049422145fd8032002c05a45a18b4217f470740ef80a603c4077815d1b15236e2a28ede9193031c73645b98e4a16e2451c61319be36e2400c82f0af620d23a4c35512820d6a3a3c9950af6267236ec6211b1d1abe27881ac8d4f060445b46379b62352a240c6370902253a2cdc0c70b351a4e4e2836f202910c62bd84308cab04fc0a8465187ae362a2dbcc4d1b6216da2bac9a7188e31f41068bd683f307ec2ba81f902c6134a311cd830e76361a30fc28500a6116c0888611812603ba2f4c45b08ed178628781db19c514762af825903d513162768ef28987009435344c18a3e1542218c4c1098626c421c437384fa047204dc665013505e679a87488247053c0e68b928137187c31283730a3a0dbc0ab84df02f2188c2688611099217843578d530252048c32986510caa362c21885d51b3225643a2874b013a1c5426286d7068e0d2416785e90302041c04d88fe8bd33e7441544c583c613141a18cc90bd23d042908c4f048a3c4c3a344c5997a17a47a08bb311461d1a218cd53024604a41b7815708e611d423688bb1192236c59e8cb7167632ec62584310692078c12d8801098a3e2c5ee44c583c602741068fcf1b5110c626f86dd0dae1a4c262874502de18d42188fd091b70b3c1ce88fe91933d047b448bb8286193c19846af8bc2187c1b9851d02f22fdc1b784df09a219547408d8b0e9e1c446d689210ce706041ce81528bc305e426886551b1623bc2d8c181073a218a28ec1790c4a199428e85b1121914760c0839d1101146e33986ae86e716c430f817906e619941ce83858302225a1b9c61f0cca248a170c51d0a36360a10ac00b00fd05e617081790c3e0614719417989a205e41c2815709be0dcc17083750c3e188c30885e1129635c41a38fb30306184426f8d710c6a15e40f1868d11ee354c094818502de203404e821508e611d446489a304891786170837506e61b9c0c18dbf116d0e1631282e10bc10dce31282e10bc21894170838506e6153415a8185101a11cc24388f28bc3060c476437392ba0e1445b42e185c217841b9861109be1754797874f0e961d4438887150dda36b424f83d30532188c30f8655199217ac2f48f410a4e3efc6278c591986076435246a3928a0542209c53f08250b860c182e10d4617842ea84df09a20b5431286111e5e1d2c38a8f9d11751a8e26882e105aa17841b9861f0c4a0f2c31183850d46048c6a985eb11b630b41e78ca11b6e0614095816702a604545f446a385c217841b983cb079e175404dc37f028617fc19884c9013632f46508343191a099c40d409b86fe050c2ff833109a23f1c30f8623099a13242f58f7f1c2a17a47a085270a3614842428d531e7204bc786881b0252053c03080230d46099c397809b013a256626f81571b361d22351cc9519362e1c6208c990686076c63a86a5011a3a9a170c37f0bc20dcc312862309a20b840c186a31afa362c0c2880f08ea2402351c1830c4a13443518723921e11d40c288108d470dfc6c545e18b62060c30f8185103a11d449645b189a205e609f865502f1154e6348c970396074c0e88c4f198a3fe45c844878af630d42bb448192b20e8c45a419d84a60672219c41d1bbd) (ReplayFast.packedGroup 6 0xae4153885c8c9f11f423a846d0c9d1a960f787ec85ff04a417f43f782660fda180c6a5060124c609781331c0d15a623e8fbf0ad1037609f8d7b02be188406e900f09a6264c215492b86ea3c9a48aca1f13be06cc4ae4907888a091a46bc5670b15035e79087f702be035c78288d691ef035c46bc13f1af611b401088d691cb375419c48d7928a008c09886548347036406a80a703463eda464c185103d230e22e84b481bb03743fb48b58a7e33d22dcc595085e16e2456c18310390ede0af83b719e1123e721848e90f71d3435e822a8fdb3f0c14847eb83f600240d547cf878602b473b80210e850d7e1dd815f06bd1d4e01a82ef016d1d4622084d2848708fc4eb82428e63004c09e8e1c8e0308fc7c082428dd70a9c15a88b48dcf0d8c1ba89168d1321c41c1884e8ce70f0c4ea4577899605da243c36306ea222a073ce1f01ce008a16ac3c105aa3c0c7f0847509963444786425f884e13742cb84e302ae37ac30d8a8a81b7122c33980db04be1f3c2368183090e11cc33a85ab154a15dc153892b1b96044c0878bd902d6327a2bbca1b142a23943a9887b1e31121e236866108e619d424387011b561a24153857714d22ab455483890dd515de153838307a61b9437386e90da235c438a83830aee2a2437789988e030a9c4838939126e0e241ba86eb8af6166437583d2890f1984239867511ca28646d589fd12aa0ad42a6848684bf036c339848b0f9e060c38084751ec6155c23685ab154a283c15385bb19621cc408981190dda30245f6816b16b60ccc40d8c7304be0f4a380c46d08e619d433087eb0ea21c023f5cd6d0666230c49c900311ed1d4615386610fda11cc33a87eb0e8a1d4437f86ed07a60dfc1c18915155229547f047ed86ea1a246b689388fd719842398675150621247d18333146d1c0650c895511ca0ad42a68d6d090e27f2344c3630d11036e06d845f0ce6122c3e7839d1255036e33987cf030611cc33a80db122a25dc228846d056a15345578aa9084e181a06dc4730cea13740ab83630e0224ac22880db06fe11d41e986e51aea17e456d470188e619d415a88c308a211b44cd89ab132d1bbe0d98daf13811a261ba8aac8ce7122c3448acb0be619cc5048f8d02a61fac33a818112421bbc717875b156e1c1423488c915851bbe1bf839b1ac22a52339c48b0d122b2c339892108be2a540ab87eb0cea13744d58ac308d22ada344c661091619a4245867312422b246d58a9502ae262430a86ef14121c040a982a908b229d41ca87eb0cea02844248acd0e8a1d3c3a681290dae1a242488655068e352c032825d02151fae2378ab68e0318540ab84df08e611b433a8ac30bd321242cc85e88ddf122c33989211b562a544c4813f15921fb43f580ad08a20f0c561815313aa39dc3778a750e0217ac5218bf7130d1c0609f8131097e2ada377c17d1e0619d42c987008ce7122c33946df9a2a1bba2f4c4e10e8905f61e081490bfe11bc16a8f0302fa132c68884b48b6f15346e944a5836631c2245c6670916363419a8665066e24c40a988d7066e24c40a9848b1b1a25bc33a84a50b6e2642252c33707b6122c1d4896f0cea363449881530af6129436f81ef06aa3f5c23485e8894b060449d84a5126d17a60f786750af617ac2ab8f63115a3d547a4860300be0a442f4828e926325bc23a8ad90cea262c8018a4c915b337466c8f79115a0e8c51445b78af638fc2a68181127624c42db49918302230a469ce95047d1b7e33a81530142163c05d818117ae0acc469448b8cce25bc33a86df155a15ec24584dd0cca0cd45578a690c2617dc54f81530142386c55489910b2e0aa41d086498c92352a4c8cacf13f91b7e333896f0cea122c52f896f0cea0cd44f7864513221b7c567c0e91cc52b360ab84dd06de15ec55ec4bb02dd297e3328ae906de0cdc4cd8e3714bd27be5448e71066e2972245c48b02a62b344b7867513de2b3c55e866712712b3e7a6848b8cce122c54fc475153d122e4f7896f0cea122c49c8abd8d260cd4483448b93de25bc23a867509ba2b641b7861b15b215ec31a8d69091527be55e89ef02a52b360c0891493df19944f74abd88ea199456d4aa59cd22b9a495c47512552a2e3ab875b0cda1c147c34a87807208f24c8c36f0d2639446b489908dbf055c27184dd0d261b7c5434a8388ea2b62266c4cd099e0d6252ac0c11cd925be4b7846f14aa36344954a5588e63d324b7c96f08de2a7a31cc8891f5618e2529c3d71fc1261e16f82cf197925be23986670cca11bc19a833707b60f5c2ab8f630bd6261c6628c9b19a63d7c1cc896e93df060449d499193222a2a4eace771c0e05f24c9c503004526466f589ee93130dbc1b18ac8930f0dbc1b48a5c9263165c4724753871a0e444f740af88c60082054c0a9015d19d633a8665130d19d64c48abd15c61d4c49886751b1a2a0c5528e71066e29524c4c98912c51d4e3a98f4c9313199c4c3cabd0f9e1d4e23a8ace8ceb35b419a8aa5157a0d8c4c8875315c219d44c347538cc21d4c5714675828619942ff83c11e060b5455e817d0b26132c060845b096a264456f84010a9a0ad433a49878c56258e1e586688f0715f42bf89928e8f091c11e8fbf1ead1ca604c834c8c5f199423a866708e60cdc5688aed0c5e11b457e83db139a1ca45308a590af62c42394cad115da))) (q (ReplayFast.packedGroup 6 0x15ec2be88f3119e0afc1848ca287170dd42e983710716203c40685f5094e135c408857b0afa205c4048fad100e15342378557060e334a1c5c2490ba612dc1e18dab015a0e2c4cb874b0e2a37147ce88268717362c2678fe1027e21c4430878f0bea129c09884bf0f2e15e432a847707ce1cac226429f868a06141b88963053e0e2c22c81430ade19e633c885902520ccc0a8807d11e119e619988ec8adf0d140c28963053e0e2c22c8371071f0ccc406438b86ea174c25b838f08e615bc1c5876f0cf217d426b82a711b915be239837509b211b42b785d30d1221640bc81290a9a359c4b6468993d2299c53285990af636ec2a689688adf11b401084730ba612dc2fa84a71bf2135c094865500f215bc33c82a70af627e22b7c37f071215bc2bd87b8871f0dd42e9838f0d123d4c413438f8ba612dc2fa898b0cf2135c1538850853f258c1ba83450ba606141b8829f1b560ccc406847311e622dc7938d9d1f390a7e1ba8dab053e11cc3b786eb071d1dbe2e9890312561d2c38a8f9d11710e3e2e984b7094e19e41c4857b11c50a7e1ba8dab0ba612dc405880f071e19e414f88068ecf21fc4858a2d0fa21fdc367cf2111ed19e66e18dc486e3060c09181850ece036c3ee854d06e2198441b8475131d0dc609180db1b5a1c343a587dd0a9a04ac1b886cf0a1e061433c880708e623147d188c08cf30b9c2f583cb0cf219a416a83388cf31764616814f173200a400086790d3e338c7ed88348ecf048c2c8c5f3081b098c06d43458246036a131c4d902561642091c185081a0d1413181230bca1d9c3b781570ee211d443384dd08d226ac4344771824617941a281850ee211b44324771824617940c2840d068a098c3b3876f02ae292426e89ab14951dbe430847514611d9e2f284730c1f11bc432440d824617941a2840d08ea19840c2886e881b0d1409185e50cc229421a2c183068a17cc1b88185081a012423a864f0ede055c30785f9070e1d7c23784690dda00841e982b50ee2208c3b386a3100d1dc60ab8877134221e23b7c3450be60dc4327840d08ea01240c28263024617941e5877110221dbc428813f13aa0ef419c440d830a0d142f983710c9e10343c881570c1e17e41c3875f0dda0f4c15a88bf027e3ce42f7877b08da1dfc6ea89528eff055c53d89a114f91dee43a877f0ef624c442a4791830a098c48783450be60dc43278263024617944418d471baa27da3c7c7710ede2754428440d868a17cc1b8864f030a098c23983f7054a1e3c0ab860f13ae04fc43a877b081a21523c7c47311050d160c1837104c6048c0c2834508ea22b423a80490bca04fc3308469111a1e3c3c888ab1a8e20dc2a68f33081a21721a2c18502460d144658661125d232e0918661119611b445048cb824619841b8826308ee232c6ea8aa315ae28444c788cd8a9a3cca465c1230bca351a1a2c185068922b6330881e868b048c23986611141098e0c18345115a11d40c2826308de205c2348819084e201c3c2c54d0f0922b60c18345030a098c4eb88ad08da2052456c5591252249c45f84270f0b0ad4303464f854e3f8c1c88d64868b06140918263030619841a2443d901a11d44784345903e11d449742638246188423e8785027e057c6b68d6108be1fdc6d58f3909a60dfc0608895012a01746ff842b08ba11bc21e84b50926360c18589cb03c617c40c288a110aa0a9c7f1859704c5017623e84f70a0613fc30184b500ba232c7e0412387960d1409186690c9e11d41ce82d51259193e1e58669068a050c79c8f15024606143c488ad0603050c22c83c113a9048e0c18375068a0c040c283cb0666050c46686690bfe266c23a8473126e193c5768ad10ab2268c6358ccf18a2048c802499b8306266c40881790a9a201a466c34502863ce478a83cb0cd211641e085ff1f8e19ca2a7c0411199135e26b854e8c1f186c307445985aa1162286c37113a50fb628683ec932f135c7d94989896e35ba259c4ad09650d7e312835e8bc300a42f0476d821a1db2143c05b050d1d560208754930f09e40898ce6895f0c3425744bb89b612ea253c4d71a3910e60ca8d76868b0f2c21c84a708ea0e7449684390796129c1ce8475120210e418083cb094e0e7423a898907020d144788d910ab217340bc44a788720c040c284a7090e060c40e88110702266c7a9880688730f2c09f8f39087211cc23a85ef026a0ce24b7c6bb06ad10e678a83cb0cd2265c19c430187960c044b7843908ea0e744964439830a22b2180c98708da11d40c2837512de27bc0c18301026a155c2ac8f93184e059c5f1430188ea0dd40c184df090a249c49488f10af6109c2ea8fa320061d3c3a586fd0d9610e421a8167014a0c024c3c18506ea25bc4f78183130e266c793874b0e2a3e7440349ef8306275e239846f1029266e2e685d51b2220324b7c3cb12dd26662a6898c932f04d4249847d027e195479c841d00fe005438e80530cb2051a4c9c08f0d21264673581ef05ae068c14a498b87020e2442849898306243a4c3c183102d0e3e1c781830712202a1c7c38f101d25de2bd886692df36ac3344955825217ba0bdc15f02f524ee79c89d4927304bc743493788ea1cb46db46a3828610361de89d487c704d46c883e3060e34121f2c60108190f8e09f8d7b0d4502be1f183e5015d24c64988dc08fdb) (q (ReplayFast.packedGroup 6 0xaf41d483551fae0dc467282e300260064005813d1fbe054408b80b708de01fa1b8c1ef09f213fc2e386a500be169422d828e86d733946a942d585aa0d1e19a866885ab0e1c33482d5068e16fc1b8890906d623e21b8c38907150dae738838f122d0d1e49e890b11d223ec48c84df1c96055c1c642d585aa04fc2f98f7b068e0dac51589dd143e38a43ab8d711092288a1b5c5f306d629ac4f88e2907361d5c38383711b5a122a1b8c62f10fa0aa43f08db286d7137c2ea8d630e8a1d2c6ba87151bc23e742cb894e868f0dac2218347147227944e2875b09220dc424584b705c225921b8c5970c5e21b44de8964868f137c30983711b9e17342e9875709161a344a58d711b0e360c31a81290af20dd40ab834702de078c04e8d1304890dd64ef85b712b90dae2f9813f1ce2098c245862f1e720dd444589ff05520e841b543759ce204fc26f85d506e2358c1bf83a10e8a3f8473b87b11c06039c4fd42d5854e29b45168a8d0baa04843a587151f3a25c2153c2d514c228ec4f3861502ae137c09f85f5054e122c7bc84b70e1615344b342a789be18bc79c886f054e29642bd8799014212ec52d816f08d2255216ac13f0bea098c7bd848b0c5e0b544588ab1143a0aa41ca836b87ae0dd216ac13f1e7217d426f85d505aa0e440ab86150242368c1b58745093612641bf83950dea3f8473b8a130f76109c0738a16872322345008aa70f322aac2348aa285ab175426f846f05aa055c1b5839514210e3e2ea8370871b17541b543878cd236341c384730c5e11d4245892f0be60e3413188f8870f0e1c1eb8389071a2424473881d07420aa41ba438d87160e3446c88e31c6e12021c6c5f30742165c4758903189a35a4794438988de0e2447083a112010e2e26f86131ba20dc43ab85d51ae2397c479438988de24b41b885d511e10e1e49e88fb070624d471b88c6870711bc497437587b6325a1b8c4df11450d8e0438c8f148e098c5654361814225f21a2c5cd0ba6364406d42e18be638bc49f89c0853f04c425f41e780363aaa0c7ce21048d061609f847d1185060e1708550824718740f383468243137c6cc40878306021a06bc4d909ba19d2043c123053e138c06b80db08f21364090808708ea063c48740878242048c06d84d908f20a7c06b84e3030a1d8c3b0881106c6055c30d85f9070e1d5c4a5866d010e0d1a090c345053e11d41b880d7030a10f42ac88bf06660d14236812301b612dc14f80d7056a04840378904868b0dc414f80d7030a10f440381210666203a090c29f071a048409180db09b212dc2f982b50a9a0e0c6de81690af210146fc40d789c6048c06d847909b2035c1a2847508da11cc1ba818f86c6055c30d85f9070e1d5c4a5866d031e0d1c1ef80878ac6021c2fc875f0dda1d6438a8387096e17cc306864f1c460d842a5854907110dd654e8a9b084e1e144ba43458246036c06b818506ea092426c84b708f2138c1a2836302ae186c2fc838717fa1d5c3ac875f0a9615244a5866d0e2a1bb40c7834707be158c0438e2306c20e262e7872103d50d16441846908de221c442834510510dd625b837506c6186c1c385f30c9e2ff42a6882286eb21441c885b710510d16213878481af04842f983711ac21fdc1bf80c1068a11d4236847301ae29244598a4a868b048c3fb845f030a036c6b0837f018212dc1a2846908de0dd42db82b50a9a01bc42b437590623c64417434588be06146b0837f10aa16dc416429f82420a7c23a8661125e048433084750246036c25b837114a2035c4c78aa306660d8c1c48a8081af188406b43099bbe0fec32a429f8242198414f83710246036c25b8185111a21bc1b1833310fe0e041c1883685ab11bc55142a788de294214fc1210cc20a7c22f88c8853f0a7c3f68dab05720a9c405429f824218841b883cb030a1984437881f033e04fc0af87f70ece117442e82c9106e3b842a681b3163a319c25a8d390a6d04ee25b85d3091d0486090864512c504860c18121053e0d141b883cb02760b5418488f9122e1b9c1ba833312110dd625b838107062312184c4510cd10b561a284b7030a0a7c09d812106e221b4458878d0f12222c40e8487027e0ccc339887d026212fc2fa8381106a3cc41ba860c82770a7c1b8830912c60e2c16a813a87170c2423a846d02420a7c1a284b715420d8c1c58ad5119a26321c5c9f112ae0e261c0838393820dd667f8dbe8613061414f81211162222c40e885b090e3ed41c1845910fa0f4c37286e90da21c5437788348243060c14f8185068a12dc1b883090242117c40e893d11f21e7c3d0890908e60ee449988c50bea27042a682b50e7e36f4248857f0b760d5c2c98321857e2642090c371053e0484184cd6d02770ccc47c412186760a7c0c2834509b212dc1b883cb061236ac40e879d11ce242423983890bea24cc153837507a605a46fc85cf118a27040d9854d0e6e1ce439f86d10e0e1ac41908121091a077c09d86c707d219f403543758dca1ba436887150dde2312184c8b1127a201453086cf1b950a7e0c18375068a174c0c284b706e2048c14f89630612050c1c5838f0cf211cc199846d1f4223cc45b88f50b2615ec2138dd887170efc7f083331e0617ac13c8ca1079e3322184c3750ba613641b8838b08e611443b785f5094e1e5c6fc84d7025224441f385790772) (ReplayFast.packedGroup 6 0xde028803711f6021c5238d8d147608043338a61027e3a44437809f012a122c2f58f7910b22fa409482f30ca902560438a471b1a1f2419a8a2d0cce04fc3e38f3901cd00de02880c9012a00dc245866702b22ac419a86cd151900de06480950cce3c5401b893d100a04fc19a8f39151a039e09182a6806f0804333862f006e246440f85d50242027c2be82b312b21d3409486bd1aa6361c11584f109fe170c0d781e30b161e1c35d40378cce18bc19a80e707b600da073c4df0cce0a9c536887f13e615f46cc82b3013e079443d40c9812a199c07380c9091605662ed812b1b2a1c343a583788193025433380c901cf363449e40c9812a18bc100862b1b1a207c04f857d0706163c05d8be4812b021c49280c90cd2060c04a80e701b5032616a866880a301440ac866701920d240b98181010e0e741a38155010e0e74440889109ba26ac0f9c89308d2223a0b9c0870b620d5c0c0859102e6050c79c80870c420e743ba87790272223c2e5847d02860fc42048509035a160c0f9824482e7021c2398346827311f44c940c9810e16c41a4808703020d8c2fb83a3027205542728087073a0d1c3bb87731122137444784691126165478c80c9084e405c34b8dfb0c9a1cdc24e84a308061d5c3ac8e23138219b436a85d70ba218642758fe482b319a40ac805102e606041b58e33070b20ec24543758c2617cc25b85d31ec21c2a1b5c2d3091505ce028817306ae0cd4317818110da21f40c283a306d6216c2db883482e701441ab83350c5e06040b9836b1e0e0e3c42f88610d26183c43341738c26137c0aa837502720e8c4a487570eba35c434c863502e60e3c426897701963a3a1bac85f109e0e941c7415980a205641b8ce9102df0604437415980a219a41b88159066a122c0b7837508e6122c0958d95096e1c1c38687390e963ef47948a8486eb391c131415982aa18bc42583350c5e22c443f813902b222341b5885d073e0dd44538697115611a4450437588de22821b8c18100a10dae23e83a9057a07bc1aa837106d50d8e1ce8872869f021c1c24349810e0e7477542df8b2e165450342658e7a2a4a0b7c8b11cb6098c0b7418590fa39c4445416f8c5e122a05bc2a31fd9014602880b682470eb44ea4051810e199c0288123124a021c333891b08ea11a42378813123e247421388bd0a9a0adc303412386ae0d9407280db06ae0d9433380e709b2199c043883b145e055c51e846908de29044d58a3e81cf021c16f8a4681cb04fc79c8667010e0254073812301ca05bc738826482df29cc2348a6e81cf04fc79c80870672113c01085951baa370435180c10eea115439289bd0f5503961de8dc11cee03a407280210fce2b4a04ac0870fe61fd417e833880a301440438667012a247c234891a812b237c4928597123611d4409844f018e03c42d58c0480a302540c1805101b6199c04385f3030a199c04380e702de37ac3ab87071b5a09965208469147905be043812281cf021c0738deb04be1d5c3838dad147e11bc51e40e78be6021c1318a2e80a302540c1813f1e72199c043833900a214443da89f502ae0994503846d08d211944298a050bde13740508129025e05bc073868b1fc235d45bd42658b2a15b43ad8491140611d442989bd12a1014609f8f390cce18ac04380510246055c1cd8deb0b6e1d5c346897f08d2119455985ef09ba04a40b7846d0142223a091ca9308d22a3a028c08700a211cc23a8a8f04be2aca028c597062e021c1a481570c360e6c6f5825f0eae1d6c4a586bf0922048c02881b9911e11bc44840518b6e165c15480c70b3638b42dc826500a2152c2c0834f03710d264408a8f0552031c2378a9112e61534038434788de223a0c1c667010e291c0c180db05bf36b42ec87070e723e744c241838cce021c506813f08fa3ce416f8abb08d2102423a85ab158e2264164898503061664154854d19610b7e54c87f50fe6291c506813f1b960f1453c8e0d1cee0e5416782df01ce33042cc8ac6812b199c04386211ac2057c3fb86d905aa025406d80c106fe021c2f983470b2e38bc5a687570eb6134c44a87070e0a10946d6845314810d1e043818584c6278204acd610fee03041bf8d6d02be18842f3813f0cce11f479c89a7112a109404a805d085637fc23781850be2280c55a85971bc638ba16acd6d0fee057c31085e71ac204fc333808706c611f479c89a7112a025402e842b08de2aea05bc357016e0b5218fcd5d00fd0bf609f8f390d450b466958748816f0d1c05b413b88622af205bc0b70cd20af4168813b05fa23ac47c8575071611bc47842fd85fa242447e81210e8a35d46f6890508d2240217ec5f71ce2245c26f86130baa18cc3a2890f1aea11a44898646827704fc3288a53075a132c0ad80e901ca0b7c7308faf091617ac7be813b05fa256c71a8a2b02f2287a17ec3750ba628e44b283990aa504ee24584d902560bf409d87e10fb90bf624585f704c50b461248037123224f448587a30f4a23ec0ab8615059e048426f85f50baa1d143a58da302f21b4436b82d10d96126c250849906920bf418f85610a1e073c298851a806f04fc3288a53075a3dec6af84cb02b603a407282df1cc2008c7d7848b0bd63df401b8a2d14c23de41ba4037825617646168375008600dc4b88b730fb90dd66648cbd063231ba05bc1ef0cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x85600982148a9323e424c89088a6f0adc15489508177080405d40b7816e1cd2298c40f096a1974231451b91a6091a289c9e705a62792288c51110da0dbc430451186f60612287cee10aee3d9a0c2c185116107c60f8874889ff0da454b44eb907a1d22273c0871d9510160438abf06de2a421ddc08714c60dbc53b418f9a1e063a1c4c3bb07110f86043837d06da2a5a1c4c3e1080a197a0b9c0fb02e50a1614283888537080414d42af84fa0aba272c5e5044d049600c8124895f0f5c25744e389061cc226bc9b9135d082e10589c68987075426144bb81d2008470342e187420b8205bcda7016d117622e84028947021c49244a1983a32b42448cb4855b0a74156895086bf065c0ca835f0fa5126e0ab861509be17a224cc5f504c5123e0c088ee869f0d3c243448d810e2b12243c08712450e4e2ee839288f30604218447787da225a22ec9c1105511460c0891a887b021c4094431810e246a215c087111d107e20f8d29115d107e0848101020e2d8216fc2df11a10fc61f8810702122da21f8cbd102062e221c9c3931da629e21c9c39307e110167608e7c88070ccc43943fb9cee1d0a1f8ce4f11fd0fb60c0892287d7060445e43e99dea17820dbcd27036d0f7e005803d13b1078e19681e287b300ac1f643d3810e20aa086c10d20250efe2b583bf1e8d0f2e046894284332c64599821915f10efe31081f8875f2ea45f0848917d10eb61038bf4874b01540a683351ef90b5616a8c41170e076c64d43a38072015420f807e8723001c785438f811a08c4683438b89a60d3404b85ac8613211418480fd17f10e2629a845b19f10e1e0438852870b053429c40b5840202d21c1cf1b12890de60d481a709de38ea17dc2fb181d0dd612b8c88855f016c3084005823e0012155c51f0d550a6e157829b055625421b8c23117850dae379851286c703b402c8d1e8693147c690405980b203b218ecb4f1682122458640038d66000a184c10910850bce10d8cce835f015401a8117035d0b5616a8b7903ba314216ac1d903ae2e4a129c2531d9d0b1e13d8efa854f05c440940ef823609e422d89871c1a0b241d780ee845709b42b8822f1c4d05be029816e841b01540c341f7840206aa0f1c32f096906be0a6807f08323cea0c3c035022e3bba0c1c1cf01e703cc34e818882e70204176804f136505be088807e82b3116c70540cb835a08fa062c159018a030c065889282b3204c48f80c711bd055648e857b124504ee6058d2281cf11146c140c989e213fc2c540a58ae618a204ac08709ba137c55f405d89be15ec050813a80a308041654037806e014404a866700ba032407381550916035c052847506ea293a052c201134a163c0c08201017617ac433889d014a2fba0aac2010c5e02ec2c7818110da219c091c57d014a2f92073c0c908e611bc2328a4f0c2622243a28d75030237a443440c9870a0324100862f0176163c0c080e7114a02942bf8be481cf137c309857d11120c743a28d7501ce11a419a8de910f1039e19a8874819311bc23980c90302227a064c46508de11cc30988890e8a060480b889a80bb199c02e80c901ce08042c789a5091617ac09186db11e602945f788f108ea02ea091c2010b1e26946c6833519ae38d42e98a3907320f5c66340e780ba0e12064c05d08e611bc23280c9149e184c444874501ce35d409f8d8d066a380c51a89c5144d0326237848b024604ac2d7405d8402089c317805d0176163c0648159103a24cc2bf815482b3184c2be88890e8a35d40aa8de9102a11a440c4155813e2f92064c201027e363479c8ea70d760f64273405d88de032452780c908ca11bc317805d01cf039c406405d8c2622243a284650c5e04fc701805d10d1032623780c9024724b42378d8d066a29fc7388aa0819318bc23784650c2622243a28d750192039c6f4881881cf184c31c85951251032630988890e8a1194317813f1b1a0cd4701805d10f239c4443405d8c2622243a2813f1c063c5419a8d8d1aea15f41fb84650c5e080404f86390b2e194452989ed02ba056c708805d1c0e1a545f24095806e014404a866901ce048c06b80db073a021c2d880c902aa04ac3894123873a032410080bb010e0604448857f17ca19047df8e010c462f9c23485951125039e1ce808708de03960c0888e81bb15f42bf8abe812b00dc0288087012a036c07280dd11de247409584b70bb20294347857f1d610376028803701ca025406d8201010e037407a87f108ea11b4472830905be16ac6668a3d030e04ac34d8c2b0de61c0c4d88e9901ce2e5c05283eb0be63a8206ec0db040202ec06484d9010e037423480e708be20ec51f8a41145e04860ab89aa81cf0b7c2d58be681bb021c06e40c9810e0322072c09501b6021c23780dd907628f2064c09f014a224204ac201010e11f41138669019211cc3f8846d08ea246c09f80951af63ce416f85ab017a17bc09780dd03ee31545f3820d191503263348201010e032405d80e51026247404f857f17ca19047df8e010c462f9c2348595123d039610080bb0cd2089c04a82c71d4e39547df8d0c819319a4100808708de119448d888f0566025416382df0b56327a04ac45f01c900de028803706920dc43338095091605540c0868f02b222c42398ae4812b18bc0b7862f0cce060445885d506f21d2c38a8f9d106d) (ReplayFast.packedGroup 6 0x53c39d87171042039c27e84fb1d4e02a40954045830a11f40a184090c0212d4208804509fa13ec0c78247047e0234011812f0bde02c403f8db4831f179422540458bca112c2c38185028611f40228235031e360c2048f96831f01142c3860109fa13ec0c2814308fa18fc0478409096a17bc208812f014e3382022c587030a08f4022863f013101162c3814308fa361c6c184090089026623e814307ca026430084fd09f6102425a84d30bde104404b8d9e830b050c79c417f840a2e942448bc882c708741088c13091231e209dc21118ed04ae7538d5710d503a66848312815f09b413580ae81b337ac2cb82a90c6d03562bd83a10552165c2fb864881973e546c140b78cca00da02fc13b03fd015e0d9873507420b8476d8758802f0e842cb80b68013015c004866701a9002602b8009002e11d44ba4057866e015c004862f0916199c19a86650196396c25b854d1d4228ac530861b1fe1015e19b80090c5e122c00b833508ea199c33280571f4a0b4c5368f5b14750026333800900be03563328337006e0dbc1b4896480bf002400b866512f20cdc2a8895c80b30da401b40098cce0f6c004405789b228e455885d9025617cc7514009866a0cdc00b866500ae017c1eb803700b20da45308a2b07320adc2a68ca5030205a42ab88f9183611bc257800880b328e453587d90fb62ac424c848b00b2060448b813f1275016653589ff0742016202fc18510d9015e00b866500ae0cdc02f80cb07ae00dc1bd87bf14761ef40c088ed1cc604fc1fd80e91e7228d418d848a80bf017c065c36f006d017e2a8886080af0cd43328017066e0f5c01b851106de0dec51d891513be110c15b805680b30a840d9805798ca1c6c7718ee118ee32a412e8bfa808b01140c7403b861a361a00bc667002d006610a8dc8802f005c1d481ef06aa0af451980190cca1fc401d82d70606068c190823f1f9615942a0846d0b4900ee00b82bd075207bc3f88355146600ec3cd82db064a0a3c06c80d5014e3f642398ebc8077005c1d481ef0c5e0d5415e8fd708e600ec0878fd91fbe3d2473d40199b1a005c1d481ef06aa0af419b833500323f5c185803b00ae119422d86a5052213b47aa8ea50195015e07680591d9225040a8403b866a0cdc14a828f0a820e94778805f1282382200bcd8d002e199401d862f0916015c19b83351e9e098c4b240578c5e122c19b8551087d00ee19a80170cca18bc245803b066e11d472d8263149d00ee00b862f09160cdc16186650c5e17ac23a855700760b4c528403b86f6176c70c8b4f1942334c0a78f6703a607745c04017866a0f5c00b400980763d74004851a802f0cdc00b403b8aae11bc670900a802f0f6c00c866502fe015c245803b002e25040e081f119c2107c18f889d0bd6069401b837b0a92216c252887c802f00ec0bf80570916199400b815109020c7c0a081f1061215844c483f0807705fc02b8665029e005c01d40578032112c2a9403b863e120400c8e6f091617ac21f803b1a26015a01dc5eb0902091c01d80578882309200cc1630031005e0bf80571e3e3d9c00b844b09261d1c3aa8716802f015c0a8814103e205fc332848b002e107c119401782a204f40a08f1f1ece005c4a381ad0aae1c5c118803f05a107c63ff80ea835b05440a08f1f1ece36d47b881ad007e40020d6c5eb0e2e3d7469c851b07be11a42d581a5061206b42898597054205a460f41ad94b629844f3879914b106962f5889d101a2134252885e80af05fc02b872d083a124a02bc14d1dba05fc332848b0bd607c417787531c0a069410a844d007206b47d884ed09e2015c30182e30e3a23542658358889b091c1748f4905c507c60a6817f0cca005c4a38f11097e34ac00c8e6f00463f7c2418f1b06a607c2220c37b03021522119c5eb113a00dc2268169175907c62348adc803300640f8417f8cca1194078817f063e08cc0a7830907e20dec35343f183022312119c66502fe0c7c240846501e211bc00b894704663c7c6da815107e23d9c72b813d18450c7e41a8551104908ce22082331b0e170418f4233891617ac119843e88830bbc059854f0882112403f84930026122c2f584b9087f259c169896482ff11bc2ab84650cca10fc0a5814f02fe1c5c0e181c11a5a150c67e894082ff05fc7ba84ed09e2180c271443f8ab210fc2258907092510fe2ac846f0aae1994245843f1e3e3d9c26b844d82d600da21fc5eb08ca03c42378edd034a08ce1198a871fbd08ce21f84cd05d2344c119844c887f0d4c1a88fd709a610fc123803900fe06b4009856989e20b8a2acc665002e251c05980ab0a9e124c24585591af205422acc46f0156153c24985eb08921104059846501e23b7403f8013034a12e625c8355047e1abc17144b984620ba41a983511bad06962f585571ec2069425c88a90ab238d20d2c5eb0aae1b6c0d288d88ac7070c0e084f900260b8a252c39f094915864b3837b133915461bd803687ef00741fb444b8aa2112a1fbc011001200642a5431f87ee11f40a7871d063d06962a682a31965035606c80d5014e06947db4559873e06cc7fe45538d221d1a2a8cd131bfa124a225cd131b050c2e0f783550aa20c2c2e28ebf1e821c042498161047a112c2b445519b06361c68980451bee08f42a8823e802f005c3fc4551889625322a5c9471065)) (q (ReplayFast.packedGroup 6 0xbc67d68356817302e41ab40a7814e0d5a170c2011df10b5e1008efe85a708045e142d184023aa2167c2011d810b2e1008e10858b08046d042c38402192a0e4c20103910b061008d08857f080467b407d80fa0d5a11dc23b06ad08c61188356846f08dc1ab40b381660d5a116c22d06ad08be1178356815702ac1ab41a9840206a20d3c201034d0af610082c4854b0afc1ab42a18402163a05ec201017907ee10081fa848309041ab423d847a0d5a148c2010b1507be0f78356851f161c1ab40b181620d5a123c1351e3a107432a4245908e008a11fc12508922eda113c201044d08d611a821d040a2d9211acb6704222e0a0bfc48b01a7034c0bf821d043e2fac5f78489175505fe25082290f6d058e4dd823502c605fc3db423599560ebc10381671829000e68a800281a732ac1d782211852332c2448cd6801f003c0694099801e0262119c00f1845038e00780e2842b003c1fd420b801e0bf2101c00f060107660078930838f003c1f141ad801e178a0cdc00f0871051e00786168187003c2ce40b9801e3db2053c00f014d02be0078d2a8153003c0a3407d801e160a03cc00f0a11008e007802280e70cdc333862f0bd6122c00484730b1e11d4039835712c20ddc2ec878319ad01ce1ed89bf01520cdc004835700e636840d38e9f06f200fc06184d708ea01e4101821d0442333a03cc00906ae06947b04073801e02a419b801500120d5c03c808d00e602e403e894509060e940928f61033602bc75b8c32824b049462882f3193502e603c807300120d5c16a80b9024b049410b8225195d049662d821f188902e603c80a90e2e0cd469682d5011a0cdc0048357015e11c46ed8422815f0ddc7b0407981520cdc0048357176e01e438b87a7023901e603e814f1ec2066c1bb82fa80e7003c0548337002a0cd40048d55011a02bc0398079128a34ac24181ad06a60492057c0090e2e112426281c681530cd419b800906ae02e472a80df041602bc69680a903b211cc69f858f098a0084259819b0cc62c5c30184b48153003c19b8015066a002403983a51dce120c05484c483b330e40ee81d905aa08145ba40af80120d5c19b80b91caa037c057820b88923502057c337001202e41ab820b18721c5c75b8377015d080e6578c9b04522f520f3c21318f1079662b8c5d043e31220d6c00f029e0e0a00ec2e7003906961738377016d068e043891c82932cd44e18b0a818736841b9401f8bfe064c0cb83c102920cc200ac0870186005400f8775002a1f040cb86610fde3e141bd85d5197a06040d687950f9a0b3c1af401f818600543e084730cc2007c23a8af48187005404387c1032a065c0618795006e0dec1b487ef0fa6057c4e540c3802a021c0d2401f8322007c0068197026e030c17440eb832a064421d8e5506ad037e11f81a28187141c27a85ec802b00541ed800906ae140c0ca819109ea162c4354015802a0f540048357032a064472a80df10d5005600a800906ae030c1bb80eb032a065c1aa800906ae06440c987a90336313c6198319066a1f2a075c195032e0d5400483570322312c0cd87a881870f6c06140df88923daa061c01500120d5c1b381950322065c43580c3190230ec17886411919030e0ca819101860d0c6218203189d030e0c881970da500560048357032a064c00a83d71d1a030c33180eb0582398406f828e81d71f1c281819509fa1ebc2d381e507362652061c3d71d1a00241ab8503032a13d40cb87c50b1615f46414015802a1ebc51987bd0ed600241ab81950322065c1eb81e7042a0db404f8ead1765005600a82330f7a0eac746401584921dac00d80150f2603ac061866700120d5c2818195032213d43e2858b0afa2fc2119c00906ae079410ac76b00120d5c0ca81e706da027c5e241ff8dba0d5a0fec4ed14ad06ae04389e081733a7c0d3803f036902be03e8da11ec2155c61c40218cce11d40438a3c803b0ddc01b400f810e008427980af001e14043f882a50fca1624004801c804310b427980af001e14042c480210fc600243f8801d817206ac00e402188d20082057c667004211a404387e2803b0d5c280801d03e23a9c05781fa836b26b40da41f1848a25ba0e0c13f1e7106b62ff81431f8e0f040438795034b06041ce8774831f0cac19383548133065471c4019828611f42048018808b063c1ad401989f2179404c81a5003206b419a8099008a06140a1847d127207041d882c88383188430084fb0a96104425a41ad866a026416580448033006417241a5828618040d2847d07ca22ea0d2c3350132011416583290132011430084fd09f613b40c281ad04ee09a42ab8547082201fc6e481a500461794225847d048a023c61183fd0c76360a0d6c33501320b240224099830a026423985ee831f0c8c4e54099825e063c239818509da06942f2844b0c0213f427d814308fa0ff46c1863b013212d41228411014d0696320858707fa360a0c7c18f08e613120c7c0450bca112c276818506ae11cc31181190c76026435d40e7810e2542022c14308fa151419a804509ca063c0738ea71071039e0c2804508fa050c20485390c0212d420880e70c76063c0c2804508fa050c30084b50822139427e84fb09ee023c011893903fa068e4358356831f0614022847d0286102429c8601096a104432080e789ca13b46c38d83025e) (q (ReplayFast.packedGroup 6 0x36b438486ff1b562a5c1b486cd169e29dc7868def02fa10042c98741157d007e0d4813f1e72007c19c41a9890e080c23b4185864a06a20bdc0930112083a09ccdfd03e1025e01180971a05038e35686851dad03760c8819501bd026604380dc80fb0b9c19c4019803201f4439882b00b2204c44c82c50e6e405c0f9407d803222642f9826302f5006633483470c561dd40a98e4510c600dc00e8369110218841ab813901c6172c0c2801900fa02646778f4303e1038e0a9889901c6223a02cc1b902a609dc44c82b5110201644e287590e2a20ac162c4b71381016613b8899056a22042018058856b09dc44c8d6108be0dfc42985b7105506e60dc889904ef36ac3308048837309dc0dc8d6d110109de215846f01c506e6199805882f70ccc43140499102225c02481b881c72244242846911262894722833880b3191402c8862809321243a587150e9e1bf426d857b0c2a01240a980e3026a218c801882a81c7124c1f384350856109c2348892809312dc41f845d10c5008623e80e3148228f423a804910c611bc51f818111de00845228a2502f6291a071c46d10c6123c236801508fa04fc23484651e72387c2f783b119c204bc07180230fee12f420784cf09a212d42318531071614f401b837708960c8413b844c804300844318661148e29042ca818111de0ad439289bd12bd0ad66ba90090ada03043fb83fa82f710b400a817b0f9e0fec24d80b6851700642f6423b8c420bf20aec13f02ee09d46c540e182ba03840bb42238ba6266210ccb9f174208145ce4217842e086410e8223162d06662b8856501bd05b604387ee8293014c01141238246021c3bb41238cce1e2c091846f0ef9048e004837d076e02ec0918780820b09cc164403187ba00c41ec866b0de101d623e807508de011a053cfb5058a225a03ac28b061a0a2c1878191090605b417c81050292029c5a78b39040a066403a8f1e83330524053816d05f2041459c828b169e081411d8b5f0992190c5ab83dd162600c401f846f03322bbc1818105169e081400484cb0992120c1ae8b3f0682047c15a8b0503262c7c0e88801057225ca15ac18d010a1d94025867083330524053816d05f2041459c828b169e081400481910996132423f8b0506060d7459f83d102020d04440414982da11bc25487d5046e108c08a80ba814f05b417c80a702920cf40048b33099211f411d8643166e18b40cc40a782da0be4082846f0992029c5a08205001208ec3218b550c5a11d479b82b5058b0adc4c140a782da029c18e82c5022e3c7a162c47d02a60be4162833d8f5a1102162c47d00120b12053c16d05f2041401f846f09920814004823b014e190c1ff84890c5a11d419e85b508422c3a19ec48315d60ad407f8b0103262c1c0e88f3713050ad640082b5112d0be62378b76814f05b40c8847d0906002478f8075058a054a03ac075014d0b1615b82b9130106660438ac882db05b40cc847d01b506660cc8af109122bea145c2f9058a0be43eb82f900723d6414584110012132423e8643010e2fdc0b6cb1315fe05b45a742f988223c7a145c4a9136a0a2c3ea8237058a108a145c28b07be0022145c03f09523ffc7fc8e491f020a2c17c833d0b6a2d7a19ece491f021324321847d09410be6264864308fa2c2c5998b371d720524240428b8992190c265847d16862c3c5ae8b53067a0be414544a1810e2fda240cb3905f22972103c105040e2be41028af6840f08441038b3288e33c5c1868f108823010c7f94217842e086209dc411027510e61f8841117a1085e57b821715e50ede1db8008882308741028bc6876339dc07180a886cb002433383b11a6102d625684a909061042045c0b50116023c31e8364876f199c15040e981d200221cec48b148506a60d381a9001615a21b6c08d075d06ae22480ba816f02dc4268073035502de05b8009035502de0d5839d13be0db405b439d873a060446c439d82be06ac1eb8d6d1ce60edc26a8748808b188402241a5834a0022074c0e9044d080e317839c82e709440b9401f803e080a120c073073902962e480a48327064c21c420f841e0902226ce5504790e2e141838a85d73a9c1754443810e2ad2220c105088208141098b3688832ccc1048b468823018c011435386f6260a052c35301490cf626484c708220cf45a1443f86f62afa21dc551157110e6044805b004502be057835c88232d64269437786ee0db41fd4329864a158a14ac29506520a4a204c00901cd0fee0438a2e87ef149414843b393960d6c1d98ebe87e3325c5ef820719090f9618683031a090806100871e87c708044e4438984020e221efc2011d5d0d5e2c2835681d30804074409981320d5a095c20102550f5673583568797399c1ab423384660d5a1e0c3f706ad00260048356877f08046f943b7840213aa1d8c20113d50ebe10089a8872308041c843ab84020efa1d4c20107950e961008ef68733080477e40c9840203221c1c20109c90de61008de686df08043c343678d4a0d5a1b2c20111ad0d7e1db835686b308043f5424384860d5a1a1c2010fd10cc61008d0683f308040fc432b84021db2193c2010bf902fe10080be864708046c2432190060d5a18fc2011ad50c6e100876886270804700430b840234da184c20113c50c061b2835685fb08047f742fb84023fd2179c2011bb9) (ReplayFast.packedGroup 6 0x300c6858c8904ba0f6c073404380d230a402181fd1ee9010e0688b9500d230a4021801117ca00040878c0301ea0a94136827303ee3224636851f0406333a068c11b000102f663680a5005600040878c03057a039c1168374805700445f2802b0153059c614402b8056053c5ca402b8056333c28f8f75015100ae0878c03000207546368d0b191200ac05e8001054a00245a3881a817b0c34054cc2900d300440b38be480630c0c194402b8582080418d8ccb19ae30a42448031023e32e4181818480230464000c00104360044636802b172a045c1758069036900ae0878c03005632740008cd504aa074405282ad08110046015810f180632740008cd504aa14ec0e28d211dbe0d2400884ef172a314c06f81fb03ae1022015c001193a03740878c030056314c06f82eb0436045c0528b9503ae02f4636827b198e0f3c0b888bd1baa1b8c05440bd8056314c175800119aa327408b8b950052075c07a83f88057043c000802b052601a6000821b017a0d2c03440bd85ae08c2034c10f023900ae0008349043500060008c6d00d20d246678069000231b405e81b5022e01a40008c6d017a06d401f810f1806327406e8b9503ba00ac1448cc701520f3c0b880a5117900ae64e8069000231b405e8c89172a03440da803f03fa00ac0b18cca80573274034800118da02f46448b95021e03442a085a90ab607f40ee8c03009606d4042824b01ea00ac03686770d660e640f540d183ba043c601804b010a092c07a844f08d6119c0678d0f0d06332c33d802b136d02f62a0827f19f60dc476f8f8280d3000463680df08da33ea000cc9d021e300c0008069017a314c06f82eb01620344258802900662e5463d8cca81a30f3c6638283045102f6155800080d3000464e806903a2072c5ca82e118a501a60008069172a0b8408b82ea80d300040878c03009e03d4032811d0eaa332c01580690002043c032811d0a6a300c64e8251009e03d433b867f0dc20b5c06f819902760b4c19d8283198e0f3c0b883a701a2191422785a48003043c6018c9d199e0bb435680f5017a074c0da867d022e00045ca40bd999e02f45ca8117193a043c60182ed0d5a1a14128804f01ea2f940408173019a113c0b88cc70506196c2d540bd80ca15c464e810f18060bb4354869f023a023405e83cf198e0a0c0fd83710bc2314a05ec08d021e300c1768d150d82074c12880f5057607cc66584470179043e07a8113193a04440878b95036a07e40ac82850db20b3c22d8cfb0a5a333c6638c6d03ba0f3c026824f036d07e60888b95021e2f94012811305d6327407a8cd504360d2463681f583a20fe20bfc0a5057905860ee81d7199e0b5c62940bd808202f2074c1d103ba31b46068cce80f3021c3128661071208fc02882b502c201e407482eb042e15ac0fc40e980f2021c3308389047e014415a81610ffa03a414e8be50afa0d3a074c087179e327404f857d112d01e615a8051047e1984043817f05d601e41138bf70bd603a466b407980a208fc0bf82eb010e19841c482b502c207d42d080eb042201e410082d88423021c2958529063e32845e7809f0a0a225a0bfc0870cc20e2411f8051056a05840fa86250ffa0a84110817f0646085c7df89cf04220d44399421197ee0c540a782d51e1105860758625036a11342928211077203241ad83550186058418182e2842306d416280f1018a08641d68210858b119415042b587121984043837d08ed08fe31281ab00a208fc1c783310882023a11fc0bb08de021c2ab8fa7047d0a7604f829d070d0ac60438fa6855b0ac4156426393a214341314291810e3f3213bce83028d052601a80890291098e1bd84fe84af02940284115822a0142051c153014619d2110c52102ff15ac148416388ea11cc1fe413b87c60b4417540e9994208845f440a582c604ec1ed80e905d60234004817f047601cc19b80a51c2617ac1bc8527092505fe004813b07b603a4175816300e60cdc333817f06de17aa0bfc3db05d601cc04680a587b60bac052800906f20ba412b40e982c604ec1ed80090582080418d826301d205fa131c073071d05fe0bf8008845315c468d421d843a2db2112c21f04522d9a0f2c21f0426304a0d3c1e5034d08161028b848447305c1028c1c8437327466785b319a9069e74d81a71969079674d821f040a324a0d3c21318fd058e1ed813b036a037c01f8009034e199c1cc844107ae0c0c1aa866500e63dbc047833082770f6c004813b03ca122c10d844d0a4a3dd4160820102c5086e33383b70ad60794245813b07b60024237836506120fdc11f8223139d084610c8bf304222fe20f2c3b7001207942b5866705220bcc1fa41e580120edc09d83db089a11141a141a5862a0052045c03f0a4a022a09dc449076d049602d8f70817f0fc409d8438814b0f6c05280bf05d619041838e8a817f029418380090b8a0cd41718073064d029609283b707b6002433286670892113410b80a50e660d4405f412587b6002417581a5060a079403986671b0e02ec245846f0aae174c4cc812483cb336c0f28225043632820d2c073034a095e1ed82eb001202ec2378f610aae0492107c26706e5080e12b84c283e70134015806d053a1b7c33b41b98912054a0d4c3611055007e00f84691571007e04d8a45091a007c56485eb17ee06a430484768353)))) (q (q (ReplayFast.packedGroup 6 0x208a013c00b193a0044083810117ca0cac601402580020142008c00500020f4a005c00b172a029400280030002014411b8be502060f4a005c0050006000401c80a5005a2f940058c0301f20f4a005c16f010e11bc0d440058002001400880a500a2002c6018003045a322412e802d17ca03e41c38025009e31b4043826f00b20a9c6634025800a004405280010016300c001802d17ca03e4028822d191209741c38d4f0d721a1404080cd02e2331c04380190cc20ee40244011800a000c0218011045a3222008c003000a002c601801100862e545f2802501ee012c6a786b70cf601aa008c001007900160058c030006000464e801100522e5402580ff03ba05840918ccf0462090c28f8f7519120c0c614818d010a353c65c8027000900a6001801100020e3c0a68c9d0016164c5a38c890052333c0e98c6d00aa236c14a8f7c8053053c6148003002200fc7f58cd70016300c5a382d7070a353c17b86b706d6332a008c00317ca00447ba80a88023000c2c9851f0435002e0018011172a00cc0058c9d01d206d2005c00300222e5401980310982000400180a500a22e546a68c6d009a00a45f284f90016092413582751912331c2af808303d61adc33781bb062e0c6465c83031cf63fda005c4f70006147c5ca8d4d18da01345f2802500b632242af808304b20104005405b86b208b2020c0011a79002e27c851f1eea30a46a68c6d0316000402083031fee002c7958d6105c901066448cb906aa320c08f81ed0f6619c2018c011172a000c0198be5004a000466781d518da09c4685872f050e00c464484ed198e32e41aa8c83031a157c0418f7504b621440f687b31852019c002c0050d6d00ce0008033193a00f612b823680672d1c0ee81d1199e31b428f805b1dda14ec197832d082e1552008c00303220004029803900fe00440448149005a32740198421199d00ce0008039027a014c03f8b4703a631b41438f7d1cee078c2038ec8805b029408a823680232f9400080030072014c03f8b47084210646678011193a06d40e98c6d03c633ca008c00300022d1c0528051045a3224041801104e21cbc1d18ee08023000c00080a500a208b46448053007201fc20e8ccb18da14743eb814f0d6e335c1b58c288007314c0088003005a2e54029803305d601cc0f84033968e061c66781cf00d900b60ed81d7039a01a2001c00305d6037c06e801100022d1c067802d18da04940198149032600f432a4033855e115c092805f1ced00b6067803300060bac008802d172a0104313402d80060bac64e8c530836350c0164041800600cc067801101ba32741758041198e037c5a3810d08ae017a020c37f079e01045ca81491cee189a067c03300060bac06f8c9d01ba0044124827d050207bc6368cc7079e01045ca81491cee000464e83cf019e00241f540cf80120aec40988810d8a0e5c337819c8083042411c40338022000c17580df193a314c0008041199600cc068827d18da0cac06740d198a6000400882eb0082332c019817b01be32745a382fb057e0e447b8815f1ada1d440e483a918da033e5ca810903e9000e001817f019d00a6299852f0051017e0498175069a017a067c00900060004164400398a609240018b95002209c46368ed50d521a7c13581f1005a02941854041888e01041df4003814a00446298001029e0144614802f059209c41358c6d1912000c1a5869d1a2e333a039c0a5000209ac1644069993a00a66678d4d18d90046601802900d22e54629801101be01cc0148c9d000202f6052831e80e7327407f81d7009609542c9802d0d3a1a7c68a86c304a60aec636821b193a0f3c1638cc6805b17840c4802d199d01a600880350052037c0468c9d1806314c000806918da013c0e582530d521a7c03981890a9e332a039c029000204aa034c0110052164c106821a805300446018c53168e00a45ca8043045e32246a786b70cde01a4036c1af18d901a61308061839e0d2c66740438002095a014c0111806314c00083db00a208bc6448d4f0d6e1a842f08ccf00520624016c755199500a61178c891a9e1adc35085e1199e0f6c01481cd18da14ec01681a10a2a34bc66b402d839a31b429d84b3168e0b9c19c832f0ab900466018c5317ca0bac0f88011172a029400082c9009603dc040824904d2099c663806d18d900461a581f105d6314c0008ccf0022073c0168c6c802307c41758001002200b6133802b814a0b22008cc53199e2f9401682eb000231b413086a90d3e095c68b400181a22e540878c03009601840218ccf00222f940158c53005a03d41f480d1172a02f40bf800080c3010c667802b18a600040ed806880872d1c067804309da01cc63681c3038a01840f1407381a22e5406780430a1600445f2802b18a600040e680e30d3e3b0c03982bc81c7043c601802b18a6033c02180d1172a0734354826119aa11b40fe40cf800201a405ec10f1806004401581f10002099c636804f04d2331c1368cd50492314c5f2808101ea01b60e680e31da9010e000804300d3046c5ca4043821e300c6908c6d0056314c0088be5039a1aac66a82610d5a19f47ee402b805602f42368042805701a40088be501a22e54012810f1806012c015808101ea092406786830cf601b2034c069185200042278043017a0c6c15240bd817a33540158001021e) (q (ReplayFast.packedGroup 6 0x92453785e51b9628f40608e710b2e1cd4547875b0c42057c6b08705134e225421284530061010e05280430cc22ae2021c0a50302246c01ec0a509be007412484591b5629bc54785f5072a055c3e18ab7007a04d41c68a3c807b02946c385cd00890076052804b111e11e4052804d1576010c501801d08be17941998a8f1f4e2adc537861b096e3fc200ec0a5009a010c5018a3d006e007401e404d8cc2010a00ec661003a0c02025c0a51406090448d8dc7151e055c0218661157611b4018804b0fbe11cc0e38ab301ae26aa025c0a5147a010c5018dc70cc20102021c0a5140602940268a6f00960294021891b0fbe28f421d83c3093208540e08ab6809b0294026804312362ae426f8333147a10ec056809b00620d7c6f785d5151e164c6cb81570c2a1d14270817d156501360528ab906fa01342be800108e60a82026c0a5111e027c55c837d0afa0004064804b147a3a242ea81ab17d1012e052804312362ae422f8345151e01167d381788087029401cc24101c900c60528442805f010c0528087007220ac234846f12fe25f402283eb014a00bc26e813f1db204840184045814a00bc043897f0b2a00e40d4882b0c8a254416485370b56031c5ec8841180100e6052808708ea25ea017c0a5010e25ec05280870072257c022897d130a19844c1802f1e5215ec3a780010dfa1c447a88dad130211d40d480ca807311d40528087130a19844c1804512fa15ec0d4882b030222f46d580310072212402e874f02521bf4199843712d60f9c2538493130101162378043814a010a01cc0a509cd00d601a803905d500be052808706a500a60b4816b1745009e160831b0402034a008c011000230541048c188027004c1028b8c8027084c10f8b8280230794111400b844a2e32004cbff04262fca002c0a508e6001402880df08921132002c661051e07c40088009004e02cc0028013042a002a009c197034900260028011051e07c400486551fc211bc395400980120a3c0f880b10026021c00c81810f29004e0178333005200242ef828f03e202c406f82c90c76001405980ab028e0114265816500263df40258fd3096a14fc0d6859f08de104a025c29708ca3b32022c28f03e202cc31d8147005e0ccc18380090162037c1648005005200440558127008a09cc0df84290359011600481f10162037c16480b3028e049c1198465072602ac022804b1c9a09e4026871d00ee0ac45a8404d816a22d4031404b852e05240a8404583e212ac3a84031810e25ca017c00906720a3c0f88011005e119401884ed09f20a2a018c5a51cf2111c249402f851e07c406f8011000a002405882c9005e02ac00a80b3052e08542328ec91b6d00be00a800901620b240de84650466120c2378b02800b198402280050052004414781f1016602c406f800908de021c01783bd059100be004805903e2037c24a82e7053202741e282750aae010c25e865509963694032807f0b9a1c742f880311f4e3e7439f86b10d0e12440ef81e1021616f401782f502d2321a022c005005200243308333078d001614781f10016002414781f101be02c40088465000a005432a81490672370469d4043810e25ea014c04303fe0c1c4e5815f0051010e310828f03e202cc00a8045002602bc16d8042808b0a3c0f880150466004402180450282132c0a8818f0e3900ce310815f076500460148033051e07c406f8011016604dc00a80090162010c0ec82c88087002419c4041806e00f61b48a8e806700a414780df0012198418881ff1b4a0ccc6c5815d078900c67d3802d81b61364305400b88de0024330800a80530024237828f0cc207c4005c0b10015009e14781f10162037c00482c88023119414781f101be02c40028661001211bc005c08708a20062002c013028a39fc001c14504ea39da000c001014a00140018cd5004e331c01486690ca6195c008800b0b460004052800500b210f46638029168e05c4601804906c601e41e0400b800202940028059087a000c66a8b47070e0e7c43981711806050c0054011814a009c00840298cc200a2013c0270cc2000400280a50053021c00c4027814a000c6998cd4804b02943344011998e00041e78c9d05920f3c64e800500063354124827904e609b46018c6d191205c40278085004a033434186810cde1ad438c81e909d20e040dd400b8cae118425a4005800a32740088005193a000c66a802708b6002a013c027000a03740018cd5000200a4601805302920434766815b051a362a014c00502023272013c005193a000c66a8be5036a03ec30f8c02802304245ca400b8202300a002c0a5000a002c5ca4005800a040c5f2400b8016300c00180ef19a9002e00280f917c900160008051000a31b40058b95046e314c0018cd50456322400080111806009c177854f19960184079402788421074667818319950046029827908b639fa005c23718a60014636800319aa00040e680fd180609e422d87fb1082332c2168516800b000c66a8001014a0412001c003172a002c64e8109014a0042001c0a5000a014c0058003036a164c0c3821a800b002c00181b5168e01b46018c9d191209342af80050b2600040d88533052600a4608400380163274001802704622f940168c0301f60042016c0391fd6335c000816f083a053c6658c29092e041c0dc40298536) (ReplayFast.packedGroup 6 0x92406c82a30a9a01c406380fa804f00e4013800f0cc200d4015403b8302090400c403580260ccc0098087006e03241b48d6d00fd009e0098249004e1164015c03d00520062009c013003900a60c08104803f0604089401388de004a00bc087068a17540104013802e004c23a80190302041400780190f3211a40894013802e004c12480870cc2013c00f846908ea03cc2d580f1018a301a00fc3a1073e03da00bc03d0032007c007801d0552092400b8019010e11a423786610b5603cc06580dd014221040158bd8802f004c124864501ba030400b802e803f007c06d801d048e0342013c62b0049007e00e862b004a004c2fa801f1b561f0c2348040803f004c2fa803d00321e640438dab00721f0c03f4013803a11d400e846f0032007404380b3002611a40414013810e004c067818100be031c12f808102be362c1bf8f188027198400e8475022a003c00c808701061e6400e846f01650046023803b1a25002e23e8277027a025c0f84009883a2734219400581f20024002800b05d6004429583a48023001407c800b05d6002401a80111be2190c29481f68023001407c800b05d60e0c01e800501f2002c17580270145002e005808d001200f41d7400b800a03e406f8009007a1f5c16080bd0636069c6c380610022122406d40058012007c00280f90016045c5db400b800a03e400482e1089a15ac28c80390b190016004803d06da00140214009803a02ac07c800905d611342b580390b1a14640148048801300e4330800b001203e45be82070a4a16342b3801302be00f400c82b3015208d4189801d00f22e3c2348175020602fc5e0833f079a03a2009c00b001203e45be82070a4a16342b3803d003a01e4234809101da0e0c238400b801203e40da8013012608ec32182c30152002c01e8019017a040c0b48ba68027002401e801901f2107a004c03d0012022c03a801c801301a407c80a9002600f400c810900d203e40548013007e00f400c80fd05960022034c03d071d010e01e80ba800b1eb4002402980fa010a005c00b044a087200fc5250749003e01280fb010e042c043801f001e0ccc066400f803a03d418b8dab007201a4007802880d30c5c00e8087003e043409f829f0f9e00bc053850f0056267c03440ff8302014202fc08700bd0226043808881f700f400c40a9815203e601e825681cf0fcc00e40d9810e03ca058c3ef003902be2e980da8153007405480ab807a11bc05d40a9803a11d400c80ab021202a400c40ab85662e1a054c103179d00ee187803a813f0bac680844c80f3047403c407d841e09f403cc41f003101b6043806480c332640f38cac801f0394098810d027e003c7f0817700b2132c6c086590049003e072846f026204b407c810d001e12ec7dd830d00560f2a014c0fb01ca021c09f802f01fe028407380f90caa3c5c25f80591d2e05a45788f7d005206cc03484bb0336000c1f2823c80b305141224049889a085c1d5402d83de04e200cc087003200b402c80a900c201b41bd85d5009201e41da807d07aa027c16682dd0a9a3e743ee873902a61b2417f8d5280fb00b4043801900b202a4030806d00923e842ea837b013e00ac2a680d9193639346504061866600b202cc0870cc20062016c02f010e02bc0b4801901621984024807900fa01b402c80ab01520d142fa854d1f3a00b439b8d910da23794030830705e102be043807d00da006433080a9068a027c7ce87391ae218c42bd8039015d045e2a6802e822b11a400e40d985460362089c0870109029632a85230262008a03cc0a500f104460528290803f029400f410f814a14da04cc0a50131029e05280a680fb029403e4049814a012202cc0a500b10066052801880430294010410d814a05b2085c0a507d9041e052843e820b02940d14101814a0fea07fc0a5080903ee05283ba81f302941f040f7814a128a079c0a505bd03be0528154812b029404a40c5814a0312074c0a504c9039e05289da81cb029413140e3814a11ea06ec0a51b950366052900c81ab02945fb40d3814a323a068c0a50671033e0528a78819b029453b40cb814a2b02064c0a5147d02d6052891c8167029453840b1814a21ca057c0a5112102ae05288128153029444b409f814a20aa04ec0a5148102260528a06810b029448f4083814a29ca040c0a514c501fe0528a9080e702943e9406d814a218a035c0a5144101a60528a0a80cf02944fa4065814a2812030c0a510a5017e05288fe80b702944904057814a243202ac0a511bd014e052892480a30294477404f814a0f22026c0a5148d012e0528a0c808b029454c40438e2e00ba020c0a5010e2a4a01ec475003900e6237801c806316841dc8fa106cd007604380a5008210ac01c846d006200f455d804308e62acc00e8f1904be03043fb8a8e8073029401c8430807b0294020842b0cc22ae401e82410861010e052801d07360e840254041814a010455b80430302246c0268a3d006e0da45478499008901360528043157600740268031018e40243928fa71c59013605280431576060448d801d08ca2acc050804d1572013c547819f14de015c4bd404f814a010c55d801d073616dc4bd404d814a036406a804b951e01166b68a6e808302940218669014a01140218181123617946b6804114790116052847d00862aec0c0891b003a))) (q (ReplayFast.packedGroup 5 0x2dc002801b0c56021c064801f01ca07bc32f803b00a1007e2bd808700060e7400980b70c5600dc00080d50bd6007c253806a803f000c04d8f91022e35146694017803618ac001808701aa005c06d401b8006006c01b8661001d006e007801b01f6021c00180c901ae007c08a809c803f004c00180b7010e03fc001845f0cc2009c090802a8037036c2ec80179b5a1c1c39c80079f3a00ba001c0050072001c07d8003001e00bc00b854d02f2127c013873f0922009401782b70b7616f42c9857b006200fa001c02f0bca036c08a80fb096e153415b8661000601bc00d80e2800703ec001801e803703ec15b81810035001e003803901f6000c0144007800e0a6400180870076016c0178115010a006e21380fb014213742168003010e006c00780ef1c561be43938f648037000c043866100a612dc2a6806e800f3c7405883e7053203ec00180870bca003c017854d000e060405a4007814215ec003400d8026021c0c08054800f3c9421b4003800603ea002c039000a018401a40038072021c0098003000e003c2f2866101b6012c25b802f00be153403781150081001e04380030026019405084dd027e045402084271c561bdc37d8e030e9a012c4248dab004d000e01c813f01c20ccc043800309ea00340c881950a06006c76881f1053215e42c4802f0bca198406d80d30a9a12dc6de4003827e038422f80430006001c02380a48007000c09f80e1042a008c25d826f00920114031401b8036003476880ea808704fc07080430a4605440988ed1097601e2021c13f01c2011c0248ed1042a016401183e5013d00667688018800b00141be800e8083004c044403f802601b201ec08f1da100d60278000804f01a401a803f001e01c406d85d3096e009c07d80130302019c01e80ad0f9e04fc01c80410086109c2bd80a1008e3ea4387407180d200d401380fb00260604033803d03821f3a034c03f0c8a009201fc661006a00fc01c8115008601042138785005d00fe33080350be603ec0c0803d00d200fc01c81150086010403880c11fc20dfc6fd842f093a1cdc4e0802e80e3198408a80e9008203ec01a84550e4a26f401740698026019c0138333041610340804067810e019a00cc2a500310186002809880bf0ae40874057800a02e2027c0050541007620a801c809301dc00e404780f60072022c40b0039010e043807e807f021c040403d8e46015a01ac0870089009e0438072802f005c05740138076004c01381150225004e01a8333002500ae043802a806b009c009824908b235b408a8111006d00ae02683690089009e015800f004e00f43cc8018805719840178027089e) (q (ReplayFast.packedGroup 3 0x12d402b80d0800b000431080130006005432080050926002400880e702a20504005400580260004320862108fa0014001812f0266001c016800d027e33a43948032800f004c23e803c8003004c0018087001e001c2bd802106f600047a48d530252017407d4007810e000c064803f020e004c00a80370136001c0008f491f7e030c06840078006021c0648107006e003c2ea80950af2005c0138d990e961c540034017807e000c009847d000a07bc1dc85fb0896004c00b800503e2006406f40179d263a0c0f840138006021c06b801b002e0e74064857b002601343158003010e035425b81170c09004e0098003002e) (ReplayFast.packedGroup 1 0x390026000c0438021022a03ec0098003002a000423e8661006e0da401380051b0e360c677801d0296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21554 : (runProg 6 (evenMask 217) (s21554,get4 s21554 0) p21554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h36 h56 h60 h76 h78 h84 h92 h94 h110 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u112 (R u107 (R u76 Z2275 76) 107) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u104 := (R u112 (R (R (R (R Z2483 u80 80) u108 108) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2484 u80 80) u108 108) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u128 Z3264 128)
  have u40 := (R u104 Z2049 104)
  have good : Claims4 f s21554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4652,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z5541,Z1095,Z1095⟩,⟨Z1784,Z7115,Z1784,Z1784⟩,(R u107 Z3045 107)⟩,⟨⟨(R u1 Z195 1),Z4849,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1188,(R Z5679 u36 36),Z1188,Z1188⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7579 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3384⟩,⟨⟨(R u16 Z361 16),(R Z5249 u36 36),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1333 u28 28),Z6102,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u113 Z2516 113),Z3682⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z5376 u84 84),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1573,Z6804,Z1573,Z1573⟩,Z2759,Z4019⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4784 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z5588,Z1111,Z1111⟩,⟨(R u104 Z1882 104),(R Z7239 u94 94),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u14 Z262 14),(R Z4875 u36 36),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1207,(R Z5723 u36 36),Z1207,Z1207⟩,⟨(R u43 Z2214 43),(R Z7658 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3491⟩,⟨⟨(R u1 Z420 1),Z5271,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1385 u28 28),Z6402,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2553 113),Z3774⟩,⟨⟨Z908,(R Z5434 u36 36),Z908,Z908⟩,⟨Z1590,(R Z6892 u94 94),Z1590,Z1590⟩,Z2831,Z4248⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4804 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,Z5610,Z1144,Z1144⟩,⟨(R u104 Z1973 104),(R Z7425 u94 94),(R u104 Z1973 104),(R u104 Z1973 104)⟩,(R u128 Z3195 128)⟩,⟨⟨Z300,(R Z5200 u84 84),Z300,Z300⟩,⟨Z1235,Z5767,Z1235,Z1235⟩,⟨(R u45 Z2310 45),Z7709,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3545⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5315 u84 84),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1471,(R Z6574 u94 94),Z1471,Z1471⟩,(R u113 Z2614 113),Z3866⟩,⟨⟨(R Z983 u84 84),Z5466,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1617,Z6959,Z1617,Z1617⟩,(R u113 Z2921 113),Z4430⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z5652,Z1167,Z1167⟩,⟨Z2041,(R Z7492 u94 94),Z2041,Z2041⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z340,(R Z5226 u36 36),Z340,Z340⟩,⟨Z1302,Z5826,Z1302,Z1302⟩,(R u45 (R u43 Z2393 43) 45),Z3606⟩,⟨⟨(R u109 Z663 109),(R (R Z5343 u36 36) u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1521,Z6713,Z1521,Z1521⟩,(R u49 Z2699 49),Z3981⟩,⟨⟨(R Z1015 u28 28),Z5511,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7002 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2989,(R Z4555 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,Z5545,Z1099,Z1099⟩,⟨(R u107 Z1818 107),Z7164,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z221 65),Z4853,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z5696,Z1192,Z1192⟩,⟨Z2175,(R Z7601 u94 94),Z2175,Z2175⟩,Z3397⟩,⟨⟨(R u16 Z370 16),Z5256,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1342,Z6182,Z1342,Z1342⟩,(R u113 Z2521 113),Z3707⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5383 u36 36) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1577,Z6821,Z1577,Z1577⟩,(R Z2781 u120 120),Z4042⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4788 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,Z5592,Z1115,Z1115⟩,⟨(R u109 Z1924 109),(R Z7261 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3153⟩,⟨⟨Z277,Z4883,Z277,Z277⟩,⟨(R u56 Z1211 56),Z5732,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u107 Z2232 107),Z7664,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3500⟩,⟨⟨Z459,(R Z5278 u36 36),Z459,Z459⟩,⟨(R u92 Z1391 92),Z6422,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u113 Z2557 113),Z3828⟩,⟨⟨(R Z931 u84 84),Z5444,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1600,(R Z6908 u94 94),Z1600,Z1600⟩,(R Z2836 u120 120),(R Z4270 u84 84)⟩⟩,⟨⟨⟨Z87,Z4811,Z87,Z87⟩,⟨Z1148,(R Z5617 u36 36),Z1148,Z1148⟩,⟨(R u104 Z1985 104),Z7432,(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R Z3234 u64 64)⟩,⟨⟨Z318,Z5209,Z318,Z318⟩,⟨(R (R Z1252 u84 84) u120 120),Z5777,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2323 109),(R Z7774 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564⟩,⟨⟨(R u107 Z557 107),(R Z5321 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1491,(R Z6587 u94 94),Z1491,Z1491⟩,(R u60 (R u56 Z2633 56) 60),Z3875⟩,⟨⟨Z988,(R Z5474 u36 36),Z988,Z988⟩,⟨Z1623,Z6964,Z1623,Z1623⟩,(R u113 Z2937 113),Z4468⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4831,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1176,Z5657,Z1176,Z1176⟩,⟨(R u112 (R u104 Z2080 104) 112),(R Z7531 u94 94),(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z346,Z5234,Z346,Z346⟩,⟨Z1312,Z5862,Z1312,Z1312⟩,(R u49 Z2495 49),Z3616⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z5352 u84 84),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u14 Z1525 14),Z6723,(R u14 Z1525 14),(R u14 Z1525 14)⟩,(R u113 Z2713 113),(R Z3988 u84 84)⟩,⟨⟨Z1063,Z5521,Z1063,Z1063⟩,⟨Z1749,(R Z7007 u94 94),Z1749,Z1749⟩,(R Z2994 u124 124),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5558 u36 36),Z1103,Z1103⟩,⟨(R u107 Z1830 107),Z7200,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z3105⟩,⟨⟨(R u65 Z231 65),Z4860,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1196,Z5709,Z1196,Z1196⟩,⟨(R (R Z2202 u108 108) u110 110),Z7609,(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,Z3455⟩,⟨⟨(R u104 Z386 104),Z5260,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 Z1349 92),Z6218,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u49 Z2529 49),Z3713⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5391 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1581,(R Z6848 u94 94),Z1581,Z1581⟩,(R Z2786 u120 120),Z4048⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4792 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R Z5599 u36 36),Z1127,Z1127⟩,⟨Z1953,Z7399,Z1953,Z1953⟩,(R Z3180 u64 64)⟩,⟨⟨Z289,Z4903,Z289,Z289⟩,⟨(R u56 Z1216 56),Z5752,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u107 Z2239 107),Z7679,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3512⟩,⟨⟨(R u76 Z499 76),Z5286,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1412,Z6442,Z1412,Z1412⟩,(R u49 Z2579 49),Z3832⟩,⟨⟨Z936,Z5454,Z936,Z936⟩,⟨Z1609,Z6934,Z1609,Z1609⟩,(R u56 Z2844 56),Z4378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4815,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R Z5624 u36 36),Z1154,Z1154⟩,⟨(R Z2017 u40 40),(R Z7456 u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u128 Z3238 128)⟩,⟨⟨Z325,Z5215,Z325,Z325⟩,⟨Z1258,(R Z5794 u36 36),Z1258,Z1258⟩,⟨(R u109 Z2327 109),(R Z7788 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3572⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z5330 u84 84),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1509,Z6610,Z1509,Z1509⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z3879⟩,⟨⟨Z995,Z5481,Z995,Z995⟩,⟨(R u16 Z1639 16),Z6974,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u60 Z2950 60),Z4510⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4838,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1180,Z5664,Z1180,Z1180⟩,⟨(R u104 Z2088 104),Z7544,(R u104 Z2088 104),(R u104 Z2088 104)⟩,Z3325⟩,⟨⟨Z350,(R Z5238 u36 36),Z350,Z350⟩,⟨Z1316,Z6034,Z1316,Z1316⟩,(R u113 Z2508 113),Z3632⟩,⟨⟨(R u16 Z732 16),(R Z5362 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u14 Z1531 14),(R Z6739 u94 94),(R u14 Z1531 14),(R u14 Z1531 14)⟩,(R u113 Z2720 113),Z4008⟩,⟨⟨Z1076,Z5530,Z1076,Z1076⟩,⟨Z1771,Z7078,Z1771,Z1771⟩,Z2999,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4777,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z5575,Z1107,Z1107⟩,⟨(R u104 Z1870 104),(R Z7229 u94 94),(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z239 65),Z4867,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,Z5716,Z1201,Z1201⟩,⟨(R u43 Z2210 43),(R Z7653 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3465⟩,⟨⟨(R u104 Z395 104),Z5267,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1371,(R Z6314 u94 94),Z1371,Z1371⟩,(R u113 Z2549 113),Z3739⟩,⟨⟨Z883,(R Z5406 u84 84),Z883,Z883⟩,⟨Z1585,(R Z6854 u94 94),Z1585,Z1585⟩,(R u56 Z2797 56),(R Z4220 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,Z5606,Z1134,Z1134⟩,⟨(R Z1967 u40 40),Z7412,(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R Z3184 u64 64)⟩,⟨⟨Z296,(R Z5196 u84 84),Z296,Z296⟩,⟨(R u56 Z1221 56),(R Z5759 u36 36),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u45 Z2299 45),(R Z7701 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3524⟩,⟨⟨(R u43 Z531 43),Z5301,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),Z6486,(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,(R u113 Z2604 113),Z3859⟩,⟨⟨Z960,Z5462,Z960,Z960⟩,⟨Z1613,Z6942,Z1613,Z1613⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64),Z4390⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,Z5631,Z1161,Z1161⟩,⟨(R u104 Z2029 104),Z7464,(R u104 Z2029 104),(R u104 Z2029 104)⟩,(R u128 Z3244 128)⟩,⟨⟨Z332,Z5222,Z332,Z332⟩,⟨Z1287,(R Z5805 u36 36),Z1287,Z1287⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7808,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3591⟩,⟨⟨(R u45 Z634 45),(R Z5339 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1515 u94 94),Z6674,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z3883⟩,⟨⟨Z1002,Z5497,Z1002,Z1002⟩,⟨(R u128 Z1660 128),Z6979,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u60 Z2962 60),Z4546⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4842,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1184,Z5671,Z1184,Z1184⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7571,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3352⟩,⟨⟨(R u16 Z355 16),Z5245,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1326,(R Z6066 u94 94),Z1326,Z1326⟩,(R u113 Z2512 113),Z3672⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5371 u84 84),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1537,(R Z6784 u94 94),Z1537,Z1537⟩,Z2734,Z4012⟩,⟨⟨Z1090,Z5534,Z1090,Z1090⟩,⟨Z1778,(R Z7109 u94 94),Z1778,Z1778⟩,(R u107 Z3037 107),(R Z4596 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4668,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,(R Z5542 u36 36),Z1096,Z1096⟩,⟨(R u43 Z1801 43),(R Z7141 u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u1 Z200 1),(R Z4850 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1189,Z5681,Z1189,Z1189⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7584,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3385⟩,⟨⟨(R u16 Z364 16),Z5250,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1335 92),Z6118,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u113 Z2517 113),Z3683⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z5380 u84 84),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1574,Z6806,Z1574,Z1574⟩,Z2769,Z4020⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4785 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R Z5589 u36 36),Z1112,Z1112⟩,⟨(R Z1887 u108 108),Z7246,(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u109 Z3143 109)⟩,⟨⟨Z263,Z4877,Z263,Z263⟩,⟨(R u56 Z1208 56),(R Z5724 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u43 Z2216 43),Z7660,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3495⟩,⟨⟨(R u65 Z440 65),Z5275,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1387 92),Z6406,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u113 Z2554 113),Z3813⟩,⟨⟨Z926,Z5435,Z926,Z926⟩,⟨Z1591,Z6903,Z1591,Z1591⟩,Z2833,Z4249⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4805,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u94 94),Z5611,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1979,Z7426,Z1979,Z1979⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z308,(R Z5202 u84 84),Z308,Z308⟩,⟨Z1241,Z5768,Z1241,Z1241⟩,⟨(R u45 Z2311 45),(R Z7769 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3546⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5316 u84 84),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1477,(R Z6582 u94 94),Z1477,Z1477⟩,(R u113 Z2616 113),Z3868⟩,⟨⟨(R Z984 u84 84),Z5471,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1618,Z6960,Z1618,Z1618⟩,(R u113 Z2924 113),Z4444⟩⟩,⟨⟨⟨Z139,Z4828,Z139,Z139⟩,⟨Z1172,Z5653,Z1172,Z1172⟩,⟨(R Z2048 u111 111),(R Z7503 u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u128 Z3294 128)⟩,⟨⟨Z341,Z5227,Z341,Z341⟩,⟨Z1304,Z5827,Z1304,Z1304⟩,(R u45 (R u43 Z2394 43) 45),Z3613⟩,⟨⟨(R u109 Z664 109),(R Z5345 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u14 Z1522 14),Z6717,(R u14 Z1522 14),(R u14 Z1522 14)⟩,(R u49 Z2700 49),Z3983⟩,⟨⟨Z1042,Z5515,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7004 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2990,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4770,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,Z5549,Z1100,Z1100⟩,⟨(R u107 Z1819 107),Z7165,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R u65 Z225 65),Z4857,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1193,Z5697,Z1193,Z1193⟩,⟨Z2176,(R Z7602 u94 94),Z2176,Z2176⟩,Z3451⟩,⟨⟨(R Z376 u40 40),Z5257,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1343,Z6186,Z1343,Z1343⟩,Z2522,Z3708⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5384 u36 36) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1578,Z6824,Z1578,Z1578⟩,(R Z2782 u120 120),Z4043⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4789 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z5596,Z1119,Z1119⟩,⟨Z1939,(R Z7262 u94 94),Z1939,Z1939⟩,Z3158⟩,⟨⟨Z283,Z4888,Z283,Z283⟩,⟨Z1213,Z5737,Z1213,Z1213⟩,⟨(R u107 Z2233 107),Z7665,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3501⟩,⟨⟨(R u14 Z478 14),(R Z5279 u36 36),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u92 Z1393 92),Z6430,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u113 Z2558 113),Z3829⟩,⟨⟨(R Z932 u84 84),(R Z5445 u36 36),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1601,Z6913,Z1601,Z1601⟩,(R Z2837 u120 120),(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4812,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1151,(R Z5618 u36 36),Z1151,Z1151⟩,⟨Z1988,(R Z7435 u94 94),Z1988,Z1988⟩,(R Z3235 u64 64)⟩,⟨⟨Z320,Z5212,Z320,Z320⟩,⟨(R (R Z1253 u84 84) u120 120),Z5778,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2324 109),(R Z7778 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z5325 u84 84),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1492,(R Z6589 u94 94),Z1492,Z1492⟩,(R u60 (R u56 Z2639 56) 60),Z3876⟩,⟨⟨Z990,(R Z5475 u36 36),Z990,Z990⟩,⟨Z1625,Z6967,Z1625,Z1625⟩,Z2942,Z4470⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4832,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1177,Z5661,Z1177,Z1177⟩,⟨(R u104 Z2082 104),(R Z7534 u94 94),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3317⟩,⟨⟨Z347,Z5235,Z347,Z347⟩,⟨Z1313,Z5962,Z1313,Z1313⟩,(R u49 Z2505 49),Z3617⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z5353 u84 84),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1526,Z6726,Z1526,Z1526⟩,(R u113 Z2714 113),Z3998⟩,⟨⟨Z1065,Z5522,Z1065,Z1065⟩,⟨(R Z1754 u36 36),Z7018,(R Z1754 u36 36),(R Z1754 u36 36)⟩,(R Z2995 u124 124),Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,Z5565,Z1104,Z1104⟩,⟨Z1833,Z7215,Z1833,Z1833⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z232 65),Z4861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1197,Z5710,Z1197,Z1197⟩,⟨(R (R Z2203 u108 108) u110 110),Z7628,(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,Z3456⟩,⟨⟨(R u104 Z389 104),Z5261,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1353,Z6226,Z1353,Z1353⟩,(R u49 Z2530 49),Z3715⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5395 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,(R Z6851 u94 94),Z1582,Z1582⟩,Z2787,Z4202⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4793 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,Z5600,Z1128,Z1128⟩,⟨Z1962,(R Z7402 u94 94),Z1962,Z1962⟩,(R Z3181 u64 64)⟩,⟨⟨Z292,(R Z5193 u84 84),Z292,Z292⟩,⟨(R u56 Z1217 56),(R Z5753 u36 36),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u107 Z2240 107),Z7680,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3517⟩,⟨⟨(R u76 Z500 76),Z5290,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z6458 u94 94),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,(R u49 Z2588 49),Z3833⟩,⟨⟨Z941,(R Z5455 u36 36),Z941,Z941⟩,⟨Z1610,Z6935,Z1610,Z1610⟩,(R u56 Z2847 56),Z4379⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,Z5625,Z1155,Z1155⟩,⟨(R Z2020 u40 40),(R Z7457 u94 94),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u128 Z3239 128)⟩,⟨⟨Z328,Z5216,Z328,Z328⟩,⟨Z1279,(R Z5795 u36 36),Z1279,Z1279⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7789 u94 94),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3574⟩,⟨⟨Z618,(R (R Z5331 u36 36) u84 84),Z618,Z618⟩,⟨Z1510,Z6634,Z1510,Z1510⟩,(R (R Z2677 u84 84) u120 120),Z3880⟩,⟨⟨Z996,Z5486,Z996,Z996⟩,⟨(R (R Z1647 u28 28) u64 64),Z6975,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u60 Z2958 60),Z4514⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4839,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1181,Z5665,Z1181,Z1181⟩,⟨(R u112 (R u104 Z2090 104) 112),Z7558,(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,Z3328⟩,⟨⟨Z351,Z5239,Z351,Z351⟩,⟨Z1317,Z6042,Z1317,Z1317⟩,(R u113 Z2509 113),Z3635⟩,⟨⟨Z750,(R Z5363 u84 84),Z750,Z750⟩,⟨Z1532,Z6779,Z1532,Z1532⟩,(R u113 Z2725 113),Z4009⟩,⟨⟨Z1077,Z5531,Z1077,Z1077⟩,⟨Z1772,Z7095,Z1772,Z1772⟩,(R u60 (R u43 Z3005 43) 60),Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5576,Z1108,Z1108⟩,⟨(R u104 Z1875 104),Z7230,(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u45 Z3121 45)⟩,⟨⟨Z244,(R Z4869 u36 36),Z244,Z244⟩,⟨Z1204,(R Z5717 u36 36),Z1204,Z1204⟩,⟨(R u43 Z2211 43),(R Z7655 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3471⟩,⟨⟨(R u104 Z398 104),(R Z5268 u36 36),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1382 u28 28),Z6350,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2550 113),Z3756⟩,⟨⟨Z894,(R Z5407 u84 84),Z894,Z894⟩,⟨Z1587,Z6874,Z1587,Z1587⟩,Z2807,Z4232⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4801,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z5607,Z1140,Z1140⟩,⟨(R Z1969 u40 40),(R Z7414 u94 94),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z297 u78 78),(R Z5197 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1222,(R Z5760 u36 36),Z1222,Z1222⟩,⟨(R u45 Z2300 45),(R Z7702 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3525⟩,⟨⟨(R u43 Z532 43),Z5302,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1466,(R Z6497 u94 94),Z1466,Z1466⟩,(R u113 Z2605 113),Z3860⟩,⟨⟨Z962,Z5463,Z962,Z962⟩,⟨Z1614,Z6944,Z1614,Z1614⟩,(R (R u56 (R Z2865 u40 40) 56) u64 64),Z4418⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4824,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1163,Z5637,Z1163,Z1163⟩,⟨(R u104 Z2032 104),Z7479,(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u128 Z3246 128)⟩,⟨⟨Z334,Z5223,Z334,Z334⟩,⟨Z1292,(R Z5806 u36 36),Z1292,Z1292⟩,⟨(R u45 Z2337 45),Z7810,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3593⟩,⟨⟨(R u109 Z657 109),(R Z5340 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1516 u94 94),Z6678,(R Z1516 u94 94),(R Z1516 u94 94)⟩,Z2681,Z3884⟩,⟨⟨Z1005,Z5508,Z1005,Z1005⟩,⟨(R u128 (R u92 Z1669 92) 128),Z6980,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,Z2965,Z4548⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4843,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1185,(R Z5672 u36 36),Z1185,Z1185⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7573,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3353⟩,⟨⟨Z356,Z5246,Z356,Z356⟩,⟨Z1327,Z6074,Z1327,Z1327⟩,(R u113 Z2513 113),Z3675⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z5373 u36 36) u84 84),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u14 Z1538 14),Z6788,(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R u56 Z2748 56),(R Z4014 u36 36)⟩,⟨⟨Z1091,Z5535,Z1091,Z1091⟩,⟨Z1779,Z7110,Z1779,Z1779⟩,(R u107 Z3041 107),(R Z4600 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1097,Z5543,Z1097,Z1097⟩,⟨(R u43 Z1802 43),(R Z7142 u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u1 Z206 1),Z4851,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1190,Z5686,Z1190,Z1190⟩,⟨Z2155,(R Z7597 u94 94),Z2155,Z2155⟩,Z3388⟩,⟨⟨Z365,Z5251,Z365,Z365⟩,⟨(R u92 Z1336 92),Z6162,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u113 Z2518 113),Z3684⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z5381 u84 84),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1575,Z6814,Z1575,Z1575⟩,Z2778,Z4024⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4786 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,Z5590,Z1113,Z1113⟩,⟨Z1890,(R Z7257 u94 94),Z1890,Z1890⟩,(R u109 Z3147 109)⟩,⟨⟨(R u14 Z267 14),Z4881,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1209,Z5726,Z1209,Z1209⟩,⟨(R u43 Z2222 43),Z7662,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3496⟩,⟨⟨(R u65 Z449 65),Z5276,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1388 92),(R Z6414 u94 94),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u113 Z2555 113),Z3826⟩,⟨⟨Z928,Z5441,Z928,Z928⟩,⟨Z1592,Z6904,Z1592,Z1592⟩,(R Z2834 u120 120),Z4251⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4806,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1146 u94 94),Z5615,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z1981 104),Z7429,(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z3211⟩,⟨⟨Z309,(R Z5206 u84 84),Z309,Z309⟩,⟨(R (R Z1249 u84 84) u120 120),Z5772,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u45 Z2312 45),(R Z7771 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3547⟩,⟨⟨(R u107 Z551 107),(R Z5317 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1489,(R Z6585 u94 94),Z1489,Z1489⟩,(R u113 Z2617 113),Z3873⟩,⟨⟨(R Z985 u84 84),Z5472,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1620,(R Z6962 u94 94),Z1620,Z1620⟩,(R u113 Z2928 113),Z4462⟩⟩,⟨⟨⟨Z141,(R Z4829 u36 36),Z141,Z141⟩,⟨Z1173,Z5655,Z1173,Z1173⟩,⟨(R u112 (R u104 Z2077 104) 112),Z7504,(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,(R u128 (R u112 Z3300 112) 128)⟩,⟨⟨Z343,Z5229,Z343,Z343⟩,⟨Z1305,Z5837,Z1305,Z1305⟩,(R u45 (R u43 Z2395 43) 45),Z3614⟩,⟨⟨(R Z665 u78 78),(R Z5350 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1523,Z6718,Z1523,Z1523⟩,(R u113 Z2708 113),Z3984⟩,⟨⟨Z1044,Z5519,Z1044,Z1044⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7005 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2991,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4771,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,Z5550,Z1101,Z1101⟩,⟨(R u107 Z1827 107),Z7191,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z226 65),Z4858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1194,Z5707,Z1194,Z1194⟩,⟨Z2177,(R Z7603 u94 94),Z2177,Z2177⟩,Z3452⟩,⟨⟨Z380,Z5258,Z380,Z380⟩,⟨(R u92 Z1347 92),(R Z6198 u94 94),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u49 Z2525 49),Z3710⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5388 u36 36) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1579,Z6825,Z1579,Z1579⟩,(R Z2783 u120 120),Z4044⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4790 u36 36) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1122,Z5597,Z1122,Z1122⟩,⟨Z1943,(R Z7263 u94 94),Z1943,Z1943⟩,Z3176⟩,⟨⟨Z285,Z4892,Z285,Z285⟩,⟨(R u56 Z1214 56),Z5741,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u107 Z2234 107),Z7669,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3505⟩,⟨⟨(R u76 Z488 76),(R Z5283 u36 36),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u92 Z1394 92),Z6434,(R u92 Z1394 92),(R u92 Z1394 92)⟩,Z2575,Z3830⟩,⟨⟨(R Z933 u84 84),Z5446,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1606,Z6915,Z1606,Z1606⟩,(R Z2838 u120 120),(R (R Z4280 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1152,(R Z5619 u36 36),Z1152,Z1152⟩,⟨(R Z1994 u110 110),Z7442,(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R Z3236 u64 64)⟩,⟨⟨Z321,(R Z5213 u36 36),Z321,Z321⟩,⟨Z1254,(R Z5789 u36 36),Z1254,Z1254⟩,⟨(R u109 Z2325 109),(R Z7779 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3569⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z5326 u84 84),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1506,(R Z6590 u94 94),Z1506,Z1506⟩,(R u60 (R u56 Z2646 56) 60),Z3877⟩,⟨⟨Z992,(R Z5479 u36 36),Z992,Z992⟩,⟨(R u16 Z1628 16),Z6969,(R u16 Z1628 16),(R u16 Z1628 16)⟩,Z2946,Z4474⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4836,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1178,Z5662,Z1178,Z1178⟩,⟨(R u112 (R u104 Z2084 104) 112),(R Z7535 u94 94),(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,Z3321⟩,⟨⟨Z348,Z5236,Z348,Z348⟩,⟨Z1314,Z5978,Z1314,Z1314⟩,(R u113 Z2506 113),Z3619⟩,⟨⟨(R u14 Z688 14),(R (R Z5354 u36 36) u84 84),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u14 Z1527 14),Z6727,(R u14 Z1527 14),(R u14 Z1527 14)⟩,(R u113 Z2718 113),Z4004⟩,⟨⟨Z1068,Z5525,Z1068,Z1068⟩,⟨(R Z1755 u36 36),Z7028,(R Z1755 u36 36),(R Z1755 u36 36)⟩,(R Z2996 u124 124),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4775 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z5566,Z1105,Z1105⟩,⟨(R u104 Z1864 104),(R Z7218 u94 94),(R u104 Z1864 104),(R u104 Z1864 104)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z233 65),Z4862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,Z5711,Z1198,Z1198⟩,⟨(R (R Z2204 u108 108) u110 110),(R Z7634 u94 94),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,Z3458⟩,⟨⟨Z391,Z5262,Z391,Z391⟩,⟨(R Z1358 u94 94),Z6298,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u49 Z2531 49),Z3733⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5396 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1583,(R Z6852 u94 94),Z1583,Z1583⟩,(R u56 Z2795 56),Z4214⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4797 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1131,Z5601,Z1131,Z1131⟩,⟨(R Z1964 u40 40),Z7406,(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z294 u78 78),(R Z5194 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 Z1219 56),(R Z5754 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z7683,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3519⟩,⟨⟨(R u76 Z501 76),Z5291,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z6466,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,(R u113 Z2602 113),Z3854⟩,⟨⟨Z958,Z5456,Z958,Z958⟩,⟨Z1611,(R Z6937 u94 94),Z1611,Z1611⟩,(R u56 Z2853 56),Z4382⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4817 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z5626,Z1158,Z1158⟩,⟨(R Z2021 u40 40),(R Z7458 u94 94),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u128 Z3241 128)⟩,⟨⟨Z329,Z5220,Z329,Z329⟩,⟨Z1281,(R Z5800 u36 36),Z1281,Z1281⟩,⟨(R u45 Z2334 45),(R Z7791 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3575⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z5334 u84 84),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1513 u94 94),Z6638,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R (R Z2678 u84 84) u124 124),Z3881⟩,⟨⟨Z999,Z5487,Z999,Z999⟩,⟨(R u92 Z1656 92),Z6977,(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u60 Z2959 60),Z4516⟩⟩,⟨⟨⟨Z174,(R Z4840 u36 36),Z174,Z174⟩,⟨Z1182,Z5666,Z1182,Z1182⟩,⟨(R u112 (R u104 Z2093 104) 112),(R Z7569 u94 94),(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,Z3337⟩,⟨⟨Z353,Z5240,Z353,Z353⟩,⟨Z1324,Z6050,Z1324,Z1324⟩,(R u113 Z2510 113),Z3641⟩,⟨⟨Z764,(R (R Z5364 u36 36) u84 84),Z764,Z764⟩,⟨(R u14 Z1535 14),Z6780,(R u14 Z1535 14),(R u14 Z1535 14)⟩,(R u113 Z2726 113),Z4010⟩,⟨⟨Z1083,Z5532,Z1083,Z1083⟩,⟨Z1774,(R Z7098 u94 94),Z1774,Z1774⟩,(R u60 (R u43 Z3009 43) 60),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1109,Z5586,Z1109,Z1109⟩,⟨(R u104 Z1876 104),Z7234,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u45 Z3125 45)⟩,⟨⟨Z247,(R Z4870 u36 36),Z247,Z247⟩,⟨(R u56 Z1205 56),(R Z5718 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u43 Z2212 43),(R Z7656 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3488⟩,⟨⟨(R Z400 u80 80),Z5269,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1383 u28 28),Z6354,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2551 113),Z3763⟩,⟨⟨Z904,(R Z5417 u84 84),Z904,Z904⟩,⟨Z1588,Z6888,Z1588,Z1588⟩,Z2828,Z4245⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4802,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u94 94),(R Z5608 u36 36),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1970 104),Z7418,(R u104 Z1970 104),(R u104 Z1970 104)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z298 u78 78),(R Z5198 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1229,Z5762,Z1229,Z1229⟩,⟨(R u45 Z2301 45),(R Z7703 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3531⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5312,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1467,(R Z6499 u94 94),Z1467,Z1467⟩,(R u113 Z2612 113),Z3861⟩,⟨⟨Z979,(R Z5464 u36 36),Z979,Z979⟩,⟨Z1615,Z6947,Z1615,Z1615⟩,(R (R u56 (R Z2866 u40 40) 56) u64 64),Z4426⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4825,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,Z5641,Z1164,Z1164⟩,⟨Z2035,Z7484,Z2035,Z2035⟩,Z3255⟩,⟨⟨Z335,Z5224,Z335,Z335⟩,⟨Z1293,(R Z5816 u36 36),Z1293,Z1293⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7844,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3595⟩,⟨⟨(R u109 Z659 109),(R Z5341 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1517 u94 94),Z6682,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2688 49),Z3885⟩,⟨⟨Z1008,Z5509,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6983 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2978,(R Z4553 u36 36)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4847,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1186,(R Z5673 u36 36),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7574,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3357⟩,⟨⟨(R u16 Z358 16),Z5247,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1329 u28 28),Z6089,(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u113 Z2514 113),Z3677⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5374 u84 84),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u14 Z1539 14),Z6794,(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u56 Z2749 56),(R Z4015 u36 36)⟩,⟨⟨Z1093,Z5536,Z1093,Z1093⟩,⟨Z1780,Z7113,Z1780,Z1780⟩,(R u107 Z3042 107),(R Z4616 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4768 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1098,Z5544,Z1098,Z1098⟩,⟨(R u107 Z1815 107),Z7149,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u1 Z213 1),Z4852,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1191,Z5687,Z1191,Z1191⟩,⟨Z2169,(R Z7600 u94 94),Z2169,Z2169⟩,Z3395⟩,⟨⟨(R u16 Z367 16),Z5252,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u92 Z1337 92),Z6178,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u113 Z2519 113),Z3686⟩,⟨⟨(R (R u16 (R Z802 u12 12) 16) u48 48),(R (R Z5382 u36 36) u84 84),(R (R u16 (R Z802 u12 12) 16) u48 48),(R (R u16 (R Z802 u12 12) 16) u48 48)⟩,⟨Z1576,(R Z6820 u94 94),Z1576,Z1576⟩,Z2780,Z4028⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4787 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5591,Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R Z7260 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z276,Z4882,Z276,Z276⟩,⟨(R u56 Z1210 56),Z5731,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u43 Z2224 43),Z7663,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3498⟩,⟨⟨Z455,(R Z5277 u36 36),Z455,Z455⟩,⟨(R u92 Z1390 92),Z6418,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u113 Z2556 113),Z3827⟩,⟨⟨(R Z930 u84 84),Z5443,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1596,Z6905,Z1596,Z1596⟩,(R Z2835 u120 120),Z4252⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4807,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u94 94),Z5616,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 Z1982 104),Z7430,(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R Z3232 u64 64)⟩,⟨⟨Z310,(R Z5207 u84 84),Z310,Z310⟩,⟨(R Z1251 u120 120),Z5773,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2322 109),(R Z7772 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3560⟩,⟨⟨(R u107 Z556 107),(R (R Z5318 u36 36) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1490,(R Z6586 u94 94),Z1490,Z1490⟩,Z2626,Z3874⟩,⟨⟨(R Z986 u84 84),(R Z5473 u36 36),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1621,Z6963,Z1621,Z1621⟩,(R u113 Z2934 113),Z4466⟩⟩,⟨⟨⟨Z147,Z4830,Z147,Z147⟩,⟨Z1175,Z5656,Z1175,Z1175⟩,⟨(R u104 Z2079 104),Z7507,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u128 (R u112 Z3306 112) 128)⟩,⟨⟨Z344,Z5233,Z344,Z344⟩,⟨Z1307,Z5842,Z1307,Z1307⟩,(R u49 Z2490 49),Z3615⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5351 u84 84),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1524,Z6719,Z1524,Z1524⟩,(R u113 Z2712 113),(R Z3986 u84 84)⟩,⟨⟨Z1057,Z5520,Z1057,Z1057⟩,⟨Z1731,(R Z7006 u94 94),Z1731,Z1731⟩,(R Z2993 u124 124),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4772,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,(R Z5553 u36 36),Z1102,Z1102⟩,⟨(R u107 Z1828 107),(R Z7193 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4859 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1195,(R Z5708 u36 36),Z1195,Z1195⟩,⟨Z2178,Z7608,Z2178,Z2178⟩,Z3454⟩,⟨⟨(R u104 Z383 104),(R Z5259 u36 36),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 Z1348 92),Z6214,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u49 Z2526 49),Z3712⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5389 u36 36) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1580,Z6826,Z1580,Z1580⟩,(R Z2784 u120 120),Z4046⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4791 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1124,Z5598,Z1124,Z1124⟩,⟨Z1949,Z7398,Z1949,Z1949⟩,(R Z3179 u64 64)⟩,⟨⟨Z286,Z4893,Z286,Z286⟩,⟨Z1215,Z5742,Z1215,Z1215⟩,⟨(R u107 Z2238 107),Z7678,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3506⟩,⟨⟨(R u76 Z489 76),(R Z5284 u36 36),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u92 Z1395 92),Z6438,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u49 Z2576 49),Z3831⟩,⟨⟨Z934,Z5452,Z934,Z934⟩,⟨Z1608,Z6933,Z1608,Z1608⟩,(R u56 Z2841 56),Z4370⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4814,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1153,(R Z5623 u36 36),Z1153,Z1153⟩,⟨Z1996,(R Z7453 u94 94),Z1996,Z1996⟩,Z3237⟩,⟨⟨Z323,Z5214,Z323,Z323⟩,⟨Z1255,(R Z5790 u36 36),Z1255,Z1255⟩,⟨(R u109 Z2326 109),(R Z7787 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3570⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z5328 u84 84),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1507,(R Z6594 u94 94),Z1507,Z1507⟩,(R (R Z2675 u120 120) u124 124),Z3878⟩,⟨⟨Z993,(R Z5480 u36 36),Z993,Z993⟩,⟨(R u16 Z1633 16),(R Z6973 u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u60 Z2949 60),(R Z4480 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4837,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1179,(R Z5663 u36 36),Z1179,Z1179⟩,⟨(R u112 (R u104 Z2086 104) 112),(R Z7537 u94 94),(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,Z3322⟩,⟨⟨Z349,Z5237,Z349,Z349⟩,⟨Z1315,Z6022,Z1315,Z1315⟩,(R u113 Z2507 113),Z3620⟩,⟨⟨(R u14 Z696 14),(R Z5361 u84 84),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u14 Z1529 14),Z6736,(R u14 Z1529 14),(R u14 Z1529 14)⟩,(R u113 Z2719 113),Z4006⟩,⟨⟨Z1070,Z5526,Z1070,Z1070⟩,⟨Z1768,Z7032,Z1768,Z1768⟩,(R Z2998 u124 124),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,Z5571,Z1106,Z1106⟩,⟨(R u104 Z1869 104),Z7223,(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z237 65),Z4866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1200,Z5715,Z1200,Z1200⟩,⟨(R Z2205 u108 108),(R Z7652 u94 94),(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3464⟩,⟨⟨(R u104 Z392 104),Z5266,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1360,Z6302,Z1360,Z1360⟩,(R u49 Z2532 49),Z3735⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5397 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,(R Z6853 u94 94),Z1584,Z1584⟩,(R u56 Z2796 56),Z4216⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4798 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1133,Z5602,Z1133,Z1133⟩,⟨(R Z1966 u40 40),Z7411,(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z3183⟩,⟨⟨(R Z295 u78 78),(R Z5195 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 Z1220 56),(R Z5755 u36 36),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7697 u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3521⟩,⟨⟨(R Z510 u78 78),Z5292,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 (R u76 Z1451 76) 92),Z6478,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,(R u113 Z2603 113),Z3858⟩,⟨⟨Z959,Z5457,Z959,Z959⟩,⟨Z1612,Z6941,Z1612,Z1612⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z4388 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4819,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,Z5630,Z1160,Z1160⟩,⟨(R u104 Z2026 104),(R Z7459 u94 94),(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R u128 Z3242 128)⟩,⟨⟨Z331,Z5221,Z331,Z331⟩,⟨Z1286,(R Z5801 u36 36),Z1286,Z1286⟩,⟨(R u45 Z2335 45),(R Z7792 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3589⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z5338 u84 84),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1514 u94 94),Z6646,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z3882⟩,⟨⟨Z1001,Z5492,Z1001,Z1001⟩,⟨(R u128 (R u92 Z1658 92) 128),Z6978,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,(R u60 Z2961 60),(R Z4520 u36 36)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4841,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1183,Z5670,Z1183,Z1183⟩,⟨(R (R u104 Z2098 104) u120 120),Z7570,(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,Z3351⟩,⟨⟨Z354,Z5241,Z354,Z354⟩,⟨Z1325,Z6054,Z1325,Z1325⟩,(R u113 Z2511 113),Z3671⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5367 u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u14 Z1536 14),Z6781,(R u14 Z1536 14),(R u14 Z1536 14)⟩,Z2731,Z4011⟩,⟨⟨Z1089,(R Z5533 u36 36),Z1089,Z1089⟩,⟨Z1775,Z7103,Z1775,Z1775⟩,(R u43 Z3018 43),(R Z4592 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z5587,Z1110,Z1110⟩,⟨Z1879,Z7235,Z1879,Z1879⟩,(R u109 Z3134 109)⟩,⟨⟨(R u14 Z261 14),(R Z4874 u36 36),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1206,(R Z5719 u36 36),Z1206,Z1206⟩,⟨(R u43 Z2213 43),(R Z7657 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3489⟩,⟨⟨(R u1 Z414 1),Z5270,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1384 u28 28),Z6394,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2552 113),Z3767⟩,⟨⟨Z906,Z5421,Z906,Z906⟩,⟨Z1589,Z6889,Z1589,Z1589⟩,Z2829,Z4246⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4803,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u94 94),Z5609,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z1972 104),Z7419,(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z3189⟩,⟨⟨(R Z299 u78 78),(R (R Z5199 u36 36) u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1230,Z5766,Z1230,Z1230⟩,⟨(R u45 Z2309 45),Z7708,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3540⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5314 u84 84),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1468,Z6526,Z1468,Z1468⟩,(R u113 Z2613 113),Z3862⟩,⟨⟨Z981,Z5465,Z981,Z981⟩,⟨Z1616,Z6954,Z1616,Z1616⟩,Z2916,Z4428⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1165,Z5642,Z1165,Z1165⟩,⟨Z2038,Z7489,Z2038,Z2038⟩,(R Z3263 u111 111)⟩,⟨⟨Z336,Z5225,Z336,Z336⟩,⟨Z1301,Z5817,Z1301,Z1301⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7849,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3596⟩,⟨⟨(R u109 Z660 109),(R Z5342 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,Z6694,Z1518,Z1518⟩,(R u49 Z2694 49),Z3886⟩,⟨⟨(R Z1014 u28 28),Z5510,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7001 u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2979,(R Z4554 u36 36)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4848,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1187,(R Z5678 u36 36),Z1187,Z1187⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7576,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3382⟩,⟨⟨Z359,Z5248,Z359,Z359⟩,⟨(R Z1330 u28 28),Z6094,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2515 113),Z3680⟩,⟨⟨(R Z776 u111 111),(R Z5375 u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1572,Z6801,Z1572,Z1572⟩,(R u56 Z2750 56),(R Z4016 u36 36)⟩,⟨⟨Z1094,Z5540,Z1094,Z1094⟩,⟨Z1782,Z7114,Z1782,Z1782⟩,(R u107 Z3044 107),(R Z4620 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21554 ok21554)

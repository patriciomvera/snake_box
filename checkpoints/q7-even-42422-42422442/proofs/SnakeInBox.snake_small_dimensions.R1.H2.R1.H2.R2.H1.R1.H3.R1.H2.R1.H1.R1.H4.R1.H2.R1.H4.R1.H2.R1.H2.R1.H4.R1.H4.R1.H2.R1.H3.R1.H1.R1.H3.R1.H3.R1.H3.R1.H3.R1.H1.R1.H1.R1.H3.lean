import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 131955086458956) (lf 123705863954585) (lf 123705863954585)) (node (lf 1044953874296258756) (lf 1071933684510752780) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 15638257831)) (node (node (lf 9740205143287027277828) (lf 3539321) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1342130966965346338) (lf 639585919447449608) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 53331750395977) (lf 127554087092304) (lf 53331750395977) (lf 53331750395977)) (lf 16175194319)) (node (node (lf 113809185431687) (lf 954870333990141982) (lf 113809185431687) (lf 113809185431687)) (node (lf 134152365310100) (lf 1062972118612672548) (lf 134152365310100) (lf 134152365310100)) (node (lf 729173) (lf 140749837041720) (lf 729173) (lf 729173)) (lf 1693418338862825528)) (node (node (lf 3691241495) (lf 819749700382408728) (lf 3691241495) (lf 3691241495)) (node (lf 35738356228145) (lf 17180549200) (lf 35738356228145) (lf 35738356228145)) (lf 1585320401457348696) (lf 3244303))) (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 6863008537417445982238) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 1062927584633421838) (lf 59928551710789) (lf 59928551710789)) (lf 15638241481)) (node (node (lf 7379382255801213173892) (lf 10939924496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129753983303844) (lf 1004392886252634124) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728707) (lf 1071946878650023972) (lf 1728707) (lf 1728707)) (lf 62129722695729)) (node (node (lf 26939175854089) (lf 1144030866671910996) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076626847213796245654) (lf 116009885745194) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 1044942872669454404) (lf 1007709) (lf 1007709)) (lf 1144052310303654074)) (node (node (lf 10330573011789929414664) (lf 113260301500446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 666607517010395144) (lf 1613893) (lf 1613893)) (lf 942187) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 7600896327959819272246) (lf 15369347237) (lf 15369347237)) (node (lf 130306960629901) (lf 91270203179046) (lf 130306960629901) (lf 130306960629901)) (lf 1941613)) (node (node (lf 13624500363) (lf 1409059) (lf 13624500363) (lf 13624500363)) (node (lf 167133284139057) (lf 78070896263182) (lf 167133284139057) (lf 167133284139057)) (node (lf 9002984002601856041108) (lf 140748897370154) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753663525096)) (node (node (lf 79724123619464) (lf 837764098355052560) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526425) (lf 14965784624) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 140753326932048) (lf 2056415) (lf 2056415)) (lf 1153061708850118878)) (node (node (lf 7969714099905612644488) (lf 105565330604086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412634141899923931268) (lf 140746615554056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8929278100447367282850) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 11208532105) (lf 9371873833230728282170) (lf 11208532105) (lf 11208532105)) (node (lf 131405532684431) (lf 101165807681592) (lf 131405532684431) (lf 131405532684431)) (lf 1080994217999302828)) (node (node (lf 774698310208405636) (lf 13423370312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133602945163411) (lf 14161281086) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777863) (lf 130849266335792) (lf 1777863) (lf 1777863)) (lf 134706416615636)) (node (node (lf 1243006692703223812) (lf 8265069165716397735952) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126002723126591642) (lf 122608700391486) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101305045) (lf 3252619)) (node (node (lf 34636696870935) (lf 109964048269376) (lf 34636696870935) (lf 34636696870935)) (node (lf 40136939708425) (lf 1153049057083326472) (lf 40136939708425) (lf 40136939708425)) (lf 15906676901) (lf 3211577)))) (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 106113677861009) (lf 131955220676686) (lf 106113677861009) (lf 106113677861009)) (node (lf 1044953874296258696) (lf 1153052355886694412) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15503777959)) (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772000427) (lf 1004396184519131144) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395921) (lf 17181179984) (lf 53331750395921) (lf 53331750395921)) (lf 17114718439)) (node (node (lf 10671480971) (lf 900827140072210486) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 950352991003951142) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 1153051259327840312) (lf 6510288921) (lf 6510288921)) (lf 1693417238545760312)) (node (node (lf 12282175639) (lf 7822239225953552613400) (lf 12282175639) (lf 12282175639)) (node (lf 12953518240) (lf 1099005867393450088) (lf 12953518240) (lf 12953518240)) (lf 141302345474209) (lf 3178773))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 9371765731446508404766) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 140747420860436) (lf 59928551661581) (lf 59928551661581)) (lf 7449976939)) (node (node (lf 2885787659) (lf 837748700024881168) (lf 2885787659) (lf 2885787659)) (node (lf 129753983254668) (lf 1004410478438940684) (lf 129753983254668) (lf 129753983254668)) (node (lf 64327135043605) (lf 1044925280483409956) (lf 64327135043605) (lf 64327135043605)) (lf 13577312605488510795824)) (node (node (lf 44531361882121) (lf 11543904272) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 116009885892650) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007699) (lf 9003056050843736145988) (lf 1007699) (lf 1007699)) (lf 2089087)) (node (node (lf 10330573028832560971784) (lf 139648580960286) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681079912863791333380) (lf 87970057682952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990885) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3260771) (lf 11074117765) (lf 11074117765)) (node (lf 1324114369164140578) (lf 8855301946572114755638) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1062970472097464460) (lf 93469226434602) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7315693645)) (node (node (lf 9887797105876965343236) (lf 12214255651) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11289668611578869858322) (lf 1071979316391034894) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974937) (lf 101159230963760) (lf 974937) (lf 974937)) (lf 16846332147)) (node (node (lf 1812111379) (lf 7379535378184181071888) (lf 1812111379) (lf 1812111379)) (node (lf 4228341811) (lf 14160625712) (lf 4228341811) (lf 4228341811)) (node (lf 1728667) (lf 1153051262549065832) (lf 1728667) (lf 1728667)) (lf 141304358772929)) (node (node (lf 7969822190145161560200) (lf 116560447045686) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5302198343) (lf 74772159905800) (lf 5302198343) (lf 5302198343)) (lf 7047258149) (lf 3244337))) (node (node (node (lf 10134610055) (lf 3441009) (lf 10134610055) (lf 10134610055)) (node (lf 15637733513) (lf 8265060189303468556360) (lf 15637733513) (lf 15637733513)) (node (lf 1071978770998018190) (lf 140749837697080) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 69826572574799)) (node (node (lf 1171471) (lf 14227767331) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 130856850292846) (lf 12416606357) (lf 12416606357)) (node (lf 2023635) (lf 1071984262045827120) (lf 2023635) (lf 2023635)) (lf 974951)) (node (node (lf 10268876947) (lf 11543969816) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244511) (lf 130856849883198) (lf 35738356244511) (lf 35738356244511)) (lf 1826911) (lf 3318163)) (node (node (lf 10551960982613777367054) (lf 123158187999296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 639588118269378572) (lf 44535120437257) (lf 44535120437257)) (lf 1892455) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 864779649745617040) (lf 139652204838996) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5167996939) (lf 738668409583337486) (lf 5167996939) (lf 5167996939)) (lf 7047274569)) (node (node (lf 110510650499205) (lf 3359103) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772115115) (lf 74773166686216) (lf 15772115115) (lf 15772115115)) (node (lf 62127843385361) (lf 140753327358060) (lf 62127843385361) (lf 62127843385361)) (lf 1974385)) (node (node (lf 113810124955783) (lf 1080966172666970147) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104703966975552176150) (lf 1044957720237375526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272277) (lf 140750642249790) (lf 15101272277) (lf 15101272277)) (lf 1007723)) (node (node (lf 12282224791) (lf 7822320290746845429784) (lf 12282224791) (lf 12282224791)) (node (lf 140750441873568) (lf 5239505895649074839560) (lf 140750441873568) (lf 140750441873568)) (lf 9445746397716005191840) (lf 3326229))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 160535408844834) (lf 9371810767442782191646) (lf 160535408844834) (lf 160535408844834)) (node (lf 100344827939109294114947084) (lf 1153049057888632852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846266603)) (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (node (lf 16040386703) (lf 140752454778892) (lf 16040386703) (lf 16040386703)) (node (lf 134704738771141) (lf 1153049058962374692) (lf 134704738771141) (lf 134704738771141)) (lf 141303419363565)) (node (node (lf 10035389090457605750796) (lf 109960827043856) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1405158271937331224) (lf 1062965521945559082) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1007643) (lf 1153052359644790852) (lf 1007643) (lf 1007643)) (lf 14093884494345342271550)) (node (node (lf 101715631349911) (lf 13423181896) (lf 101715631349911) (lf 101715631349911)) (node (lf 125907840344261) (lf 747672309095251976) (lf 125907840344261) (lf 125907840344261)) (lf 1990887) (lf 3260709))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 1368199) (lf 7822284280641524072506) (lf 1368199) (lf 1368199)) (node (lf 61028197556295) (lf 107762877497392) (lf 61028197556295) (lf 61028197556295)) (lf 132507057823949)) (node (node (lf 1207006482650996740) (lf 12483584058) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12550856883) (lf 122605479002132) (lf 12550856883) (lf 12550856883)) (node (lf 778311) (lf 1098979471933243440) (lf 778311) (lf 778311)) (lf 16846315699)) (node (node (lf 10403094675) (lf 9371783738148436525072) (lf 10403094675) (lf 10403094675)) (node (lf 8254873643) (lf 130856849883184) (lf 8254873643) (lf 8254873643)) (node (lf 9224371956932425629850) (lf 1153055660864077932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304291655872)) (node (node (lf 3959676955) (lf 105565599039546) (lf 3959676955) (lf 3959676955)) (node (lf 15503794375) (lf 140746615668744) (lf 15503794375) (lf 15503794375)) (lf 7852564517) (lf 3277107))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 8265096218100487585864) (lf 15637880969) (lf 15637880969)) (node (lf 62127843434573) (lf 129753110380606) (lf 62127843434573) (lf 62127843434573)) (lf 13503584177088541540430)) (node (node (lf 43432789794823) (lf 15033720928) (lf 43432789794823) (lf 43432789794823)) (node (lf 16443138197) (lf 950352990869733412) (lf 16443138197) (lf 16443138197)) (node (lf 1826967) (lf 140753326932016) (lf 1826967) (lf 1826967)) (lf 16577880247)) (node (node (lf 117108257235077) (lf 109961363914776) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956063) (lf 1099000917779185732) (lf 69823350956063) (lf 69823350956063)) (lf 778271) (lf 3383707)) (node (node (lf 88521357582479) (lf 113263120072776) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135164195684672269221896) (lf 140748226920460) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7047274535) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624741008) (lf 819749700785061918) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893197963) (lf 1153022669206519822) (lf 13893197963) (lf 13893197963)) (lf 132506789404873)) (node (node (lf 10268844169) (lf 3473791) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125925) (lf 1071979315988381704) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 747687703466000420) (lf 1728595) (lf 1728595)) (lf 62129856913489)) (node (node (lf 1187857) (lf 927851487487967304) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 122606955397162) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272217) (lf 17180524606) (lf 15101272217) (lf 15101272217)) (lf 17114816747)) (node (node (lf 31337759301653) (lf 102265185058846) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 720654014831771656) (lf 581699) (lf 581699)) (lf 876645) (lf 3473689))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 954865387127341114) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871693) (lf 90170691551268) (lf 130305886871693) (lf 130305886871693)) (lf 16040943819)) (node (node (lf 10403045515) (lf 900827138058944536) (lf 10403045515) (lf 10403045515)) (node (lf 15973302414) (lf 1004396184921784334) (lf 15973302414) (lf 15973302414)) (node (lf 134704470204565) (lf 1098969576328790054) (lf 134704470204565) (lf 134704470204565)) (lf 1153054011731837160)) (node (node (lf 88520417992845) (lf 123154966773776) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953526455) (lf 1099000916034355242) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 1099005860212703312) (lf 1810635) (lf 1810635)) (lf 141304358953199)) (node (node (lf 101715631349897) (lf 15033794656) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377247941) (lf 74772159791112) (lf 125908377247941) (lf 125908377247941)) (lf 1925315) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 12282290311) (lf 8855337977568157040698) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929432590) (lf 130852622024752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1080994218402152652)) (node (node (lf 95117487743109) (lf 12885450816) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308986035) (lf 122606553661476) (lf 16308986035) (lf 16308986035)) (node (lf 974871) (lf 1044942872669356080) (lf 974871) (lf 974871)) (lf 958565)) (node (node (lf 7748434236364146507923) (lf 8855337954478412857360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 137451504287914) (lf 122607895035960) (lf 137451504287914) (lf 137451504287914)) (lf 794717) (lf 3187075)) (node (node (lf 12550627475) (lf 116560715481146) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 1071931485487497224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241477) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279761125512) (lf 8855446073854818779212) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535523123217) (lf 1062957274937262148) (lf 44535523123217) (lf 44535523123217)) (lf 132507192058063)) (node (node (lf 9731956875) (lf 17047249022) (lf 9731956875) (lf 9731956875)) (node (lf 16443023509) (lf 1004410480049553444) (lf 16443023509) (lf 16443023509)) (node (lf 9076798002143725928598) (lf 9003074055346641010738) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1144050111280365750)) (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 129756532932688) (lf 69823216672799) (lf 69823216672799)) (lf 1826975) (lf 3244301)) (node (node (lf 999887088878010510) (lf 139651399532616) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 128106595147913) (lf 1071933684510490636) (lf 128106595147913) (lf 128106595147913)) (lf 6912794663) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 106113677910161) (lf 139651667968076) (lf 106113677910161) (lf 106113677910161)) (node (lf 972888033719779464) (lf 1098955282677628940) (lf 972888033719779464) (lf 972888033719779464)) (lf 16040911047)) (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 1342130965958639626) (lf 1004384089891045384) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843418185) (lf 129753110380624) (lf 62127843418185) (lf 62127843418185)) (lf 140203773485263)) (node (node (lf 10671497359) (lf 107214598930486) (lf 10671497359) (lf 10671497359)) (node (lf 134152767963284) (lf 1071979317867429924) (lf 134152767963284) (lf 134152767963284)) (node (lf 5973385241) (lf 1153049060304551992) (lf 5973385241) (lf 5973385241)) (lf 1693418338862694456)) (node (node (lf 10268893331) (lf 954857689203769368) (lf 10268893331) (lf 10268893331)) (node (lf 4362543153) (lf 1062977070374420584) (lf 4362543153) (lf 4362543153)) (lf 1585320401457348688) (lf 3375377))) (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 7084369466302363254814) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 1098956382189256718) (lf 42336231399437) (lf 42336231399437)) (lf 16175145161)) (node (node (lf 1138699) (lf 13087408144) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 1004393985764278284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1990867) (lf 140748494716964) (lf 1990867) (lf 1990867)) (lf 62129722499121)) (node (node (lf 44531361898505) (lf 1144046259834699888) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986675685179542) (lf 122606955511850) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 761883) (lf 1071964470836330564) (lf 761883) (lf 761883)) (lf 1007733)) (node (node (lf 10330573028832560988180) (lf 116558836432926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 46734412161093) (lf 87970057420808) (lf 46734412161093) (lf 46734412161093)) (lf 106994141370981130044981282) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 7822257256844736544822) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464516) (lf 140748629737510) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7315742797)) (node (node (lf 7453250302387237781643) (lf 1409187) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 167133284016144) (lf 122605076611086) (lf 167133284016144) (lf 167133284016144)) (node (lf 9003002017000365523092) (lf 1098971775352045610) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852679219)) (node (node (lf 87970662170764) (lf 864785696119324688) (lf 87970662170764) (lf 87970662170764)) (node (lf 1515673) (lf 116011630624816) (lf 1515673) (lf 1515673)) (node (lf 1826971) (lf 140753461166160) (lf 1826971) (lf 1826971)) (lf 1148555360443678942)) (node (node (lf 7969822190145161576596) (lf 109963377180726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670170696942895236) (lf 801715505831755784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876069) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 15637733541) (lf 8855392020763685584954) (lf 15637733541) (lf 15637733541)) (node (lf 1071978770998051014) (lf 882806692772347960) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1957999)) (node (node (lf 918813498284261508) (lf 13691543628) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133603213598867) (lf 14966587454) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023641) (lf 134148203872304) (lf 2023641) (lf 2023641)) (lf 2023543)) (node (node (lf 1243039678253408274) (lf 8855364976076177129488) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 532539) (lf 14160625726) (lf 532539) (lf 532539)) (lf 15101305037) (lf 3260675)) (node (node (lf 10551960965571011592206) (lf 112163071557696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874311) (lf 1153051256106614792) (lf 57729796874311) (lf 57729796874311)) (lf 16443547845) (lf 3244349)))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 123705863905425) (lf 139651802185806) (lf 123705863905425) (lf 123705863905425)) (node (lf 1044953874296242312) (lf 87970460073998) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 9076870068535266164902)) (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 102815948431499) (lf 122604673695752) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843418129) (lf 140753058922600) (lf 62127843418129) (lf 62127843418129)) (lf 16040911055)) (node (node (lf 113810124955787) (lf 954870335600754742) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930791) (lf 1004396186532397094) (lf 34638441930791) (lf 34638441930791)) (node (lf 729161) (lf 1153055657374416952) (lf 729161) (lf 729161)) (lf 2056315)) (node (node (lf 10671546515) (lf 7527136356769936703512) (lf 10671546515) (lf 10671546515)) (node (lf 17181450424) (lf 1071986468652433516) (lf 17181450424) (lf 17181450424)) (lf 141302345441441) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 7084387480700872769566) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 1153029266679037972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315742763)) (node (node (lf 2885804043) (lf 900827137522073616) (lf 2885804043) (lf 2885804043)) (node (lf 11476983951) (lf 1044957718492545036) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632900) (lf 1071946878650286116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13577312605488242360368)) (node (node (lf 44533509398541) (lf 100065222246416) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543159) (lf 122606955659306) (lf 4362543159) (lf 4362543159)) (node (lf 679963) (lf 1153049061109858372) (lf 679963) (lf 679963)) (lf 14093884496544902529118)) (node (node (lf 88520954929301) (lf 12215222326) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926681115941660810297348) (lf 140748226887688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876163) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 1324114368157466630) (lf 9371810780636921724982) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1062970472097415308) (lf 140748898172970) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 13429734148749317144652)) (node (node (lf 9887797105876965343236) (lf 12215148598) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11289920815357227327522) (lf 1004392886789505044) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 729111) (lf 101160438923312) (lf 729111) (lf 729111)) (lf 16443662515)) (node (node (lf 3422724115) (lf 7600896307069098344464) (lf 3422724115) (lf 3422724115)) (node (lf 4228341803) (lf 14965932080) (lf 4228341803) (lf 4228341803)) (node (lf 2056395) (lf 1153052362060709992) (lf 2056395) (lf 2056395)) (lf 141303419248833)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (node (lf 5302181895) (lf 1044909887320473608) (lf 5302181895) (lf 5302181895)) (lf 7315693637) (lf 3162419))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 12416491657) (lf 8855355999663247949896) (lf 12416491657) (lf 12416491657)) (node (lf 8781650092016033906830) (lf 107762877497406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13503584177088541573222)) (node (node (lf 17043571204103) (lf 14228414548) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443187379) (lf 17181179987) (lf 16443187379) (lf 16443187379)) (node (lf 1728663) (lf 1099005860212703280) (lf 1728663) (lf 1728663)) (lf 974903)) (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956091) (lf 17181696062) (lf 69823350956091) (lf 69823350956091)) (lf 794719) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 131954281152576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259970569) (lf 1152999579327774732) (lf 57729259970569) (lf 57729259970569)) (lf 7449944167) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 131956428636256) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893214411) (lf 828740400520232974) (lf 13893214411) (lf 13893214411)) (lf 7047258185)) (node (node (lf 10268778629) (lf 3383707) (lf 10268778629) (lf 10268778629)) (node (lf 129205167022219) (lf 122604673957896) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192721) (lf 1099009161700474990) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946281)) (node (node (lf 13892706439) (lf 1080966172667043898) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 1062972118746890278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 127550328799294) (lf 14564368585) (lf 14564368585)) (lf 1007675)) (node (node (lf 12282159239) (lf 8265096191712208519192) (lf 12282159239) (lf 12282159239)) (node (lf 140750441873568) (lf 720652915320127496) (lf 140750441873568) (lf 140750441873568)) (lf 1153045214564941984) (lf 3375385))) (node (node (node (lf 1409392645) (lf 3473755) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069256880132) (lf 9371873817837565493278) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100344827939109294114897932) (lf 1153052356423565332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906726091)) (node (node (lf 10403029131) (lf 13087473688) (lf 10403029131) (lf 10403029131)) (node (lf 11409866894) (lf 122606285078542) (lf 11409866894) (lf 11409866894)) (node (lf 119311307415701) (lf 9003074047650059616292) (lf 119311307415701) (lf 119311307415701)) (lf 141303419363561)) (node (node (lf 10035389090457605750792) (lf 112159850332176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953526455) (lf 1071972721200316458) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 1153055658179723332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457101795695841518534718)) (node (node (lf 88520954912905) (lf 13691617356) (lf 88520954912905) (lf 88520954912905)) (node (lf 112713432342661) (lf 747672310303211528) (lf 112713432342661) (lf 112713432342661)) (lf 1892547) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1892519) (lf 9371810782835944980538) (lf 1892519) (lf 1892519)) (node (lf 100949364644900102929465414) (lf 10738073648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057823917)) (node (node (lf 95117487743115) (lf 13087752250) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 1004410478975811604) (lf 12282388627) (lf 12282388627)) (node (lf 778263) (lf 5369217072) (lf 778263) (lf 778263)) (lf 9224480056519836713138)) (node (node (lf 12013707411) (lf 7527172381168909221904) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 134155384815664) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1153055660998295662) (lf 1810525) (lf 1810525)) (lf 1157564758318907584)) (node (node (lf 10671579283) (lf 109963645616186) (lf 10671579283) (lf 10671579283)) (node (lf 13490512007) (lf 882780299124572168) (lf 13490512007) (lf 13490512007)) (lf 6778560549) (lf 3309875))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 101166211170440) (lf 8855446071655795523656) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535523155985) (lf 17181179966) (lf 44535523155985) (lf 44535523155985)) (lf 140203907735787)) (node (node (lf 9961593097067841052682) (lf 15033983072) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416491669) (lf 1004396186398179364) (lf 12416491669) (lf 12416491669)) (node (lf 2023623) (lf 140753461166128) (lf 2023623) (lf 2023623)) (lf 17114783975)) (node (node (lf 14295441557) (lf 112160387203096) (lf 14295441557) (lf 14295441557)) (node (lf 34638576148511) (lf 127550328823888) (lf 34638576148511) (lf 34638576148511)) (lf 1843423) (lf 3211529)) (node (node (lf 8191075032088930599054) (lf 116561655005256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 738667310071709708) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449927751) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 1008911880453030032) (lf 918828892587393054) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15772246155) (lf 140747018321934) (lf 15772246155) (lf 15772246155)) (lf 16175145191)) (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 1099000913752653832) (lf 130303739125901) (lf 130303739125901)) (node (lf 696403) (lf 882795691481890852) (lf 696403) (lf 696403)) (lf 62129856913457)) (node (node (lf 9346855575561) (lf 954873085252239432) (lf 9346855575561) (lf 9346855575561)) (node (lf 828762948696850582) (lf 950357389318963242) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14564270233) (lf 1062977062656868414) (lf 14564270233) (lf 14564270233)) (lf 17114816699)) (node (node (lf 31337759301641) (lf 105563719991326) (lf 31337759301641) (lf 31337759301641)) (node (lf 1614019) (lf 639585917098639368) (lf 1614019) (lf 1614019)) (lf 942181) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 1351813) (lf 1008922876307046484) (lf 1351813) (lf 1351813)) (node (lf 130306960629957) (lf 140748495519780) (lf 130306960629957) (lf 130306960629957)) (lf 16040943787)) (node (node (lf 11476787339) (lf 918841536568459288) (lf 11476787339) (lf 11476787339)) (node (lf 15973269646) (lf 122605076348942) (lf 15973269646) (lf 15973269646)) (node (lf 9003002018649834406084) (lf 1153052357631524902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507124990184)) (node (node (lf 88520417992841) (lf 131951059927056) (lf 88520417992841) (lf 88520417992841)) (node (lf 106115288719513) (lf 140751649718314) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 140753058463824) (lf 2056413) (lf 2056413)) (lf 9445881521099734106334)) (node (node (lf 119307817394313) (lf 16107536496) (lf 119307817394313) (lf 119307817394313)) (node (lf 117111747289221) (lf 1044909887320358920) (lf 117111747289221) (lf 117111747289221)) (lf 1925283) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 15503646887) (lf 7822347331036307374138) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644899552838074382) (lf 17181179952) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1080994218402152620)) (node (node (lf 112709673787525) (lf 13087801408) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308920467) (lf 116009886548010) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038938879508502) (lf 1062957271447273520) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 958549)) (node (node (lf 1220629) (lf 7600977371862391160848) (lf 1220629) (lf 1220629)) (node (lf 137451504287898) (lf 101160640446520) (lf 137451504287898) (lf 137451504287898)) (lf 6241820749) (lf 3195139)) (node (node (lf 12550627467) (lf 123157785346106) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 1098953083654373384) (lf 1646665) (lf 1646665)) (lf 15638241445) (lf 3506487))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555698213000) (lf 8855446074954330406990) (lf 127555698213000) (lf 127555698213000)) (node (lf 62128917192783) (lf 1071964474192019524) (lf 62128917192783) (lf 62128917192783)) (lf 16175194343)) (node (node (lf 113809185431691) (lf 94568940027934) (lf 113809185431691) (lf 113809185431691)) (node (lf 101167016476820) (lf 90165524168740) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777753) (lf 101160438972472) (lf 1777753) (lf 1777753)) (lf 7986815033)) (node (node (lf 2080579607) (lf 131951596797976) (lf 2080579607) (lf 2080579607)) (node (lf 1581121) (lf 129757338239056) (lf 1581121) (lf 1581121)) (lf 1843297) (lf 3260685)) (node (node (lf 999886538786652302) (lf 113263388508236) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107668906181) (lf 140746883989516) (lf 128107668906181) (lf 128107668906181)) (lf 16040927463) (lf 3375433))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 123705863954577) (lf 116562057658446) (lf 123705863954577) (lf 123705863954577)) (node (lf 1044945627757707400) (lf 140746884251660) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040911015)) (node (node (lf 9731907719) (lf 3219847) (lf 9731907719) (lf 9731907719)) (node (lf 12550774955) (lf 1004392885984198664) (lf 12550774955) (lf 12550774955)) (node (lf 44535388905489) (lf 130852622024784) (lf 44535388905489) (lf 44535388905489)) (lf 17114718443)) (node (node (lf 113810124972175) (lf 109964250415176) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 1099000915631702052) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 8781713129760258621496) (lf 6510288969) (lf 6510288969)) (lf 13872483031964266987576)) (node (node (lf 10671562903) (lf 1008900884732313624) (lf 10671562903) (lf 10671562903)) (node (lf 1441187619047669808) (lf 1071984262045827155) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1585320401457315920) (lf 3457297))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 7600878300367170224158) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 140747018469390) (lf 59928820162629) (lf 59928820162629)) (lf 1080992019110461640)) (node (node (lf 1006739467) (lf 107213927612432) (lf 1006739467) (lf 1006739467)) (node (lf 129753983303820) (lf 950352989259120652) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728659) (lf 882795692287361060) (lf 1728659) (lf 1728659)) (lf 62129454063665)) (node (node (lf 44533509398543) (lf 83572547584016) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107986125593821334) (lf 950367284923760682) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007711) (lf 1098986069003206724) (lf 1007711) (lf 1007711)) (lf 958573)) (node (node (lf 84628054252196339615170568) (lf 123155906297886) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 55531042086981) (lf 87970057535496) (lf 55531042086981) (lf 55531042086981)) (lf 1892581) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 8855274924974350483510) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 801734202898137130) (lf 990904631520952460) (lf 990904631520952460)) (lf 7584194661)) (node (node (lf 1155085) (lf 1409091) (lf 1155085) (lf 1155085)) (node (lf 1369155863667154960) (lf 1044957718626762766) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 729171) (lf 140748897517610) (lf 729171) (lf 729171)) (lf 7986896947)) (node (node (lf 87970662170760) (lf 1144008873016803344) (lf 87970662170760) (lf 87970662170760)) (node (lf 12953526425) (lf 122608700391472) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 140753863868496) (lf 1728715) (lf 1728715)) (lf 141304358904033)) (node (node (lf 7969822186296669536392) (lf 112162400469046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412670172895966150788) (lf 828737103596027912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315726437) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 12416508041) (lf 9371864829330008408128) (lf 12416508041) (lf 12416508041)) (node (lf 999912930287337614) (lf 101165807829048) (lf 999912930287337614) (lf 999912930287337614)) (lf 69826572574827)) (node (node (lf 7527046280383705464964) (lf 13691805772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929061901273685835922) (lf 14966587472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777815) (lf 17180524592) (lf 1777815) (lf 1777815)) (lf 974963)) (node (node (lf 1243039678052057092) (lf 8855446040869469945872) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 21206925370) (lf 14965932094) (lf 21206925370) (lf 21206925370)) (lf 14832804045) (lf 3285391)) (node (node (lf 10551960982613777399830) (lf 113262583201856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259986953) (lf 720654015100207116) (lf 57729259986953) (lf 57729259986953)) (lf 16443547813) (lf 3277117)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 123159530176596) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663051) (lf 87970460336142) (lf 1663051) (lf 1663051)) (lf 1908841)) (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167038635) (lf 122604673810440) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192777) (lf 1071986464424575084) (lf 62128917192777) (lf 62128917192777)) (lf 17114718415)) (node (node (lf 13892706443) (lf 1144021519950659638) (lf 13892706443) (lf 13892706443)) (node (lf 34638307680295) (lf 122606686961702) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 107757508788286) (lf 5973286937) (lf 5973286937)) (lf 1040507)) (node (node (lf 12282159251) (lf 7822284261949826400280) (lf 12282159251) (lf 12282159251)) (node (lf 140750441873568) (lf 1099008066416705644) (lf 140750441873568) (lf 140750441873568)) (lf 1153045214564942040) (lf 3277077))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 7600896314765679738910) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 1071938082557263892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449960491)) (node (node (lf 2885902347) (lf 918841536031588368) (lf 2885902347) (lf 2885902347)) (node (lf 16040419495) (lf 1071979316256817164) (lf 16040419495) (lf 16040419495)) (node (lf 102762089264516544363790356) (lf 1098968476817162276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13577312604388730732592)) (node (node (lf 44533509398537) (lf 102264245534736) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655833) (lf 1044951123436044330) (lf 3825655833) (lf 3825655833)) (node (lf 1007691) (lf 9003074065242245660740) (lf 1007691) (lf 1007691)) (lf 14093884496544902398014)) (node (node (lf 84122774184073) (lf 12483657786) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115943859833552900) (lf 738665109840494600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1876131) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 9371873831031705026614) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 101165807632432) (lf 1695823) (lf 1695823)) (lf 132507057873069)) (node (node (lf 1207006482650996746) (lf 13087719478) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11289920813158002606098) (lf 950352989795991572) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 680007) (lf 1062950674377408560) (lf 680007) (lf 680007)) (lf 16846348531)) (node (node (lf 3422740499) (lf 7822257235954015617040) (lf 3422740499) (lf 3422740499)) (node (lf 4228341787) (lf 127558314950704) (lf 4228341787) (lf 4228341787)) (node (lf 1663131) (lf 1153055660595642472) (lf 1663131) (lf 1663131)) (lf 141304291786976)) (node (node (lf 2080595987) (lf 131953610063926) (lf 2080595987) (lf 2080595987)) (node (lf 98531217785703672605851654) (lf 1062924286098391048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315693605) (lf 3195187))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 15637880997) (lf 8265069196502723313736) (lf 15637880997) (lf 15637880997)) (node (lf 44535523156041) (lf 10738073662) (lf 44535523156041) (lf 44535523156041)) (lf 13503521126143666995278)) (node (node (lf 43432789811215) (lf 14227767363) (lf 43432789811215) (lf 43432789811215)) (node (lf 12013838485) (lf 17181696160) (lf 12013838485) (lf 12013838485)) (node (lf 1827015) (lf 140753058463792) (lf 1827015) (lf 1827015)) (lf 8523800631)) (node (node (lf 14295408787) (lf 102264782405656) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211743) (lf 107757710213188) (lf 35738356211743) (lf 35738356211743)) (lf 778319) (lf 3514795)) (node (node (lf 88521357615255) (lf 139650862661696) (lf 88521357615255) (lf 88521357615255)) (node (lf 57729796874249) (lf 87970325856268) (lf 57729796874249) (lf 57729796874249)) (lf 7986815079) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079192) (lf 139653010145376) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15772262603) (lf 882783596853985294) (lf 15772262603) (lf 15772262603)) (lf 7584161865)) (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633913990596238000266) (lf 1044957718224109576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553901350691461298454544) (lf 140753461575790) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 62129856946257)) (node (node (lf 13892837519) (lf 1080971125838446656) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730988573316399126) (lf 1071979318001647654) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368537) (lf 129749620490302) (lf 14564368537) (lf 14564368537)) (lf 8523833403)) (node (node (lf 6715326495144419672198) (lf 11544018974) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1597507) (lf 630578717843881992) (lf 1597507) (lf 1597507)) (lf 1153045214564909216) (lf 3408153))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 1417381) (lf 9371900839435329765406) (lf 1417381) (lf 1417381)) (node (lf 130305886871749) (lf 1153055654958497812) (lf 130305886871749) (lf 130305886871749)) (lf 15906726059)) (node (node (lf 11476770955) (lf 107213927677976) (lf 11476770955) (lf 11476770955)) (node (lf 15973302438) (lf 1004392886386851854) (lf 15973302438) (lf 15973302438)) (node (lf 134705007206597) (lf 1153051257985663012) (lf 134705007206597) (lf 134705007206597)) (lf 141303419347177)) (node (node (lf 10035389090457605734408) (lf 113259361976336) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1515703) (lf 1071979318270083114) (lf 1515703) (lf 1515703)) (node (lf 1827037) (lf 1062977062656868432) (lf 1827037) (lf 1827037)) (lf 141304358985975)) (node (node (lf 101715631349909) (lf 13825835086) (lf 101715631349909) (lf 101715631349909)) (node (lf 125908377215173) (lf 765686708812726280) (lf 125908377215173) (lf 125908377215173)) (lf 1892515) (lf 3326245))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 12282290311) (lf 7600959380553625829434) (lf 12282290311) (lf 12282290311)) (node (lf 100948774286038799349235726) (lf 127554087092272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507057627309)) (node (node (lf 112709673787531) (lf 12885426211) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 1044957719029415956) (lf 16308953267) (lf 16308953267)) (node (lf 974919) (lf 17180377136) (lf 974919) (lf 974919)) (lf 2007157)) (node (node (lf 12013723795) (lf 7600959357463881646096) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 17181696048) (lf 138001260109995) (lf 138001260109995)) (lf 6510321749) (lf 141303352131776)) (node (node (lf 10671579275) (lf 112162668904506) (lf 10671579275) (lf 10671579275)) (node (lf 15503843527) (lf 1044909887320621064) (lf 15503843527) (lf 15503843527)) (lf 15906709733) (lf 3326259))) (node (node (node (lf 40133852209159) (lf 3375481) (lf 40133852209159) (lf 40133852209159)) (node (lf 127555698213028) (lf 8265069198701746569292) (lf 127555698213028) (lf 127555698213028)) (node (lf 53331750412361) (lf 107762877595716) (lf 53331750412361) (lf 53331750412361)) (lf 16175194347)) (node (node (lf 9961593097067841052678) (lf 16107724912) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16443187365) (lf 122606552743972) (lf 16443187365) (lf 16443187365)) (node (lf 1630359) (lf 140753863868464) (lf 1630359) (lf 1630359)) (lf 17114783927)) (node (node (lf 14295408773) (lf 113259898847256) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705591) (lf 127557509644368) (lf 69823216705591) (lf 69823216705591)) (lf 1827023) (lf 3260681)) (node (node (lf 999887088878043286) (lf 123158724870216) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 99135754527527676485861384) (lf 882782497342357516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449927719) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 927836091842150430) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 882783597659455502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15638257865)) (node (node (lf 13490069641) (lf 3539327) (lf 13490069641) (lf 13490069641)) (node (lf 130303739076749) (lf 1004380791624548364) (lf 130303739076749) (lf 130303739076749)) (node (lf 679955) (lf 90165322580004) (lf 679955) (lf 679955)) (lf 62129856716849)) (node (node (lf 26939175854093) (lf 927853686511222860) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986675685277862) (lf 950360687853895722) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008925627771322520) (lf 140753058463806) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 16846315707)) (node (node (lf 31337759285257) (lf 109961766567966) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 639585918038163464) (lf 1630403) (lf 1630403)) (lf 876647) (lf 3522841))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 1876133) (lf 7084387493895012302902) (lf 1876133) (lf 1876133)) (node (lf 121509793800333) (lf 91270203031590) (lf 121509793800333) (lf 121509793800333)) (lf 15772246187)) (node (node (lf 13624270987) (lf 954870333587488792) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 1004403881503293454) (lf 62126769446929) (lf 62126769446929)) (node (lf 8117540287063797563540) (lf 1153019372550635562) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753663541484)) (node (node (lf 88520417976457) (lf 139647641436176) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416639129) (lf 122607492284464) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 1071986461069115472) (lf 1810587) (lf 1810587)) (lf 1153061709118619870)) (node (node (lf 119309428072601) (lf 17047060606) (lf 119309428072601) (lf 119309428072601)) (node (lf 8412670172896167502018) (lf 1071931485487235080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1990851) (lf 3326247))) (node (node (node (lf 4764852231) (lf 3162479) (lf 4764852231) (lf 4764852231)) (node (lf 127005875298439) (lf 8265069188806141919290) (lf 127005875298439) (lf 127005875298439)) (node (lf 113813078204559) (lf 97867272798258) (lf 113813078204559) (lf 113813078204559)) (lf 1080994218401956012)) (node (node (lf 112711552868493) (lf 13422362659) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816619585683) (lf 14966587440) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777875) (lf 127550328799280) (lf 1777875) (lf 1777875)) (lf 16443662549)) (node (node (lf 46730922074131) (lf 8265060158517142978576) (lf 46730922074131) (lf 46730922074131)) (node (lf 137451504222362) (lf 122607895183416) (lf 137451504222362) (lf 137451504222362)) (lf 761941) (lf 3219847)) (node (node (lf 837756402512576650) (lf 131953878499386) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 44535120453701) (lf 140746615816200) (lf 44535120453701) (lf 44535120453701)) (lf 16443613413) (lf 3522871))) (node (node (node (lf 9740205138888510980100) (lf 3473785) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127555698196616) (lf 116009886015530) (lf 127555698196616) (lf 127555698196616)) (node (lf 53331750412305) (lf 1098986071956291652) (lf 53331750412305) (lf 53331750412305)) (lf 140203907735759)) (node (node (lf 87420906365063) (lf 107213927727134) (lf 87420906365063) (lf 87420906365063)) (node (lf 134152768077988) (lf 122606553006116) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510288981) (lf 1062950674377605176) (lf 6510288981) (lf 6510288981)) (lf 7852597305)) (node (node (lf 1677910023) (lf 139648178307096) (lf 1677910023) (lf 1677910023)) (node (lf 4362592313) (lf 130856849883216) (lf 4362592313) (lf 4362592313)) (lf 12986944728738600517712) (lf 3293453)) (node (node (lf 88521357598865) (lf 116561923440716) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595131529) (lf 140746884104204) (lf 128106595131529) (lf 128106595131529)) (lf 16577798375) (lf 3408201))))) (node (node (node (node (node (lf 90119) (lf 3440973) (lf 90119) (lf 90119)) (node (lf 123708011454623) (lf 123159127523406) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262138234951729288) (lf 1153049057351761932) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577781927)) (node (node (lf 10268778631) (lf 3375485) (lf 10268778631) (lf 10268778631)) (node (lf 11611234443) (lf 950352988990685192) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192781) (lf 134151156957264) (lf 62128917192781) (lf 62128917192781)) (lf 140203773452495)) (node (node (lf 13892722831) (lf 123158389948512) (lf 13892722831) (lf 13892722831)) (node (lf 34638441930803) (lf 140752454975524) (lf 34638441930803) (lf 34638441930803)) (node (lf 794713) (lf 9003074058645175894072) (lf 794713) (lf 794713)) (lf 1693418338057388088)) (node (node (lf 10268893319) (lf 6863008534118911098904) (lf 10268893319) (lf 10268893319)) (node (lf 141300197695649) (lf 1071984269629177960) (lf 141300197695649) (lf 141300197695649)) (lf 123709890961569) (lf 3522833))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 7822239229252087496734) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 1153052356020912142) (lf 44535388872717) (lf 44535388872717)) (lf 1925227)) (node (node (lf 1812045835) (lf 837748699420712976) (lf 1812045835) (lf 1812045835)) (node (lf 1062944631225090188) (lf 122604942131212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 8560172045895129923620) (lf 1744981) (lf 1744981)) (lf 13577312605488510992464)) (node (node (lf 26939175837705) (lf 86871082516496) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 1004410480452206634) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 140750642348100) (lf 680011) (lf 680011)) (lf 1711434936395595868)) (node (node (lf 10330573028832560988168) (lf 131951999451166) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 46734412128261) (lf 882793497022201864) (lf 46734412128261) (lf 46734412128261)) (lf 1925349) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3228003) (lf 10000375941) (lf 10000375941)) (node (lf 1324087979878400006) (lf 9371783759039157452854) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1062962225558880396) (lf 93469226287146) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584194637)) (node (node (lf 1206973497100812292) (lf 1597612) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466419) (lf 1062972117136277518) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 1153049059365027882) (lf 729159) (lf 729159)) (lf 16577896691)) (node (node (lf 87970662154376) (lf 6863008529720864587792) (lf 87970662154376) (lf 87970662154376)) (node (lf 1531963) (lf 5570691120) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 8781713156148537688168) (lf 2056403) (lf 2056403)) (lf 141304358904001)) (node (node (lf 7969822190145161576584) (lf 113261912113206) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630279) (lf 882780298319216648) (lf 1630279) (lf 1630279)) (lf 7047258181) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3408241) (lf 13355786375) (lf 13355786375)) (node (lf 15637880999) (lf 7600977402648716738632) (lf 15637880999) (lf 15637880999)) (node (lf 1071978770998050958) (lf 1098979474886524984) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 69826572574823)) (node (node (lf 918828891447050372) (lf 13826023502) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416606373) (lf 127558315409512) (lf 12416606373) (lf 12416606373)) (node (lf 1728711) (lf 1062977062656868400) (lf 1728711) (lf 1728711)) (lf 1040503)) (node (node (lf 1243039678253408260) (lf 86871619387416) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35738356244535) (lf 127558314950718) (lf 35738356244535) (lf 35738356244535)) (lf 123160135106764) (lf 3293443)) (node (node (lf 10551960982613777399822) (lf 116561118134336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874309) (lf 639588116121894924) (lf 57729796874309) (lf 57729796874309)) (lf 15369543845) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 131955623329876) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302231115) (lf 140748226936846) (lf 5302231115) (lf 5302231115)) (lf 7584161895)) (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (node (lf 12550758539) (lf 74772361379848) (lf 12550758539) (lf 12550758539)) (node (lf 53331750363153) (lf 1099008062188847212) (lf 53331750363153) (lf 53331750363153)) (lf 9372026984762366017742)) (node (node (lf 10671480967) (lf 954865381221548067) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 122606687223846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729113) (lf 1044942872669356094) (lf 729113) (lf 729113)) (lf 1007731)) (node (node (lf 10671546503) (lf 8855301930079440338968) (lf 10671546503) (lf 10671546503)) (node (lf 17181450400) (lf 140753462091886) (lf 17181450400) (lf 17181450400)) (lf 1013431976714764448) (lf 3293461))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 160531180961796) (lf 9371783745845017919518) (lf 160531180961796) (lf 160531180961796)) (node (lf 100344827885064449117683724) (lf 140747421122580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040960235)) (node (node (lf 5033517067) (lf 1080971122617221136) (lf 5033517067) (lf 5033517067)) (node (lf 16040419471) (lf 1099000914021089292) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632852) (lf 140748494864420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192107241)) (node (node (lf 10035389073414974177288) (lf 105562780467216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543129) (lf 1044957720505810986) (lf 4362543129) (lf 4362543129)) (node (lf 614427) (lf 1153051260133146692) (lf 614427) (lf 614427)) (lf 14093884496544365527102)) (node (node (lf 88520954929289) (lf 12886310976) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111747322053) (lf 738665111048454152) (lf 117111747322053) (lf 117111747322053)) (lf 1925351) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 1499303) (lf 8265096208204882935862) (lf 1499303) (lf 1499303)) (node (lf 61028331806735) (lf 10737926192) (lf 61028331806735) (lf 61028331806735)) (lf 130307900154029)) (node (node (lf 1207006482449645572) (lf 12482723875) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11289920815357025861650) (lf 1004396185324437524) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 679959) (lf 1071957873766367280) (lf 679959) (lf 679959)) (lf 16577880243)) (node (node (lf 10134659219) (lf 8855274904083629555728) (lf 10134659219) (lf 10134659219)) (node (lf 3959840811) (lf 129757338239024) (lf 3959840811) (lf 3959840811)) (node (lf 2056347) (lf 1153052362329145452) (lf 2056347) (lf 2056347)) (lf 141304291786944)) (node (node (lf 2080595979) (lf 139650191573046) (lf 2080595979) (lf 2080595979)) (node (lf 13893181639) (lf 1071931485487349768) (lf 13893181639) (lf 13893181639)) (lf 7852564549) (lf 3227955))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 15637717129) (lf 8855365006862502707272) (lf 15637717129) (lf 15637717129)) (node (lf 53331750412365) (lf 127554087092286) (lf 53331750412365) (lf 53331750412365)) (lf 13503584177088541573198)) (node (node (lf 43432789794827) (lf 14228676692) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443138213) (lf 1004393987374891044) (lf 16443138213) (lf 16443138213)) (node (lf 2023647) (lf 1071986461069115440) (lf 2023647) (lf 2023647)) (lf 17114783987)) (node (node (lf 10268876933) (lf 105563317338136) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956087) (lf 1062972120760156228) (lf 69823350956087) (lf 69823350956087)) (lf 1040479) (lf 3547567)) (node (node (lf 88521357615247) (lf 112163608428616) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485877828) (lf 87970326118412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7047274567) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079184) (lf 139654083887216) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13758980235) (lf 78070694674446) (lf 13758980235) (lf 13758980235)) (lf 13282160193960349040712)) (node (node (lf 13490004101) (lf 3441023) (lf 13490004101) (lf 13490004101)) (node (lf 95119232770189) (lf 1062972116733624328) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461164236816) (lf 140753864228980) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 62129856946225)) (node (node (lf 7600770206283894702214) (lf 918844288233209928) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107957927) (lf 116009885630506) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 134148203872318) (lf 15101272265) (lf 15101272265)) (lf 17114816755)) (node (node (lf 1253401) (lf 100066161770526) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 630578719991365640) (lf 565315) (lf 565315)) (lf 843877) (lf 3424537))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 1080963977670688822) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 90170691403812) (lf 112713566560397) (lf 112713566560397)) (lf 16846282987)) (node (node (lf 13624254603) (lf 878301993096364056) (lf 13624254603) (lf 13624254603)) (node (lf 130853293572238) (lf 950352989393338382) (lf 130853293572238) (lf 130853293572238)) (node (lf 121510330671253) (lf 91264834207782) (lf 121510330671253) (lf 121510330671253)) (lf 1153054011731837160)) (node (node (lf 79724190736521) (lf 116557896908816) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 1098994318964588586) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 1071984262045827152) (lf 1810643) (lf 1810643)) (lf 141304358985967)) (node (node (lf 119307817394325) (lf 14228488276) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111478853765) (lf 882780298319101960) (lf 117111478853765) (lf 117111478853765)) (lf 1990891) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 15503646887) (lf 7822320309438543102010) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644900102929465358) (lf 129753110380592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 130307497500845)) (node (node (lf 112711552835723) (lf 12886237248) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824083) (lf 1062972117538930708) (lf 12550824083) (lf 12550824083)) (node (lf 581655) (lf 107757508788272) (lf 581655) (lf 581655)) (lf 958579)) (node (node (lf 12013756563) (lf 8265042144118633463824) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 1004410480989077554) (lf 102816283967642) (lf 102816283967642)) (lf 6510321741) (lf 3162371)) (node (node (lf 12550660251) (lf 113262180548666) (lf 12550660251) (lf 12550660251)) (node (lf 13893165191) (lf 1062924286098538504) (lf 13893165191) (lf 13893165191)) (lf 16443580645) (lf 3359031))) (node (node (node (lf 40133852209157) (lf 3408249) (lf 40133852209157) (lf 40133852209157)) (node (lf 127554490237064) (lf 8855365009061525962828) (lf 127554490237064) (lf 127554490237064)) (node (lf 62127843434569) (lf 1044942876427747396) (lf 62127843434569) (lf 62127843434569)) (lf 140203907735783)) (node (node (lf 87420906365067) (lf 17046986878) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443187349) (lf 122606552858660) (lf 16443187349) (lf 16443187349)) (node (lf 2023575) (lf 140749434241074) (lf 2023575) (lf 2023575)) (lf 16577781943)) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705567) (lf 127550328922192) (lf 69823216705567) (lf 69823216705567)) (lf 2089183) (lf 3293449)) (node (node (lf 999887088878043278) (lf 131954818023496) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 110514274869385) (lf 76971183046668) (lf 110514274869385) (lf 110514274869385)) (lf 7986798631) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 1080958479173025822) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 1044913185855504398) (lf 1679437) (lf 1679437)) (lf 16175145189)) (node (node (lf 13490135177) (lf 1597475) (lf 13490135177) (lf 13490135177)) (node (lf 95119165653132) (lf 1004384090159480844) (lf 95119165653132) (lf 95119165653132)) (node (lf 1745107) (lf 1044925280483147812) (lf 1745107) (lf 1745107)) (lf 62129722695761)) (node (node (lf 44531361898509) (lf 954875284275494988) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107986675685277846) (lf 1004403883382341674) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 761931) (lf 140753461166142) (lf 761931) (lf 761931)) (lf 16846250171)) (node (node (lf 10330428896601853558792) (lf 112160789856286) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 639585919246123016) (lf 1663171) (lf 1663171)) (lf 942183) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 7379535399074901999670) (lf 11611185285) (lf 11611185285)) (node (lf 130305886822541) (lf 882796797167697958) (lf 130305886822541) (lf 130305886822541)) (lf 9224444023324234301610)) (node (node (lf 11476885643) (lf 13087522846) (lf 11476885643) (lf 11476885643)) (node (lf 167130062790672) (lf 122605076463630) (lf 167130062790672) (lf 167130062790672)) (node (lf 9003002018649834406036) (lf 828755795293700138) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753663541480)) (node (node (lf 720655664502898824) (lf 819749699845537808) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1581241) (lf 122607894986800) (lf 1581241) (lf 1581241)) (node (lf 1827019) (lf 1099008059235991632) (lf 1827019) (lf 1827019)) (lf 1153061709118554334)) (node (node (lf 6789122479188201341064) (lf 102266795671606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7822338331541218279556) (lf 1098953083654111240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1597603) (lf 3162411))) (node (node (node (lf 2617434119) (lf 3244399) (lf 2617434119) (lf 2617434119)) (node (lf 12416508069) (lf 8855364999165921312826) (lf 12416508069) (lf 12416508069)) (node (lf 131405532717199) (lf 140749435043890) (lf 131405532717199) (lf 131405532717199)) (lf 1067481769849749676)) (node (node (lf 112711552835717) (lf 13423108168) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213631667) (lf 101165807853624) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827033) (lf 129749620490288) (lf 1827033) (lf 1827033)) (lf 16443547861)) (node (node (lf 46730922074117) (lf 8855355968876922372112) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126002723126591642) (lf 140752455139384) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 761933) (lf 3227907)) (node (node (lf 1302559) (lf 139650460008506) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 9003056017858387312648) (lf 57729259987013) (lf 57729259987013)) (lf 15906676933) (lf 3178809))) (node (node (node (lf 9740205143287027277830) (lf 3506553) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1342104577679573002) (lf 1004379691844468744) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 62127843434513) (lf 140750643003460) (lf 62127843434513) (lf 62127843434513)) (lf 17114734831)) (node (node (lf 9731956871) (lf 918841536971112478) (lf 9731956871) (lf 9731956871)) (node (lf 134152768077972) (lf 1044957720103157796) (lf 134152768077972) (lf 134152768077972)) (node (lf 5973385289) (lf 1098979471933440056) (lf 5973385289) (lf 5973385289)) (lf 1693418338862825560)) (node (node (lf 3691192343) (lf 7822131139562495524888) (lf 3691192343) (lf 3691192343)) (node (lf 4362592305) (lf 134154579509328) (lf 4362592305) (lf 4362592305)) (lf 12986944728738600517712) (lf 3162383)) (node (node (lf 106113677910169) (lf 123158993305676) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668906121) (lf 1044912086343876620) (lf 128107668906121) (lf 128107668906121)) (lf 15638257863) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p33764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3db828104fe1674003824a927f0d1c5e4837f06c91f7e3f183648f9b087413f47bb80be2ebc01c829505362f245cb837f019e0b0420f87718d2219623acc51309f118e610e822e8c5717246ab40a9809e18e202fcbb9127e2ed4110805f04be098c5e28bd50c560e0c5e4834b01521efc3ac87c505820afc34d86a117b22f5c14e8b97023a1d761588b9e8c5724fc5da875d0c562f5c2f0862d17b2189c3dd865a8ec31a84160475d979224fc5da834b047a2ee402f825f178a0e0c1318bd5127e2ed411082810f7e1d643e282c10d221a6c3508bd917ae18bc32d45f983b60764015405f80be0b9c5d9805f04da2f542f8893f176a08845e185f90f821d743dc8dd88bf32ecc02f826d17aa17c449f8bb5069e0884140827f0b42001c005824b08960b3a02fc93f17662ed41108bc500be17e45e1830904921ee43ae87c10f9a0d3c6f985a1050117e602f8bc5127e2ecc5da822117920c2c12487b90eba1f042fc834b015117e649f8bb504422ecc02f8bc517920c2c12487b90eba1f0413d85db05de0d2c5ed82811ba2189c6f48bd68bef001c14142cd87060b0202fcbc5176625141668bb3127e2ed4110805f000e091c3dc875d0f8237b4054405f97922ecc49f8bb50442167414187c10eba1ee4123805f00b61efc3ac87df0f8a0b342fa85f70bf209ec3068bc517722a44547838105820afc198850f09b620943b8878310ca04bc06286a70c820a92166c59d127e2ed411082cd1bda0a02166cbc5146e09ec2ed8bb30bea2f6449f8bb504421f043ae87b9048e001c1668bc305de1d845ed4ded86962f2251bcbc5176625161858bc88ec337bc3178de8859b24fc5d98bb5044216742cf85f105062f543e087c304da1d743b08bc50f721f3c18482cd048d1d5e3ab800c927f2ee46f68bc507062f246f68bc51bf61d643db893f128737ac5d9493f927e251411a8a3704c62f544a18bb8946f093c51b494584c62f546f68bc5060e2f0c1778df892870ab434d8bd8927f37ec3ac87b7046a37b45e28bb91bee02d405d8b9702822e7c08e8943051e37ac4a08bb304c6093c15686bf127e1d1c1ba89449bef37ec3ac87b71bfe08f411d82351bda2f1411282951bd62ecc1318251049e0ab412986bb1bee0c1c5e182ef1bd22f6a6fbc9030056170416b8df69bff37b45e286350c762f6435d82631766087c18585f5049137ee5dc87c51bf61a441604dfb8f8a37ec5dc80b501762e5c5cf8dfd823a0afa6fdcdfb0f8a08ec11a8bb905820afc6b08119055e03845cf811d172d37ee11e82350c6a196a6fcc6fd17b537de2de871d005637d60ec835a9be7087c18482ca9be318d46f7c72517ad37b66f682e71bdd1d6e3ad800c9bdf2f0c1a48bc89bdb37b41738bc29bdb37b412f8bb3043e0bd41798bdb17421b0c0a582ce9bdb097c5d9826d17aa17c43e6875d0f72087c6eccdd9049137ae10f830b0492091c2fa805b17b20abc5cf4de98cb62f7435a86fd17a9379e1cd83c5887e0f126f2c3970b9e12a41d6443b887610d42a84de391061f2a6f0c37f06960d923cec1a70edf1dbc3ce4ddf87360f126eec06f09f1216e44287c68ed71dac42d4ddb91061eda6ecc30d17911eee3588bdc8c071d843dd4461873a01b4230860307b1375e32c8dd58c6218cc2a84dd38f6e220c3e2425d8b8200ac12e85c100561bdc0c98322815302a41408b970c560a745eb4dd18c560a02054c0a904fd1f460a582c88ecb1d943e84dcf873601442f383c09b9b0e6c02885e707851e3e10f82488ed31da43c74dcb91061efa225c7b9110a1f32166c0090599111e2258539088d372628d84088efb20dc3be4dc78ef21fce43987f29b8b21cc3d748478ec2211c2d146618ac214442c7465d8cba169c3304dc18442016c1254dbd91261e7a537c5d90c49299e26d87a310f620a24aac9551b8236f4241846d12c525565338dbd12b211c44aa4a6794ce29ac2398a6e94cf122c23f8a669b8734041be8d189b831244242847914ed36fe24186151a6936f64ad895f08ee254a6ddc0590be2092a6dcc27b04e6176c3124db7818215426dac6cb0bae1b826d9c3851b6321e443d87ea9b5f15cc2c5873b0a96118a6d6c87d100321b44004dab8ae6145c2c74da98ae6127c28884f89b1b15cc6c64d878aea361a5a1cb45168613e26d3c6370d1d36961af8da38e3e1c742e04da19ae607ec205c1d50055101620584e1080918e61cd84b90bc60f1231bc6390c6e15426cfc51b0389367628d81c69b3720ec6ccc88b103910b6207842c9b2f10642354815844a089c13c476d8eda20526cac20d1335364e1a18d9182e60712269c4d909a61cb26c7c575079e363620984649b170a1415c4d89850a0d726c3c3cf08d136161e7857308c9360e38d873e9b0315cc2b1858c9aff104c2214d7d8aee1bd438d87431af70abc1ae4d798f3e224c3c94d778ae2074438a81e71aeb1cb41acc7a71086226a0e4c63d0aa106fe0e484e5037d0d5e1ac854f06ad35ce0c581d303f508e611c862104e935c62eb86249adf075c0fa4d6d89e6138c04f84069ad7143c19687029ad30db46b14d67868607126b2c56b09fa15542c04d63830207926b0cbd917ae1a5c5dc4d5f8ad6124c28485849abb155c2b584891ab714242be40b7816602dc2a84d5984420d2c1404d57843a08ca6aac04701c5) (ReplayFast.packedGroup 6 0x18541f74e898cfe1d52725c56b0ab21c34725481d8aba2072743c1a30f361c0a742c5730e92053218ec88b10ed0c6e18d84f70639207638686e70936140436d881c9d071d1c1c64e819c7a1bfa6bacd7503c939fe0c48e7d8a2a070a73dc53b0a7a0d6a73cc49b0db612ba5e2c579178939de0f28e758c120e12705c5151c3914d629e85351c1539ce04d8d9c9ce315cc3a58592903b12bc40e88231116210c43b8895111e1bfc3958e6f8d261c9a736cd9910ed020e0468083005539ae24d83a309551f5e44987d69cd321dc3814e678d0a3982732cdeb10e9398e1e488259126209426d4e618dde1bcc2e04e5f858e0c3a72ece070709396e2988bd69cb31b543814e578ae6145c2c647ef8fe21fba72ac899102721b44094e5380f2069a716c57106f238b2728c3270711393e1a081be9c9b15ac375871506ea392e3968e050b0135ee6bd8e1e9c9315e40eb810303ed12fe0b984be9c8f142c722c6150e0d2f566d18bd48afb1414246857c9c8704146c74bd586b60d7416f8bd49c8301e40044e3f816e00aa71ec4d507e538ee3868bd69c5b1c347168d629c73041c6c74e378206086a71ac663057137fe24f8dfe976b2ed40bd884503ca1ea63f887a89c67158c2c747d990f61f62718c1a31c5f20f43cbc87b0f2d35463238d509c5b0d645eb4e2b858e0d6a303c607112138a62bc8d6e9c4f15e42d04e258aee07d42a7873c9c1f383c3cf4e238e321c5c2e04e2189461c5c3694e1f8aee1c6c3a14e1d893e159425f4e1b893e12fa25dc3af097531866308383189d386624f84ba9083210c4204d799af2068a70bc5770cfe1d0270ac6850d121702709c2ad06ad384633f873a8cef0b441ab46738ce619dc2e047bb8ade1eea707c893107138362bc8e0b832207d23ddc5811072224c3cf88910f7538260ea80f703e51f2e281849b0f951f763f887dc9c0f210442187ec8f9b1f3440e4e05907237ae44988909ba30b4418f4d618ade1bb41b7872c97af15bc37683790e592f5614885c0978b06446b74bc384b60c925dac5090b012ece1e78408975f222c4444ba18ae20da40e881e4946f0fd44a2c81d103f222c3fe47e190f6207a3e6c88b11291f2e25781a30f7f207444587948f77079426c872c8f6f17ec39d47af8312070a3d3c8430f4d1b1638186619082210c43f46098f3e181e44987e88bef062437a831e8b4306146b7441b883615421c0c5730cc10cc60ea81f4846700f411943078aca0ebc25e4249865e143c0d3422f8c12181c27c414d8e36017e37a873c80130e045dc8bc904922f0c02f8baf043a00245d9814d17aa08bc3d587ad110622143df87cb0f8e0c1c167800b0f9a2ed41568bd90d360dfc16043079772017c5d7814d17aa08bc3d7887310b21eb444287c70f56220c42e87cb0f7e00245d98381179209245e1821d0b42167c1408bb5055a2f6434d866b05820dbc3e88ba100122ecc2fb811907022ee402f8baf043a0a045da82ab173e04745cb8047016a0384071829b083e2f5c2e6864a829b00245d9814d04ce2f12164c2890b8105365e48bb906fe18341c082491786017c5d7821d060e08bc3d587ad110622143e587e105961f4416483310d8a1b0c0a6850f0dfe06843cdc87f0ebb210c3cd45f797722f241bf85f68013017c5d7824917862f241868381043a08bc3d588830f6e1f2c1238009059117de2fb8e050f9117de15f8bb887032f241248349178509265e48381176608bc3d588830f7e1edc3dd8bc500be2ebc10e830b1bd609241238bb50b3a17da1c0cbc90f762f145dc83810eba017c5d7822b043a28dc5da82ab055a2e7c4a28b971ba22f5c6b085cd0582216c1184945928a2ee26e8c635016a0a6c14a4a37845e1eac44187bf146e0ac46e84a379ab22f624a2c11d045e250e15f885b90b61eb23aec75d176a08bc3d588830f6e1eec5e28bc912861d745da82ad17721d745da822f0f5a22143e387bb178a2f241c082c10d222f646b0869b0c6a2f542ea8a368ebb0d1c02f8baf043a381c11787ab11061efc4a2827f176602ac3ae4e0780be2ebc1a3821d17b218b414087c31c0b21cc3d7822e8f8318b4700422f80be2ebc10e822e878b016c10e83c50496165c2ce82311bf238021e2c21d0f6e1ee444188850f561f0411885991c0108be118893f045e17345ed83c517ad380e03484f89b5f13842718dae8fcb21843f24e0181560a0a6ffc561097d37ee2e68d569bf3372c3d547f5906e1fd26fbcddb0f5537c621c84410aa137be21e85509bdb17f42e04dd987a600aa548c39709520eaa3ddc7bb15222ee43dd82ad17b22f246ec869b04ce2f526f4c0ab0f9937465cf80ab1ba12a465da8a910f56220c3df8dd101562e7c1588bd9179235663168d589bb32a441bf87ad10b60b026e8c05f175e37b43e647bb8f76220c3d58a9180be2ebc49f82eb17b50f162ee805f175e00b401e8039006a2f4c5d08b97073612e41e2493f843a174411847bb976608ac02f8baf043a1edc17482eb17422f6c49f87bb176a37b44a247bb9be2017c5d7821d177200e411787af10e61de43d688850f8e2a445cb8a8f173e02ec14a82a9055e2f245ec837f0bea0b04125869b000e2f542ea87ba952302d414a829b1bdd2a3e052811d018d24fe02f8baf043a2ee45d08039045e1ebc43987e3127d28de142865a928b)) (q (ReplayFast.packedGroup 6 0x38142c04f599b3220ec2c04f57901220827aac0e908ad3d4e2568d99107615fa415c82b11351db622986a70eda21ba40fc3ef103e10aa7a8c3c91d253d3e0c5802a9e9b1b9c7a5c70d0e593d262a6846a9e8f191c3544f458a120b3a7a1c0c300553d0603981a09e7f0b4c0ac4f3d8bc60f0279dce6d09553ce620984629cd3140c36d855d095e1f2c6cc84d91cd13cde38a83731ae90f86375850309361b6c2ae8d6b10ea21dc4128d9907c212aa42dcd5710b60b1279ac40f08a93cce29784548ebf073c3af4f318aaa1b6c797c57f1b3612ba796c18b02b13cae4a283f08ecf1d9c4174f298dea1cf23dfc7bf03413c9e12782ba9e3f093c1914ecd9e3e1bfa3c4c8351d9a3c741d086d509851d5e3ab87889e4b1b6c6b54f23834e1e5c78d4f218cc20b3a78fc4d507dd3c7630a87089e3720f41674f039b7a20e41674ecd9dba20d430a83ef09aa1c1a751c40f08a539361278e0185a20c6a6d0ce191c3605d41e04d9582063a5a6c9c24f063535de33484528ee717641de475b805e057403e875b0ee5224e02080450979222e03384f8910b1b54441c15b098121ee2b0858c90f31b54320872690e70634015486d901a200a431c56d1e0521862bc8da090bb0744751485783a23b32429c5071c99212e1bb8d768467174c1194849843e38023e8c2230fa1210e28a8d928b0b08046ca41e78ae2079a123c21f048d0b3e2b585848597088c165428384460b3a125c21f04950886110828284ff088413f428184420a021d4c39707510eae1cb83aa875b0e5c1d64231843a08c222ac56d08a912be24d84ae8957126c25545838ad6160a396c56f0e5907ae2b881ea83c715c40f141e98ae207a2397c56f0e5d1cae2b7872a8e6715bc399445b8ada116a22cc56d08b1114e2b6845288af15b422b482b908620aa3fcc8430ff11d7e439875e8f1721cc3c5475b910a1d6a3d6c8850f5920de4428856901321b4404478590da1e1226dc87b09b520d643d8878904f222c413480591162012414c89310511f9e3f3886290671f9c42947f78fce1fda1e6c8370799206641b88188eef20dc3bb478d90c21e323abc8830ead20c6441885c8eff220c3bf45a39092168a417c84b0b4514ce4198532905b20c4299482b906a14ca414c82d0a65209e417853289b720a426d47f99056136a3b1c82709b50f363fc83cc801b1d8c006475f8ebe003278cc6e71d431c540e88ea09e2f17c4126c21f049915f62b5857c9e2b06040f2c57103c93c4e284857f8ad615fa25dc5130aca12ea788c18503e91cc62b787309ad71bac6b54d698ae235a23dbc5770f6d0cc62bc83309ce3083c7384de5807637923e0c2210f81360e2bb8d829b2f15d46cb43bd87360ef21e1c39b07851b4e25186d282b312940ac45938ae6164a2c8c5730b21163e2b9858e8987127c26144bd893e12f2260c49f098110761cf841c877f0e6c1df43c187360f02232c57508c916562b9859487b30e741ec429584520a52233c57508cd118e2ba846288d315d4234446b8aea11aa3a1c5770e851cee2bb873a8e7f15dc39f42e584560b920fcc57903f107ce2bc81f283eb15e40fa41f78af207da39ec5770e791d062bb87409e1f145c4474e218dde3882786c5171b0135ce2bc8d729e17060c0e04f09818a04d2783c19103f715e40fd4f0587a213e2781c1e30a5e1152780c40f0855356e284856b034e38bc6ad4eff8a121e746b24efd882611223cec79d10893bee73287029df305fc18947b78de61eda77bc575079e13e2704c5791c113aee0398e338742100a447c5731c651ffe75d87fe9017210c40547f18fe2223a77ac3c9085a0fc440fc81f10093bce2bb871b0e7903de07b80fd00553bc61688e7a8b0315ac2c04ea382f63a8a777c56308853bb61008bc49dd70b4417d4ee9866e05cc73f4ee78ae205ec0f24ee588ea3b02771c48d0d55181e30383849dc3056c70d4edf82b6070a76ec87b0ffd3b6e717819e9db3198c30686be9daf1c1c43a8891912615bc448872c9dab15dc33f873e9c2315dc70847cf90e61f3a769c7150ade0dd4376872c8f771eec26584c91ae93b462b982050b253b3e2bb867d0e7613cc08384689d9b141c38a83770f753b2e375870680bf15e402f4ec9818a10c2763c5790a7a07d23fdc80d0ff53b1606d802a895b126c2564ec3830a07f43cfc579020607e22c6c5730b1906a60d4879e9cef15c473b4ec187920fca75fc6ad1d7b21e475dc87b10d13ae61058daa9d6f089417e4767801a20dc3b34bb58ae22ed275ac17b03453ace371831e9ac715c41bc8d62829b15dc0a64eb18936056c2574eaf8a36026c0a381450162039c0258047080613d40e04ead90021e62411c1071b091fc642188228f0f1fc43c3480d912620320d4c89310c9067e0d484cb033d16862b982010b413aae6f588648977127c25d4307893e0c1a435c86d10d517de16885f69d5306446b7c1d70af235bc71b81fa9d4f1f5c41c4ea580860c0a751c7130dce3a82444c6dd0b8117de19b85f6897f127c25f431d863a22226bec1d71afa3a5a750c3771aeb15bc6ba4e878a1e3a1a74fce6d0e053a76156831a9d373a6417f86dd0dbe170274cc17502da00aa74bc5790322075c0fd4e9580f23a4e30a83f29d2313d4279831e9d1b1bd42bb8e8c9d1f104c2a84e8d829a1c6c74487429d17) (q (ReplayFast.packedGroup 6 0x2ebc41a86db0dce1c9c37f872b0c82183433186baa0f326ec83bc74720dd41d60398404977f26e44db8bbf12d141ce2f286e0a0e31b6c5eb506f86720e2a836c74720d719fc6c14f899e4a19846b24e338cfa118a322c9af0c8a25a44db8207132a083c494855d1c6626ac36d833920da26f43a486f520d626c424886151f12139418f8d451b6a34ea836c17b06723c6472689aca0d7145c3a486f50e7a14ec2c64f898a06124403c8f89074636044d94e338aba25a4281899512521b6c834807300f226c428b8e328c8b19144dc50698db63e1278ec68d0e811916322898312d226dc4d88d65091a20f441a86db1e623dbc0ce8f1ca0cf13dc0fd506580f218547cc506386e6074441c8dbd1e2919164dc89af067e191427284e312d226dc6b2883d106a3c9478f89aaa0c313942718dd0a0bf1f6c3ec87a71ac7225c6b1505d8dce1c0a82dc24f04e941660398272a0af187431085c0a0ab094413950538bba414631785c08c8b19144db504f907a20d419686eb1d9618343f946458c8a25a27f7c68d0575191632289b89f270b445efc71b06b519165ef8645023215744d78983067e359441c883b107a37ac5d788351f261b6c7ec89bd0dea1d0439e854f042606440fd82b106453f6638686e70e4e1bfc349872a9f2719145ef8119135e0cfc348874d0dea084c0c88f1e9d6708ec0294d0b81da3fbc22b4d079f26069a5efc9b9177f359441e88351e4a26aa4c2c29106b9205607681e28fe720f43cb88390fae05fc0d181a702b601cc17f827b058e09141884645935e260c19f8969135e26144dc8d65107a20d441d8d99107236f42ae83db102a1b6c6cd8f25095e19141d089ab033a26f42ae8d990db612bc0ad8baf0fe62f7c5df8db505f6098c18d4bdf813a24a25dfc27d080e0bbc74847f38dea0bfc181822b05aa0b4411e89290fe6231c30e8e230b821a143a147f3813a26b45df8bdf0e263e0a322c70d19a22ebc6cc855d095612bc393803b06ca191c32287e30fe60ea2668c1d11fb120564d789851372359441e8797106a05ec0d380730db6366c79287090e060e844d5860d0dc6101c27a839d07a22054685860d04fa0bbc75948158c1a2054348874d04fa0c7c11e82ef05aa17047118cd10e861a843178d06a09b191c4d94a3b86ee1cba4c2c929040626524c1c9851306142451d49858a0613f44c246878fee1ed2341c6870d061702825c5df078141260ea810b03e5411e3d484cf03c541161ec84f89e6f060479b4faf88063ebc2045043910e1c9a820c0ed1ee140fe2ad842d1eae12aa405c80b113539b62558e6d0dfd40f63898828a0771fe443f5039830238ec37684db112d3fe67fc81e2a06f211c3f15035813e188c28c9031080a02a480050338bc60ef2818c623081140be43f88410b0140b60768c0ca05713cc2045029879e118a813c5651c3a12f436a83a11d99409641a8edd1d993f1e3238fc70855408e4208582a043103c414501f80960efa80ec4f70385406e2a68448a033178c1e1501781da079a80ac3c91d453d4e2aa84fd09020e8c7a95013820200aa7accf59095d40461e185df0891403e0fd900d8212043c015500b88263d7a804c68108d1401e1288070a00b02640df50038132071a800c4e109ea07127ffc6ed1e953dbe76e88351edd179e2f38dde9ffb0bec6da83029ff7204c41f4ff989ae11527fbc46f1d453fd6156828f04e608ec0154ff386e6074478a4ff18cd2116422b84d71fdf14bc0f14fed8e1a19a439584d508b13fae33187429fd3019413a4fe787421b5470c4fe589e611aa7f1c3f30ff6114a51bc3a30ab628dc2564fe181da212a7efce9f095d3f763738fdb8cc61caa7ecc3771dcd3f5e02583c08fe31fc43934fd59f4222627e9c68108c53f462298e550e553f3e3cb8f869f9b13dc0fa4fcb879203b47e58f868f7f1efc2574fcb9dba0fca7e4c4311f8f14b43934f7f8a1a1b5426183a107ea3dfc1f84fc5808a02827e1c6f50e85396672c8e1a9e6f074479b4fc180c202827dfc70d1f6f1b9c7db486382f603b44314fbd90261e92758c6d51d613eee386872a9f7313643814fb78cd21caa7dac3351e3d3ece022803f088d3ec6221804b07853a960208ea49f5f18846ef4fad808e03827d5c6f105aa1b4a7d4c52d0e553e9e298872c9f4b0a3c1ae4fa3812e0edc2014e5b9b7a37ac6b1ce5b1ac521ee288887a8b8b18a42e286170c9620dc4274fa19026115a7cfc70d1f3b1b9c3954f9b86aa15425ebcbd71cca35aa3b1c49b081210141e383a10ec636642554f999eea1e6c7654f9783ae07ea7cac04101413e4e3b7889c9f2300fc2224f8f8bae35c47c6c5b10dc13e2e34684669f130fd44a2c94509553cfe0c68f3e9f0f1e8c40888629f0b3dd43cd8d6a9c67140c24d817b0ae21bac6b5887510ee20946cc83c71c6612aa7c1c6a10e4d3e061bc8f6717ad3dfe26b86fd034d3df632086a89ef71c54770c6e70e5918de36a8ee088bf18dc22f841c9d970cb47654f79879e11927bbc3a31b353dd60bf832d034d3dce3738e4a9ee30f2422a4f6f8db63db630a8e809ed7177432d4415882a15427b4c09d0c46051c0a28405009602c40734873832621ca7b3c89b0f4e07a27b2c10708cd3d8e08381449ec336f441c85809ebf1a042334d9b8aaa1b6c6b28d9b09553d766de81e29eb7) (ReplayFast.packedGroup 6 0x1a8416087c90c0620dc35d82af055a2ad45778a8580b617c4125483791122c1a336c229150a2bbc15682ab0c022c0c57b8ab50c521a5c1bf82c10f8a20c441b866d089e2bf2444c5770ae61d3241bc2c10f8e20dc8d1841f0e4a2c142eb8afd084a2be41cd804b1112377a542c5750aee2a1455a91a5160617ec34786b3160d469634b85f523492a1605a85750af20abc57b8b0306fe1a5c2fa82c10f92180c125805500b2045c09b8a84a34b016c8d2812515f946de2b98579042d46d62ab87baa367018408b51b1806a18e28d7c5190b210c560c0837920be0c520d6c1ad219d371e17e84b905f5032601b83a91b8e032232fc5e10532197a8d6c5eb2357172488f91a9806a355a8d3c05b0be246961618dd30495468e2cb859d0c95468628c820b111d3c0e076847d1e06079a8cfc3c908ea11528cec47b08ad466e28c820d038543de10190f6a333045474b519784120e228b1c03f026e458a8cac62f0cb119e633c83d508c5464e1fe85d9008a0f0a8c8c50508ea15fa05cc151017200aa8c7c505059d463623d866923161cac26484d50afe3fec229518b9132226c409884108a6131c2bf408d8a2a02340b881c0a31314142469092a30f01142ec83fd0781461647a861511c139963738e64a30721ac41f518187b618928bfc01301c545f6181917b82a60b928bcc011004205da8bbc00f003605da00ec01d003e3982660c34f19813cbe27e8f2ea2eb07fc0fa4fad816e3eb285ad0b50e0d45ce043802aa2e315842888590a2df10041388402a2db023c0a2516b8a0e16028b4c73f0e821bcc71151678c462eca088c5570afd042e088810b0055459602591638162038a8b0c0b501c5457e284848f00f20b3c7178f7490a30e642f783cd10a2185a8aec50922b715642c05159844e089413b51178c1a445a8abc04d00a212f2858c1810dd6141c1bc90b120f741ec2c050a9805e3b9c0f4852b039e073402b84db02ca0e643ab4637906a1e5c31b4f218a0e12347908e44860f144c25d83070daa056c8545155843e088c18850bd9b960a02308d0bd10751276308849ca2a7186c33d86be8a4f149c22951518f1a05928a7c7a510261e8c2b880ed0792136c2938454a29b1a346c1514b8a1e068a8a4c50f20c918de28786371ad5451e29684528c6f18dc0d1480b881e19a4218880b0e5542a637590a89cb314ec29e835c9af31bac2878ff303a21e8c6bc883502b639628a2c28501ba0a928a1c28505414506129860aa27f1c34732c7031cca1caa89ecd73227607ec430854d07ae119289dc4f5031e119489cc419005544de234846709ea15340fd51358df217f420451338a260c1a898c633083944be2898408a25b011c02584bc81ef442c07b512b8cf60ada894c251056503de07b840ba21607e40fb818f0815449e7308740a24b03e407f802aa247023c042802a9ccf1cf4733873e905f14242c0449d89021564284856b1ab6068c01783e507d62094293849d0856190c417876902c9448604e8144a23f185c41987b48f3f080c3cf511d8e2a424a88dc54b088544660eb81f6a22f139427a8406a22b0ab413b511387ae04042325111813a100a6fbc5c91aae37dc125510f8bc6101a868c09d21a1443615781fa946b3b4c51a510b83a6062c0fa4f598aaa3d62884c6ed061d1a1e34383a89e5b074c79646c58d8a1602883c2850549441601f80e2a20711bc880c40f08ad43fe14281cb06b943f61428356a063145c81850fb8a961cfa87cc6690e613d3e0c78f4e9aef120c20783c91aed43de08181f6932314042858990a1eb1d2c1c750f38e9243a2878c17f02f6265a877c6eb0dce273a874d0e90b22138c2728e24a1db40ec38350eb8a2e1022874c53d0a763f3439e4e638ada398a74fc6db1d3d439e33f86b8a1cb158c2c950e38c2a322a870c5170b29437e0eb811503ed34ce1d186db1a6543761d18c7e9d3f3a7c25550db8e92325a6bcc1811af23c5286cc6eb1fbd435e14a82af21ab1c643a150d39b8a1de2868c6230809433e0a78194a18f141c86350cd809e377a865c5210b014326702857ea18f14042878992a18b156c25750c38bfe17f427c50c18aaa12ba85fc483146d42f64028430a127424c2bf50bb82fe068a85cc6e71fbd12b61d184ac9df71c3477d872ca16f1c0c85ac6610afd42ce28788350f2e1c1c26c81a2a07f0e8c81f50b18a4614846ba50af850a0a7a856c28506bd42ae14685c08fbb1f7444e4fdf8a021b6c2ae8fdea15305fc74350a79ad642967328ed2a1470fac63f50a18dd63bec769509f97ca2e640938c0aa13b124c2c1509b813e0cf40c48d9ca1330c6c1768272a0f341e42005097907a20d43f9c32d1d9635ac30686d50fe5425628b86230801424e4488838a1231b6c381508f817600aa846c11508d5422e1998e9721130b44827c31b05560d5a4c1c83d106a1c166b586d5067e413a322c9af0c8a260c103896913761c144db50878d021afa382c74b0e0a26ac842c74b20dd41f637a8e168e0b1b6c28189950e0a26b483589bd0e1a2f5a382c6eb065a05ec1b98ff30f4620d43cb87d90e0a3dd419f83130c1a01cc83e50838a721632840c33f071541fe16c85c0a0fb091413d507b9cb620e283cc0451bbd2efe1cf85509307260c32289af137626dc4dc8555177e41e44de870d1aca20e441d883d1bd6)))) (q (q (ReplayFast.packedGroup 6 0x86657680af8aee15cc3a840ad86f20dd451540ab86e6294a02ac30b0f1d001633682350156001402a80310c721eac3d68ddb1b961f1c05780ad05522ab4580827f155502b611a866d0156001402a80310c721eac6ed8dcb0f5a1f1c057829b0aee15cc10c82bf05860dec34880ad0ea62e3a10cc121025a2b0c1578b6906fe0b043488889171d02be039821d05420a7c057821905022c0413b4281962a0164125859d061a0a0210cc5750af20864058806b022e046415882bf06fe2da210cc21906a22b2210cc5750aee18bc302868f0d220b0c090812d158502be59a8b01165e36ec58582b116462ae41bf8121057d015600280ab0cda08d410c82a1053e015459a8a99015e2b241e28b1504d22e1c2e482310f56372c1a8cde9061b0d2c5b440af8aea15e405740558aea15e45808055165e2a5418680af15890c3658083c516220d445b387c50696372c6f440558b9208c43d687c7061a0154352800880ab0154160430d8b9208c43d687c70aea15e41a8830d015f02c4057430d8b9208c43d687c7061a15a4160430d8b9208c43d687c7061a0b0c2b4c6a516562b0c1e28b0e86a318bc2ba857705621814347869105820b0c186c1190ad10866002866d04320a6c5568b011556172411887ab1bb609fe13f82ad154509fe2f8824b00b60abc54e4219800a02ac336823505520c343d687c704320464161830d0f56376c0568a99027a2ba210cc21905820c343d58ddb015a2e2c3518b7c815b1a442ba85770c760ab434782af0bd217ec05686a1158e2b6458940ad96222b64562405586fe2a32002c66d015609fc5128005053602b41a88055058208661bd837f070615cc2bc8ae3151a08645ac430d843a08cc31c8231127e00e42e485cd061915a61bd85730af20e0c2b481251566086455e45698ae615e45728b5d043306e410c43518232015416140ad8536289402a82c1058604b41bf8b6480ab1a7434b8b7a800b19b4055827f144a08d415080050f561ecc6ed8dcb10621fd43bb85990f8600f4056805507d22cac6ac8b6480ab15d42bc8351023204840968ac30162045c02a806b15de2c3a1a8c2c300fa1a740038b2b044318b411040ad8f8600f42e98641144a0d441ed8a7f01590d462b483a906a215a42ba8573058604642cd8479091e29ec32a8a748b3715d42bc859a8ad315d42bc8351058604642b4859b96562a4c31687c104422b0c05191b28ad315d42b9848908e6121453643518aea15e434e8b2b152618b43e082211586028c057c137236502b63e183db07560ea424d855b0ad2166c31687c10502088405780ad0cde1a74218880306a220a2337c56909da137c161866f145a1002337c4311006203441487150cde19ac2f98454945b15d42b9848908e6188c53d459b95122cbc595869d05820e0c1388b1e8b330014025843f0bbe0f041ed8a3314fe1662002c639000a08c22ccc5df009610fc1e0859b0c5a379c2b985790f561ec46e5878d0442028c0018599145a05cc0718119057e0b0c1bd869d042a2b9c8c38a9294670f6c53f859b0c5a00c45198df90c71166e526859a94ff172434d85eb223e08c2519c0310c721ecc3bb8a3294c31a6c2f58616946728cc526cb2b0d3a04b41614a3387b6012c11080a3000e01f44a8c11901c51f0e5938d5916c11666025843f1bce0f0425385990b372a241fe8b2e8b3308840058164800b17442e485d30b3616642e1802d00060014018803912a208843e187cf14662b4c5b882f116ae0d3c1414a33887e0f0451680a91712461c54d4a2d95060ff456a4a25843a1f243e28dc51b9608cc31c8231000600c401c85c30b3217242e885cd061a0a6c1108951964e2b3c59c843f09724332186ca97170509fe055866d061a1a444a887c91b8a18e413f823092a315dc2b982c115620dec3a8430d8aee15cc3a68ab084ff174455785c91556174c5548031007229fc5798a9e81572d042a185411b1202ac3368aa705362d3c2e682310f56376c13f8b0d12a20c2c59f830d167a0bac3928b5292a31e3c12385f500b62d441578aba8ed715d42bb85790ed509fe14d8b4f0aea15dc2bc82ad05562d4455d824f04fe25443b5c76b14660dd4512476b8aea15dc1bb8373149909fe2e682310f6a1dac3d987770aea15e413f8a2d12a3113c5a5427f8aee2b7413f8a6101da251c1bc895094c315d42bb8a6114bb0de4520427f8c5217342ba8573023204f45458b4b0062015c03e8695089e192c2408a5c815719b411a8aa705422c641a58ad10f56376c6e58d5916a20a0413f859d000e02ac1258abb05622c32568c21d09da13bc27884df046618e449f8b4300722d4c21f80a915a12a5e54b8ad7171a2dbc579c4b923252b6602d824a954342f43d5466d846a2a843368ad915e62c0c1508b018bf615d42bb862f0d5e1a3a579caf316020dec57a8af70cc615d42bc8d5905720ad46e580b100d61f1408b8119057d2c0615085770ae62c1c35a875295f30cdc0e34aef8bea092a56cc2350cda2a845778b0115b22be282dc69123292b662a085431b1215cc2bc833f106e09d413e822704a600fc56c813d042606cc18182fb0bba1b2c17280210052038c582c64f0b812be611a85770ae61d445834aef8c820a8241bc33520b519b611a8aa105362c0457a82890cda20dc1bf8af6906f0a6c5808aff15ea) (ReplayFast.packedGroup 6 0x38bc4174b6189c6139478f4a4791260702517c6db16c128a61b68369148d0f161e28a29145d391628b8bb29bfb39d40f44df9881e03b40f18fbd08a937a675f87069b2f36f46f58d969b770db40bd832f161a35ac43a88811b7a1fbc6dd4de7849204840f44dd182f60cbc3ed87d70eba1e9c3f482491b7707a409083849b371bac0bd832f10ea21dc43f8dbd0fae2ebc3ae8ee7061e2a3429882c702b61c9c36a830091231b9c1b883851cee1fa429888909b2f0dc46bccee10a623b9a6acc36b0c0e2b7269bc50f065e1c1a18ec31d0e4d333e30d861f1c45318633f82ba989b1bac3738a4a9827093c439828705652e3e19a823504e52e361ce84a109f12e2e06980d900552e2628a816b1e152d7e2808b5e970f0b5c5c3444f9996304c2278cce970f060c0ac4b8389c640725bec18700e12dee1e9900694530da45144b718bb2377a5b7cef31d12387a4b0c48b090e11c44b04b6b8936156c4134b6991d623bc0154945919a232c01547658a16157c1d186db128a0fba2d1c17316a502063b285a280ff01fc000808095f3062457c47018e0213243844a378906185451b4b678d0240a25b2ce5522012d862ad85010c2a0e8c5afcf3b0e112d760e8903c96b3062404c8af896af140436d84ab0e120e8488b47f18a021fc25aac6f503120cf478f4b53868640125a8c30305f61b2c1724b4f821a365a5a6c36906da251a5a5c09f068606fa5a2c1071ef12d0e3408d8696831b9c38a8b3f8cd23f423b6c6470c2a120c20783c90ed92cf62af83a31d3d2ce60fc81f709ca14f42c74b3586d60d9c4e74b2f832207e2595cb23164f13842c74b23820e2c7e3468468963315bc6f588250a523b8258ac58f09c21394232854d03e512b62ad84ac94530d9c1b58a2896271b9c89f4b118176435a587c4ff217d2c362878f84961714147bb4b078a0a3912581c50f1f312c060c08f80946f13fc51b4aff867e2a4a056c36f01592bf62aa8f2e8cbf18d432f4af78a263e8a57ac4fd1b352bce2878eca95db143c7ba43cd87320f32526c5e314992ba63868d6095cf06148ba41ad80c606b24c8c50f132108ce1999060843b0874119481d8ade2072564c1851591294e2888a5295cb081c8794add8e2a0dac7704ad785b2388256ac33b0312466a569c669228e1cba3ddc70d06e21eea568c46908ce0f5c89c4a8b85a208f411d8a8a959f1d1c1c54acb841a45c2564c1ff1c5119ce37986ef1c4619cc39f4759893e1d6222fc4750792114a05ec551017a117a563c6f51ba12b160c4809f108502be05783029587103c8cf4abf98c20df41bf8c4c957b1bb48c44abb912a2ae65d78726901711c44054ab58a22158470c4ab3873e0e74558c10708c92abe1cd839f1ddd2ab61cd839d0a2e4442555c39b155314540b984bc954f1c842a847f18db61fc2551cd3519ba1a5c69b4a9f86ee1cb40f2c4d903c92a762bb84a1073a2a5e37a8a96923b0ddc80b4919923a11bc2408918923b247423a891695370e6c1ce809b0a36100a54cc39f073a38ca54bc18909f12a560c88322952708d413e4a8d865e452a545c31b04aa095c2fc8da306b52a2611a82fc8fff11dc76087ff0d592a0e8ca86590c621cea3f8c55d0fe212ba536c48b1e8d297614282a105de0d5a529c5610979293625c83c2947b141c7984a3386e60cb46bc4a31867e0e2218ac2c7062928b63068836945714842988bb4944b1ea444e872e9443143c8528eca9287143c375817f1d960cb443a87d7062124fe18185dd015f0bec36586e0800b02bc00289ae9113012c2ef8de69063021482a478b8cf619d42e0466f80e604d22ccc22b04520d7a18ac6ed0629087e10f8dba84ff00d433740af815e1e2c1bd8598815f02bc13f47c583a23b9a3e1c07d0eee1eca3e0c36d13551e2e57680af86f602ba3bfc9c913b20dd4508476b881e1c348c64671806a0294337c30d1aad02ae0558a308cdb0ddc51e464b9dba3b02316c1691e7d150e173835a843318a43254005800a031410c8281846a0a7a10cc21906f600141438281046a2d042ba857915ee46c43d687c71bfa0afc55f8119024e045c0308a8c86a31bb479b4281850e08a42a08543043236241bd8005018a15cc2bc823505520cfc1c4862d06a20a041568af516062ad46fe87c90f8a1e2c3bf88310cda093c33882128cdb19b4337827c8ce32ad40528af5023a03140a0857504d22bfc57e85eb0d36113c33880f30ed62972337c19703660bec1818acb0bba1b2c3708033094e059a316c5750af20aac139813b23650a0600291b10f5a1f1c10c833f0712420411a80c505520a1c11485410a8636241bd85770ae60d44156862d04fa19bc6fe8b510e9a2d342f586910caa194c8d5828107b601141e0466f95762b14564869b058118b6134866d0ae615e431682128cdb09a42ea825109e2137c42181c502d205bc2cd802b05fa16f4370462d818a05021a8c27516020aea10cc005018a08d410c829f0cda18b4142833506a119b60578b6a8c5b0dfc1be8b3e8b3708ac127825122f616f401545998ae615e41a182148433001411a8219236e04640578b55160e250c8d845698ab2215a1a8c57906a20f161b8836f06d628821a8c5770af20d44523836914510d462bb857906ce0db4517430da1a6031a140caf516962d345a283e7235909fe5af838316a9)) (q (ReplayFast.packedGroup 6 0x14042ad84aa9feb1c6c70f8ff506b9470e0c391c2a42340ec2a85167813e459a907c18111213c1637b8f04a08303b42079040a21f146c04f8343046a400405783031ffa443a906c8930389482e37a8e1ea413177c1de48218a162082903c189067a07128ffc189013e0cf46cf4e6b881e03b473551fd9132204c6ff4fe18dce3f82736c5011cd9180e3018778a0f3093c13b504782b60c0a764c2a1053e1904764504183d23ef47354ecd8dea480a410c4ab1042366440088771d9936ce6d98702a0771c6c79b835d0c7b18f420e4dfd86560db40c080e91bf93f9e80987030a6221d46de8d689fab0dc47a64fc981da103c2af857103a20da438981e723ee1e847bac4cf104d3d762418615083e0e8c8fe4ebb8db644e2744c6691fa939ae23984549bff121420790409bb3203c40b9047104d3746373884a9b3718545794b4d8dd62cf252ac3e120d129063a2906a92ab14446ff494b8a2e0f3c20143cd9b760cbc0bd850f0ae21bac1b6821f02ba37443d18313061e35a40f4805b0d8614ac0e680ed02420a0c1248b030fa61e4c2f883cd1049244e12082a092230e746ec485f85a2217a454c21f1ac5229e4028baf1f91217e19a82fe8797126c28783cb0e060f1c81d4809866a39323b3c511225a47123afc6631d11190e3a2814c8be70f3c28b90791c890f2e287870310ee21fc6cc875d09563aec0d3415f906a3b743848fe707dd0576197817b0ecd03be1978363083e03bc323815d079636ec7ae815f14810f2e19783630abe107c0af8947169a35ac4a082351b35057e19a91fe82bb122c238894a81df03bc487832f06c6157c0bd850f14c6253c489891114be126c7348dbb01da11cc7ae815d02be291432180f1081e15c422a910109aa17cc1e586630e0619ac7e1887510be1c2c3af882881e30cbc287880f1022366441a879709561c247ba824881df0cbc1b1817b083e03bc4aa80f114ae296452a86db240d1f8619a8c648ecf1bac1b686e5843e1fac1c24613865e0f3c28b8363083e36ec34690290a963f0c522864709160af48ff916f2372337a078c55f065e01e412487950f32366443580f10db6298c32382bd0c2a1ab2078c50f0f3639ac53140ef865e0d8c2af817b0a1e253445488a71292252c36d8e69074611b459e83c9081e05740af84ab16be1ba437288210fc2184c4048f87085603bc07886430ecd243e1b191df1f4e1b6c4874fa7865e143c37383711f4d481e3238f5ca40b093c19a8272a4071d1470b52018d021aea8ffccff22ea33f28fecc750ee632026d7c7450cfa164c6d7858ca3f7093c63051f78ae247da8fcc4cd104d3fae2a78feaa3ef103c07684731bf2078c26691f5904e1e828f9c7451cad47c60748d84a3df0e8436a8ab49ebb157c0bd850f01da47bc26a90130e0614c47ae8874a3df03b4207855f1bf211542988ab9101d1e6e28780790c2a069c3cd8700a3db188c35d400d80ba07340e7800d0f1a05828f5c6eb06561c0a8f4c09d23cf1754312421f865e20d43cb87d915e635ac5468249061e0c4c361814b043d4796174835ea3c7093c5c7421f8506112c10f51e185a243f2744c4711d451cf639e8e890e85477e197817b0a1e15c437383710e1a1cb46bc8897113621d43c987a70e0609240d186db215135e66de8deb1af1477640988209d7b1c0475e86a6a35716948d551db8b6616f437c8b8c954f16f42dc839f154d47662d585b30c49475e8618624a3ab15c40e887130841179e19f839280a301442f351d380f22eaa416c3c909b620b28e8c6e70e2a0ddc76b51cfa0be0de41874fa78e0621d46de8deb1f4e3b9a8e6c23b0605472e11a8302a2fb45f417e51c98b4e16a439051c79f46022c13e51c58a2237fc79e8a52a3870f4c3ac51c184aa09ca82bc22504520a7a219c27d20ae35c2217c42f0a3e10ca8dfc0ff04a20ada8dec6151a7535c613e82730c0235c25b5c74916d616428ddc235055139e608e81e29a0b140473c4ccd999a341434e8cfca373177c31986589d03142c30a84831d010eae01e85d3075646de3fa87b3043946ce31a8658a35b175431291ab8b5e19626a4c7251a9146961968e86a3471b24390519f82f63a1a8cdc25104ed46360768454a2731c3489c4c8f8c8e323a8c4c29d0cb945ee2d385b70dc145d688b90d2a2a305ec40a513f8dea1d02821c71316ba410a89ccabb1e99447e12782b2a22f16a42db8658a223122c6414b5d8ae22d72879c3d30811435e2378110a0270c7438140fb81f6404a86ac28b06b9434e2ee86e09ac71e8c6b150cd865a1bac41a87d91ad60c3c36a82c705fd42fe1eb846aa17b052c1414a2d945a1bfa852c6811ec9426624283c91bf141d61279061850a0ad281ec113005540762a68464808709d40218fc081cb0a840724fa39f4609f280bc747029919ce3398e16a00b08fc1544fef8c9a17027f4caff046a3e8e7f480a09f330ccc1c44f7b86ee3dea7c2d15100193e063118f77846a20da7bac3a10c1a41d27a3c10503ed2dae2718ef288432ebc6cc855f0a021b6c255842116d51b1637386c4862f0d5c18b82b49e7f177479dd19521aa196279bc5770e3636dc1ae4f31849e4262210c4210e4d3cbe1278fee9e3f12240884f0b844a0bea4acc48112b13bbe19f827a9d97025c11d827284bb0a44147825c9d7f0ddc88e4e759d6a) (q (ReplayFast.packedGroup 6 0x14643e086e71faa225444b8d99106a243c24d85010aba1b6c68284ab001a1bfc381815b064e1ebc0e1817909b60f7c5a589c2921f1464373890f0702163c29d853d13920cac0c08351239e26dc85689d8921f1464774858f1de223223f0c38318b51f0607781970f821f84487800d06c626fc25385190f5e277c0b7874521c243944e983bf21ba27523f0c7c101de065c487800d0fc2146457c87af02b60d8c4ee8947111e27524a3c36300e628dc84d89d2923b1464447490f8f820e04464c36313b11f861b189be8f8303bc28c81970fc200343e0890f111e2322487ca41139d232628c85f721361ebc0b78a03094e27e41df83a318ea2d64242893c8f8303bc28c888f01de065c3f0800d094e0dec46487c0801b1b6c2ae8501093615c4375832b06da06048f58e9f1fbe21d41cb803b1b7a1f5c4128d6903d2455400648c981de129c36d85f70e3614644e288cb139a26ac464858f0a7a243c04f816902de3ebc27a8911038e0a2c8f2490f894e3d744e148c98bee27344e285191192120c238848b0b1e270c4e3892b0a72208a464c4a71042443c4e147c18e9e1f045014863874218345af47af866e1eba3f0c0ef0a320e045088a41111e03bc2fb89c906da27f428c8a0f0c8e1f84245848308e2163c49b89f3140a14e404d894b176640a42ec919518e11f862fb89c906560d0c67d40ef81de1f844318381121d218e3f08fe690bf074448e47e181de3f5444b87d90f2e1b9c3f0832f02f63e9c8ef914b0daa45540ad885f11911f8607787e1070225da3f0cfd5112e20d444a8d990dce14042ae86db1a0a1c0c8f5815b064e25ac7758709846a25a21e5c36313bd03be07785630796163c27284e31e1e0e044c890e50e8a15c4384817b1f6a28444fc8a55139d1c2607783cb21ca1d144be43cb81de0dec1e583dd8e9e43921e6c2bd18b50f2e7878571070226441e58a4507ba0cbc0bd83630e121f8436d8863079a1e6c52a8946879b28fc1e6894890c7158c37a858f09ca3ed23f0c32f1e1e295c4a6906509221f845214709865e0d8c0bd8f0f14b2298c4a780790aba1b6c12487930f2a1dbc6de880d1b322204255870907be0f9c4318e4d14bd29161e58f0f070226442b883dd02f60d8c52d89d90aba1b6c5638a4514aa296252dc32f06c605ec7878a5b0aba1b6c4ee8ac7a43e274a52dc5631e1e298c52b87e108ee2cac52d43dd9fce0f2e787838113220f2c56383dd101243fc36d817b0ae236ec4958a55126136ee0bd832f0f3636ec4e150ff93e624dc83289c887bb2b1c0bd8f0f111e13941ee90ff0aba1b6c90f89c320d201cc92089b0a43f0cbc30a8b5f0e1221fc3ae824907d2319a87fc17b065e27cc4e4861506da487c581887500e636f40f4903381d20512563c17b0ae23c3c44784e513ee283c1ee8a5513990f7619a8ac687973c3c44783cb12ee25ac24d832b06da0f746364e4d8d1a2c9a633cc871f1e32021e5c4e509c60b4470f8e13064903be0778a0301de15c42af838112fa0cbc0bd83631422277c36d8c670a2e0f2c37589cf05a243f44de4c6794221b6c4fc922307460cd4633903318c51f0650b8a110ebf191c36d8c9122ea325a077c0ef0ae225cc197817b0a1e1f044fe855d0db61d7c4e286eb20d20f8492789ee8f830cbc1b189d50e3605ec28885610ebe271431b87a3136643fc6b4475f86c6184e4ea82d121fa26ca077c5711c9a0cbc0bd850f06c603bc3a290e122e231a419a8a4113a6276452a89be81e327cc2368a0481df3934197836302f6157c2b887c113ba03bc4df86eb0702276436d8a2f249e274a077c32f06c627740bd855f0ae20e044ec86db145e274c078892d0c2603ba078c517065e36ac07883cb0a7214ec26a88231f861d7c4eb47c18f82393290fc6eb23d6391c36d89f28f830e0492592510c8e1c6c90f8dab1cb20a1432e87c118e1487e197836302f64934142835d0396487c6b486eb06da087c3d1521fa43e2722928c50f02f60cbc2af8571141e273436d86eb167a27dc927c5170795492e1c0832f05a2492c73d82d11b5643f4926c9b7145e26c2925c2d121fa26ea8eec3a323ba40528f7d12d01c510ae21591ef0e4d492637a82d11c3e49241ab4053876e224c896915700a5492616882ad066a0c6a726ce4d0e8a43848b8897112ee0e8c36d8c7f2066325a726ce4d1fcf0d8c4b64e4d9fce0c9c1958e4d12d53f9e4bd86470abe25a48f0896b0dd60e044bb85010db63f9a6d7cdaf0cfa14e429d846309e61cea80ac46d2029491e12786f50645365e28383710dce05ec6cb8a2b107248dc6ba52458a0e456a921c55d1a090f764c8857112ee25c44bd896b0aba185437581811d3e0f74876524181ba051a593c563164e3ce291fc5190b1d0ee61dc8ab4a47b09c464052398dd6060491c463f852218fa91cc30f0fb621043d39238a47747ac43a887f1b7a210491ccd69246f148c2c052358ab242de28390b6a46719fc7e152318e8a43927dcc4cb1f7148be3468fc2a45b05ec0f1522b850a0a8a914c46109f1057e30a850b106a057c26a8e46a15b0b1c856522789ee2dba912c7450b29488e28089cf169a27e2910c4831041487e4e18a2f139948761428e58a4371bac1b6821ea43311bc79a466d86f219b28eed1dd2425485e1d192129043156c1d18615104148561a191caa427) (ReplayFast.packedGroup 6 0x3b02208c0dd135d05360a68ab1001a104444790e51e1e1384288874f0f2a1b6c4f589e10c2a319c23b8b2313c91e56447851113cd104600689e3001a1ff44f386db029a10444e88ab113d62084193832d13820b443ca90e11b561d3c29d853d0dea0d8474e8e1e8f2b1e5424189e09043053400687fd13ce2ac44f5841113a22a4c7268a3713da36ac375853d1f2627023fec38102991e5641089e0882300340a6838113ce2ac44f5841113c61b6c2ae849b0e2607440bd85710c8e10843f890430f4221dc3fe819d081a103c0f18e8113ca03a47bc89e088231b6c2ae849b0e2607440068ab113d6143c0bd81190ae239a44f18647145e108446c88d520861e843ca841103c6069c02b875a9c9b28bc4f0414d829a1cf2682c50f065a1bac8764c5f846a450a5a6c23501cd2ac60068ab1029a1cf45a69231070227b438689c120e2279a5a6cab1001a39d40a6873d07022ac4287800d152627b43a290e11382279c4f18b4d13c12ac64048ab1029a1cf4918800d13da21744e84ab1829a1cf40068ab113da1d142c990e11912278c29d89e108da3b3c4f24ab1801a217440489d0952700340a6873d0dce0e044f18a378a1e05ec2b8855f13ce1b6c59e924f13c11cf600689e8829b15ec2878197001a456c5498839107a20d462f873d13d61d545758a3713da05344e08f251ad62bcc4f386d50c2a12ec4f04a379bd6143c0bd85711f7e1b9c4f2882508260f1c558473d98be003439e832d1012270239ecc5f0a1e456c41e8797106a00342bd8197152605ec0d1815b146e27047928d6b2162279c36a89ed0aca386c38d84e30e7928de287915b107a15ec62f8835107237ac0068a37029a27b438686e70e563b643834c5f8a1e456c41c8dbd001a236c46b81970ab205ec4e88c5f03a2215c0f189ed01d2341460989ae9a0b065c19a8c5e98e32e2c14f4a93801a341472689d118e2278400689e315261d544f5848719112a4e04e862315263da2638c00d12de278c585880918e239d619689c09c9b1564006896f105e20e46de817b11b6235c0e88c5f1e32078c4f689af01d2304e92391e3011e304a682cd05064e1564283800d12de05ec417883d106a1e5c0d380731c9a279c36d8af50e020e8430684049c9b141c193800d12de05ec2ac882f107a1e5c0d380730a2639344e88335138218dc90e89ae9c9b1564006896f105e20e46de817b03a240cc0f14d05801a34144f18e0393ce2c2c4f04dbb801a2782682c4a7064e00344f0833518e315644f188d911aa25bc4e0848102f620bc3758839107620f485b8805106a1e5c24e4c5f83a225bc4e08bb586e62d2a5d9c897170f20d437f47cd9e9a1f349214b8387761112036c06d1c052dbe36e8faa969715645da4b2b8ab239d224ecaf30dae1b6424e4ac7866a491a531c0610055297e280909094b71b6c9104a558abe3f1a522c50b1679290e28086db23d528fe11a828504ea1ad415048cf83b22e1a3ead01108891f4e049816f037d1f461b681811ced1ba629c8d8482c73e9401540ef8a9e251a006c37b01de003439483710ea231ca006c0ef02c628543e981630dd2065c07787d102e6283400689ca8fa31f4c0b186e9032e03bc4e5800d141a03bc37481630ed214541bd87d113711f4e0b180ef142a1ba42fb81630fa91da61b189da82c71ba40b1844b139e112c283915b107636642ac876902b605cc68289c888970d8c283915b107a20d441c87d71b7a1bac195844a8ed31da4077837b119e1f4c3b4850722b620f441a80ef06f62dbc37187030db627223e9c76901de0dec3e988cf864e2e0c5b747d38ed20d8c283915b107a20d441c87d71b7a1f4c375844b86da060491c923b1ad20c4c38381e90dae073402d85f10506112c12547d38a2a03bc1bd89ab0fa32dbc90e8b83119e43f23b4c3630a0e456c41d8d990ab21da40ad81731a0a27623b4c769065626fa3b4c507137e0db491c923b058e1b541a182fe82c71ba4077837b060a3ba41b18a3f0bee0b443a88c5f0a0e456c41d8d990ab2065c0b18d051421058e3e8814b0fa61da40b1816100762bd251fc3630dd225365aa89de928f1bd439e48cf85d6386a374c6e9128e03bc467894d12f228544e5836d02f60d1c33f8a3f0f4607a40748d8b137125364a6897d129a141c8ad88391b7a233c374871b12d60cac1b692391ad20b1c0e5835a929b141c8ad883d10721f5c6de88cf0dd225344e7850722b620f441c8dbd0fae25343cb832f1d6a056c077850722b620f441a837b16de138c37187030daa1b6c4e48e1b243a26aa4a6c50702f61e5c19781a71d6a15c4375836d1f122532467c6e90faa3f9c283915b107236f441e8363137e3e244674a3f82f6486a374c947148a0d8c37489df06c623444698a5513591f561b180ef13b51ba619783630a1e05ec182869105a228fc8ad883d106a1e5c75a81a7005e290c62f814b0fa21f4c3ea87691066059436d8af50e021c0c2e383eb0dd2185a51fc0ef147e053450a4a598f26092252bc6dd0da529165228fe694ab48cc6678f76948b251c521814d12f9290e0778a3f86f628de3a889918e3648ca4a6d1552151233e0bd879704920cbc8a5850f0ae226fc467894c929f056c859494d8dd60db4854494986c627724a3c37b01de1d54487cc7306fe316a3e0d1e721c503be2b880ef032e))))) (q (q (q (ReplayFast.packedGroup 6 0x71c0e18061008202e2935d26b19da1a64672526b8d3a1a6c69d526983fe0cec1c45267830a07fc0fc4a478a2a05c45235265830a1e7a041c0f70106036c0a341eb83a206041b981eaa4c73a644aa521183ae1c6c2bb9210817b02f48334d7b8996135c1f94a8b83ae1c6c6bd419b8a1a135c0cd83f2897f145425f40538a26014a149c20d0c89095654582d106ae0c6c17d82fd04ae095474c86df0dba0a4c2e05261a31a381456e525f8bee084222bc80d1bd6115a92ec6db1f4d496e287832f0e051d8e0ad8762a4b31d248b840c78066031a92bc22f208949563768312a4a706140ff8d9c9ebb20346de8f5c9efb363c07482bd1ef949462ab84890b05493e2b6855720413ea604f8e4488a31334228882688af116422b84d51f512c560828b15040a14e429e846509ea07ca91dc74b21c919463a38650a37346e439688971136136c3d3852b03d546e6298852914ce07aa685c47d1a1620e491d91b8a49b07a40f384d709b214bc298845b1caa1cca925c185040207e2707cff31c1e4912832d06505fd0e363a4838ca483056c0ce8f7e89a70dc46f58dbd09a5342e4068dbd1a1548c640984c708b146e62c182cf0a3e49028c6c5590b0543061b88b7b88fa437441c918c931b022c5bd43c5931a0f1258ac205162913f627e90c0886b10d48dc44ad89fe12b2813c50b204d18de1968636951708945454f6f89fe3dba1f0c17f07c11eee2ac87ba8b37054c2cd4307865a0c1a8a7c479229d44ee0c5913aa0d3140483450258a16409281cc56f20711efe28187be9deb11b477a4651a2aa19fc70b87190d7a19447304fe59fca1d027edc3c709aa3f6c2354a9f83a237ac6de8715153d3df609880c51ef943fe0c090fea31b03b423e9231059e148c28f84c703ce3ef48c6524189961ff291dc5230b051ff607687fd08ad48e63468e1ea437396c90d44d383ce07a429884d2a467123c8c7523188fa160c86e8838a4471ad42234e319c620b3a90fc83903cb36f46f5872f0e6214c40f24b4f87aa2d3a90dc8390b05479671781a097d32fa40938c16a3bf1cc426a8ad281870a3c061507b8f261e5c6de883d20f545563a38ed4a28721043d3907b905e148c7734a2b8a1205ec1bc86ed20f628ac2918d74a1ff1bb46ba4b2b8a122caa811d023113543b61428280a1c703b458050dd901a36f40768f3383d2079c26b8f32a15b05ec0f44d9f8686367a701cd710c2a380a12ec24f224a09cc18d827b05660b7c2ed825ca1533ff413e509186560db41c24bbf89422efa839c655089141c63718322a0cb41cc17d503d89260b3a337c0c50cdd40ce30a86a6a05f021c90350118cfa1d52785c22b1e1540260838ff0951b05ec5464987865e261a7fcc4a509460b925bec25116f9367e04f8d9e9fe3104c2334a2d849e28b418d4e8f8aea3a3a7f3c47d01da20346de85310a5a3fe27e3c3bb09792d9e2098b669f570cfc5674a2d8daa0bbc5164f23891e01e4791494f81da3fc23c4c5070c2a2e24246883d129e1e22026c04d04e53e9621c84629f2708d41504f41821a40f2798cf411e6101c627980709a1703b46854f6d80f23db27bec4131ed211243318f7c9a17342c26b84589cdf39bc37f4f798db61bfa7b4c41320512c4658882b49ebb03b47fc4e33882638ca79ec3cf0b453c962a58fc2961f09645be47d386861f4a57ccaf90f5e01cc0ad8b0e9c7f13ac0c38e3e9dd70f5427c4ee986b207aa0b1c5f902c53b8e0c1816903813b5e33489e49d3b0cb431b8d629d0302749204d77890635dc334840f079220447e8852909b539de12782729ceb177c6ef4e4d88de32223f0c7e118d1380e03983f29b7704dc14f4dad8b9a08c2526c04f1499319e195832f12d531364e483a313892e2624682ce8fcf037447247bd8fce1ef25c3c6151dc52d6625e8f3d1c352d5e3738b4d0e0e14848174b4d8dce3b5a59ec36906e2277a558c6e30e85233e0b488ce94930db41b889ce94530a14159498f83020db40f4498d86e228a24c5d1830d551d8e36a89548ebf1a34502473d845608a41ab45a3820e4022255c801107d0fbe1f78dad1c8d10460ad81be829b0534558800d013210440a343e38caa0aa20a6c00d13c61cf40a6800d0ae2157c558898b0ebe263c24d86db0a02168c6dd92210746292425581810dd6206c59e8e6d104a0c9c1f283e301321f4c1df8bd28b471b6c2af89c10136140424d85190ae206043758763131a18342d1498f8e7a00344f3498b829a2ac428c855f0e7a0034912875f189a279c36d8501131627841d18b3d1cda0c9c3068099028a051c13e80b10fa62d324c5c5190abe026c4c5498d81361c0c37f83270c1a39cc27a90ea9317140436d8c4d0ae227044f681811c761d8c44b860d170d1d7e0a68ab10a322d621f8c3c908da0fc239ec381029b053439e45a39cda21d41d08825078e100a0a6c00d13c605342d18b890ebe00342ac850713ce380c4f5809b0a36121c2bf8a3d107620f40ad8d99106a07040df832716ad1d7e3aa800d1316263c3af898c9713168c0068ab11712278c2ac85070ae2279c70189c10db6026c28d81810dd6188c3b14b899562168c00689e30312003419b8e731c052ac60a6800d12dd2a4e5c4802a946f177c2ee8e18945f1d4463445a3829a00342d1896e9043011c0bb47fd902e1ea40f1479580e6) (ReplayFast.packedGroup 6 0x4cae2bd8214a653158c2219329088942561cd839d21294ca632a80e0a64f017c0c8928298bb0d3c62e515183a24542992c47511554c8e41c90d6a047408c7694827898a209a990c1d1117d47de0bd91f6a63f23948d088a2a63b0dac98d50a3a146322a98dc7150cd21cba98cc51509792efe2bc81d7177d3d66283815b1eb14c5e2838f58a62b08347cc53138ac22aaa988c6d523bf14548ef530f84064b7a2a0c5470a8213e2772c5051dc94c3606d8091028d3f2e0bd8fca9fdf194c7f7530b82e644ca7bcc4ff0c2a3de2984c11d17251fee1e483a3081e0fc43fd84549cfb05cc73e4e058e2a3b84702916aa34b05fc37691a4a60f456c2648f4a9c932e044134d59840a3922454c6eb06da06041a888a88dcb0cb40bf86eb06de35643724db18dd60cac15e8e471b6242428a3c409080a0ecc4884f9d879211dc33491471f3935ee08a900a8ebb01e430a84911c8e21f443f88010eba35ea982c80913594c0e2878eb50ec61c0a980c15b15194be60c88ac681df06440778e36a44f075c9138e369c5738ac18752558dd60c3a6d7c7451b5d493637882df063d477e0b984c0a0bf0cec8cb4e13a4160b441998e131c013a760bd8e9c9de3060482f92549d5f11fc9264e279bd62034334847f23bd205677889b11e1e389c94d8eaf0cba26cc4dd881512510e3e3a4838e9c4f3bc4713800d135d389e4d78e2723f149361b88fec9c4f389c4ca50138e1a1b9c238840f1f7e19a48098fd09d5f3c3c75751f986c626b28a7c1852223040c0f95013a3f222527f6c6691fda03b49264ef19de226c27d0c1d71c5213dc77dca8b03ed3bc628b858f1de21a44787865d0a7226cc32391111252320c238882313693bc628b8ef1135e26ec87087450702163c4b489bd065e143c4db800d1df626541b7853513553bc64d88fa11e1e26cc77889ba9f430dec3a592f89de33bc44b4864715ca26f4386855f0a1e1b9c6d5853d0ac238344db89ab0db60cb4809480b9f7e103c334880b14da226408e8fa09de3265478789b312d2157c8708dab07021d2c3a489b7137626f436d86470e1a2f5c89c89ab06ee3bc44d648158916191c641452ba29e136c2958814a5ff14ac26d5257904a206c90b4fcf81da11e41e4817b1f9e394a7e5c50d00f23f2a6eec6eb131e06048a743619bba495a0e4c1c906c14bf60588d54a007082480152fb8132085a0cac01f005206545c64ef587463bd297cd0e11cae15843224fcda2aa385c2a78fcca5ef081c5e250bb84162b8a717ce2f21754bd61a382e4952300ec54852f3808a412a978cc8b0dfa31a2977c3db01414bb6105814ca5d7081496f4d7b9af6394a974d00d10c14b9e0b98954a5cb05fc31b41e586e20792691cbd907d6348a7f6c7a9113a1e9440980ed1fd93cce28b908320510e4619d820d0721203e40787a11e654b8e1978d58a5c338342a78fc2a5bf040c59752dd84364b2c10b52db9e9e13e296cc099027d4b5e1e4847908b14b5628386e70a5a147c84952d38a023bee36d86e71df54b46142910702720ae287dc21502993d6636d8f589f37080c1c4435386a63e6a7f2d0fb1fc9014e0ba8052a59f00fc05092cd8032038a7bfc1791c51066e7bf815b033e068437e819aa59706147cb501f87b60e8c2428bef203e31d20dfc20d0a320d040b9928f037d40fe28586db207d4b2604981c4a58f1d341c552c5850a2122763c18504023b1a961c1791f720c9c0e152c18746335a448c17b065e224295fc83514bd4af60e88b4aa57713cc20152958a9a14f41d980db088937060c29294983f08ac113831a9093075c38d835c8b3b376c6e58dc10b3a21225cfcb9f183d30763738730973f2e7c1f58c1ca573175432c52b7822a1d0c2a5854f08d613d40fd52b5a21640328fdc24f23f619fc5884edb9db61602959c27d04f608ec1288162816702cc07152b1830a07ca957cbed02362e8a54bc577152d3dae8bd8f6aa55b089c11482b69c7f060c71f52ab8922185466e52a983aa07ca6a4cd491a994a9e00982e4a1ab00ac2fc90d484f3188411e8278a54b07f471352a38a1611e476e87971d821bec7294a6d8cd211fc3868a6d10ca3a8e4068deb1d46135439552a18a12392a854c09302de08ec854529f846a24fc62f529d890e160a94dc74b21c14a661968e469c4b07fc0c28ae703f2389427180b89ee7141c7b95297842e0032763cec7235d105620a85c0a52b080428c924b017207d27adc5071eb62b72437c505091a1ab44378841171136760c380891b39068e0bf832d0345419e8338742a52713ac252854503f6110c224804b20194a464498b58a51f158444991c4a49f035c06f802a822311bc088924f107138de0fa8e3703f5311e2ec83c2875310941f483a895c714642ca4ae195c62b8427c434f86920d3c623528d8caa111a945c11f17d9086634a8218985700e401e8c2aa5131b1c3678300a50f45948b18402a50b06447e192838a9e07ea940c68d24ff045489b50bb865242ea93ec18103d1394e2868e52a4f7074c0f95279830e07f407e81f2a39f1bb48e752778296058293ac15103b949ce1048a30a4e315542ab89fca4df234c4668373117d42d628390b48c23157c3084e4f8412026c7274611881e11bc32386110b0549b61028daaa21b075c7798d8309ee44320e3c5070c2a15f433086fe8173)) (q (ReplayFast.packedGroup 6 0x941428a9d1cb20d5c70082a1053e038c32a88b58e9a4202452c8b5120a240c8af88a49c030bb417784c2922f24240eb90f71166245c36a89090a0e239c1cd80170052009400f908b1c02144c25d8e190aa63c4c2bf883d106a1e5c44289449e2711f423788ac9c03245c48cc0170052009400f86db16d1245e4848917123222ca58cd0fd243a0bc425e4ac387362b0c25e8acb85ee0e22561ce7b05d60e2248cc51303ae141c1cd80170052009400f908b15862b2c48c84bc9597056c178835b0e3623348d288f89587144c283839b002e00a4012801f1c3224662a98581107a20d46b58944922f242448ac8b311de359441e908b106a35ac46648b7917e22dc484c5e711a522de46d891711f2380448b857b0af2239c45b8513121206148ed8bc503fa2462484c90910724912484c39b073a37ac4848915178a2b2c74b491587361c347df90d1122924266f5857b04362f1400b8029004a007c5748944916f15ec48b8e010ea2141c4738017003e2c64451847d059e20e46f58ac3043602845e28bab15d222dc03c89089587141c473847d059e20e44068579030a145499891db1d2e03a44708ac311c92c6670089170af22c640c2851503fa2f148ed4b1991c2239c23a918f10720f24283857b0dce075c00b8029004a007c6ca8e3702f22c641b789449c03380446d88ef1e07156437385070b023dcc41e837d257d380648b88f894870cdc7004947895230ca48bc71b177e154c283839b0b0220e441e880d106a1e5c4a38a43122e236c466888523d64c444594a438e362efc2a985070b02251c41e8835002e00a4012801f11b623345218b68928f1c6c2bd8946910b35ac44281a2922f1c6c5df856503ae138c27285131c3e07ec33180e9122d3afe27b8e369d070abc4244acb8276100a48ccacb0435245e4738919220211641e489169ccb0d148014d518e920e2a40ec5631ce24ca231bcaaf0c6e2072455c47308da22aa699c47f1fd907968c781e51071324e2829015101a4c8a61ac557081e462c751872b107213242bf4923a5ba44623b5c5570ed524564e689231ac2245254ec71b0aee0e7c250921d0aa120761cd839f0ac611123f3c74b15c51d6638d921d177d179e999834711ce005c2de8029004a16ac00f85e7103a141c47a847b0ab215fc41c883d1bd620d455388f9118e15dc61a86f50eb24cbc54e8b690dc2146c36d91d9230a34e23acc5070ab215fc1a3883d106a231c61a8333002e16f401485ab0eb21b840bb91ca8eb3141c2ac857f10762ebc1a388f5107a20d44638c3506661c4c2bd8c93046a0c0c7cc86d50eb21c9c32086470fce46ea649c3470a0e15642bf883d106a231c61a879702b622cc199857b046a3e643ac8203117e05ec7984759802e0e7410981910eb247647d14c35802e16f401480250b56007c4a2833f046a45f45a886d50dc205cc6b588b29597146c1cd839d013e100a553c7151f6d22f697082b103f1207647985e711ea179c999834711ce005c0148025003e207445e88b316d21c4c5538ae50e92496499088bf11fe083c47288a30abe47da553c5610a2215cc2508029004a2a9c0ee82070b1d22f698988ee903b22f445984a70b7a16ac37086db0e26005c01488bd02ee14042f3933311ce16e42d9881d15961d2434788f90cd239940cc8f1923a6324a565c5b90b5623fc47286591aa1207636d881d186a1d2447c48ff9e1a4764470918508ee34ea45ec4a70b7a16ac99986e10bce1b6c45e86db041a239c2dc85b30d1e23e43348c92917b083486d463781ba196a2f3c5e711e6156445e88b32666239c00b8029004a007c47f88a308fa3c4c41e8acb11f21d1c83e8e1722aa2514271853b02fe18dc7c488ee9597228c459847d1e2620e43898deb002e00a4012801f0dce214c39589450cc63c9c565824f05692b2e1a385b9004a0a541558017003e2e3c7c080a091ff005c0148025003e23fc37586e7128a41dc47c48ff91660e6c47f90d111c123fe47f88f9232220e46de8747068e455483e854f21ee4c8445f926f1dcd23fe23a8507002e00a4012801f0e2a215c84988bf06ea4c3c4a248bda666239c45e8a9b11fe141c4708475159623e437385591d7e499445f4acb841224361a28e8292031bac373890c91ff179c47948bd8bce23cc999834711ce228c45e890111fe41dc9374901a642141c78188be91ff22fc7f088f8917b239c451847d266607fc45e8ae70a7a2aac47788f90db615543738e51216d22f63a38fcc8f3f11cc81645e7a6661d2c2f3820d24764a6c4729333159634cc47045e7a6661d2c47385bd0b56179c47f820f21c243948b885950dc2139447288bb0f3e240245dc8e10736426245cc39b117622e445e909988da1b6c1d18d2491ff22cc84a8017003e028499485e726661d2c47f909923a7081c45f5099802e007c050839b005200948b888e116d2228c1d18079174d23fe47f8917115a081c8e945e7a666239c2f3820f212a4ca445988e502f6074447090991145179e999874b0bce4cca901c4e32405248636d8920a6731d2c8d75337857a0e1299ac2bd06560e12739c1851ce52c1e375832b160d34160bf8d049a670e6c2de85ab11de1b8469953298736005c1cf802526514cce1b188daa3f71bd48fd528d81ba4a32998c56515554cbe250839d0a2a2a5a996c2050701) (q (ReplayFast.packedGroup 6 0x194654c86509617141c5ab4acb8a1a3c8a48fc55d123d1a1e01e86868347143c0d14ac383be4caa559c08716f92a7610492d88b97144494743a98b960ea21d6c5d307592a462e78a908c7b2acc07040c1818218f254cca9901c128b619a8a2c95370cd46094a818a163db24b1c17f2199253e2b78d76928f14e481d4945801e471a490c4731bf1247e2808e9e923706048e7491783b63cda1f1c0dd07c524562828b8892131bdc5e147678ac21d9a336c3710cd90eb601e83ac8e571cac72a92d6920f09d40dc827692070af43e883850a461fb4420909c91ff09645c548e7830a023407b48bf87061a8c16046878ba61a1c10e48bb8a321d5245cc04b111210fc897904a916f15947e348ad88de258a455c2c11ba61e3a44fcc9519121a54648481d9c5213dc70f479f8d1a4ada347c68d022a3f9495b873520cd18de3468185022a4adc0fd85e789e63d22261c20b0a32489222cc235068609ca1cac2351ff9087e2dc85ab0c6d03861cd839511e6038436a86db156a23ba070c8ab0986238410f839511e623941cd80170b7a00a401285ab003e03841078459156a31f41d18b6888b31b845658a5281c322ac10f88e511ce130c470846d079203841ca88f308b222cc0bd850f03be15b400b8025003e045c45180a101da01e47c392a31502136a261c39511e6087c47280e103be239c2dc80250b56007c84a88f50cb22ab42388647022e228c0768c2088b3239400b85b90b7a00a401285ab003e0834989849d0dc22da498a88cd0dd6060420888e1212a23d432c8c8e8823140424d856d0792495a1cac50711ce22ac10f88e521ae20e4406846f0abe03841ca88b3093a179c20888e11bfe465c45144119156087c472855f072a22cc473846f093a179c28390d7107636642bd8909002e00a4012801f09862da422c90c50412026c20844c3955614ec29e8d89118d12761cd86d50db6477c477439591ce22ac10f88e5121203841cd819709860e5447090d111ca0e54470850721ae20f43cb8835002e00a4012801f11ea1dac47c881d0736005c0148025003e1b6c4778513110a384c4a2439582f6141c86b883d0f2e20d441d88051072227c1ca8b0b10122334375832d093a35aa261c57b043e239407081df11ce009400f81171146084c3cf421f843e23cc3479245107a1e5c459850712120e6c45686d50db623bc2b284c302b620240d188cc915b087c479868f248a20f441a88b31212005c0148025003e20766b5880912891a3e455821f11e6156447380170052009400f933116d21b6c22c8a9b11c211d48cb85e7864e0cec85b86eb1199116600f802511e6242407081df11ce045c4518d0b0cc6362c463421f883e22ac48480e111ce158c40e88f5043e083498f91a11e1e2dac0768458843f22ac40e88f501c2239c2dc85b3116623fc287817b0e9223e4347870d1f6e087c44c889b155a204c3d388a308fe179a455c8db1156242407080170b7a00a401285ab003e23cc46388b711f21b9c7ea8897115a0c9c197832b1166251498982d1046a1b8417e48b781c2242445588f3118e478446686eb065622b43d18d6903962a72456c8350f2e297c4779313260622ca455c90901c2005c0148025003e15ec28388db0896456c4a288391bd63f5474688f88eb3146410845e791ea253c451421fa3b215b48c288f511f2238433486e7079222945c284da81c3242407088bf0eb20e6c10f92f7178a3a5c10288ab0bce294c55a82f105ee413a455c191178a15e438d86f500be162c5c645e791ce179c9949095002e007c05085bd0b561b8445c88ab126e247c48d84731c8122ae45d88e48bcf16f42d586e111ce16e42d9868f0e9e23e447a8017005205dc1cd8669120623ba10fc8b711ce179c45f8759115622b4272821f15ca241c48a445991f223843348458922b23d445980170052009400f89450a1e005c0148025003e0cb447c8b690cd2242e36d8b12920f0e6c5618ab4843f087c46d48b7917e1d6445585e7115a087c87a88da843f22dc2f38759115605e410f49039aa6251c698490194a60bdc55a48b78bce22fc3ac88ab115a13dc0eb8efa915b13dc0bc88ad043e1c6c7798589177d087e45988f9002e00a4012801f128a1b9c1b78ae9043e225a455c8bf11561c6c7148f97177e1624457ce831b0522ae45f88ab1c5222b610388da915722fc2bc91db0a22145c45b82050b1616f42d586e111ce23e445688e108ee22aa456cd451a321b6c1b7890a915722ac23c88ac88b30f247cf88991026116480a92d708ee22b64569329115d22de71488be8eb322fc2bc818512121d6407085191dda476a070c0e111e51d6645f890901c216843ac8906914b204444b8f9c81c322fc07088b68a3b0c9c76f40e181c20e1e0ff8345868a0e22070c5e701c2234a17fc6eb02fe2092070d0811462239c48b820305fe229484580e112050bfe23e932481c30e1c00b802902ee1b5417f857b0a3a141c2bc856d059e20e46f588e107920384385871b23b624841aa81f10dce38d439540e1802e007c10180a100120e1c014817703ae0e6c01285b30b562efc6c4835d01c202bc480827b1b72488c2b3490183ae0e6c15682ab20ce3e5c0bc8263122a2404412491596da0fac5b94903922a22968458a310406075c48b857b12062292482ce1905f212f2481c39b002e) (ReplayFast.packedGroup 6 0xc2636f8e1a85db1c5c38c8e15224d0b0e24692410f110a8e113822905690a0e51b8658849b08bc19242238e9221ea0bec1d11769059e19c9246829728dc35c80cf8bb2175c70c40cb840246ba063c185040207d2040c191020607ea03fc4131f623bf203dc36f0c0e3ffa032c4a3093e1b82028c32f0656260201dc9ab137a0de44ca40398c062a12019c03915e208d401c8af100760bb458d80cb00722bc401d82f3163a0be459b80330dfa2cb2019c03915e200ec17c8b370066127c3928b3111122c942e783970bc22cec1768b1b0d86088c1798b1d044a098c2cb86b516122ccc32d8df30bea189c040403b80662c5c01c8af10a92151c24f8acd00760e0c1b18b1d05ce0bd41af8b370e4a2cc414e8889147212a4592403b807600e40328af080772b3401c8af100a20bbc59b833f163a0dec019803915e2127c3928b31053a00ec0cb864515b500ee019803915e21c94598849f11122c94254803b1676059c3c887f71bca107c37e91890d6a2cb2028c33f0946127c832403380a200cc01c8af1046a0cfc130826f163a2cb403d82ef0dfa2cda03dcb09163a13a42758b1b06420c244d5405180662c5c552803915e215242a384eb09ba2a1c0938235067e08ec02882ed16360d7c03d8e650196250203dc49f094a05da028ca87163a00e457884eb09ba2b340e2819d0e1100ce01c8af10476127c252807b02ee2c5c01c8af100fe00e4578826b093e00e45788acd0a922a941738b1b0a8e0d7c17a8b37018e2c94028841f0d86052c0198b17150e049c06887790f9e0a0c065c3491641031e25489d901470d8c4f3407b962e2a9401c8af1032e028c566803301960b9c58d92770f1a1dec3ba824d150e049c063800700f5032e58b803900fe2bc2051c03915e22c5c179807f963a0e0c032c235135d00e601c817d159900e60518b1d00fe019455b803901962cb431c87ab1bb62a141328b0880cb01fc06780a3163a08b427384dd1b76019456d81b9053e00fc8b78fc080cb01fc0328b370072127c022901907b6032c59685c9162e18e43da82a310662c2453087b880cb01fc161806502762b6a165c0451ce90196161803901962cb42e48d570f661fd40328b2518262a42032c07f019e15242a284a1094a01141518b09044e01945c58f42858700e40658b2d0b92355c1618b2505962c24151c0cb165a17c403f80450f6a20cc3d58ddb019e08b424f8b1715b22adc15183c307b60b143528b28854716b42ef8a6305450b2e03f80a304ca2c72162c5c90be2185a161c0cf0072032c59685c91aae1ecc3fa87ab1bb601fc0518b1d045a2a441ed8265161217c456c8ab705863f0401f829e8587028c58e807f04ca032c116890715b505f603f80410595032e03f80a304e22c7203fcb17150e00c431c87ad0f8e2ca4096807f16661a74161407f950e2ca401886390f6a20cc3d9877700fe2cb42e486a507da185c5df85f1156e0ac4584407f950e2ca409680310c721ecc3bb849f0bf601fc3b08227002a2c2402c807d07b60fa46238b2480ff2a1c594812d006218e43d687c70f661ddc3fa807f019e08b424f84e709ba2cc415183a90d462c9416285d900961e3c1bd83c31f5e065c06e821b15b501fe5438b17006218e43da88330f6620643bb877d0f56376c2bd8a7d0a8a126424f853709ba2ca42c6812d00fe2cb40be83db07d22c942ec8c47077a012c20f8449154a1ad48f380cb0bd21804003824b161105f60518b1d025a00c431c87b30eee01f402c8267161101fe09680310b921a941f68bbf0c2e125403e807f092e17ac2f785ed0a1e103c0be84db1022116a2cbc5fb0ec109360dc8ada819f2c5c0518b1d067e26bc1bf8b20814709345848b170706028c2cb87ad0f8e033c15f4761894612842ea9050819f2c5c3b080cf156d1d860908269150d033e3008b170706089c25184a10582033c2ea85c10c5e2ccc34e8b28819f2c5c1c182c116621a5c3dc40a3962e0e0c59685c904621eb43e380a30ec22cc2051c0cf01462b6a067c49f007a00d459288891549028e1268b0917862a1c0328b17165a172411887b30efa089c250849f094a033c0228e75111200ac594841f154a028c09580ca819f09345848bc3150e019458b8b2d0b9208c43d9877d0706089c11684a1093e12945928b89154a0a7c322809300562e3405180ce971300fc5c48acd17be304e1f38b2897bf2c5c2e482310f661fd41268b09044e128c2508a7f15222ccc59b860520a52f0e193822d00e609f25dfc057024201f25c6c42716511ee61588b328f1f127c0258c4707b62ca4096807e8b3f01045b545978b2e127c3c7424d893e09343dc87ad0b3e1e3e2e985cd164a2cc444491b11549167e12687b90f5a165e6ab802d006200e45438acd05972e2456d424d96420c2c24f82cb1bc61eac2cf8f17049a2cb42cb8d57007a00c45929193150d167e24f800100b2355c3158a870ba62cb48c98b2485972c8418584e9064e13ac12283230a92151c25184a506ba0b9458d878f0692167c1654a63807e128425280b114c52e2624f84a5036605da535c48f092629aa534ca690916121c4ab4a6992a6124c5344b858a72118a22ec57509ce11742a84b7d87b6412a5b6c6f11bd92dae0a9817696af075c5ef4b138ab2141c8648f9e89a31b6c90b445189a2114254cc20301ed)))) (q (q (ReplayFast.packedGroup 6 0x289a017c9fd005e010c507825d1392028c04189e706ce0cac07d893708963b0c4d140fb8a0e2cb2041c0a30086283c12e89c9010602e44d18507064224dc10488eb11de15640f5857d0afe27cc23d851b0136393c5028ee302de03ec6c741eb907236f40f580e9136e037454e4321a0c640f205cc8eb11de06140ff8ae703f2153c1a080b909c6146c3a189f30cc60abc246918f107e21ac81989b70c823e4a051c9770146097461089c88147028c12e89c90086283c47588ef0ab20cb43758313126e2a642a990b5091a11ec4f98a05252a0c822a9c8eb11de185459b89f286271bac196855902fe124c85a8d5b0c1a01cc57f89b684bb028c189893720be0c4c49b825d13460744041855911d623bc4bb817b105e20e46de81e301d22a6c4db431381060c4c5aa8976862709744d18043141e020c2ac84930b0620e46de81d102f645440f18b61140909760c881670107010c5078a110e2a020c18989770aa627243768ed3112e226c6f5883510821cbc4f3825d126e07f41958e4713e63a044db425d8926097484e903d140a147c2638b3e8e5f020c189897724ca010c5078a110aa62724769889910260d1c3bf831312ee020c49b849324ce03a408a8a0525aa2cc22a9c04301060c4c4bb85531422279c5078ec3126e124c930455381060c4c93489768627020c5088043141e142418989370926357c41c883d1bd63b7438a8aa7140a104c08a8d8f1fb63a544f943138626142450887150086283c3dd89e706d62a7c397889b108224542a982ce953f198c334900914091eee9878082862728440218a0f068e27243bf8ed306c6226c4f388411abe24dc76988970fb220d40bf86ed065a288494c83130c1a27cc122809d1ddd020e0218a0f1422268c0e8808315b6132449b905f0f76279a264ca9f107240f426584c91d412b6e4d183770086283c4bb9143153e226c41c8adb1abe245450289371c7227ca041c9a314220d444e440438146020c62289a324d2010a622c0830ad2311a041c0430e26156447588ef068e272462289a30a0e1bac1a0808303871d1c7124083868207fc0c28a110efe424c041893708fa123c50289f32092146c9298d9d038601040b48b68810723ac4778082988b383c4e44b4b9c5a2842021cc45188e31144bb8b4b1346142447588ef261e456c41c883d1bd63b741998d7b1f3e28143318043049e364c7658f2705a64032021c977126e27cc03c8ee5049e3c9c306804304f52d2e5a58c47a0ee28425a5c1d106ee2d2a622c97711d619444e486eb068e28443bf92a0984305f44d14c1383fa38342a7875500bd2f7e885900d03f12f0e29d854b088903560c4824f20e203520c6c18d01f2448a5b0c0e91e5d2a2e0c881668aa711ec4f98e39140900be4fe802f13b2154c3c1c809139117b63a6906e8aa723ac477857b0a0e1bac3c189e706562d8449b844b1346075c0c281fb01d20454502847d231a20f441a87070c1a2f0c5078f210aa627cc5088849052217b454583b11ad92f0e3c189e70896268c0c281d703f626dc4678bc296c34a9422589a28f0723ac4778ac9134642c45088b99136d154e23e86ed06de389c87c866910722264918903c84bb124c3c1883910ca48cc84e89f30aa63df20edc1fd17890356516823523c606cc181404d849e2d846c9809905ba097402692068187035420b81db01f2030a5dfc34304762efa5e1c11501c22f0c39e900c9787195406f9004977f024c13946618cc247aa5dac46b01c12e663ba8c5f21fa195c327907e805f00bc40489d88ebf198c685875e88af11ec22b48ed84260e22474c64f05120a92017c977173227644e485090af600bc4f3915b107237ac574922714211d5e06a8ec48a8709ec2a18276805f05fc28488e911da279c4d1915b06520db483d88391d6a069c5a58dbd005e07340e7898f02ca015c3ab4b99939225dc5c6c5091713260c8ad4b3b8dd6425a382c83d106a14243824b3784064c3407b4b33840628c2598c66923392cb681e8e07266d2ca671484f71de502f638d80bc964b0814768853d0b2a13948884b219cae14ec76a40bd83ae15e477980bd1b052c76195920e96370dec561800c8c0f35841948606962f34ec8d68d4096130aa414f8a3723652bc66e78904885719a4386855f0c8e103c7518803110e10aa56dc37726352b3628c8201030a070255bc5631d1d0eb68db83ac954b23441b188d69523041489b4a878902463a53ed2710b01298e340913694c3142476d4a398dd642d24c0c6c70df11fd61cf87f492831e2c15a48bd873a0e7c23180e090330b5c6fa4811873a0e7c7e980e08fef1af42fd86c08feb0e7423280e08f171a04070878a85c30b8419247b9a01a102a3dac483074610ba3c7c11501c11df60258c468ef704b40908be88ef316947c647758d121bcc70f47618386060c5a847338dea064445e83228dfb068c44b46c3804245fa1a7cc5d069e0d2c62246b995ce14f406545ed830a38a49528e6115164b722e2c74f0b25020e104818522160cc4041459788c6119433180e91dd21cca26ecfbb1d561a9a254c20f0701068e3cb896302b6068a24cc6950d3a315a24bcb6b05f909e604e8278817b13a405e449586864b2222dc6930b890ea61d48125025a2e621d4cba30246302a1cbcc531752049c5f7433985b61b4a190c2031e8d) (ReplayFast.packedGroup 6 0x2c4e2b19072949f0a144678343149d2c165a98169068602643e98a0d1ec60514573c0e122492b6e3408f38959315b48104aa78a36459a54fd2fb240d2a762409022953305bc11f82fa952b03fc8928b8b047e42ba548c655228929f63c5839f211a0382538c54903f50c7e0c2831e86470ae415d82870b350c7e18f832305a609649744a4f81322834189407f8ac601fa374c6e91cad28ee11a8a891d620bea51ac1151fe1289e0eb8d88944304549654a0d844e08941394a05985e30cc34e8c2893270f24236880d1e6926263a28d8092c719f46c3494f8cae2c1224ac16f0929243637a8a9491df23bc88580e10f7123be3cf811509ee07e23f3c7e71c3d23ae3aa874090bf1d0439f84f72505208e77987e789ee3e5a3c1c68d01c238520f9c53d03e5017e02f854f1c191dfe329861f0d811d7e33e8a908a87093c19a8f771b26186c30f82d50b820a244a045278caa1aea286cb651f3d1326129894088c30b1c18882450a850e3610085190a6a3834970924b1d7215242308a9686771d5489f425d83de15420e1c68d164613cc70f417d8ada1bac196861508ee391c1e488751a0a203429340f18922229476e80a28173077c108800c8147143c03c8f50805f02e405180f113462b244ec81ff11d623bc01789fd0abe1c4c19d89c90dd605f450685070682070c508877f2126122424089371ce627ca0bec0a301e209744d140b9941e028c07889a31592276401789fd0abe1c4c19d89c90dd605f450680b90a0e121c508877f212505f605180f1134623ac477817c8677028c0789269134503c619d89c9071a284426480f121622832078c0f10fce028a1c6c38d20da03c2264c38d01e2028c1068a0d216241b4508433b81460cec1c480a301e20e3480b8a110ebe24dc01789fd041a28342448b130cc641d44db438d93b213244e4875f126e03c41c6850d06a22842286c90d01450e36831838c8993028c19d80f10f0628441bb850d07261d2c2644783a0ee03c23afd27301450e36051802f13fa08349288a0c81e3028c1a0838d139203c4508837907121436051820d09933dcc50640f181e223ac47780a30e3642a44678163010e415411a89b6871b03c43c1893701460e342868388871b3a14905875f141903c6051834113b207445078783126e03c44e484c9141a2d2c1c680a28993141c190438d841a0e32078c0a301e228442648a0d101708341c44783a32e028a382c6f1063d03c607880a28d7324fc1504651846a165e8dd91610541143610692c684bb1d2c35c42399bfe3ef442f417d86823702078c33b0312491a051c17d0e0a028a073c6e70916191c386855f1015028e4b189a301ce24dc50780a313b205f401789fd01e2145c840874914221c3419f825d140a0f3c4db828500863614814928705620a9411c919484bb122c20780ed1d123eda078c0e7126e283c05189d912ee27cc03c861516061e0a073c0a313b2268c0be820f01ce27cc6d5853d0a7614e4507802f13fa191c4118d890ca22812073c97702f600bc4fe8a0f090625dc286817d041e0e3c50886470c2a1b9c4a784dd140a198c0838f650572050c8b68419050a039a051c9a303a21c4c01789fd0abe25dc0be80a3126e47dc50280f1141e36bc42e8a1081e3268c49b825d03a21c4c01789fd0abe25dc8fb8a0502f605f407889f31cae0f3c799853908ca198c07481e30f5222742cb868d1421165e3898a3a81e303c412ec97702fa1d2412e40f193460744389802f13fa157c4bb91f7140a21748a48a110f762722051c9a312ee05ec0be802f13fa083c051874b1ce24a6c2ca85390a7613840789155142103c60e887130abe15c41bb86e71e9a165c44a8a0501e2103c72440a382fa083c4d181d1005e27f42af8571141e26248708dab0e9214e450883772026028c8f88a04931300bc4fe8a0f13e6120c4bb850d0c8e05f41078615162e1d245088e5123a125fe5fd8beb024a30124b1c08302f920c600792cc8e5f1a846404705840e28c2328c4710cba320a0bec977141a14240178a7d0ca220240be46518e0a27222cfc04716d515fe2a5854d06b50c4e11a883118e105f64ec89770afe2834863859f13921bac0be87470efe392c508417d82fa268c5078313166624da2cfc9b70666167a2bfca0d12ee276401789fd0abe15fc507906f1392214c7d58a108aff41bc4e4831302fa24dc59989a2805f28c42bf802f01071d2c84040438a9615346c4402f8afe083c49b820d083e00bc02189770106283c4e4832d229227cc786833f0e9228443868379160233ec0928cc88087202402189d88b3f478c6c98f770aa7167c1ca40438afe1cbc2bf80430aa648ec50745538afe081c2a98a11008623ac3288a0e8efb1b04221877d0891192e32588a4922b11dc8194043808626da395c6690e55097612e8a108f771bd478e4043808615fc397c5630a3208342c74043867e010c6a8857f883e00bc5064043808628420f5c3731fe6068c3d14043867e107c01781eb0afe0e24103872f067e010a397c97f06a22622021c85d144e010c1ba86fc8aff264c8638a4f065a288476990a106ea183430a88970daa29c419f823515fe258c04b8496814725dc4d180a302f6074477441eb9f3228440f582070aa725dc12ec85d134507ae34885ec81473dec5084083941a081c4d14043946a)) (q (ReplayFast.packedGroup 6 0x40344c64ab3830a138c2798495201a2acc9744a9b8fa623ba49ac6630675181630286be9107045449a418d9536478c0c68ac683430fd444181a09d9f3b3c2a590a49ddb27a400689a49dd7077c87d4ee9a48600ba59bc513166d29ae33f82a30e8e19fc8aa8e1705da14ec5354b118dea093c5888f269c7b03a442f419b892201e441a8edd0f2e066a161c2c3033a38f40e3419b83362a0276fc68d022a3f9276dc99d13a63fcc4e14e8598fe10a464849939326200a6ffc87b005d13fe27f8e848d6f1dcc90486b689b30f246ff90411026136444c8f4a9daf06cc94843f1a2c62fc20cfcab512aa0e840ad819f07e1299e2b881810dd6299c7f94ead83a22742295c3c90a1615c40c086eb0a563e1a6eec50b01da37721e2c11d02563092055c3c50155067e756819e9a6306447da46fb879211e42b6850f02f603b47e78d311f0e1bec2954ed180f212445ee4e7d9cfa27aa74acfc51f213a4e0338d8c9d0315747404c0380c602825edc68b2281018e03180671b51192e30a84770c950fe640489aa87b3430c1fc83d89497142c749466d8d1a3c9423140ad98062f6c0938ce2815702b40558a4a815b19b40564a2386ee0de44df47b9a2161ee2056c0ad1445102e0818e95162e03642054ecba4163a5c3318f549d8b05cc8134eb98dd63be271ac37b1c693ac633489749d57259c1a8896c9d470dc41b789969d3f0af44944e95820604fa746c47f21b93a2643486ac882f105c06b8b129d0b156c77a4c55974631441f58c549d03157c4fe4b91824a04ac5c84be782522f9a304d0910c12263a71ac0b912cd37be36a86db25ce24da5dac48513f12bbe234846709c214e42c747c3801a2652315c03107da1f0c3154a6b89c6052a45cc5c712c901be03788b894d309d413985fb23d119ae0c5927a8c5318a4335407189ee01c24afc13d220925661d78a6e9117018c44549538a7a406a42cc4371bdd0f062de839f0f060f0242ac49114d1213e27192ba909b25f403c89f8837706ec0d784f88e4315e496d46cd9e9e07ea2e6c6cd0e410d561aa86d105c9034671a827c819b3ce42708d808007033400180d083e708040f943c1873a2ed210cc3db078100062e6821910aa21646ed8dc515de00046fd430d8372086a162c031061a18aa125c5c90be20b14426884f1bb61eb412580011aad109e21388ad891229aa2e3c8ad12bd01f6003807c8193029408f80c88b3b16743d5821c884f254c243895881930f9c21385c70191254e4af848d12a539fe2ef8fd69ccb39944bb485f8cfe217a73eced713d92cd673e8b3513be0dbc4df4e7d93a227b41ba89c083e706140f94e7389062572733c53909c21632732d2d312f9395650183a313f1394642e89789c9f2cf44e8837713d9392636d89e69c8341344dd4e3f83a247d271cd11b088e110c2a28fac94a31b6c5284e35807e3e8a713c37921fd02de24f80b69baf1d2c6c0479b8eba13643cd4dc19b46375a215c4710855229697288968e57185428584910dce1cac45283c91b823b7409083f29c4b062c0e98e369c2b08d413b4bdf8dd60cac3834a3b85a228ea54fc33d0a2a2a7c73f404d867a0132587c24504e90c7e0c28fb509c6125419b8c1f17be0c7c5874bdf82d20b4c7964b0fa05e4ba218fc337030a05bc0b4831f17be403497484f303662c3a549c1d7201d1ef61a183028cd717d412587bd0cd502360468a929c2708d44834e11836609f2622c7190a764cbc28a81731889381e248815e852b1a140ea8295223d115e33484569c030cac07d4ded983e1e3a6e0c6151bd9261e19589868f1f492c3c78dc09b671bac1958db29bf3080448e4df5840a2ca26f9c4911edd07ce0f980ca97bf06145ef4ded8cd21aac432880d1bd63e724c6c98d25d137968f089cc9bc720244e64dd7a1560d72473c1fd11cd30d62378c349ba70de477849478a9a251a568c8bd15a129f61ce8a7c9b77083499c462b806218aa032c5dd00c936ae2eb80649b3b083c91d4d8f8b9246a24f3c02f13cd2fae28a8bea9b172834959419b8a16066a0aec36302b9221628788848a6f14dc9494433941a10ca6c4c4a7203d360e1a190a882c71cf40b14255866a09526bbc56f23712a062488a809adb0cfc7f44d5b89e238fa4a3c545128d0bfe28782fe9aa711b481f45eb84524ad222dc5eb08b534c623c8fca9993427c95781212611323e2b0851105520a8405a91ee98fb06141a18e7c8def142c37f40b7816e47ba16bc07908f20022126d0fd050a0b5c54a82b88393075c2b085110ae6127c16881910e7a072438e8b6e8393072437b824c85231dd45b085c109ee0a440e282eb06ad31c63778e1098bb3d3c59f43b98dbe0ee262bc20b0701311e0678624916f05d445b4b838dea1e7a531c11514c52ade2b0849f08262adc88981d90eae2e0c2fc4c4586121702619c5750dee3baa617c33d157d2fee2078bfa94fb16ac2de8a7c985319fc081885e9843388c3a142ed85da399a457c755115d242648481c99b4607242e0490386da240a12dc25b1fdd2fee2368f7097d705c445b4b6595ae2d863c18e1e8c0f0dbc3034b53822a420c7af4b4b8922390259fc1d70b32403a20acda308292c8e2378b2322052cde1db84c0966307f48a74b2d893e28dc6eb4b239ff6160a441c3a111052c5e113822905651fee27f846d0ff5) (q (ReplayFast.packedGroup 6 0xcfc22d8aff012e0a1487e8b6b0d71116e19f839521fa167c87643879b9a110c14e87d486b7022c87943239b4617e4015835b05c63702148c5011765066619f880b01a904c611a833f06060bf47528f950ec22daa06ac1311e6e066406a88f30a8503560cc8131067e035453e88ec81ab06642ac85071f3203548b54199852208d419f86cf070e066450a89db139625e487783751da605fc19690a7112e1b543ec8e5f05f906661c386cf052204c419f84fd08b60cfc27e870d0ab23cdc11a90ef0a0e3dcc8b58839107620f437b8deb175e20d44298f9f12d6198c0cc8323005d116e22d88b6870f1b3c1488387116e3d0c14886cf070e156433788b71e6a3812337c6cf05220cfc1c481ff0cdd13f64e784fd12f91b3e0988f37067e420487e8a3f18be0b6412986b1117a3fba337cf551351116e79a8f7285233eac098c8b508b62a2c22d8291067e28c411a81ff0262272c49c8a1312f21bac196914902fe27d42b486d5161a3a1c039815b15fe09cc17d860d048a0b1c4a14569846a0cfc181815b21b200bc0ba87608263116c51881ff046a0a4419f85590ad23d7c41d883d108a2ebc41a8edd0f0e1bdc3898131119623344e6896b09261b3c36a8a810e4e270c3208647054246ec4e28287018a037c7a7866f13191b3e4e68493146207fc4b58235067e0c0c17e917d02b61b3c51e879f005e271c0ba80a30ec2270a098c33f0522116c51881ff0ad23d7c09887a18a1e2cea337cd7301d20aac82c812e82630cfc7af86f70e2620fc43588450f0e20f441a883b175e156411a897b0926141c375813116a2056c51e802f02ea19bc36a917d0ec216a42d886251ad919be73786ff0e4e1a843374761846a0cfc8be84bb222e1942098c2351ae604c43a686d51f061bfa3a6c30302a60bf237bc83d106a26fc4b685070dd61fca2b4c92b124a13f62878b3b2489116e22d833f0e9a13f4109839289fb116c3a6906f032e116c3a68291067e22dc1c9856909fa3d0a22dc45b042628c222dc291067e2d5411a845b09fa272c4d28a1313b63fcc37587a10f46366441a86f716a2056c0b98ee88def060c0b492151b3e1b544fa86150ded13f611a833f0ab213f44d38997248a1bac41c8dbd15e913f627e89cd1c1e277227ec559046a0cfc249918d107220f46de8edd0ec2141c11a818302d213f490a8d9f09aa380c76d4af589fa1d865a8815b02e63d8a27ec18302d248546cf86d5038e3b6a22dc45b124d0a468408285052221243a64291a1021d3419f838904261cf47a5829111e613f2148c33f0712084c148929f1eb200ba27ed0ed05222e646aa929e88b724e44958e0f12590f7e0b98760833314248ad88391bd63e7c373883d106a20ec5d78d990ab21c342b7849b0db613f457a8a5f069a1c9c37f81990842136c1ef845a8dfb1bf477045698ad207fc4924d51867e35427a3c92d1e8e24f27b1d317005d3d7e8c6915b092614244bd4f55939e383c4ef4569925a249c49c856912793d4638d85f906b93d2e38d8f2097671b9c36d8bb31e993d262ab90b699ef1d2c8b84cc1998233da7a3c92510ba249a7a1c9a513960d4450a48b793be276c4df90b1133108fe11f80110a22158445b8af69e6f008c00a82250452415c071865505410d561aa83009e6b0ddc1ba89969e634b4c4ef4a95820e038454a490b8a02242a295c0ed0a553cbe5018647142d140e28184ae863b1b9c38686db063a297a790c025003200440108f20848703fc8928b8b048642ba792c55f0e4d2bde8f78b08816702cc596443385de1b2c21943418eea1c6c1a081731e16233c28a8f251086400427b81871c3e1a340708d8b1fea058c29e8af7188d3c9638d8093010e058c2d5839d0b7a0e7c0708f198f06118a148c34102e63c2c28a849f21fa0e2c90e927305b212fc55583090e9a297417782910eea245c4a791051e313c8e39e838b0712010c14290fd0426429416c80e112260932790c73d21a93c7639e871b078220640b14f19853e0aa414686589e2f14240bd91e5105d2b5e36e8ad68783038408383c0931715ec9634789846a094474c83028587123430a87890a0e0b0a164c2a9054a0904164458193161602789cb550bd921e6181887905410f062d583c09dfb0a141894b45873e2d1407040d5907a20d406a4eb78a2a210c24a91729c1321243aa910c915f22bc4914705830a0cdc168870520c902360eb818503fa382493c8099011933860ad8d9e998b34641a58cc4908f08ac75b46938d26338237cc84713021be436782fc908f16c43bc917c8daf2eac62d812717e117b62bd85ec8ccf08d418046659f3e3f6433386650db21b5c4234a7d94fa307c2a1470585aa1c12489c6b112261e2a516cf9f0cc6364c5168f2705a6043c0848ef31d324732191c3230daa1c9c37f86410c1a46ec8f680d0864708d417e830302a605d477983229843094c1568c20826308d40748131026603140398281055609ca77dc6d5208d2c469058b109daf145476b4ef98fea44ea77ac7f522793ae61968eb890ab046442a4e7f932247ea609c43f1cfd29f62df8a7c81ab0cf406a47618f5e1d8229bc4a10a6d0e361c68c129b13107c6c44b238aae2c8a051c491014502e61bd80b89de70454070900c930b1c7c4c2466f8d561aa4306864104fa19bc1544ef1830a367c0b4816f131b) (ReplayFast.packedGroup 6 0x6fc0f489af137a088c4b4885d135a231c4618254844705cc56a41bf83d226bc2888223041a20541ed888f037d088e11185110ac226ac4b48e9d1379088e0f48223135d07a60ef81190ac20dec00681e923f2230c10889bd118e0c4c4d5832b097e2b5c52087750dbe26ec2e08e9f130a072c3e84313801a077c1bd925e83d347e40f4818107f107a67ea889d0fde07a484883f883d33f5444d87a706e207a407680e9112e1e5c189800d03be04642b082bd0242049408e89bb1c6a26d48058173154e1d9c76b8b9686270dc40bd8de71121064e0c981a084f30a844d7425ba4d633cc6a586a51a85090e0d18cdd19ce1a5467441a383461a7c34c8cee83471a4c66f41a195461a743518d4683271a6c3528d3c816716bc619841c812f145404b4043808600bc059837b24d219147cc40b3808600bc1bd80b30c8a28c2059c02f132a02cc5aa89bc8167156401788572609010e19980b3005e41dc02188c3118e26f428386e7248a20e441e8deb106a28b2021c0b30ab200bc83b804282cf1c3461a40b3816606440b385ec816700bc78980b30666262c4dd88c3132a25a40c68507248a05ec41e8edd0f2e059c1278b110d1a064c2728689136a09e436f8db908f626c403986150341064e3c18b1082e334e43928d3481673c4c2bd82131f31010e40489ad0086265204bc1712419010e42b89bc805f02cc1ef802f032641dc50a8097261e269402189db063639420c9c09716660f7c05989a51396025c017833f159e28541bc8fff112e20d43ec8235032649cc4bc419383262bca059c097166600bc19f80b3248a20e46f581a31f3e198c60f88bd0a85068e017907711f223dc2a140b38486156419f831b07e6141c05986e70626392c0d183c11331090e19f802f07be0c6c7914043867e307c017809721020e2402190fd214a0b7416f80e104b61e2c3588243220e23fc514425ba1fa0b7c830825b25a10fce7d5802e816725f44d489cf13be02cc1e0cf35139e0dcc4d4402f812e0cfc7cd802e8717277424389d48347068c5118a2b0865068e4e789df06e6068a189c96d12ce215c4be42c3820e2b9a017c097067e0e2c01788b48347277c4be92bd135100be6a8802e831b1c5c5b7402f812e00bc47988f1031a0c6c0178979134a0cfc4e581a303d6276a0d1c8f111e6025c19f871b10323bf2059c50703461e8c41e92371e2900be04b833f005e307c1e0818c805f1564283831b012e0cfc2138a31248a20e441e8dbd1dba1e5c22d896b139a232c4cb88cd137e43c40e881e301d208d427e89c3091a1854017831300e604f40598f171dca0fcc14f82750586271c1e382ad17090c4e11a8d71062609ca059c235012e0cfc09e8269237629a415d402f891a491441e802f01664c5c0ce8f6e89fb08d4922883d106a141c04b833f013a2bfc139860d0c3a188471184fd06261b5436e86ff0f062ac2189c2350f121d34143831289fb00bc7ac8ffc88b7491441c8dbd0a0e2cec37b8ff312cd10ce4b58997257a26fa213c71b10321cf404b833f050a0f0418943df812e083c518438b841e0e2218dd273012d055e0ab842712ae39cc4b2425785a60c6a11fd157225a0aa20ccc5211c4d064e75c860d161d055e456885514e6121453c4131849e250206ad2171df63d4a059c33f16563bfc0ad8073072a2bfa04bc0d5016621ec11a80d5012e02cc3a5823f00220ee43a582350ac2144424f8573067e0e2410680d102623e8c62391d704ae064c0508b8e826312ec1d782f106363a4420182690801034624f8303226635c47d180a10326475a059c0d5012e08d419f8d93071220dc902820d0aa5025e06a80b310f603540598097040e0e0204bc0d5012e02cc0cc85730a220cfc11a81310e9608fc00883b902ae1d2424f83df071603421efc235067e35b48eb81ad1ae10e2e1ef830707150f7e18389be8717273c42e899683331d2c11f833f046a04c455a917d0ec216c45378d6c82af127c11a833f05f62d44899815523ae35b2098c511041a0f7a068c96b1d5625f2059c33f0716035419f80b3040e0e22059c157012e0354059917924ea45dc867815b1462162c2c4833f046a1d2437c874b005e157424d857302621b548bd91a301a243c428187bf0f96206c0398deb15fe35c46d58ef70aa210340ca871316ba26844d38fb71351065619689be81a325f406887cc8263035404b80b302ae45dc867815b1462162c19f82350e921be43a5802f0ae60bf43a6813122fa3fe44108aff0b5213e48dd91d7078e190422d81950e261fc20cac0d50e96025c4df832d0ad1055e06a8097016615cc19f82350e921be4518858b032a16243a5802f05f60c0c5a880af1ff21b548bd84330036004c0ab8155239213e403980a10aa20f1c1e7840d0aba126c7a3819908b613f4389859f1342269c4d4847f1681167e2b88e3f0f8913f64df832d1e61116e24d896712da25ac2808a668333034458689cf132e21744df40d192ce25b41b9896a81671d2c10685190fa6223c11a833f0ca2445c8ba917c8023158428880b300222bda04bc0d50332020c11a833f012e03442888561047e35b462385fd0c02300c13940d1846a0cfc22d8aff128a03447ca893f2375116e11a83951f1e1d3441090ec812f08d428b8097047e02cc25d83af163102ce2b08573191e02cc5844097846a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40443a840cd946226ba05ec0bb125203344d781bf137a1c3405e801d0dce066c40a819f0e9626ec52d8f79136621d45938deb1fb9067e0668929017a066c40a81bf137a1b9c00e819f135e0e8c48f8327072506fe05d8daf137603344d78749125202f400e819b102a296c0cfd0e51365066e14989ae819b02ec066899503364a044de419ba3f21c34066899501762884531919912d226ec4d58e9f0c0d03360ef80cd033626ec74f819f137a1f0c00e85010db606fc1b6836913560c4c4d641bf83be0dec6d983631356497c4d6419f819a066c1bd87290e9d066e3a289bd06e200749698363065607a2066c9290176066c34080cd1e6621ec4d989b1136e12141d186b71a4d066e49489bb1d3e3394245849113663c344d840bb925226d405d819b135e067c4ca81cd03fe26f405c820d1e1a26c46ee81be841b07fc4de819b135e24a40cf8995136a02ec4d984731f9226b452089bb0cba390474f8cde83ff24a40cf8995136a03b43868b0113561b9c4259304839b066c4d78929033e26544da80ed06c626b40e689bd0e1a2c041fc41cd833626bc05d8363135a067c4ca801d0db614043a28313137626ac74f836d1b6506fe5aa89aa833f02ec0cf89bd037e08044b4819b135e0d8c4d6801d065e4b4c1b783f8833f02ec0df820112d2066c4d789b51252231c46180bd003a1b6c0e689b10a2e07fc4dd847f041a16240cf8255051e0c1c8fc871b10922d5c48b881900a636d47d99146860f066c4d789bb1d3e26d4494847f19c50a3e0cd89af13763a7c4da892908fe02ec00e86db017a3dac67142558a9214dc032c06516fd067e1068589033d0836786865d1c8235020ffc74516410736197801d0db601e43cd8b0d06c626ec4d58643135906fe0cd89af017626d40e681bf0e9e3e848fc41bf902a26bc3a289bd003a06fc4d9888f09ca38a48fc41cd936a02ec40a819b135e43a48b889bd136e43944d981bf8dce1b6c1b184111efe26b20cdc0bb136a24a40cd8ae5040e26f440a870d037e1cac4dd41bf840e43d20cdc0bb136a24a40cd838f102a0f244ca89bd0e1a007428586fb0e56126c4b489bb20721d2c1c889aa833724a41bd80bb041a02f432240bb936a24a44dc847d017626bc02189ab033626546858b7b231a0dcc01d8839107620f44d68fe7175e20d483685070dd626ec2ac8e6f0db628c44db83410425066e05d89af146201de4d781ff00ed03c60ff8644817726d449489b908fa0dec05d899501e226f48c688390fae20346f5819b1ac21bb4769836f0a5a1c2c4d681d7124603a422a84d7065638aa0cdc929137226d423e918d107237ac07889bd07f22b744d640f1925226d44dc80bb132a066c07889aa8337066c49489b5137202ec4ca81cd037e47e20e6c9290cfe38044dd419b925226d44dc80bb132a0dec0cd89ab06ce26b44918e83037f1c6c1bd88c71186387c40e821b10322aca0cdc9b5125226e405d899501e335f48fc40bb9a1643045bd8663137a0db41b489ab241626b203bc64500eb15e424f89b91252231c4618075135e086c0c2807701761b7c36e8363135a075c1688e7b121102ee19b81730a2a477c70e8303158a373a03bc9b9125201d410d9245107237ac0c289af1186231c4d58ae906c626f44d688490e36248c40c80bb1d6d01d628381ff008601d44b489ab1366260c6ae407583fe010c4b489ab22be0c1c4d84053851e317200ec9b7017a00741c08205125100764db80bd003a1f0c029401d932a26dc05e801d00a726bc2548928803b26dc05e8929041625a44db80d1137a0d8c4d6817b118a23042888561003a26c40cd8a8d0492492403b807513564b943d18d69039e07347c2401d81e21b7c36a8363135a03444de8ad7017a24a4461856100a647cc0df815b2266197438d801c84471dbc44091eb07f106fe197919f0dc62d82078c363135a03444de8ad70e36143c05e89291186158455a895502b6013c5468799100203c40cd89b1076a47cc32e801d8f062d8478e81c3128e18fc00e419b8ede22043cb87eb0f261f5c6de80d1137a0d8c4d6850f017a49244d5836d1b3642445ef898f234e3ae2078cab507421c6c46380bd1252230c2888ab7097626244da89b113760f2423b8e8a81a33f547d388970daa1e5c9808954817b06fc4ca80bd040215840c28a471556230c3dc40bd8a22158405e80d1135e25a44d880f1033e066c4de41e987f226b20cfc9af136647cc4dd865d1c820af42458cde81e303444d780bd01e225a44d881190a2215842b9849f075e0c1c25d9133135638e40c885dd1e0a231c4618363135a075c5ea40f181a202f440a81190421034605e8815037e081c4ca40bd837e034405e8ae5132902f64b489af0a22158419780bd0c2a124415e879b1c0e1c9474440bd8a2226bc197807901a2142c0df80bd143e26246d78a1b143a067c36a8b0d1cfe286205ec9bb0a2215843a28989017a47e2068c9bd037e26540688969137614442b080f1135e066e1b189ad07f204364528ae881e3081c67b40d192d2185434881bf0232158403c81e903362c0c44b89bd0dce03c47dd875d0cc60c9c19789af040e287447e88fb14323c9c6c9810d0226034493141e98d2245c4518874e837f07a44d781bf04461d2483740d18a2215842b986df05e20bbc5298e77106e461c44980d08447) (ReplayFast.packedGroup 6 0xcce0088a928643004433942ed80220bb218dc01111cd0c4e0088b6c860f00447f742f98022362a175c0111e9d0a9e00885ea854b00446ad41638022058a150c01124c50a560088cce852700445c5428f802221ca12ec0110bf103de00880f684af0044341425580223a62111c0111d35087e0088bd484270044730420f8022388a106c0111b4508260088860840700446d241ff80221702015c011005507a67a687dd1d71076e2ae8eba839b25ec4e6832d25a5070e0088f50837f176400f419f850a0072078c2ab027d039607880e5033e11cc23e8a78833f22e4078c96101e211ec23f895c81e325844ad849314e9039653d85c7091229da070c19b11ad033687e801c805f08a4115835706d62342014d05700390096150801c803f14ec88d4017802208a48474011902216ac2d98011168a189401485b90cb223d447286471b7e2382008c01f00224c4c4798017093a0d8c02888d3003a478446640178336236a008c029003e0e6c00b8a53156a0be4008801c802f16ac01485b90cb2066c3aa802903360e6c00b802501c6086c4728e8517e100a600f85652662066c0708575073e12841ce80290a223ce46c688111b02223c10f874f04221cdc12e4029805200bc479801f266222cc28780e1073a3e94331915b107237ac7cf868d11f100be00f856501c20e6c6bf4029803e0e6c1cf85650889007e408801f0b5616e432c80f1005d007e0668aaf1022007c07291d8803f033455785ab01c217cc47080cd155e204447280170052009400f891911ea48845b4402f819a18f407080170b7200a42df839d0b56158c5578d8d0cb600bc779874f0b8a1d646c040e58b5616e432c80cd01c20e6c00b839f004a2ab44a58d850be622f415780bb04de0392066c811033616ac3aa88f30b7a1b8400b80290b7e246406688f51146124c6a2419b805e0072078c0e10b7a16fc1ce85ab0f063ce2066c2c30fe9030e3868a24817b0f9c5e540bb854a0072040c0ab189d01de153801c80eb0cd412b40518a0e1984922403b8db6429a00ec01d007626bc028899506d20db40f4405180ea00ec4d7801d00ee26ac1b389ad1ab201444b48103065226e4284817f06de26f40eb871b20ce19fc4dd80bd059e20f43cb81a700e620d434789b51f2e13d4272866302fa2f7c4d8860d081101de03a8d9500ea00ec4d7801d135a0dac4de810301020a54942403b80ea03c40288969003a01d40ef8077135600ec28780bb171226e205dc20f071d01de03a80431372083c7cc4051803a01d40288077135e3b0c82f803a80ef01444de801d00ea0dbc1b8836b135626540ed89ac80a3007403b899500a226bc1b68369135617dc4d64051a4e601d200ec0cd017626ec02880c31372205400e861514b6142c5d989b3137a1d2487240c3818625a402880cd0689030e0288043135601d406180f196662652061d14320f6030a066c05100ea083c1048203137225a40218995228641ec4d580c390fe1f6c5768af31d7201cc30682451ddd02ee02880bb1372030c7b989bc8187030c028874707260cfc02840c380a202ec4dc807506f6231c1048f730c8a29ac4de40bb80ea083c87a405180ea26bc02889b9003a02ec06189bd25a60cbc4b4820b1609030e03a84c30e8a25a41b189ad1bea03c44ca40bb80a226e400e849b019a26d42b689af00ea26ec0cd91a112d20cbc96989bd01760f2430a8d0513560d8c92489ac817701444dc801d135e01d40cd91a112d20cbc96989bd0ac6157425386db0a0202ec46188151362081428b899506c605ec4d6871b04460924061807319f6345c40c82eb1ed6451c2bf88630885066e05d865d1c823452066c051137201d458a8995135e0074976896924ba0d8c4de81c3135902ee4d78051137203344d680bb132a01d400e92ed12d249744de819b038626d20cdc9af00a226e406689ad0176265403a92ed12d205ec00e8501065e1b6c07889bb0446069c039925d137a1c6c734815b0aba231c461847708e226c44d98517018620648a3860d16be0e8420183d312221d5c75940f1803a497452089bc8177356403a4051819a26b42bd89af00ea3dcc4de8051132a112c77585f71355014603a92a51afa25a402880bb1d4e4912066c363135d02f603a847b090e12344da89b31c8626c205dcd7d16ae26ac163817f24a901de7618075817a26e405d80cd00ee26ac02189af042e01d44db8555170646644de8f5b135901de07889b7125202f44dc8077132a42c44de80cd0426085c28388c714d626ec1908341135903c605e89b900ee265485889bd019a084c10b86eb0176359441c883b107a36f46cc88351fe626b48369239137613dc7bc924319c226c203bc0cd017a01d403b837b01e101de06680bd137201d44db855500ee26f442989ad0176288410d4077817a033405d807706f618dc10d40cd819a066c4de80bb033e3b7c4ca419f833626f406680bb033e45344d6419f819a24a405e89b915d6067c4d5819b137a141c05d83211fe6299c4dd8dbd078e20e47198f1f1365067e0cd89bd019a1eec05d419b817a26e4494819b132a42c44d58043135e365c4b4909b1362123c93081e883371b9c05e89b90a0e066c4d58043178a26bc4d6836b1c95066e06680bb022a44644d6837518e5033606680bd06f602ec3a8819b001a265440e91f88337)) (q (ReplayFast.packedGroup 6 0x1e2450183710b82074408f89d48f131e241b1819f13a51e263c4893d1422121428583a31e5613423c4c363033e07844ec4761845209542e546f788b61a0403f877b0e962bbc233840d0a7211a41e384e11fe22d0c6d789e313da2784531899b03c2279c76b896f1d3a3c9c4e041e18a161b9c386856f0abe126c268881b1bd620a441281e11e991706373870d0ae23d346ba8f751129116e340807f0ef61d2c5778467083211a41eb8ff1168636bc22d81410416081437b87610b82259a3b0c2290ee625cc4b8897d1faa22546cc84d10ec225da3b9c3630ee6067c4ef477386c60cbc068837125a6067c4ec476184aa1d9a37bc9ed133625bc42e819f13a1116e340807f0ef61d2c57784670832153423483d709ea08a422d811a8cf34b4c5014657a5a627e222dc4f509c20d0c24a845b2001047e5318211119e125401540818102002408f8761173517ce0408009023e2e7208dc1fb0421020608d86f680ff0a2411a81150556041c340822900fe1dfc1ea861b0cf2182c29c84e30f72163a03fc19f022a1e2411a82ab020e044c34085a900fe066c6d780ab0d22195c1c087bf010231b461e8c370f861dcc90082770be631bc979824b07ce31aa3b9c62304e21dcc5d28c6b025a0fa449847c384e609d47fe86231f291efe1a18bbf15c609d435a85968caf066c10884590cae2a9c1a18bbf036647147fe407f8b52066c25d8b271ed201fc10887bb8dba4b9a3dcc19b120e08423c4c22906890b8614782e08eff0c1c0ff861f0d751d1e3a389a2886710cc4f3477b88d2399c233476f816201ac015476984ba0d7a3b0c77b17211d5e4d48ea31335014e2fd80528e8f1b6c2808747132e47ac1b18875133237ac5748a4113510b46168801c8e930cbc1b189990ec21d244d1875725a51d864d28f730eaf202475145c186f626a40cb821504220cbc2e089a30e9314442b0810d132e1d1e1b1880913311cae2368d268b831574485831d06c6198c32085c113311c863908e9501411c860308e928df71bec34e86a31a9d1bee6a086971a851be60d9821a82cf083c3a1412393da278c4f4816713c9047e092811f1729046e091811a8def2fa40968be68dd3314c5f7811d181911ee243847b13f51b3e33f82b88c73093c15b4625a1c21892018c0310c71046e3bd8be902362fda366c76913d11ae61b189d68d6f1adc503847713e91ade246847b13e1090e3569183059d068650a8669140d064e12181930d42068226bc9c113da25bc85389d08953182c0ff443383b627b2142c8970fb212a20e6c19b13d607342bd8a1708660dbc14289cc886707347b98a16850b0dac1b889dd134e19dc0c88f970556290c6b741cd942e284c0e685610a22127c2b9874f050a032c4d384bf02e61b7c25e8343046a371c1638433065627340c491ff23ae15d2219c3631236378c4ee42858ac214444bd810d09ae27320e6ca13039a0a1200ec433003908fe11f801c86470c8c00e4387870e0072349cf370039107620e801c8b2f165c00e468390f20072339cf210039199e333801c8cdf46ec00e466194fa007232ec9130039196e915801c87e70fcc00e4417882e007232bce130039195670a801c8ca72a6400e465194760072327d21500391936876801c8c8b323c00e424d849a0072293c52700390a06140801c87130e2400e463f944e00721bac375003918f6548801c8c6f2a5400e45fd962600721a2c345003917e63bf801c8bef4b1400e45ed91d200721a0c341003917ae58c801c872b0e5400e445988b20072183c3070039171e946801c8b834b4400e45bf9d9200722ded06100390f8e1f1801c8b7342bc00e45b3a43a00722d5cc5f0039167e887801c8aff478c00e45759eee00722b4cb8f00390a4e149801c8aa7297400e454395120072296c64f00390a7614e801c846f08dc00e4297852e007214dc29b0039037e06f801c85330a6400e428985120072146c28d00390a1e143801c81af035c00e4235846a0072290c64d003912ee32a801c85530aa400e449d8cae00721a8c65300390906120801c853f0a7c00e40d381a6007206cc0d900390a2e145801c839b283c50b835106c6277440489cd06de07321a8c5190e9e3602142ca0f1426285c14284a1134e0d4424e897a86a300741b1832f13ba4b4c1b78de4850b066c3a78e81142e1c3450984bb0942280426b89cd06a238b472d8b0113ba14bc40180e901da282400e86e9050a08d44fb84851d91140e0c88f0489fb2c2400e44d7803a47844a440dd81ba0072164c2c9003912ee0cd8a130e9e24ec50b84bb09ae082c4bd44d789762b8c4bd44bb8dce12ec87090e509ae27ac1978a01148a27da26bd171141d12ee10284bb141e27ac06889a6897727ac92e89a689530dbc88444a1833627aa24ec5a1129111f6954802a88b705a401544558e8a0c82179c2f305ea130206dc0db01ed10ce11a833505f5014e31d81fe80230044029432380220c8a164c0110591109e0088f40883b0044927410b8022042a20ac0111d6d0236008808c8817004477843f9802230821f9c01108150f7e00887b8873f00448b4439d80221c821cdc0110d990136008804c863f004418f439380221052126c0110499072600881c887230044974438f80222cfa1c4c011129d0dd60088a4e868b00442a1434180222e6219fc011201d) (q (ReplayFast.packedGroup 6 0x319c48d8e2d1ba62c0416381cb048a03a410f416b81a205ac1b5836f02eb25b4404896a82d702841c080d10002047c1bd82111162157c28885610e1219143208a370d621ad489c86d506c625546d0896d02ea05b41ad802b0516042415c40d1814203440e482070e7a05aa103c37b154a0d12068c0a10e5203420e4c0a10a221584394820703920346068851c843f0d7c15b871d0cb9081e39485368393072439e80cd033e0b6432e82b88393028499685110ac2000408491ef0c990696495892d02d7072474b810f02121b7c15041318e5202e40ad82d102d502860d281310e520d8c40480a0834b04c4103897713921b9c6338f4d0e1a143c0bf81e9112e2d3412288350f2e1f64306925b061e1b54163866702b606940398654840f04c40f0cc6725a504c608f836b06de04c44b589c9137e0cbc2af86e70db6247c18e837f084a19042a98ce2826300bc1a2411f8e5200040f089fd1d02047c4b9832f0cf20d8c1b78130823f14043948519023e08044cf83711faa19e444a8363064e0cac6cc89d50ca2271208fc0b902b600343d7899f138a06141b7811e83c30784000820712e64b9c1a19034840f000447181e10a22158424f857301a204341b1899f138a2754936850303ae3a5c084821f23de28dc1da8ab50bca196a0f0c381000227bc28585110ac2078476b8201133e3f5444b883502e64b9c90386d523d627120f0c0010a2215844b9810d06c604c630989c481d71a043bd40b98f9a0df485c4083875630ea000c1e101d602e4041819700021d84386892f1bae1d2409886db124e3d1c5eb82331255078605c80eb03c2020c0bd86e70ac639c4750863d13a107862b18e71017207844f3932d133507862b18e7101720784936899a83c3129c2e340eb81721d842b180eb00021d8449e40eb9ce227b205cc761000203ac20b8083032e158c450893d01720cbc0f082eb040e4b4c49b851106c604343ac420791420dac1b7892d12560ccc16e80cc81d708d41f1408381d6020c13c820706c618f44b64207840e09e620b80eb010600043b091a11bf2249c49e83711faa225444b8d99106a0d8c4968def119e09e449b85010aba4b4c8f583270ca224aa13cc8a117d600ac0c38414840f000449240eb8002158c6ce8dbb1249020e000896f234224ba000c001111e13940418e2901d6000444784e5010604c455284bb03ea442c4a9810f083905ae1b180a081d7000459c8082814327644ef896d065e4b4a000c279010604c46fc8387000235ec0cf80a1040e05ac00440a186c6274c4eb82d712d9000626480831bf209e40f081190142006c1c38693097600042b18345033e149c2a6844301d616a41dc85e305ca45dc18040eb80021d8404181311bf209e40f081190d260e1c29384bb0ac61534221819f068a03ac1e185110a6e2cd426b816b0e4a345229bc363137e25b408689de8a4f105c1cd44c9810604641c38693082e12ec0f08001052e254c1cd43878232020c349841703c2000417591290411078625d81e084f3105c25d80010a2e020c08c862306b61a4c0f082599ae600aa000c4bb000209648f640018106046425d869303de07c429b80010b161af412cc2af046a0092000c0831bf2046425d81e11f82360400082b10d661952000c083021e35ec6fc8119097607847e085730d76000430d904483c3037c0f040018106043c25d86bb0c3e186c08c8693082e1d84098841f064608d401282ab051209cc0ff8313064e1b1c150825900122cd45e68bcf176200045d642598ec2020c0988df9166a170403c8e64840f25bc03c89e083cf16c42d284c882d7279423c89e08263081c91d40838106046403f8b67033612ec0f380250d2604c42b184130bfa037c1c38adb20161a04213852702d609bc136900083cf04642b1865682631d2c3408211164d03ae20985630e41020e04180eb13360d8c0f3899881d703ac076876104b204c44c787a9113a2ba425d83630b56277a12cc0eb01da1d844f6870d1ba2274458089c111ae12ec0cf80cd017609e416e82df083a09641208940826303ac07687610262273c6e889bf03cf12ec2d5413181d603b43b081e70e7a12ec0cf80cd004a0b7c120813083cf0f2c59e811901723d346e8889b11a212ec3d381e7039608d43c4862d083a0aa2075c0eb0f86271c4f288090d711f0e84289c681d71d8450583790302158c3488f4d11361e9c07589751b7627945d084bb0b56275a075c3791e9a226c3d388970f2e20d4376870d030215c41968bd716022bcc22d8e530db203ac42847bf813e40c23dcc19f00491e2619b8235010e47023b9c60d1cd902e671a80b90a391d8690189888b8f171c6e683e28eb324b449b892b077207223a4c74b1bfd181630086048def018400b46e98dd21bdc5f2812b18151bde092928a87530ea46298c0d02422ea232bc58d0eb2164a2e0c65713e514763a489a888b705ec28792ff1dcd025e0b980972389078611b82a8823f4b4c28e87cc80ff1a0403f846908ce13d42a681fb0dee116c340807f08ce106423483d71fe22d0c3b087471b5e1a0403f8b4315de3fc423483d708ce106422d86f70ec210341e3811f041617043b9897112fa07844bb45c18ee625ca08fc68100fe3fc46d78b4315de11a41eb846708321dec3a5845b0dee1d847408073081a0f1c27a84e10452) (ReplayFast.packedGroup 6 0x270a334c9f10d6e267433489710b42047a34ad2e109ff152427f466993e6065c197869513f20284485866913ed1ade4ce887b0d6e1ae40cd89f90d8f003c3a746b98ac2127c908811e8d6f066c43d80010e9e1a561b185f713a519e60cd821a8cbb066c754405f8e8a017a32dc19b0e9d194e0cd8ebf0e85194636886c9060119260cd89e508fe27aa322d16304ca0ada31ec287053d18ee156802483b7067c0ed863e8c6f066c4f1462d8e8a18b40078bb48c5b00043a2800f1405185e0c1816903890f2e35b89f7141211d4509418f8336040c9528f971c4a063c149864c86eb066c1e586171dd60d8c1ba89da8797112c13c89cf10120f2a30bc19b03be4a5a1e6c19b0ea60f341b881cd19aa0e0c58586a50d36487c8c643cd833607343a98617029a0f3449e46178336077c10b8ac30896273c04c857e8c27066c3aa4177868605da2fec1d706b917be1ea8bda8bcb0b744df45cb95fa279a2e3c71718e1132e0cd84cb0e8a066c265906b0719140e0ad8502867f05a419f45c1804a116c33f82890b820a5630f829509a1170633f86ba86a7233c1a945b98cfe1af2265c4cb125d0d6e1ad89388b6b0f6c526405780ae18aa2d6c5d702d5010e49289390b5a010c5c6892a8b5b086c497859f9f420dea2cbc5a106c624b2254c4e90951132618083030da21322152c515225a0a9221dc43b1ce916467fd8a868aa70abc0fc45378d46316a295c1851e2207ec15589068a4f16b42dd865908b51476271902a84f705ac17d414984f6094c13e823d041a05221bccd2f0d4234aa07ac9ed13820de44cd40bd817a2f2468683eb1a2502f605e8bc707da343a05ec3e9017903ce079800701e9140e2848e308953139c25184a889ff1ce4914440b8336277c1828b351ee50b764ee819b13a20b744cc832b12050b760cd89d113ba0af408c857b11a2102c4b6821b0a12357c0bf8329107a0b7456588350f2e277c4e988ef09fe276428983b7110913fe0cd840b13ba25b44e883291abe20f441a86eb14bd102e4ee8493231a20f441a84ff11a2102a27fc19b13a22c1c4e94199a436148c0cc43ef8c2a142c1f744db9d5a266a26bc0992209134610987428997017449e40bf805602fc6db43258df633c4679869519c90a3e147832489930cd417244ad8ba2174c694445b844a08a4012442d86024a2417244278aba2d7a20dc9eb13c611c44f2424d8e7a1c6c40c819f019a0b6412687830482106c31b85b90566109612882928837033416c873d049a1e0c12085b30e3619cc31f819b042e084428c83430b5619341a08a371aaa24fa126c19b0e7a093438d863f0422387c27b84e3103212540b1864d068220c220bc427217e00aa20ac42715a10f96340811508d10d6e1ad893c873318ec3178024871b24b41c3c363070b066c497437b801a249a1adc35b12560d7e1b78f7286b715644048f5b125907460e8871510563dea1a9c08700550cce1ae82e4863b3ac44be430f88fe281a0abc4a502a210ea072c0e51b0e055a089c3d702261192184c7410e7e138c29d859085f311bc78042dd86de0e143f487ed1bd621048658d6083b7076c10642d78a1238bc8ae42c986523972145c4ad1eae1ed213cc3711ee508ce8ad930709963d9a10fc5572539081e007887b014102ce2a280b2802308a400841e788f214aa0f0d2730719076e2da81e6839f03fc89441c98aba0c720d8c13925f90696113876e80a708a4029416b84561b2c0ff41618ac2268a0a4c81905f1049e0c68c4481a311cc1d180d1024e04844c9842c81d7045407541319012270a08fc36313a504361d1872a80bb003c394805d021a42ec592811d8a3a259a086c05d124e003c7638925065e22841b1892d023a24dc2b08511021a069208ed2d306de02e6404892a80bb02e402e8371001e21ec85d89770262078205cc05d124a1464000893306e2003c3488fd5112e20d405c856125ce05cc72b86d50b9624c4903850b23d624aa05cc0b9126d017637383711af221d469b860d065e05ec3c9914b012e01cc007887b0ade1afc3318c1d112e226c3d3845b215a3b9c1e3839900ba0f940e790eb11ba1d6c4f940d18ff6047427f409782f60dc46bc8a58805f093c0f38941060e09040124019860e0b22007c0970002034401792e7070214642b08c570032003c81a81730f76158428c8af11dae471417d9207254d025e1a180d08033008c112822923de0a7a007c11f0abe1c34068802f0702080497386d50ac2127c28c80010ae60064751800f22ae44b47a68895175e1c9c04b8641036201dc329807f01820d4a04bc5190929003e068802f0ae6000439485190ac21eec467800f02e60c2424f8b5904ba00ac04b83d10f7d025e106841b03fd00662b092e70002062419b9035012d003e0b9800f00322d6448880892386481c89a402f81a205242d080d1029200bc348811f01722322017c72906f600bc2d0878f066e2cd20a4c14906e21d1a0a4c0d1023e0dec00086910172268c976800d068608d46c185970d6a384449f40b98e1a3d3444a88990f0a225c41a8d990dce14640cb856f0936140405c86db25a6076c5d9842109a2484c0ad8327070619240a483a7084a10a40b087911066185c2f784db02f24b0c0e2820b00e604d42cf893081a30284068816b265a259c1b1896d11621c34404819f12d6)))) (q (q (ReplayFast.packedGroup 6 0x1321e5c96300bd0d7e787804c8637032c787805e84370cf46f641f983361b1a0a6c775033e0fca08fc41301ef40a402640cb833600041ee40c783360532051c7651db2477202fc19b00be032c4f580ef009a142c30a88d72502279423b80a3030a080407b80c70f1e23bc4e0853d064e291c37589e71c8e047c7ef40a38336017c077928113ca032c4f5804d12de028c497820525d6040c4e081f903ee05f427b8fea8147066c02f80cb13d601344b7928113ca028c400887d1b364be44e040cb833603bc6d780010e8a017c02689e313ca086c4e0831b0ac24cb4065892f12de01e45768793101a38f45fd431b83361bac72489e7242e104440d817f101a25bc5fd80e903e5086e76680ee80bf0d8c02f40f7832214641008ec706be4b82077c19b00be0d1c11a80ef04360f8c08c8aa525f201343af83cb063607f46c180f68797066c1a386cd046a0ddc1b1819b0a0a27041e5896f0c6e052c2ac86eb231e05fc2078f49079220e441d8e630e4a1b64406880508624864052827f15f5086e0cd805f068e1b3497c804d04360d0c1b184608437017c1b1819b009a4be402f83470d9a03bc552821b0a0a08d44e0892f0e2615643759233107620f433f8a9b175e20d4255860d052a1bfc2db86d522f912ae0c2823504ea09f412880930366082415586828437066c10d8abf08c32704497915f12dd115e11a827c86ef066c633837687e708d418380248797066c2478475125e1d7c0a540ef80be0d8c07741c789563b92077c19b079603bc4e084a100be0d1c02687550dd61b345528559038e0bb436a85a9048245f21e5c19b01de270402692810796128402f8347064e1bac723887f1082463c36640ef87e6066c19b80ee87e7066c48683f305620cea1f9c19b0eaa4c9a1bbc9c1065a25ba1afc57703f213fc0fa414b8336279202fc19b0bee017c4e8411f90fa056c40087951599017e2fb811f13b6017c4968577009a052c0c892811d9a275c4ee820712da080428c8ec7018e1a5492542078c2a0af42858079065e1e6c39287fe829717dc4df85f7023e276c026805f125a052c4b681e18402031c29e923e8297234403c9069229227644ee85110ac21d1422a867f0295063e24891bc80bf066c02f92a51ab2489a02fc11f009a276c0cd805f13a1036e0cd89d080bf081406d8001265a130c02f89d513b2261c4df86eb1489036e58a89d70792142c10289dd0c2a11dc06d92e1137e2f7c43e8801149601cc1f940db962a275c23b861511a20814331876d13aa4684996823512da276459c832f01b61b6c15782071d79047e0cd804d0af614142ac811f031e0b244e889dd0afa185441e883517be26fc0f080ee8593066c2bd8e08831f066c2bd811f0ab222bc0cd857b009a14144e8892d13ba123c30a82bd0bca24d42c0411f833617dc08f41318cfe194a08fc9d10bee0d8c94089d70ab201348c8883d106a20e440683c90bee0d8c08f80e92432275425d82350b81047e0cd804d0cfe17dc55283630a164a143678d73057626fc14386eb065647ac52f86d513b208d4128825516a213240c740fb81760a7c2f08658811b066c1b186cd091a2772026c0fb023e04c404680fb13ee27e4520804c84f30b247a242078c8201da098c691011a03ec4fc820706be267413c819b011a03ec4fc835f133a081c098869113860ddc1b388af13a50dde07d81311262081c70089f486bf066c103813103be085c00680fa840f03ec1af820700190d7e4ce808d01f627e4940866884f32e0c22b4131833604c44ce814d040f03ec08f808d049a27e2098c1df011a03ec4fc835f020a04c20c7c7e70e860aec12f842c82631e7c347868d0bcd02360c7813101f60234006899d21be19a20c7c11f01f504c607d827913a6063c0988201040a25c4498870d040e27dc40482bd0c0e270a098c27913a626741bb897101f622a40984377933a09e44e980fb06e21c347a6819f101222544e18baf065638b4969852313e608d41a181730d0509e61b180fa831f023407d40c399a20ddc06140fb83362782046c19b11be03ec4fa85591e063dcc7ad89f306e2274c4ce835f011a045449140fb831e066c13c89f513a601344b88931043627dc1978d9701f626741b78bc51385063e0cd827911be274c775818f133909e64b889f515ba498444b88350dce4b8c69b86a504f227d42ac8f5b13a509e64fb804d93ea01340ef82791322112c4e1404d933a075c026868f06bd01360cd804d133a248c08a835e84f3066c02689f513f2267410b8d97216225c461789c2809b27e40268a6313ea09e44ce404d809a077c1af404d833627d44ce8eeb0896270c46f804c850b2ba4194817f0509115e4f889f713ea118441c845725f227e2230c9f50796463222bcdeb08ae4c740748e9713a50d86283855906fa1b121afc66913ea2674283835f12e20cbc8ae8839107a1f5c41a879706c227e435b89c306c61bac0bf8bdf15da274c306807303ae2d5c38d84608d6f066c1b080ef13f10d860cd89f512e2457441c8deb0ab23d6c57489d31d52270a1afc9f50ab206141b089f906be270c19b8f5b13a642247cb435f86c227e41af89f486c327d435b89f306c2270c28a80510daa05cc8ef8e1d1b9e1ef21b0c515093e06142bc86f506c20cdc48646b793ea129c36d836313a64c5c028815b0e0a) (ReplayFast.packedGroup 6 0x1da40a785f10732169c32d816d0dc2159c3a68177039b040c102836882ef02ac15a8d1f04ce49aa072c5bb01c60a7c012863102a212940ad805f0c660e642db85af0b4e031432085770aa237c418384a101ca0ae479d859f0272040c427816d009a031c4cf828b1345039625b888881c7017c1cc829f008e16ec1618425056d02de06e829e80bf0a7c012863101ca0c3405b88890732073402f86c30a4216ec32d860301c63bcc0f9917902ed02de28880b682ef009414f85f101ca0c340e685b70d8618c42fe82e502ed180e012829f0be2039418681cd0b6e1b0c31885fd05ca011c025817794a605da02fc5210b4e0ae402f859f22ca213c79d41cd853e0c3441886c3004a148407286330732169c15a82b90162167c97e9165022e06944a58603039a3cec2798462839b013401285210b5e073432d87c08c07294c6c182108603122c23f89fa82ef0a7c18686c30b6e00942f890d322fa0c040238176816f15cc2b080b6861b14b401240e5804a14b401285210c260a7c36180250a42010c2f886310732180c0728c2519ca3224090821717ba17f4186865316a1180e14f85f10c061b0c01285210b7618c41cc86270b4e4bf48b2839f039a18a41a385fd042e31fc61d8c4b15420872314c5c516a2335468f834304ce1a6c33c8c8a8c070e6415a45f187320a7c01292050c72167e29691628b2f320c642869718a514de64485371921154e175855289af009405a84d68a87434402644ff8c46013205ec0bd07c50d4e049835288fb1a5c3144003984e302465d8ad90c06000a23dccd707d63372203cce517820fb467643cf880e01321c7c47b13fe11c4503438d85521774164438782861ba4021413f827e0e1a078c0f105560e1e6648042870b17c46fb431986320c0a1bdc21304050c6618c830086d319ac23e435b980a30946938caf014a174c13f423b805608ec5a8403380660d2c5b143159b920132164c2a923660a7a142ce450099022e045804c81730f3c0264043870a0e3402180b881df183430a8fa90099010e164893d008603bc2cb828481df0b2449e892701de084411a83431c5a148c3868e5b110e067c2d586830c8206cc39384590daa091418a854285930934077c0ef0b3e24f2077c0ef050b0a1449240ef8086165c1bd404386b603bc49382c9124a0e1449c8043125a0da495e42c9870a24e4077892716aa112c49540ef927203bc1c382c9125903be1c68385127203bc02184ff11060e3c49b86db00a22644495438fa61624cc9228839101a061438d838508de103c765892b00a205cc46786d5166e0e3a142c0cd058e0a1405c45178a2e013234ace5700991a3e157829e8cd3018402283228caf12ec32d451f845608a439e834f11a1128628f89a7039a12841b185f713b9147e2508949001a09340e644ab8a5e147c7b08d6880ff12ac2af8636804301fc01040b3959a3b8c0b7802a8043008405980248867080491f419b833610ca26dc19b09b503d60cd80f48837066c20d41238336048a329c19b0df119460cd86cc8c5b066c517460783363bb22f3c19b1cf902ae0cd80aa861b066c18645e5833629422e2c19b166917060cd8e4e8b47066c712457d83362a7a282c19b11d50cee0cd833a89ff066c49144cb83362a92264c19b0b8911760cd88ba87af066c71b40058336001210bc19b042d08560cd82148423066c1084339833627a2199c19b13810c5e0cd896e85ef066c46c422583362352101c19b0ea105660cd875281d7066c4cd4021804202cc900402180fe1a040108263056d008600080b300fe02ec340822500921054010810701c502ce0cd820301661ad4357815901d6161c29c8b53214a0842101c2f701d6080c05986af0a72118c27a86b502b2161c6b342f7800202cc35a86af0ef605640d88504840702cc357853908c60f5c35a81591e661dec43d813b040606cc7ca420384de09c4181827104de36d417d41f19a220fa468c40eb833602cc35a858d09c203ac2d18656816702cc84341598b2a164c2708b84816708d4059411b85b21da2059c4c903361ac40ac84630a7215f414e9159023602c414d800104060c1c17b858f027206c436191ef21a60c0c18080b306860842059c54d0a9607c4059833285ef15f48ac8203060e138c2f742038d620564231854d1b5e15f414e915902360a6c1a88e45009a304c13e85b1066a0c5c101819b05ed0c5e0cd82d905aa0bde08a80ab017905660cd8daf0afa0a748ac811b01620a6c7228c130d620134320800109c213d41ea830702b214f42c78139036207bc361821103ba071418b80bd0eae292407a41599c8a09f4193810709ea138405880c5009a36bc00084cb1aaa294c328845d0b1207040ac800f0c5a284472a884d17a505664f38d8909fd046e2be86b108d2119c57783d707aa152c2a6841922b20c1c27984f5053a0d44290811b052609f419c82f702d6056208dc19b09ea00046aa811b09c213d46b3457d8002141401f90870d6215f48b186c30d262b422bec137027a2bba282c235099113fe0cd81c914c9132603f829e89871b9c36d855d09571c3455d8fba86b7066c1ad892e886f12ec3fb81ff09761b0431184bb055210dc21e86dd0ef9118622d843f005110460cd89ec8137026c02643f3846a0cd418143e3880a01321eecc8b19120f9c63f409f813e)) (q (ReplayFast.packedGroup 6 0x1282194c1530132036c00689990623040c0a242d782a6247213cc4bb0941023618e84f880a3276c20589db00a225b40bf8329011a2b2c13c89d90646142410888d122b620f441a879708ce23bc1db888484f30144188896c80a3276c13c832b0dd601444ec8d65257e20f2028c5070a2a456c225805102e620ec4cc86d50e4a382c2608805250227541d082f913ad09e620589da811b276c205843112da276c13c89d90aaa112c19586eb0db6266486c8a5f246a07f40c2815b10fe0b5c420808d2322275c08283ca886309e44ec83119f12276a16bc0e50136070213cc9db081610c44b6832902fe09e48ae82d71072056c3eb84670dd6014436a8667058e0c44122810318c1119e4ed8b1b133110c64ed843108962662218c1fd18f90e2e06e8446857f02e4234427986c6128413c85090af6065c8ae82bf107220ec0398deb100a2ba44ef846713aa0e2c21880c506cd10c632385590862184425589d725022662233c2bf00e615ec0cb80dd06cd1196175802b063a401a1b3c1410086040c10a42dd820e050213cc4a109260af413c836705b910b608a8f06817f0c3405f44258172119208cc11925dd045e08c8116842f046410b4211823219e20a3c1190421010e0a380428287050c0214145828a010a048c0910085027604e80428137026c02140dd81ba010a09cc1390085023e0478042820f041c02141038206010a102c205008502160428042826f04dc02140fd81fa010a07fc0ff008504060808042820b041402140d381a6010a06cc0d9008504f609e804283fb07f402140f981f2010a09dc13b008510262af88a683a315c40e844078452154a202cb9f07c50c6618c842c88070cd433041f983f2080a17cc55705f103462ad80d083871cf40e14011802217f2200c5c909590f6e3458b4e877b0f6c1de43c387b60f0a1dfc3db077d0136204804c87ff100402643fd880601321dbc3b700990ebe1d7804c87670ecc02643fb87f60132048c09100990fde1fb804c813b027402643f98c3a01321f5c61900990ed61da804c87630ec402643d38c4201321e8c3ff00990e261fe804c811302240264095812a0132191c51300990c761e9804c861b0f4402642e580421892161c22707f10afe8ae850902fe0ca43ce42a586522ba40bf8d0684bb09745ee42938d22184a04cc099008505060a08042817f15dc37984f880ef127c27882a5030602fc03b412997460e5c0948bec83e7101402681f3052611ec5dc429387ce0fb45db41f3880a0a4c02641ed83da07ca149ccdd17760fa466c428ba5620c5a12ecd3b07d6349a105cbe307d634ba0f9c1ef041107c62758a70839f14140ac41cd8c6e122419c419d9e1a01320b0c1730af9054e105804280bf0a2402f411b8c36187c13d874c81cb146c026405784820d44012403180620a7c0008831004a0d44349805f00ae1abc43d82b504ce18047fe804701c5015e018805706860a7c0008831004a0d44349805f04fa09d401f825301c707fc106811a80af00c414f80250d2600041a881db042221ec8708889009a4b3c07240318062015c8a980e30e7a015a071c02506a20a7c06980d9039e0c8a063c73d0645015e14f80250062015c43d88890a860a7c012803100ae2c9443d888900420d4425d805f018e04e409e80e3033a132c0ff85c7015605da063c593018e05844cf810d1341038e0e6829e80af0a7c02b815301c6073609e920481c7013401280310976031c96f80e30d02041c31c4153804a00c425d8f3d02a6031c96f89a5134239344cf4153853e00c409e862320f1015e14f80310232054c02681cd027204f431180570d7e19fc2e240578c462f4468e8c1b1946015c68c41cda2420274311827705621afa0a9c1530b8a009414f83db182600c40e681f10d5e0f720f8c6bf056a09a40bb41cd804a0a7c1ed8c13027a05da0cec605225505de0f88bd082a7009401883510976017c14f867f18523b3c2e380e3018e04e495682b70c0a07fa071c9a51342267c543855708ea103c41d88050b7d00c614f80dd0942017c14f8025257200c409e80b68063009402f92b901c6128414f802510f62224202804d0232101c05e837f057e1f246e2861517c200c465840e380be0a7c01280dd01a64ae429380e312be04e413b827d04a20a4c6b983430429038e012805f053e037495c80e281cb428c5d540e3894202de62d8c890d4a322a02fc3990572017c2d785bb0b6e009418384a1071202dc071863107320a7c2cf8139020603943a1873f0a3a184c0268767018e267c52d89a281cb16bc2dd829f00be040c0838139004a16dc18384a10712054c0ce80e482a716ec2db80250b5e0e2418385a70c2612841c086e1018e267c4d189a10db611c464340b780be0e642dd829f016e46fc14940b7804a16ec00d80130c6202dc12e835c81cb0e3c64440b7804a0a7c2dd852100be128407185f10c660e6405b853d0882054c0bb80ab057204e408380e50ac2222405e865b033b43848d641778942004c00d818b02062cc40e682b702b2119c502825b071e099c0048d431a02067418e40b7804a0a7c290805f0be20e6415c8139020e040c05584a1099202dc072c159071e3462071c02501c612940a880e5000a37520a9c59f057103962dd85b7004a16bc14f80e308820394183805f0942006c023863102a6) (q (ReplayFast.packedGroup 6 0x275c30a869111a2196c7cf8bdd1a76198c047826900ea105218fc0a10c2a028c4ef86e7003a143c0af88351dba34dc37f83f50daa0e8455a85e48623028405189df0dce00743ae832f01b50bfe698842d022a13cc80e42ef808a0efa0afc15f01b50b0e32d859482bf028c4ef815f003a01cc2bf89bf115226641028310831b145c2c7415f80e6028405189df003a036c15e86e502bb15fc4df412782062cba050c0a313be1284050800f01b5028643d84a10146277c00e81970142036a05fc50f106a1e5c82e87631d69028e05180bf09421d1443d40bf8d22028c00e80bf0cc61a2434689d7024e05741d7895902fa15d44df415d824e234405180bf0a22158470c83b90dba1e0a093c0bf014621ec39c873711a21a344eb86850cc61a44093801d13aa1db4323847102ba19643c186dd14ae06344aa89bf05d20cb467e415d8a22158406783b501f302741f140bf81461584348815d0a22049c07c80bf13aa191c0af847113ae065608382be82bf0b0c69e40bf81f2065409382050146234405f40f98146057400e8127032a08144cc817b11a2036c197815f13ae1db40be847713aa26fc07c8f2682bf028c2b0869102ba14440938573020e3fc47c589d50a9a191c2418b2d1a79057600e8127032a08144cc817b0146234406d832f05de037418f82dd0282275c07c84770d3a0ebc0ae8bc305fd03e607485110ac203e41d783c902be3e1a07cc0f914a50c7e00e8127032a08144cc817b0a1e01cc09d82491fe21e644eb8801063e1a7434d8ec101390c7e0ca801d024e08144cc813b1fe2275c197815d089e0cd44df42ef803a036c19782ee85ff3f0c4df42ef93aa028c28886470ac22344177823f0326333406781ad1202086417f81ff0dba3884174895485ff0fe40c942ef8d220b0e51b8659035b08d402f40bf8a22158424f83af0772294c70c80f90dba03742f68bc3028207fc7e181ad017d081e320838a83c3084c16141958702028e09380a3040a0654250800100421d144ea89d7191216542368516832b049c0518205003a276418d89d514b6145c2c786db03c214d40ca41e1803a276409380a3040a157418d89d514b6191c28b858f0a6a26fc6b5821b10ee149455c40a3803a27644cc85710db6036c19780a3137e2c3410d83e10a2d028e4cc801d13b21b6c2ae80db02f60cbc3e5815b07e600744ec899901b60cbc0068571014614ec2c3858904360d62051c01d13b2266406d832f0ae2028c0f0821b040e26fa10dc6db09361bac6b58b0d123e21d403983e10742086c17f4207866a093c6c982ef1b6a09d20f0c58b0895028e4ec86db03c20004010858d13aa275c28b83c908da028a0f0c01d13b21b6c2ae84a10b1a138c28b861514b6275406d832f03c22d7c39d83a10e2e434c00f41e18cc6128434689d7003a139428b817d158e26fa093c01d032e036c0938999028e0032093c0db11a2049c15e84a10cfe115430f83510d75049e94089d7024e158c4ea847319ca16246294127824e12843a28e1709c61632093d28113ae15b400e832f0a1e1a4423f82070a2e4be44df817f0dd608d4665805f024e496c586887710fe01cc4028baf03c2276424d891f0ff20e8410dc3c707f9078648083a1075e29544ea41278a2e1b6c39289d919be240451b83af0cb100764b6831f13b6049c250802113ae00744ef874511a20ca4766867f1d8e26fc2e3899903ce16e435f83eb060d049e4b6831f13b600744ef8329024e275c0f0899901da036c15e86090815049e06d836d12da0c7c4ed8127137e1bac077821b13aa191c2188329057a0cac3568de910e2142c3f780b9212211a408a8998824f25b418f89db003a277c077821b13aa48bc37a896d031210c418f89db11a214642a38541078e02e43b28c33024e27621b6c01d0d1a277a1accf29137d086e4b6831f13b6158c19484331332086c1ac89bf1b62036a10dc96d063e276c2b1843313320d644df821b06da036a10dc96d06520c7c4ed8563086600744ef821b13ae26641ac89bf1d1a1fa499a80da86b325b400e894c843702e43468f38803b25b418f89db06521ca400e89bf0dda086c1ed80010ac612842198999015634cc4eb80b91e72363433180e90e620d6493e43db93aa0f6c218c96d063e276c194848b08e6128401089d687b7007439483db015610c432d8d18886325b418f89db133200744df832900421c3487189d687b725b418f81e113b5086e4b6831f13b60ca41ed8201070224744ec89d50746121463a821b077d0f6e4b6831f13b60074394832901560f6c4eb80210942124406d82bd19a50f6e4b6831f13b600744df899903021ca40558329079211e4076904124fa27543d287a90002204c44e8ad309410b4e00084a0843701140278acc803b036c00e899912da0c7c10d89da803b25b418f89db0e521b9c1948b3d0afe027c00e800100421c344ea89d723fa1cb200ec96d0afe0c7c4ed83290126027c04388d10a321284757861513ae00740d98173111e276457c89d4803b15d4327801d0bae460416983db00550c7e4b68467063e10c2233c57b13320ca410b844b801a036a218c9bf0af610c207cc0f901fe095219bc205020604fa194c0db0896277c19489db013201444df81891e060cdc4ec85151b21112e5aa8329137e10c602880da88172d544df43cb8d02) (ReplayFast.packedGroup 6 0x138c27b84f325120bf4133804f04ca064c1c8804d02ae0862125c245046a1c7436886c9003a0bf41a1836308f502ae11383b7046a017c055824f04a6059c2e2820d0c7d02ae1298227076e08d402f81ff02ce093c12880ab033e0d5c10682e304960a7a0b3c21302cd0ede2ef85d90325061e40e801c80ef061c1db807683c308a40f040f181e20a7a25bc50b07421b548128f1a895b1704075435985520094025835889570d8c1c444998432012c164442b882218dc215814a815b09ac05642e587f20b92218c43106cd096e35f825b094111262bc853f042e0374224431f8d1a1042126c24d063d122672c801c890b2d5c00e44738c6e11cc0a5447b862e10440f4833288f30d8c213c9e71c92109a238c363062e03ac2f380c3082111b6673872519d5119e0a3835e88cb084c32d430f89260c3a1a4c4a10c26096a06dc34901b50306060913101750d261a48cc088c708ac114873d003a118c1a4c34b069232f2231c22b04521cf4660801c819b033400e40818102050222ac5170a220f0a182c4790609113e108803c889708440164431842204a204ac3430825022604a8088885b13fc209c09f08ad102e04f83fc86830d0400e4401846a0d0c1ca893f04fa135c15443f380421284245802c87d7158428b8ab5120a1b7436f805f03fe0c341f583fe87e31ee400e40cf819e0864529890120aa0952067c5610a221b7c067919b05410f86326801c87bb145c03a43a9849a00720afc0210941042e085815e872f17dc00e438f85d635cc104808b08c90226044802a804716942d48018802b008c00a895100510e260cf801c822b04540af43878b1a3b4428b436d8b1e00b424885168663067c02b80e28383107431e413f830a0cc4072836d1dc607040b789511de604fa1b6c09507bd0d3e2d5801c811b061c04643298afe0fcc0428254863b0a7c0cf86508617057c209811302310c162478a0685cb0c3402642cd8002196a125c04b02c508de1ce823180da045a096c33316060c5a094c02d06da04a40968042824b100411840b589ca13d41ff40a3820e050a01ec24b014612840168c5b0bf213fc0928c3b016a324425d812b045a31fc2e983e9007a2eac42d82710fc108b610c80d90861049662d802d04de08dc5d5812d07d2010c63f80dd043102d6320845b0496028c25084ff0c3617e462d802d045a009415480b518fe0fa410e8bab0f5a09c43e388bf18d102d605a802d00960f0c10c838101ba04b4092848f1756303c33486508497028c12584a109761b02160c63708da052a125c0a3094200b462d83e106a204ac125804308620f7404e424b805a316c09584a107c20d4435f8c8b053a036461d82c10496027462182b106510b0610c83dc825704b4092812b17560fc460742079652007205bc1050289028e29b80b7054e1a441039195257218cc0514207816e00b420f8c5b0d3a32542fd8207059a30ec3438c7f087e0e2416042cd84de0a7416040a3913e028c348802d071e46ac231820701710b0636b8042854f17542eb834e840f028c348802d09221234241918113fe17542ec82071921028e01683810b26165429c856309c2145c30a84770906322c4fd89fd08c61b6c2fd8c970bae0b92016cc53046a00b461c80a318ea08743d887e51892378463640a3846a00b40518247804a10fc14f40a3805a08d401282470bb208d401680a3053e012c10c84fe814700b411a829f11120e040514247805a08d461c8c8118a6009414f85df087e012c10c8a7f19123214358919480b70c74445804c805b00b402a8387072e0abc02d4055805a30e45f78c53070e0e5c34782ab18da46c46428c4106fe1eac3d685f51bb61f1c02a82c118ca1a6c91e405b853209bc0c9402d98a60a6c64182971872091c0168dfb0f5a1f1c02d82af075210b2123cc5305360a5c02d822900be067c15782ab054e32141d48193188231b42fa84a1063e22ac14a83050155016e6068c5306520a5c14d8c39190636b43d587ad1bb61f1c1668c4100b62a141238c8104e231941858c6c859b09941348c6508160b321cbc397008510c6021809d011e0862216c19f063e0b02205c6a30e5d0f8605b83db8d8212821dcc4ff09410ea62cb849918b21a8c646438ba41600721b6cb931746010c0958ba8825304a40214359816a25421a7cc910e4a325a196c80900390ca61d48144863f0d8c00e41938326092635d84a082bb0d3c06dc357003901d605c83fc80a302e4336401d80ea036c02889bf066a00744ed8509065e15648ad883d106a1e5c12486d502ba01cc530815b07e5057603a80db00a20572124c32f1f721c04124860d00e6115a0afc4130849032e04e81448147184c64440a1885a045480e407580ea057c4eb80a301421a4428b82c3019600740cb82ff028e0c4604e857e82bf032c2ba80a10146277c0af88751bd63efa0afc60d0146277c373801d0a1e02843488d370dfe196c43d85e4819726fc03a85170142028c0af89df11a200745818aed0c1a1e4c0658deb06223efc4eb4311817204541ff804d008a3bd2065c9bf02be007457687930146277c4cc80ab1af101d6050815f003a185403a8b03137d01d605083110196275424180748197028c4ef80a10c2a1a4432d80cb10f608144ec89990b820a4203ac311063e225c05189df0142057c00e850f0c96))))) (q (q (q (ReplayFast.packedGroup 6 0x10d218ec69122e90c4e3488da6861b446400e42fd919e0072171c69115050b7e8cc801c85bb168400e42d79d2e0072147ce1f00390a3670b84a0841b083400e42838e3e00720ecc1d9003907761a381dc84f71c6c00e42558a421282125c745094108fe35984a0847b1ac425042378d5e1282111c67f0941084e33e84a083c719d425041d783ae00720e3c67b0941069e30d84a083430d44250419f8c3e12820bdc6b5094105e61ae801c82d70b7c00e41639c5200720acc6910cb5055e348815882a30d8c1a7414f99e21c9467a414984de0aa2094c14b0672071c8c740ffa252070a06ec4bb0cdd030e28b83488123208c00e4003851a0072000c23501fe198c0a48073029e00042508129093a190406e80290bda0b5c001868f053e050c143819f055a081400e827506c60c9c18b80eb0186143c0bd8411034e1a3410987830f261e640a58dbd10d63fcc48a833301220b5414740ff829e0004094849d01ba00a42f6800301fd05260a780010252127406e80290bda000c0a0815101ff005c12d8bc309a2196a038c71b1032055c0a4919b01fe094411e82f500e22d920abc085011e058a0a7c14f0006037409484bb0c26096c0a8c2350d1d053e0a780dd0282050c04c8214829f000c08180dd025212ec0ab84a10c26185469d8235091a0c72031c1d7162e0e6a001c0dd0006026411a800581e21162001c005025212ec30984a101ba175420f836704de027413491810bd217ec2ff80171e722f0c3db8003027600f2001c35b000612340d04005846a0012020c51707f9001606e8029025212ec29685d5053e0a1c0cf815104e205ac23282d7008236ac002877923020272002c2d70082158c1c085111126018c102802b029e001425e414f80c614442b18573097249d40a78bc31d1e0f646d44041860601040aa8063054105ae16b856310f61a548c0808f04e21de40aac4970605054606e829f033e007409484bb05ae00a429685d5066e050416e868f002e2f0c26884708253037433740c9983634745fe8d1901923442060c4bb0d79024604883b307c502ae445811880db27fc08f8a0680d3212410b4061842e00b2025c49108ce0c02010c6bf0941005e1db823500be02ac15a82a3057616f4143801d004218340308273064e005c2bb82ed04260a540b384d1039e16c42ff83f90a8e1c2c2a58f190afe126402582a90c8201a4009804f077603041aa406981d20f0c22a839d1b5201b40bc82a10daa1c0443a88771b7a2ebc39383630a46078c075404b8096037422a8236802f0edc05585bd003a008411a805f056a0aec0308273002e0c9c03440c1846a012c15480c1077a13fc1c640c1876612ec3bc918080d318341d08478802f02ac11a805f076e0a8c2de80210c1a030425884b5002e004c0948151043213fc03484a105060c920a8c3af040610dc2508651091a12da094c87b00d20b3410c406989fe196a00bc021015608d402f83b7056a0a8c15d8061018212d42588287002e15cc43d80690056012c11f83bb0d6a13f200bc2bb05460ad40a88ef3002e105409480ff075e085c11140c1815608d402f83b7056a0a8c15d802100c209cc14380c102d625540aa83fb0a2a092c025843084973bcc00b8415042a088c07f416b809e3bcc00b841501fe05ac1c08129075e088e182802c82d706d40a34155850e38744aa812902a3012c22c843082533bcc00b80ff042e254409440c1846a017c1db80ab056a0a8c15d802100c20a1c00980c112aa054410c84ff0942056432c832482a3255400d85651c36382c27085a3042a3ce4094811701b9030600d825480c301148c982710dee05443a68005893e12e4002815505f5008605582b5050e16f415d82a3076e08d402f8193095209dc14d804500c2092c0b584bb0596086419183f7013e0274111827b09de0dec2b0858f0042051c0f680c10b9a154213dc22309520e7408b80210405088e109860b02cd05ae05582a30b7a0ad40c9829b049608d413a8327003a0edc02f83a109420b24111846502ce0d8c19a860b0bde052c19983c702d60c32125c235076e0e7c35f8223059101a624f806900da430c10983131301088e171819282d711dc37583ee82ab0554861816a82a312c42598302815708d4055804b008a03c614f82ab010102ae07880ab044e0edc11a805f049e094c12881ff02ce128c125822305fa0a1c14d802b0326099c13d814f02a20d5c42c843d09be15cc27784ed08922b821abc2551bbd0bf61db822703fe091c15c80b1034a254409c82db02b9088e11a805f044e094c0ff84a304a20aa414f8287033e0aac040826504f649d42cd8005044610ea13dc27b0605055e04e814081e302ac1db823500be089c12981ff072203c436581570096011423d415784a2089c11a802b06ae3cb42da82fc81e30e441278253076e08d402f822703fe059c125863f02ae03c402282650b360c0a078c235076e017c113825303fe093c0b3824b02ae0e4412880f105fa0d5c025847b853e0aac2f9814086af089c1ef81ed06ad0e46084828705710d5e113839b02060aac4a8829e85fb089c11a824707660a1c155838e81e318fc1db823501e2099c181804f0b360864143824681e308d413e8193076e0d0c17480f105c7195c12d40f184320ef4025895501e208441b3415784a215e411383b70da6) (ReplayFast.packedGroup 6 0x24090840480d7000c035827907b6080c111801e80d70a4c06b80df0002004423182eb00d633941068491061e058c08582fd042101ae23180110006007c06f8001057a04a41ef8d3b04221a846a0829b053a331448382b10875007e0018193088209e414e8001003e28d408f8f3909221384030858f000a241c113801f0006064c13c8f3907aa14b424e825b02ce056200fc003032609e412d82930006064c13c825b022a0a6c24e80d701be000415182b5057206940358117094a062c88581d31be2162c117820f02b10016169856300da0002001c0030686001416985630002007c036c14706d9012e18b800d12cd007e00282d3000609c4000801f0096124403682bd037e0c5a036c00117720d8c03c83168097000c138800506360b4c2b1857304ce09b41fc83d30a2e1a540ac805f00960acc15a8247004a0a7c0f7873707fa139c6f8404b84520a1c0b382af0102037c1c7401f80060014169856304e2007c1fc83d30d2a05641d78485045201b416c8782803f0b4c2b1800109220e5c0ac838719ca0af418b400580020014108803d04060a4c1dc801f047e012c0c340058686000e000808d000603040498339092600b40028515036e0e52002c0c1010e001400140938182000c0438519000b038411a8617000a415420e4003810e0234001809306c6000418b812917ba01e401e819d042104a600084930922067419c40c186c6000a049c0930006021c0468001052605642b1858f028e0d8c18b81bf07f20f4c0438a0d046a06b482a827302ce03c41588d730839024e043808d00021394060829302b20c6c28b9247037e25ac18b8db112cd021e046860d000201cc1348129045612440d782bd025a09bc000808d035e017c15e80e1025204541dd8093010e070425281830e9a05a486185ad05f507060e0802a835f04a404680010456124414b83bb169209bc08a82930ac648fc0d981af1ffa430c2388aa8852f000c1b1808d000208ac248812904d201cc306812d82b200b40a3890d025908ae094826900e60234001860d0002027c14981590ac606340a3890d06c604b2094c073011a000c3068001041a0af409483d1013e36042274129800204a42b1887b1b02164c4f384e30a32051c18b8d3120d20cca094c00109221c4c00884b102520bfc2ac92810666119c55e8410841b000467284930922067425841bf969600020abc3c5000104562b9857702ad044e15780808183162c149408d803e0b4c00083b9011a0fec182408d85a600040468211000612c41dc82d3000618348c7883d106a3b7408983630181044e28a8ec4818339241ca815b094102361dc800300970b4c000802d091e12c200fc2d3003e0002001c00100960b4c001801f80c2085c1dc848f0c0d00461a080008007075c025808d00063c2c42383510b6a09e400f40038096045416980dd0182000c14b83af0405000e02582d3022a00440608279004a000c08940118bb6175c2ea85d90e9a0c0c00f8447008e004208ac04b0bf608dc22d84b3037e0832089c20306f60a3a046c04b077101b60eb8579051e13a43778392809700040898491071201b42fd804b011a15e40eb84cb022a12242a38312811b01b400081130712012c249808d0672055c10b87e0811b01b4000811309220e24244804b02b21a52025c001092215dc1d7827b019a1a34115848902f20c3c2a4854d03b21a5428b804b0e7202340e1841d076611121bec2170c0d0d0610b803c80db0004089849108fe107c249806d0ac61a540c683a902b1044e11a83e101be183400084f10712009432085d5087214b41be82bd065a0384199834108221bb426e866308ee3e9408983d501c50df664e8ccb19ae08743d887e506ca0df466944f18712091a277c389053d12b628b83fe8943172c19c40ff801a265a00ec0ff0039037606e84a081871a44061407180e20072031c0630039030606084a080d301a400e4347868e12b218cc34706311266348849888cb1a4423241cf8d22073a216c42d09410fae1f584a085871a44161402380461282276c69123010cc600e83310941038e071801c8237046c250438d8d220e32164c691059108ee1a3823a81f71a4407d405780ae1282018c4a1006200721e6c69107990d4e1a9801c89d71a44324414d803a053425041db803a076c25044df8cba0072098c13109410a5614a84a089b716e425044d78b8e128216cc2d9003913468a984a0899717f400e44c9868e136a25dc6910a4d12e687384a087cb0f94250441b8d22106a02ec05d094112de33b801c896b1dfc25042d185a20072017c02f0941006600c84a0801f003c25044b38c7e0072258c3470ca10d161a284a08387070c00e44a9a49a0072008c0110039128e91c801c892f2b5c00e40c7818e007223dc6911e5d11e6339801c8807100c25044778d22179a238c69112b1119e1a385c488bb217c2504455868e17021c9c393003911263488b2c887b1a44282433b8d220cea21dd2cb003910de34884fc886b1e2c25044159daa12821fdcd7b09410fbe53184a087b31a4479f4321864212821e1c5eb00390eee348845c860f0c1c25043af909200721cfc69125710e6e1a3927486cf16f400e435d803a41ac250435b8942190c00e43578b6600721aac69123550d462cc801c86931284520801c866f1a4479d43258d22)) (q (ReplayFast.packedGroup 6 0x403380c500560ccc31b800502be0e040a589e71c92354c0c685170a76165412584110e1a021c18b803b17ae12cc0754087800200ac002838113ce057c0a58067018a18dc6a985170b2a092c20880e101360514058808701ea4b4c193842c810f03f40594067800a028c0008005028603a402180730c6e052c033838113ce1fec04e40818b222fea037c00116f901b6237802c80570014093802a80cf0ce4031c019005900ae196802b006700cc19c80010c6e001401680190902084c0ca4033800a092c01e402b8002132407585710c6e001420883470e2a3dec44a91b506720e0421089e68037001405b4019800200aa002c019000a0ea400d857b04060d3c1f0823504aa04e406c80d309a2018c10a8343141a415419840299076201441c880d1646486433183c704920ffc32083a105f1006e0008019005200cc0a9820500ba01b400d88f712fa019c43d85110ac201bc4e792e50f46263c0748005028203640698151046a033c11e801707d5019e014803300ba054c00d897d065e0064102806d0ae22844033806f80320cb2033c0011406273c87780668037006c019406d8002057c4cf8967134226a42b6835b0496265c43d832b0dd6268c033ca450a2e086a019c033134a00a400c806707522852033c72906e900ce0fe801903ae00cc13d81308067285401481fd0032137c4bc850f0e1a0cbc4e5836f054a07a45a68073048a183432a40298052081419c402981d60ce400d84110e1a054c18b8019065a0ddc1998bd71ac602fc724401b86920066019801b10f600a4306801909ae019a00dc0010052006c00b8663044608dc1e581510245019e102815300ce0d8c208829113cd00ce014823f002e006c0a9820504960d8c019406788aa04741a3405b821a279a014c005005100ae31b846f029500a611a801904ee03c409c80d901a600a402d8248805309dc0789159044618ec11e82ad01b60b5416d8467005601bc05e4019800a00a48ac8019086a015c120911480330064002802900ce064a035c3331fe603aa033c14100b70a6c15c401980020014014915901d2041c08181390032071c00b871307c60d8c31b80eb0992052c2af8571081e37645fd402980b604e401481a70031016e02d845b046e4ab202dc235034e067c02f81fe808b00a400c401b8772011409c801b053608dc15c401b800a011406980d90272116c02d801b00ce116403540678036116c002806700d7096410a406782d2060c0cf82351086099c057405b88b6011406980d9005609440028045027215a402d84db08ce05da02dc23f05750116285866f000200140bd8431028212c4389836303fa041c31b84c902960b045c0811080670c5c208885d01d5009e066816b005d007e111814d0dde0a3a008c41101d60ce40cc8332800b007c09d8f27000a007c00880990276009c13282ba804f119c3898363062e0ccc37e8410803f08d4000801f0022023c042809d000a04f4014813b05520a7c11e8237050e068401582191ae60f04064401f838e023c042813d0052093c00f82a9053e0a1c183802b0de20b8200fc26f0ae9004609e84ef027a04ec00881c703c60214014808f071202ec2f080e280230004277826f04c2064c32f82b6800b04ec09e802904460ae415d828904a607842d484b480070a6c0894001803e000c11a800101e209da000c23500d6004400085191b0224740d981b906063c2c17d86cb000a005c2f1878302b1001611a8011000224740dc81b3003e111c529893e80030004002801180020044149806a8003007c02d8017046a1a3c019857900d6000c000866f005217b41238081093a11941438389055a01141b1840703e20bac77a820909d6241c033844b004e022a035c01f01b9016e019801f088e09e4149801f0066111c13c8159003e08d4223852d0066127413c802908ca158c222854d063608045e184b3000600043a1868f1e0e07ec1b18333016a452418b4033846a000c12d801f0d1e007c00080dd12fe0a7c0ab820d0711009e0dd858b0155007e043806b05a6007c06b80df0006009c11a8461087e0e64123863b055e09dc019851706be0fdc1d8890708ca00140f8839c8067000c03582d3004e10fc11a824707120d8c00f863b04ea09dc157866301be000419a834306660c2c18b817d0295009e03582d3003e000c0008093053a009c1f1827709220ac4036402781260a74320806b05a6007c33180030002107c0398027092218548198d21195221a46f983ac804f021c00f808d0e6e024c0358573053600cc6f8849d0d121ce406b80df0006145c1af805b018e03040138b1703de0772060c0d701be024c24e801f011a1a2403585730006145c14d8033010e1ce402d80c706be1cdc6f8829d03da00141cd81b914a602ba049c06b011a007c34680870e720b4c2b185730cc6037c06280030002116c2218545081a024c03980c10a2e0d7c25680b500b609341e3814b09d6114c40b8787025e03a4076820901d5030603582d3003e198c001800109224aac30a850b057a052c1e48fe2812701ac2b184430a8a000c169801f011a1a3404387390ae6035c00080bd03e60f8c1bf8491037e01b418b83bb086608c2046c087059a01aa019c2d30006000427385470a9212b40bc84910065021e03582d30ac6000c000818f0d2901b6001800103e6) (q (ReplayFast.packedGroup 6 0x4c008800f082218dc004806101d603b42868663002e006473583c7013e010200cc001000a00440078637081e002407580ed01c2157c00c84110026204c44c8e3b003e0cca00cc4110dce03ac1a381d1099e13142668d76801300040078637002a004c00280091136210400c925106710066000800f01c20014100813e8013004c008800f08220024100843305ba14f47698e0d066500260078011003220e400d86630011006e000844d02450066000800f067218dc92880048013000400786370672155c2078013002a039400884111076201400483331da610ec1c4836701d216fc1318028801320ec007801301c20e4400f8001101a003c31b83390aae103c0098015002210442b780e1000a1c5400480e92432131c26a8451069a4472004cf071ae6072c044882900122b040908b46802b0004002800f0c6e005419c8061150e20e440683ef0296103c22f803b0002003c31b801506722a1c41c8deb000a018400980110822020401080e913ce10ec769833302e63c1c29e9318802b000400280130022003c20880e10c6e057c0a58019002a00844f385610702294c2198585036a06ac11c84d90712006c07a402181a24b0200cc001001e057c0a58637000a21ec67280d113cd004e0008011001e104431b8005062e112c0af870d0296103c016801900f20f2400486e71fa2198c00b801310f6016a009c017000a003c18b8079028e057c0a5801108221c342c4858b0026279c4498ab502321b540878b0d1e4e0cca00cc00f000a112c28b802d028e057c0a5801108221c34070801313ce21ec1f580158002001400b8235047a0d62009c001001e004420886370dce157c18b856f0936004c10d92d314be0ccc43a832d069a2b22009c40306ed003e1b18001000a00541c480270002001400a8389046a00940d081db003200440078023135200840068013028d008e00c8011000a07e4018837c801f006400889cb139e003c01840218022001450a89a902be079c505401f8712062419e801b895200ba00cc001000a15ec0088019064e0cbc00d801f140625f4928883b1b3208d400980d51422100c0b0401f80363dcc1b5832c8037000400c832b064e00140088377138a273c928883b1b3208d400980d5139205cc1818f730daa0d8200cc0050af600441b182030032084448740198022001400c8217068618b200cc001000a0e2402b801503b5004e1dc80948023000400280150022092c00982170c0e491441c8dbd003e0d141b1806a80270004008824b000a00541118019002613d427b8191030a062c147874304221c5c38c88ef03ee4bd414a815d22820aac022803f0ca900660008005002a088c2a781d703aa074c3a186ef0de6011418389510092011c02f83190326175c0ff4013872e000400280150022092c1eb801302de0cfa009c001000a004412581f507ae004c0fd8109021e00546b381b922c64be411a823b0502017c08d852a802700040db8515080100460008005002a0d74008828d082a0bb422e84f70a9e04240fa81a10046090425c81b112a2175c009831880230004111913f06ba0014008821718b612c41b1812b231a0ccc83180ea8023004411183088023135c00281470a32000400280150446163426d80210a761edc1834005800200440028019005600cc021824b0c0e003400d899e8087001401e403380220d8c0158019002200141868207030e04dc55f823d04d60aa2015c02b077200648ac801106c6007a015c0190e5200cc0218059046a00ac13b405980321ca4019800500862e9c63b83ed0059010e002801100862e9c628838318fe318c0bd823f04ce31e463d8059187d010e00085d90086036410c402b800a00ac158814480670e840088019000a00cc55f851f00ba067c1368321047e017c14a405d86fe3152019c005006600b202cc05908f900ce00283e9174900ae00083b7045900660088019006600ac4d28005001900ee33180168057040c015403380560044002805d001a040c4d4402b800200640028033140628540af83810286282c50880c51aa600aa019c0190066004402e800509620c32019c019002201744d2801100ba00140a280730132025c4bc40198002004400c8a03006627ec01d8063133e00ac23a81e50332198c79389c480c7000401d8019006627ec5018005005611d48c788391bd60004597830d1da6271201dc0e90206000400c8a030022267c1b884d3107208ca019c1070002006450188e3002200140a18145007e01cc04c808512e600cc04b899e80673be41b44019800a00640a2801b805a120404e4019820e006c00c855700222684505803301d2134c41c916a80670044015848103ca06643318f27138d006e00c8557000a040c597830d0036282c0158a9d138d006e00281030cd6006c1e58143007e4ab4568402b800a032a00cc00500d900460008005005618dc199803b067215ac2ab8063032e021c0a58019081e0044075803308221bb4081830d0516019c233871503962254413911c8023000431b8087029600ec19c801900560ccc07080110a0e435c41c8dbd1fe6007a008c1df0021021e000806300760ce431b8005005a120404c83b901720c52031c0010c6e00ec19c855700560ccc0028317105e20f43cb8aed00e6018c083814480c700ec19c800500c5019e769830c8077) (ReplayFast.packedGroup 6 0x162013c2f5004e0c9c0c980250daa00e4011803f8e0221dc5d78019069d00e604e9114804f009c17a811a806f1c9c00c870f0e2240dc1b24027818a1b541938007001e00bc02d840910ee009c38186eb006b0cd419940278a1e0d0c18b40198e260d8c00d805b1e4900462ee8058801309741f140078022006a001c007004e17240338009006e00e46c780350f661ddc01f801900062f6201fc00700ce002401f80031a4500fe003802700ce00e46c787b10f1a172413f800b006a00242ef806f0242013c253800302ca30b201cc29b0012000c600403780460272013c635004e001c033829b053200246558bf3194a0ab464c8039006e304201cc009053200e409d80548073001c03382990012000c6554037806e00e454740078532002464e829b000e00245fb4007806a002401f8007014a0e1460b82ab196d00fe2e4827e8013010c025803f0c6a0a6414d8051004e2fd464d80090b9219c460a813b18a1014601f829b0532010c019800900062fe46508bbd058a001c315403f808600fc11a80e70c1a445201fc043009600fc66d82350552002409e80510042048c022838101c50146004809c809700241f3860d074203e2015c0b90959009e2ef8058803301f413f400f80320044017800f00c2016c0138013035208d402f855f00b6004c1b1886707120b7425b83e1069e201406280ab00b216fc21780950bba14bc1d192e7139235a44d140278c1a008c04a401180120d8c00c806106860cb4665832b00210066013801912fa01440158009001e018402d80a9009625d2045c5df011e01ec07b404b8c1a008c0fc85170172350443d804d016e12b200cc019004f009c3208150804f0cbc0048061004e0cd4665402786c6003c01580230a2e0024030804b011615849728869004e198c00b83c31569022e00480610116051c016408b819e1b9404586db072e2842045cd6b10ee2ebc034c7270e1612ca025c32f00d2012c4e481c9072e273a025c0690056003c0118517009501a60a380fe809715842b981d701920d3a015c009001e01841b1802b065e143c0258013011621a4375883521661c040ad86d50db60b444aa89c8809719041a7402b80a200241b1806100b6004c4328deb003225f4574817480330d8c13d84b3028e012a007c0690422003c0158061003213ec0728515037a0b3c01180df107620f406d8d99106a198c5ef8235018e02fc1018ce4803301a41088217001e00ac0308507231a20ec422883f1b321e1c43580c1064e0cac061860d01ea006432080cb00e63c240a440cb8cc6061424a8235108604746728203017e031c1fe84f30255031e00880d51391030e0348211042e06140608495046a0cac193800f0056463441f886b107a3b7403080c3018e032c02688430222008c093820316ea348454b8114819700ac8c688450f0e20f476e850700c201cc04f8133026a0444011813107ea03a41018429250a0042063c3c704fa01cc078809e8187198c06584128183003c015918d107e21ac034821100c203043068023013e0f8c11a80170cc6009c32080008183463441f886b107a20d428380f500321c1c33186e30dce030406e406980c2007c62d400f8962038c0308069142a003c06389cb140e0b7c1be406987120ebc0348606800b030c002413190de0012000c00106b104be0028001093104b6000842b000904ae0e7800482530b0c002412780020efa091c00105dd048600083bc823f13b4002411d80022dc208dc00500020e3203fc00100fd03be07780048233001400082c881f7000407d8004822f0f34002411580023132089c0010c8904460c78004821f0de4002410d800a000425d410b800a000420d4109843e001207ec001036103d6121800481e3292c00240e783460012071c00113fd037e000927081bb000423d800481b7160400240d78cca0012068c4770009033e0008e8081972e1c00240c9800a000422440c781ce0012060c43d000902fe19d8004817b1ed400240bb800a000421b40b780020b2a05ac00500020f62059c76b000902c63b68004815f296c00240ab80020e7c00240a994da0012051d26b000902868198004812f00140008354812700140008336811f0c94002408d80020c74002408b9bd20012043c00500020b8a042c00122c501ee002800120b501e68a4800480db36fc002406b800202a2033c69b0009018e307800480c30af4002405d8d42001202dc6470009016600087710009015e00089fc80a300044b940498d460012023c69d00090116241800480871a94002403f8d3e0012019c699000900c62438004805f122c002402b89260012014c6a70009009e3548004804718540024021891a001200fc2930009006e000863680331aac002401582b20012009c6ad0009004600089c4801300040028009060200440a39281000a0004245801112e600240a38637057a124418080b914061b9405089c48023001400084910916124c4ff8637057a0c040048201133e004450180010a2e02e431b8b1d138a027c903818900820134054849525ce2dc2008c005000212442458637057a0c0400086370d1a014415f8dfd1389003e195807a80130014000848b092627fc1b680010c6e0d8c1ab4005801200040078005039a057c2394009801e001400a80090296057c05c83e500c100260008015000a)))) (q (q (ReplayFast.packedGroup 6 0x207c1d08ab50daa005637f887510ee20945d785290e4d002e39480150012006c02d872900160c5c0038519003a08041a3887b0335007639481288037002c18b800d0a321ca400a83890912163200cc0090abe1b54021400b8012001c00487290016034402d812d0986279a005c0190016065c00d927f028d006e00c8729020e00543bd40198cc600243738729002a016c03f887b1c91002e006802d001200bc022810b0a2e041c005400d800e0022005c58f0a721092004c01b06c6006c007800100120f841a78235027a002a004c01b00022afa003c0010012001c00f805b1a120d8c0068c69003202ac14184b3042900660008009000e007c6818023001e027422b400d8002007c003805b1a12002400782350132002e025827c800f00240038001065e0cac00589791396026411a8e768017003c004c339000f002c1b1800b0e26001c0188001003e157c02d8583107220ec6de8deb175e47547bd87270daa077c4f384111fe6002419982150dea324497882a7010d002e005801905ee089400683a9082100362af80310b0620f441a883b175e20e46f585070019006600f803c801b035c3ef400b800e00341d48116800f00c42af805b0b0620ec5d78007001601a40188001003e370c36a800b000e00c4000801f1c920064004844a80330bdc112855f0062160c41e883510762ebc41c8deb0a0e040c048843b05ae10441bb80b301ae30643c080f28017001c2af80310b0620ec5d7800100b61c4c1b187270daa392400483170896211c00587a10665002e0818f0703aa0ca2004c173046a0c0a003c00706c603aa003c0eb0abe00c42c188391bd6000400f832d0fc2265c1d48ae91351000e331828e8003000430683270006002400d83390abe00c451c80348007002400185110ac2001c00a858c8007000c00d805b0abe00043068027064e279c72484270a021c0443b8d99175e12bc00c872706ca1c3c3f18dc50f9e087485e8cb305ce33e2003c01b00b600043068003004e0c9c55a89550a2215841c092e70742176411a815b05d202ec07e8317025e00948598e21018a014c40382bf021610ba000c0270006002c0038171046a0094000819308da012401c806d1a360dfc00d400b800e000c11a80250002064c0118038800f000c01380090036016c003826b0016279c55a801f1a92082c19182f28017001c13580090036016c0018027094e392469683a307c5001e01380090016279c55a8003000d002e00180090036016c01384a71c9234b465983a5074e0cd41a18333062e35ac41a8d57111a1ec400c87e506c9002611a800306c60fc2003c01f1a92053c011805d021e0eac65a4003846a000c3318017000e00dc0288009003a000c33180270db60cd41a18021024a1eac3d88dcb0f1a00a416382e90016007c55a8e49139225dc1b18943048a09dc1f083890225002e6188c2b02ca002c110827f198e0a6c603402980a2000c0518037004e007c55a8e4906c60332010c0510012000c64f8047195100762e885cf194d001e0078037004e001a004c00300a200dc01383270066008c19a8343007603e40078e49062e0ccc55a8323098205fc2818338800b177c03d80168007014401b8641004e001414d81190b86177c00480030956006c015855f17fe00a46548b731a422ddc13f872310d6108c05385328013003c003ce49000e00bc02c4005853e0144002800f01b2008401f805500120d8c0168139003a005202ac00f027a00b2010c00500a200dc013803f00aa011401080e3156a1b6c02b4055801e03e2002c051006e1904013801b000a01ec2ef805500c200ae0228031021600ac19c40618036157c7248043107620fc402886b0b7e028420783230296027403a4055800a01ec2ef801b0abe0a7c06280370c82009c017806100aa006c017829f018a00dc3208027085e392436d91df156a084400f8082800b006c2af829f018a014401b8641004e0014017806100c6201421785bf07421034207814b017211ac04283cf06463922031c01b005e157c41d80170085018600d802f00c2201443380a080c3006c01780bd085e279c1d08059a3be2ad42254005821a00dc01380050036157c02c814b008a0a7c06c806f01a6041c02a801b008a01bc14f80c50c8202f42df89e7081a105c235816d09c2130202cc045081e405443685be800b006c2af8051006e009c002814b0216103c00b85bf00ab201441d8042800b03dc05c808f000a0ffa028c0ab00a20a7402f40439c92160c55a8338806f010c01b80518baa09b408c4037804e0144003802f1a72014400782f7044a001c2af80430c82015408c85c3066a0d0c199831700c635ac43b8baf006d0156003802f0086009c05640518086014400180fb053e18bc12f82b480a3009c6a680510036010c0138327046a0cd408c801f0666177c55a86eb13ce291407c40518086013e1b183e08087013c00d800706c6010a027c097009e01140288027004634e2027c04f053a0a6c013805f00b2177c1f18085013a09940178cb9195a330c611859d1a49013e14e805f0155010e06c829b012e009c0218023009e01462ea811e809f04346a6801500e2070a021c04f0086175407c4043853a010a027c29d007f177c0214027804e00fc025c1ad015500fe01386d5064e183401f402785ea009c2ee804380be) (ReplayFast.packedGroup 5 0x392424d80af2086103407b40138012000c00c80130672005400080af13ce005e2b08511002e364c25e82f11569005600480190cc60054058814a802b002c18f40138012005400c8003001610442bd82150422006c94286631926004a00dc00901d20414040814a80330024005841100061bd402d800d0a2e006400d818902a62a5c6d4802f003d006e0048019001a145c005841100b6000c37a8577003600bc0a381911b5213e400fce4900ca2de200dc3110005006627a800b082200049238002802b002c2088b550005004e940814a800700240068013015e279c28885610b1e004c0068003066608041028079062d004e005841100064a04004800100b6003400584110006042c0098377002a13cc67e8d0119f61cd439c84b3002e0d2c2568cbf0c6a02aa00ac00900161044085800100b6003467e80b5012633fc2ef8ab51c91004e000800d000603843c74003802a0ce400984f301d60ccc00584110006052c70784a280070ce41e384f301d6002400584110212383c41c880d00063fda00ac013066603ac00a80190216009400d401980120ccc00980eb002a00041e3857101720114011802d02a60c5c1bb8b5b1a090056004855f00b61bac1e380eb030215c400c814b0172142c0118079015e0c5c4f385610042005200cc00901d6002c20889210396132400e401380120ccc0758181001a157c009810b0296103c00f8519004a03b400c837309921c4c820880f08a21ff200cc00b082209ec00e84790396076400c402582a600b200cc009081e1bac0c080e103ce24847ae87fd0112131c43a88390cc6013400b860d00321bfa00fc01301d6003400dc009001610441998317021600041bb802500b633f4287814b0abe1bac0c08571003a007c29e8723075233fc0c6801b0119009600081ea803f0024207801d0a7a072c1d48adf105a063200ec27b071205e2009c00901d600342af805b0002002c20883330aee038400e849f0a221584009838102a60c5c1bb8a3325ca09ec3d1888d003e072c298855101921c9c20c8cfd0daa011455a82a1092e0ed4080825708d1007e0058411245a03a458f40138012003400e856101d6157c02d833300161044375818101c200bc00f850b004601e418b80210dfe21d443b887d1b7a2ebc204886b0e4e004c2988e78803f00242b083f3028e007c010c6d5097d007e004802f0ac2144402d8001013e0a1402082e507a6022c1078d3f046a01ac03b81c4803b0024006855f06661bac4f38e49015e145c00e83f3028e03bc73683a108150076375801d00e6026c5868316803b0f7414283a10ee5006e004840f0abe016c28580230792)) (q (ReplayFast.packedGroup 2 0x2c20880150d1a052c000840f002e1ccc07583810031005e00480150cc6002c208868d029602c4009801d0a7a063200ac00900161044009800325c20e2c07580150296103c00b80198012157c02d89e71c92126c82140178002005a00ac0030002005c004800b0822004c2af805b00064b84075838b13ce) (q (ReplayFast.packedGroup 1 0x544001400180060034002836300120a7402f810d0156004455a800701a60364000827d06a60552004c04f0005001e00780038012001c00480130006) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33764 : (runProg 6 (evenMask 217) (s33764,get4 s33764 0) p33764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h88 h90 h95 h104 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,(R (R Z5168 u14 14) u78 78),Z810,Z810⟩,⟨(R Z1884 u104 104),(R Z7024 u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z167 u20 20),Z3864,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5957,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2060,(R (R Z7383 u16 16) u104 104),Z2060,Z2060⟩,(R u87 Z2823 87)⟩,⟨⟨Z333,Z4232,Z333,Z333⟩,⟨(R (R u90 Z1358 90) u94 94),Z6336,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7758 u64 64) u104 104),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u43 Z531 43),(R Z4954 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1630,(R (R Z6669 u64 64) u104 104),Z1630,Z1630⟩,(R (R Z2458 u16 16) u64 64),Z3385⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5247,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1949,(R Z7159 u104 104),Z1949,Z1949⟩,(R u84 Z2670 84)⟩,⟨⟨Z189,(R (R Z3978 u14 14) u78 78),Z189,Z189⟩,⟨(R (R Z1143 u88 88) u94 94),Z6044,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7431 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2853⟩,⟨⟨Z359,Z4692,Z359,Z359⟩,⟨Z1410,(R Z6418 u95 95),Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R Z7818 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z587 u16 16),(R (R Z5066 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,(R Z6758 u104 104),Z1731,Z1731⟩,(R u49 Z2499 49),Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z927 90),Z5656,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1989,(R (R Z7314 u16 16) u104 104),Z1989,Z1989⟩,Z2734⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4129 u14 14) u22 22) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z6145 u104 104),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2205,(R (R Z7611 u64 64) u95 95),Z2205,Z2205⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4802 u22 22),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1451 90),(R (R Z6464 u88 88) u95 95),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2320 109),(R (R Z7839 u64 64) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3262 u95 95)⟩,⟨⟨Z613,(R (R Z5128 u14 14) u78 78),Z613,Z613⟩,⟨Z1780,(R (R Z6828 u64 64) u88 88),Z1780,Z1780⟩,(R u113 Z2521 113),Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1018 84),Z5737,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2041,(R (R Z7354 u16 16) u95 95),Z2041,Z2041⟩,(R Z2786 u126 126)⟩,⟨⟨(R Z294 u78 78),(R (R Z4156 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1296,(R (R Z6262 u16 16) u95 95),Z1296,Z1296⟩,⟨(R u107 Z2228 107),(R (R Z7675 u88 88) u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4884,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1518 u95 95),(R Z6604 u95 95),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u109 Z2356 109),Z3322⟩,⟨⟨Z736,(R (R Z5148 u14 14) u78 78),Z736,Z736⟩,⟨Z1841,(R Z6877 u64 64),Z1841,Z1841⟩,(R u113 Z2555 113),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z820,(R (R Z5174 u14 14) u78 78),Z820,Z820⟩,⟨(R Z1888 u104 104),(R Z7035 u64 64),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u113 Z2617 113)⟩,⟨⟨Z176,Z3874,Z176,Z176⟩,⟨(R u87 Z1072 87),Z5980,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2064,(R (R (R Z7387 u16 16) u64 64) u104 104),Z2064,Z2064⟩,(R u87 Z2831 87)⟩,⟨⟨(R u87 Z340 87),Z4480,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1362,Z6350,Z1362,Z1362⟩,⟨(R u43 Z2249 43),(R Z7765 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u107 Z548 107),Z4996,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),Z6684,(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,Z2477,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5257,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,(R (R Z7237 u64 64) u88 88),Z1962,Z1962⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z200 1),Z4007,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6076,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2175,(R Z7474 u104 104),Z2175,Z2175⟩,(R Z2864 u64 64)⟩,⟨⟨Z366,(R (R (R Z4753 u14 14) u22 22) u78 78),Z366,Z366⟩,⟨Z1419,(R Z6426 u104 104),Z1419,Z1419⟩,⟨(R u45 Z2307 45),Z7825,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3211⟩,⟨⟨(R Z591 u16 16),(R (R Z5072 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1754,(R (R Z6773 u16 16) u104 104),Z1754,Z1754⟩,(R u113 Z2508 113),Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z5668,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R Z1993 u104 104),(R (R Z7326 u16 16) u104 104),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u62 Z2751 62)⟩,⟨⟨(R Z269 u14 14),(R (R Z4141 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1275 u26 26),Z6160,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2213 43),(R (R Z7644 u88 88) u95 95),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u1 Z411 1),Z4850,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1467 30),(R (R Z6470 u88 88) u104 104),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2324 109),(R Z7845 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3300⟩,⟨⟨Z617,(R (R Z5132 u14 14) u78 78),Z617,Z617⟩,⟨(R u43 Z1789 43),(R (R Z6857 u95 95) u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2526 49),Z3547⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3828,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1025 84),Z5791,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z2047 u104 104),(R (R Z7361 u16 16) u64 64),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2795⟩,⟨⟨Z300,(R (R Z4165 u14 14) u78 78),Z300,Z300⟩,⟨(R u90 Z1336 90),(R Z6284 u16 16),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2233 107),(R Z7679 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1575,(R Z6620 u95 95),Z1575,Z1575⟩,Z2382,Z3326⟩,⟨⟨(R Z749 u16 16),(R (R Z5152 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1850,(R Z6895 u104 104),Z1850,Z1850⟩,Z2575,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z824 u78 78),(R (R Z5182 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u45 Z1899 45),(R Z7076 u104 104),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u60 Z2636 60)⟩,⟨⟨Z180,Z3880,Z180,Z180⟩,⟨(R u87 Z1083 87),(R Z6007 u104 104),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2068,(R (R Z7394 u16 16) u64 64),Z2068,Z2068⟩,Z2840⟩,⟨⟨Z344,Z4537,Z344,Z344⟩,⟨Z1384,Z6384,Z1384,Z1384⟩,⟨(R u107 Z2269 107),(R (R Z7802 u64 64) u95 95),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u107 Z557 107),Z5023,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1676 u88 88) u95 95),Z6713,(R (R Z1676 u88 88) u95 95),(R (R Z1676 u88 88) u95 95)⟩,Z2484,Z3420⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z5276,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1967,(R Z7286 u64 64),Z1967,Z1967⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4050 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1193 87),(R Z6100 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2195,(R Z7482 u64 64),Z2195,Z2195⟩,Z2868⟩,⟨⟨(R Z377 u16 16),(R (R Z4759 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1434 u20 20) u26 26),Z6434,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2311 45),(R Z7831 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z597,(R (R (R Z5093 u14 14) u22 22) u78 78),Z597,Z597⟩,⟨Z1769,(R Z6798 u95 95),Z1769,Z1769⟩,(R u113 Z2512 113),Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 (R u84 Z968 84) 87),Z5711,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z2008,(R (R Z7336 u16 16) u88 88),Z2008,Z2008⟩,Z2772⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z4146 u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u90 Z1281 90),(R Z6188 u88 88),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2219 43),(R Z7650 u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z437 65),Z4858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1475 30),(R Z6484 u88 88),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2328 109),(R Z7851 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z5138 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1818 107),(R (R Z6862 u64 64) u95 95),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2531 49),Z3559⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,⟨(R u84 Z1035 84),Z5802,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2052,(R (R Z7373 u16 16) u95 95),Z2052,Z2052⟩,(R Z2812 u23 23)⟩,⟨⟨Z318,(R (R Z4170 u14 14) u78 78),Z318,Z318⟩,⟨(R u90 Z1343 90),Z6298,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2237 107),(R (R Z7684 u64 64) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z500,(R (R Z4912 u14 14) u78 78),Z500,Z500⟩,⟨Z1582,Z6648,Z1582,Z1582⟩,(R u45 (R u43 Z2395 43) 45),Z3341⟩,⟨⟨Z755,(R (R Z5158 u14 14) u78 78),Z755,Z755⟩,⟨Z1859,(R (R Z6931 u16 16) u64 64),Z1859,Z1859⟩,(R u49 Z2579 49),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z828,(R Z5210 u22 22),Z828,Z828⟩,⟨(R u109 Z1931 109),(R Z7136 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2660⟩,⟨⟨(R u84 Z184 84),Z3884,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1128,Z6020,Z1128,Z1128⟩,⟨Z2102,(R Z7405 u104 104),Z2102,Z2102⟩,Z2846⟩,⟨⟨Z353,Z4596,Z353,Z353⟩,⟨Z1390,(R Z6404 u88 88),Z1390,Z1390⟩,⟨(R u107 Z2275 107),(R (R (R Z7807 u64 64) u95 95) u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z568,(R (R Z5062 u14 14) u78 78),Z568,Z568⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6732 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2491 49),Z3436⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z922 84),(R Z5458 u22 22),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1979,(R (R Z7301 u16 16) u104 104),Z1979,Z1979⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z231 65),Z4088,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),Z6120,(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨Z2201,(R Z7555 u104 104),Z2201,Z2201⟩,(R Z2888 u88 88)⟩,⟨⟨Z381,(R (R Z4763 u14 14) u78 78),Z381,Z381⟩,⟨(R u84 Z1444 84),Z6444,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2315 109),(R Z7835 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3242⟩,⟨⟨Z608,(R (R (R Z5097 u14 14) u22 22) u78 78),Z608,Z608⟩,⟨Z1774,(R (R Z6823 u88 88) u104 104),Z1774,Z1774⟩,(R u113 Z2516 113),Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z979 87),Z5721,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2021,(R (R Z7340 u16 16) u88 88),Z2021,Z2021⟩,(R Z2781 u126 126)⟩,⟨⟨Z285,(R (R Z4151 u14 14) u78 78),Z285,Z285⟩,⟨(R u90 Z1287 90),(R Z6236 u16 16),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2224 43),(R Z7668 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z455,Z4872,Z455,Z455⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z6540 u95 95),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u62 (R u45 Z2332 45) 62),Z3318⟩,⟨⟨(R u109 Z663 109),(R (R Z5142 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1833,(R Z6871 u104 104),Z1833,Z1833⟩,(R u113 Z2551 113),Z3575⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,⟨(R u84 Z1039 84),Z5828,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2056,(R Z7379 u16 16),Z2056,Z2056⟩,Z2819⟩,⟨⟨(R u87 Z329 87),(R (R Z4188 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1353 90),Z6324,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2241 107),Z7728,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3047 u124 124)⟩,⟨⟨Z512,(R (R Z4916 u14 14) u78 78),Z512,Z512⟩,⟨Z1591,(R Z6658 u104 104),Z1591,Z1591⟩,(R u109 (R u107 Z2421 107) 109),Z3375⟩,⟨⟨(R Z775 u95 95),(R (R Z5164 u14 14) u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1873,(R Z6979 u88 88),Z1873,Z1873⟩,(R u49 Z2591 49),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z5171 u14 14) u78 78),Z811,Z811⟩,⟨(R Z1885 u104 104),(R Z7025 u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u113 Z2613 113)⟩,⟨⟨Z172,Z3866,Z172,Z172⟩,⟨(R (R Z1065 u22 22) u23 23),Z5964,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2061,(R (R Z7384 u16 16) u104 104),Z2061,Z2061⟩,Z2827⟩,⟨⟨(R u87 Z334 87),(R Z4324 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z6340,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2246 43),(R Z7762 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z4960 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1636 30),Z6676,(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R (R Z2459 u16 16) u64 64),Z3392⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5248,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1950,(R Z7161 u104 104),Z1950,Z1950⟩,(R u84 Z2673 84)⟩,⟨⟨Z194,(R (R Z3980 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1144 u88 88),Z6048,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7467 u64 64) u95 95),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2856⟩,⟨⟨Z360,Z4720,Z360,Z360⟩,⟨(R Z1411 u95 95),(R Z6420 u95 95),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2301 45),(R Z7820 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u62 (R u30 Z3165 30) 62)⟩,⟨⟨(R Z588 u16 16),(R (R Z5067 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1742,(R (R Z6767 u16 16) u88 88),Z1742,Z1742⟩,(R u49 Z2505 49),Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,Z5657,Z928,Z928⟩,⟨(R Z1990 u104 104),(R (R Z7319 u16 16) u64 64),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u62 Z2742 62)⟩,⟨⟨Z244,(R (R (R Z4130 u14 14) u22 22) u78 78),Z244,Z244⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z6148 u104 104),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2206,(R Z7621 u104 104),Z2206,Z2206⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4803 u22 22),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z6466 u88 88),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 Z2321 109),(R (R Z7841 u64 64) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3263 u95 95)⟩,⟨⟨Z614,(R (R Z5129 u14 14) u78 78),Z614,Z614⟩,⟨Z1781,(R Z6833 u104 104),Z1781,Z1781⟩,Z2522,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1019 84),Z5739,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2043 u104 104),(R Z7355 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2787⟩,⟨⟨(R Z295 u78 78),(R (R Z4158 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1299,(R (R Z6264 u16 16) u95 95),Z1299,Z1299⟩,⟨(R u107 Z2229 107),(R (R Z7676 u88 88) u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2999⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4885,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R (R Z6606 u95 95) u104 104),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,(R u109 Z2357 109),Z3323⟩,⟨⟨(R Z746 u16 16),(R (R Z5149 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1843,(R Z6880 u64 64),Z1843,Z1843⟩,(R u113 Z2556 113),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z821,(R (R Z5177 u14 14) u78 78),Z821,Z821⟩,⟨(R Z1889 u104 104),(R (R Z7056 u16 16) u88 88),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2626⟩,⟨⟨(R u84 Z177 84),Z3875,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1076,(R Z5984 u88 88),Z1076,Z1076⟩,⟨Z2065,(R (R Z7391 u16 16) u64 64),Z2065,Z2065⟩,(R u87 Z2832 87)⟩,⟨⟨Z341,Z4492,Z341,Z341⟩,⟨Z1365,Z6352,Z1365,Z1365⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7768 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3105⟩,⟨⟨(R u107 Z551 107),Z5013,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u95 95),Z6692,(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95)⟩,Z2480,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5258,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1964,(R Z7277 u64 64),Z1964,Z1964⟩,(R u49 Z2688 49)⟩,⟨⟨(R u1 Z206 1),Z4016,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),Z6084,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,(R Z7476 u104 104),Z2176,Z2176⟩,(R Z2865 u64 64)⟩,⟨⟨Z369,(R (R Z4756 u14 14) u78 78),Z369,Z369⟩,⟨(R u60 Z1420 60),(R Z6428 u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2308 45),(R Z7826 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z592,(R (R (R Z5090 u14 14) u22 22) u78 78),Z592,Z592⟩,⟨Z1755,(R (R Z6778 u16 16) u64 64),Z1755,Z1755⟩,(R u113 Z2509 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z5671,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1995 u104 104),(R (R Z7331 u16 16) u64 64),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R Z2757 u22 22)⟩,⟨⟨(R Z270 u22 22),(R (R Z4142 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1276 u26 26),Z6176,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2214 43),(R (R Z7646 u88 88) u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z414 1),Z4852,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1468 30),(R (R Z6472 u88 88) u104 104),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2325 109),(R Z7847 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3310⟩,⟨⟨Z618,(R (R Z5133 u14 14) u78 78),Z618,Z618⟩,⟨(R u43 Z1802 43),(R Z6858 u95 95),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2528 49),Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),Z5792,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2048,(R (R Z7370 u16 16) u95 95),Z2048,Z2048⟩,(R Z2809 u23 23)⟩,⟨⟨Z305,(R (R Z4166 u14 14) u78 78),Z305,Z305⟩,⟨(R u90 Z1337 90),(R (R Z6289 u16 16) u64 64),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2234 107),(R Z7680 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z489,(R (R Z4909 u14 14) u78 78),Z489,Z489⟩,⟨Z1576,(R (R Z6628 u64 64) u95 95),Z1576,Z1576⟩,(R u45 (R u43 Z2383 43) 45),Z3328⟩,⟨⟨Z750,(R (R Z5153 u14 14) u78 78),Z750,Z750⟩,⟨Z1853,(R Z6900 u64 64),Z1853,Z1853⟩,(R u49 Z2576 49),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z825 u78 78),(R (R Z5183 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1918 109),(R Z7108 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u60 Z2642 60)⟩,⟨⟨(R u84 Z181 84),Z3881,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1088,(R Z6008 u104 104),Z1088,Z1088⟩,⟨Z2069,(R Z7395 u16 16),Z2069,Z2069⟩,Z2841⟩,⟨⟨(R u87 Z345 87),Z4539,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1385,Z6388,Z1385,Z1385⟩,⟨(R u107 Z2270 107),(R (R Z7803 u95 95) u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u107 Z558 107),Z5042,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z6715 u16 16),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,(R Z2485 u104 104),Z3432⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z906 u20 20) u22 22),Z5297,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1969,(R Z7291 u64 64),Z1969,Z1969⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4052 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R Z6108 u16 16),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2196,Z7484,Z2196,Z2196⟩,Z2871⟩,⟨⟨(R Z378 u16 16),(R (R Z4760 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1440 90),Z6438,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2312 45),(R Z7832 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3237⟩,⟨⟨Z602,(R (R (R Z5094 u14 14) u22 22) u78 78),Z602,Z602⟩,⟨Z1770,(R Z6800 u104 104),Z1770,Z1770⟩,(R u113 Z2513 113),Z3495⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨(R u87 (R u84 Z969 84) 87),Z5716,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z2017,(R (R (R Z7337 u16 16) u88 88) u104 104),Z2017,Z2017⟩,Z2773⟩,⟨⟨Z276,(R (R Z4148 u14 14) u78 78),Z276,Z276⟩,⟨(R u90 Z1283 90),Z6208,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2221 43),(R (R (R Z7661 u88 88) u95 95) u104 104),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2942⟩,⟨⟨(R u65 Z440 65),Z4868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1509,(R Z6488 u88 88),Z1509,Z1509⟩,⟨Z2329,(R Z7852 u64 64),Z2329,Z2329⟩,(R Z3315 u124 124)⟩,⟨⟨(R u109 Z657 109),(R (R Z5139 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1819 107),(R Z6863 u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2532 49),Z3560⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R (R u84 Z1036 84) u88 88),Z5807,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2053,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2053,Z2053⟩,Z2815⟩,⟨⟨(R Z324 u23 23),(R (R Z4172 u14 14) u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1347 90),Z6300,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2238 107),(R (R Z7686 u64 64) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u90 Z501 90),(R (R Z4913 u14 14) u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1584,(R Z6653 u104 104),Z1584,Z1584⟩,(R u109 (R u107 Z2409 107) 109),Z3352⟩,⟨⟨Z772,(R (R Z5159 u14 14) u78 78),Z772,Z772⟩,⟨Z1862,(R Z6940 u104 104),Z1862,Z1862⟩,(R u49 Z2587 49),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z829 u78 78),(R Z5214 u22 22),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1936 109),(R (R Z7151 u64 64) u95 95),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u84 Z2661 84)⟩,⟨⟨Z185,Z3885,Z185,Z185⟩,⟨Z1131,Z6024,Z1131,Z1131⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7427 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2847⟩,⟨⟨Z354,Z4600,Z354,Z354⟩,⟨(R Z1407 u95 95),Z6406,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2277 107),(R Z7808 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z573,(R (R Z5063 u14 14) u78 78),Z573,Z573⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6736 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2492 49),Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z5494 u22 22),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1986,(R (R Z7306 u16 16) u64 64),Z1986,Z1986⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z232 65),Z4092,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(R Z6124 u88 88),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨Z2202,(R Z7565 u64 64),Z2202,Z2202⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z384,(R (R Z4764 u14 14) u78 78),Z384,Z384⟩,⟨Z1445,(R Z6446 u64 64),Z1445,Z1445⟩,⟨(R u109 Z2316 109),(R (R Z7836 u64 64) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3258⟩,⟨⟨Z609,(R (R (R Z5098 u14 14) u22 22) u78 78),Z609,Z609⟩,⟨Z1775,(R Z6824 u88 88),Z1775,Z1775⟩,(R u113 Z2517 113),Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z980 87),Z5732,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2022,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2022,Z2022⟩,(R Z2782 u126 126)⟩,⟨⟨Z286,(R (R Z4152 u14 14) u78 78),Z286,Z286⟩,⟨(R u90 Z1290 90),(R Z6242 u16 16),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2225 43),(R Z7669 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z459,Z4876,Z459,Z459⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z6545 u104 104),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u45 Z2334 45),Z3319⟩,⟨⟨(R u109 Z664 109),(R (R Z5143 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1837,(R Z6872 u104 104),Z1837,Z1837⟩,(R u113 Z2552 113),Z3578⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5843,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2057,(R Z7380 u16 16),Z2057,Z2057⟩,(R u87 Z2820 87)⟩,⟨⟨Z330,(R Z4194 u22 22),Z330,Z330⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z6325 u104 104),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2242,(R (R Z7742 u95 95) u104 104),Z2242,Z2242⟩,(R u60 Z3061 60)⟩,⟨⟨(R u43 Z519 43),(R (R Z4917 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1625,(R Z6660 u104 104),Z1625,Z1625⟩,Z2435,Z3376⟩,⟨⟨(R Z776 u95 95),(R (R Z5165 u14 14) u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1877,(R (R Z6981 u64 64) u88 88),Z1877,Z1877⟩,(R u113 Z2602 113),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z812,(R (R Z5172 u14 14) u78 78),Z812,Z812⟩,⟨(R Z1886 u104 104),(R (R Z7026 u64 64) u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u84 Z173 84),Z3868,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u87 Z1070 87),Z5972,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2062,(R (R Z7385 u16 16) u104 104),Z2062,Z2062⟩,(R u87 Z2828 87)⟩,⟨⟨Z335,(R Z4336 u22 22),Z335,Z335⟩,⟨Z1360,Z6344,Z1360,Z1360⟩,⟨(R u43 Z2247 43),Z7763,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u60 Z3076 60)⟩,⟨⟨(R u107 Z545 107),(R Z4961 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6677,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R (R Z2460 u16 16) u64 64),Z3395⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5251,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1955,(R (R Z7162 u64 64) u104 104),Z1955,Z1955⟩,(R Z2675 u124 124)⟩,⟨⟨(R u1 Z195 1),(R Z3992 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z6050,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7468 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2859⟩,⟨⟨Z363,(R (R Z4733 u14 14) u78 78),Z363,Z363⟩,⟨(R Z1412 u95 95),Z6422,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2304 45),(R Z7821 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨Z589,(R (R Z5068 u14 14) u78 78),Z589,Z589⟩,⟨Z1748,(R (R Z6771 u16 16) u95 95),Z1748,Z1748⟩,(R u113 Z2506 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z5659,Z936,Z936⟩,⟨(R Z1991 u104 104),(R Z7321 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u62 Z2745 62)⟩,⟨⟨Z247,(R (R (R Z4131 u14 14) u22 22) u78 78),Z247,Z247⟩,⟨(R (R Z1227 u20 20) u22 22),Z6152,(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨(R u43 Z2210 43),(R (R Z7622 u64 64) u104 104),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u49 Z2908 49)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4812 u22 22),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u84 Z1456 84),(R Z6468 u88 88),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2322 109),(R (R Z7842 u64 64) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3298⟩,⟨⟨Z615,(R (R Z5130 u14 14) u78 78),Z615,Z615⟩,⟨Z1782,(R Z6842 u104 104),Z1782,Z1782⟩,(R u49 Z2523 49),Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1023 84),Z5767,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z2044 u104 104),(R (R Z7356 u16 16) u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2789⟩,⟨⟨Z296,(R (R Z4160 u14 14) u78 78),Z296,Z296⟩,⟨Z1306,(R (R Z6272 u16 16) u104 104),Z1306,Z1306⟩,⟨(R u107 Z2230 107),(R (R (R Z7677 u64 64) u88 88) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4894,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u30 (R (R (R Z1540 u14 14) u22 22) u26 26) 30),(R (R Z6608 u95 95) u104 104),(R u30 (R (R (R Z1540 u14 14) u22 22) u26 26) 30),(R u30 (R (R (R Z1540 u14 14) u22 22) u26 26) 30)⟩,(R u109 Z2360 109),Z3324⟩,⟨⟨(R Z747 u16 16),(R (R Z5150 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1847,(R Z6885 u16 16),Z1847,Z1847⟩,(R u113 Z2557 113),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z822,(R (R Z5178 u14 14) u78 78),Z822,Z822⟩,⟨Z1890,(R (R Z7062 u16 16) u104 104),Z1890,Z1890⟩,Z2628⟩,⟨⟨Z178,Z3876,Z178,Z178⟩,⟨Z1077,(R Z6000 u95 95),Z1077,Z1077⟩,⟨Z2066,(R Z7392 u16 16),Z2066,Z2066⟩,(R u87 Z2833 87)⟩,⟨⟨(R u87 Z342 87),Z4512,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1371,(R Z6356 u88 88),Z1371,Z1371⟩,⟨(R u43 Z2251 43),(R (R Z7797 u95 95) u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u107 Z554 107),Z5015,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1674 u94 94) u95 95),Z6696,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R Z2482 u104 104),Z3417⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z883,Z5261,Z883,Z883⟩,⟨Z1965,(R Z7280 u104 104),Z1965,Z1965⟩,(R u49 Z2694 49)⟩,⟨⟨(R u1 Z211 1),Z4020,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1187 87),Z6092,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2177,(R Z7477 u104 104),Z2177,Z2177⟩,(R Z2866 u64 64)⟩,⟨⟨Z372,(R (R Z4757 u14 14) u78 78),Z372,Z372⟩,⟨(R u60 Z1423 60),Z6430,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2309 45),Z7828,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z593,(R (R (R Z5091 u14 14) u22 22) u78 78),Z593,Z593⟩,⟨Z1756,(R Z6785 u95 95),Z1756,Z1756⟩,(R u113 Z2510 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z960 u20 20),Z5692,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1996,(R (R Z7333 u16 16) u88 88),Z1996,Z1996⟩,Z2764⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4144 u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1278 u26 26),Z6182,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2216 43),(R Z7648 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u1 Z420 1),Z4853,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1469 30),(R Z6476 u88 88),(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u109 Z2326 109),(R Z7848 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u45 Z631 45),(R (R Z5134 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1807,(R Z6859 u95 95),Z1807,Z1807⟩,(R u49 Z2529 49),Z3555⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),Z5797,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2050,(R (R (R Z7371 u16 16) u95 95) u104 104),Z2050,Z2050⟩,(R Z2810 u23 23)⟩,⟨⟨Z309,(R (R Z4167 u14 14) u78 78),Z309,Z309⟩,⟨(R u90 Z1341 90),(R (R Z6292 u16 16) u64 64),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2235 107),(R (R Z7681 u64 64) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u90 Z495 90),(R (R Z4910 u14 14) u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1578,(R Z6629 u104 104),Z1578,Z1578⟩,(R u45 (R u43 Z2393 43) 45),Z3337⟩,⟨⟨Z751,(R (R Z5156 u14 14) u78 78),Z751,Z751⟩,⟨Z1856,(R (R Z6920 u16 16) u88 88),Z1856,Z1856⟩,(R u49 Z2577 49),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z826 u78 78),(R (R Z5186 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1924 109),(R Z7111 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u60 Z2645 60)⟩,⟨⟨Z182,Z3882,Z182,Z182⟩,⟨Z1093,Z6012,Z1093,Z1093⟩,⟨Z2074,(R (R Z7396 u16 16) u64 64),Z2074,Z2074⟩,Z2843⟩,⟨⟨(R u87 Z346 87),Z4576,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1386,Z6392,Z1386,Z1386⟩,⟨(R u107 Z2272 107),(R (R Z7804 u95 95) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z559,(R (R (R Z5058 u14 14) u22 22) u78 78),Z559,Z559⟩,⟨Z1678,(R Z6719 u88 88),Z1678,Z1678⟩,(R Z2486 u104 104),Z3433⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 (R u84 Z920 84) 90),Z5302,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1975,(R Z7292 u64 64),Z1975,Z1975⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z226 65),(R Z4064 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),Z6112,(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2198,(R Z7485 u64 64),Z2198,Z2198⟩,Z2877⟩,⟨⟨(R Z379 u16 16),(R (R Z4761 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6440,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u109 Z2313 109),(R Z7833 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3238⟩,⟨⟨Z603,(R (R (R Z5095 u14 14) u22 22) u78 78),Z603,Z603⟩,⟨Z1771,(R Z6812 u104 104),Z1771,Z1771⟩,(R u113 Z2514 113),Z3496⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨(R u84 Z970 84),Z5718,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2018,(R (R Z7338 u16 16) u88 88),Z2018,Z2018⟩,Z2776⟩,⟨⟨Z277,(R (R Z4149 u14 14) u78 78),Z277,Z277⟩,⟨(R u90 Z1284 90),Z6216,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2222 43),(R (R (R Z7666 u64 64) u88 88) u95 95),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2946⟩,⟨⟨(R u65 Z446 65),Z4869,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R (R Z6492 u64 64) u88 88),Z1510,Z1510⟩,(R u45 Z2330 45),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u109 Z659 109),(R (R Z5140 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1827 107),(R Z6869 u104 104),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2549 113),Z3561⟩⟩,⟨⟨⟨Z150,Z3858,Z150,Z150⟩,⟨(R (R u84 Z1037 84) u88 88),Z5818,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2054,(R (R Z7377 u16 16) u104 104),Z2054,Z2054⟩,(R u87 Z2817 87)⟩,⟨⟨(R Z325 u23 23),(R (R Z4176 u14 14) u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u90 Z1348 90),(R Z6304 u88 88),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2239 107),(R (R Z7687 u64 64) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u90 Z505 90),(R (R Z4914 u14 14) u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1585,(R Z6654 u104 104),Z1585,Z1585⟩,(R u109 (R u107 Z2419 107) 109),Z3355⟩,⟨⟨(R Z773 u95 95),(R (R Z5160 u14 14) u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1863,(R Z6975 u88 88),Z1863,Z1863⟩,(R u49 Z2588 49),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5215 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1939,(R Z7152 u104 104),Z1939,Z1939⟩,(R u84 Z2664 84)⟩,⟨⟨(R u84 Z186 84),Z3886,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1140,Z6032,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7428 u88 88) u104 104),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2850⟩,⟨⟨Z356,Z4624,Z356,Z356⟩,⟨(R Z1408 u95 95),Z6410,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R Z2294 u124 124),(R (R Z7811 u64 64) u95 95),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u109 Z3150 109)⟩,⟨⟨Z579,(R (R Z5064 u14 14) u78 78),Z579,Z579⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6740 u95 95),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2495 49),Z3439⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 (R u84 Z924 84) 90),Z5653,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1987,(R (R Z7312 u16 16) u95 95),Z1987,Z1987⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1221,Z6132,Z1221,Z1221⟩,⟨Z2203,(R Z7587 u64 64),Z2203,Z2203⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z390,(R (R Z4767 u14 14) u78 78),Z390,Z390⟩,⟨(R u84 Z1447 84),(R Z6452 u88 88),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2317 109),(R Z7837 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3260 u95 95)⟩,⟨⟨Z610,(R (R (R Z5101 u14 14) u22 22) u78 78),Z610,Z610⟩,⟨Z1778,(R Z6826 u88 88),Z1778,Z1778⟩,(R u113 Z2518 113),Z3506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z982,Z5733,Z982,Z982⟩,⟨Z2035,(R (R Z7345 u16 16) u95 95),Z2035,Z2035⟩,(R Z2784 u126 126)⟩,⟨⟨Z289,(R (R Z4153 u14 14) u78 78),Z289,Z289⟩,⟨Z1292,(R (R Z6248 u16 16) u88 88),Z1292,Z1292⟩,⟨(R u107 Z2226 107),(R (R Z7673 u88 88) u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2982 90)⟩,⟨⟨Z463,Z4878,Z463,Z463⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z6548 u104 104),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u62 (R u45 Z2335 45) 62),Z3320⟩,⟨⟨(R Z665 u78 78),(R (R Z5144 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1838,(R (R Z6873 u64 64) u104 104),Z1838,Z1838⟩,(R u113 Z2553 113),Z3579⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3862,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5903,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2058,(R Z7381 u16 16),Z2058,Z2058⟩,Z2821⟩,⟨⟨Z331,(R Z4196 u22 22),Z331,Z331⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z6328 u104 104),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2243 43),(R Z7755 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u43 Z521 43),(R (R Z4920 u14 14) u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1626 30),(R Z6664 u104 104),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R Z2456 u64 64),Z3378⟩,⟨⟨Z808,(R (R Z5166 u14 14) u78 78),Z808,Z808⟩,⟨Z1879,(R (R Z7015 u64 64) u95 95),Z1879,Z1879⟩,(R u113 Z2603 113),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3674,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z813,(R (R Z5173 u14 14) u78 78),Z813,Z813⟩,⟨Z1887,(R Z7030 u64 64),Z1887,Z1887⟩,(R u113 Z2616 113)⟩,⟨⟨(R u84 Z175 84),Z3873,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1071 87),Z5978,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2063,(R (R Z7386 u16 16) u104 104),Z2063,Z2063⟩,Z2830⟩,⟨⟨(R u87 Z336 87),(R Z4352 u22 22),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1361,(R Z6348 u64 64),Z1361,Z1361⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7764,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u107 Z547 107),Z4991,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1670,Z6680,Z1670,Z1670⟩,Z2474,Z3399⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5252,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,(R Z7171 u64 64),Z1956,Z1956⟩,Z2681⟩,⟨⟨(R u1 Z199 1),Z4005,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1146 u94 94),(R Z6056 u88 88),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2155,Z7469,Z2155,Z2155⟩,(R Z2861 u64 64)⟩,⟨⟨Z365,(R (R Z4751 u14 14) u78 78),Z365,Z365⟩,⟨Z1413,Z6424,Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R (R Z7822 u64 64) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5069 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1749,(R Z6772 u16 16),Z1749,Z1749⟩,(R u113 Z2507 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z5662,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R Z1992 u104 104),(R (R Z7324 u16 16) u95 95),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u62 Z2748 62)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4132 u14 14) u22 22) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1254,Z6156,Z1254,Z1254⟩,⟨(R u43 Z2212 43),(R Z7626 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4838,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1466,(R (R Z6469 u88 88) u104 104),Z1466,Z1466⟩,⟨(R u109 Z2323 109),Z7843,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3299⟩,⟨⟨Z616,(R (R Z5131 u14 14) u78 78),Z616,Z616⟩,⟨Z1784,(R Z6856 u95 95),Z1784,Z1784⟩,(R u49 Z2525 49),Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1024 84),Z5789,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z2046 u104 104),(R Z7360 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2792⟩,⟨⟨(R Z298 u78 78),(R (R Z4164 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1335 90),(R Z6276 u16 16),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2232 107),(R Z7678 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4904 u14 14) u78 78),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1573,(R Z6612 u95 95),Z1573,Z1573⟩,(R (R Z2381 u78 78) u126 126),Z3325⟩,⟨⟨(R Z748 u16 16),(R (R Z5151 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1849,(R Z6889 u88 88),Z1849,Z1849⟩,(R u113 Z2558 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,(R (R Z5179 u14 14) u78 78),Z823,Z823⟩,⟨(R u45 Z1892 45),(R (R Z7067 u16 16) u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u60 Z2633 60)⟩,⟨⟨(R u84 Z179 84),Z3878,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1082 87),(R Z6005 u104 104),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2067,(R Z7393 u16 16),Z2067,Z2067⟩,Z2834⟩,⟨⟨(R u87 Z343 87),Z4529,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1383,(R Z6380 u104 104),Z1383,Z1383⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7798 u95 95),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u107 Z556 107),Z5017,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u95 95),(R Z6708 u64 64),(R (R (R Z1675 u88 88) u94 94) u95 95),(R (R (R Z1675 u88 88) u94 94) u95 95)⟩,(R Z2483 u104 104),Z3418⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z5267,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1966,(R (R Z7282 u64 64) u104 104),Z1966,Z1966⟩,(R u113 Z2708 113)⟩,⟨⟨(R u1 Z213 1),Z4036,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1190 87),Z6096,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2178,(R (R Z7478 u64 64) u104 104),Z2178,Z2178⟩,Z2867⟩,⟨⟨(R Z375 u16 16),(R (R Z4758 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u60 Z1432 60),Z6432,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2310 45),(R Z7829 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z596,(R (R (R Z5092 u14 14) u22 22) u78 78),Z596,Z596⟩,⟨Z1768,(R Z6787 u104 104),Z1768,Z1768⟩,(R u113 Z2511 113),Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 (R u84 Z967 84) 87),Z5693,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z2006,(R (R (R Z7335 u16 16) u88 88) u95 95),Z2006,Z2006⟩,Z2770⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4145 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1279 u26 26),Z6184,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2218 43),(R Z7649 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z434 65),Z4855,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1471 30),(R Z6480 u88 88),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2327 109),(R Z7850 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u45 Z633 45),(R (R Z5137 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1815 107),(R Z6860 u95 95),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2530 49),Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1031 84),Z5798,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2051,(R (R Z7372 u16 16) u95 95),Z2051,Z2051⟩,(R Z2811 u23 23)⟩,⟨⟨Z315,(R (R Z4168 u14 14) u78 78),Z315,Z315⟩,⟨(R u90 Z1342 90),Z6296,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2236 107),(R Z7682 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u90 Z499 90),(R (R Z4911 u14 14) u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1579,Z6640,Z1579,Z1579⟩,(R u45 (R u43 Z2394 43) 45),Z3339⟩,⟨⟨Z752,(R (R Z5157 u14 14) u78 78),Z752,Z752⟩,⟨Z1858,(R (R Z6926 u16 16) u104 104),Z1858,Z1858⟩,(R u49 Z2578 49),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z827 u78 78),(R (R Z5189 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1925 109),(R (R Z7112 u88 88) u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2651 u20 20)⟩,⟨⟨(R u84 Z183 84),Z3883,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1127,Z6016,Z1127,Z1127⟩,⟨Z2075,(R (R Z7397 u16 16) u64 64),Z2075,Z2075⟩,Z2844⟩,⟨⟨Z348,Z4592,Z348,Z348⟩,⟨Z1388,(R Z6402 u88 88),Z1388,Z1388⟩,⟨(R u107 Z2273 107),(R (R Z7806 u95 95) u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z565,(R (R Z5061 u14 14) u78 78),Z565,Z565⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6725 u104 104),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2490 49),Z3434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z921 84),(R Z5450 u22 22),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1976,(R (R Z7299 u16 16) u95 95),Z1976,Z1976⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6118,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2199,(R (R Z7506 u88 88) u104 104),Z2199,Z2199⟩,(R Z2887 u104 104)⟩,⟨⟨Z380,(R (R Z4762 u14 14) u78 78),Z380,Z380⟩,⟨(R u90 Z1442 90),Z6442,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2314 109),(R Z7834 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3239⟩,⟨⟨Z604,(R (R (R Z5096 u14 14) u22 22) u78 78),Z604,Z604⟩,⟨Z1772,(R Z6822 u88 88),Z1772,Z1772⟩,(R u113 Z2515 113),Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z971 84),Z5719,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2020,(R (R Z7339 u16 16) u88 88),Z2020,Z2020⟩,Z2779⟩,⟨⟨Z283,(R (R Z4150 u14 14) u78 78),Z283,Z283⟩,⟨(R u90 Z1286 90),Z6220,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2223 43),(R (R Z7667 u88 88) u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u65 Z449 65),Z4871,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1513 u94 94) u95 95),Z6508,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u45 Z2331 45),Z3317⟩,⟨⟨(R u109 Z660 109),(R (R Z5141 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1828 107),(R Z6870 u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2550 113),Z3572⟩⟩,⟨⟨⟨Z156,Z3859,Z156,Z156⟩,⟨(R (R u84 Z1038 84) u88 88),Z5819,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2055,(R Z7378 u16 16),Z2055,Z2055⟩,Z2818⟩,⟨⟨Z328,(R (R Z4186 u14 14) u78 78),Z328,Z328⟩,⟨(R u90 Z1349 90),(R Z6320 u95 95),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2240 107),(R (R Z7711 u64 64) u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z507 u78 78),(R (R Z4915 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1588,(R Z6655 u104 104),Z1588,Z1588⟩,(R u109 (R u107 Z2420 107) 109),Z3357⟩,⟨⟨(R Z774 u95 95),(R (R Z5161 u14 14) u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1867,(R (R Z6976 u88 88) u104 104),Z1867,Z1867⟩,(R u49 Z2590 49),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5218 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1943,(R Z7158 u104 104),Z1943,Z1943⟩,(R u84 Z2667 84)⟩,⟨⟨(R u84 Z187 84),(R (R Z3902 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1142 u88 88) u94 94),Z6036,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7429 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2852⟩,⟨⟨Z357,Z4628,Z357,Z357⟩,⟨(R Z1409 u95 95),Z6412,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u45 Z2299 45),(R (R Z7816 u64 64) u95 95),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z586 u16 16),(R (R Z5065 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6742 u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2496 49),Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z926 90),Z5654,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1988,(R Z7313 u16 16),Z1988,Z1988⟩,Z2731⟩,⟨⟨(R u65 Z237 65),(R (R Z4124 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R Z6140 u95 95),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2204,(R Z7591 u104 104),Z2204,Z2204⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R Z400 u88 88),(R Z4801 u22 22),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z6456 u88 88),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 Z2319 109),(R Z7838 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3261 u95 95)⟩,⟨⟨Z612,(R (R Z5127 u14 14) u78 78),Z612,Z612⟩,⟨Z1779,(R Z6827 u88 88),Z1779,Z1779⟩,(R u113 Z2520 113),Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1017 84),Z5734,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2038,(R (R Z7352 u16 16) u64 64),Z2038,Z2038⟩,(R Z2785 u126 126)⟩,⟨⟨Z292,(R (R Z4154 u14 14) u78 78),Z292,Z292⟩,⟨Z1293,(R Z6253 u16 16),Z1293,Z1293⟩,⟨(R u107 Z2227 107),(R (R Z7674 u88 88) u104 104),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z474,Z4879,Z474,Z474⟩,⟨(R Z1517 u94 94),(R Z6568 u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u62 (R u45 Z2337 45) 62),Z3321⟩,⟨⟨Z724,(R (R Z5147 u14 14) u78 78),Z724,Z724⟩,⟨Z1840,Z6876,Z1840,Z1840⟩,(R u113 Z2554 113),Z3581⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3863,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5956,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2059,(R (R Z7382 u16 16) u64 64),Z2059,Z2059⟩,(R u87 Z2822 87)⟩,⟨⟨(R u87 Z332 87),Z4224,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z6332,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2244 43),(R Z7757 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u43 Z522 43),Z4931,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1627 30),(R Z6666 u104 104),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R Z2457 u16 16),Z3382⟩,⟨⟨Z809,(R (R Z5167 u14 14) u78 78),Z809,Z809⟩,⟨Z1883,(R Z7022 u104 104),Z1883,Z1883⟩,(R u113 Z2604 113),Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33764 ok33764)

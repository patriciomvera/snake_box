import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33611 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 8560054939110678544396) (lf 90117)) (node (lf 123705863954585) (lf 810727101253877776) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840344261) (lf 9371756724247253647390) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876165) (lf 950350789967396872) (lf 1876165) (lf 1876165))) (node (node (lf 84122371432583) (lf 10939924496) (lf 792714903646765076) (lf 84122371432583)) (node (lf 1400875) (lf 1143997876691763224) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1080976068271767592) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177933) (lf 950363984912433172) (lf 16175177933) (lf 16175177933))) (node (node (lf 113810124972175) (lf 548904) (lf 15973220462) (lf 113810124972175)) (node (lf 105564995944592) (lf 8855446045267516456984) (lf 105564995944592) (lf 105564995944592)) (node (lf 778263) (lf 116561118134336) (lf 778263) (lf 778263)) (node (lf 1876149) (lf 1062965522348212272) (lf 1876149) (lf 1876149))) (node (node (lf 954862087250813060) (lf 1080971125167358006) (lf 8560172049193664806954) (lf 954862087250813060)) (node (lf 66524279119897) (lf 1144014369366392860) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321741) (lf 9371810780636921724982) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 747672308692598792) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3408225) (lf 104463000387596) (lf 1335443)) (node (lf 352291) (lf 9371720687753653223440) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 8265096195010743402526) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 14161084424) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 864780748853870616) (lf 127553281785876) (lf 2885804043)) (node (lf 7315234859) (lf 1143997876691861528) (lf 7315234859) (lf 7315234859)) (node (lf 61028197556239) (lf 123156845821996) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485263) (lf 130856850292846) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175837705) (lf 123158389325864) (lf 8560081973902582349860) (lf 26939175837705)) (node (lf 16308920467) (lf 1116979577059786780) (lf 16308920467) (lf 16308920467)) (node (lf 2023623) (lf 123159127523406) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 130856849883192) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282224791) (lf 1144021520621748288) (lf 8707746005082144538672) (lf 12282224791)) (node (lf 4362444829) (lf 1008918473160097820) (lf 4362444829) (lf 4362444829)) (node (lf 1827023) (lf 7822338327135587500096) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 1044909887320424456) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 87970460336142) (lf 13221568645)) (node (lf 1026915284114751620) (lf 9150404794865009737744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 14227767336) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 116007872626700) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217805837) (lf 1597468) (lf 11141382182) (lf 42334217805837)) (node (lf 130303739125925) (lf 116558433779736) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434573) (lf 8855337969871575646252) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 1062965521542905892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97317584773261) (lf 12215148598) (lf 8707908128071660404772) (lf 97317584773261)) (node (lf 12148056213) (lf 900814488306286620) (lf 12148056213) (lf 12148056213)) (node (lf 14564368585) (lf 7527091336166825705524) (lf 14564368585) (lf 14564368585)) (node (lf 1933532) (lf 15571083368) (lf 1933532) (lf 1933532))) (node (node (lf 7969714099905612644488) (lf 1080987068958376032) (lf 1062953972912341048) (lf 7969714099905612644488)) (node (lf 12819292319) (lf 819741997224230942) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 9372062987713613070400) (lf 876647) (lf 876647)) (node (lf 3309867) (lf 639588118269378572) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 8781713106670514438158) (lf 13355786375)) (node (lf 31339370061863) (lf 9150666003643397701648) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 954863182198259752) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 116008006647822) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046280383705464964) (lf 139651063988252) (lf 104464342564920) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 9150404799263056248856) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843385361) (lf 123157382692916) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506990739632) (lf 14966636582) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 46732801155093) (lf 17047249022) (lf 11140530214) (lf 46732801155093)) (node (lf 1107989974220062870) (lf 17046683676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 679963) (lf 7822320306140008218676) (lf 679963) (lf 679963)) (node (lf 3318163) (lf 81372987424776) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 819734300642738192) (lf 1071984262045827152) (lf 1302559)) (node (lf 106115624206496) (lf 100066161770526) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990819) (lf 9371954907919625748556) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1062937482385784844) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 7231916387398939181068) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 927820693310341136) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 9150404802561591132190) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1004399483054063624) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 864780748316999696) (lf 97866467393556) (lf 110510650499205)) (node (lf 11611234443) (lf 7084261376612771282968) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 1080980466318344232) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 1044957719029415956) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600770206283894702214) (lf 98960543219752) (lf 747687703466000420) (lf 7600770206283894702214)) (node (lf 131954281685136) (lf 9372026936926361485336) (lf 131954281685136) (lf 131954281685136)) (node (lf 103367511432038938879508502) (lf 139650862661696) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023543) (lf 14966718512) (lf 2023543) (lf 2023543))) (node (node (lf 2080563219) (lf 900827140743299136) (lf 11409162282) (lf 2080563219)) (node (lf 66524279021593) (lf 954868679756480540) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241755165) (lf 8265096208204882935862) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 91268592222216) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3514795) (lf 1044912086343876620) (lf 872488965)) (node (lf 1400995) (lf 109960827043856) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 9150593953745941037086) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 1004384090159480844) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 954870333587488792) (lf 765702107344224292) (lf 13624254603)) (node (lf 59926672416805) (lf 7379472332187444281368) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 6715425585324827770924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796814) (lf 1004393987374891044) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10035389073414974177288) (lf 136352529055784) (lf 801730897383931940) (lf 10035389073414974177288)) (node (lf 31339638579237) (lf 100059182333980) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 123159530176596) (lf 1777753) (lf 1777753)) (node (lf 1693419988264484952) (lf 14161526846) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 1071953475720052784) (lf 31337759285257)) (node (lf 173726327210012) (lf 954876376337989660) (lf 173726327210012) (lf 173726327210012)) (node (lf 12986944728738600517712) (lf 7822347334334842257472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 8707745983091911983112) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 10738581518) (lf 11074183301)) (node (lf 10847144912192706764834) (lf 8265006115321614434320) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527527676485861384) (lf 17046683688) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 1071972719187050508) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 81000834017453136398098442) (lf 105564055535644) (lf 1044928582776586282) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 139648178307096) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523123217) (lf 9150539918246993887276) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488510992432) (lf 14966620196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 792721505079378060) (lf 12886237248) (lf 129753378816036) (lf 792721505079378060)) (node (lf 31339772796967) (lf 1116987273641295900) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950553) (lf 8855256909476329340980) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544365527102) (lf 15973736558) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 972865490711117960) (lf 684626310076760080) (lf 127550328799288) (lf 972865490711117960)) (node (lf 1144019871287656606) (lf 1116979577059868702) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925349) (lf 8265069196502723313736) (lf 1925349) (lf 1925349)) (node (lf 3260721) (lf 6124985642184786214924) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 792721505279934484) (lf 11208417415)) (node (lf 57728185999399) (lf 83565568294936) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 1144014369366392872) (lf 13758980235) (lf 13758980235)) (node (lf 13429734148749317144620) (lf 1044957718626762766) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1171471) (lf 13087522846) (lf 1044939577892864062) (lf 1171471)) (node (lf 62125695639569) (lf 8265006119719660945432) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728707) (lf 105565330604086) (lf 1728707) (lf 1728707)) (node (lf 2040051) (lf 122606955659306) (lf 2040051) (lf 2040051))) (node (node (lf 83418980840614172431630340) (lf 864790095440904244) (lf 11140726822) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 918833285130780700) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827037) (lf 9150539922645040398388) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 87970057486344) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613777367054) (lf 927820693310242832) (lf 15972810832) (lf 10551960982613777367054)) (node (lf 581699) (lf 113260301500446) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 9150593983432754987092) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 6493992581253686394892) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 8781442889593360089100) (lf 1335429)) (node (lf 864779649745617040) (lf 1116971880478474256) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7822338331541218279556) (lf 7822284265248361283614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 1004407179635572744) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 1008913528579162128) (lf 1062930883168108564) (lf 7379382255801213173892)) (node (lf 1417261) (lf 9150296712871999160344) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1144037459110920232) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574799) (lf 14966489108) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394254614662) (lf 107215269134376) (lf 91270471270436) (lf 927828394254614662)) (node (lf 11289920812058490978322) (lf 810734797835190300) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023641) (lf 136352864600136) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 14161428530) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691175943) (lf 954868685058244672) (lf 130853293113386) (lf 3691175943)) (node (lf 12819194011) (lf 918844280247222300) (lf 12819194011) (lf 12819194011)) (node (lf 14832804045) (lf 9372062982216054931510) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 8560054936911655288840) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3228003) (lf 8707908114877520871436) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 131951059927056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 11543085096) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642281) (lf 1004392886252634124) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 1080971123154092056) (lf 90170691551268) (lf 11476885643)) (node (lf 3020201997) (lf 9150359763266782461976) (lf 3020201997) (lf 3020201997)) (node (lf 131405532717199) (lf 8264952087519248678956) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 90165523972132) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 810742501865848876) (lf 1044925280483213348) (lf 79724190736521)) (node (lf 29140480991253) (lf 116553870016540) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385241) (lf 131956428636256) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543862660726840) (lf 127558314950736) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10330573028832560988168) (lf 954875284275494988) (lf 127555160834096) (lf 10330573028832560988168)) (node (lf 69823350956063) (lf 1008922871206674460) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457315920) (lf 8265096213702441074752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 8781695088973470040072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3375481) (lf 792711605111881742) (lf 1006706695)) (node (lf 100066766635142) (lf 8855337954478412857360) (lf 100066766635142) (lf 100066766635142)) (node (lf 119310502109321) (lf 918833285130780712) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 950340894765252622) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 113254932439068) (lf 96767761121328) (lf 112709673787531)) (node (lf 8707655931444491223180) (lf 7822230218754297856024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 9150666019036560490540) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107185) (lf 122606687027238) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422724115) (lf 13691805772) (lf 792724797640802342) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 12885426204) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711884953) (lf 7527136372163099492404) (lf 16711884953) (lf 16711884953)) (node (lf 140204243140798) (lf 6493884492663606050824) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2080595979) (lf 7822104113566684741648) (lf 15838576696) (lf 2080595979)) (node (lf 35738356228145) (lf 6715389548831227346974) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 9150539933640156676168) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 738678309214519308) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133852209157) (lf 13086556195) (lf 10738630676) (lf 40133852209157)) (node (lf 57727649128485) (lf 819738698689249304) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 954868679756480552) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 122606285127700) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789794823) (lf 900827138461597726) (lf 13154648132) (lf 43432789794823)) (node (lf 11216124826914660876304) (lf 8855337958876459368472) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544200349672429731908) (lf 116560447045686) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16309199029) (lf 14966669354) (lf 16309199029) (lf 16309199029))) (node (node (lf 99516071190661) (lf 1008913530995081268) (lf 792726998274670634) (lf 99516071190661)) (node (lf 31339772715033) (lf 1144013269854748700) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 9150666023434607001652) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 6272631650169745866760) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282383) (lf 1143993478645252112) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 136350046027806) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 9372026976508780085344) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 8707601870102859120652) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 882782497342423052) (lf 1335431)) (node (lf 8265006124671624741008) (lf 7379472327789397770256) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 9150485867354883948574) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1044957718224109576) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803498022609028) (lf 107212584484888) (lf 882786896194338836) (lf 900803498022609028)) (node (lf 3020251173) (lf 864774695634141208) (lf 3020251173) (lf 3020251173)) (node (lf 8707854107422429315212) (lf 100067101294636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090831) (lf 122607358967856) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44531361898509) (lf 112163272884264) (lf 8707628904894762926116) (lf 44531361898509)) (node (lf 12148170899) (lf 927828389891653660) (lf 12148170899) (lf 12148170899)) (node (lf 1728663) (lf 131955086458956) (lf 1728663) (lf 1728663)) (node (lf 16712130743) (lf 127557509644344) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 1080969474624847936) (lf 1062946276330897456) (lf 12282175639)) (node (lf 11946770586) (lf 1117002666804314140) (lf 11946770586) (lf 11946770586)) (node (lf 778319) (lf 8265042170506912530496) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 792708306576998408) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 130851279847436) (lf 4630814725)) (node (lf 99517413499013) (lf 7084360451406527102992) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 12885426216) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 122604942196748) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 24740957921293) (lf 107212987154460) (lf 11007164452) (lf 24740957921293)) (node (lf 97318390292645) (lf 105563317338136) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998018190) (lf 7527091331768779194412) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856913489) (lf 1004407181514620964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97316511015049) (lf 1144021519279570988) (lf 1044925280483409956) (lf 97316511015049)) (node (lf 3557072917) (lf 139646432772124) (lf 3557072917) (lf 3557072917)) (node (lf 8120901705) (lf 139654083887216) (lf 8120901705) (lf 8120901705)) (node (lf 136905708339416) (lf 1728592) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 88520954912905) (lf 1008922877850550356) (lf 97861904039986) (lf 88520954912905)) (node (lf 17114341567) (lf 1080987063388209180) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095008) (lf 8855446067257749012544) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162411) (lf 130851011411976) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 3473785) (lf 882783597659455502) (lf 4764852231)) (node (lf 26940786663461) (lf 9150512881256066826256) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044945627757707400) (lf 1116991671687872552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 950350790370050062) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 123158389325852) (lf 1071953479075741744) (lf 112711552868493)) (node (lf 1450033) (lf 7084369463003828371480) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 109963242962996) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919587504) (lf 1044957720237375526) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 15033983072) (lf 96768163708966) (lf 1220629)) (node (lf 855784546461073558) (lf 14227767324) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007709) (lf 8855301945472603127860) (lf 1007709) (lf 1007709)) (node (lf 3227907) (lf 720654014831771656) (lf 3227907) (lf 3227907))) (node (node (lf 1269907) (lf 711647907975233552) (lf 127556503011396) (lf 1269907)) (node (lf 106115624206496) (lf 8855211861385427648542) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990891) (lf 8855365009061525962828) (lf 1990891) (lf 1990891)) (node (lf 3195197) (lf 87970325921804) (lf 3195197) (lf 3195197)))) (node (node (node (lf 40134926082057) (lf 107212047613968) (lf 747678905762365460) (lf 40134926082057)) (node (lf 31339370061833) (lf 927825091356753944) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 1144019866924613672) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 950356288330924052) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365067) (lf 1144003926154002462) (lf 1062977066146562152) (lf 87420906365067)) (node (lf 106114751766673) (lf 8265096191712208519192) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117540287063797563540) (lf 139650191573046) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16711983317) (lf 122607358115888) (lf 16711983317) (lf 16711983317))) (node (node (lf 810731505810817156) (lf 878307492667850806) (lf 97867943788586) (lf 810731505810817156)) (node (lf 35737953542169) (lf 927841584031383580) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 7822284278442500816950) (lf 1663131) (lf 1663131)) (node (lf 3375377) (lf 8707601867903835865096) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843072142) (lf 8264852992934283558928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55531042086981) (lf 7527082316872943042590) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 950340894362599432) (lf 15638241445) (lf 15638241445)) (node (lf 3457353) (lf 8707610877302113878028) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 8707628891700623392780) (lf 155653)) (node (lf 106113677910161) (lf 819734300642836496) (lf 106113677910161) (lf 106113677910161)) (node (lf 112713432342661) (lf 7527091324072197799966) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876133) (lf 1004393985495842824) (lf 1876133) (lf 1876133))) (node (node (lf 110510650499207) (lf 13087408144) (lf 96766955749396) (lf 110510650499207)) (node (lf 1342130966025822242) (lf 711652306692849688) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 130305886871749) (lf 1117004865827602472) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177901) (lf 1004407180440879124) (lf 16175177901) (lf 16175177901))) (node (node (lf 113810124955787) (lf 1597480) (lf 6272640672762163413028) (lf 113810124955787)) (node (lf 131954281685164) (lf 9150593950447406153752) (lf 131954281685164) (lf 131954281685164)) (node (lf 974919) (lf 123158187999296) (lf 974919) (lf 974919)) (node (lf 1745077) (lf 1062972119417978928) (lf 1745077) (lf 1745077))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 107763548586026) (lf 1237015)) (node (lf 35737953443865) (lf 900825483422728220) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321693) (lf 7822320307239519846454) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 8560036922513145774088) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3440993) (lf 882782498147827724) (lf 1597587)) (node (lf 417827) (lf 98965710602256) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 8855392005370522796062) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 14966390792) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 878307490654584856) (lf 8781713109969049321492) (lf 9597722763)) (node (lf 59926403964941) (lf 94568200896536) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197523471) (lf 131952938975276) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452495) (lf 1728672) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361882121) (lf 131948911853603) (lf 8707655926492527198244) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 1144001175226662940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1630359) (lf 131955220676686) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 1826872) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 918844288233209928) (lf 107763951239216) (lf 12282159239)) (node (lf 3557138461) (lf 1080976068271767580) (lf 3557138461) (lf 3557138461)) (node (lf 2089183) (lf 8265060184905422045248) (lf 2089183) (lf 2089183)) (node (lf 3522847) (lf 1062924286098341896) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 1044923084010487822) (lf 10000375941)) (node (lf 1026919682161262724) (lf 7379562399781945344016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135164195684672269221896) (lf 15033172008) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803273) (lf 1044957718492545036) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 80999653353768227677749252) (lf 107214463729692) (lf 792727003643379754) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 123155503644696) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 9150485875051465343020) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722499121) (lf 1062972118612672548) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 97317584773257) (lf 12214362166) (lf 8781695104366632828964) (lf 97317584773257)) (node (lf 99517749035156) (lf 918828887084204060) (lf 99517749035156) (lf 99517749035156)) (node (lf 16711885013) (lf 7600878312461798129716) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 1071986468652433516) (lf 2089087) (lf 2089087))) (node (node (lf 972865490711134356) (lf 1144037463741677664) (lf 12751192120) (lf 972865490711134356)) (node (lf 17114325175) (lf 900806791724859422) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 7600977402648716738632) (lf 942187) (lf 942187)) (node (lf 3178801) (lf 78074720927756) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 130851414065166) (lf 10134610055)) (node (lf 26940786663433) (lf 9372026932528314974224) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 1008906378532012072) (lf 5302231115) (lf 5302231115)) (node (lf 1071986469458493610) (lf 122605076414478) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 918828891648401546) (lf 107212987236382) (lf 127554087092280) (lf 918828891648401546)) (node (lf 62125695672337) (lf 9371765728147973521432) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 131953475846196) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 1004399485335765034) (lf 1990771) (lf 1990771))) (node (node (lf 46731190509573) (lf 819754091852234787) (lf 8560172046994641551398) (lf 46731190509573)) (node (lf 35737953558581) (lf 819754091852234780) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007691) (lf 8855337974269622157364) (lf 1007691) (lf 1007691)) (node (lf 3326211) (lf 738678308946083848) (lf 3326211) (lf 3326211))) (node (node (lf 10551960965571011592206) (lf 864770297587531792) (lf 15570108496) (lf 10551960965571011592206)) (node (lf 12953452704) (lf 105563719991326) (lf 12953452704) (lf 12953452704)) (node (lf 8929278100447367282850) (lf 9150666036628746534988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 10738565132) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 792710505600253964) (lf 1106053)) (node (lf 123705863905425) (lf 954842291477217296) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 9371765731446508404766) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 1004400582565707784) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 878307490117713936) (lf 882786895388934164) (lf 110511187370117)) (node (lf 15772000427) (lf 7379409281792660979736) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 1117009263874179112) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 1062965520469164052) (lf 15906480301) (lf 15906480301))) (node (node (lf 927820697673220230) (lf 107214463729704) (lf 8560036937906308562980) (lf 927820697673220230)) (node (lf 1466419) (lf 9372062965723380514840) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 112163608428616) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 116010422566962) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691175955) (lf 918839888039215168) (lf 8707908131370195288106) (lf 3691175955)) (node (lf 94298575369917379513745432) (lf 1008911876090232860) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101305045) (lf 9150539923744552026166) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 6494019600652427411464) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1062926485121794060) (lf 1409359877)) (node (lf 1466531) (lf 112159850332176) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 9150666011339979096094) (lf 15503777927) (lf 15503777927)) (node (lf 66527500755017) (lf 116009215295500) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403045515) (lf 1008913529116033048) (lf 792723705108496420) (lf 10403045515)) (node (lf 3288702989) (lf 7527046284777389129752) (lf 3288702989) (lf 3288702989)) (node (lf 100949364644900102929432590) (lf 7379508371979579588652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788374734) (lf 1004396186398179364) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10035389090457605750796) (lf 139651063988264) (lf 801730898994544676) (lf 10035389090457605750796)) (node (lf 31339638579221) (lf 105557411561500) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 131955623329876) (lf 6510288981) (lf 6510288981)) (node (lf 1693419988264484920) (lf 14966833214) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10330428896601853558792) (lf 1080973874818842696) (lf 11811815472) (lf 10330428896601853558792)) (node (lf 1564735) (lf 1008919572671741980) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 8265069192104676802624) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260709) (lf 1044909887320621064) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 6272631653468280750094) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 8855301925681393827856) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 819754091852234792) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 1071979316256817164) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000834017453136196747268) (lf 107215269134364) (lf 1062942981286101034) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 6715425574329711493144) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 9371900847131911159852) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488242360368) (lf 950356289538883622) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 792721505079378056) (lf 12885450816) (lf 130852890460196) (lf 792721505079378056)) (node (lf 34638441930791) (lf 1144008871808172060) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272217) (lf 9150404814656219037748) (lf 15101272217) (lf 15101272217)) (node (lf 14093884494345342271550) (lf 5239505895649074839560) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1269787) (lf 5829855753602429288464) (lf 129749620490296) (lf 1269787)) (node (lf 1581121) (lf 1144001175226744862) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 8855365006862502707272) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 6493920523659648335884) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 801728704534691860) (lf 13356032135)) (node (lf 57727112241161) (lf 774702701744455704) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 900825483422728232) (lf 15772278987) (lf 15772278987)) (node (lf 110016382146554406048989228) (lf 1071979316391034894) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43431850270731) (lf 878300893987373086) (lf 12751994942) (lf 43431850270731)) (node (lf 62126769446929) (lf 9150449835259330035736) (lf 62126769446929) (lf 62126769446929)) (node (lf 1990867) (lf 109963377180726) (lf 1990867) (lf 1990867)) (node (lf 16712097973) (lf 1044957720505810986) (lf 16712097973) (lf 16712097973))) (node (node (lf 99516071190675) (lf 864790088998453300) (lf 8707908129171172032550) (lf 99516071190675)) (node (lf 35737953558569) (lf 954862082686615580) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 9371900851529957670964) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 1044923083607834632) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615247) (lf 1008885487810871312) (lf 8781713156148537688168) (lf 88521357615247)) (node (lf 1614019) (lf 116558836432926) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 9150666041026793046100) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 738667308461096972) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 96766418878476) (lf 1597573)) (node (lf 1008894837821472912) (lf 1143993478645350416) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 8265006123018195828766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 950367282642059272) (lf 6912794663) (lf 6912794663))) (node (node (lf 900799099506311300) (lf 1080971122617221136) (lf 1071938082557067284) (lf 900799099506311300)) (node (lf 26941055131685) (lf 9371657641756916432920) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1117024657037197352) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324303) (lf 122606553661476) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 109964249595944) (lf 6494019616045590200356) (lf 1187857)) (node (lf 11289920813158002606098) (lf 819741997224149020) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777815) (lf 113263388508236) (lf 1777815) (lf 1777815)) (node (lf 16712130803) (lf 122608297689144) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 954870336271843392) (lf 801737496064311344) (lf 10268893331)) (node (lf 12752142506) (lf 927851479636181020) (lf 12752142506) (lf 12752142506)) (node (lf 1810645) (lf 7527172407557188288576) (lf 1810645) (lf 1810645)) (node (lf 3391773) (lf 93467615510536) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 127552744914956) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 136349106503696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259987013) (lf 1116987273641295912) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 1004393985764278284) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 1116999920173121560) (lf 1044925284241702948) (lf 13624500363)) (node (lf 7315234853) (lf 9371720692151699734552) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998051014) (lf 9150395803058917769260) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 116009483042852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417992845) (lf 878300894926897196) (lf 1062939679261130788) (lf 88520417992845)) (node (lf 3825639461) (lf 123151745089564) (lf 3825639461) (lf 3825639461)) (node (lf 6510288969) (lf 136354475212896) (lf 6510288969) (lf 6510288969)) (node (lf 1693419987324829752) (lf 129757338239056) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10330573028832560971784) (lf 1008918479804039244) (lf 8781713125362212110384) (lf 10330573028832560971784)) (node (lf 69823216672799) (lf 1080980466318344220) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958095064) (lf 8855392024062220468288) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211559) (lf 127552476479496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 8707655914397899292686) (lf 2617319431)) (node (lf 126456052375714) (lf 9150485859658302554128) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595131529) (lf 954862082686615592) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 122606285078542) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835723) (lf 116559171977244) (lf 96767761317936) (lf 112711552835723)) (node (lf 1062946280693907596) (lf 8264952076524132401176) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418185) (lf 9372062976718496792620) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074417) (lf 1004407181648838694) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 13826023502) (lf 792724799251415078) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 13422362652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9150593986187708924056) (lf 7600923348458071916596) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 140203706269886) (lf 7231754255613330292744) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10671579283) (lf 8264825971336519286800) (lf 12751339582) (lf 10671579283)) (node (lf 4362543153) (lf 7379472335485979164702) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 9371900862525073948744) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 747685508469276684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 1597475) (lf 738671706507608084) (lf 22541666230281)) (node (lf 31338833158153) (lf 864774695634042904) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 1008911876090232872) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 950349691261059092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961376916589078724614) (lf 918841536971112478) (lf 127554087092304) (lf 9961376916589078724614)) (node (lf 11216124835161333661712) (lf 9150485864056349065240) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762089264516544363790356) (lf 123157516910646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2040037) (lf 950357389721616432) (lf 2040037) (lf 2040037))) (node (node (lf 117108257235077) (lf 1116999922052169780) (lf 8560081977201117233194) (lf 117108257235077)) (node (lf 66524279136297) (lf 864791188308672540) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826971) (lf 7379562420672666271798) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 6493992579054663139336) (lf 3293453) (lf 3293453))) (node (node (lf 8191075032088930599054) (lf 6346391609265000529936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 139648580960286) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 950336496316022792) (lf 15906709733) (lf 15906709733)) (node (lf 3342663) (lf 90169349013516) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 76971183112204) (lf 1597575)) (node (lf 1008911880453030032) (lf 8264916043329066860560) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5302198343) (lf 9371846796239801221150) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 1062965519663857672) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 107212584583192) (lf 107762072190996) (lf 1138699)) (node (lf 24741897609229) (lf 954846689523728408) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 105564659515436) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735783) (lf 14966587448) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175854089) (lf 116553870016547) (lf 93469494558756) (lf 26939175854089)) (node (lf 16308936883) (lf 954849988058529820) (lf 16308936883) (lf 16308936883)) (node (lf 1827015) (lf 136353133035596) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 127558314950712) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 1080971125838446656) (lf 11811618864) (lf 10671546515)) (node (lf 104465551409306) (lf 1144024264971190300) (lf 104465551409306) (lf 104465551409306)) (node (lf 1040479) (lf 8855337980866691924032) (lf 1040479) (lf 1040479)) (node (lf 3408159) (lf 8560081958509419560968) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 8707529813608332689422) (lf 9463472261)) (node (lf 125906229502117) (lf 9371756716550672252944) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 13422362664) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 1004407179904008204) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143965709) (lf 13086556188) (lf 792724804620124198) (lf 42333143965709)) (node (lf 97318390292621) (lf 109961363914776) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092016033906830) (lf 8264961094718503436332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 950367284521107492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 97317584773263) (lf 12080930868) (lf 1062939679261327396) (lf 97317584773263)) (node (lf 99517816152213) (lf 11543085084) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 139654620758136) (lf 5973286937) (lf 5973286937)) (node (lf 8523833459) (lf 1826896) (lf 8523833459) (lf 8523833459))) (node (node (lf 119307280490633) (lf 1080980471888609364) (lf 11945836594) (lf 119307280490633)) (node (lf 106115691372703) (lf 1144046255204073500) (lf 106115691372703) (lf 106115691372703)) (node (lf 843877) (lf 9150593972437638709312) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 720654015100207116) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 8707745986390446866446) (lf 9597689991)) (node (lf 31338833174565) (lf 9150539902853831098384) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 1144013269854748712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 1004393985898496014) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 131954482479132) (lf 11812470832) (lf 112711552835717)) (node (lf 26941055115281) (lf 7379517368183718068248) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843418129) (lf 112162266251316) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587504) (lf 1062965521677123622) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46731190509587) (lf 16107724912) (lf 8560090982201348735014) (lf 46731190509587)) (node (lf 1107989974220161190) (lf 15033171996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761883) (lf 9150449850652492824628) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 6493893499862860808200) (lf 3252619) (lf 3252619))) (node (node (lf 1269899) (lf 79167521783824) (lf 8781713136357328388164) (lf 1269899)) (node (lf 12953567408) (lf 9150359766565317345310) (lf 12953567408) (lf 12953567408)) (node (lf 1925315) (lf 9150539935839179931724) (lf 1925315) (lf 1925315)) (node (lf 3244349) (lf 882793497290637324) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79790579942186610048679940) (lf 107212047712272) (lf 8560036929110215540756) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 954846689523630104) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947140) (lf 954873077803057192) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 1004399483859370004) (lf 16175177957) (lf 16175177957))) (node (node (lf 113809185431691) (lf 1144021518340046878) (lf 1071984265401319528) (lf 113809185431691)) (node (lf 132504104607917) (lf 8855392002071987912728) (lf 132504104607917) (lf 132504104607917)) (node (lf 729159) (lf 109964048269376) (lf 729159) (lf 729159)) (node (lf 16711983285) (lf 1004407182319927344) (lf 16711983285) (lf 16711983285))) (node (node (lf 954846693886673028) (lf 900827140072210486) (lf 11408965674) (lf 954846693886673028)) (node (lf 66524816023605) (lf 954863182198259740) (lf 66524816023605) (lf 66524816023605)) (node (lf 999920077649821850) (lf 8265006136212335362102) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3440913) (lf 8781388844198808289288) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140077751713934) (lf 8855148803294062952464) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 7822230222052832739358) (lf 46734412128261) (lf 46734412128261)) (node (lf 1941733) (lf 1004384089891045384) (lf 1941733) (lf 1941733)) (node (lf 3539273) (lf 91268860657676) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 93467883945996) (lf 90119)) (node (lf 123705863954577) (lf 900799095143464976) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111478853765) (lf 7822239229252087496734) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1004396184519131144) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 878300893047848976) (lf 801722101290909716) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 86871619387416) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 112713566560397) (lf 1144026463994478632) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 1004410478975811604) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124955783) (lf 98959536488483) (lf 6494001601647080685604) (lf 113810124955783)) (node (lf 131953275011216) (lf 9371954879332323426328) (lf 131953275011216) (lf 131953275011216)) (node (lf 581655) (lf 131954281152576) (lf 581655) (lf 581655)) (node (lf 15369674933) (lf 1071979318672736304) (lf 15369674933) (lf 15369674933))) (node (node (lf 2080579607) (lf 1144021519950659638) (lf 1044928579018293290) (lf 2080579607)) (node (lf 66524816023593) (lf 918839882200645660) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820749) (lf 7822338321638029361206) (lf 6241820749) (lf 6241820749)) (node (lf 3293461) (lf 8707610875103090622472) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 8707745985290935238668) (lf 7158066364012550996100)) (node (lf 1351843) (lf 100065222246416) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 9150539910550412492830) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1004380791624548364) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 900827138058944536) (lf 130851816718356) (lf 10403029131)) (node (lf 3288703013) (lf 6641602569237720039448) (lf 3288703013) (lf 3288703013)) (node (lf 100949364644900102929465414) (lf 136350985551916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762366017742) (lf 1826976) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44533509398541) (lf 131948912074792) (lf 8781442902787499622436) (lf 44533509398541)) (node (lf 1482805) (lf 327708) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 136353267253326) (lf 2023575) (lf 2023575)) (node (lf 9372063017957968363702) (lf 122608297836606) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 6715326495144419672198) (lf 927851487487967304) (lf 1044931877553176624) (lf 6715326495144419672198)) (node (lf 1423172670111186972) (lf 1117004865827602460) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1826975) (lf 8855355995265201438784) (lf 1826975) (lf 1826975)) (node (lf 3178789) (lf 9127264264) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 1062937482520002574) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 7527136352371890192400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527523827993837576) (lf 16107044904) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9150666052579048063176) (lf 1062965519932293132) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000833945388945089052676) (lf 100066497314844) (lf 93469226237994) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 131951596797976) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 8265060173910305767468) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 1071979317867429924) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 720655664502898824) (lf 13087719478) (lf 127554355527716) (lf 720655664502898824)) (node (lf 1499191) (lf 954857684640038940) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 7822239241346715402292) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902529118) (lf 15839518828) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 972861642219094152) (lf 1117024662070427760) (lf 107757508788280) (lf 972861642219094152)) (node (lf 17114325151) (lf 954849988058611742) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 8265060189303468556360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 720657313635139596) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 738678309751390228) (lf 11208351879)) (node (lf 57727649128487) (lf 9372062961325334003728) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 1080963973643681832) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1004407180038225934) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 774708756708950046) (lf 130852622024760) (lf 918828891447050372)) (node (lf 35737416572945) (lf 7600923333064909127704) (lf 35737416572945) (lf 35737416572945)) (node (lf 696403) (lf 136351522422836) (lf 696403) (lf 696403)) (node (lf 1990835) (lf 122606955462698) (lf 1990835) (lf 1990835))) (node (node (lf 46732801187861) (lf 819754092724666420) (lf 8707745999584586399782) (lf 46732801187861)) (node (lf 31339772813353) (lf 864790088797028380) (lf 31339772813353) (lf 31339772813353)) (node (lf 614427) (lf 9150485879449511854132) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 765699906710355976) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 900799095143366672) (lf 1071986461069115472) (lf 10551960982613777399830)) (node (lf 1597507) (lf 109961766567966) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 9150539936938691559502) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 6125057699778824273932) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 8560081960708442816524) (lf 1138821)) (node (lf 123708011454617) (lf 1008885487810969616) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311429) (lf 7527136360068471586846) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 116007603994632) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187435657) (lf 900827137522073616) (lf 81369229623316) (lf 110511187435657)) (node (lf 15771984011) (lf 7822131139562495524888) (lf 15771984011) (lf 15771984011)) (node (lf 130305886822541) (lf 1144030862041055272) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1062972117538930708) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 927828394321764490) (lf 107214597963816) (lf 8707610890496253411364) (lf 927828394321764490)) (node (lf 11289650596080848748562) (lf 86864103194652) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1827033) (lf 116561655005256) (lf 1827033) (lf 1827033)) (node (lf 8121147447) (lf 1004410480989077554) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080563207) (lf 918841539252813888) (lf 127554758180906) (lf 2080563207)) (node (lf 12819259563) (lf 1080969471201902620) (lf 12819259563) (lf 12819259563)) (node (lf 15101305037) (lf 9371900852629469298742) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 7231889363602151653384) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 1071933684510752780) (lf 2483101701)) (node (lf 1351717) (lf 116557896908816) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 9372026940224896368670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 122606285062156) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476787339) (lf 1080947480969109528) (lf 801730904363253796) (lf 11476787339)) (node (lf 7315267629) (lf 7822194189957278826520) (lf 7315267629) (lf 7315267629)) (node (lf 100949364644899552838074382) (lf 7527082324569524437036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144046262788341966) (lf 950356289404665892) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10035389090457605750792) (lf 11544059948) (lf 97867541135396) (lf 10035389090457605750792)) (node (lf 3557187621) (lf 109955994943516) (lf 3557187621) (lf 3557187621)) (node (lf 5973385289) (lf 136353669906516) (lf 5973385289) (lf 5973385289)) (node (lf 1693419988264353848) (lf 1062972120760156228) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10330573011789929414664) (lf 1144024269602144328) (lf 8707908134668730171440) (lf 10330573011789929414664)) (node (lf 35738356211743) (lf 1117005965339246620) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348696) (lf 8855365002464456196160) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309861) (lf 9127460872) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 8707601871202370748430) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 9150449830861283524624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 864790088797028392) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465800) (lf 14161117196) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 81000834017453136398098436) (lf 109964249595932) (lf 11409817642) (lf 81000834017453136398098436)) (node (lf 792728653582860428) (lf 7084360455804573614104) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412305) (lf 9150593961442522431532) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312604388730732592) (lf 1004399485067329574) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 792721505079361672) (lf 13087801408) (lf 6494019617145101828134) (lf 792721505079361672)) (node (lf 34638441930775) (lf 12080021532) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885001) (lf 9371765743541136310324) (lf 16711885001) (lf 16711885001)) (node (lf 115457101795695841518534718) (lf 6051162634893771505672) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080612379) (lf 83572547584016) (lf 655416) (lf 2080612379)) (node (lf 4362592313) (lf 94568603549726) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 8265096218100487585864) (lf 1876163) (lf 1876163)) (node (lf 3227955) (lf 8559955859918876213260) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 87970862792724) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 10200776728) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893197963) (lf 918839882200645672) (lf 13893197963) (lf 13893197963)) (node (lf 13429720636300764741676) (lf 14161133582) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43432789811215) (lf 864780749256523806) (lf 107762877595716) (lf 43432789811215)) (node (lf 11215908654132547092496) (lf 9371810764144247308312) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728659) (lf 112162400469046) (lf 1728659) (lf 1728659)) (node (lf 1990869) (lf 1071979318270083114) (lf 1990869) (lf 1990869))) (node (node (lf 117108257235091) (lf 878307492533633076) (lf 8781695105466144456742) (lf 117108257235091)) (node (lf 35737953558553) (lf 1080962874132037660) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 8855446060660679245876) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 10738532360) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282395) (lf 1080943082922541072) (lf 130857453863016) (lf 105014166282395)) (node (lf 1630403) (lf 123155906297886) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 9372026969911710318676) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 738667310071709708) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 8560090967907697573900) (lf 1138823)) (node (lf 1008911880453079192) (lf 94567664025616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 7822320294045380313118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 122604673957896) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803497552822404) (lf 1144021517400522768) (lf 9932570644) (lf 900803497552822404)) (node (lf 3288703019) (lf 10200875032) (lf 3288703019) (lf 3288703019)) (node (lf 1062962225558880396) (lf 1144046255204073512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438291535) (lf 122606687879206) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9346855575561) (lf 112155286634531) (lf 765702101975515172) (lf 9346855575561)) (node (lf 12282405043) (lf 900806791724777500) (lf 12282405043) (lf 12282405043)) (node (lf 1728711) (lf 116561923440716) (lf 1728711) (lf 1728711)) (node (lf 17114800375) (lf 116011630624824) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671562903) (lf 1008911880586788928) (lf 96762392412208) (lf 10671562903)) (node (lf 12752142490) (lf 954873077803057180) (lf 12752142490) (lf 12752142490)) (node (lf 1810637) (lf 7600959383852160712768) (lf 1810637) (lf 1810637)) (node (lf 3440925) (lf 792708304966385672) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 8781713105571002810380) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 139647641436176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 12080021544) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 950356287794053132) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7453250302387237781643) (lf 1144021517937393688) (lf 1062939682751217700) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 98966247473176) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 9371756731943835041836) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946257) (lf 122606552809508) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316511015053) (lf 900814494413422636) (lf 11006312484) (lf 97316511015053)) (node (lf 3825639445) (lf 131948911853596) (lf 3825639445) (lf 3825639445)) (node (lf 8120967257) (lf 139653010145376) (lf 8120967257) (lf 8120967257)) (node (lf 16712130793) (lf 130856044576848) (lf 16712130793) (lf 16712130793))) (node (node (lf 84122774184073) (lf 1080976073842098252) (lf 129754184122416) (lf 84122774184073)) (node (lf 12953575607) (lf 1117009263874179100) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764448) (lf 9150539929242110165056) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 8781713103371979554824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 78070694739982) (lf 4764803079)) (node (lf 126455045701766) (lf 8265060158517142978576) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044953874296258756) (lf 1008905279020367912) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449960491) (lf 950349690858405902) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743109) (lf 116561319460892) (lf 1044931881311469616) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 9150395792063801491480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388905489) (lf 100067638165556) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856689) (lf 122606687223846) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013723795) (lf 14228676692) (lf 8560081975002093977638) (lf 12013723795)) (node (lf 105015642841255) (lf 13690830876) (lf 105015642841255) (lf 105015642841255)) (node (lf 761939) (lf 7822284277342989189172) (lf 761939) (lf 761939)) (node (lf 1148553160883421374) (lf 8707493781512778776584) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579275) (lf 8855121781696298680336) (lf 129755123646526) (lf 10671579275)) (node (lf 1441187619047669808) (lf 7527046288075924013086) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 8855446071655795523656) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 765699906978791436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 878285499884830736) (lf 738671708118220820) (lf 40133852274697)) (node (lf 57728185999397) (lf 900803493189877784) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 1080969471201902632) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 950350790772703252) (lf 15906726093) (lf 15906726093))) (node (node (lf 81605370651179753903570950) (lf 954870333990141982) (lf 129753110380624) (lf 81605370651179753903570950)) (node (lf 11216124835161333628944) (lf 9371846792941266337816) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 12544200349672429731860) (lf 131953610063926) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2040021) (lf 1004400585250062384) (lf 2040021) (lf 2040021))) (node (node (lf 117110136316053) (lf 1144021519816441908) (lf 8707655929791062081578) (lf 117110136316053)) (node (lf 66524279136281) (lf 900819985864507420) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 7527136373262611120182) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 738665109437841416) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 86871082516496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 7084360459103108497438) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908965) (lf 1004379691844468744) (lf 1908965) (lf 1908965)) (node (lf 3408201) (lf 6494001588452941152268) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1062926485121597452) (lf 1204363)) (node (lf 303139) (lf 8855211853688846254096) (lf 303139) (lf 303139)) (node (lf 5302181895) (lf 7822338308443889827870) (lf 5302181895) (lf 5302181895)) (node (lf 16577847527) (lf 1062972116733624328) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 13087473688) (lf 1044916484390387732) (lf 1006739467)) (node (lf 59926403964965) (lf 1008889885857480728) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 113261241024556) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 122608298491966) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361898505) (lf 116553870237736) (lf 792723698129174564) (lf 44531361898505)) (node (lf 12282388627) (lf 1008893184392282140) (lf 12282388627) (lf 12282388627)) (node (lf 2023647) (lf 139651667968076) (lf 2023647) (lf 2023647)) (node (lf 16577880247) (lf 129756532932664) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1116998271643877440) (lf 882802289357127728) (lf 12282159251)) (node (lf 4362510381) (lf 927853678659469340) (lf 4362510381) (lf 4362510381)) (node (lf 778271) (lf 9150485886046581620800) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 8781442887394336833544) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 738678309348737038) (lf 10000343173)) (node (lf 810742502000967812) (lf 7084369458605781860368) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 13690830888) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 950367282910494732) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217707533) (lf 107213926793244) (lf 91270202982438) (lf 42334217707533)) (node (lf 130304007577771) (lf 112160387203096) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523156041) (lf 9150404810258172526636) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 1044951123033391140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520417976457) (lf 13087703092) (lf 1071946878650286116) (lf 88520417976457)) (node (lf 12148170917) (lf 810742494416699420) (lf 12148170917) (lf 12148170917)) (node (lf 8120901657) (lf 7084369478396991160372) (lf 8120901657) (lf 8120901657)) (node (lf 8523833451) (lf 1062977070374420584) (lf 8523833451) (lf 8523833451))) (node (node (lf 119307817394313) (lf 1117009268907638868) (lf 104458973855800) (lf 119307817394313)) (node (lf 140200686117047) (lf 1144050653250650140) (lf 140200686117047) (lf 140200686117047)) (node (lf 876645) (lf 9371954901322555981888) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 6493893502061884063756) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 1044913185855504398) (lf 10134560903)) (node (lf 22542605918217) (lf 9150593946049359642640) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 864791188308672552) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 1004396184921784334) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 136350381572124) (lf 97867272749106) (lf 774698310208405636)) (node (lf 62125695672361) (lf 7527091320773662916632) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 113261777895476) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990128) (lf 1071979318001647654) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29139004497941) (lf 16644333688) (lf 1044926379994841126) (lf 29139004497941)) (node (lf 1107989974220161174) (lf 16107044892) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 680011) (lf 9371810779537410097204) (lf 680011) (lf 680011)) (node (lf 3285391) (lf 8707502788712033533960) (lf 3285391) (lf 3285391))) (node (node (lf 1946329101) (lf 9663905808) (lf 129755526299716) (lf 1946329101)) (node (lf 12953567392) (lf 9371720695450234617886) (lf 12953567392) (lf 12953567392)) (node (lf 1925283) (lf 8855446073854818779212) (lf 1925283) (lf 1925283)) (node (lf 3277117) (lf 87970326118412) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79791760605864921497911300) (lf 774708755769425936) (lf 91269397528596) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 1080947480969052184) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 1008916274136809512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 116008409301012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365063) (lf 327715) (lf 15570567272) (lf 87420906365063)) (node (lf 132503030833297) (lf 9150539907251877609496) (lf 132503030833297) (lf 132503030833297)) (node (lf 974937) (lf 112163071557696) (lf 974937) (lf 974937)) (node (lf 16711852213) (lf 950367285326413872) (lf 16711852213) (lf 16711852213))) (node (node (lf 954862087250813074) (lf 918841538581725238) (lf 104465013653546) (lf 954862087250813074)) (node (lf 31339638497305) (lf 1008906378532012060) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 8855301946572114755638) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 90169080578056) (lf 3457297) (lf 3457297))) (node (node (lf 88521357598865) (lf 9371657637358869921808) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681079912863791333380) (lf 8264952079822667284510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 950349690455752712) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 6494019602851450667020) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155659) (lf 3440975) (lf 792710503989641228) (lf 155659)) (node (lf 123708011454623) (lf 918813493921382416) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 8264961087021922041886) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 950356287525617672) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 878301992559493136) (lf 801722102901522452) (lf 84122371432581)) (node (lf 10994736873683535806474) (lf 6715326495137909162008) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871693) (lf 1008922871206674472) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 1044951121959649300) (lf 15906676941) (lf 15906676941))) (node (node (lf 711647915559436422) (lf 98966985670696) (lf 747687701855387684) (lf 711647915559436422)) (node (lf 1080969475564863632) (lf 9150666008041444212760) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 974871) (lf 136352327729216) (lf 974871) (lf 974871)) (node (lf 1117025763797401780) (lf 14161412144) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 3691192343) (lf 900825489529700416) (lf 1062942977796210730) (lf 3691192343)) (node (lf 66524816023577) (lf 927847081589604380) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241820701) (lf 8265060179407863906358) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 8781397851398063046664) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3490145) (lf 107761535320076) (lf 1089541)) (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 9371900839435329765406) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 950340894631034892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 918841536568459288) (lf 747687708834709540) (lf 11476770955)) (node (lf 26941055082509) (lf 6715389545532692463640) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 139649520484396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374758) (lf 950350791846445092) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44533509398537) (lf 131954482479144) (lf 96768029491236) (lf 44533509398537)) (node (lf 3825639475) (lf 98959536488476) (lf 3825639475) (lf 3825639475)) (node (lf 9076798002143725928598) (lf 139651802185806) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2039929) (lf 1071979319612260414) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 954873085252239432) (lf 1062946276331094064) (lf 1253401)) (node (lf 173727132581932) (lf 1144026463994478620) (lf 173727132581932) (lf 173727132581932)) (node (lf 1843297) (lf 9371864829330008408128) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 8560172030501967134728) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 1071944681774759950) (lf 13221601413)) (node (lf 10846928731713944436742) (lf 7600923328666862616592) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135754527527676485877768) (lf 16643981352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117024664621465828) (lf 1062972117002059788) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81000834017446539126980612) (lf 107214597963804) (lf 93469226434602) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 136349643374616) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434569) (lf 8265096202707324796972) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 14161313828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 792713258540826760) (lf 12885426211) (lf 8781713118765142343716) (lf 792713258540826760)) (node (lf 34638441930803) (lf 1008900880973791260) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272265) (lf 8264961099116549947444) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 15973638254) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 972865490711134344) (lf 1144046259834699888) (lf 1062957271447273528) (lf 972865490711134344)) (node (lf 140200551833759) (lf 1080950779504033822) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 8855355999663247949896) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 6051198665889813790732) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 747685509006147604) (lf 13355835527)) (node (lf 31338833174537) (lf 711652306021744664) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 1116992771199516712) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 122605076611086) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648401540) (lf 878296495940796446) (lf 1310776) (lf 918828891648401540)) (node (lf 62126769446953) (lf 7822284261949826400280) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745107) (lf 139650057355316) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 1004410480452206634) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 878301994975412276) (lf 1044926379995037734) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 900818886352863260) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007643) (lf 8855392017465150701620) (lf 1007643) (lf 1007643)) (node (lf 3547567) (lf 792721504474628104) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399822) (lf 918813493921284112) (lf 15838576720) (lf 10551960982613777399822)) (node (lf 565315) (lf 112160789856286) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 8855446074954330406990) (lf 7315726437) (lf 7315726437)) (node (lf 3473729) (lf 6272631652368769122316) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 8707655913298387664908) (lf 1204357)) (node (lf 123708011454609) (lf 1080943082922639376) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167502018) (lf 7600923336363444011038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 122604673761288) (lf 7449927751) (lf 7449927751))) (node (node (lf 684626317392527492) (lf 918841536031588368) (lf 1044916484390191124) (lf 684626317392527492)) (node (lf 1053936882281627786) (lf 8855148807692109463576) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629901) (lf 1080987063388209192) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 14161182740) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764486) (lf 105564055535656) (lf 8781397866791225835556) (lf 927828394321764486)) (node (lf 11289920813158069854242) (lf 10603446300) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1777863) (lf 123158724870216) (lf 1777863) (lf 1777863)) (node (lf 8523800691) (lf 1044957721042681906) (lf 8523800691) (lf 8523800691))) (node (node (lf 3691241495) (lf 927847087293972544) (lf 129753781469226) (lf 3691241495)) (node (lf 12819259547) (lf 1116998268757737500) (lf 12819259547) (lf 12819259547)) (node (lf 1843421) (lf 9371954895824997842998) (lf 1843421) (lf 1843421)) (node (lf 3522841) (lf 765686708812726280) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 9395896332) (lf 1409392645)) (node (lf 29140078370853) (lf 123154966773776) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 9372062969021915398174) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 950349690724188172) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 1080947480969371672) (lf 90170691354660) (lf 13624270987)) (node (lf 59926672416781) (lf 8264916047727113371672) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 7822230229749414133804) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983758) (lf 1004399484933111844) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389090457605734408) (lf 13087637548) (lf 90165322645540) (lf 10035389090457605734408)) (node (lf 3557187605) (lf 112155286634524) (lf 3557187605) (lf 3557187605)) (node (lf 8120901717) (lf 139652204838996) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543862660726840) (lf 14966882372) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10330573028832560988180) (lf 927853686511222860) (lf 8781695110963702595632) (lf 10330573028832560988180)) (node (lf 69823350956087) (lf 1144027563506122780) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457348688) (lf 9371873836529263165504) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326245) (lf 8707908112678497615880) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3252619) (lf 792711603501269006) (lf 1105927)) (node (lf 127005875298439) (lf 7822320286348798918672) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906181) (lf 900818886352863272) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621449416) (lf 14966423564) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 95117487743115) (lf 112163272884252) (lf 801737501433020464) (lf 95117487743115)) (node (lf 1062946280693907620) (lf 7379508360984463310872) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434513) (lf 9371954890327439704108) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107241) (lf 116009617260582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 13423370312) (lf 93469628776486) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 12214255644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564270233) (lf 7379562419573154644020) (lf 14564270233) (lf 14564270233)) (node (lf 140204243271902) (lf 6272523563778688778248) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2080595987) (lf 7526956208386795044880) (lf 15570108472) (lf 2080595987)) (node (lf 4362592305) (lf 6641602572536254922782) (lf 4362592305) (lf 4362592305)) (node (lf 1876131) (lf 8855392028460266979400) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 81373255860236) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1071944682177413140) (lf 1122313)) (node (lf 26940786647049) (lf 810731499300290584) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 927847081589604392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177963) (lf 14966439950) (lf 16175177963) (lf 16175177963))) (node (node (lf 43432789794827) (lf 878307491057238046) (lf 1062957274937262148) (lf 43432789794827)) (node (lf 11216124835161333661736) (lf 7822320290746845429784) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1744981) (lf 113261912113206) (lf 1744981) (lf 1744981)) (node (lf 1990837) (lf 14161362986) (lf 1990837) (lf 1990837))) (node (node (lf 117110136283283) (lf 954870335466537012) (lf 130853024677926) (lf 117110136283283)) (node (lf 66524816023607) (lf 1116991671687872540) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 9371954894725486215220) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 6125057697579801018376) (lf 3178765) (lf 3178765))) (node (node (lf 88521357582479) (lf 1116971880478375952) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663171) (lf 131951999451166) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 9372062998708729348180) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 8560027917512914272268) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 97865930522636) (lf 1204359)) (node (lf 1008911880453079184) (lf 6715389541134645952528) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 8855337962174994251806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1044951121154342920) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803498022609030) (lf 89620398440472) (lf 104463537258516) (lf 900803498022609030)) (node (lf 26941055131661) (lf 819738698689347608) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 98967589650476) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735787) (lf 116010289201200) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854093) (lf 112155286855720) (lf 8560054952304818077732) (lf 26939175854093)) (node (lf 100617462112403) (lf 918821190502694940) (lf 100617462112403) (lf 100617462112403)) (node (lf 2023635) (lf 123158993305676) (lf 2023635) (lf 2023635)) (node (lf 16712130791) (lf 14965932088) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 1044931877552980016) (lf 10268893319)) (node (lf 12752076954) (lf 1008916274136809500) (lf 12752076954) (lf 12752076954)) (node (lf 794719) (lf 7822320312737077985344) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 7231916385199915925512) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 129751768203276) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 6715425569931664982032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 12214255656) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820840) (lf 1004399483322499084) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1155085) (lf 89620801110044) (lf 1071946882005975076) (lf 1155085)) (node (lf 7315234829) (lf 100065759117336) (lf 7315234829) (lf 7315234829)) (node (lf 1071978770998050958) (lf 7379517379178834346028) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946225) (lf 950363985986175012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417992841) (lf 900827139401121836) (lf 8707745998485074772004) (lf 88520417992841)) (node (lf 31339638464533) (lf 136347495235612) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 136355548954736) (lf 6510288921) (lf 6510288921)) (node (lf 16712016089) (lf 130856849883216) (lf 16712016089) (lf 16712016089))) (node (node (lf 88520954929289) (lf 1144026468625399884) (lf 130853695766576) (lf 88520954929289)) (node (lf 12953575583) (lf 1144030862041055260) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 9371900858127027437632) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 129751499767816) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 9529917454) (lf 2617368583)) (node (lf 1035927981061849222) (lf 9150503874056812068880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972888033719779464) (lf 1080962874132037672) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960235) (lf 1004392886386851854) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 123156241842204) (lf 1062946279820984368) (lf 112709673787525)) (node (lf 1062946280693858444) (lf 9371756720948718764056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 105565196386356) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990184) (lf 1044951123167608870) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 8707655927592038826022) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 13825064988) (lf 105015642841239) (lf 105015642841239)) (node (lf 761931) (lf 8265006135112823734324) (lf 761931) (lf 761931)) (node (lf 1148553160883421374) (lf 76974940848136) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302683) (lf 9150269686876188377104) (lf 13153992772) (lf 1302683)) (node (lf 106115691323553) (lf 7822194193255813709854) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892515) (lf 8265069198701746569292) (lf 1892515) (lf 1892515)) (node (lf 3178809) (lf 792721504743063564) (lf 3178809) (lf 3178809)))) (node (node (node (lf 40134926016521) (lf 89619861569552) (lf 90169885884436) (lf 40134926016521)) (node (lf 57727112224777) (lf 918817891967795224) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 1116998268757737512) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726061) (lf 1004396185324437524) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961593089371192508422) (lf 1080971123556745246) (lf 1310800) (lf 9961593089371192508422)) (node (lf 91882494649641645356941328) (lf 8855355973274968883224) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14295802005) (lf 136351656640566) (lf 14295802005) (lf 14295802005)) (node (lf 2039989) (lf 116010288349232) (lf 2039989) (lf 2039989))) (node (node (lf 117110136283269) (lf 864791194952532022) (lf 96768432144426) (lf 117110136283269)) (node (lf 35737953542185) (lf 918834384642424860) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 7600923349557583544374) (lf 1728667) (lf 1728667)) (node (lf 3293455) (lf 8560027915313891016712) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104910) (lf 6641539514444890226704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55531042054213) (lf 7379508364282998194206) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 1004380791356112904) (lf 15638241477) (lf 15638241477)) (node (lf 3424585) (lf 8560036924712169029644) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 9395699724) (lf 1597579)) (node (lf 319523) (lf 9150359758868735950864) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 9371873817837565493278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1071979315988381704) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 878301993096364056) (lf 9932767252) (lf 2885787659)) (node (lf 3020251149) (lf 1116976278524985368) (lf 3020251149) (lf 3020251149)) (node (lf 61028331806735) (lf 116559775957036) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735759) (lf 127558315409512) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398543) (lf 116561319460904) (lf 792723699739787300) (lf 44533509398543)) (node (lf 16308953267) (lf 1080950779503951900) (lf 16308953267) (lf 16308953267)) (node (lf 1826967) (lf 116562057658446) (lf 1826967) (lf 1826967)) (node (lf 17114783975) (lf 129757338239032) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546503) (lf 1144019869408149568) (lf 8560172052492199690288) (lf 10671546503)) (node (lf 4362510365) (lf 954875276826345500) (lf 4362510365) (lf 4362510365)) (node (lf 1843423) (lf 9371846814931498893376) (lf 1843423) (lf 1843423)) (node (lf 3473695) (lf 96766150443016) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 792721504877281294) (lf 11074084997)) (node (lf 1026919682631049378) (lf 8264961079325340647440) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874249) (lf 13825065000) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 1004410478438940684) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217674757) (lf 1335324) (lf 1044926383753330726) (lf 42334217674757)) (node (lf 95119232770189) (lf 113259898847256) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 8265042159511796252716) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 1044957720103157796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97316510998665) (lf 12214255651) (lf 11006509092) (lf 97316510998665)) (node (lf 12148170901) (lf 819749693805658140) (lf 12148170901) (lf 12148170901)) (node (lf 15101272277) (lf 7379517383576880857140) (lf 15101272277) (lf 15101272277)) (node (lf 1941725) (lf 1071984269629177960) (lf 1941725) (lf 1941725))) (node (node (lf 720660063086346376) (lf 1144030866671910996) (lf 1044939574134423608) (lf 720660063086346376)) (node (lf 140200686117023) (lf 10603528222) (lf 140200686117023) (lf 140200686117023)) (node (lf 942181) (lf 9150666030031676768320) (lf 942181) (lf 942181)) (node (lf 3260715) (lf 639588116658765836) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 9530114062) (lf 11208302727)) (node (lf 57727112241189) (lf 9371954874934276915216) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296242312) (lf 918834384642424872) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943787) (lf 1004399483456716814) (lf 16040943787) (lf 16040943787))) (node (node (lf 918813498284261508) (lf 136352529055772) (lf 11946688562) (lf 918813498284261508)) (node (lf 35737416605713) (lf 7822239225953552613400) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 116560312827956) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507124957360) (lf 14161330214) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 46731190542357) (lf 16644595832) (lf 1062940778772758566) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 16643981340) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007699) (lf 7527172400960118521908) (lf 1007699) (lf 1007699)) (node (lf 3293443) (lf 720657313366704136) (lf 3293443) (lf 3293443))) (node (node (lf 10478164980977407000588) (lf 810727101253779472) (lf 1062977062656868432) (lf 10478164980977407000588)) (node (lf 106115624206496) (lf 98966650126366) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990851) (lf 9150593979034708475980) (lf 1990851) (lf 1990851)) (node (lf 3309885) (lf 1044923083876270092) (lf 3309885) (lf 3309885)))) (node (node (node (lf 79791760605869319544422404) (lf 878296495001272336) (lf 93468420816916) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 1116976278524887064) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 954875276826345512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 122605479067668) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431687) (lf 1335336) (lf 15839002732) (lf 113809185431687)) (node (lf 132504104607889) (lf 9371900836136794882072) (lf 132504104607889) (lf 132504104607889)) (node (lf 729111) (lf 113262583201856) (lf 729111) (lf 729111)) (node (lf 1876181) (lf 1044957720908464176) (lf 1876181) (lf 1876181))) (node (node (lf 954862087049461892) (lf 954870335600754742) (lf 882798990822244394) (lf 954862087049461892)) (node (lf 66524279119913) (lf 1116992771199516700) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321749) (lf 9150449851752004452406) (lf 6510321749) (lf 6510321749)) (node (lf 3522833) (lf 6494001586253917896712) (lf 3522833) (lf 3522833))) (node (node (lf 106113677910169) (lf 9664004112) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 9150395795362336374814) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 1004392885984198664) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 765688907835981836) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p33611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a9a5c4e507e613c29a4c41b102f219c40b8508a68f1c6c38f85e2a68b4be41ea52e18ace4b829a1c59f0a8e16ca9a0c32d215d1fae3f687eaa67f21ac404c84d10114cf63408496a677057c0d753398a6a160c2d6525ba4b60e5a900c5a5078a480299bc539266b18bc39845a98a6613742d4533389d615ea998c0a500494cbe3558ea0a65b01d40d6532b8bf208fa993c5a5264d4ca629984df0b554c9e1db9200a64b160c96e530d8fc61fa443388290f32209c98681e4a6474b740c2882b03ca1e8e3f687a2a64316342da531f90ae1f5298ec5830a6e4b740d7931b90464c6642b878a8e271c5c38985e2a597219c96553178a121e1c4338816a62b1f8c3f4886710521e6441381e50ab616b2980d3010f314c4e00e80e48eaf168c1e28756a62320a4413530f8f261e2204cd213035d025e04b800b01314c3627f85aca6171bac37d85e2a6130c541c95307862a0e52982c6970d36178a981c55103854bfe2cd92fea603219c40f52cb8b364b2a97fc5ad103e219c965c79910ca4b2a97ec551257d4bee0ea80f903e54bde1bc92f6a59f14c427292cea5f3209c41487e8a5ef1394298818502c206bc3c3878910ce218c3cc880f03ca156c27a52f58a9a190c39c52f3903e4bc64338864a5a3139496852ef822a077a976c5950d021d02975c71903424ba618a835ca5cf166c38883af0e8d4b960b292d4a5c7207c8fd52e18b361c441d98746a5bf0f040d09200a5bb14dc2d652db8b3e4b0a96cc42108b94b5e22487f5901e218c3fa481190ae204296ac58725a7139429592d189ea48b48fd52cf89ea06bc966c80f10c61e22965c1e50a0e1d1a964c79910ce207c2d652c78e2a168c1dc8750a58b203c431879aa587152495c52c18c2a1d3a95fc19903854af637486f30bc51e8641487a0a5770eac0f2479390c61e4a95cc58f0b6d4ade271806f02594ad639692b3904e20a442d52b18f32219c3f152af83321c841ae52ad832a480292ac59f24a908d601c8234a55716441ff84f8a5530e1c29e81b0a54f029c92c52a58c4a188c29352a38cbe1a9a950c7210ea11e3642d88290f194a7e05380dca53b148c22b529b8f961e9294cc5f30c8d4a462fa8646a50317cc34640e78c364a02071c0e3001a039a24dc6210cbe126c12b47bb8daa17cc30d86468f63195414245c18c36210a2ddc057043a1ec412585bb0b8208cc94882848f6308743d887b310be21843d287bb046616f41425297986e0c5461a529580c6149a60bc511182d1f7642287dc850b02841425293815a0a3a948c7b90f49123e243848f0af54a3e0218178a51b122c2bd528b8c2e178a334c6b30cd118263598608a513109401242838caa0a0a334c6510cd14a1e04e811701854a162a08526a467012c919483b909e20ea941c1db03b20092940c06504ad494e3de875b24a549fe0ee8b3aa4fb045c176483f83b20e52244c84f10810bd693982f4882f0fac246841689071224241857a8f97217c3e5478f83621d9e3b3878e8c13194430486690b8a20fc42f882ca4f70fac20b527980d6149a93bc6150c8d495e329822124ad210e03282548ecb1d94421527590be1ec292bc09f08f2495c14347b5844a013430282428eb71d6c3da52738f62217c3e152718bc6009412785e3004a1c8c0d18360a4df10ac012526d844a180c3728245001e0c8a935c8610f75498e11292690482171c2e49262a4d3002c00682550ba20a3a933c65b051d1f3e0a8830c8ebb1d743e752658f721dba3c2c3eb009a1814209476187d60134302841482d305a43b087848f73217c3dc526384aa126e00a828e892b126c2b684948ee720743b952618ee2213c3f7525f844a01343028240a4bb21043d4c84f0f5120c63ad88310b89496e05692598cbe0a3a92bc66b0f72217c41f52558b1614fc2da52538442015c12552518ef2043e4338798821b043400a810ea49f1b9419e8706a49b0e141b78387152d492e1b9838915b14926029860d049530ce61986331985491e059857aa48b178c34e868ca48702bc2bd52418c42195c357523f8e161cc460cc3d510aa215c3f24c178b3e1d3a327c64f178630643188c16a47b21643fcc84d0ff12f1e2cf85470b69193e3278bc90c5e2f1a327c6330c6a30aa326c64f0b8e193291dc2eb158948e62cf84e70a7e149a90ec26504b23dda90cc59f2439113e2d092188897113c2258526a46f197c3545235a41607ec22fc1d50049116622f850f08b148ce1f584f70c02105a32ec65d0af548c62a781c4a45f153c0e3522d904248ae431880ea453161c27981df244f20443cac8570f2948962c181df0b56488e3c9886310414886231847c8a03141c2808746a43f1684210921d88ca12d290dc59f2433108425c52178b3e16342d9521588ca1242356cf7f1f2a09a47cd46ab8d5a174435552138f32219c3c352118aa2071a907c747241b1e84414886c83931c8c2f141bf8392144c0df520b8336074c0fd52098cea1a1c2f1520785d6136c05d812aa40b16740e691fca40719dc34485e2a403075c0fa51ff8a7a0dd439651fd875a47da8fdc5970a5615fc2d651f9a3f647e46bf83671ab547ee5758ae106c62b528fcc37906da352a8fbc18f03c947d62cb84e30a6e16c2054c5370b51029605280a90af50a0e1108282a3e7054c19151f1843a08d28f7c04301bd) (ReplayFast.packedGroup 6 0x19bc9a353b98386071c0b6934ea5f7169497d5321878206841ae52dd86e2061c96752af8b3e4c823f7c59706e24aba244c4890fdd209e0cc81c48f17165c96e8827104620a442b885b0f1632b2992c59726491cbe9a8872e995b14f41c480790c6a32b29dbc45908ae17d430c8646a75b023422b5387832a48022d6c5970b594df61b9870d0e594d5e3c68730a677080496f532b8b3e080495652ff8b3a06140f252f7898a4cea950c2252655330631893b08fef215c3fb4ab3a63606aa3f6c67b15651e5e3f68796943301e450c4cada75e06c2559c66f0bc52aae0ca81fd011a0702554c58f2685219e398885110cb219c2cd88650e8d24de2cf92b88f9b213c3e64935a5661cc2499d2ff09fe13f490749318e321ce2496c373101f1c3439847d58c6a01dc1f984488ea316941e392a08b6704ac13c81288a53035c01244f389ca13ca1a9c0bb09b240ba1a8c9310b3e163c1a885490b650d461a88c3119364eb455489310b1e0d4c9d485470c9a14a46618cd10c660c0c8cb452986a224c42c78c9b275a0d4c9d48547060619346188aa919810d4e9c38c3086a330c464d93ad15520d44498858f0b3e4d0c9d485110a5214fc407835326fa1d043778701276e1d443a786cf0da2465c31a8937126a4c121a9caa906a61bbc38087510e9e24b449793048ea32acc9b28cca86a72aa464b835307561d445598ccb030a1e660ae8587259d0d4e5548aab039a16741a9893326ae2acc97b8cca86a707342ce91fd031e1c343cc879d10ce215c3c3880d0faa32b41a98aad04c64aa2407c9310b1e4eb49d48c3119362aa44074aab873e32ca554c38507062ac2407c9310a7e14a42c79343275a0d4464d8c3125da4edc38593670e5a2aa45568aab10a613942c383f310c6203c27853b795624d9466453b58b0e4ece0af92cea563167495853b18b3a0f543f187e510ce215c3cc885503ca4ebe2838730a75b24c49d5c58f0a964ea62cf85b2a74f0e141ea4cc1a362330431a9196a36318c48d8537b8fee215c3bd53738c6218d466053718c6646c299dc41b088d4b264018778a42716249b84ccf90aa215c4244cad8b0e4dca498c35118624dec64d8931195a2abc1c18185199e1e644338787259214c49094ccf839a167490281e519760ec49c98ccea5934cec909c6f5198d32b64988c9b26f60e7c6568537242532b61a8937b193624c41cf8cad27264b2437b8cb4a5930e7c1d893a124271bdc5524cad86a24dec9648c9a9267167465b8aa700f20e0c0c29213036124c664d937b12620e7c37b8cb092634dec64d89310a560e7c4994cab86d60b9c1ea49338dee1bd46574931a6f60d4464d92c9073e066438c85830aa216740f086f70dea1ba43798931126632bc96a84e50b5a056441092fd038a218c10b813d011a021c4078cab082a13c41f98cad0b2a125424992090aea15c49d2c7390c32149a964c1cd0b060e7c964539787e61102964c59d0dee32a496491fca6f74e5c650536787621c2c1c2859d030a14f49bd9366a7471f443afc009103a1d7a92dc3c324b54e5e9cb8ca4a743160c0e693238b3a4c8a9cfc39303b649661149258a73b06140d752bb8b3a4aea9cdc1db08d215ea9ccc08d02954e5e1a88c9b18624e5c9c99398a5771c2428392bb06b94e662ce9339104e20a442d83850a6a1cb43858ca6a72f167499c881f10ce1e649028c98a72b0e1487351f78b3a0ecc8fb53938b464d5a9c8c27f1ef94e3e272815909e94e361d59306a6e713940b284f49f0f148c0e0435186a23e1c5e652c38c9a43f23bfc7ed0efd3e1e2cf8c3119364e3496182010dee4dcc1c1837715493dee7d88f7b04be3e1a401c86710054e3664d81d718624dcc1c2836b06ee32f465983c1260d4dce6188c9b24ce08149b983012335499e2c785b88b6f163c2cf82010a9616da0d9c22924cd06ae0d984ff03554e2e26685830b2e118c9bc87790efa219c4268803104a129c27d85aaa713139429781650b0e13d29bcc0bb098604aa955c4e725554dce1728a149097213442552af830e4c721a8d37306a22f3292dc315255d1f4e2cb937886a3328464d83c503ae0e54115925b072e0d449c18ca486a30c2c9c485972672208c42b878b104e20a442d881f10ce1f4c61883850a6a3264551870d06a21cc29c4c22b0b46075c1e2819503f602b4147865f0ea54e0e2d187150ea1496e390925b0ead4dce9b9938319354e1e1738ca2a70b14c499d537f832a16940fe81f3038e070c07c937ea70732941cf86f7192d1ab68aa827f0d594e062ca8740a6ff05ac9a75373994e4dcc64d537d873e325a9bdc8670fc621443c383d50e6209f40d8537398620e14385937319414de69a2933886a3061c1a8826b0361484e90981e4a4b70f0c0eb925b26e9483e2cd920e86b714f41ad47958b1202ec3c5879503bd4dde9a8872ca6eb16940d081d703f54dce29a92b58b2e160c95a85aca6e302ec0ef536f88ca15ea9b6c16d00494dae37685e2a6d314d495a91faa6cf1e6443281e50ace1d1a1adc1af0f1a1cb21acc3590a4a0d6a9b2c58702be4d8e0c292cea41f483c0f253618e424d6a9afc19926bb15140e1535b8b461d429acc56f07294b7e2d292dea6af0f0c95052b183ca4ac41ea535587864ba29a9c08d245d16e62cf85b8a6a348ac429534f810e0204012534d85fe)) (q (ReplayFast.packedGroup 6 0xeac1ed54b780ee04b2a5ac82b0efe04b2a59c57f0b5552c634f84b2a95f4c048fd520da41a1d2aa56c7150e9e1ce43a086f30dd21854a4a54ab8c521b2aa54c52503f5529e03a862f101d529630a85f50bc5528e33080b3051d52862898511076a4ba2a4fc18502c20d9c0d792cf0f0e156c08791f6a93b21a4970441f8e161cb2004c41f0011526e8ff8b48a93317ec38354978bf6525632b85e2a9274acc8ff5491a4c60e4aa47c3890c621ccaa1dc0ed287612a2a46c0ed0251522e07681e2a91309bc8cd4cc7830e061450b820317a12abe5578aad0a6e331a557c5310a562aba350c6a30d42178aa43c5fd082552160e691f6a90707340f2442d885a149a240c4f110021202a40c58524422004278547f89e24d44394547d8fee1424223818328d91d8e3b1885aa887510c0f1547ba6f21adc23f54798c02103aa3bc7a310b9488e91185aca8eb216c98885aca8e7065c049547186d21cb2a37c7ff0e5951b603781c6a8d706640e35469884212caa33d2fb243951962b1847ea77719ec9dd54638a2214940e054618d021b82a2fc0470821517629281c2a8b715e424b533988364ce2a2cc57f0a5613441f993f0a8af03fc0125455882a17f424b545380ca095aa28c6351259513e98085aaa89b1c543a7544b8176408aa24c60524f5511e4048824a88b06540e354438a0a129aa20c4bf267150fe321923308b150f634884ab09521414a1dc56503c550e622b83f109e550de1d5868f0ea950d63c981dea867061c1ba9384a77b4ef436b52d787e6161496b84f2a8634ddc27a542f808e104aa16c0a301c14b3696684f4a8570f149ad54298122509e00b8178a84b20243cf5423870206bc283872ca843010c06e541fa6ee4e22a0ec5630e89506e2b38746a833043c97892e1a5c247da922c53f2489505e2f1941588d61a64259541383ae4c1aa08c70b0e89203ea00878d101d503e0eb81faa81b00740bc53e588921fd63fa84f0833b06749f2540b815a4962a04d4010f1a47faa03c70b0e8d12c632e84b108dd203e1ba880ea80b108425a5403830e0d9c0d85401830e0dd40d853ff8836129a3f9c6370fe620e29fec4670af548d60d19234a7f715249d453f9830a07340f153f7a45a13c29fac5830b5a073440f810f03c520064008812a7e715fc9ed53f189e648ac9f7c8210b554fb60cd8024a7d7075c0f953e98a6e0c4a9f3c3ab0e954f9618b8156a7c71804209509987e642629f0c46509654f7e23184a6a7bb159425353db8b5648b427a53d98336055a40cc62104ad1d7e3af8818a59b4b340d653c3a7861ca29ebc04d0c0a09129e1c50308814f06087881f06254ee69de874ea673118c2525329862a0d6298ec46509694c5634884a4a61b17dc20747598eb21dc2431c8630dbd4b4e2108454a4d3016c03084b4a4af0dc49e0524b807a010427c524980c2149a922c58b275148d60ce8024a45311ec25288030ff948962cc93c2a43b15149dc48638cae4912430c5972639217e2cb931490af165c98648558b4a48d2427c4e5245121362cb92248fab14b43ea48458afe4b4a41ac2a324ad20ce2cb9328846b17c411a482f8b2e4ce2334c5e70cd10a1610f8284893708a424d482d870a492a414c26324391f3e11187ce903b09ac92445b1845249a20f3c59d03cd091e10f82468627165c2d8431184460c4a187c223061d0c361118310850f088c186424b843e092a124c21f04910886110828687fb0f9c1fe4233843a08ca11bc21d046d129e2cc84a689eb139427a44f189ca13c22d7c5970b5d1d1e2cd874683c716740f141e98b3a07a23a4c59b0e911d162cd87448e9b166c3a644ad8b3212b2255c599095512962cc84a4895316642544231843a08c23b1c8290ec51d6642787588ed7213c3b547f390c21fca3ecc8610fb11e9e43087a690032134400477d909a1df2284c8570a111ffe42b88548fc3218c3ff441f8fc2107a3bbc81d0eed1db640e876c8f0721143c1481b90be206a3bac85f0ee9171641985c4903720b42e24819906a17123f9c82f0b89142640c85088ec7206c284441f8fe6107a004c76300111d663ac8008849b087c12645a98b2e16a29eac18f03cb16740f245ab8b2e16aa3a5c59b0e9547fe38691fea3fb16748fe52c18b464b02498c55112612aae2a78aaaa7a7083c2dc52ad8b4a4ab295cc5a32571039e11380e68f6308843d8529384524a4a421c22710854a9e11492a6a49f180c927526d867a49b29e8c621246d0916112824484870894121440f87d6103a20ac3eb0829055e2768156847f089411f4241844a090211ec2250479095e11382568b6b167c2da4255844e0952129c22704a50946113825089f3139c27c446f87de11ba208c3eb0821104e1f58412896b168425a442d87da10b2147c229051d12de2d084b68967168425944b98b4212e225dc5a109751d3e2d1874e8ea7168c3a9432384560c8a8f9c22b23e548460cc921083f316940fc41f38b4a07ca0fac5a503e907de2d281f68eab168c3aa53cf8a8e4aba9bac3c126e90ef61de93608b83089c2e052638572498a9e6c547242d482e2d2920aa797064c0e047d589aa1f529e4c041011d07ee2d281faa78f0eac97f53c58846149a9e1c1e30aca129a9e0c187015314dc2cb81b1263602a29dfc465092d4b0638f92c0a77b1bfc3769304a777) (q (ReplayFast.packedGroup 6 0x372ac8d59106ea0da455a5591956e0e0466a558f8bfe08faac6c04302fd514e3109452aa17185c39254df8e86537ca85558b82f200941f584f8ab13012c01255878a6a16b20fcc59303f1561625495838aae16aaac0c5810b55040e08281030049500629b84df00ea0c4c98d9400aaff012402684f8aafb17542ed86a8aaf71724354557984ae1c7c3108754a78f063c386853507664f1ca5fd4bf0b5907e60fc8740aaef1ffc8ff54fda9fa2082abac393072a076c147455d8f3e20243ce859d01da106c284855d094d50d63cd80bb0b1250d20d7c53d035d529e29e94a6aae7158c2525571a4061d02ab7c1d7042555b62b78396a41b0ecc9069484aad7148c0cf84b52ad311b401255678af207ea955c541255555962a0845caa9f0a3c32f865b0db947b6021804709f1117e31791ec83f34eec9dc41f7aa9e07e40fb819f08bd53de02294f6aac714dc2d655618406557e1db83dea7df0fcc2bf92210fc24fbaaaec3b72ab7075c1ca555983ae07daa57d4af27a9555e8ff92b3264955560c28cb8aaa710a407f84b4aaa31764383551daaa20cbca8e5551a0d60ce4856554f83a6066c0fa554d904616b29ecc1d327b1552e0cd9326aa930c8c00e828eaa8f1654aa2c68b0e81550e295858709b24f6a41ec63900fa1db441e5541830e2f4aa9fc18710c154f601d80deaa7712fca9cc4630951507e297941eaa6f1a0c3a05535874621f2a37d46f0f3954ce348874aaa6307641915499a6b61c6ca4c8740a7db067c9f6531589a6118c20d93148133057c29881cd013154be297853915dd54b6197834eaa57061c0c28b12aa531c343858b808ec71d8c398552782ba41c29a4c599269154962c685b8aa47151c49b472f8a5e1cbc27a53b38b0e061c9d95521839a4bfa9bbd37709e1547e2ec868c890316141f98480aa3b0cb48324099831e02649ea551b8f521dc2a8cc68305ad3fa67f482a505320ac47fe4fe9aa2e3fa414f9112aa2f0a541558fe6aa2b174c3835513809208f29b1c57f26c5541629a9504aa231a0c167550f830a026497f550d809649eaa85c71115c154262ac85aca5e71d2c97985aaaa0f063c0c38a90aa0b14bc29e8af8aa07161427a55018c32185c29354ff8afe13d26f4cafd0a6e37a2a7ec7e108fd53ee2c2847f100213d2a7cc299054a45da651cca30b5553de2ff82cb048953d608081f2a9e7061c0d74d459ad60ecc6a254f187e613caa77c3b319e153b6385870d1b19538e39694e1a56616aaa6fc70b0e1a2b8aa68c53d0ffe4c643988507035d531616181b2a78f156c2ac920ea5af0a2c2f152d189c616ba916c199245d21f643e8c9ea117025c7ab4ccd8c864bd429086fb08ba2f56a5e845497a705744304a1da6b61d4c38d87012609286e0ae94c490fb21f45514a1987e6409a50bc681242927ce31a8fb290ff0ed418a935890fb326c50d8207041e2cec2c3887f02be14c450e8aa910fa286450b8bdb13e62f4c03a84f5102a1d9c9e381aa943314c40af85490e32485c97a87390c5230c450c89f317aa2f4c03984d525ad2866298815f0b0e06144738a1925992f661d98c98943b081c1078a1d11ce2f6250dca1b154532fe38c92f49947219440f4bcfa45a4e22557d3012965286e5578b3b1936328c5e7815f0b0e2abc27a88150ece4b4465f8ccd29a2080c50d8c310712331603981aa997f057c38c92f5197e1bcc37b8cb102fa4bb4662840f18620fcc1be908aa9ab165434084908303057c84a417d8302003c0be54d18426532617f94dc979f2f3c65d818729aa4ed25e7c15f0b0e326c5e794d10a0e061c65e94c928615346a708cb8a99332f49e3c38918614b161db83da998f136405d884c9973057c4304bcf82be161c5e78203258a061c66384f5245620842d584d925da32e2962c15f0b0e4f1c50a4bcf82be161c109811305fe331c37b92c5259e2f441b38bce994721fc65154ad85fe20da9e3d4d125994bbe2a6864308a94b160e6815f0b0e13d4406810f196f4f1c1ed4837a9724e8240dc81b086620dc31c487f90fe327a5eec00d0121285e4738a1490ff326c59d94e310fe083c35888e491cf06140e6853102be161c96684f5101a2054087879725de078a472c3b5060a0f6a43fcaa310fb14c40af8587040e083c43e887f17a21c444728bdb06ea50c2472c15f0b0e061c37b94c9179d21fe298815f0b1e161c0e6818511ca32dc298815f0b0e21fca4248e5942e21fc8fb487d840e21f447288e717a22f749628cc317b54b162c794ac90fb057c2c3820f10fa537c0c2853102be163c2c38cc3196f4d0c9628cb6998714c40af858706ea330aa6fc7270a62285ca6f8cc38e1a50c243ec1850a62057c2c7858710fa28849a18cc3258b01d49664a218b1e4fea50fc1e510ff4b1427a487d8b1e083c43e887f143e2884a56c5492959538ea718c9ea9d705741c08860a9d305741b38860a5a3057c55792d0a9cf011406e52d18b0e4b42a71caaf1676538c55154e5815a0092a71d4db1941538664c83751949536ea6d91faa9bf285c1ba8a1ea9bb0ed41ed54db904248aca6cc58729af057c27a54d586e230c2a69c3bb282553460398c30a99f1f641d354cd8b1e52849d454cb82c253261b392cea98f15b49d454c586ce06baa61c0a7051d53068fd94bfa832207aa5ec04124f552ee1f7857aa973) (ReplayFast.packedGroup 6 0x52ca9cfc3ab072d4dce18a8398a60315cc19e8398a4e716842d28bbf01da30fa92ec6210d5d281e2d0859f141a282425f8a06a37316842d1916b8d621aaa8b1c6211085456e0188230a25716842d280ad00ca0442848d0911e363be41388eb4a253152c2da51178aa21ce2848d0911dfe09d4757509184da09ec75f508784e209dc7ca50858a9a154404a507d80660ff493080c4a0f7196c15e9292a0eb17bc83a925d0cd541d601891f0a02b015c30682f124e6092a6eccdd9210a0ce48944dd9865e0cb48394dcb82ba0df44304dc78a96082c957435781da13349e081e6866f106c26284a686631b94191432986524234897833123710cae6e58dc7098a3762194c329210e0cdc895432986520cac83a415582aa0d5c1914dc389ae370a6e2c4c1098e37126e1c4cb09ba370a6e5c4bf09a2372a7fbd07121720cdc8734fefa27e0cdc8e64fe58d3a109c2594fcd88a617dc02084149f93130ca464f7f89ea489c90944818a5a12027bbc533098a16aa7b7c533062518262f386089bbf0194abc4ddb89f614142d5930103c93616435886d10124c4425284fb0b5535262a2808702e60702645c0410bee114c2094a978cb617fc160868c924f18c43178c7c921b0afc02280e491c704f424948bb8582563a43dc37f06d20e0454b472f98fe1cbc00f85db11c61d0443d83db05f6322a43dd35b2706238c63f872f0e8216542c7801b0e3e1c241de8257252215f41ed8d4905f225644af801f0026037c6c2890d124e22ec48c909110f5361600f801301be376c4c0888712fa231c3188d849bb756ac4ad4d498bb6007c645c28f2ad9238e471859518fe1cbc2e685db19161a346a483da9b13057c3f74d49857a55b2471d35b11c631fc39783ef0bb6007c00d87530e3e14841ee83db041207fc36886a9138b041c25a48e398fe1cbc0098023003e006c9ad851111c61c0cac548e3991631fc3979383077a238c49489c499171d4c36883da9253260445883751a91238e9c185a318fe1cbc1f7935b0a2e15ec0eb8c8b0026176c2e6801b0e3e0ef4358868d2b5e095c948892907b60be404788e30c623624898910b04ce3dda6c4cd8904b609cc7c14d899f4209748ae48e390f6247c47188bb11ce226a6a4c9bb130222c49d988da99171a2c63f872f0026007c64583dd01ba05041ed4c8b98fe1cbc1f783eb0925260e29e858702be13d440a87670f2e50cc0ef80b9110d24a64c188b3137a237ca83892906e24ed2643c84b1049320e2c9859524f53206217864498ff08a4115839298bf13449f74c4f98ae18bc6274b35966a09c4132827d1edd2cd662f827704be3dfa52dca5b1669317eace8f72966b449c158901294b70a941558ff28e5f1cbc1ed4a11801e037a501ca03052a0a9488b4a03a2420a648b94a01940240341528fee94030ac415591208e5f56e49cf935b0e3e1c6c3849383077a56f42fa86ff29325524aba937324060be43a0857d0b1e1c04300860314b635246458a01166a31fc64381651b12280c6418c5f06d21cba501c0bb141a28446408a029b1340548f98fcc940331445008b271b0b02ec8194d49a2b63fdc885916b22c647cc23c907b03ba0ce45b44c8b8b1e15f46458ce314622d746958d192b4a34c2645cc8b1a9234b468d8ce5146656946994d499b0a0dcc6c48d4919c256546944d899a2a565466d4d859b12352481991451a82361419981dd0e5d36266a38d8906fe56526a4c4d71a96096c8a24c8b96be322c5b18b7d16ee0dfc26b8d4a99170dcc5aa95b516b5296e3a0858f0afa15bc9ad871b0e124e0c1de839523e6322c6a48fe50c62296c12f90771a5a05945af4a5b9f922d7c6ed8a5b02ca41f26edc0bb1bbe376c27195cc9fcb2d747f28a31017634627f2cfc904be3f1c0b28d2a9f933f9419c8fc89a93338c3188ce49917322c62b8c511402352462c8b2718aa424605d95b51ff60d2c8104c8b966a31fc643816520ee322c35f909e99170ccc8484c87966e2ca45978c81166531fe6458c7f18c2321c640c3692b692cd65078b35191e322464084d92b9b05949ed5373a6e65732abac5950d0e1d029b9d5bd2aea1bfcae083dc99a33dac85f825d216530ce618937318663342ae6d5bd060a55269ad85c90e361d4c1de86d105f65522a4cd5bd0b9217ec3a0856d0e02526415d956caaeb56f42fd9574ab97572488d82b12009572614f82991fe5571e14f82991fd957167ff82b1222955d614885c926b61c6c1de95498e821c04ab695492ae952669ad871f0a421d4ca4c82ff2b6e1aa2aded35b0ea656f49a355c3ab860a7c1589118ab87400c14c8ff0ab830f2c17c820910f956fe1508ffeab7b195c32f95bbaada1d02adcd35b077a1c7c12955b7826a12d2adac53509ae538a055c1eb0156041aad9d3590e8156c62ff8240ab5f0b1c1ed53db8a564f6a9cfc30b26b24e7aa70c77f10552abe2958aae9a9714d4a704d499a96312c3188d48ab5b02ec09755ab86e6566a9cfc30b0e8256ac1ed82bd273d56ae1858392ab53083449b55a78c0608faad2c1652a853f567ea82991fa1568e022823ca73f1d4c9cf8394a9334d6c28b85112706168c07185952b265262ad0d1271fe60abc8a4559f9fc643fc15190cca9c35384398559d84d64412acdc5350c62566649a85acab2f00740bf559582ca1cbaac9c0a523da)))) (q (q (ReplayFast.packedGroup 6 0x27c3df82209a47168428e859f0a3e16946938d230d222fa469086f71a4a4f1c6778e9d06c1194e1e582911cd63b747769301058e3d0c32987bf05094cbe12d8e56a6033b74790825b1d8949ce2d085a324e63c1450386aaa4e7386472f80031dd20f2c14883250ad21efc3d88ee31e8b0b043a047bf8f7e1f741d34e19800616842d280e9021a0be477c8e191d9a099c7a252418d222d5a8dcc06504a138662d085a51c32397c08688430c363bfc77c827f1e8b382409b8e989c3338647a28e690c36095402f8e6304f237da7a2c27b1cc538662d085a5021a210c30d8e19026e3a7c13d8e9a9c3346e47a28e18a37309f413c8f1aa123168c2d28d091e6e4242691c5a10b4a28c45f780ed1a4519ae328866aa12341d45f183af17c141d61d883b319d13d1613d827d1c1d3b4e76a8ed29e6f15cc9834f3384b23b22786cf0d04fe09cc75f4f0d9c3209d46ff4eeb807a024a774d0911e1a3bac77c825b04e63ba2786d0911d5e3ad413082791d52394c6ff4eeb84b209b41378ed11ca6383a774d0911d9a394c7044ee780be095276ac25304a2186c02f8e189d43017c1284e9d87ae3a92648cc911dc23c24791827904f6388c02f82550c363d02729c05f1c23186c12a4c919e1209847914a078ad254da176c5a10b4632446244003940e000c70883cb0522394c3ee87c905da3c22729ca0707960a4419283a69c2316842d2811324e65652001c003140e16842d282f907ae04344ff92731ca532463488c3e8007281c1e58003052215cc2d1859f0b4a0e5418a959d1daa1da474e8ea11c2232445e593a115413a762b98395062a567450383cb00060a4419283a50fb61ea48ad833d1d713a0e9e38b0c9c23069c2d085a503ba3a747418209067606e40868eb91c223994018811500a201ea76ac3250f4e1f648ad83a51d72077419d8e829d4315cc1ca83150b3e16945df8c43186e4f1c37b8c469cef2efc6218c49186e4f1c6234e3f8226084a503ce3f000602dc5038e77059a0e3461c8e8d9e5639ee1e783cd1df139de73b95cf0ae60e5a73bca0700060a442d085a3057a3a9473382fd0d5639da71fce3f1871365e2998d969c7f15cc73d8e3f07293a26a8d80c29cf7147428f8e7b06b93a163d287cb061d39eeae7851d0a3e0d7c92e8e7b1cff3c8c1e98f089cf7281c0018291057a39de79d8ec91e8a3d2423b86b50ca241d2733c59f0b4a085a71fc5a30b4a0f22719c59f0a3e16942868215042e02040e24e058ae614742d1851f0b4a0e541af83c89bf7095400d85e2940f30e40018291064a15cc28e85a30a3e169419e834107320e5415c83c9068a0d7c895859f0b4a281c77a8e991cf6397c0a88287042e00bc0ee809d0fa2044c3b980c2940f0f4c73f85e583ba2c922ddc24f06bd0bbe02f82338c42095201ac34b0491000e1488e3f000600d4192958b005a08c43d387c504660bc48dc8f48846716842d285e4806b000c71f82d92b164c041928035059e0b3414882331c3e39dc1258e6b1e6e047c503424b8b421694ae642338b421694ac782331dd6386412595cd1cd1092eac785a10b4616ec9208ed8846716842d185eb04661e9c3e2824b1c0a0bbc6fb85bb2482380a177c5a10b4645ac2d085a505e20a0e089810c849716842d2824b2b9a17ac11987a70f8a37ec14182ee9bf717ac11987a70f8a37ec17882838d8a3ba473385bb1da9092e2d085a3248100d6001958b05220c9401a82c31c96563c72185eb04661e9493a824b24ba38ca125c5a10b4a1834125804f00ae38940568110806b000c71f958b05220c9401a87a70f8a0a0a73bc13d1d410a0e148828305de46e47a186c31e6d1ef62d085a30d550a0e1e785a5079614742d1851f07a63c4c1e4838d1e4249741af40038522562c71f8e4f064a3b9c00182c305061ef201ac21d046a08c411980350bd617bc7464dfb87a63c5c08f8e628507044c14182f08f7b0a44ac58e3f1c9e0c94773800305860a0c1778e3f0b3e16941e583d3042e3a6a2f2c1130236049ca4642838d7a1adc7994003864a562c71f8e4f05b24c0414882cf00061e943dc82828b7b1954110428385223b9c1418ee90d7a0bbc1e98ee480070c94118800304650c3608980de800717ac2f885bf0b7a179419280270002000c01680351cee08843de87cd1bf63a1419f830d1e1937ee2468413246637ec2298e889dcf087414887c70f861ea43dc8235046208cc000802d006a17942de85eb0bde3a3416182211cef3b9c73b848d09ee5432746ce8d1e7938fe7848e3f0576393a308c0570c2138fe78495b91e560c94ac58e3f0f4a1ee42d085a30b4a573c17c82fb07ae043499782911de21ec473755cf8b4616949b983c8ab9b04c408655bd80be0092adcc57307560e5418a959d8b461694796cc37177e0ecc6244e3f843a0a4411a8231046600b401a85eb0bde567474682c91c7e37d4adc8e289d1b38747468f2d2b7313dc7e655b580ae092aad7c5a10b461b44355559d9e7a0b247215595821a39ba308c6110495563e2d085a30d9e1aaa693c5a10b4616945f98d2701da28d2ac5d3011d91552602b860d049549762d085a30cbe4972980d301057e393aa83c1cd0b06077a503c5a10b3e28245068a0709961a1450754b3838a0852a4cc81f278152360868e66a6e715cc9b953ef8e7218ec98553c18a56) (ReplayFast.packedGroup 6 0xfbc2ed83ed0baa3c3a790c3eb07da17542e685470c8e115278fc0c1111d3c6e43c88d5119e233405e8480966b2cd47bd826b04ee443a789d1df234a1adc8f04f0f8d4e12ca786c51f038d3c1635384ba9e07256c762c69112c12cd67d8916d04ba450a414cb351d8a20a4885826f1f05116e1f583ed0a9e116a77fd5c72b893bee3a38ef98a0e079277ac2f907c53bb6009801f1db20392772c2991e9d3b7611682b32b853ad61c8857a943f161c50f49738b4613a41f687211d6925be4b986f512dd26be1f5815902ba13e42a288a2934b26bc25f84d1134926be4d784c513453b661f583ef29a93b562c084bf08c653f49e04ed387d60fb4046854f08ad3b461f583ef0b2a1a0424c4ecd87de0fb4a584ec5966a3e6c890825d22a93b0e1f583ed25dd3afe2a184f89d73154427483ed0e323ad60cc8526955f2abc0f24a1f82ca073450f4eaf83420d82755c2bd0d193aa64c683f3132506be1c381ae9d3b03ec23684b49d33162c27c4e7f89ee105264ec54b257128562d085a5179a285464e4e658b3e328271dce9103ba393a3d7c0031c761ebc6184a1581da2852725c5590ace4c8a723c56512651ebe3d78e849c771ebc7744e339c660a941598f029c673abc1568ec2882f011c2fe84169c5b1ebc0018669193638b470f8e331d5e0a641598ee3103a3c0a719c7af000619a464d8e2d1c3e38cc14a82ad1d5620747614e33800619a41528c9a9c5b000c3348c9b0f5e180c1208045009200fc7198e059d320aac7164bd985323bc23d7c5730f5e4e7c3d78f2b1d3a573a3d7c0031c0a1ebc83d865b051e003405395b117b23ae47328e3b056256bc79385a1193a127c7924e319c960ac47624bd98f5e38145ec80030cb60a3c00695b1014e1efe3df8e4e97b3000c2d185a5179a329c79b8bd89c130cec1ca4e059d4a0f5c1c68e051d4a0f5c00186691936498c7338141028638241818c390daa383a704ce091c620acc72346699d4a19a473f4e9b851e0e6273dc22b04520e6240ec0a7298919a633481411cf5087e10f881c9d2b3b84764825d1c453a4e2e8828e9d1b30c4742cf09054a3b2273dc3cb1ccd39ae7358e7b1d7e096c76c4e7b84d209d47544e6b9da23c6c12f8eb49cd3180c1204e63808a56c272fc52b297d39760a082169cb717e4701c045048137de139825b1c05210609e82168cdb3b2477882931e1119a63348e6f1cb63a946fb83cb1d1a15cc2d185a51c3e21043368e329cb7396c7524df79d4a397433483cb1cb6397c4208e331bee3bec1e98f129bef15cc2d185a51bee19b619d8399225619b41e44df79082000c6fb8c309cbf398c1e98e5e9cb70f2c73386691cb539763348ea51cf6167c2d283cb042e396e09d8e6e9caf186c1294e4387920e5270fce1f1c6e0a947184e1f85620aac7574c918062324270ac015051d1efe1588ec88cd339fc75283cb0f7e390c33483cb0006387c2d08e4f1d923d2479d82b11c29390e2b98e67028638cc19d839924c6381262fc53918bd38e62fc8e249c67167c28f85a50a1a52ca712c03f0481387e2b9839924ba3812704c2b11c11387618a83c89c1f3c347078eb48f7f1efc7954e0f9c1e09dc78d4e1980fa1db43d64e15893e3272705c5d10d19382615b8ec29bff3a4c74a825b1d3537de6fb8dff1d5e09cc7044dff84f209b46ff4df79df23ad41378e0e9beb27644f089ef13e24f1c4f54d2780620274648ce89046d210609b8e66906b0dc404c47658eca3be4757825b1d991d967998ea904da3b42371c5ed1069194630d805f04ad000e001865105b23242336c51d0a3e0d841af8669871a573a328cf230ca21d94ae7866d0a3e14741c6835f24ba08a41448291064a1b8c11c82b905823bd47828f030cd209541a08e331d3119a61a285d50c36093c0128eff029e19a414387cd10811b8e764866d0a3e147432887652b9e0e341af822905160a241a2800305220c94116827504e63ba41a182bd0576349c7868e1d1c1637d430d85f50bde00c46fd82370dc63a12693c05f007a09542ea861b004a3cf47218f0f029e17bc0188287253608da3b2cf370cdb194400185a30b4a0f24336876521221efe1e68f228ecb3c4c75c825b04ea09cc769466d8cda15cc15c83968cdb000c2b98ee9067a0e52329c62104a519467848653044e386400183250b4215cc2b885a305f20bec35586510cda1d947908ec504720b143df80b51e7e09fc70f805f04a2095404785d5004a05ac0ce47bf8c36095400d85a10b461aac113857104760b1c323866326151d96192829100060f2c70c86530ca219b43b282c70f5f15a43a047659d561d94691466d864a000c32885a10b460bec35583cb052208b4691866d0f5e09d413993731da91ebe77287658f7e1ec2336c66d1e4119462d085a305f61aac14882b9057a0aec3288f211d8a19b613a82731e7e394c70f46519d92349c78f8e390ca217bc01882370f5e1d9433684771e2d349e13a82731a4e017c12a861b1c863cf401886510bde08dc3d787650cda11dc7984d279bea387401886510bde08dc3d787650cda11dc70a4d239cc6395c13a82731cd2394c6fb46539c32000c2d085a324e60be417d86ab0ca60ae49808d231cc64cbc72d4653864a000c2d085a305f61aac17c82910ca6348c7318e5d0caa349c72d825b1c4a0b1472b4d278796)) (q (ReplayFast.packedGroup 6 0x14e439485032ca55ac617e82d6ad5f2e343188b2aad5b106c25e8442a45b023491656ab82b206fab54cd4f189a5a7c69e480b90161e8c0f156a78b1207343c38789021e1e4c0f181df01d202dc060814905fa326ab52c7270c9a43f4b51c62f0c6a31d254dca9b19355a8617e814cad0b0dfcb4255eb833206fca2e95eaa52b019c94a569f8a725142b4ed509280d544e0ec9512ad370f4c8735455a8aa124a958c3ad031e4ac2b4cc3c921d55a5e0688144a4a349440f3569586de2d3a553c0c1154d1f462a5893682d30a241cc402b8f9e054401581690fa117c62f88236ad271a3cb2b5691870e439ab47d5770f395a368f680de982f305c34f856d2d1712cc290874ea67312f499c56898f961f3ab43c53507621c2c0c2959d1c9659d640f9675241d5a1631a872aad070ffc0468458ad0314542bd567f87fe02349db567d81b20532b3dc387156959e61e786caacef58ec428885b021e4c448fe96758ab616b2a71c53529c548ee91d89cc8e6718bc29c87328ff3134c3fc5673969a057c55a56718762339ab37d2050e1a0dbca374acb86de0dec1c38acaacdb0e14acd566b870a0b941ea53df897e4f7ab34c37f2c9531861c2836f18c1599e1c2837b18a559966a7837f18d5598e3bf8814acbf0ec4b2f566194720da451e47f98b0a0fcc31787f8acbf1c2c43284ff18314f1639193c4acbb0bac6984c63870a0dbc631565b85ca310ab2cd24b0389595e39083c30ea959562fe840e8ff314e43fc5653888a594603781be95370bf454d564f88425312b26c7010dde178ab22c5390b0a4d2aa3fc4210a8e2f543008454a78714bca3f48138eb61dc23c2c7852c8a104a3fcc4f1102648ac3fc88532785592e318872a98333064396446f8cc211bab24c4c324414a261f69288ac8f0b7c6534437886e1422b22c5fd059d590e1c083751a79590629f91ed2c212f56210854717aa56aab1fc5fd0be61152399c7ff0e65586e1c3853d0e160ec4b0d5251a4a204aa60bc69f182e4ea2b1ed3050e9d1e3629e80750c5e06c43c6872aac771c341b7872cac730ec41d68d8eac6f34c41738c429c3b0e6470e8396ac6b0eb46795595821e4bc4aca5633aaee1f92b18c7410dda480a667c72b199e1b1ab17c0452bc158b62e685d50c8d1c962ea85df0e4a54bab15c5cd0baa1912b14d5010c893c162ea83ed0bb60fbc78256278b9e175c32354318a5e50c254dc08d0299274654d807713a1589631890fca8930134a245623a5824a42b10c5c90ba2191ab0fc049048558762fd8eaa8ccf199c366561b8e5a214408792f128364bfab0cc5bb2405028e0518106ac2f18c487156158e461c7490145dd8b9e177434656138c9a438a034c25104a601a49525611a7c63a62b07c25500d20d72a8fc5cb2a3d58361529148ac17089411482cca3770cbc8dd56098c5e478ab03c5110a260d7ab02c0730c62203ab01c6b10c62313ab00d60115ae0dd46a6560187020da457155ff87122a92afec5ff048557ee17d83e2abf31444289835cabef06141ad55f581da129aaf9c70d0e1631a2af8c52f0a7a2beaaf7c603058a380aaefc38921cd2a76aef8ad306fe2a72af6c7210ea91436286857a9b9b14bc29c8dccabd73e1c9a74d859b0a1d2aaf4c4bf2b01579e2ff8244a8af03eca2b55e585fe0f82af1c289072d57863018242abbf0e041c48c54a93b1e74a4e55dda2ee0a9488d55db8b4210847bd55d987721d4aaebc5350b0256c2aeac2fb07b5574e33985e2aba3462415091e6ab9f14d42d688230ffe4c64a1155cd8a224d6aae3c4211d3951c63869470ab8b0fcc8eb55b980be024aad8c4d127ef0fcc9fb85aaa9230ed418a83db06b252441a155518b925542ad7c22506851d1e7258746940b18bc3188a04ab57151c96c55a98762219427f923eab3b043c978959ca8cb1564a3248658e160ec41ea92b10fc6159c432559d87625656a03856725fd563e08792f103ce159ca03558b8a7a0e1c3985569a2460a648ba552f87da13a42935517aa2e12fc5c9551b819e035401253cb8a8a05b49e55517897a13445d55299a53217cc7055513863253c2a7ec5c90ba2192aa78c19302ad5176288945ca9ab065c0364f878456089c1af4f278a1e3e1a22dc08d1e4e116aa62c45d08ae52ce2fb927aa91f016c01d8092a91b153c0e154138a5e1cb2469c8d311aa0092a04c8c7118a00923fac7f508811cae39584fd0e654fce0cb808503814dde29c858507e64dda9f8c7210e360c8a9edc5b50a1e144c25a857903e54e7e2c294f09bf7089c6fd501584ca40529b9c583297d4d5638695aa9437061c50d53358a7a5022997c53d291d4c8e2999334901f14f440744b18ada12c2985c53527e53aae32d8eaa85db0bb4622432b9b860caa6e2c4cb1b89421e13a9086a60315fc9ed4de9aa0a37a2977c2a52a2d4a6e1e193069e57168c7954e7f8c0239fa486c0a712194a1601f823ca4e714f4a9742358782504a10ec21d04694976295857f27e1443e0ca910e9d3314fc74c52298a9656a28efc3412a2545b634895730e91450e25c84b7085255a2887c1ff264d424638d93050ea53dee27392849e9f15ec258c0af09613d0e39093549e7f118c9144f3d83ae16942ca857a9e6707f40ca81c725f64d3a798c463066d3cae27483ed0aa21c542934f278baa1734769864a9e4b) (q (ReplayFast.packedGroup 6 0x560441187ff21235a7c5954e7fa4b62dca6dec635165532560ac8b8528b22e223e6c09b1a06026c48b87cd0a6a32549b98d08992b026c11b8c5b011a153ca358ce88f9b245c3e68c5a991f18c44964c858136340a48ec19302d607023e6c237011a153ca35870301361f349ad874f0756194c6818237011a153ca3581cd013614d42c185ad1eda439c860881f04ce043c9ea8c5c8f9b153c290946302e253123ccc703171108de48e87992a4a08da3ccc917030a026c6428c95191e1e643e68d56992b026c6818c85122e026c64a9325104248ac2c1853d2aae535c6bc4c95922e4e841d582370b2a0c54983839303b61d043458675051d3216642891701361c0c3e68d571b7a0e040ae870b2bed1e660c283810f31323e6d894eb1aa93226008802102f108de933823698cb14f41c4863126ae4e1262dc09b19f5247604d8ab8846f026c11b8ab89237029407247db8dfe316a3e6c18529d6335a2dfc42f2d4908de48b809b123a1ac448d834519120c94381831518ca437c1d5935907261d043808a970cb642e4346829105860e9c7f187db00621ea43e682370b7e0c3a644c92321cd247604d89170a7a24746448db918e6368c6d8838902be3252644c53d122e026c9928821245632241c48c6d18e2057ca81491d8136245c642853d123a323c6dc8da3192a05743818d56992b0614b53939c923b1c0c48e4c8fa64a208c3ff853d030a026c5e98703083e3572642c91701363214aef8c72990b32149d04c89830a32e46804c8587564d8448d4c65830a073497f93a10f3a31cc6d8931907124e1248dc91b21cd3186284882298b742449ad4c578afe0584ae74c518e1250da625c4dd09ae364a492c4c51b59199e2fe927a85bb0b743334923923a2a641bf8acc923b0e041c48c4c923720b454c837518b9245e04d8b50922b433415090fe921342e412c90c0920f0fcc4d94905a40a2ada480d69b21b523f60258e7e90630ad486b475d8a1e12d2316c72d0b8b2144b4e885a862313b42bd409ba73210bc39381e12d224e5404d864d0b8a0dbc3ae831118ca31a431783b1079243a2188d3992d224e54b62809b0b8a1d741bd836f085e1c9c32690fd0c5a18bc3158c4f124a248c64a8703062a322441885870762073449992d50e7a1cec0ad83108ebb0dbc61b837b06de066439083c3252e0d722e2c09b272a5a449cc85c50eba18bc418c7d1191d1d769cc842f0e4e026c96145c5a73210bc393809b0c9a5b149ca969102261d742e290fd0c5e20c464a475dad8a20bc40f810f240a4e5461b45c5a4b61d7431785c48ebb1c841e187550d1e496c41788251096073429c93af0b8a1374b3c45c5873e315a04dc09b24ce4e54621409bad8a4e549cc85390b0620bc40f88211046043c91587ff240a439c1bd88fd013657cc625870318c20e841e983510e5213c417e843921a5026e9cc9691272a5b14417881f021e2084915920521ce23f41bd85830a72026c3408ed90b8a0ec4ac780e92d9117162ca8c5b0e06544c64684f109ea0fc40ac849108d257aa04dd69103324e649ca96c5039a20bc40f810f104248ac41187f7240a439c47e837b0b0614e42ce89010e160ec449981e50abe1cf439d8505031a06242e28907120a24244858c5109a25914b33854526be48740e3947d02b2026c037862d0c5621343af803308851716b6281cd105e207c08793990a724e542c190e706f62084915920511fa24041d881e5031224cc39d873d0e161c0c18a92a90c5a18ac2e28917122a0c422e2d64512362474188c5c50eba0c4486f490198b6321438195b1191923f69c98c369063160c0e68539076224cca3a87d30e7a1cec316862b07420bc43e388fd120220c2b65d3e309f15b261d0835105fa03640a456c5a72a2c92a20c41b1ede207c4019440ad870e7c67353af903e208c08787ff275e0792a3ac70b10ce1cc42ac947490cf1c2c43356958b2a036434593beacf743f4aced2c10bea192a954c82f10461ffc9cc85390e5110de1c381850a721674385959d0762483c428878725fe157c39892a9086e1e72b1cc37b2cf54e669cc858f22525a429ccd6912d8a4e64b4a9638ad735b045ad56999eda42e412e90c0ac73153c04681e128d658e4b4c551382d6544ab4ad69527325a44b5c96c1873e3382b5cd25b18c6439ab27d64f01f6487ab4acb5b27335b14b489695273220bc40f810f245a5ae4417881f021e5b040e6808d0fa6079c16c80e902955ae690283b119f14e6629a808d2d7248b4b6496cb278e5b0c5b1837b07aa0b641ce8b3f2cfa2ddc2c085ad103e563c0749398ad9759dc5c056c9875a0ec45c056c38a6a5b0ab5cc54f011a1c0ca3590e706de4d4c5c08b7b03060ec48fd881f021e4bc4b5c5695ad225b14b4a96c121cd5b1e1cf8cd4ad8320bc40f810f039a4d4c0c196c0ad2b4e4cb4a90e6ad8b439c1c28c3aad871f8c3f4969da5e24c44b4e56c1879a0792ad4c2e70c6256a2643cc870d955736ae692b8ad7f07340ae950ead235a44873838515295af61d08aa2acef14d4b3b56bb8c620b9c36556b9a80e159c0f256b78c0249eab5ac0492bc15a3eb4791fc953702340e081592a0e0e8c05b8a9aad67371c68153c38a5e139439493c310a2216c40b9311086216aab12c14501d2078c0c1935298d71c9c3268d9b2c4a31aab29c7f70ffe) (ReplayFast.packedGroup 6 0x1314194490f846e05ac2018539088e026c0cc898b02b223242df8409885e1c9c34089251db212542328469243a10242eb8969121e263c325863506fe13148e448c9816e03443b188cb119248724c5d35f046d24962ca933c923b594c2c1954c888b14e4395923d0889067611b84471b8e06746424799971a35645e78db28b9f137449244f58a72262a0e4c7272d4610bc3268b73171a2d941b484dd2391067604d84030b7e111c340816b080610bc11b809b033a06fc0ac81c911fa12520e4c5390b3a02dc06c80d70ec62d946368b2b193608f45b9822f06fe21440c7870d1eea44bc7588435102d0676223868102d6100c29c8595013607240e685830b5a207c411810f10061ffc0ce8145092e03a4230846503c60cdc2838d531cfe31ba0cec1c9080614e411b80b7033907262238ed90d0205ac201842f0b2a08dc04d81e10376051424a84970f6a15d42b8846508d2119c088800b0032019c03281c9082a17dc595863519a10c467d5913904ba459a0e4c1990a8a1024293871d039106ee2238ed902d6100c2ca809b01b2034406b8b6511922cac64d823d045e06ec5c385a108ca554c0129283062106ee26290b082d708dc2238dc70136340c11b84f502d6111c2018539085e026c393879903761934b5185830b5a208c3ff85cf122f13748794799810e1c0c21786810f32125438084148f333b6429c80d10f32160c2d688230ffe544c9a7890f28a225da3ccced91192544c9a745cf9afa5a7c63a4317885e43cca2a84dd098a11946d641bb82d61c0c201809b17122e342bf85a910461ffc636419dad561d8a0b5c237088e371c04d8d03046e13d42018539085e111c04d87990b7e021c38185950d023b6418b9455092a15e423484150b9e05ac9a781bb03390c5e05b80d901a21d8c0ac95eb062e39a41a14799813608dc38184471192232c27a8087080610bc2ca816b03761e64a2a857908d20674af5479991960344a8995ea89eb08dc223809b2d66245c11b81bf02b21c0c20185390136160c2d68821245613d468047638b06488ca8344038806111c62d8237133e31aa201cda10ec6073411b8c5b011a111c54d87270a6a160c2d6881f1042043c3c9840302b2541c05b9624880702342a7891d1da64fcc0e08f270306117422b81e32c4e100c074969700491d8e11b8c5b011a153ca3584471536267c6e3809b0b3a1e645c68b73171615fc0c78c9502b21c3429784e5171a2cacb578373191e1d8c4298419245650e264ac52f1192371c5c5808d0a9e51ac5b9891d1da64fcc7938b2b08ae323c201885b004a4c44b2793c109962e1a63cc4cb1b2931ae2a7808d037e4d4c291819308ae100c0bf4a9ba5da111a0b5d46b257e021c040816b004a11a40689454933f267c11b8545088e1c9cb3f899f013631aa4cfc2370a8a111c63c8727013608dc223899f1536371c6cc8d9f1ae614d464a4a9b9db21a042a28a9b18f302341ff929d26a52a6e4c3959d2779267e11b8703013606644cf93532cc9267e04d8237088e165434081991a924e4c4cf870b1b8e2a6c31496831b3214d495a8b829537026c11b84470b2a1c0c34081991a9242442a28dc718f202341ff93cb08ae1244395846910a64a243c989951536232263cc09b046e111c2ca8681033235249c9899f0e16371c6cc853518f22e0a4cfc545133e376c6cf50918a8a353c4b48ddb811a0ffc9e58457092211a49444447888e368604d92671a0531c628c819726611f362138526888f111c2d38c710f9a08dc04d8ddb212236845c28bcf979e47ea848c09b18e2111caeb8d009cff18d41bf87309bb714d46a88d5509a21604a2c83f30b56056441187f7252e3132223c5a718e21f3429a809b088e376c5c2898b8b06262c2d64ddb888e169c63887cd0a6a026c26885810b56262e41187ff085e14d44c596a898db42445b9498bad0a51c462e4447846e169c63887cd0a6a026c223898b1b4e35446368b850e1618d41bf8c798b0656624c5c09b18e216fc2c08535013608dc2d38c71033215143e68447131631e438584d10b5620843c98d4929c60dfc0e1890f12222cac0ac921d2a0e02dc0608c9b0dfe0bf41448243059931e629a858109a216ac41187ff18f218d439485031cfd262e11b809b12d225b462686351cfe106420d921d1d3a354a223c5450332139c29a85a30e4225cc29384191bb639fc4c58d5118da2e141bf81cd0b0616b49d788230756111c3ed84dd1b4939fe29a84d10b0216ac22388229bb718bc31a890f277231d2223c7f70a8a51b42234dbdaa02191a69ecd5d26e634f264ad373170531c604d823718e2023467d4c71846e026c0df8cfb0a9e4d4c291923308ad1f3604d8d031cfe1f34638842f01365a92638c09b19fa08dc381842f192a021c208808100de14e404d84d10b0236f40e690ed07e636dc9b985390b56208c3fb8993132235e46388635088e4a0c9c68dda9b7b14e42c084d10b56208c3fb806f0e062e241f98dbd0891325604d8cfd0a72160426885ab10421e4c11b8703013606fc0ac8c952a0e02dc06096a1193539fe64287cd0a72026c73f85830b5a208c3ff90e925535a7c61c50e99cfe160c3e685390b5a208c3fb82370e06026c8748d791aea51641f984d102b2317494bc6352ca21122874d25b046d39fe3e68539046e026c73f8b8509a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1aa3ed3b927cb538409553c3a7864f92a3dc3c503ae4d6c3a98525281607eaa36d5fd05a608f2a31c70b0e1a3532959c5350c5e16a495987289ac700fc2fc8242989f580c62786351ac551461f9919ea8871bfc9b5543d8682587aa1dc00d02154f6e9ed95a0a8733d3ca544ddfaaf2377c0cf81faa64f081c49b8513264d00d61308034a6df328464c8ca526de2f32a1bc5350625508e40192f10955507634f944ca80746ac8e6826d227d4fce00a8254a26300bc0ee80c2a23b44748988265220d4f9685590af04f642ca9f0c37d06fe2ac29eec1dd16854f6e15282b30562403a9e1d3c304e209b487153c3a1aa09d4868442da54a10b29dec3cb159647e29dcc58109b216ba964d2c926f14cfe100819527d5140e1e5816a895712ac254850328394cf6080933d040a15b42b784b5247b148c0f95225899a1e6440f9225247912b60f481e70a0a141c2b28567095a4cfc3a64329903e0ca2405c463098603b42c480bb039a078c405879b0f3e1f843be947aa75f0b04af3539f822631b46cc84e11b714dfe9bf81d31e654e6632d9292a6df4e6459d93c7194e073429a8c970e5e0eac9b787031546327c1ba939d82be543a9ccd39906fe30c29ccd39915462cec9b7872f194e14d42c185ad10461ffc20f539996764e360c294eaa6df443c5e683b5077232649e38ca6a6c73b9c0e35361876a0f729acc5830b594d5e1ac85d30e3a583a0d1c1a306b914061d885009f0f066438c8f86a6a3190c4984501a5e2043c28052978c861a0436b432983d2079c27f83288f33200c087879889f70b94a5b42dd8f3e0b7440484fb095548f62d783130aae48f26d0cda1103e4a5a99ec20527b512c62bc84b098b7076462d498b8a56262a6e6c5351b994cce296939ea63704c4a474f7f8b0e3dfa966c4e72b2533362a68ccc8abb14f4a1144c989921572965c19b2ad54b0e29693e4a57f14c4a4f52b58a624b326ecc3671bb1111e29984df01da111a951c3b10d221d22338c4651cf619c26cfc621254519c66cf86710c0211126edc18f1bb54a7626691c929314a5e07684cd22ce0c4c2ad855709f6079ca1295f4a47b13fc40552258ab616ba405c0ed101612a2366c0ed099a459c2d783ab103e1d5408788030d1e1b3263dd41918f5111e20d8446a4470564422521587624b2a8e4c4cd1b4114060f381e90ace14028b6c4df1edd459e26685af1b42207a89cc63f084611520dac3670369158620d871123ee158440b512f8f0e500a77cc4cd01da14cc419841b103e111c40192248e93043c97887490e96159c77c485f87621f8c3f4885f25e24c44a84850098f7207c2d74a0b941601d463d50f38c7e1ce2874d31b03593f067e0812120a1424627684eb06453dd61b583d49d631d2c281916c98f31e1c98c810f10463ac22e7cc790b9e366a63cc4dd18f136b60398dac9e4f4c443d08eb1aac6156c97f4e7f8a6e06141d98711297e392c2ad920e9bb71c449074dc78a5653fa6d9c07924ad36b61b881b09b3f1a646cf4da19006043c07681e903ce14149ee4d9f8b421194b4093e09afb14d4a7f4d49ac862b341b48ad88b8b14d42e24d3d86f60e1c56b47d99c96061429a870b2b2a59d23b4c7d90ed11906320863d0bc5334623480b4992b13a4a5d4c85870a592a63ac4e3062531be52184cd1b2931b66368a4309c6366a363c62f0d8d291e26f84c5148d31b626f84dd149531ae275870698b70c74a784a9b845656ba4cfc0852461262e2bf84f092d31194b4084ba923b139c33ec5a126dd102e20584f88ce316842328fe5242a19f43388402921f03b4a1e435ba55605641ad406d8a4201b2366c6cd099a50ea3ccc0ed0f3123261c4959a8f3350ec366c505095516fe17186cc89eb1194a3444478f3e043c404881f2b06129a222c5a11fca100a204c4cd0b0216ac40f810f10060c5a200c4651fca16842109415080619f4200921488074ccc2f143298ab616aa18bc46301da510a16ec79f021e202440f9584846f1d0433d87068377109c25c41b582c24d8a0cec63105b905ae393809b046e111c6e38403085e05ac0ce806f0376265c4ca8d5718e618d41bf8317065206d45c58409243a11a449296128653371c639837f0c6a2e2c19484099b624e249a8872a8653371c63986350b2a151427c83f1088a106c6d58465124a16fa18bcdc701b22e2c0e4c3a3193506ee11b819d0e4e07240438403085e111c2ca809b03760c5c11b819d037607240438403085e0ca422341bb837607240b58403088e026c06c8c9b08120e8c59586350b3a2e245b9857f031e1c349e144098a7210bc3938b65189a34f431a967a837706ec0e48237033a021c201842f088e165404d872708120c5e32696a3062d102604383298d02125430084148377100c29c80b7081206ec19481590ec510260e4816b080610bc04d87270c9a5a8c48b87988653026c22380d91936034411b8199033a0204043816b03763bb41d18969269e4a0c18e8156839308dc0ce816b080614e422385950136243c4648329036a102427a81c88653026c11b84470b2a100c29c816b033a243c4648545010e070c27c81932bc20cc41f583f106525a8c48e81c8865324942328469065123264c58159036a23224c5c08701b208f409880d10a8a070c27c852303260cc41f58485096a0ca69a78969131e) (ReplayFast.packedGroup 6 0x15a42b59500a5ef14cc97b53e5a7ca16aab7bc56f0e81574e33f95d2adeb17ec2f156f38b06566c2838860ade30ae471256ef96a62d541f98b58a877002ca1d56edadda2a5403a8c3aaddb01cc03b8abaadd70564663535d82ea4d72b74c69122015b9e1b890e6adcb487469456e38d0a1b72b70c94f098a254ab6fc395051e1764191515984da4562b6ec5950cf95b6e1db83dca9d3061ca74485789961a4442b55cd878a5732433c62f10cd58ce05d8480aae70dd41d7963307a9504620d84c70d2255cca08564382ba161cb2156d984b6465ab6bc71d063e0d72b6ad5a1063a56ba971c79f25c54ac61b792b0a6c70c54994835d0e464d8a255c4cf09553ac697888030d22133c7584fc989863f22253c0ed05d6202c28284a689570ec425544ad8ffa11fa255c691095603b4256531380864c4c0bd56d387624e72987c15d24264c3c996c53b265957b61e395ecacc702ec80d556b8b1a55aa7ddc0bb1f7552f6abf823ca667169c30b5279870e4e72216d27908591fd629683f3097a106c3fa51c986da4eca853c15f00ea4cccb3195aca0cf190c85340d781ae419a853c551222e148422a845d0dea1bcca5e434f81761c44a42818f07661e6c3ce8793263e541c1978335069d285e2ca8a16867f1b9419f4447a17e09d4853432981da111c8e48328ada31c5c31d8738ad9f1b84a4b86dea6834d0486e569185fe5a42a14c03d28515b36104934cab1302349a99253037e064cac456c98d2e198ab62c01b00460694a9756b5a2ba09c48a855e5841257920f1c1e3103e13fc2d5539d839a14c49ce56b38a6e286ab57c5371b5b061c6d6491d8b222472b55c2530ca6188c3aa4fa787e63e9a6bec1611af94b0e2c292c2ad53081c96f56a784161f42264c5390991497e32b86d10d190a76150829ca1530a4492f429d853a42a4b5386652bde567ab53c2ad2185037600a80dc853b0a7486656a5a1520a8485a56a385660a6486552818daa4a02b50c29f056242a24e7c9cf017a03044e449cf939e02e453b569f853e433252bca57017202f45d2569d853e432252bca57018227bab4dcfe321b60a5c8664f758522038a437c2e51ee92026105816a8f47081496f479f87621d22255c7a310de1e7c40480ed0d2212aaa70c541012d21ae10d8217032a503a04cc3ad06da026242bc857278113eea7084fa8aaf14d42628557066e200c404881f10d616ac2ac94068aaf14d438585630aae328a765c2e518690d2677b8ef306923b2aac3d4932b0d13ce0af84f2ad2f0ec49d0569184060f62b42c2f92ac153ee2b294fa9f9302ec18b87791f915a0e00a80de83bf161c0af81dead03162405d9648acff164c2bd41f583ae06540fe81f4acf706540fe93eaa6ff15449bf567987260e5c0ec8330aceb4f942d756678ad6149a723c47f28ca391a65bc1cd196d50f62a6845ca59317e46de51098c0650f2188c22b044e0d62116c22d221209ac188422d845a09dc18844a788c64b2425356658e161d2a7c7d17f087a3e3ab29c3850c6a1c2c6a55651878a4e0ab27c59107fe1242b25c4d1278159167f482cd19352ace55985acac870e04a18563da4c60f620d6c11503594ac60e692b0ac4f08ac114839aac4b2fdc1f98bfaac3f11ec35984409dd7017c7755613832a07caa09c2eb146502be057810a994318cc5294c71832631c2551c70b2825185e650861727562a8a975c58f2751185e30b8ca0979b0f0497546178c2e28846524617834e499c30b83cb248a21f230bcbcd194e185ca3dd47b2c230f14a87c1d7072d2f3659d8c9b070e1c2c5e69245193d2f360af85872861185e59d8c9b070e14f45e681cd2d1e491464c8c9f2726057c65383b12a1d112e30b9501089610542a1864cac1f050409a81f2ac0714c40c28a1eabeb0eac1eb95f51a660ee41db83b51a6a2fb46798711031e310c5ad94850f3a4c7cb0186f719c1580e1928365069e0cb419790af2d6a41b2afad5f52c0507560ea81f2ac070f5c87355f5876a33cc1b98c42abe70ed48f955eb87721cbaaf1c0850116577e01292832bc54b0e26a83f325851a6634c9468abaf07f49c346eb8bc61bac32355c38b1e1d0438086ef277658f2ad7c71906b956a626b85aeab434bf4908803d02fd56761d59406ab3305fc0e25593a7761b443a7541ba0ee06e47be53fd870a56a2974d3fd0bc5217e38c92e880d701ac12a4857a846207a27ec7e310be215c97884fd2835494e0cb8085245d492e3408a4f8b1e1d02505c58b24965842142d253050927464e88a0b00f201cc52749d193a22bba833c5f708294196148868c9fcf1a1424a4fd3802a003404947c18f8241a4832825920cd1f063e081dd1fa11f060ee8fd704b23f4a3d8c015001a023a35bd5c3056e0a847f3466b8d6e19aa3bbc6b50cd5028605087b101ee1ddc3e054f386da53caac7c2052a4556162fb864aab07082c89452898a9e4a24012808508ad0efe1df872eaaf3074c0f9556b841a44a218bc803021e073418b554d832e07f407e81f2a8e7070ca3981be82cf05440b35503aa0641dc197912caa070ce41969088867f0cfc8f954ffa9fe0b941748d04a9ff28c41738a26a9e3005c00e810aa9ab08241f154c58afe16042c18b9ea977160ca838793104216baa5bc06929a952a629a93f4a93f082477a5499841202340df548f840a)) (q (ReplayFast.packedGroup 6 0xf862d283eb0026008ca978bcd1d72150c2a6893d02f222744608955129e057484c41b181d259ea054c0e9284501c6048895112be01c476e80a912b503c604692308153176c2ea86a512c2254c3488953097e47a2038c8e912a6257c04883291d8626943f9856307c2513403889610122257c76189a50152268c4bd858118f502a676189a51ede207ca0c894480e3513476186b1117225340c28071136e26b4495858100f20e0c0544071830a14dc1f286950d260ec472583131e4e31e440f8821104621b428092150fc21fdc3a380f101de128c250855b039e1c3c0d88919122621c42b4844300e21d7c1fa844083630e0c0d88079129d22e64a6889d1d72240c3348f1706ee24f21f0d2c71d86253c29989512bd2207c08788b905fe2584460889d290a0f841da894491730bfc0c288c12972520a2b1c563288225423f9c9511d8626944a9868f2882158e761894e865302444af83290ac6006c00f81091106254c1f584cd1d861fcc07690590dea25544a8887387e6253a3f9c3eb0026007c479970911e20fcc06f944b1171158e4a98883099a0fac1f687f30ac603b447988f711de5c2476e82eb2c3e4f0447d88f1104a1a442a68455109652aa2b1c01b003e04244a9856311051fce00d801f0212254c44184cd258e158c07688f72e1e23ea2b1c4cd20bd0ca64af85df0046007c00d81d706520edc1ca810b26ea1bdc1914329929a257c048965112a6220c26685a70026176c00f85d50dea531406f83290ac61a943f985af103e21cc4da897d075e3ac2439c4cd118202ec781902c8fe7004c00f80df099a26dc4e388e101763b14816456392be59444b0895f0b4e024419486f5298a220c4a984cd0b5e207c9788563128a1c441d7874a8ac702444af86f5298a254c44184cd0b5e20ac3f588210fc2207c97886b10b4e0ca434a86930fe625141d792e710de158c39d895107ca21cc2b447f38026007c04880df12a6220c266802300361fcc4be9409017640ba3f9c9530122257c37a94c5110613342d7882b0fd60ebc437809112a2257c009801f0122037c1f586f512a6220c26687f30c86244cae2891e8fe740cc05d88c08ad31fcc2f485e708f50ca62d292df1d72086a048c95f0ad2024444141e382f624e2048c95312be15a42d3809105ba238c475890b11b2244447081e32e5613342ea801b1d8626b41948ef90756060c0c789850e3209541b049118ad20b74485801b003e04244a980ed099a368473783b31d722512485c2dd11d123ae963821691c7254c16e88e3003615a400f81092091238e07688e8812322744af82dd0ad2169c4a980130046007c00d810911b23afc109817b0122153476188e3117223d40af88eb1ce21c54b7f96c491c703b482440918a6e13342d5881f021e004c011817b0b4e084c00d809111c60614a458ef9039a2332471c8f1117223d403a815f1ebd1e661d594828ad323043cc89670332154438c85d50ad20ed4104946b1dce0d822b4c7990e32259c75c8199002617542e6801b04aa0d7c18a82430ad224441cf890a8ad315a41f583ef1bfe238c74a496792a6230400980231d7e05ec4b384cb2dc2397e761895a92cf255444e815f213d24e6348906f2e2a2272475c8fb12a6176c2ea86a52e1623da3ccc7990026008c00f801b11d624e447094090b4e236472f9706927323ac3cc89530bb6175449c8ed90d4a259a49cc6f72a8e25d41d1893892cf169c46c8967039a0ecc9b994191cfe52bc299881f2e223b4cb8949678026008c67a86910dea1bdc4bf817f1e56259a475c79905ba23ec45c89530026176c01185d52e121bd476c86f70d4a23dc475817f0d223cae0b290a49d7f0fac00980232e0a3afa1e6c3cd19713afe2c88ebe8f330fac2ed85d5289a1aa476187990da212540a096e121ed1e662ea85db289a1aa4761801f05ba006c08893830756169c46c89530f323cac0c188e91182520c087881f1eee253a3ccc01b0e2a4b1c2d185a700260854b81908502950f8610483e085bb0fbc2748f3c83c7160c0e684cd01da0b743cc81e2ae5f007c00d810b26e95bce1c496f2ac5b153c1f583ed2c5a1152b96c3eb07de164424950fb8a82164c1f58013004643ec27c572b9d8a271ab94cf03208d45c68b882a522295c9e79089c0ae4b0bac1ea5723899a132c449572183fa06549a9571f93864f3468e4907920e26e2b8ec0ed20b9587e26593c110461fdc41087e10afe14cc20d846307e6587ca20571b87d6004c0118e9921f71c0c0bc50a182be4282821d0fb20861a440768894aafb55f449b571987d649148eb83f311a93f9e06c8fe6aafb1444abe874eae2f477c74c4ea987d649147549022ae2b057c4aa55b18a5656c2b87c9530bb6175435886910d4a47a276ed57d28991ade76e86b6a89f513ca4157098dea23d246cd70f11b2161cb8457138dea269a7ddc0ed1f753b467768ed0ae233ddc2d788a509963b0c458570f8b0615fcb83570d832a3caa97bc549242d110e20d84c525ee06c422185e907061fcab85c69120dd5c2637a89b8ae0f004c011801f00361bd446957058dfa05e2b81d39328565b1264ac5a503ae3252b80c3eb0026177c01185cd02f23a6438356ffaafa595ab52c5d500360952b51d6a32d495bf610196daaa5f1c642d281a12a5d5bee76989a4a86b0734a1a9482adf3) (q (ReplayFast.packedGroup 6 0x14d41ab8ed92d0e01c44608883113a160cb7d84412ca6240a189c959062625d41cf88e086270ec42e285350e161cb41bd893c83c74e4c4ac8091100e01c204dc09100e2254c18984c903c657ac22d89c11336236c04d858311265c8c3668da10e420eb467a445b83c657ac2648313012201c44a9816b08b6265c465888b0a6a489407693f50d1e063cb2b897888b7078caf584c901220c4c03885db02d6254c2ea8883099e1aa4b2b89591b420eb44a241e392b6254c0388091062613242ed85d50d4a23044b089590d221c9c00980230a6a4d64912881f10064bc4a088883129e116c87d81e289930c4c03889530bb6175426486a509fe166432396e911c1191e04881e100e2254c00f801b0c8e48a44d0869102d6042444580ed208d191e393801300465c6c0bd880b0c8e5c02405c9a11146264c348815f20dd191e009971b004605eca4896e9130a22d44df837526c91666393899b126e48a492a9701294224a227fc09100e2254c27f83cb11b623840b584ab10f113fe2ed85d50d4a02440f0807112a6007c00d84ff0a06042444980ed2e5113fe04883cb0bb6175435285a703c201c44a98013003e006c0b5810909fe4f3406f8599112a3eecb8f45998956220a27fc3cb02d61c9cb1590430c5e26b4255888c899355f4189c09100e2254c3238313099213fc9c989590b322604463880b110e133c1d084a72666551c4be480b918e2604393801300463c84404962b12f65c6c44f817b0c5e42844bf459980e20244264831312b21e841fa81cb23fa1e743ff8599135614e4b1d47a1875a0dbc1fa81cb23fa1e7408787e30b1e5c94abb889d2b06220a27fc4ff062627041fa81cb099201c44e380910b3226ac21b93ab1161166603887272e4d13fe4a980710122191c18984c90bb6175435284ff0d22270c47087270026008c790962b135a131c317859910125c6c45a817b137e057c84e4599812207844a9801f00360424b8e889489ff13fc4e187271e421c9cb15845f135913fe38583b1254654cc428886d0f42256439383f50396079497f84ff0e5218bc9758f210a962292264c3130c8e024403889530bb617544cd899709922684352869113361c9c79089892c56117a264c8cb07ea072c4cd87270b324e4c4bc870d031e132444596a71e425c6c4518989132649cc20d84e5262e50ca264d48b101626349e684c913110c4e1898647012201c44b09393129a201eb3b89448627191c04880710a6a254c40384cb0626207c951894c900f1d0c4cd88db105e207c781879e8c8f024403889530bb61754af586a510d614d444786472e460c4c40f810f1006201a323c8c1041257ac39380130baa173444d82f92d4a050c12086471e062cd4481489b8a6a4d6440f810f196e2272447d5eb12c121c605c812a90d7176c2ea95eb0d4a0244438886b138648a410788e12e3622d444a88e7137d21c64e09229041e5c6c45888db1126239c4dd486b812207844a980130046007c00d869112b248a4107971b021205ec83190a501da21d443c815f1459201eb91895b121e220a0d7c945278e2582048c091035d1c961ba93b48ac71494a154091812223a20d7c1af12b1110e4038869282106be47481af221e007c00d96db0406042c9ba82dd2db6080c03884430e4a158a3f9c4cd097e223a3a3c15d2b9d1c96038853529b647ec411972f0ffe47fc463456392fe555c46a444380e222a429a820323f6208c3ff972f113e4df444d41af91d206bc16ec593192906be4a683ef09d23cf40d7856300e2254c16e895100e21c2c29a89530026008c00f801b2bd2207c4018443128a4dd40748f310e4a1fcc4694725846a1c9444e89552c8624f2392c54f129d110e460895300e214d4af4836f097e0fbc2748f3d0026007ca49889d0a9e253c221872501be598c5164725a8b2077462f42dd87de13a479e8535137e26dc47095e91042208c91587ff271225d411a963b130906be2b180710a6a1694393895305ba06bc4df89b72bd22084411922b263223849c48975046a1c944c28195286622d20d7c2dd0ac601c44a9870b0a6a169439380130046007c00d8747035e233c46995e90fe61c944638195292622623f9c23511860dec9b441af92aa20bc410922b2712208c98c81af046a24f20d7c5a50e4e1c940c18195035e22723a3c5350b4a1c9c4c688cb132657a4410882324564c649c4896d046a1c940c18195035e228a387c86b2ab115a640f85aa835f057ca1981af12f1158e64a857d078a075c038853512a650ac3a985250d1e07ec07485ad103e200ca9d83ef09d23cf41e281d7285614940fd8c950afa01c429a85ad10464c649c98593003e006c46789b112fa50cc45395d70215157e26184bd111901c6038858f12be4fec03844a18a62161c3cd922b29ad0fd62cf83ef09d2163c2bd43e5839a079a1f0c39f12790ca614e90d68123163c64a407192b2257c03880912ca22582048c95f01220ca4038895112a612fc2c0846307ca0f843888d850e220f9425f85810b321a442508537030e16ac651881f0abe205c20d83f489431104221c533097e16042d5881f10063cc4074967b1139110644e8ed3129d0f8625f83e112890f9625f83e1075611044a283af07c9110625f85812ab24ab444e80e90a6e16ac40f880328463cc434883f59cbe253a1f2c2031299) (ReplayFast.packedGroup 6 0x12be2d08515095e15ea439c57509651e863d091e708ea40da3d0c47308f240ba322d01b0c8a4072353c3ad042d191623990188bb741fc7c981a922f5173638c8715079112ee014812300f9110638e928a87a3597451743538d425132084c3cf2335004e1e8895901560424009895f1d86253c268835280270424009894d015621ac4b083ef00e20fb425a83d112b23b644a884d909a2220c22081012d0e23a2084c0ab10d625841e889590026253403883ed07de12cc34784b501d23b644a885810212257c29a870b0b56207c97885012cca1d1447483af0ace04044a282dd046a220c4608955127a0594663410981563b644a883eb0dea3b0c4aa887323ad004e25d801307a2256405583eb1db22544084895f0dea3b0c4aa894f07e643b492e8209113a057c460410987a225640558ed912a201c41f783ed096a004c08088e9097643dc0998109205e2304060892e897701c41f783ed096a004c08088e9015603a41e889591db22544268894f08823b0c0c2895f295223021a9ced912a1004e46083d112b2220c0558013003e3b644a880df06a50f4651080ab248a25544af852f1db22544554894f07e61614278922b10a620543b3858f2752152c44a40ab87a212ec4a8858d0b7201c41e884bb12a20fac1f7858d09260fb490c85a109d2006c09980ab0af512ee1e88a2107a212ec4ad85d50b9a257c353895525d6151c4a786450c5e0fcc2ed46a787a221e44ad83eb0026008c29f8e990e0605e4af5820112e6253447487a11289176e1f591d88977499c1e843e18c5e3daa1e8c959097601c445180e9020223a435380710976228c08088e901d225642ed894d12b60fbc1f688c1039a0f844af882f2952207c41188250a0e12ccb16810f0ffe212c347894f03ce1374317933707a21b2a1f0c6f707c1227e44f8070914701c41f7889f87da12d2353c89d0a6e06149fa88c08bb717542ed807107de0fb4af58f0e89f70ed41ef44bb80e20fbc2ed83ed0baa12ec27d84b3077e1a9a44ac89d195a240a438c2e310e113ee25d801f0036041caf58884897725644a6889f12be004c01188c10b0612ec4a788a3113a086c1c390fb12aa05ec0af906c8977256c4ac888309c6253444f895f286e2094425889500e20fbc1f6862f0d961a3c25d80e909f6240a451d62d113f25644a6895b00e2168437a895523f6207c415810f0fd6230444f8eb9128a240c9028cab11d20ebcb868960913f225437a89551182004c011889d02f6086c0af830920d1226e3328740912b25344ad82eb110513f61d884fc8ce3165433848938a6a51d2448c52b29b51fd62c287f489e714c4279488f8a7e282a446c5812b61221e29894d88d3311ac34c48859e0a01c243ccf2500e112c62ba84b090eb0b1472d486d8596398a237c0b308dd21ae7668070909f210c2e89292909b0c4493846719db219c2405c4cf121d201e2d089688fe7169ca8b46cdac72248a356c58b2c811a9638b861b222d191e86d90e704c243022efc583289d166626c947c89f713ec41944c995ae057c5b84481808e105c2469565290d0aa615482af1fa1102e2c8840a87eb0fd424086ad04f609e47c1448187ea3e048a8827d22b90fd61fa848104c609947d0448187ea3e54135919687eb098413482671f3507de1fa81f7223a0984134912087eb0fd4b5a826d04ea45521fad107220a09ec88541f784b2097cb6c41e39f4a097489a41af8452003400f80ad03ed04ae3ba876e81c34404824849f21ed026e88090f70d6a43fa048c17f004a065c90e407187ea256403880910136078c070894d125e0426af587270bbe1734a9b85930e0e21fc0d740e187ea078c04d809103c201c44a9801f00360a44240810901c207347768ed10992191caf585991366224407684c3062e1de409582db1241166626481cd0a6a1fcc42681590746166444a8885278e52444434647932e263444585350811038607092ed119d038624082910026007c23880e110f203b405e8fc28903230476c848113662634af582ff136e4f1ca6e897c89030a4477681e10026173406084811da643ec1208647097e3f747f6821505fe0a9480546478026008c0bd82911dda265c4dc88ab05fe157e0af8fcb054a3f1a240c481097e12f44d4448181820a4477681cd1db20fac2af82ff0902164c6e686a50c8e26e4483884f1fb6057c10488aa8c8f03042c484632bd220843f0864708fd1a9606089a9134e3b54323c2ad20251206060858908c61d04332847f0fc220841d18481135214d4af444818a721204af489b90e0625c22afc1cd132e262429a8c5f109a264c2c98703135e25b21fac1e30136254c2c78ed91552116c9998eed07ea4f4c465898d1312030425e8ea887eb02440f0809b08b64ccc5548ed90b1e078c0388953003e006c08483f51196233c914855f0e825c6c3328f1a87eb116c77693331db213241fa859981da3f0a1fac45b26660fd40e58727111648a4b8d970110ea28b4a66898289ff116c1ab44c981723c7a22dc58f2a6d0eb62c783138b724bac2a5821083c7078c04d858f12a60c4ca9b835787424cca189caa91db2233c46684bd2e31078e048807112a60fbc27481e312b214d4189866912c21c2c1d8968706ae072c2ad8567039a15ec8b38ca3113221e42ca96fa86af078c4ac809b00e202444a989610762)))) (q (q (ReplayFast.packedGroup 6 0x248e00b800b02fd20c62a2891885530a7486542a790620aa485a82a71fc120c685588311fad2486b398cde923f14d42d549198b2652f2489ca151cdd24460c28dca921f0034acb490b8c764af2483c22f06fa44d2481c2d9024e046c7e048f7a1f243bc21c90f491e70f841ec48e38c363b9c471444791e6111c85e48f391e6438c12d90b291e7097c13490ae91e30e249ce48ef80ea2f0a1f0c2f905f627fc62283e11886138c87b43e185f20bec4ff922925b60f8462348eb89c652d48fa48e9a94206649b148e383324844917864c83474ca4b2b83150c42068a469d2a51dcd0f866229523012e193461d96ed07c1231e19788d3118e003c19848d9803a2842469c33f065d23360c7816528690cbe1978327119a0ccc88490ac865f43749a0832f221241b2466d0dd066a41aa463d5e11fed230e29a94708347094c12a8721034522d62a093c49157082404381be9077065c4cf47df876a08241ee47d3873e33923cac15f0f2a4e123e4c82f104a212c2c1838505ce59b4b5d8c510fa51f1e0e281bf032a085a216c42d06bd1f1631784e10d951ea614794a303b615ea3d2d197079e46fa3bacb29070a2dfa3b9c5e5249a0e0c1b58ae08eb7145ca1c475986a22cf239bc5170cba1c4a39ac3c52ab518de19e95e08c4f17b401983fc8c2702b408545e78bce3eb4820811b21a5179e2f3811f024e3d622f3cf67023a40fa2f2c5e51532493454f45e58bca31741ba8c768bcb0db49268c6689d317ac13b91f0894b171c70544978b2a125a24dc7410e6a1cdcb3343e787ce346426e8d0a87cf134426c8a28874b1654249435d945a529c60a42f79bd25414295853116050bc645a864c8503002ca13426f82ca0574573424d801a5032123d46d2c8908c60b08b8883ef0824916415194460bac67140f78bea1ce2079d34f0381031e19a884480f73b7c763825d1c41015e28b851906b900d601a832500ae01ec46c80c701e60a0477785170e9e08c43d687730f561f743d287cb1d1e07749438e6d074a0f2c1e78ea31e5207c41e4838d068a1f3c78840f380f63b1a063c07b054e3b1a03dc2ab0ad60a0477780571e8a30c202bc03505023bbc28a851700ae01ec13180c701ee03cc16086271c72388207bc07b04b23b1a063c2ab00f6098c12c82d9016e15d4273856b01ee39cc0638dfd1d823f3424c8ebb08f20b5c9ee40f780f6098405b85750ad639f478e81dd01ee12641238f1480f73b7c02bc05700f6186c0a88ebd04f63aca0a8c26d04e23c6203dc0571dce01ec6fe82791d6501ee136826f1c19015e1408eef00f603cc02b8229016e15d42b581dd02a24fcc0fb8e1b01ee1264709824788f22d520fbc4e909da00fcade415181e609e413e81dd055600bc05b833d1e163c6411181510b8203dc7308f15013a014494383e70eb103de2ba84e70ad6125ca2440f3845213ac274865b0bfe178a03dc61b00f609e413e8f1880f7186c03d8e1704f6383203dc2811dde171c01f824109d213b4114805f0512009202bc0570c363a1c13d8e7c80af3b9c6fc82791cf900d674782811dde08a403d803528160b6405b82d700ae22ac0ee8edf164a031e12c88c680af1884466403583ba015c01a807b05023bbc16c80b7018e0b5c24d40c7845222ac46686211d4e09c476b4035855601ec46c8035064a398494387710f52456c759405785023bbc03d88d9055608a432f80570556395494387710eb6238c75e82652a91015e347832504b208c43d287ad0f4e49d43ba87730f8a39b404e811700ae56d494380c705e249f412380f301ee184c902846309825094252407b85023bbc114865f00f600d478c8e7d09d613a415581dd167608ec2f1862111a63b3a01ac2ab006901ee27584e90c2a17e42f14035806a0a04777865f045213ac274807b0c42180c2f1407b806a0a04777865f045213ac274807b0bc608ec2fc81f7186101ee01a82811dde08a419284e909da18540fb807b1cea3b5c47783d303ba00bc3ef87dd0ee61f249438e59015a502c16082391db60094360805b05ee0484700407b8c2a07dc3038035186207dc1408eef045213a427682c104720a24012804f0bca016c59281dd1d0e3a2c6fc83d30d82179c090802905ee1f1c41d875b0ed618dc126837500f517962f28e511d0e23a474541f784c209ec76b403585023bbc32f822905b202dc24d829105ae238c46686070c4207dc1a182811dde0c9418a838d006a230c7398ea71d6e07741a58b28806b1e943d592750fba23bc01a88eb1d0123be73a88eb87a607741d248e9822e1b0480a449b85023bbc32f822905b20d0c18a849b11c60aac46748e389d613a4a5248db83ba3a3a467c1f718610a06747830b05b202dc14082cd119d0c2e19e830a91b300c40178e7291ab139c28a850b0cce5954020845c86170c2c78848d384ca2c92467c29724fd0c2e2bb828106160e62466c4eb09d2525a465c1f10429231e1328ebc918700c4136823091831ce438348b98082199a455c615115522d62fb8456916315ac28593a8915713ac27485f329291aa632b86a8915315d4273856b28aa1042453ce790352381a286c50b0a19229645282b705423ff2452d00f053e45d2083c38318b1006e00d801f020d2276296934a8b9b173439c48958ada12ca3d0c7a1204e475c23b91dc91070f5c09d81f10d4d) (ReplayFast.packedGroup 6 0xa84889401f854a0accab440098012007c9a6820f040657ac3a0859312cd015602a9007055a407202ac2b70556466200fd34d05fe0f6c107800900aa53240da84e70b261c0c00f41b585fe207402a83cb10fa19bc147800d0cf610d20bdc319107d007e3a0866f071a207414794a30976003400f824d197632c49d78dd8801300242c9817b036a015417f83cb0dba502c95381470292253c3b441b582f600242b6805504520bfc36e89550cbe502c44f964c82f71cfc004c741103a1d0402a866f001206d4a6482ff29460a3c006801d003e1c0c0bd81cf1c761ea20e7c8db1c99007e058850d003e007400687410cde19ec114824d048a0cc40e78e1f0976100c27384eb2da208da0e7d503154902fe5538adc8013002433780be80134d340e7867b0cca53240da8a7100aa57ac540871125da29dc44c8a6b04520bfc1018a67031e0ecc9e38a7f0dea29ec29580090dd2242c25f886314f1073e0da805514d60bfca6188b327b502fe02a92ed05fe1b74a0587970292052c053893c80b31fcc259400989ca16042cb85ab155e207c41085650ace073c0e8810f25e2205c3f0847f03d21d3420c83e908f602fc07480590d1e183c25183f30972234400441b580aa22f4af58681269a080c218853729920bfc0da8b77162616043ec8b7f0dea2dec45d8821245622746e38b7502c233345b148bbac9657a45ba88bb16f11f665c094b90fb106d645e95eb0d024d342188203036a157c2b048bbab8e553a2b0cb17278e2e9a2afc5812b0d06d621888bd036a18a42af85608fe7502ca5184b48ac3015417f86df281619bc14792a7002a003404a81468abf19bc340822916be1bd4761854d257a108ca1e88b908a906d602a88bd0cde57ac33d8681269a080c218822905fe157c2b087f3036a1c0c5da86ef11be2d24332864110c62eb476a84bf125d06d65908bbd0766237c5a4866f045224e40da8bb50dda15043208919103a28023f9c68107961bd43218ccd10fa1b7c45d92a7140115865d28b17174e1bd46668b9f257e2da22afc055117a19bcaf586810cca4d3410184310452532417f855f0ac22e9458b8ba70dea2e7c95f86f716d1158602a88bd2bd653249a68431040654ac2b084d117322c545cd88f5257e1bdc5b345618b0219bcaf586810a6e23842d5881f104248ac2b086f50fe614dc2cb8b9517361394388881708323a7414747f38a6e16042d58821245636cc44e8b308ac316845cc889d176a139c2c987a88abf54ac29b8597093a01c448485810fe657a4231855f103e208408787e108fe24bc4858b21173215845de492f85564692484c597174a2e445d386f5098a106c38894c5173e16ac2728c6091eb2e6437a8b9491c32eb45ce8b930dea16049fb8ba8917b4d3421887968feb2ddc5ba8b790fea2dea459c603106f0a3c00682408f2f015411482ff07961b7437089550cbe502c2fa92a7028e38e49ed887d117a4daa2afc537167e2d045a19581111a208c5a287ff0dea526a153c2a7121110d61208a5a88635bf421a805529920bfc21886f50abe20dc5e8955717b5157e337805505fe20742c9870309ce12ee147800d0f52579c70f4431adfa015421a866f0d02532417f83cb295a12ec1ed828f001a0074056817b029221f421895e707462fec2af8bf888630a3c05680b32dfa160c39f86f7086203043cb815f12b23012218cc03086230723cbce291c4e3ad22afc0c10abd12ee40e843580aa08a417f83cb086a126c3a0856d0f321b7437089550cbe502c2fa889f2c9a24bc2f186e5051e4a9c00684ba8ed34f6c43e44bb847a4f6c43e951d195d10d621a849b8b261d0221ac2ff086a197c36e44358452532421a858305fe55844598c04886b0bfc36e80552816160ca6484312bd608a417f83e304062382218c15f030e4ad403794c3028d015611494c905fe0f2c14886832ac2116caf58741051615b42be859312ce165c2188537093623840c389691166057c44393b325ba4c0495a880d102a0d9c3cb83db0dba0eac3478bcb25e213940c387110e9a205c2b38055086a077c1d38769097522ce17f88f52b0e22cc61249698a6e1a0c17f87991a5e561ca42879d2632286c370895512d21bdc4b7890a92d326f4b268d6891c323846c68799181523864708891180923863cc94ef12fe1f646c588b392161b823ccc185110e20341ed810f0f31126ea648b4f0d0610c417f849b176e2c8c47081b516e22554b26449ba9921a0ca958a072b0e126c5908b1b0dee532c588449bab0e532417f86dd0dc22554357955311660fb401188df034a126a459c90b2c9a2d6495f8b6e886329b4a648ab715822b2417f8a850e2214ac2728597278e063ca4281cd0766287c3cd879d155e48ac284898b0dc2255421889690dee22ccb26496995aa190c5674967a99234d456189671842301c58e93b306ce0dd45fe86f71851259e5ad89670f3648ac4438d2892cf07348fb8cf292c3161444e495b8a7a5afa4acd5871849255636e86150dc1254e881829522092546152829922990086008802102f62a6a4a7cd630dc1253614f9012928b0a541559004914b229414a82ad0556400a49ec03b01c924e65378b1116e21f645b7492f82fa3224a21492b89ce59fa484cc3121b643044848265254243f2484c90921b505fe008802102fd24a62a896d12579)) (q (ReplayFast.packedGroup 6 0x529c5bd435d8e4e308c4b6835c8b7f0f2c106954710fa083c516858d0e8219d49e6859f0b7e1d6c6e78075266a33d44ac83a31acd16fe1e5820d2a8e21f42c687410cea19949e69575041e28b42cf896d12de2b7c3b48aef283218bc27088470b7d25be1078a2d279a33c4a538d0c92db1c9c1da89590e0e13ac18f87a9072525661da9307261215dc3d448e9876a23a21aec959180a0d74612496988e2259e1dc8d2892b32be41038a8c92a72ec41038b1a8ca314d43284951a8ae487a4a7c10100e125362d28f871d724dfa4a2c1c51ca60d8249ec2392a3124261af8909002e095249cc58325a1035e7c38ed901ad213e4278360925f1a147f38fcd0dc12496046864891931c2c46443df85f60f7a1dcc3b916b124660cc96d4921707f496f40d78e324bd449480d7126124262a896d1118d23861d78cf087730ee44708d1481af119c06b48e19a02551c47048f599e234b49e38d2e91c30e8464f40d78d02165449280d70921231e12a8ee70016566245eca5b10bf20740e746a3866a107a1dccd150d46217c1dc88bd077a34ba45ec58325da34ac3ef8a2d09c616bc41187ff1a5a14d438587290c623102294c8230ffe332461985350a51217e1dc83b50332217cad7831d2b420824976954711c90ee645e88c711a222f467885831a5e0ee451688e11a5a14d441788230ffe34ac6478c4091c35764347869f244a347a1dcc3b91a5a34ac46fd35518810ee61dc95e4918f443c4638bea91a3443c5f548c7a5da33c42c18711297e4f1c90685331bd61a3c3488dd109ea379245ed5470dee327c1d18cde917715441048ea31d4a439cad38069118e42e4860825b18a51a8e3518b58913f025c7d247d9917634ba351c89f0fb2234445e889f15821f642d38d15042a237c992881f021e3404470965707864a6c63f93090396197c5f581851a5a004c0b5964d145a1a8ca458d1e91c3551c1d08ccb17ae586c66448df913e22f456088db1aaa30449c68db4917b227c56088bd0fb1236e1cf8cde917b22f4468c23519be0e7c68048bd8dee4e4c45d8db7073e35aa45dcd012d2e2faa459c4cb2845229eae08212913f2b0468a932510461ffc9768d2b113e1bdc696932f1881227e0be8cdf02ba0e8c1e5954710fa41c244cc681124a1b84233890a8a531c2c39440d181a214a2431d32510464c641db9691145a5abc620483d87560ee49d08c268fb334543ec886316b220f444c489d8a32503a44cca7b15ce16541d095451559218e5ac8ac119e24c944119319107f5acc66f47d99a2a1f645608b59107b33c437b95571a591fd63fa8817902e30123face7f17d51f66af587f50fb20edc0eb839521223cf423383972a8e0cc4949920a8feb1da46c68bb729d235aa3eccac10fb214dc992882326321fd440bd4ef27411fd66028a1b17f51f665bd8e7f16351e5e37b95eb1bdd1da6af58afe8eb74bb457d474da39a0ccc19a913f2212427a328cc7525f25c922b1c5632401183e0eb85a5078a50ac3ad87528c1b152c10081950381086610c90da8aa7163433e40af80ce14542bd84af015d143626891d684df1b94a8141bb8d3a06ea118c26f046229ca25dc4d11edd10d621a8106894711dc322447baaa6119425d44358d9a0de41bb8a9e886314dc55943ef820212dc25c85792479041e3668ad5020e356a1f6c70d1a950bd62a284e723da246a0e8d1710532074205fd6cd001302fc17f80090d060b4c06a96f72a2209b631b8398843f0c9c19a9088817f09b405f80451cd102fe17f8431043e532405f826d28c20fb436f82f51052188428643ed85fe087c21880bf04da53241f783ed1ee6002400f867b1406518425181d1086a083c6218c3d187612fc22c8c3f0842120221ac2ff21550fb617f82f5827a42aa10fc431017e0bfc00494c904da0fbc50183cb0d62044c17a821f02621b7c825865312a6099421a421f85ea0bfc00480bf29920fbc501843107961ac40898f71043e02fc17f800929920fbc21883ed12a50bd605f94c9052a0fba10fc27d05ea087a21ac2f52a9110c6a6480bf07de0a9417f8009299202fc13683ef086a100c0168a03086217ac00f867b28c21ac408986df094611ec32989508a1b095c25dc00b002a0392251c42f087e10f4a17919c88f7014c306883c886b002417f813d0532430a218c2ff04be09dc4a88ea108070a647c5426d817e0024a6482ff04da3fa41f7c2ff119e0fb632986de87d34a0c1cc43498ada15bc05a426dab4e1c04120800b2992094417f80bf2b4e1c04120803f04da0fd4618426d85fe00240d2c945129a45da05fc26d23be02fa073c56f073102fe1368e5b07da0bfc13683e3041e0fa41018e39001253240a380e7128a229434087030d9e06d43378e39044a17d4314890b24da593431e8553017e0904005800f034a0fbc2019500817f15d41a48ef71c6a3f943fa88a7017d100e14f8e3687df3bbc771950087db4a8413643e985fe09b41f185f5079621f4381823e84db002417f826d1fd253240f4cc3107d207a432883ed233609648b043ed84b645621f4d135224e09e41308f7d0ca24442136c00905fe0f8c09e81cf186209160f49135224e09e47be41e983d23e941368f9e83d309cca4441d1a2e20a5488f41cfabba53e414a9126836b0fb41f784b300e1007e00f81b5052a0ab488c41b5a246) (q (ReplayFast.packedGroup 6 0x24a2419c0711f0e24a23fdc2cf2c5e0b4a0f4c22504520b3c00f81e8879b13bc1e647e78d3e01c22e6ca210b9a20fc1b687e70b9a594441945cd8fce14ac3fd836d0aa20f2c2c385ad104a212cb2886f710c60bac2719383289a1a3c36586290b99218e29585870b5a207c087886327260e7c51b4863a40a0e7c4fb48618d4233ba427d2a5108520fe1cf8ce29067496c67a852b0b0e16b440f810f240a2fba3fdc36d0fce575c9c986f70a56161c2d6881f021e21140b28cd5240a2f7a3f3c6f72d711f662bb81f28f1f15bc0f9436daca20db23c6c101263919461cf8ad2879b059449043c3830a0f349d041a38786068a1b6c36d0dee12861cf8ab486db057c9c19393075612845f0818706da21845108bec8943073425092fe859334b41648ac08a0b4d1c14596c885930d3c282865105911da622d93328ca319449c98cf08a0b34b45608599069e13fc0048d29077220bc40f8803292633c496f9375046a03a466f94eb0a0a4f7c10d81011a3d166669582199a5a0864004834f0b32152c3b4878d2d4e28b43c78beb04024cfc0748d2f19e223841b797250fce1df495792071a291e3e1a78009043216643b4878d0a962fac10092b88f1b202451682eb256233c23b4c2190b320d3c3b4933b17d51da69c98d2f27fa31022ccc5991a52160c46f8cf08b330d3c3b4878d145a0bac69483b901761664074937517d51e363b4821912162faa3b4c34f043207346948583105e207c08788db03320c5495d966d188114a61e2870e843334ac5608d2d0a520d3c10c86510d4634bc1d795732aee0bac4348a2d2cca4cf43b446a38b1e0f149ad860f0a22485a328cbeb039a5a3a294cac11a5a0d3c2948cf1046a236a294ccf1069e4e4c164cd2f17d64d9c62042199a5634b410c89670b12237c6944219958234b41a7800912ce11c41c38d29264a20ac3bf8529145a0bac05d8651240e0eac074870f043608647f180e305920aecadd45299a52259c2948cf126ea03a408086a30d1e595c3b446a3a64a207c401953b1a3d14a60048d2912ce135c10a87d9069e00240b587c917890d761028562869f0024680419d8f1e1fea004cb59033a234400441cb84fa24b20cec19d039600241ae8d150b1202fcaf58a2d0a521a8c41f810f103e20cc37b884f10c60d3c3c64863a0ce360a427d0671ba520fe697948519e11a8e29481cb2bd623d2294c35d1a2a072c0ce80bf145a136405d83b52baa038ca5d901f02b20cd4a488cde833b0024468835d0012072c4278d15033a28b429495eb19be34bc1a78cf08a530d740e5819d0012213c0cc83b50a52154438c883f2b5d14a668a8a2d09b202ec42795eb277252ec41187ff10c614a466f86a31a59218e6f68deb0d46359a294cdef1ad659a4646419d83960d74004884f2bd6067410488f51dea22ea0cec0090412072c1ae884f2bd634542c483b503ee24641ec886305f216bc412884b0a520e8c6b38c53033a35a2294c52919951a8e29a86a2909f443c5f58d15109e57ac37b88f490c7135c2688dce909f06641da88e91e6e4c1ca509329041215dc51692a501761364a5d81591dce071241fc93106c20c7430d88c68397072c004481782e222aa3c6d0671ac1072e9148d2880132d640e5878d06ba3454554845b00124ccc07180c1102d20f621186ae902f2744845479780165a0a3c6c78d264e072a3c6c78d158112b605d858908c60c5c256478d9a562fac1ae8d1503961fd4516858f0e8217ec0e68185268634343c686f7261e337a3c6ca2d1a1a061469687970f1a0ed41c083db19be3aac98447f58b1e4f4a3cbca2d1a5a529c67844fb85f213ea3b4cd2f1a3e1a4469541cb83962d623adc3b703ae0e5c9ba81a10e32575442745bf86fa33121efc0bb0b31072e56081cb0b7e34a43b4835d264a20ac3bf8d15001228b426c80bb26ea03a41ef45bf839657ac1ae8d151a5216fc695932510464c643cb86f706ba34542c48cf11a5a53b41ba959b188116fe992882b0efe4b7c9ba820301d228b405d84d907bf04a40398c4083970d7468a81cb001228b410980bb1fc6038c1ef83ab076a34a429b9325107a4e844118817178a4c646d641cbabd634a42df82130eb628b429b835d1a2a072c0be952719bd072e1da831526124ca498383d924c6072cb7583428b7f34a4af5875b1a520d7468a8d2b09ae0ed4a6e85bf26c203040a0902e8f2f20fc678476990c633c23adc7f51a5d16fe1ed88a707b90d764b4926725da25a4103820d08e20ee41e5954710fa0d743ad85bf12a51d6e61286f70ed116fe2df835d12d24f34af5820f145a08343ad8a7b176a2edc5ca8b7b0dee14ec03a9419225e2daa3adc5bf06ba0f2c4b4820d2a8e21f49e6820f145a1d6c97b8afc8eb702e417195eb0f2e1d6c0c2807509c204bc3bc877b021e4c64a41932d02ba35123cbc6f70f2e37446c5807509c250643bc812e8b7f0d741e58969041a551c43e858d0e8219d4103859f08e20ee44ac87690b7e254e97b8dea8ed3254c1d18bfa8b7f25a41ae85bf25ee2ed22dfc9690b3e1634aa387410cea25641e5820d10fa4f341078a2d0b7e0e8c56845bf8b7e1d6e1d18d608b7f061405c82e300ea1384097877b26324cb40ae892086bb25a42c687410cea551c9e69575041e28b4103820d0b3e11c41dc835d0b7e29ec5d98b9512da) (ReplayFast.packedGroup 6 0xdbc1bd8a368fa74f5cb8b40998132143438187d291bf0c649ec48d182da316a3edc6810fb6593a435d3d901e520fe0fe819528cd1f362d087230f991f6e23492ab07fe05b4944469983ae0f14b1382dd0fb5118e231869881e706540fe92fb01e5026628680991a591e3e435959283570bac51a4121824206aa34cc4bd27fd102e0b9840a8b770e4ca9883968a5b53c4905450d81321bd41cf86f719bd03be25f80ef2a7505fe7c38eb9243903bea2385ae81af144c0f940ab8f1e16d204cc0ef01320d5c055845b1a6e143404c817f01ae0d5c380845b015614b41d881cd09de12acaa38d250b7602ec26d8c4724a211240748d110c1b486c93b947e8b7702ac04c83572a8e346a286c0ab17e202642db850c8a5b044c22d88f48a1b16ec29680ab0a1a08d45f8418989aa429a0bfc17f015628ca0bfc0992d4e05fc06b8099015613bc1e5817d0c1a0e7c56a818917fe10d4b6941898f4647e40c4460d82ca23420bfc0ab14660264b53817f0b7702ac56380d701565b4c1c18c468a1b02ac67b417f813202ac2868bf12a2659ec0eb80fd1cf605fa296c0ab0a59143604c80ab0a1a2b1a0bfc20b032a4bec99e807102fd14368e48cf70f462fc20c4c20520d905fe9a7802502e2183204cc09901df02ac3e94099831203bc18a817f01ae47ec410922b0a5602ac04c85870796254c4ae895f0dde08d434188df17e20664a8992e30e0223a43478239063a38740c6c5792506198c0c685e2831302ac04c83cb01de0c540bf80d723f6208491587e10a56161c4a9895d12be34dc37782352a8e062446f8bf11a360664a8984d70e0223a411c8845063a077470e8e470cca5bda077c5bb0a1a035c0bf91fb10561fac40f810f015633dc48c895d12be0ebc34c80ef146621bc623469981ae05fc8fd83af015620ac3f58d371956311a2ddc0ab19ee14b68e48ac68a1b0e840558ca48a031a647f2964c885b0c5498483592bf2015c14592a51bf50c7614582890bc600940c6c7230b7506261d88bf082ff02ac69940efaa260bf40fe81d7032a4becaa6951b127a009206bc0ab013234ea055c0ab09fe25bc055817f107e1bdc06b83b12d724b8c8fd868f103e043c280948301d2060c0c4839f01dd06262a884ef07963e1cb6886e912124b5418e81592b42071410b814311461fb436e40ef92de0ec48fd881f021e520c0c4818d0a0203a42c381cd12661cec39e92e30d1e52bc05586f712ca258c9768d4101de350c446844f1a7d035e27783cb085a1c6497a8909063a568410b80d728f225d496a81650a5a2fe42868bf692eb0e7c5fe49098aa25b440cc8719121110b6b5c85870a564b540b2842c92e705c411c834281df47ec41087e10b0e12fc34a80ef108a058c0ee875f07f248824b8c4d1272d25be04c86f72d8505fe055883f0dee15440bf8195079625bc8fd882b0efe0e841a89547108a05640b281c500de3b2c0ee812f09be13648338d5e92df16dcb6042a7875e33ca0bfc6f702fe0a9a168c0c114a90a9e1cf8a2282ff1bdc0eb84ef121659ec1e1954d04a201c40fe81950aa25c840e1944502fe442409c931b125219bc36e82a70cbe0b424b6c0c1145525a6009802492cf591c51a483f815613fc41f8ac30dee0f3496a483f82be4b5437b96c08c3f190c2a6845d0dbe1ba430f96ce8157288405543c3820259ea055c0ab0dee20fa055c3c30dee259c04c96c32d7225a47c380ab0aa20e7c04c96c312d206648fd881f07962f7c971850125461a3c0748cdd108a056462d81c3038a085c043914292d314ac2c3839f085b2f7ca5f8cd483a706542d2855103fa3ccc21681d329e9259e1e181950dee1544b6091fb10561dfc4b39375121603a4422815902ca07145118151256d259e37b80992d865b044b396c723f620ac3f5839f195630d24b3c3af25ca33524a7d67b129e4dfa4a6c71124190f0e37b84a10dee2534b6083c312b30e7c5ef494d8dee128404c86f72d8613bc0be815f239225341e596c726ea4b7c074821b02020e7c42b8cdc929b0f2c6798ce126ea4b7c1bc821b02021aac6908691212514b6b128bf88893136c29680770c660fccad6937b089123a69c7834280d7149c952806a885b06542a88719129a4bf4ad0972109da054c216440d875e2ada04cc39f013107a62ca9209081a124204cc09903d2339204cc09924b623a2496c69f089d23a647493ab013120ce10093868a0b1bbc43595370d061c042b68833260a14143a748e983d223a4496495387423292496c5871a6614ac2d6881f021e246667b920517e123a64748099032a07a4aeb83c5281e31fc07487e711ea14ac2c385ad104248ac5198d3709c659d40ee8dc68fcf28743f3875291eb504c69b48e983d234ca04cd39301310bde0be8180813307a456382f703d233dc0f4809917e10bde35182f691b750ac46d88a685ef23a43a881e9158e057c0f484ef05ee161c69985ad10464c64a798cf691d307a446fcac717e20f0c69948db8e3e48da468c15f15a91c862b1821b027621a21e3c721078e3aba463c21b0ac517362e6875691771854abd927691571d3c33b9346914f0f143a94869a85617361e28525281d0e6e1e281d7073512b626184ac86db00ec7e980de83d317340f4836c90c70e841a84833adee39ea0f4d44d0d2e1a7c38a91170d9e1b4c41981e900e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df6aeb81d7032a169427385450b2602bc29387090e590f46aeb869b10461ffc04c85352c760f2c0d5852901d20f1434d882b0efe02642c1853519ea0bac2719207073e4f946a08ca9016e165434593bf07a21cd2296c1d7078a589caeb87530fce1a7ca1587350a5a4fc2328c3570d36208c3ff80990a6a31249be8cf886af19441ab4757801a2602356c385188519469c984a68c1b0dec1b78d4686af04240d583572bae34d227fc69f07a314b419843578356026463181ab19e60e7c1ab83d1094d12ae1cf81ab19c10f461e581ab0a5203a41e28c7f2c22075c1e880990a1a0c246708d310026185c5178c43051618c438185990a5e323c42c877d240e345c2ca8701268e3bdc3d287570cfa22ea253c1ab1a690d5e0d5839f1a6a255c3538ce085bf596c5174109ad7a0264084870b06ae0b7c2c1966d15290f1e34888b286af06ac1e58357042a02641e3816b15090f1e16f869b10561fac04c835702122a144e683b12cd62a521abc1d701320b7c29a869b10461ffc1ab83c1078e4c1c55a43c781320424385837b0e590d5e1ab82df0d36208c3ff881f25e2026429a81090e161034b32868f158a2adc34182fd06de1cc431486da86af0b7c34d882b0fd604240d583cb04364b7c2068ab7139a21bc54a410982122b2404c81ab07960d5c10a83c70a062b0c4e684e30f922a521e3ca8506af1ac40d583cb2c220d5c96f93752cae086c08093d1078d0d5e04c82df0b06086655b93551529042608482190d36207c0878ac92726241210cc1ab160a2c042828650821306ac04c83cb021208545498a8f2726141410c4109958a04243a88ac88213075c73d81090d4e2b22084c1ab01320f2c5658ac9078a1c8408491c285c30bf4b3e42df83562b0a10ccacb21cd06ae04c850d079649140d5821910120b244cb81ab0132086417082df27fa0f2c4048a9485c30d5c04c82df248a14341e581ab0b1e086440482c90a5e551c9a184a70d5a4e4c68e87f915e90b7e1ab92450a1a02641e581ab0432202416482df0762261422d8ac484330b8404c81ab09fe4ff44ff83cb03560b8427f84ab01324ff40e683b10d621434922821906ae1e8c61f82eb2a8e0c2461e80bb09b61c0492880e90c1a193461d840f0c5e51423d1c2e10356026427f93fd073e30d227fc1ab05c202641e584ff188a0e14a7f89a2899302641b789a085c3132417093931469141e1c28cc089930b8404c82df0d62143492282190a5e06ac51284a7acde0262170c2df05c20d5c9c98099094e0e1462444a7894e1bbc9c982eb01321ac42869245043214bc0d581cd0b3e132456481990e023124216863107564ec2253d3932d850b8616f82e10a0e0d5c380858f0e821bbcaa384a68d5b4d0c4c144a783560bac4af8013128233b445584a710c1141e0d582df05d6257c67c44c991ce06aa170c88f03550b7e170809905be0dbc27f8cf485bf0b7c170d39309fe34e216fc1ab248a026428684ff0b3233d4297870d28de48120d5c2e101320e140d582df177d0b86264854b0b1e0b8410585b485c306ac17086b105be0f2c4fa89530612466a264c1ab05be2a1417086b10a1a49144cb821885c313fc0d58bef05bf16dc922850d0592265c16f858f05c2523c55d44a1898e128216fd2450a1a0b244cb82df267a13fc04c87a3158a257438593370ffe1ab216fc2df248a14344cb82c8894318bc42342df85be08d427f92450a1a0b2404c852f24761034250862f156e0dbc91f44a1813233d41b7899e85c30b7c11a84ff248a143416480990a5e48ec20689a9156d0b7e922850d0592265c25041ab8b1e06acac184ff05be14349228599132e2a1216fc1ab040a573427f92450a1a16644cb8ac883570e7c26482df08b605441708507035620cc4a989f485c34e4c11a895313f90b7e999896705be0b844fa8881144628c4353c3c50fcd141e264897d0b0e026422d923b134a269a0d5c1ab1a7113261cf80990a1a1a9c9c984c9267630041ab9393267606642a5859f0796116c3808c2d06122f2c1c286311dee36f48cb44c98d4e4e4c4be85870132132411a897f152513269c9897d0b0e0e7c04c8ad7099234f428346a793260f2c4d583ab26562fcc3538c9c9357264c04c897d0a5e26ac41989a917c126ae4be8cf9013214bc4d4c70d06de30624c9c97d013226944d4809902be264a4d4cac90d462a124d2c36f070e26924d3c15f0a0d269657186a3150d25f6922850d12fa0b224d1d65f01312686a4e87ff1545267e1d780990a5e1c2c60c49978132057c1c389938b0e141a4c6c385177d261693c809893072b6c3fc8adc930311a4a2a497f82be0e1c283d2cf0a0e50c24bed2450b6e2faa4bdc70317bd211e34886cb108e200c9789410911f0bac4af96c68d5b110c55f458ba852223a06fc53f0b1647b406f824d0d5923d647a966092f306d48a14435879610d23b9c3cb0ee503de38c80f6862f130c18b44e9805a13a2313c4790c4d13ce2c384f292eb00245c4440b8a8a102a258c57109611a6e41780988a1b1c9c28646978d361a5c34f80710bc525bea2686970d36507403892bc92cb31fcaf1444b8b8e112a1f5c3eb2b11129e26084a692c7147c638495fa5620262116c06f045925761b78ab692a70bac5f749098e46242249ec0a52d192466b388bde9213148438e941691eb) (ReplayFast.packedGroup 6 0xd2e1a58ab68257370c095499f80c211524cac0991329066e0cd9578932f196c3d44993802a2f724c6cd99097a36aa4c2d3bb0e9d22ae34488aa814704cc03281f10145260e9c994528d4b171c2e48e1504a9095e49886a504ad037600580dc8a4b0a44147406d8a4a01b24c0c13d2a7925fe05382bf29cd25f65138967813227721abc35716b9257e4f680991495257602e924892b300fcaf048b380a622ca4abc6031c49254e3da87032891250e2b7945a927f1214946483d8a9a50f496c883c927b340c04c8b5a92331ce42a68096920b5bb43e489cc86fb1b3421a837d15d523fe12982510b8e002c12048ef84a2094c00a8e92837b06f40db8526901320245ae48bb802a003404a46af8bf249da0fdd3ed03f5187630e86ae8eb318542fc864a819b1d6458740c5813a0312064c0c900020332459c02900f9204e5df89ff188630fc94e8c408eef13646984413885e104a34dc65f0d350316014811501891a6e15d94c28c231ddc01c848907f9031630888130189032e04f869b0195224e0168e8909d1184e0328612911f17fc1638e2490df027443748818572502a437c119087211d42f4907c90c717f4a17486193ca0fcc516485993b629a403a8b2c909f279c59780771721030e04e81150185211e5aa8b57097a2d4a3cfc0730f3d20265a882eb13b91f969208b60825737146e484d31bad03d609580f48cd319a469a47c18f822a2c03b8a828f9328a403c89fe8f8301cc47747a5974e2e6c25e8bae8f3f01d463e475993ba03b45ab44378ace10da38ecba707e62e6a356d22916b51a6e93285bc860f0a4418346698d223482306d285047a01240df46099dd201aa286c0990172030452244fb841213ea283c3b31bb512ae273893c87cb026467f43d19a0a1a4467f43a1813234021cfc71d063e4c821abc0991a090a9e04c8cd683570da4a0f415181323422084cab9013302641cf83a102120f4464b41098742185c04cc10906ae0f940d58109034e0f2c1538215013205440b5895882a30e7c04c84ab054e0a44084838712324e840a88c00854f0a9c11a8507054e169408481a70a1a0f040eb937525be551c1cb8101027611bc49582c902fa057c84183cf212d141e1538109034e06ac1e584a784364b7a1f2d393054d0f4608481a70a1a1c0c44882c8854f0a9c0848357834e14344cb870305910a9e08481ab01320e7c670955719a90636386836f0e6104261e5886302120f44381850d031a166430486ef0332129c33483570d362084915881f021e160c04c8535054e0f2c3808507085a03a41d583e4831b0f2c431860907a20c5408481991e86544c3778013094e0d5c34d881f01320a9c1e5870112e61a0c306838511fe312418e879f1c3a1a3c0c6460d87a204243048199062a129c0e683570d36207c08792bb10461ffc04c85350e5918261ab869b103e043c2539205039a0f4441187ff01320a9c61b83a10c12321467a460999320e144a1893f0796141434183c919f20ec490a879f11261cec30491c08a0f1bbca898f43062a2214380897311d2089418e8e1d2dee4a0cb0a961889934e8c14344a7894e0d5c04c8583054e13243858bbf2cda2fba264c3d1054e042426483570132160c1538bef0a0e4d545df450786ae1a6c41187ff054e02646428bc0894f026425382a7131a026430683568993496c5f944a7854e2fcc1e883cb074214141a843d187a20e7c1ab869b10461ffc04c8ce3190a30d21e8c357094e13241cf93930d36207cb38882b0fd602641e58ce70f3e1a3c61a838507424e9c449875905b218a41e844c9873e0d5c34d881f021e129c9028cd4894f0e7c1538bde86af02640d586ad07960e841a8810909561c0c1ab8099094e06ac28384c903320c543d285872cbe58dc297870b2862107c0ac885301e20d0c915876109e23f9c68b83f31a1d1e962558703035634a2264c4a706ae12ac38181ab19e606ac2648d288a0f0f2c15381ab042e439a253c4a70212141c92d84aa8a0f129c1ab83a1073e06ac1e5835119c21c0c28281ab013258d40e6850d0b3214bcb1b8c430a0e34c23d1c6b30e611946046845c86af06ac5f682a786ae0a9c04c865106de0e143d18235186d1e8e3288099070a0dec61a46518132183634d88230ffe14d420f415181321a6c41187ff0a6a1c2c398862910561fac40f92f1073e0f54b3282d902a21a3c64b83d18d061b6a16fc0bb28c90a9e1d0835702120b7c1e882a6894301c408088a287a306542d2831526ea0f041e842a785be0a9c04c81950356075ca8980130c2e255c51781fd25f60f0cb3d954d1a420094a8d8c43237205c411c8aab0f82343c16c82fd094234c216fc2a703560b7c4858a2e85bf0a9c04c870b032a06ac306801312ae3384517941f03fa4becb7242a7854e08d425542a789561c0c04c81ab054e318c0d5811305be0f543f287ff013206ac5518d2886af0e841ab42d181720b42296c0e30b224b321abc10906ae4e4c9ba83c1032a1694b61831507a357e402b884f26510d5e1ab81090ca2575c29683d1144a02643bec58314624d544ff43d18796575c0d5852907a21434381859901d202642c185350efa33d417584e327ca0774422477d81321a6c41187ff0a6a58ea1e8c3cb2bae06ac294869b10461ffc410922b013214d428683d111ea1df42cc93891445)) (q (ReplayFast.packedGroup 6 0x67c0a847c98212067c4a7897c8f1b291c637478b8132354c0d58d768b7f02642df461f8132067c67d45bfa712335a2b4c19f138d14ee2bc84b68a3b059466b41d38b5213743198c8682ff06540fe92fb0b4a05fc75c81d2894f059498544318c9a153c9644091940a3282005c00b002e02421e3c6b323510cae2d291b90fb201a20cfd10f0211060e7ab901f04fe40ca084c099033e0cac0849325030614dc29d41838b4e060c0cf84a68213067c084432b9116067e1df832b264a208c98c8537033e286c0ae87ff078e14742ae8cf687cf0ac483b419f86564c94411819f07ce1474abb8ce487cf0f1c0cf8cd487bf031c84a43c7878e0eec3ad81d7072e4dd4056832b033e16942b4861e878f0eec0eb839707be0cac28e932502ba0f1c41193190b7e0f9c1458395063e4dd463f81a1030616942c1878b0012164c43180af0e463dec6238381120a10c23c5d32510464c640ae85bf104248ac6be8c4687cf0eec0eb839725be169404c94a3125654d21e3c32b0a3a0f7c0ae81830f1a0f1c3f78a62878f0eec0eb839705160cac992881f0a3a0e5418f937518fe06840c185a50b062264004859310c602bc3918f7b012e0f1c5308a0f0f1629421e3c0e9078e24741f387c91f5922669928821245635f4519478d865614741dd81d7072e4dd4056878c8fdf2994b798a12878f0f1c52c88c914110f7e1dd832b07be075c9ba8397015a1fbc2b4d5370b2628521efd37501d20f7c195819f0ad1218e16e86ff0bc51fbe195851d0f1b067c2d2861fa9460a3c49595508ad3338c2508c348a3b1bd450a44a180e60ba447543df8306067c511432b877e0cac1ef84a1076e075c1cb819f0b4a1474563882f104248ac55a93890012164c49594a32a6e2b1228ec93910461ffc5638ab50a6a51c455b43df9592218c1db81d7072e12842d28ac7105e208491593890012164c49594a32a6e2b1419581d709424dd40748ac710c620bc410922b271200242c984e70b06147433e8abd143e0f7a20ec6930ebe064420e850889431bd400492e510c50cae4e681838f1a187c0cf84a10b0602642b4889906561fbc0ae932517a654fc2188823030635fc037920103ae0f14a688ddf281e18a409d83f518b92266b2884a08fdf187c084478d833e0a9c30fc3bf094115a63a884a189421fba29dc82326321e32254c2fd01b22262250d6fd0952067c2d3856903ae4dd41e092df0942040409b813b02660a9c0ae96270a7605742c180992b9e341a29dc0990dea22640be861f0a76427c7b0909b131a10ec6c9488b833e0a9a431c19f156912a625487ef8ad24c9441193190a6e5bf40cf809919ae1e3650d8ce88df316543c685150cf912a6b7e83572dfa15a4992881f100602649ba80e902021aac47183e5099654e41e384a91e6a369c2308f3c8ad30264b7e8ab88a8713743178d4a8a3b2afc56384cb078e14d42b4434badbe0e5a10cc54309ce282c43186f90b22147432e93ee833f08d410c932510464c640cf87ef0e060d2c16447ef8432067c37e87ef046a276a3f7c0991a02057c3f78c3890fb1284445434b813233a4a198d06843304240cfc3b7033e575410c419f8132067c381887d2db5067e10c92c505fe28ac1db94d3033e4bb407189cf203e40841a58ffa839702ec26c853507be072c09449b9876e57524d0c4d92b59238e35889b8852f13bc4d040cb852e032a205ced90815228e45192ca90c70bf4b71441b897a106a416c38310590cae9de89bc825704ac19540c38052030a328c54f0ca111ee2a6913881bb11ec06e4831801227023edc70310610c76246886282f308a418e4091812205e20f4c5c703d1187e761861e8817102c3ed444985d211220bfc19902fd074e7c381d28e6f238c72b451d8a3a1cda50ec717274903be2c080ee815f146c057492f85fa24ba1b7c09906dd086610c8a31046a33d4b7e932510464c6429b8a1c94632b1410cc21914571c0c50a42199456160c11a821894571bdc5634a29a866057cb798c68943f0ba454a4a1d946236b4622419fa37209440cf940e81b7036c42a4a1591220022508c3571a12340442b8cfe89fb0ec427e4a0b8d0a03644a1455b9af602645be45599826026458e44fd8fc613f408792f10ab6156477d4a018a56365a4ffc1932a010e6e11582290735215611494e510a927f626f84d91b2527de13d90fc93cb09ec13090be83571c340d549db813233a22c2c5c72a29106e1f9858508351dd68d591a308ea404a1b7c77506d60dbc59b49d78116071229dd30d2caa1b820cec38300f20672118c6f50461067629d819d2d59216604b8fa5034e01cc42c49d1813233f220dc41b1e7d271e04c8a26938702645a649c19822026458d49bf948602644f249bd9a9247e2416c1a7105a0dc46bf46c98d221b224ddca8902d62baa4dcc3d11a11219e29c8866936f02645aa455381322d72088c553022126d604c8b0e9367047c0928f4a9363048c7de49af905a17924d6c09916bd26ae1d88b0e92eb0b244ba49a9935201cc03b8af29353294c03c89d6934f026459249a581322d4a016c02d04ee10fc70c84e892330af43528eab0b2a265a311c1850a6e4fd212bcee70c46017c70882571231268e32d82c10bfe20da4c6c98d09a212fc6ca4995932a235a195c32b1baa377425e8de6934324841e6816114d9) (q (ReplayFast.packedGroup 6 0x14a40ca839b03ae1694495859309ce02bcb0885270cc21c7c38d886281b701ec0cf80990b3203cc6df80db179e356206dc099033e03cc05481092a26266c0ca85a72bae14a41cd8129020605c406d854f13ad036e0548109025202642d3819f00f6575c294859901e606542c1852b0b5a20ac3bf96112a2603ac0748c6d1b3605fc06d888d1b4903ce0798099033e03ac271807b0b3214ac2c185ab104248ac2df8d0681e702640cf80a90b4e0424aeb852901d203ac271807b0b3214ac2c185ab10561dfc4388c9b0736544cb08815101e61084082854f05160f140ca942b2c5a259442a9347080e115a0a8c0a90132067c2d381092bae14a4074819501d6138c03d85990a56160c2d5882b0efe21c464d96112a26208c3fb81290c3e06c406dc105078a16543458c9501b64efa094c0a901e7236cb0840eb821202a4aeb8568815301c40a8407b80e2067c04c96511a1101c63a18109032a067c2d285830132075c038854f00f603ac05482dd0b261bfc4958461025203cc9dc84d90176207c41087930fc21bd4376847d07e213e40ac92130ace39ec0ad95db25a62424a85415ba5e211bc683959d072d03ce08481d700e201ec07580f3025339ec20540eb80f6075c2d280a91256118407585930b064ee426c80bb10421f8444d847e81d70424038807b0a9e06540cf809919fa075c2d2892b0e860264955891d08ce11a4aa391df0d560f4464d828f2296464414d8293207246dcb07852c815301ec084819f01320b744a487ee80f7067c04c8d01021201c4075812900f647ec415877f10461ffc410922b103e4bc40548195033e026461c81631a0e1c2c9c48cd7046a33a40e580e9089e503c34793e6825302a4079c19f13a103ae0cf80991a02062c03d91fb104248ac3f0881f25e2208c29584e5015204240ca819f0b2e026467f8cfd128e252c68396810e164e241fc83fb19ae08d4674812901d203aca0783ab280e1d2c2b3873b198e056c0794129833e20ac3bf8128831701ec0548163833e1bdc04c8cfd2b4a335a054c07b00e211c41dc80a9243e165464a852b03ae067c04c894908023414271818a815311c41dc91fb104248ac41187ff0a56067c04c80a91a0e4e2466b823519d24df461c40a9833e026467f8471077201ec2ca811300e21d0c2c180a919d21c442668d050dee54dc0e48cd68153067c084809926ea4d440748a1080f71d0c0cf8099129201ea038c0710152058c0c88099033e27f40e085330b0616bc41187ff0212151427381d7032a067c2d280991292004c38186ff0dea1bb44958cd71a0e11aca3885e30f9a33a20e0c5830132067c4fe85af10461ffc084854509ce075c0ca85a51312261c38186ff0dea1bb44958d4f1b3a11ac29a85e328e21f346b9419189ce119479e41638132067c03881630b0628042d688230fee187c0c881b1833e02646808d0719fa1f5461c4191833e1bdc04c8d0119fa335c0b2945882c702a40eb86710132067c03880a90212165464a81d70cfa145427681630b0628040ca818b100e4dd4a07868f07564bcc3888ce88317160c2d6882b0efe067c074954702ff026464d88711a09058e23285950b4e137c9cf84b5130e285c3408103008e4efa054c1d700e2067c08980990f1a1694054892b08c21c0c2c185af10461ffc40f88030dea0f9467d8cd71a0e14cc19b80e926ea51c467440a9833e02645008d0109ca01c40cf811301321e342c185af10461ffc410922b103e02a4683870b27120f944a3894b19f6335c9a4823519d206440c59301083e13c43948163069a0fdc315855725e6328c07586930e761d7a054c19f022602643c686f70a3a4c02038c1d70e8604240cf8583013202a403883c310fa2224521807b123a14cc37a8703148a293451c84d10e1616ac41187ff02fe4dd4a388a3c82ff160c0cf809902120f0c52181d71112247452284d10dea29342d285930e0615142738195095e149c37f94e3121223d2038c19f013225240388743033e042404c87ef00f502a60cf810901321f643a18109033e160c04c85cf02fe263c4c3888913323ddcb3d88e30152207a0bfc17f0212067c04c85cf0dea15142738071032a169441f86ff1486292c52696292c1105fe3a1819f0212026403d898f132222244cc81b110ad03ce34a841c80f704242d9807b02fe0f0c079417f833e026451692e5147103ce0849721033e02640798a4d145a28e43c684a681e7067c08480992cf607d448580e907560e84683878b0aae353c0d58d7280f7067c08480990fb215a40e0807103ae04242d9819f013259ec079808d01d20e8467f885700f650fc682407b821206542a8817f03fa0cac0468071033e169404c8c39142212a412395a700f5091e3218595252e197441e41c1833e026451385b303820564084819f013259ec07483a119f6516467e809919f601c404c8cff19ae30e450884c50952569c64d822f227d0706038819f0212026451380f38aa206540fe967b03ea21ac07981c1071a003c09c8131048d16ce0cf810901321f6408487c9033e16ccb90897c8b6702642c1819f046a341c67d8cff1eee33a441187ff2551133629585a710ae1a4426580e925e60eac38741298b06026467f8cfd1872133405d938b025216cc13e8d4a8fdf20fc51343a1833e0e821f2c19f07c91f661e18a2682a3) (ReplayFast.packedGroup 6 0x3f9cb9682190dc225541ff958480f701ec004852b0b0602a42d68821245603ac08295eb25da04249c48ce7001214ac2c180a90b5a2084915810501d601ec07992ed02124e24415877f103e044ca0c8cd519b60ed426c80bb29ba575416c80e32b4e30d4097901f04e63fca084cd1b2b4a3392079c18b00f7002407581c9021203cc0e695eb00f605fcaea407b8212072405495eb01d64bb403d8113194e038c05c8cf903823122084c1c9001214ac2c180a90b5a207c075811325da03cc0e69419128233b400984d901761024677902f01c654dc446856d0a0233aa079c1c900f6002429585830b5a208c3ff807117c24df45df407b820a57ac69d80eb01e6002429585830b5a207c082807b283233da075d5eb001214ac2c185ad104248ac084810501d634dc9c48ce281d7002429585830b5a2084915810903224e2467380a9001214ac2c185ad104204240c880eb24564e2440f81ad1006043c385880b156a337429585830b5a2084915938910461ffc95987291316336431483f10a9e4b4a075c52b0b0616b4410922b271203aa0c8c009020a04249728ce482c70ed4983887f26123cdc1ed85772dee0af44cb4109abd6002429585830b5a208491581910212058c004852b0b0616b408481052bd62084915819110461ffc0d881f5297e323c62441f599f2002429585830b5a208c3ff870b186e072e318872883830dcc80f410980e22fbc03880090a56160c2d68105104248ac0c888230ffe2fc40e0810880f701ec082c00925ca07d437b92ed01520024082954319b5041608280a90226056412b81f500e21bdc00481cb2baa0eac5ef81cd295e33520e5c1f5020a1544b6880710dee4bb4af580a902260024295858301c6094cad38bdf039602e452d8fe3203e3fec7f983d704b63cb481042578aa20ed438c819906c2095c0e241f580124b9408282dd2bd602a408980090a561bdc0fa829b29b904162d380710152044c14b86f702090a5e00486f7052d0b7603886f717bd0a6e07b8304839732a4a5f8cb48383323c5df41ad90464c644108793103e043c0e6815f030a4fe40d681de815300240e580a905362f3c51940f78aa20ed438c8199126203dcaea83610c3638443248923107502a60e081cb01520024038858325ca4b1c29585a7147652fc51b83b50e324d841098551108a0664498815912890a6e0e580a91445072e05f81c1001214ac2c181cb05360b745e783a3018e5554af5832b066e52fca4f8cd2866f527c65e432b95c252fc58542dd85ba02a414d800923f6208c3ff852b19c633546478c3485bb02a40e58ce48537072c00481c105362f3c1d180c72aaa2b1c27d8ca48537072c00481c1015214ac14d820909f607dc30682dd0ec619346728c4f21660ac464b42dd876a08240cc8159037e070ca2e95f906c20c7c77385c70e0d0a6e00480a9079a091e42280088397002497281cb258e00240e080a90a5607d667381e7a6e633520e5c009038202a429583b507ba0f6c10482f92b8205f4ad383cd07ce1d8a0e0c0a9031703ac972800881e70c541da8f3710fe4c2402b95b32baa19bc3d440a9abd600240798583015247ec410922b038228d4295818a838314ac0c840a9815203ce05f80f2836334ec0d1d37319ed03ce0d180f30efa03cc00481c11449068e37b80f31465064618a83b50321056e7738341104d04a618a83b526524c24b1e88e881e704a437b81a3041200240ad91fb103e043c0e680f3039257ac67c40f381e64f520d1c6f702520724004815b23f6208c98c81a319ea063c0d894332bd62c220d8cc9303622c1a0d1c00923f6208c98c85830346072c9aa94331529072e0d181c9001247ec41193192bd628a457141a382b600240e481a3031e2b1c62381b186e232e20d1d5eb1b21064699481b12611056e0388bef0322544c10488170346002429580710b0601ec5f0870d2bd623e447d8bcb191e0dcc42d85432622306c0ad83eb251106460d18071032257ac6164191801201c42c181cb032257ac9aa8bca832301c40c841cb80e2302454381cb1781068e00480710fbe079c0d18c2c83cf01c40d18bcb185e2a4c0e5c15f2de5054618a83b526523cdc98494dd00ae2464ad941298dee00240e481290396544c8fd852b26e633d40098cf70b06208491581510412205c412884b186e18c40f382d905f232640fa949924a6056401287632b8e0adc3648cee83eb33d467b8c370c6233ac326891683cf47ec40f852b26e633d42c18821245605441048817021e07341ec83ab0e92079c347869101d225e467741cb83920024295937311222ada094c6f70392002403885830252544c5f08bef102e2fc45df87110e8614ac64783730c62214c2a18d4b2456132c26b815110f22fa45f3895117c9072600481c18a56160c18a83b526524c248fd8821245606c6474926307b506465e48d891521062e9b98a2482ff0eaca578cf882c733d4a5f8d3882b716a42d58c1b0996571c60f4151845608944744129801201c44488a84821301c45f0410582fa084c83840f387560f72075c07117bd036e09f81be815301c44fa407b97e201c606d80710d3202a2038c0db021203ac038875103ae0f14aeb88a709fe0e52038c0eb00f601c40cf80991b8236dc5e78d5c81d7036c054839b0d4d036e08480db0a8a067c05485a72bae)))) (q (q (ReplayFast.packedGroup 6 0x6c06f8b5f069a0ed463f81990395037e048807304260ed41de95d50036037c08d82df2a8e28bcaea8d3119c2310c68b837f09b6473216fc3b518fe066403d81cb89ce164c2a294dd0e82585415e8361072e15cc035411b96b602441da95d516ba024408d89dd0a6a1c2c63a88230ffe072c592411b877a2d8206fc1992dae0c5498495130e0225cc0bc409181be046c0488073040e2f82048c11b012233cc0cf8b4e82ef27840388a3e812302440bb411b81be0244039811b040e2fc403982070b1e54dc16f89f517de081ca53934317c90b7e03982071509046e04880730426046c0aecd33033e2d7a08dc0730122084c0ae837505be0ee408d8d312c0a310a1dcc2df02ba0dd4039809104260ee408dc2fb2baa466c0f8905702364cd21dcc15d00e60244109819f05be2d740cf960516490b7e03980910426031c517415d80e602441098ac30253067c53641219396274c0cf89c881bf04840488cf705be163caa38ab7144a33b45a780bb11ce00249a1870301be564480f41218252024403995eb05be167c2c7845b2a8e1d043328a33077234eca4e931916be239c004853f0dda1c0c2558ce5077e0d9c0ae83d72336048480f43b99616537c1e14129812257ac386818f02520b7c2c7845b2a8e1d0433283c306ea47fcafb885128322d8468e81cd02ba0ee467343c3831e29b40e68ac90766506490787fd158a2af405d84db28c90b7e0f08177842601ca094c9cd23fe2144a0c8a34812302440bb807303fe04a20d5c52f02ca3dfa0bbc091245233cc04892291a6601cc0bb81cd2bd607fc048922907f6063c0f2879d263e0b7c0d587032a8e1c340c78ce11a2e0da4a969434835701cc0bb81cd2bd607fc048922907f6063c0f2879d0e1a0024272859d0a5e14240d585870ffe1e6c915829107960f0c35884f107ee1ca4219860b0bd218e4a678838878701cc00481ff24520fec698852f039a063c0f2879d0ffe323c62142df812248a451741778d5a024603981ff012205dc03d870313ea01ec2c9953717e22f7caa383c310461ffc4618be082ef01cc04881ff161d024691495eb012201ec2c987032a6e137c03d86ed0b26160c0e695470e8219941df83ab0786207c410810f0fc24f540bb8cf51266138c16f8cec878724e441793b91bc50efe1ed82bd0b750246af58b4f07f22d7a039c09107c64b6c1ee95f52db6024403986f5073701ec587429b93b202a637a807a81235b6c04880732bf60a6c054858f178e025c326864f07a102a6054807317d90a6e0548073025348a45f640a9abf602a40cf8b5d0152067c5af80a925be04a404880a907861c2c0cf8b4f06e60e6a094c0a9033e0efc5b040a980e657ec5f780a9012201cc0948bf100e61c2c587807b05360ed4479429b87360dfc4bd4129815202440398bf109c601cc29a870b17c22c3c03d858326aa23cc1f083ab25e604a41b4897a825312a41f640a980e657ec5f7807317e201ccafd8bf3015218c4b1190fc812301ccafd89f5025248a42c78bc701520f7432689cd07765b9c2308cf50122473a094ca2f00e627d4063c19f13b901ceaf5807307ba0f8c37a92db053657d4004807b0a5615fc87391fb297e031c410922b169e04a45a6429b87ba0f8c37a92db2bea002403d90e7018e1bdc5b8425b93e201ec52f4073a6c257ec27d825b2452163c92a8bc707c602a432680972a8e1d04a3c82c708020a6c67a8073079a2c1a14dc6310535096eaf595fb04b634dcafd8cf51a624f1c69c425b815213ecaf5825b19ee2d7c27a83b31a7513d60e693d5021e207c49c8d3284b757ec28e825b09ea33cc318853500f620bc41187ff0e061ca4b34946289eb07843868373073657d41fd90e084b718c417490d121aa0dcc72b864d2176096c85586af21a6436427184db0cd213d46c3451d969e54a41b9839b16b513eeafd84fb2452163c92a8bc707c602a41ee80090c9a025c1d58741058e100404889ed19ea20d44ea44fbabd6137e5128a2f14664f1c51a44cda1ce09a486044c58e4e193404b879f153a249c7d04073834e02a41b88073113d12be8b08f8904e64442254c6bb21a111ae962846a843f087c8dd9094894f05b40ab447d86ce302a0bbc1cd02ed11ae10983e288d331ec5a7446187120dc4520442d8e2e1534879441d83fe2b0a204c25b1ef9101e536838916bd10068a291cf04e63eca1fdcd3507662fb21fcd3c716c10fde9be947727a90fae12d90e687cf09a485d43e58b02538a1e8c7c11f650f3657b8afb15e201dc31a8fa687870f84aaf43b98f2a1c0c00443a18dea00221cdc5350c6224d463a439589b2138c5d14359a2d209ac8f1434d80f634ca16ec2dd03e90cde03d8a2e86571a2415e8707063e0e4a16ec07b188507d659b81f516650a6e4d48f6c852f4d1c9ad4253ad662f8211cca93181655046004219967229a45868e7f165107d659c8e831651072603881c9105e4c9454841c980e2160c4119319150a14dc0ae8a1b2b9e30220e0c74d0381006e00d8884838306448f141ad863e4d5a0c8cc4f18b235c43198d648317084c9b0417f85f253720bbd3d519f1042663f95de820b14dc0c290e92ac503ce18a83592d4a4c241458289062a1bc4079834302ee05bc382884c81e74c241448f3718fe08e411d9235085902a61f083e280070364001960b0d0a) (ReplayFast.packedGroup 6 0xe5c2129282825319340c88400812301ec004857f01222c9c0948a6e812347ec41187ff108a05840488a7e824330c409081b110461ffc0aa418b83223a7a0adc0570dea4d8403d80090412211453681611699038e15b91b480af0ed42d380e329a60c54984932900ae084c1ec870324c60024911834280af0ed418a80571e6e4ca4a50870303320024952852b0afe47ec410922b02b623a2071c5a7035a038c9b082130eb606d2071c3b5035a038c0cc936129ba5b5c0e48b4d25da2c9400d95a713ba072c3a085930e0e17d40c58b3a83971b543a6818b09b22d0a0e4c199076a1c6437a85512da2095c1b0892304a906d61da801b0b4a075c9ba839f072e4a4ca5185c912561c1a0c5c22f226a451419a827f2835043614e88f681c7169c038818b035a01ec2738071076a006c0cc854506225b5c07185930e82537436881b50fda1c8c3e68361021a244c95240e3876a0664b6b831100f615140d684e700364bb43ed85930e82038ca6e86d1036a1fb439183610f7e4a920aac535083e05520d8c071156224445ed40af8a8a02ba0d6c01b11c9068e868827d1ed10686a51857a833f02e44b6417fa7b64a7c00f4151856e479a094cb6d16de23245b84121a64a20bc55840f7a7c257fc65940f3ad423f5206fd0b921fe0ad47f140c79dd60d7a057c1732cb1006e05780bf003502be00d82f929ba02bc37b80df015e006c77a820305f20f6c37a80090756527c06380f315862fb4b01939d18aa0dc46a340af81ee054406380f31a6603dc38180f3018e037c09480af0012048409495eb018e03cc1fd8cf282432fb456188f1188503de00d82f929ba031c0798d3301e6031c0948bed01e6031c0578ce101e657ac063812901be33cc1b483fb12b62b0a06fc0df01e7048407b807b0dea05fc0cf83b501e633920cfc12901ee01ec37a80af02fe57ac0cf8ac70a6e068c5f8419f985e2c2c29b81b082ff006c17c94dd02fe03dc0c0c70300f505fe09080f702fe04a429a81e717bd05feaf580af01ee01ec090882f10461c0c56b95771a9903de00d82f929ba05fc09480af01ed05feaf58b6082535a1400d4121815e048403d801b05f21bd41ed94dd0756072409493a1158d04a600d82f929ba04844178823263204a4057807102fe094c542417fa78e4e3455b416983b605a2094c0af024201ec00d82f90dea57aca6e8071064a04a469d938d159105562c18747161259a45504129985e580411c4121864a02bc09083a10dea05f400d8ef5040615fc29582f907be058453395eb150252fca6e8a70824304a409080af003605545bf8a7f1cfe5bf4590415580365a14090815519ea4f1c58f415d8ac22dda0aac53502421c2c3a180af00360be410c887b0c621cc4a5c85c482430484094c17f0035048600d96852bd602bc00d8a81177a2e040908c572a560d9ca94800906b6157c5d3412197762e045918bbd1736063ca94853506d2150c99b85550b0221445d393492d2a2eba06fc01b01be083c5ad40f794da2c3c73f8b4e81bf3bd400d40c78036083c77a40afa93e006a048ca7d2cd229a2039c9ef00f62972011c5932c61006e048801b02c61bd407b8a210122006ca6e83b50de606b417d8719258e01cc094956f03424dd41cb83610c260a2c15e8d9f1bf6189444a87408037024496395470dea02bc03980090046167c914858f0a921bdc103845b02fa1d0400d86650dd20efc1eb80df018e0484542815f1d1e2f7c10f822b02aa287490141218f322adc38883c2818f00245648ce711ce11f406340df840e2d845a78b0f14da4afc5a6402381221bd400492c72a8e02bc01182fb0dee26e4aea83ab01be2d6c0ae868f17da07340908749129a1e446c381811a8d057634186dc8243363c6f088cd1add037e004807b23f6207c58792f1021e2d849708b4e8047024437b80912a8e1bd4057807301be55bc109846b1cf60edcaae967906621bcc14582bb057a048401192bd0e8210b42be8d17033e0e5453b8b2516ee213c92b40df81221bd49639547015e01cc0ff801b01be0eac0ae839b17d90576004815d16b633cc67088cd1a2d06060b2921282bb01ec1ca94c508d22d8206fc55107b631fcb3c86f305160af438992bd0e8256cc39c96f903260cc2057c091144201cc05781a72ade0244aa386f5042611ac1db955d072e1b9437986f705160aec15e87410ada037c090871903424dd41b08dfb0c4a1884259861282430cc4007927b0f41037e4f3807114a902be03980af03c2081c0ff8120815f02bc048812901be0a6c4fc412982c6024437a807301ee084a06fc0910dea4b1c516825b066e2784a6089ea815f48a44e64091812202bc2c783b502c61d04a6e9245065502be06f80af02b9031e17b8008815f031c04880df015e28bc1dd83112baa01cc0ff83bd03ae08d41cf8397051606045dc8df11ada1c2c1c09643001204a43cf889e8303024406f83bb03ae0e5c145839f046a031c0578a2f0622575403981ff153a1314094800902fa06045ad4129834216940e540c781be02bc20e8072815f024406f807303fe0eecaea80c70252067c18881a10b4a4dd40eb8235073e0e5c14582df16da0e0462b80090b26218c05787231ef6216216fc1ff02524dd407484a1033e2c920e5c4e7116a218a08dc5452afe578206fc09100e6084c1de83b52baa)) (q (ReplayFast.packedGroup 6 0x23409f85fb0036070492f8eab02550b56a6a96a70272023409f96cd003607044ab82d50bf60b7c346925f1d561964095c4b702563bfa16fc0132d9a5354046808705aa17ec2a8813f05be24942ca85d70dea51543ab85750ae227fc9a742dfa9aa082409f801b1262154439c945d067e0b7c2bc94a307310b7e04685510e72517447e83a485ab006c4ab813f049e0702169c1e30e6e0b3e20082cf04ea09dc7d242cfa72244d215ac2951ee10aa68d682b720190a9e00d8a5b03810a761b2837f1afd0a3e0e596b1051d0a6e92c81ca850b303404c8b1684fb10bc32440258026147c28c80632506490c012425b8b9e36646d584c71b710966366843518ed078e25781e304ce102212bc01b04a60702109c01b04260702127c24f1fe60adc8a4424f8566093a129d0b905324332127c2b1206d092e7ab82af1f3d015e79680571885092634181c0848f026445b4239813223720c5c18b045b026445f418b8316252210ec1d70731086611482252c163fa40e0401f859e007c0e0418b927608a4112822b04320ccc193912c82e7004c11494e480330a9c5a6400ba9aa006c0e0821d03160824306800b02e624ec00c4173827e03ca00cc01301ee06fc5a6807b0dda05cc8f983e880170064040800b037d062e10e80bf041208b40468081010e004c00d94a304524a0c5a6807b0dea24ac326818a845b0874104822d169a126c03d422d8036528c0d980b1037e243c2a28f0d12550876b538ce08017004c00a800a8433006c0e09135053245ea109c3d701e5080e1db950e83ff0acc89341f7914a0b4c0e0416982d245dc15091b483970b5435b81c18c2e2cec04c8c9b01522cec0e08b3b03964ccc04c936f1935072e59d8099193603dc30b41c180e2185a0bcc70d2645045e16c8117024905a614a82ad231d04a609491490542446a094c2990566463a066cda301322e82063c4cb09ae344a057c22925ad000606680c7084600042eb85d50ba6174405783030c8204a2057c0af0002031c273854503324f1446880cd02d215cc2ea85d30b8e1c0c2c9817906aa281c79187bd1e92046c1848ec9011a37dc176416988461c8c2ea819906c2093c30d81090253194418040cd89ce15140cc80c7278a15cc2cf85a5084600043e687230bae171c05787030036090c07b81f7076a0e5c1b0912b0c360c14205845d00de310c69180cd1a422fb45178fc91a2d031e0e08169018e1c0c2c9811b0252000439185d70baa02bc0cc854509ce23440e5838d06121a0c50382d50a4e029493741cb8e461754084842b0a4e281c18441c18002031c094830082d3031c09480010602031c09480010e46175c2ea80af033215142738309140e149c2159283015e066427385450e46000406381290612281c293842b0bae17542538169004906b649e819180e22d320bcc1790731031e09480010e46174c05781990a8a1c0c0d683d7032251ac0639472835b03dc91487030b26046c094854509ce066439180af06c24a9430d95b91c1e310a0c8c3d72be651ca094c1990002151427387cd0e46174c3818593023604a400d83bd2452082407b80bf28d64d7c09f819106be57cc1b041918d564a947328e310cd234c206dc14101b504a62c98741025200040c8868b0605064609486f50b26560c326854509ce06643e6870302560702094c5932b061bd4381811b0bae175400081f905fa126c34081ad02523b2415882991c9e207477841298936164c2ea85d703f21bd40cc800105fa560c34081ad0daa1c0c08d854509ce1f344cb82f50322050c09481ac83233bfc0c8884682db269c61c40018e4602bc0cc854509ce00043ed81cb06c20d7c0ff93c52a02149c467842b071a175c2ea85450b26139c7f4801f063a13e40b6933083ff1c8c0cc84e70a8a072c1af83610eca30c40f3c38d0cd9072e39192a50c123a32000c001093507260da91a5235a1ad48d741b5836a1afc35c91b2836b0f1c8d341259e261af436191ea822f1aec36291e480ff01fc08b811f203501fe82a81251f7d00063818593023606d434586830e46175c2ea80af033215140d3859309ce000405293c50a4e5b2c215816d2a3647ba000c2c30522181c1a28ec91e123bc43de8f490caa072430d8ee104b2092414287b30f6e39bc3d3926b0eda092c10e82211c463cbc00080050f0a10bc03f41c99e923d0413882ec836b1a2c34180af0b260b340da87bd0d160b34341801b0a8a139c0cc87cd015e1c0c2c992eb036a146c7848f491e763b2472786bd025604940e48e9103ba0ce45b641c98a8a13dc9d6895e836b151427381990f9a11bc39185d70baa4f14293857b2d9610ac058936c815f06642c980ae836308b47d641ad99360d446188b4716862d245a58b410b021344b29419181320e8c6268d51018205867ab8ff304ee40ca0add607104d0556158829f223504a68668915053e0a6433d8fe31c0642e2090c329052a0aa207bc3bd00af0ed400d805701ee4c2499487010b62090207bc0570036569a02bc057062a0d0c0ac8703048d024604882a50566435a048d0ab055a42d202bc057017e0ed400d815b26c25374104814310f202442c981290e8230c407b8c9702aa3e940908a6d00f22d02094c01b0b261d040aa8129074629b44838b24825304a461a41558bf631fc2a093b7080a0ffc94c8eab08ba) (q (ReplayFast.packedGroup 6 0x4bac933850b0a1e049c25a83d90ed1049e2c7859f03d606843b44115822a049a083c259020d0c3e25c84b70a1e531a143c0711655088609c8308800f1ee43e58287061e001c2e18220898b0bb41cc44ad895a240c7d6436381320d8c5bf44af971e01c46dd424b84963eda157cfe321fe0abc86d44ad920626ca1cac61507290df66bd807116e50de604c837b06f229fa12cc32506fa0962254d10912b20712253d1871ffe11e48bf4095885e025208fc2510e9d047608f81191ea1045608e8114824f3f0409389b089333a248f84495892a292426d8d30892b136426b8a4a84b7096c04c8116885b1b54498441b81322e02202c09915010ffe347841a87d30fa424c43a9803600621d3c3a901320e9a08ac9031f820454805412587c2100409281c8843b075c1cc839707820cc20e4c33d043905be72682ab1e0d04961f0859500060f640eb8f3d0df21aac3a083b9103a008c7a38e8f1c9a07743f24117822e2eac2638b96822f13742658b9281a30c440f9400f8392045c36081248007034417e84050f6a003c0018760801f034406c82fd080a003c0a383ff085903460b7800f01a20b86301824082df1a0485495ef09290346022803f028d003e068800f080a1ed40bd88df03e205bc21682e0801f034400784a52152090424a85f9026a1b82252c5ff04820d7a068c0f901fa08944b480d1009a1a0424a4181a9ee0692011cb5d06ae008c00d83a30302338a14dc70b0a6a18b2148d07920e6097c84741c185220a6a0d0c2910341004e00981c0815f02bc0e0417f852205fa001c0030381042608481c08037006c0e044a1852250b21a5c2910695126e14886a488fb0a444cb446f852223ba235c291284111a6148931288c30a44296445b85221f4a170c2e10381111628281c086b70d6c0e041b3852206ca220c291106d10d63fd81c088670a4448d40dd85220372216c92f0381108e14887f280b30a4402c441d8522568a205c2910f510cfe19f81c088130a449cc44059fce0702200c2912b4d0fee148947a87f30a4494043f78522497a1f6c2911c490fa614893d687c3551c0e043df85224a821ecc29129450f46a9b81c0879b0a4494c43c7852238e21e1c2911cb50efe148940a877b0a4492c43bb8522553a1dcc29123bd0ecea8c81c0874b0a4494943a185224a9a1cfc67903810e2e33b81c085970b2c0e042c7858e070215fc2bf03810b1616281c085870b0c0e042c18582070215cc2b903810af615e81c085770aec0e0428b85160702069c0d3038108fe148823e84830a44120423d852208f2180c29106010c0e1488302860b0a4418243818ce6070217ec2fd03810d7e34281c081cb0a4407242d785ae070218bc68903810b7633f81c0847708ec0e042cd859a0702067c0cf0381035606a81c085130a240e042db8d1607020b1c3810381036606c81c081db0c5c25680ed0ef20ab49bc402396ba006c0e08d31074648a40118ce30dee1c0c9938163059233d4272858705b622bc4568b09151e2c1ca6f859b039a141c0c783b3293a57c439e873b07ee1ffc408850909e21ca430585e910350b6e47393b306ea30aa011cce30fea298c91486f7264e27540b18a6113f6008c67a41d583aa25a20d4ceef052a0a647564055855a40c2013c07300aa006c3018241004e569c1928e031c4a1c0c37b924f23be07040ae81a9053e43348bd907f0bb645e41eb81dd22fa059c1a396890f0106a600d81c107963f8c8028fcf203e405c1eb82a10352408481b83470f9e1f2c3eb838b0306099c3dd8ffa82bb3e4c14f8f5680e7006cad387030dee493c30180550482003470181b300360704ad983d71fc60adc87f405587b6006c3018241001a3894ad387030dee493c8ef95eb29220edc47f83a12dee1d041cf858f00aa58841fa82dc80ab006c3018e2507421d042c78e0303ee090400695a70e061bdc92796f7073e197c2ca856d038201548ef949107b623fc1db95eb0756089405f86d929fa0d7c039815d05b639da039c0731bea01ec5068373147d05761d28a57017a02e40ae8ba0874b3d447fa826710250e8600d86030482003470181c1036606921cdc3a1073646b21d0c295055a462a1cfc01b1d350e6e1509172872b197c07540238a7a1c2c1ba941910a21cb2009c01300450e060099570815f004c05741038026040a14bc013052d0426009810886cf004c42a4365802626120fdc01303f50d8600992e883d3004c0f4435f802614021adc0131155034600980d086ab004c494435380261c4a1a8c01308810d360098352867f004cae9433780261fb20fcc01303f10cae00994568653004cb26431180264fb217dc01312c50be600995c285ef004c37542f580261112176c01325050b7e00986a085ab004c9a742d380264af2128c013268d0826009920881d7004c2f14087841e0f8a005c0872452310cb66800b01d60822005c7030016082400d83a30381084e00d88bd0381082659280878036021c10481bf23be5b34169412b903a3e42043d4d5027e082400d81c1010e255c06f408780260b7c09594d5111e5b3404682d50c9a08241ee8087010204fc00d8595074a515445487030dda062c904800104a239ac4cb821285bf53544478209027e006c0e094a301e504ae00996cd00361774a8f84a502561964b7a412ba9aa5b3444796a70272) (ReplayFast.packedGroup 6 0xed6a81834300310de603c89cc8233412408c8fe2817b278c05e8b8486e744fc158902e86c700fc04b808f0a8e267a198c0190662540a1a6d1d1056e407a1a0c27704be3e1219ecf8504be3eba197c56d0cc50c2e1b9837c85c30114170429d86c60a7463b836918b90a1e1438c7284d74514888826b1ef90b46886914104d63de2166c0a701c90a9e52782a70bf60b34374834c854f152438a8739054e513496086a881ef03dc15582b11d590b3637b818a854f1bdc136c18b12dd0836115950282cf197c36c4037806e0b1c0b3800d036600dc16385ff09ce15dc27585170a160e6419e870707be1ce20b3c037058e17fc12040378ad61d02017c02f009a139ca2485770aea00dc16d8497057e09b201bd0a9005f0b341a0850b0a2a115c166833d0aee00bc01a82c1073100d630183ec805f180c1f68035059a0cf4192820d085e006c01b8eef05720b4477b8e791dfa3bcc7808e3503ba00bc23c8627165e2e143f883830f06059a01bc30b059900d6166833d0aee0e6415382cd006a180c1688e27006e39141f682c0806f38f401b842f09d6145428582ad0bda1154720837908e639241fe84890cd50b46106890c859b0a9c6b184eb09ce145c285860311810a9e285851508ad095e5ae82e716a108362ba85150ad6142c248849308ae11541e382ca80130024573809914f502fe4e18acc810f135c27189e680af015c12b801b004e572a039c0bd10c1015e02b83b70b4a006c39f807320f6227423e4073a58a015e039805680f7393423e4073810e083c54b405780e602fc03d82570036083436886d507ae0f640d9875301620a9c81990211fe6407c13a8056854f1cfc15882a59d8e3b242bd420d84ae0a9a07bce35054a38ba05fc65b017e006a03dc01b0806196c03d80bf8bf6419203dc4030cb60b3405880b3017e57ac12b801b07c60f7403986d5041a0ed41c6846f076e111c19780190f5e1bdc38180f70e7e01ec1688e2b0af5100e00d82572d3e3f8a12bc86d103a006c0e7801b1eea050412b42b588060a9415a8f7288b70e3c24743e987b206441f44441a18e0a6485841f5a1660ac47ef40f7966603dc0fa440fa1620acc87a43af875e0a841599114875f461c14c913a875340ac14f918686975a748648fdf053221b4859415582aa400415b918a82ab0a8414f9030810f006c0aa834b010e3dd21a5c2a702ab1fd400d834b1eea083cb0e815500350d2e190801a866f1104acf420f841e499a171c2a1206d083e107924b00363dd4013820d02ab0554ae4900482ab055400d420d8b1e006c2cf8741116211f2103c9c316c906be3fa8304830306040e74191836600349d740e381c6404a0c4cf6505323d8a0c0c18102d101662e88058825f0ebc1ea87e30fd24bc4988950925cd03b687f82b3217102a6053852480b3176419b40198032288c0c88ce113861fd466b4019875202a402c8bdf264e006202cc0ed19c60b8c4e18cd70152016405b8189279a55ac66c8ab509c201d40c2812f0ef64c6490b932d0a7e24820c4c05902263dd2076c0a900b2044c05cd24b1ee902a60c88ce080b32d3400c80a919c206bc5ef805908b602e466f405981da336c02c8019040e0ed4ab680a919c202f408992ef01e608349a18ab519b2062403a8cdf0b163b947a640ed80b20644670924b19c603b49e68cd909c23bfa076c1af17be0644670845b19be2d3400c80b9a452239c55a4059969a016400c80a919c216342cf80b9022648a43a093cd156a06cc40e847d19b201d44c98df280b306bc02c8019015233842c787410bf6196c8324059803202a46708bdf169a492c02c8cdb01da3372103c1af17be33540c79679003202a4670859f169a02e40d78bdf039a044c1d594830f361e4c9148ab503be337c29f925508b611841eb828e835f075c5a6801900e20edc67096a9040e552c0d74191803202a6054819117bd06be1a581af072d02a620780a909ed103e2638ce5258e339c27d840f144513ee67184c719ca4b1c67384e301ee2d3466a858318f5131eaf584c719cd13de0c584f719ce2d340fc807a89ef3394263d3c701ee3352054c0a91699103e0058ab501ee39fc66a43cf8b0256a21e5c53312e10e5626f8b5086c70dec1b140118b96004201cc0390be10de61148394804300840c542cd8a4a006a115c22b0dca03aa0f4c7e50045004600881e8851f06941664259879e46aa056ca210132492c0568967248a26d410289370a26563c97d828f2dde0962147d6552892517c20785c9051d096610290f0815b09644d6961b0e16078404c924b2d4e140c9228a7714f602b4263837926ee2aa453a40ad81324914b538a7b112e492c53b874307962aa4975947914ea143c1f991d7097a29e40569415065238742bc8fe484b3078412c4337866e1d0216bd3db05ad100e2018f7289e326bc3b984f10bc913d6089943a89e320b457544e58286025a256c4ad1d5a0ab476044ad854a0acc7804127824e047203fc07f200e413c08c91948777016c0b943ad8ada1d72190cf75049d04761d6805980360f6402c850f25d5045608a8fad095a0472056c127015a09661e583ac815b02b43b441578642055a056c25907b2016428780ad027624da056c259015a0eea08ec11d1eb5137e04c89ab16c1131e537820b13bd0966975830f0343143c2118768824f))))) (q (q (q (ReplayFast.packedGroup 6 0x5b40b3863b015d059e0b386d907ea1884169414f840e087c12486f712b2053c0e5421f8036154412486f50dee5b440b68a4f0f8e4424491825503c5081e2a882490dd21bdc00c82fd05ae4424254823f043d053e2a886f30dd25b440574105803608c410d817d1f8902fe04683028093439c02490b906660062024c049066a0062024c01b031641c40be8281049a012492a8969029e054c86f8223064e06b44e18207017e355c4b58bf50a6e160c3b193a10c460414014834700a202742644323a1ce0ccc19a90b9221241c2183c3f502d9099e133827922a507460e8830588b20c0a16fc56d0e810a7e87e90f7087243c2000c001002500464968010831b26b41834179a79e0c0a0b5c01b02d505de00d924d06fa0dd425040a58e06062c0fc407585fa1b72008c6a3003624f400d85a700ea0b7c39381772bae0c140bc85a7078a31fc03a80990606029426884dd00222e8a0bcc1772bae01d416f83031ede208c3ff8751013249340138179169d05de00d807505be169c181853901320a7c19189ed0c5e13747b78809104620943ff884b031a1b2cb498176853f0f1463f829e86470c0c03a82df00360264404916d104a212c41187ff0a72154c31787c5031a1a3caf68b4e80eb006c03a8a2706ba0a92182c721060a21a203ac30300ea20cc152429f8e6a0f143f38753272613fa03ac01b022601d4463924b0b1e183a03ac01b27260f1414f80750d464e0c257429f80361a8c2504075864601d4351829e8647006c5b986a3003650045c54075803618bc03a80710d46203c2ad43078036341a182c3c518fe158c1fd805702660b741e382d684af006c12b42dfaca226b2081c01b12f9004600d83c503ae1be4b6e84650a52145c27684eb0eaa040c00882de8607269400d8cfa85ff554c176425984b2474a15ac01b043505b600d816c854b006c249429f80360fa20e8c1d1140610fc15a429d80362102137c01b19d1096e00d8302847f06640c983228473006c5c280710199084e00d8019053a44d2104c01b1896135c26e8554814b006c0524203803624f20ffc01b07620f5443284fd031e156a0d7c1af14b5079e00d8b50835f006c0d78e2d034a038c32d859502de102a0d7c23f030101ee00d818b0dee08e202bc8a7078a06bcb084043a38a472c23c8644804f0d5c00dc0272bd6006c02180570152207403d40438086079c17f8023003612240a096a30d36026a076c0ed0282093a0f3c21302fe006a0e7c8bd02fd06a640e80a882ff05fc0e7960c82ff073c8da404383fe006c182802700360f6c02181e7071a0e3c0d4801f051e123c02b4043876a14f416b804302fd07fe263802700364bb419041d98786038a090c86d0241073e15681fe8253475415b9020822f462414f902e81bb1bbc1049380815302a412983e081530f84ae58505001615ac3d783e1015203740d4845b07b503762b583e10d02050418240a986860e4c1eb853c814b096c1ab400b814a0064005856907c204a4ae581cf0d0204d40a084870532008ca92839d07462e2c26e84cb170650145c340a58ac2002c1f081290d020c1a005c01907c20e8c2ca83e10ad61a0410195cb090e0a9414c81cf0ad2008c34380a9084e125c2bd80a503b2002c06e844708d503762468487255613e408b850f01ba56dc4e2400b8e0e002c13744278ad61a041f095cb0532123424381cf0ad2008c33a80a903160b4c182847b022e109cadb456b82520f82152c57317b20a922b4c5050e5e15841f083d704a515860e783e08a0b0f840e792ed06060f82230c1412b9508e611c899c85ab114c7e686fd0c990ac6a8982d480f7572c0d980b107b2165415282b11c9e01ea1ffd18d053e40ca1b2c30b06ca10ec7c982951f3d0d968d1829523050c2e8d582952311083e925820f08c2305c5548a4f137e0d9404c830a86cb19944f3887713d207e41b283ff14591186513809908c10c2e9258505144d0a1e1b784af06160a1a2afc54529c107ee1e281fa8aaf1e5c40c455581322e42260cd210982345a2a1c47d034914f61dc853d14b50cb688f832d2325150627581a90452196c075453d8772217a14cd13f05324622299c13f10ea42a422c452d832e25740e24091842e024228ec14101d90b8e171918f056e4012171c29f05c50bee2a291ed05f5143626d87768a13120c333425784ae2c92283c31127d50a4e86690b90526436a24cc13f06010fa6698807117190a5e01884988017002c235423f8b2a0fa2092c215024a086a0d7c65f052d031679e821080e701cc062416782ce07da054c0a9003608fc0d7850580ae293a0d7d24b0a0a06bc00d45058036296c282885f003514163fa801b05ae3dd42c687408153180c054868700ad02a62e4801b091202a40944489849e006a135c2b104d5038e24480e287530ea415b95be8a070c644b4450184be455a27dc6ed0dfe03aa27bce2b05563a5a251c64508ea128c8e342a39f1a0a8c7a944f389e61afc35c914689e744ec359913c898f1a0402b44a194e601c4574449789ce31aa249cd0300e22d4206dc0db06010a162ac84d70509002e005817c892307140a1930289130aac156903688c302b44f8444780164a3a201c43d23c50f8e4b480b1248d0f7e40084f283bf221c91381de87bb195c12843c78dc21d6436e40bd8a1a02f21dbc0450941) (ReplayFast.packedGroup 6 0x50c09d82fd0daa02c44d1937508de09ac0b040b18daa0bf40068143028202c4854845906060ffc08b843f02b903ce0c6863507fd02c617e8461001b0bf4058810d0da21b541f7800d01e6006c09a832b82da0624220832b04ee0d2a195d03d216e127c10d40f3801a02c407982fc801b043405882fd08122074006410d85fa02c406f851d05f902c617e90a9000602c44368875121a14cc086830281630bf420086f7065604e405881bf066e0bf496f8363872a0d3219bc2fd065604e485486d520f6116418186f702da063431a834a86570cac447814486570bf419585c907da0512195c2fd0c060cda058c3b905f900360a28139027e169436a82fd27d6144c28c8523032a572c1ec81b3001a02c445d857b08aa58fc6414263a33a10f48d240cb828e10240d24029805203243b8876b04c6453c065916e84c7098c459421b96ae026410d41e983d202641b140c7818e1302183d3cd060508761d688d904390a4e19581028243048414941d58336075217fd34527d10bd621083028547151c1814243a6860c0a11fc39105fe0bd42718306846f08dc04c8b188343293c2fd935b07ba1d4a0b3c03f1dce234c2e38347048505565d18099060d049e011845f031903ee5d78099047d010e2518042814726dc0f64075803e04fc0e5403b885e044c04b4037806e028c0d092ea806f028c093858f0076028c01b80fb07b201d207dc4b3096e143c2da813b02660b5a051c0370076007c0e582df0b1e4bac933850f0a96050425982110da6028a01bc58f006d039631a816c806f00dc3b440a3a7f606340b685b9268616dc0b384e513e60c0a01bc03724960a8c07d80a3054600dc072803b076a04e409d90a92b5616d4181850f02aa50541d242a38076039401b924b076e0ef436b41558752055421c843f05463ea21dec3b511020b8a1dac6db077e07da00dc01b09310eb600d8e5c8123006c0484125803604920d6c01b03590a1e00d8286850b006c14240db8036036a062c01b018902f600d80bc8443006c1104395803613c2189c01b0625041e00d81068727006c2ac4391803612521c7c01b1329033600d80cc8703006c733437d80360e521bcc01b0ab50db600d89ba86c7006c471435d8036232a1abc01b1c850d2600d8e1c868f006c7164343803641d210bc01b042d0cfe00d8948866b006c476430180360c02184c01b0611085600d82148423006c108433380362282193c01b1b010c8e00d8976863f006c606430f803635d2183c01b1b490bfe00d8da285eb006c522424d80362e1a120c01b1b5108fe00d8dae847b006c57242378036303a118c01b1aed08ae00d8d78844f006c6d8422380362ba210fc01b15b1086600d8aec841f006c5c541ed803633f20f5c01b1a05074600d8ab88377006c60841b980362f8a0abc01b151104c600d83c8823b006c68440f7803635ea01bc0e500761b8400d80e527f64d0c181803705fa083c0c6816d0c6a01dc189801b267e4dd404b84f11f4100de00d830101ee305c9a18303006e03949fd803b0b3e4cf408e800d031a05b431a8155077a0f6425b411d80360894120823d0b92102c70e857905fd03de01b924b0b3e011421982c481cb4d0c2fc93fb0076192c16f8fe481470114072403b803600ec36780a3061e04740f89245182e2884124858f25d6102428784b30af2387407b8236823b163c01d86cf2752143c25985790a16088c1cb403b803600ec368830f20f6028c09d88832ada0c4c0f58396814724dc2dc850f112900ee2c7801b007606e409886df2b56492c9229655182e4ea4285850f02ae088c05183c9023a0c7cb0340a3814616e4098803b24964cf40f8820f022a3dd4165411d8dbe4ea428785b9182e047407b857922c612d208ecc1724964cf40f881ed041e06ec08a40a38076492cad592452caa1b7c9d4850f0372055c28585b90262167c05c80a3103a0e447a78147023a0f0432940a3982e492c14780a3096a15e40ddc0f726ea4cf42ab41b9844e089405c41578d3a195c0ab41318dbe1a7432b924b007656ac92296550262163c9d4850f18fe055e19f80eb084617fc0e8413189d604c4111956c82631b7c32b85b92752143c289813102ae559c25a41578bc2172c92584b103d60bd2098c01b2752143c275924b00761b7c2cf8313026215e425a823107260c7ca29830682633d3c1cb881d028d03de00d8399072e0c7c1e440b9905205b201dc0f7026200ec92582dd017204f449b80e50a1e3a7207bd24b037603dc1c082dd248a2f540ab80970a961f449d481b90ada0ed47f2822a82af03dc16e924b248a2f5445c81bb044a223c01f82c10dbe1a7419f83630a961f449d481b70372055c02d809282af15bc2b6803f044a0d2425a842902ae25a207bc219043e1b4414780f70445087e18786df20f6572a00ec65b0a4a1024006801d12f106ee0dd85ff05ba087c18781390dbd087e36888bc837706ec10cc88f007e1b7c32b869d044a0924194823c837749149258bd51172087c09b8143061e06ec10c828f0cae03ac118c4eb0447167c124858f08f9087e14f83028263087c098813d126e0eb42dc421fa48a492c5ea836c8437006c67f420789ce00bc3b04167860601dc1bc414f8036053c37b801902ce1da410d832282cf092437b82fd05ae256412482fd03ee1bdc0c586f30dd2)) (q (ReplayFast.packedGroup 6 0x34205408780e603dc52d4073805e021c4bf808700e600340538a970e81029e07b81ae810f03dc0d2886d015101ce04380df01ee01cc0c8818080e71a040178f75068e02da017c08701ee00bc07081ce808b01341768508805f021c017831d0606029c09e80f7103a0d92017c087019600bc31f863d10da06a41e6402f810e00bc039804501ba53da022c02f0352021a017c0f7010e032c2f9802f008a0d1ca7b8e84805f00bc2a0404581ee011407140cb810e029c065813d019a1234023848111aa146c071c00d0865033605380cb027a03dc060829508b20c0c04380cd01c603b421d881d230903b640e918081c704f414a812a819b04f414a84590606033421c843f103a3e32066c13d103a3e3a060c4590606030406682631f31033621c843f1f2d030622c80c10605032e07b8a5b010e17fc1f6808701ee032a060d1a51f3610ec8cf40a981ee05a2053c0a701ee05fc17080a8808b01140e740a78152029c054886d04a502a607b82af01ee0034054969b09ee11f205bc0f7001a05bc2a140a981ee3812053c0a70365021e006874080e7089411480a880ab040c11f850d013203340438154801b038c079873f0b26165405b944900e603c4076800d0606015421c80c080ab0aa41558054801b165403980b70b26512439f80f1001a038c2b6858f01da0abc09b9405018e1b84013400d88b20c0c07d890d001a0e6a07dc0c10876092a060c0c105560adc8d040f1816e1cfc0ec40e38e7e16547ba830101c503864d181a4816f1cfc039858f0b2a15b40bf83210006009c06380b728d25014ae38135038102de181820909a60332039c0e1016e164c2ca80f105560dcc08b91ab2892223c2ff865b24c62a5c83d91d71f5a0fdc1fc91690006417c1ac91e908b2067c03940f7860203ce001825a81e30544070c595205e164c070830328be475c07880f305320c2c43a888f08063eb2079c81d01e3479cae882b3121a44fa070d02f01c203b62ca81cf121a21b40b440e18b2a3dd42c98003027e038420b845910ea17cc755829881c33dd409f814101c2116443a840e81c3512402382cd075d030680482ad204902f618a813080b302ec1ef96488093082c081400b8016038405e80490dee030421a4049801603840a780bd0dee01242ca84352c5e05b4053953d0489012637b818b00b20d5415a8048801703840a786f700321bd400182bb058a002c46c958d043a3fda070c0bd0dee036c0e7841d01c502f637b824901c202f40e78191034902f607086810cde092437b801903161bd40018355073a02f408240e1849221b406fc8bd01b7000c18040c180061ba43798955015d02c603b8635258502b611d82d6814b153c1814091867a0b42021c6190c2a12e2015c09914cd0076013816b0509006e0eb8090801f003c013400d887e10e47d482a11f19000e17e816d001a00ac0018019080209b411782128007007404c801b001a000c01a804311ae2314b3b88b68087006c00e80990056029401a804302da0e1438082d90fce1bbc1d586970e9e1c2460c40438a6a14bc5d8402b803a0bf400d800d073a0064015820301320b6437b818d06de59dc0ff8b808057000c4da801d800606e417e800d00364bb40f383a3039a0064380801d014a00d40158379061e0c8c11586ef0a6a03043c7869705be1d043a7811f111a077c2888521065e0a34181821f29620ac41188457097e0fc4a40402b805600d637b818c8057063c380833f0406028c3c787e70dde14d416f83ab0d2e177c25f968b0435007600680350056007201ac00d000604c417e81e725da0c3c19380c1068643ac0a0902080570d0c08e401d831e0bf400d81e7074600640e681e5021e207c37b818d105e080a00dc0372d4e000c922924b001a05b417e811324ce2aa4510814302820c0ca3c83950042006c554803724960264056839d00320be409884df0f4a46f2006c16d00060bf4089800d24965a9c92280372726499c5108aa9028605041819479003602640568d1d16462edc38e80fb150206140ce401b92ea079c05180c107e63d4c8118079097a08f2006d39305fa006c0cc800d085a154424883b901d9003600682fd074600640c6801b034e02641a280030e064bb400e82270376345429a816b062a03040a181410ec6405c0158f56803b00340c6801b05fa0e8c00c87010e06066405182fd018200740ac80db01e20c0ca3c8a18803b05b4001801d26a605ac1819459072500760a1814103063f3c36a950d0f41006e006800305fa08541d180190dee063404c800305fa0db40b5870325da20c418f815f018241c42348fe2801b05b400182fd001a1b5400d801d2152268c4478459060603cc2168215053d007600686d502da00740a182ce803b0bf4001800d0daa006cae581b30da208a400e840902da051401a88bb197e06340b580e1046d00d6498808d031a0c0c31a81f48037003436a86d105fa050400d813510da2074220832b06960624227843f0605003617e800d2bde1472006c2fd001a050c01a80de801b0bf412782fd0006003437b8400801b0df4171812924c60e340b683b902b6101c1a64003801a04ec9ba810d00060bf4058800d040a07f40a090a902da057404c80710472088c07b8371008505761b181e7073a1bdc00c410d816200340a0824f05f902c6006816d0282) (q (ReplayFast.packedGroup 6 0x1c0c0c6823501320b240e88cc304dd010601380410dfa000401b80990436492c0e881ed069e01641f983f1022e0c12020c027000204642908549249600ec9228117025201040ce41198a921ce401d811681b71ac40b54071817e063a023c1970305000604c800100ea07b2000c071013207440f5847101b6136426b84d1097e02fc01380a50436000c17a811b000205fca24804702b5036e0b6811900de02640f582a500e20744000834f02460294422809900020d3c29581b902b207740b28019104e09bc9b980db023a057401341238b0616bc410922b12c1046604c81eb0b060a942d7882b0efe04640b789a105b200fa08ccfad013207ac152807103a200041a790f708e202fc14e813528b20fcc0c440db8b0616bc41087932a0e059400c9355006901c60d3820300e2031e10a8092815f3ed435f8fb08153009c2708181099e086a04dc61504f9024e04992db21ee002c0138075015e080a049c05f0136009c05480db21ee1b54369816d21fe440404990b9018e046487881051eda09cc87341198bde11cc30840c78136009c05490f701b6024c85c816d000601dc7b68e5307d64302049c0270daa43fc00182c505723f8c08c90cd02461b8c7b690f10082016c04981048153026c01380a9018e036e06d805e818f009c87e90f706be1b5c370800302da031c7b682ef0999031e13b812321720b147f140a980be026c013800321ee028c26c84c3015202640f58037043502a604d80270152083c01b824c815305b49ca818c813706340549267001a1ac487b809b029e031c09891010d7a436c3dd8121058e0bd40b684b904425a62098c6b10bea49da04dc5f50d6249dc04d41218d6204c2054c0a921f9027e358927680bf05b401fc647000e394c01f85c1000d00fe2f3814a800f4f0c0b3805f21aa434413f8f67007e04840db886d0bfe57f47eb83ed064a0b0475090c3013e00fc1a286372212433c83480070ede44c202fc9f7278606ec0b390e3034604844368fd905560b04862809f00be438c11990e50d7616f43dc87c312020bca0b3c16713ca438c13290bc82cf43541f390d082434f0c02f803f011e024c0528121033206ec17282e90596009c252816703ce07b405d8e2a83334f0c01f805f011e024c0528e9702cf3a840cc816682430fb424d8120836f06ec86a90d104fe3d9c13481b7217506ee0dd827b04ca068c0db90bc8377438c13c82611ed642fc0dbc05f04aa188400741b381b2000c10a8102835f0bd408d41ad85ea52c20d4c129003604aa0d2c465022504d60208134833f0a8c2da419d8df649ea0c9c293005d06462a88826831f0364081418983ba408a07cc0f912d1060e07d852683030bd425c417f825652cc08d411385ea12d2049c1130125023e089808e8217044c085416f8226085a0b5c113061105a608982b4829b044c1084103829a040a0a2c145020505260a481028297052c08140898112040a041c083020502fe05f810281b3036408141418282040a099c133020504ee09d81028287050c081413f827e040a0b1c205020503f607e810281ff03fc08141018202040a07cc0f90205033e067810281ab035408140818102040a09cc1fd020504de09b810280ab04e408140038006040a00ec01d00a9058626a963280b3162402c415f83ae07ea090c1212d3505760068444800301c4000415b801a0eca0abc00d07a10556006876882a300341c5414f801a0b6a0a3c00d062d024e2178092827b10bc20a4135885e1042098c42f0c9904ae22e830282531154181411b88ae0c0a044c0890605045e3218302822b18f4181410d8c7e0c0a083c44d0605041622983028107020c1814085810a0c0a045c08b060503ee212830281e7153418140f1861e02645bb402b8056055a076c23d013229e2071c23101322de2070c4050431037e20d832681bb0ccc04c8896819b091c19a40cb845a0cfa062c00d02c502de006835b0e8100060008099067e09bc0dc870300321bd40c68535105e1c349e38369104604743ff81f90e6202a401340af89ae028a000c0af0dea026419f800d031a1c0c00c938d00020742057c099037102a6318816c814f0c0ca478102812f1c2c317853908861ffc394408d834e02640c6943312e9021e0c381a701320a9c0c6872512e901d600683e080270034009400f8db6003a039c115005f051c081402383d2008a00fc5a30e3e149a00dc0410036007c302944919061c0c08d401f8036322c020800d246618049f18c8324f60234228816d005e09249228055003e44fa017c70303160214554802f291a139c28f82fb03260f8c0e5402f811a1bd40c6870302da139c0db8381042e12ac0d6837f11a600bc148833922663fac23b80a2805f3fbc846401fa39a09d48f1401b80825adc00d8953191600340b6802f00ea007c09e82bb2785007e4a9801b005e007c64582d70006050c013816d0dea06340839616805f05b42c984e7003e006c4a98c8b001a1ec404b855f27925a3437f801700ba017c14081cb0dda39ac05793c50661007e02087032d6d006e45c87031172254c91986f5020e44d484a83390031003600687410036021c017800d1eea121c90b85b9062616dc28580c48037021c039802f003606a47ba401b80e600bc07b800d095a007c71980a70cc2006c2bd40a780e603dc00f8e33095a) (ReplayFast.packedGroup 6 0x22c1a38207091624fc0eb93a902dd00d600a816d000e08940269513040e0d1c0148969032e1814045800f03ee0e7c01d8073003e4a5403380348077009c174805905aa138431991a48053076c0698289090607da00ac0072a2601342528015004a034c14481f6804b1814026808b044a25a40cb81c700b24d7409e4015a496013425280072a261814045800f068e081c112816f03ae24fc0fb828b051225a411a9513068e089400a895d07760d4c143807e802b00540f88072802b06540eb8e090389001e007801502da001c9258024800f0054003800f068e01343028207044a05b400f80250b1a05e405d939b029a075c188867d0af6119c242807302164a540338353259204aa012c169007d007e013816d09c201dc7d64015802a003a003c00f000e00560b5924b0131001e007803b009a023c02d81a5020a0054112801f004e05b4174800702be008c35580a92351001e003814d02f1001e71f800702d9007e112924b003e38fc02f401f82d2141a007c01f001e000c012813700bd009601280d9009a007c00784a5000607dc144924b044a040c014896906ba05ea014c025003e003c92580fd0365009606c801f001e492c001804d094a07dc012828b12860d1c3028207044a02fc045951300e205cc09c8067252a04ac128811506a203ac3738356804b01343028225027a1644014808b2a2605d41dd8025038900a6014810306ba08540bd81ef01fa0d9a014c05b0129007e06c804d044a00a40a4802f003e1294925894303ee0184144821502be0492014c0d9068e0134302822500060b1c15c801f12860e5c1cc805d028a0c54014858d0b2204f407d8045042a0f140924045809a181410380448053250c1cc831506360894026805d068e18141038361085600a4022c08b296d00a64a18145005204940b1834880530134302961100c5003e00f80d908e20d1c0268605040e0894022808b2a26020409d8193001e15bc1768943004a019494a89a3073e094430e802306a60d1c21881270051003e00f80810276544c302804d011603641a38207044a120c0fb828b02e6003c12892948103036408182c70572250c1cc833b037d011600f80d9009a1814022856f03ae250c163810300c7085405d93a8808b007c1a3804d040e08942418045001e018c1cb84c5063203e405e406381b20ae41448173020605ec09281f10221003e1a3804d0c0a081c11280fd00c603fc1a482b90516003c22582f6808b007c06c8347009a18141038225008a03f4031806701020ae4145810304a2085405d852681030d1c1038483010101161a382070906007c06c804d008a02060fb813b0125011606c82b9051205cc081831902f61cd4088835c803f05b400f8055026e00fa00fc04502ba007c030c0d9068e01343028207044a02fca898081027a04244b4805d0b2202cc75a401f808a03640ae804d0c0a089400f809500ba5bc4144814902be0c1c10a405d898a3344281401f868e081c0268605044a0054041805d00c2057c09e85910de20d8400f80bb018d057606c804d0c0a08940eb82ed1286020c02e806101020b1c1cf813d0292094491c8214808b0114026822502ba0bb402d808102c905761a382d5044a081c02680450b220584241815d001d059606c8943058e0524922812482c319f4232926905d901161a3804d0c0a081c112813d1f9a020c176804502ba003c0d281370125057606c82250286015415c834919a2141a014d1b71f7200a481c415b814a0a8c10a4021854e00820acc2671f3100060008c9082af00046934029800200a20a7c001052d052e0008256826b00041be41318002224a061c0010185048e000886e81930004064411d80022d3a08cc00114d9045e0008b60821f000458740bb854614fc09e409982d2024a045c0a50a8a04f2043c1e7000301d40004021a5823202000c001248a008400c8099069e021c0ee8099011602ec0f6408b8002022c046ca210319022e04593892456214c40a8767013215740e8408b81160002043c099069e00042c7800d004202340438151028e0b2c08780b102fa28842c2820c821f021c3328001013207b40b08036811b02340b280010b1e0084058817d1f9d02c60249128811b02640f6808d004e136c000858f0042062c3a0866502a2051c0b082a3016206341698353021a1ce2058c1650a5e53ec0d5408d82aa0002045c0490fa1016604580588043008400080378b1e090a01ac12b06a610c2010c703006a02640dc80750dee06340108001013205b403b80a31f92023401b80b10481023601384490b310086000924500020234024809903a20084000808d0092045c164809903a200d40dc8185031a04743858155021e009a08bca210001003e355800e821f31940b640ab871205b2010c001011a012401a80990e0606e400082a70b1e055c2cc8887101a043ca9083ab00420682046d2670001021e5278000806b00d4000808582c6499a020c1630b6a15b408084b50a4602aa01ac703022e01d4051858709de010411a809909b602ec042853104de061c043811d011a1e541ba8034811b1c442b285670dee063404683750f0e1e243b392f10fc221743a287a308fd021e27780870001045e04c834e810b021404c81d0810b000410080410d6205b40b5803e80b302144b44041808216dc00040418082)))) (q (q (ReplayFast.packedGroup 6 0xaf42f5814f04ea466a000c0710066000400682bd0016006c8d1400b8002003416189a3057a01c402e8629001600bc0279011224a3e7409880050059013e4d1800d057a02e44c1806c800301c402f91b5001600cc03782bb0572023c02f8001204a44dc2f5804f00aa0bbc82d9165013a097c0a7404f80be18a403b8fa8800301bc01982bb0572023c02f80011fe2020c7aa802d009e014c1198ff8810701bc15c82bb00be00047f880330106023a000c06f00660aec15c808f00be000404e80910bd604c40a7825f04ea0254177915e812b09d47d1409180de0ae402f9148800301bc01982bb0572023c02f86290002413402a916305a205b2000c06f00660aec15c808f00be000419c809100aa458c1a0816c812302cc81d40018bd601bc01982bb0572023c02f8001000a00b40488f5d02864112048c05f0c5201548b1809102d9023e02e805f0c52476c81a8109001617ac0478157000241840028055005a02ba047c3390166428a037c0f700dd01de21f830480df00cc038805f01f646841d090a905ad00ce038805f00de00cc03b80fb077e414c09183a1201d01de07b803380de18a41f88439060a17a402e805f006601dc15d82b9206a3fc4041c2ef1ff2097c0b64077801601bc02f80710bd210e4019900f057e448c07d862907e20c14041816d04661402037c00d058601c44d182bd0bd210e403b4033801611d4019806e80ef404c8938031001611d4037c3fd24c2032202bd1270672420a001c00302da06341c2805680072884001404d8546013202bc09b00ad000e04d800300af036c8cd400382da000c314811b02d20e140c6836b222e1c6408e4003823605a40b68385031a15441bb801906d605bc0ca85a50406015c04d807700de023c37d8f39037a000c06d91a48007000c083408f80ae148438c871501be03c407f882b104a1dfc425812d002e03a434780950972038a03bc11b02d205b41c2818d0aa20ddc00c816f032a080c02b809b038a05c40ba816d0b4a049403b810b0a42145406d808e824b036c7cc4121a86e208c3ff872a823705b406d803e809b0bd408a4003809a000a040c081000500860108002804f009c001407580ea104a04bc097000502be05780028047008c001411580ea06a2088c1210005042e03a817e81b7036c001401b80ea006a078c07501e1007603a801d000501160228002821313cc0014105800601d4142407f80fe000a07fc3cf000503f603a898081f706d400140f983a6000a036c06d000501a6034800281d7219c001406780ce000a04fc09f00050196032800281cf110c00140d99956000a069c6c7000503163998002817b1fe400140bb999e000a030c061000502d698a8002816701d491940ada2d6000a051c6310005026e175800281330b9c00140958d22000a049c4d3000501c6362800280bf1afc001405d8d72000a02cc4d70005015e2718002803f18cc00140178d96000a008c6e9021a0312005c00309b602a2001c087012a169c001800b0319000e001838502d9000e001801110b64c449dc80a8802314d4008841f022d004603a801f0196004400188690e6a58441e288a700ae0fec9ad828900ba042c27a8017061a01649f8401f812a01d40518011000613649dc882b0fd61d44038818d010e0044001816d2cd60eacb5588692c22229c440805f003d01c6b28801180e2000c0b780928007021c00880031201018e451806303e600962bc802480c7228c0ea4047817e011a008c087002202640c68095013604e4031813502da0e1414d409b822e018e0088139012a02640c6810f2cee016e9c9811c802301d40518063012a169c10a805b0976207c401801108c64ce4074868f0b9a045a008c0950b4e018c10a8117043604040084063812a169c10a8099031a018c0bb805b0e1602a426883e480c701d402d80950b4e08549ba80e90202028c25d881f1006118c10d405b80b6025404c818d0a6a018c05495e90232524c08e406380b602542d3821500060f0403a8259097e028a02dc0950b4e085404d821b012a169c10a8099031a05dc0eb810105ea00440c0806300b639ec08b832909f60a6c00c840d18ae2382054c0750145026e9ba81010435026604a85a700150256038820280b30164056408f80d6099a045c2a302510136358804c81031ac404d40218d620082013c6b104f9008e35880228017002c013401d8d620072008c011004d01fe358814a80e30554013406d8d62367a034c6b10d5d019e358929080cb1ac41784063a82a009a030c6b12c45017e369802680bb1a7c013405b8d3a009a02cc2dd004d0136a80827c808f003c0b640458406132c10d403b860a001c1674035814a02fc08d40298546046a012c42901fe12d200fd13f22d2097c8f14007800e1ed200ac07512a5001e0038952801f085401f40038006009a003c04d0c0a081c112800f000e022c00a82c50572007c2b6856f01ce1644ab6833b062a04f40b59513068e01a401280b500ba0164036852c804b220c0e18195069206b4141401f802a0ae40039513001e0d1c103939b004a007c92581c902dd007e00a816b001d00560038225009a544c1038347005225a40cb86050116003c0b68015004e0ba401d80350516011400f804706a6063421891b0808b05b401382e9044a016416a93708077544c012804d0c0a) (ReplayFast.packedGroup 5 0x24c00781410286168424e804f0972143c291852100d6004c8f080a9003e024c7d5905d0362014416382b9000e0284253400f8152005c019800e802f0004016810e801f02a4007814500020e4c1c7806300620222007c0a9001a05b416c813f01aa003c3e880150b02005c07c801d0d1e14ecb09401785b20bd40088181014a1a3c00b401d815200040668581003e03e425d868f104612e44bc87f708324f2c1e58830802b000400a8392801f05b40008039002a0e4c0158a210b1e067c088800e802b003406a80cf005a066c1c78969004a0342007c0a90126007c00a4001815205b40078093003e00048f1401580f23eaa000c00f0002004e2fa8026800302a400780050002024c09d90f6801f0014000816d05ea003c0798115021a004402a8843035e00540f1401185ea03cc08a8727022615b403d8010801f00dc17a81e1031a004c0ad800f0229004e00e90f6801f0bd40008005028604ec03280208003001400080130052003c2c7804d033e04cc01ac04300cd003e009802905ea05b4000800503c2003c0528035007e04542fb81330043027c0c040138152021c0b68099000a000400680d503c22884007805d0aa20bd405f811502160434381818b0025002e02591aa800302a400281e10016000402b816d00fe017c17a80470082056c09585c100420164101405f8152017604991aa80af02a401780470126500c0b640018b1e00041214021a23e3e6412e9152800302a404990f7000a012400582d7028e0a3c0008087144206340f08119070e015c01084df022e10dc07540578152024c8f140538eea02a2005c015015200140f0800b00ad01060298102801700140208a21001600a60b6811100b9002e17a8029001604dc0348180808300140f0821500820bd401a4041a21201040b6805d8152021c0498099003e4692020c0050bf2010409b80278086009a020c0a90126078410a800500e605b4088807f0322010202bc10321ee024c029c047054624da027c51510e5012e1e991cc808304ec09b91b902b2465201ec0ff015100e6054803380b243da018c09321ed005e05480590b02063448f8825022a212c3148016805b040401685790eba0102016c10101ae0102005c2f501150016001808680030014000827102d900064d18001227d001600689a3057a449c00682c3000a0af4000900a800b00344d182bd000218a4018800b01823e6401685fd09d209dc00287ab0f5a1f743b6807d00ea0e9c0258056805b17ac843814e8017003415e801b0002002c04e919d005a00e43d587dd074d00b64d1800d057a0ce40169051210200f41dd402d865a054c840400b801a)) (q (ReplayFast.packedGroup 4 0x5b403080a3239d001e9c183ab001205b403f80130406001c013400d834e002608c8009021e001409c819527d64e1c0808023015a4402004c0090002080c022800d031a05b4051801102410036006803d103e078408b813500461d22006c05b27060eac01e882b0fd600740b64009801a152c0008008801b006c00c40098032003407080ed002a025c402818d0dea48ac012800880370034002858f000216d45108049031a038404b80ec803300142c7819f00920462006c037000a163c05880dd149e05440a3811f0d1e1994153818d0016006c069800910921c0c0068018804f0bfc043402592c202a2010c12f010d007e07780a8803b0364043401b817a02a200bd58b010d005605a80a880270e0c0434011870a021a007c099010d002e04980a8800f016405440038762021a000c087000602a40008093000e002c043400d810e0dec0624001801e001c089856d0002029c006814900720052006c00f02260b7c006800700220b2c23680fd048a05b2008c087005e006c0b6809900a50006000810e801f0004080810e800f001c080813b002e000408290f6800f00340b6800f0286001c00880350075001e054800f0282050c006816d00021274049801f000e004c2fa8080802740a47d5905d00a2030c04e80f4800f02a4006816d003e) (q (ReplayFast.packedGroup 2 0x39c11b80032b29003604680068017001c04680e50016045c0048007001a02ac52786650176032c34780b6800b001c0028084801b163c003c16d00120034003800f0026080c08b80090a6e008408e400d801a4dd41018007000a04040118010801b00340634011a6ea086c074801e800f0024003818d0156) (ReplayFast.packedGroup 0 0x1c97580010546001a000c001000a0024005800d01ca1c2c00b88510ffe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33611 : (runProg 6 (evenMask 217) (s33611,get4 s33611 0) p33611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h93 h104 h122 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33611 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z6966,(R u1 Z4 1)⟩,⟨Z810,(R Z4786 u84 84),Z810,Z810⟩,⟨Z1769,Z5246,Z1769,Z1769⟩,⟨(R u122 (R u113 Z2556 113) 122),Z5974,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z172,(R (R Z3994 u23 23) u87 87),(R Z7232 u104 104),Z172⟩,⟨Z1042,(R Z4920 u78 78),Z1042,Z1042⟩,⟨Z1969,(R Z5393 u84 84),Z1969,Z1969⟩,⟨(R u126 Z2774 126),Z6202,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z335,(R (R (R Z4259 u23 23) u84 84) u87 87),(R (R (R Z7396 u16 16) u64 64) u128 128),Z335⟩,⟨(R (R Z1248 u84 84) u87 87),Z5047,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u43 Z2221 43),(R (R Z5545 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u122 Z2990 122) 126),Z6478,(R u126 (R u122 Z2990 122) 126),(R u126 (R u122 Z2990 122) 126)⟩⟩,⟨⟨(R Z511 u78 78),Z4500,Z7613,(R Z511 u78 78)⟩,⟨Z1429,(R Z5137 u78 78),Z1429,Z1429⟩,⟨(R u45 Z2331 45),Z5671,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3412,(R Z6796 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z7015 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4812,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),Z5298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4082,(R (R Z7286 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u30 Z1104 30),(R Z4951 u84 84),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2012,(R (R Z5426 u23 23) u87 87),Z2012,Z2012⟩,⟨Z2827,(R Z6284 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z365,(R Z4296 u84 84),Z7429,Z365⟩,⟨(R u93 Z1299 93),(R Z5070 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2238 107),(R (R Z5567 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),(R Z6560 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4588,Z7669,(R u107 Z557 107)⟩,⟨(R u30 Z1533 30),(R Z5167 u78 78),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5762,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3465,(R Z6843 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R (R Z7062 u16 16) u104 104),(R u65 Z65 65)⟩,⟨(R Z932 u84 84),Z4846,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1858,(R (R (R Z5334 u23 23) u84 84) u87 87),Z1858,Z1858⟩,⟨Z2666,(R Z6078 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z267,(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R (R Z7319 u16 16) u64 64) u128 128),Z267⟩,⟨Z1128,(R (R Z4973 u23 23) u87 87),Z1128,Z1128⟩,⟨Z2052,Z5477,Z2052,Z2052⟩,⟨Z2853,Z6334,Z2853,Z2853⟩⟩,⟨⟨Z393,(R (R Z4374 u23 23) u87 87),Z7479,Z393⟩,⟨(R u122 Z1353 122),(R Z5093 u78 78),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u107 Z2270 107),Z5590,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R Z6688 u64 64) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z613,Z4696,(R Z7744 u92 92),Z613⟩,⟨(R u93 Z1610 93),(R Z5196 u84 84),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2495 49),Z5787,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3524,(R Z6895 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,Z7167,(R u65 Z118 65)⟩,⟨Z994,Z4898,Z994,Z994⟩,⟨Z1890,(R Z5357 u84 84),Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z6130 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z296,(R Z4188 u78 78),(R (R Z7354 u16 16) u92 92),Z296⟩,⟨Z1216,Z4999,Z1216,Z1216⟩,⟨Z2068,(R (R Z5516 u23 23) u87 87),Z2068,Z2068⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z6400 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z475,(R (R Z4420 u23 23) u87 87),(R (R (R Z7530 u64 64) u92 92) u128 128),Z475⟩,⟨(R Z1411 u92 92),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2308 45),Z5619,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3326,(R (R Z6763 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z724,(R Z4756 u78 78),(R Z7834 u104 104),Z724⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5223 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2519 113),Z5831,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,(R Z6928 u16 16),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z6975,(R u1 Z18 1)⟩,⟨Z820,(R Z4792 u84 84),Z820,Z820⟩,⟨Z1774,Z5255,Z1774,Z1774⟩,⟨(R u49 Z2576 49),Z5984,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z180,Z4010,(R (R Z7247 u64 64) u128 128),Z180⟩,⟨(R u93 Z1076 93),Z4927,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1986,(R Z5404 u84 84),Z1986,Z1986⟩,⟨(R u126 Z2778 126),Z6216,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z348,(R Z4263 u84 84),(R Z7405 u104 104),Z348⟩,⟨(R (R Z1252 u84 84) u87 87),Z5053,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u43 Z2225 43),(R (R Z5550 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2999,(R (R Z6492 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z525 43),Z4556,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u43 Z525 43)⟩,⟨Z1433,(R Z5151 u78 78),Z1433,Z1433⟩,⟨(R u45 Z2338 45),Z5693,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3433,(R (R Z6805 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R Z7022 u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4817 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),Z5304,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z6036,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z4100,(R Z7294 u16 16),(R u65 Z227 65)⟩,⟨Z1108,Z4957,Z1108,Z1108⟩,⟨Z2020,Z5431,Z2020,Z2020⟩,⟨(R Z2836 u87 87),Z6296,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4304 u84 84),(R Z7434 u92 92),(R Z375 u16 16)⟩,⟨Z1309,(R (R Z5076 u78 78) u84 84),Z1309,Z1309⟩,⟨Z2242,(R (R Z5572 u23 23) u87 87),Z2242,Z2242⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z6626 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z579,Z4604,(R Z7675 u104 104),Z579⟩,⟨(R (R u30 (R Z1544 u29 29) 30) u62 62),(R Z5172 u78 78),(R (R u30 (R Z1544 u29 29) 30) u62 62),(R (R u30 (R Z1544 u29 29) 30) u62 62)⟩,⟨(R Z2456 u64 64),Z5768,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3491,Z6865,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R (R (R Z7067 u16 16) u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R Z958 u23 23),Z4863,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1863,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1863,Z1863⟩,⟨(R Z2677 u84 84),Z6090,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z271,(R Z4150 u78 78),(R Z7327 u16 16),Z271⟩,⟨Z1137,(R (R Z4978 u23 23) u87 87),Z1137,Z1137⟩,⟨Z2056,Z5496,Z2056,Z2056⟩,⟨(R Z2862 u64 64),(R (R Z6348 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4382 u23 23) u87 87),(R (R Z7485 u64 64) u128 128),(R Z403 u104 104)⟩,⟨Z1362,(R Z5099 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2274 107),Z5594,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3235 u64 64),(R (R Z6708 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4733 u78 78),(R (R Z7754 u92 92) u104 104),(R Z617 u92 92)⟩,⟨(R Z1623 u87 87),(R Z5205 u84 84),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2507 113),Z5797,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3548,Z6903,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R Z7176 u16 16),(R u65 Z128 65)⟩,⟨Z998,(R (R Z4905 u78 78) u84 84),Z998,Z998⟩,⟨(R u109 Z1925 109),(R Z5362 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2756 u62 62),Z6152,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z300,(R (R Z4200 u23 23) u87 87),(R Z7372 u16 16),Z300⟩,⟨Z1220,Z5016,Z1220,Z1220⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5522 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u122 Z2973 122) 126),(R Z6428 u104 104),(R u126 (R u122 Z2973 122) 126),(R u126 (R u122 Z2973 122) 126)⟩⟩,⟨⟨Z483,Z4430,(R (R (R Z7556 u64 64) u104 104) u128 128),Z483⟩,⟨Z1417,(R Z5119 u78 78),Z1417,Z1417⟩,⟨(R u109 Z2313 109),Z5640,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z6769 u16 16) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z749 u16 16),(R Z4761 u78 78),(R (R (R Z7841 u64 64) u104 104) u128 128),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5228 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),Z5854,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,Z6934,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z6979,(R u65 Z22 65)⟩,⟨(R Z824 u78 78),(R Z4796 u84 84),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1779,Z5271,Z1779,Z1779⟩,⟨(R u49 Z2588 49),Z6000,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z189,Z4032,(R Z7253 u92 92),Z189⟩,⟨Z1095,Z4934,Z1095,Z1095⟩,⟨(R Z1990 u104 104),(R Z5411 u84 84),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2795,(R (R Z6232 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z352 u87 87),(R Z4276 u84 84),(R (R Z7410 u64 64) u128 128),(R Z352 u87 87)⟩,⟨(R Z1279 u29 29),(R Z5060 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2229 107),(R (R Z5556 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),(R (R Z6530 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z532 43),Z4566,(R (R Z7631 u64 64) u128 128),(R u43 Z532 43)⟩,⟨(R u93 Z1506 93),(R Z5157 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2360 109),Z5706,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3451,Z6813,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,Z7027,(R u1 Z41 1)⟩,⟨Z904,(R (R Z4822 u23 23) u87 87),Z904,Z904⟩,⟨Z1838,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1838,Z1838⟩,⟨Z2646,Z6044,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z237 65),Z4108,(R (R Z7301 u16 16) u104 104),(R u65 Z237 65)⟩,⟨(R u30 Z1112 30),Z4963,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2038,Z5438,Z2038,Z2038⟩,⟨Z2840,(R Z6309 u92 92),Z2840,Z2840⟩⟩,⟨⟨Z380,Z4318,(R Z7448 u92 92),Z380⟩,⟨Z1315,(R (R Z5082 u78 78) u84 84),Z1315,Z1315⟩,⟨(R u43 Z2246 43),(R (R Z5577 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3077 u64 64),(R Z6656 u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4628,(R (R Z7681 u64 64) u128 128),(R Z590 u16 16)⟩,⟨Z1582,(R Z5178 u78 78),Z1582,Z1582⟩,⟨(R (R Z2460 u16 16) u64 64),Z5774,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3498,Z6875,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R Z7112 u104 104),(R u1 Z89 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z4872,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1878,(R Z5344 u84 84),Z1878,Z1878⟩,⟨(R u49 Z2682 49),Z6102,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,(R Z4161 u78 78),(R (R Z7333 u16 16) u92 92),Z277⟩,⟨Z1144,Z4985,Z1144,Z1144⟩,⟨Z2060,Z5503,Z2060,Z2060⟩,⟨Z2870,(R Z6364 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4392 u23 23) u87 87),(R Z7502 u92 92),(R u1 Z414 1)⟩,⟨Z1384,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1384,Z1384⟩,⟨(R u107 Z2278 107),Z5609,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6719,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u45 Z633 45),Z4745,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u45 Z633 45)⟩,⟨Z1630,Z5210,Z1630,Z1630⟩,⟨(R u113 Z2511 113),Z5804,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3560,(R Z6917 u16 16),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z156,(R Z3910 u84 84),(R (R (R Z7187 u16 16) u64 64) u128 128),Z156⟩,⟨Z1002,(R Z4909 u78 78),Z1002,Z1002⟩,⟨Z1943,(R Z5376 u84 84),Z1943,Z1943⟩,⟨Z2763,(R Z6172 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z318,Z4220,(R (R (R Z7382 u16 16) u64 64) u128 128),Z318⟩,⟨(R Z1224 u23 23),Z5025,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R Z2176 u58 58),(R (R Z5526 u23 23) u87 87),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u122 Z2982 122),(R (R Z6448 u64 64) u128 128),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z499,Z4452,(R Z7572 u104 104),Z499⟩,⟨Z1421,(R Z5126 u78 78),Z1421,Z1421⟩,⟨(R u109 Z2319 109),Z5647,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,Z6780,Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4767 u78 78),Z758,Z758⟩,⟨Z1731,(R (R Z5232 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z5865,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3637,Z6942,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R Z6994 u92 92),(R u65 Z26 65)⟩,⟨Z828,Z4804,Z828,Z828⟩,⟨Z1784,Z5282,Z1784,Z1784⟩,⟨(R u113 Z2604 113),Z6012,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4052 u78 78),(R Z7272 u104 104),(R Z193 u84 84)⟩,⟨(R u30 Z1100 30),(R Z4942 u84 84),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1994,(R (R Z5419 u23 23) u87 87),Z1994,Z1994⟩,⟨Z2816,(R Z6248 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z357,(R Z4284 u84 84),Z7419,Z357⟩,⟨(R u93 Z1286 93),(R Z5066 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2234 107),(R (R Z5562 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3035 107),(R Z6550 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4574,(R Z7648 u92 92),(R u107 Z548 107)⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),(R Z5162 u78 78),(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5756,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3460,(R Z6823 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z7035 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z926,Z4828,Z926,Z926⟩,⟨Z1849,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1849,Z1849⟩,⟨Z2651,(R Z6064 u92 92),Z2651,Z2651⟩⟩,⟨⟨Z261,(R Z4124 u78 78),(R (R (R Z7306 u16 16) u64 64) u128 128),Z261⟩,⟨Z1122,(R (R Z4969 u23 23) u87 87),Z1122,Z1122⟩,⟨(R Z2047 u104 104),Z5446,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2846,Z6320,Z2846,Z2846⟩⟩,⟨⟨Z385,Z4368,(R Z7474 u104 104),Z385⟩,⟨(R u30 Z1324 30),(R (R Z5087 u78 78) u84 84),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2250 43),(R (R Z5583 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z6670 u64 64) u104 104) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z602,Z4676,(R (R Z7691 u92 92) u104 104),Z602⟩,⟨(R u93 Z1602 93),(R Z5183 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2485 u104 104) u128 128),Z5779,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3517,(R (R Z6882 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3862,(R Z7152 u104 104),(R u1 Z101 1)⟩,⟨Z990,Z4886,Z990,Z990⟩,⟨(R Z1886 u104 104),(R Z5349 u84 84),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2713 113),Z6114,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,(R Z4172 u78 78),(R Z7340 u16 16),Z289⟩,⟨Z1201,Z4992,Z1201,Z1201⟩,⟨Z2064,(R (R Z5512 u23 23) u87 87),Z2064,Z2064⟩,⟨(R Z2888 u128 128),Z6384,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z459,(R (R Z4404 u23 23) u87 87),(R (R Z7511 u64 64) u128 128),Z459⟩,⟨(R Z1407 u92 92),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2300 45),Z5613,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3321,(R Z6732 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4751 u78 78),(R (R Z7826 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1672 u92 92) u94 94),Z5218,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2515 113),Z5819,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3599,(R (R Z6922 u16 16) u92 92),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z161,(R Z3980 u78 78),(R Z7205 u92 92),Z161⟩,⟨Z1006,(R Z4914 u78 78),Z1006,Z1006⟩,⟨Z1962,(R Z5381 u84 84),Z1962,Z1962⟩,⟨Z2770,Z6186,Z2770,Z2770⟩⟩,⟨⟨Z328,Z4250,(R Z7388 u16 16),Z328⟩,⟨Z1241,Z5042,Z1241,Z1241⟩,⟨Z2203,(R (R Z5531 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u122 Z2986 122),(R Z6456 u92 92),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R Z506 u78 78),Z4476,(R (R Z7587 u64 64) u128 128),(R Z506 u78 78)⟩,⟨Z1425,(R Z5131 u78 78),Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z5666,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3392,Z6789,Z3392,Z3392⟩⟩,⟨⟨Z775,Z4779,Z775,Z775⟩,⟨Z1748,Z5239,Z1748,Z1748⟩,⟨(R u113 Z2552 113),Z5962,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3656,Z6955,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z6967,(R u1 Z5 1)⟩,⟨Z811,(R Z4787 u84 84),Z811,Z811⟩,⟨Z1770,Z5250,Z1770,Z1770⟩,⟨(R u122 (R u113 Z2557 113) 122),Z5976,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z174,(R (R Z3996 u23 23) u87 87),(R (R Z7237 u64 64) u128 128),Z174⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z4921 u84 84),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1975,(R Z5394 u84 84),Z1975,Z1975⟩,⟨(R u126 Z2775 126),Z6204,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z341,(R (R (R Z4260 u23 23) u84 84) u87 87),Z7398,Z341⟩,⟨(R (R Z1249 u84 84) u87 87),Z5048,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u43 Z2222 43),(R (R Z5546 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u122 Z2991 122) 126),Z6480,(R u126 (R u122 Z2991 122) 126),(R u126 (R u122 Z2991 122) 126)⟩⟩,⟨⟨Z512,Z4504,(R (R Z7617 u64 64) u128 128),Z512⟩,⟨Z1430,(R Z5148 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2333 45),Z5674,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,Z6801,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7016 u104 104),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4813 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z5299,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4084,Z7287,(R u65 Z221 65)⟩,⟨Z1105,(R (R Z4952 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2015,(R (R Z5427 u23 23) u87 87),Z2015,Z2015⟩,⟨Z2830,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z366,(R Z4297 u84 84),Z7430,Z366⟩,⟨Z1304,(R Z5072 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2239 107),(R (R Z5568 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4592,(R (R Z7672 u64 64) u128 128),(R u107 Z558 107)⟩,⟨(R u30 Z1536 30),(R Z5168 u78 78),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5763,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3467,(R Z6844 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R Z7063 u16 16),(R u65 Z66 65)⟩,⟨(R Z933 u84 84),Z4859,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1859,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1859,Z1859⟩,⟨Z2671,Z6084,Z2671,Z2671⟩⟩,⟨⟨Z268,(R Z4140 u78 78),(R Z7320 u16 16),Z268⟩,⟨Z1131,(R (R Z4974 u23 23) u87 87),Z1131,Z1131⟩,⟨Z2053,Z5478,Z2053,Z2053⟩,⟨Z2856,Z6336,Z2856,Z2856⟩⟩,⟨⟨Z396,(R (R Z4375 u23 23) u87 87),Z7480,Z396⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5094 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2271 107),Z5591,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3211,Z6692,Z3211,Z3211⟩⟩,⟨⟨(R Z614 u92 92),Z4708,(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z614 u92 92)⟩,⟨(R u93 Z1611 93),(R Z5199 u84 84),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2499 49),Z5789,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3545,(R (R Z6900 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R (R Z7171 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z995,Z4900,Z995,Z995⟩,⟨(R u45 Z1892 45),(R Z5358 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2731 u125 125),(R Z6132 u92 92),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4192 u84 84),(R (R Z7357 u16 16) u92 92),(R Z297 u78 78)⟩,⟨Z1217,Z5001,Z1217,Z1217⟩,⟨Z2069,(R (R Z5517 u23 23) u87 87),Z2069,Z2069⟩,⟨Z2893,Z6404,Z2893,Z2893⟩⟩,⟨⟨Z477,Z4421,Z7547,Z477⟩,⟨Z1414,(R Z5115 u78 78),Z1414,Z1414⟩,⟨(R u45 Z2309 45),Z5621,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3327,(R Z6764 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z746 u16 16),(R Z4758 u78 78),(R (R (R Z7836 u64 64) u104 104) u128 128),(R Z746 u16 16)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z5225 u23 23) u87 87),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2521 113),Z5832,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R (R (R Z6931 u16 16) u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R Z6976 u104 104),(R u65 Z19 65)⟩,⟨Z821,(R Z4793 u84 84),Z821,Z821⟩,⟨Z1775,Z5257,Z1775,Z1775⟩,⟨(R u49 Z2578 49),Z5988,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z4012,(R Z7250 u92 92),Z182⟩,⟨(R u93 Z1077 93),Z4928,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,(R Z5405 u84 84),Z1987,Z1987⟩,⟨(R u126 Z2780 126),Z6218,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4264 u84 84),Z7406,(R Z349 u87 87)⟩,⟨Z1254,Z5055,Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R (R Z5551 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),(R Z6494 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z528 43),Z4558,Z7623,(R u43 Z528 43)⟩,⟨Z1434,(R Z5152 u78 78),Z1434,Z1434⟩,⟨(R u109 Z2356 109),Z5695,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,Z6806,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R Z7023 u104 104),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4818 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),Z5307,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2636,(R Z6038 u16 16),Z2636,Z2636⟩⟩,⟨⟨(R u65 Z231 65),Z4104,(R Z7295 u16 16),(R u65 Z231 65)⟩,⟨(R u30 Z1109 30),Z4958,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2021,Z5434,Z2021,Z2021⟩,⟨(R Z2837 u87 87),Z6300,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4312 u84 84),(R Z7438 u104 104),(R Z377 u16 16)⟩,⟨Z1310,(R (R Z5078 u78 78) u84 84),Z1310,Z1310⟩,⟨(R u43 Z2243 43),(R (R Z5573 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z6628 u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4608,(R (R (R Z7677 u64 64) u104 104) u128 128),(R Z586 u16 16)⟩,⟨Z1572,(R Z5173 u78 78),Z1572,Z1572⟩,⟨(R Z2457 u16 16),Z5769,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3493,(R Z6869 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,Z7069,(R u65 Z70 65)⟩,⟨(R Z959 u23 23),Z4864,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1866,(R Z5340 u84 84),Z1866,Z1866⟩,⟨(R Z2678 u84 84),Z6092,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z272,(R Z4152 u78 78),(R Z7328 u16 16),Z272⟩,⟨Z1140,Z4979,Z1140,Z1140⟩,⟨Z2057,Z5498,Z2057,Z2057⟩,⟨(R Z2865 u64 64),Z6354,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z4383 u23 23) u87 87),(R (R Z7487 u64 64) u128 128),(R Z404 u104 104)⟩,⟨Z1365,(R Z5101 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2275 107),Z5595,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3236 u64 64),Z6713,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z618,Z4734,(R (R Z7755 u92 92) u104 104),Z618⟩,⟨Z1625,(R Z5207 u84 84),Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z5798,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3553,Z6905,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R Z7177 u16 16),(R u65 Z130 65)⟩,⟨Z999,(R Z4906 u78 78),Z999,Z999⟩,⟨(R u109 Z1930 109),(R Z5373 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2757,Z6160,Z2757,Z2757⟩⟩,⟨⟨Z304,Z4204,(R (R (R Z7376 u16 16) u64 64) u128 128),Z304⟩,⟨Z1221,Z5018,Z1221,Z1221⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5523 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u122 Z2976 122),Z6432,(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨Z488,Z4431,Z7557,Z488⟩,⟨Z1418,(R Z5121 u78 78),Z1418,Z1418⟩,⟨(R u109 Z2314 109),Z5642,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R Z6774 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z752,(R Z4763 u78 78),Z7843,Z752⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5229 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z5857,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,(R Z6936 u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R (R Z6981 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z825 u78 78),(R Z4798 u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1780,Z5272,Z1780,Z1780⟩,⟨(R u49 Z2591 49),Z6002,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4036,(R Z7254 u92 92),(R Z190 u84 84)⟩,⟨Z1096,Z4936,Z1096,Z1096⟩,⟨(R Z1991 u104 104),(R Z5412 u84 84),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2801,(R Z6236 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z353,(R Z4280 u84 84),Z7411,Z353⟩,⟨(R Z1280 u29 29),(R Z5061 u78 78),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u107 Z2230 107),(R (R Z5559 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3028 107),(R Z6540 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4568,(R Z7637 u104 104),(R u107 Z542 107)⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R Z5158 u78 78),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5753,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3452,(R (R Z6817 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R (R Z7030 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z905,(R (R Z4823 u23 23) u87 87),Z905,Z905⟩,⟨Z1840,(R Z5324 u84 84),Z1840,Z1840⟩,⟨Z2647,Z6048,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z4112,(R Z7302 u16 16),(R u65 Z239 65)⟩,⟨(R u30 Z1113 30),Z4965,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2043 u104 104),Z5440,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2841,(R Z6310 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z381,Z4320,(R Z7449 u92 92),Z381⟩,⟨(R u30 Z1318 30),(R (R Z5083 u78 78) u84 84),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2247 43),(R (R Z5578 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z6660 u104 104),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4632,Z7682,(R Z591 u16 16)⟩,⟨Z1591,(R Z5179 u78 78),Z1591,Z1591⟩,⟨(R (R Z2482 u104 104) u128 128),Z5775,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3500,(R (R Z6877 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,Z7114,(R u1 Z91 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z4873,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1879,(R Z5346 u84 84),Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z6108 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z283,(R Z4166 u78 78),(R (R Z7337 u16 16) u104 104),Z283⟩,⟨(R Z1145 u94 94),Z4986,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2061,Z5507,Z2061,Z2061⟩,⟨Z2873,Z6372,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4396 u23 23) u87 87),(R Z7506 u104 104),(R u65 Z440 65)⟩,⟨Z1385,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1385,Z1385⟩,⟨Z2294,Z5610,Z2294,Z2294⟩,⟨(R (R Z3261 u125 125) u128 128),Z6724,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4746,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u109 Z657 109)⟩,⟨(R u30 Z1636 30),Z5213,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2512 113),Z5806,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R Z6918 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3918 u23 23) u87 87),(R Z7192 u92 92),Z158⟩,⟨Z1003,(R Z4911 u78 78),Z1003,Z1003⟩,⟨Z1955,(R Z5377 u84 84),Z1955,Z1955⟩,⟨Z2764,Z6174,Z2764,Z2764⟩⟩,⟨⟨(R Z321 u23 23),Z4224,(R (R Z7383 u16 16) u104 104),(R Z321 u23 23)⟩,⟨(R Z1225 u23 23),Z5026,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2177,(R (R Z5527 u23 23) u87 87),Z2177,Z2177⟩,⟨(R u126 (R u122 Z2983 122) 126),Z6450,(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩,⟨⟨Z500,Z4460,Z7573,Z500⟩,⟨Z1422,(R Z5128 u78 78),Z1422,Z1422⟩,⟨(R u109 Z2321 109),Z5663,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,Z6781,Z3378,Z3378⟩⟩,⟨⟨Z772,Z4769,Z772,Z772⟩,⟨Z1742,(R (R Z5234 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2549 113),Z5954,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3651,(R (R Z6945 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R (R Z6995 u92 92) u104 104),(R u65 Z27 65)⟩,⟨(R Z829 u78 78),Z4808,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u43 Z1789 43),Z5284,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),Z6014,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,(R Z4060 u84 84),(R (R Z7277 u64 64) u128 128),Z194⟩,⟨Z1101,(R Z4946 u84 84),Z1101,Z1101⟩,⟨(R Z1995 u104 104),(R (R Z5421 u23 23) u87 87),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2818,(R (R Z6256 u16 16) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z359,(R Z4289 u84 84),(R (R Z7422 u64 64) u128 128),Z359⟩,⟨(R u93 Z1287 93),(R Z5067 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2235 107),(R (R Z5563 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),(R Z6552 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4576,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u107 Z551 107)⟩,⟨(R (R u93 Z1518 93) u125 125),(R Z5164 u78 78),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5757,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3462,Z6824,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,Z7049,(R u65 Z62 65)⟩,⟨Z927,Z4837,Z927,Z927⟩,⟨Z1850,(R (R (R Z5331 u23 23) u84 84) u87 87),Z1850,Z1850⟩,⟨Z2659,Z6072,Z2659,Z2659⟩⟩,⟨⟨Z262,(R (R Z4128 u78 78) u84 84),(R Z7308 u16 16),Z262⟩,⟨Z1124,(R (R Z4970 u23 23) u87 87),Z1124,Z1124⟩,⟨Z2048,Z5449,Z2048,Z2048⟩,⟨Z2847,Z6322,Z2847,Z2847⟩⟩,⟨⟨Z387,(R (R Z4370 u23 23) u87 87),(R Z7475 u104 104),Z387⟩,⟨Z1341,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1341,Z1341⟩,⟨(R u43 Z2251 43),(R (R Z5585 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3117 45),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z606,Z4680,(R (R (R Z7696 u64 64) u92 92) u128 128),Z606⟩,⟨Z1604,(R Z5189 u78 78),Z1604,Z1604⟩,⟨(R u49 Z2490 49),Z5780,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3519,(R Z6885 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,Z7154,(R u65 Z115 65)⟩,⟨Z991,Z4891,Z991,Z991⟩,⟨Z1887,(R Z5351 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z6116,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,(R Z4176 u78 78),(R (R (R Z7342 u16 16) u64 64) u128 128),Z292⟩,⟨Z1213,Z4993,Z1213,Z1213⟩,⟨Z2065,(R (R Z5513 u23 23) u87 87),Z2065,Z2065⟩,⟨(R Z2889 u104 104),Z6386,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z466,(R (R Z4408 u23 23) u87 87),Z7517,Z466⟩,⟨(R Z1408 u92 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2301 45),Z5614,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,Z6736,Z3322,Z3322⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4752 u78 78) u84 84),Z7827,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5219,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2516 113),Z5825,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3601,(R Z6925 u16 16),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z162,(R Z3988 u84 84),Z7210,Z162⟩,⟨Z1007,(R Z4915 u78 78),Z1007,Z1007⟩,⟨Z1964,(R Z5384 u84 84),Z1964,Z1964⟩,⟨(R u126 Z2771 126),Z6188,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z330,Z4252,(R Z7389 u16 16),Z330⟩,⟨Z1242,Z5043,Z1242,Z1242⟩,⟨(R u43 Z2212 43),(R (R Z5542 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u122 Z2987 122),Z6464,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R Z507 u78 78),Z4480,(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z507 u78 78)⟩,⟨Z1426,(R Z5132 u78 78),Z1426,Z1426⟩,⟨(R (R u109 Z2328 109) u125 125),Z5667,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3394,Z6790,Z3394,Z3394⟩⟩,⟨⟨Z776,Z4780,Z776,Z776⟩,⟨Z1749,Z5241,Z1749,Z1749⟩,⟨(R u122 (R u113 Z2553 113) 122),Z5964,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3660,(R (R Z6958 u64 64) u128 128),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R (R Z6970 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z812,(R Z4790 u84 84),Z812,Z812⟩,⟨Z1772,Z5252,Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z5980,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,Z4000,(R Z7238 u92 92),Z176⟩,⟨(R Z1065 u23 23),(R (R Z4923 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1976,(R Z5396 u84 84),Z1976,Z1976⟩,⟨Z2776,Z6208,Z2776,Z2776⟩⟩,⟨⟨Z344,(R Z4261 u84 84),Z7399,Z344⟩,⟨(R (R Z1250 u84 84) u87 87),Z5050,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u43 Z2223 43),(R (R Z5547 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u122 Z2992 122),Z6484,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u43 Z519 43),Z4512,(R Z7618 u104 104),(R u43 Z519 43)⟩,⟨Z1431,(R Z5149 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2334 45),Z5681,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3418,Z6802,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,Z7018,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4814 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),Z5300,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),Z6032,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4088,(R (R Z7291 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u30 Z1106 30),Z4953,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2017,(R (R Z5428 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2834,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z369,(R Z4299 u84 84),Z7431,Z369⟩,⟨Z1307,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1307,Z1307⟩,⟨(R u107 Z2240 107),(R (R Z5569 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3047,(R Z6608 u104 104),Z3047,Z3047⟩⟩,⟨⟨Z559,Z4596,(R Z7673 u104 104),Z559⟩,⟨(R u30 (R Z1540 u29 29) 30),(R Z5169 u78 78),(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5764,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3488,(R (R (R Z6847 u64 64) u92 92) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R Z7064 u16 16),(R u65 Z67 65)⟩,⟨Z934,Z4860,Z934,Z934⟩,⟨Z1861,(R (R (R Z5336 u23 23) u84 84) u87 87),Z1861,Z1861⟩,⟨Z2675,Z6086,Z2675,Z2675⟩⟩,⟨⟨Z269,(R Z4142 u78 78),(R (R Z7322 u16 16) u92 92),Z269⟩,⟨Z1133,(R (R Z4975 u23 23) u87 87),Z1133,Z1133⟩,⟨Z2054,Z5483,Z2054,Z2054⟩,⟨Z2859,Z6340,Z2859,Z2859⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4376 u23 23) u87 87),(R (R Z7482 u64 64) u128 128),(R Z401 u104 104)⟩,⟨Z1360,(R Z5096 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2272 107),Z5592,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3232 u64 64),(R (R Z6700 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4712,(R (R Z7748 u92 92) u104 104),(R Z615 u92 92)⟩,⟨(R u93 Z1614 93),(R Z5202 u84 84),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2505 49),Z5791,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3546,(R Z6901 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7173 u16 16),(R u65 Z126 65)⟩,⟨Z996,Z4902,Z996,Z996⟩,⟨(R u109 Z1918 109),(R Z5359 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,Z6140,Z2734,Z2734⟩⟩,⟨⟨(R Z298 u78 78),Z4194,(R (R Z7359 u16 16) u92 92),(R Z298 u78 78)⟩,⟨Z1218,Z5014,Z1218,Z1218⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5518 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z6412 u92 92),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z478,Z4423,Z7548,Z478⟩,⟨Z1415,(R Z5117 u78 78),Z1415,Z1415⟩,⟨(R u45 Z2310 45),Z5622,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3328,(R Z6766 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),(R Z4759 u78 78),(R Z7837 u104 104),(R Z747 u16 16)⟩,⟨Z1678,(R (R Z5226 u23 23) u87 87),Z1678,Z1678⟩,⟨Z2522,Z5840,Z2522,Z2522⟩,⟨Z3616,Z6932,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,Z6977,(R u65 Z20 65)⟩,⟨Z822,(R Z4794 u84 84),Z822,Z822⟩,⟨Z1776,Z5269,Z1776,Z1776⟩,⟨(R u49 Z2579 49),(R Z5990 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z185,Z4016,(R (R Z7251 u92 92) u104 104),Z185⟩,⟨(R u93 Z1088 93),Z4931,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1988,(R Z5407 u84 84),Z1988,Z1988⟩,⟨Z2783,Z6220,Z2783,Z2783⟩⟩,⟨⟨(R Z350 u87 87),(R Z4268 u84 84),Z7407,(R Z350 u87 87)⟩,⟨(R Z1275 u29 29),(R (R Z5057 u78 78) u84 84),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2227 107),(R (R Z5553 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3009 43),Z6508,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z530 43),Z4560,(R (R Z7626 u64 64) u128 128),(R u43 Z530 43)⟩,⟨(R u93 Z1503 93),(R Z5153 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2357 109),Z5697,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3437,Z6811,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R Z7024 u104 104),(R u1 Z38 1)⟩,⟨Z883,(R (R Z4820 u23 23) u87 87),Z883,Z883⟩,⟨Z1833,Z5309,Z1833,Z1833⟩,⟨Z2642,(R Z6040 u16 16),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z232 65),Z4105,(R Z7296 u16 16),(R u65 Z232 65)⟩,⟨(R u30 Z1110 30),Z4960,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2022,Z5435,Z2022,Z2022⟩,⟨(R Z2838 u87 87),Z6302,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4314 u23 23) u87 87),(R (R Z7443 u64 64) u128 128),(R Z378 u16 16)⟩,⟨(R u30 Z1312 30),(R (R Z5079 u78 78) u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2244 43),(R (R Z5574 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3075 u58 58) u64 64),Z6640,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4620,Z7678,(R Z587 u16 16)⟩,⟨Z1578,(R Z5175 u78 78),Z1578,Z1578⟩,⟨(R (R Z2458 u16 16) u64 64),Z5770,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3495,(R (R (R Z6873 u64 64) u104 104) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7078,(R u65 Z71 65)⟩,⟨Z960,Z4865,Z960,Z960⟩,⟨Z1873,(R Z5342 u84 84),Z1873,Z1873⟩,⟨(R Z2679 u84 84),(R (R Z6098 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z273,(R Z4156 u78 78),(R (R (R Z7331 u16 16) u64 64) u128 128),Z273⟩,⟨(R Z1142 u94 94),Z4981,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2058,Z5500,Z2058,Z2058⟩,⟨(R Z2866 u64 64),Z6356,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4384 u23 23) u87 87),Z7489,(R Z405 u104 104)⟩,⟨Z1366,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1366,Z1366⟩,⟨(R u107 Z2276 107),Z5597,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3237,Z6716,Z3237,Z3237⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4737 u23 23) u87 87),(R (R (R (R Z7758 u64 64) u92 92) u104 104) u128 128),(R u45 Z622 45)⟩,⟨(R u30 Z1626 30),(R (R Z5208 u23 23) u87 87),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2509 113),Z5802,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3557,Z6912,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z139,Z3885,(R (R Z7178 u16 16) u92 92),Z139⟩,⟨Z1000,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1000,Z1000⟩,⟨(R u109 Z1931 109),(R Z5374 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2759 u62 62),(R (R Z6166 u64 64) u128 128),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z309,Z4214,(R (R Z7377 u16 16) u104 104),Z309⟩,⟨(R Z1222 u23 23),Z5020,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5524 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 (R u122 Z2978 122) 126),Z6440,(R u126 (R u122 Z2978 122) 126),(R u126 (R u122 Z2978 122) 126)⟩⟩,⟨⟨Z489,Z4432,Z7558,Z489⟩,⟨Z1419,(R Z5123 u78 78),Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z5643,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R (R Z6778 u16 16) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z753,(R Z4764 u78 78),(R (R Z7847 u64 64) u128 128),Z753⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5230 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z5859,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R Z6940 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,Z6987,(R u65 Z24 65)⟩,⟨(R Z826 u78 78),(R (R Z4799 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1781,Z5279,Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R Z6008 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4048,(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z191 u84 84)⟩,⟨(R u30 Z1097 30),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R Z1992 u104 104),(R Z5414 u84 84),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2804,(R Z6240 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z354,(R Z4281 u84 84),(R Z7417 u104 104),Z354⟩,⟨(R u93 Z1281 93),(R Z5064 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2232 107),(R (R Z5560 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3031 107),(R Z6542 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4570,(R (R Z7646 u92 92) u104 104),(R u107 Z545 107)⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),(R Z5159 u78 78),(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5754,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3454,(R Z6819 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z7031,(R u1 Z43 1)⟩,⟨Z906,(R (R Z4825 u23 23) u87 87),Z906,Z906⟩,⟨Z1844,(R (R (R Z5327 u23 23) u84 84) u87 87),Z1844,Z1844⟩,⟨Z2648,Z6054,Z2648,Z2648⟩⟩,⟨⟨Z244,Z4120,(R Z7303 u16 16),Z244⟩,⟨Z1114,(R (R Z4966 u23 23) u87 87),Z1114,Z1114⟩,⟨(R Z2044 u104 104),Z5442,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2843,(R Z6312 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z382,Z4334,(R (R (R Z7452 u64 64) u92 92) u128 128),Z382⟩,⟨(R u30 Z1319 30),(R (R Z5084 u78 78) u84 84),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2248 43),(R (R Z5580 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u122 Z3080 122),(R Z6662 u104 104),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z593,Z4636,(R (R Z7684 u64 64) u128 128),Z593⟩,⟨(R u93 Z1599 93),(R Z5180 u78 78),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R Z2483 u104 104),Z5776,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3501,Z6878,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R (R Z7131 u92 92) u104 104),(R u1 Z92 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z4878,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1884 u104 104),(R Z5347 u84 84),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u49 Z2694 49),Z6110,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z285,(R Z4168 u78 78),(R Z7338 u16 16),Z285⟩,⟨(R Z1146 u94 94),Z4988,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2062,(R (R Z5509 u23 23) u87 87),Z2062,Z2062⟩,⟨Z2879,(R Z6380 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4400 u23 23) u87 87),Z7507,(R u65 Z446 65)⟩,⟨Z1397,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1397,Z1397⟩,⟨(R u45 Z2298 45),Z5611,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3262 u128 128),Z6727,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4747,(R (R Z7814 u64 64) u128 128),(R u109 Z659 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5214,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z5807,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,(R Z6919 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3976,(R Z7196 u104 104),Z159⟩,⟨Z1004,(R Z4912 u78 78),Z1004,Z1004⟩,⟨Z1956,(R Z5378 u84 84),Z1956,Z1956⟩,⟨(R u126 Z2768 126),Z6178,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z322,Z4232,(R (R Z7384 u16 16) u104 104),Z322⟩,⟨(R Z1226 u23 23),Z5028,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R Z2178 u58 58),(R (R Z5528 u23 23) u87 87),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u126 (R u122 Z2984 122) 126),Z6452,(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩,⟨⟨Z501,Z4468,Z7574,Z501⟩,⟨Z1423,(R Z5129 u78 78),Z1423,Z1423⟩,⟨(R u109 Z2322 109),Z5664,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R Z6783 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z773,(R (R Z4770 u23 23) u87 87),Z773,Z773⟩,⟨Z1743,Z5237,Z1743,Z1743⟩,⟨(R u122 (R u113 Z2550 113) 122),Z5956,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3653,Z6947,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R Z6997 u92 92),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4809,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1802 43),Z5286,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2612 113),Z6016,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4068 u23 23) u87 87),(R Z7278 u104 104),(R u1 Z195 1)⟩,⟨Z1102,(R Z4947 u84 84),Z1102,Z1102⟩,⟨Z1996,(R (R Z5424 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2819,(R Z6264 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z360,(R Z4291 u84 84),(R Z7424 u92 92),Z360⟩,⟨(R u93 Z1292 93),(R Z5068 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2236 107),(R (R Z5565 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3041 107),(R Z6554 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4578,(R Z7667 u104 104),(R u107 Z554 107)⟩,⟨(R u30 Z1530 30),(R Z5165 u78 78),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5758,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3463,Z6826,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R Z7053 u16 16),(R u65 Z63 65)⟩,⟨(R Z930 u84 84),Z4839,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1853,(R (R (R Z5332 u23 23) u84 84) u87 87),Z1853,Z1853⟩,⟨Z2660,Z6074,Z2660,Z2660⟩⟩,⟨⟨Z263,(R Z4132 u78 78),(R (R Z7310 u16 16) u92 92),Z263⟩,⟨Z1125,(R (R Z4971 u23 23) u87 87),Z1125,Z1125⟩,⟨Z2050,Z5451,Z2050,Z2050⟩,⟨Z2850,Z6330,Z2850,Z2850⟩⟩,⟨⟨Z390,(R (R Z4372 u23 23) u87 87),(R Z7476 u104 104),Z390⟩,⟨(R u122 Z1342 122),(R Z5089 u78 78),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u43 Z2252 43),Z5588,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3119 45),Z6676,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z609,Z4684,(R (R Z7742 u92 92) u104 104),Z609⟩,⟨Z1605,(R Z5191 u78 78),Z1605,Z1605⟩,⟨(R u49 Z2491 49),Z5782,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3521,Z6889,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R Z7158 u104 104),(R u65 Z116 65)⟩,⟨Z992,Z4895,Z992,Z992⟩,⟨(R Z1888 u104 104),(R Z5353 u84 84),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2719 113),Z6120,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4178 u78 78),(R (R Z7343 u16 16) u92 92),(R Z294 u78 78)⟩,⟨Z1214,Z4994,Z1214,Z1214⟩,⟨Z2066,(R (R Z5514 u23 23) u87 87),Z2066,Z2066⟩,⟨(R (R Z2890 u104 104) u128 128),Z6392,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z471,(R (R Z4410 u23 23) u87 87),(R Z7526 u92 92),Z471⟩,⟨(R Z1409 u92 92),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2306 45),Z5616,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3324,Z6744,Z3324,Z3324⟩⟩,⟨⟨(R u30 Z688 30),(R (R (R Z4754 u23 23) u78 78) u87 87),(R (R Z7829 u64 64) u128 128),(R u30 Z688 30)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5221,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2517 113),Z5828,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3602,(R (R Z6926 u16 16) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z164,Z3990,(R (R Z7214 u64 64) u128 128),Z164⟩,⟨Z1008,(R Z4917 u78 78),Z1008,Z1008⟩,⟨Z1965,(R Z5385 u84 84),Z1965,Z1965⟩,⟨Z2772,(R Z6194 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z331,(R (R (R Z4257 u23 23) u84 84) u87 87),(R (R (R Z7391 u16 16) u64 64) u128 128),Z331⟩,⟨Z1243,Z5044,Z1243,Z1243⟩,⟨(R u43 Z2213 43),(R (R Z5543 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u122 Z2988 122),Z6466,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z508 u78 78),Z4484,(R (R Z7611 u64 64) u128 128),(R Z508 u78 78)⟩,⟨Z1427,(R Z5133 u78 78),Z1427,Z1427⟩,⟨Z2329,Z5668,Z2329,Z2329⟩,⟨Z3395,(R (R Z6792 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z808,Z4783,Z808,Z808⟩,⟨Z1754,Z5242,Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z5970,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,Z6959,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R Z6972 u92 92),(R u1 Z12 1)⟩,⟨Z813,(R Z4791 u84 84),Z813,Z813⟩,⟨Z1773,Z5253,Z1773,Z1773⟩,⟨Z2575,Z5982,Z2575,Z2575⟩⟩,⟨⟨Z178,Z4004,(R Z7242 u104 104),Z178⟩,⟨(R Z1067 u29 29),Z4925,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1979,(R Z5403 u84 84),Z1979,Z1979⟩,⟨(R u126 Z2777 126),Z6214,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4262 u84 84),(R Z7401 u92 92),(R Z347 u87 87)⟩,⟨(R Z1251 u87 87),Z5051,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2224 43),(R (R Z5548 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u122 Z2996 122),(R (R Z6490 u64 64) u128 128),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R u43 Z522 43),Z4554,(R Z7619 u104 104),(R u43 Z522 43)⟩,⟨Z1432,(R Z5150 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2336 45),Z5682,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3432,Z6803,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R (R Z7021 u64 64) u128 128),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4816 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),Z5302,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z6034,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z4092,(R Z7293 u16 16),(R u65 Z226 65)⟩,⟨Z1107,Z4954,Z1107,Z1107⟩,⟨Z2018,(R (R Z5430 u23 23) u87 87),Z2018,Z2018⟩,⟨(R Z2835 u87 87),Z6294,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z372,(R Z4300 u84 84),(R (R Z7433 u64 64) u128 128),Z372⟩,⟨(R u30 Z1308 30),(R (R Z5075 u78 78) u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2241 107),(R (R Z5571 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3052,Z6620,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4600,(R Z7674 u104 104),Z565⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u62 62),(R Z5171 u78 78),(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R u30 (R Z1541 u29 29) 30) u62 62)⟩,⟨Z2435,Z5767,Z2435,Z2435⟩,⟨Z3489,Z6864,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R Z7065 u16 16),(R u65 Z68 65)⟩,⟨(R Z957 u23 23),Z4861,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1862,(R (R (R Z5337 u23 23) u84 84) u87 87),Z1862,Z1862⟩,⟨(R Z2676 u84 84),Z6088,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z270,(R Z4144 u78 78),(R (R Z7326 u16 16) u104 104),Z270⟩,⟨Z1134,(R (R Z4976 u23 23) u87 87),Z1134,Z1134⟩,⟨Z2055,Z5494,Z2055,Z2055⟩,⟨(R Z2861 u64 64),(R (R Z6346 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4381 u23 23) u87 87),Z7483,(R Z402 u104 104)⟩,⟨Z1361,(R Z5097 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2273 107),Z5593,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3234 u64 64),(R (R Z6706 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4720,(R Z7750 u92 92),(R Z616 u92 92)⟩,⟨Z1617,(R Z5204 u84 84),Z1617,Z1617⟩,⟨(R u113 Z2506 113),Z5792,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,Z6902,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R Z7174 u16 16),(R u65 Z127 65)⟩,⟨Z997,(R Z4904 u78 78),Z997,Z997⟩,⟨(R u109 Z1924 109),(R Z5360 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2750,(R Z6148 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R Z299 u78 78),Z4196,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z299 u78 78)⟩,⟨Z1219,Z5015,Z1219,Z1219⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5520 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),Z6424,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z480,Z4424,(R Z7552 u104 104),Z480⟩,⟨Z1416,(R Z5118 u78 78),Z1416,Z1416⟩,⟨(R u45 Z2311 45),Z5639,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3339,(R Z6767 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R Z748 u16 16),(R Z4760 u78 78),(R (R (R Z7839 u64 64) u104 104) u128 128),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5227 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),Z5843,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3617,Z6933,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z6978,(R u65 Z21 65)⟩,⟨Z823,(R Z4795 u84 84),Z823,Z823⟩,⟨Z1778,Z5270,Z1778,Z1778⟩,⟨(R u49 Z2587 49),(R Z5992 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4020,(R Z7252 u92 92),(R Z188 u84 84)⟩,⟨(R Z1091 u87 87),Z4933,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1989,(R Z5408 u84 84),Z1989,Z1989⟩,⟨Z2787,(R (R Z6230 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z351 u87 87),(R Z4274 u84 84),Z7408,(R Z351 u87 87)⟩,⟨(R Z1276 u29 29),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2228 107),(R (R Z5554 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3011 43),Z6516,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4562,(R (R Z7629 u64 64) u128 128),(R u43 Z531 43)⟩,⟨(R u93 Z1504 93),(R Z5154 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5701,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3439,(R Z6812 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R (R (R Z7026 u64 64) u104 104) u128 128),(R u1 Z40 1)⟩,⟨Z894,(R (R Z4821 u23 23) u87 87),Z894,Z894⟩,⟨Z1837,Z5311,Z1837,Z1837⟩,⟨Z2645,Z6042,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z4107,(R (R Z7297 u16 16) u92 92),(R u65 Z233 65)⟩,⟨Z1111,Z4961,Z1111,Z1111⟩,⟨Z2035,Z5437,Z2035,Z2035⟩,⟨(R Z2839 u87 87),Z6304,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4316 u23 23) u87 87),(R (R Z7447 u92 92) u104 104),(R Z379 u16 16)⟩,⟨(R u30 Z1313 30),(R (R Z5080 u78 78) u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2245 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3076 u58 58),(R (R Z6652 u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R Z588 u16 16),Z4624,Z7679,(R Z588 u16 16)⟩,⟨Z1579,(R Z5177 u78 78),Z1579,Z1579⟩,⟨(R (R Z2459 u16 16) u64 64),Z5773,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3496,Z6874,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7108 u92 92),Z88⟩,⟨Z982,Z4870,Z982,Z982⟩,⟨Z1877,(R Z5343 u84 84),Z1877,Z1877⟩,⟨(R Z2680 u84 84),(R (R Z6100 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z276,(R Z4160 u78 78),(R Z7332 u16 16),Z276⟩,⟨(R Z1143 u94 94),Z4982,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2059,Z5502,Z2059,Z2059⟩,⟨Z2867,(R Z6362 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z406,(R (R Z4388 u23 23) u87 87),(R (R Z7500 u64 64) u128 128),Z406⟩,⟨Z1383,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1383,Z1383⟩,⟨(R u107 Z2277 107),Z5608,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6718,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u45 Z631 45),Z4743,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u45 Z631 45)⟩,⟨(R u30 Z1627 30),Z5209,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2510 113),Z5803,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3559,(R (R Z6916 u64 64) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7185 u16 16),Z141⟩,⟨Z1001,(R Z4908 u78 78),Z1001,Z1001⟩,⟨Z1939,(R Z5375 u84 84),Z1939,Z1939⟩,⟨(R u126 Z2762 126),(R (R Z6168 u64 64) u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z315,Z4216,(R Z7379 u16 16),Z315⟩,⟨(R Z1223 u23 23),Z5023,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2155,(R (R Z5525 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u126 (R u122 Z2979 122) 126),(R (R Z6446 u64 64) u128 128),(R u126 (R u122 Z2979 122) 126),(R u126 (R u122 Z2979 122) 126)⟩⟩,⟨⟨Z495,Z4448,(R (R Z7565 u64 64) u128 128),Z495⟩,⟨Z1420,(R Z5124 u78 78),Z1420,Z1420⟩,⟨(R u109 Z2317 109),Z5646,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,Z6779,Z3372,Z3372⟩⟩,⟨⟨Z755,(R Z4765 u78 78),Z755,Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5231 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z5861,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,Z6941,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R (R Z6991 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z827 u78 78),Z4801,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1782,Z5281,Z1782,Z1782⟩,⟨(R u113 Z2603 113),Z6010,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4050 u78 78),(R (R Z7271 u64 64) u128 128),(R Z192 u84 84)⟩,⟨Z1098,(R Z4940 u84 84),Z1098,Z1098⟩,⟨(R Z1993 u104 104),(R (R Z5418 u23 23) u87 87),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2815,(R Z6246 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z356,(R Z4283 u84 84),Z7418,Z356⟩,⟨Z1283,(R Z5065 u78 78),Z1283,Z1283⟩,⟨(R u107 Z2233 107),(R (R Z5561 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3033 107),(R (R Z6548 u92 92) u104 104),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4572,(R Z7647 u92 92),(R u107 Z547 107)⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),(R Z5160 u78 78),(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5755,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3458,Z6822,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R (R Z7033 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z908,Z4826,Z908,Z908⟩,⟨Z1847,(R (R (R Z5328 u23 23) u84 84) u87 87),Z1847,Z1847⟩,⟨Z2650,Z6056,Z2650,Z2650⟩⟩,⟨⟨Z247,(R Z4122 u78 78),(R Z7304 u16 16),Z247⟩,⟨(R u30 Z1115 30),(R (R Z4967 u23 23) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2046 u104 104),Z5445,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2844,Z6318,Z2844,Z2844⟩⟩,⟨⟨Z384,Z4336,Z7470,Z384⟩,⟨Z1321,(R (R Z5085 u78 78) u84 84),Z1321,Z1321⟩,⟨(R u43 Z2249 43),(R (R Z5581 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u122 Z3092 122),(R Z6664 u104 104),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z596,Z4648,(R (R Z7686 u64 64) u128 128),Z596⟩,⟨(R u93 Z1601 93),(R Z5182 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2484 u128 128),Z5778,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3505,(R (R Z6880 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R (R (R Z7136 u64 64) u92 92) u128 128),(R u1 Z100 1)⟩,⟨(R Z988 u87 87),Z4880,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1885 u104 104),(R Z5348 u84 84),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2708 113),Z6112,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,(R Z4170 u78 78),(R Z7339 u16 16),Z286⟩,⟨(R Z1147 u94 94),Z4990,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2063,(R (R Z5511 u23 23) u87 87),Z2063,Z2063⟩,⟨(R (R Z2887 u104 104) u128 128),Z6382,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z455,(R (R Z4402 u23 23) u87 87),Z7508,Z455⟩,⟨Z1398,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1398,Z1398⟩,⟨(R u45 Z2299 45),Z5612,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3263 u125 125),(R (R Z6730 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4748,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1659,Z5216,Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z5818,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3581,(R Z6920 u16 16),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z160,(R Z3978 u78 78),(R (R Z7201 u64 64) u128 128),Z160⟩,⟨Z1005,(R Z4913 u78 78),Z1005,Z1005⟩,⟨Z1959,(R Z5379 u84 84),Z1959,Z1959⟩,⟨(R u126 Z2769 126),Z6184,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z323 u23 23),Z4240,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z323 u23 23)⟩,⟨Z1227,Z5032,Z1227,Z1227⟩,⟨(R u122 Z2201 122),(R (R Z5529 u23 23) u87 87),(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨(R u126 (R u122 Z2985 122) 126),(R Z6454 u92 92),(R u126 (R u122 Z2985 122) 126),(R u126 (R u122 Z2985 122) 126)⟩⟩,⟨⟨Z505,Z4474,(R (R Z7577 u64 64) u128 128),Z505⟩,⟨Z1424,(R Z5130 u78 78),Z1424,Z1424⟩,⟨(R u109 Z2324 109),Z5665,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3388,Z6788,Z3388,Z3388⟩⟩,⟨⟨Z774,Z4771,Z774,Z774⟩,⟨Z1745,Z5238,Z1745,Z1745⟩,⟨(R u113 Z2551 113),Z5960,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3654,Z6954,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R (R (R Z7000 u64 64) u92 92) u128 128),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4810,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1807,Z5297,Z1807,Z1807⟩,⟨(R u113 Z2613 113),Z6020,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4076,(R (R (R Z7282 u64 64) u104 104) u128 128),(R u1 Z200 1)⟩,⟨(R u30 Z1103 30),(R Z4949 u84 84),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2006,(R (R Z5425 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2821,(R Z6276 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z363,(R Z4292 u84 84),(R Z7428 u104 104),Z363⟩,⟨(R u93 Z1293 93),(R Z5069 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2237 107),(R (R Z5566 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3042 107),(R Z6556 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4586,Z7668,(R u107 Z556 107)⟩,⟨(R u30 Z1531 30),(R Z5166 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5760,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3464,(R (R Z6828 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R Z7056 u16 16),(R u65 Z64 65)⟩,⟨(R Z931 u84 84),Z4844,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1856,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1856,Z1856⟩,⟨Z2662,Z6076,Z2662,Z2662⟩⟩,⟨⟨Z266,(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7315 u16 16),Z266⟩,⟨Z1127,(R (R Z4972 u23 23) u87 87),Z1127,Z1127⟩,⟨Z2051,Z5476,Z2051,Z2051⟩,⟨Z2852,Z6332,Z2852,Z2852⟩⟩,⟨⟨Z391,(R (R Z4373 u23 23) u87 87),(R (R (R Z7478 u64 64) u104 104) u128 128),Z391⟩,⟨(R u122 Z1343 122),(R Z5090 u78 78),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u107 Z2269 107),Z5589,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u122 Z3201 122) 126),Z6680,(R u126 (R u122 Z3201 122) 126),(R u126 (R u122 Z3201 122) 126)⟩⟩,⟨⟨(R Z612 u92 92),Z4692,(R Z7743 u92 92),(R Z612 u92 92)⟩,⟨Z1608,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1608,Z1608⟩,⟨(R u49 Z2492 49),Z5783,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3522,(R Z6891 u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R (R (R Z7162 u64 64) u104 104) u128 128),(R u65 Z117 65)⟩,⟨Z993,Z4897,Z993,Z993⟩,⟨(R Z1889 u104 104),(R Z5355 u84 84),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2720 113),Z6124,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4180 u78 78),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z295 u78 78)⟩,⟨Z1215,Z4996,Z1215,Z1215⟩,⟨Z2067,(R (R Z5515 u23 23) u87 87),Z2067,Z2067⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z6398 u64 64) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4412 u23 23) u87 87),(R Z7527 u92 92),Z472⟩,⟨(R Z1410 u92 92),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2307 45),Z5617,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3325,(R Z6748 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z693 u16 16),(R Z4755 u78 78),(R Z7833 u104 104),(R Z693 u16 16)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5222 u23 23) u87 87),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2518 113),Z5829,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3603,(R Z6927 u16 16),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z165,Z3992,(R (R Z7226 u64 64) u128 128),Z165⟩,⟨Z1009,(R Z4918 u78 78),Z1009,Z1009⟩,⟨Z1967,(R Z5391 u84 84),Z1967,Z1967⟩,⟨Z2773,(R Z6196 u92 92),Z2773,Z2773⟩⟩,⟨⟨Z333,(R (R (R Z4258 u23 23) u84 84) u87 87),(R (R (R Z7394 u16 16) u64 64) u128 128),Z333⟩,⟨Z1247,Z5046,Z1247,Z1247⟩,⟨(R u43 Z2214 43),(R (R Z5544 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u122 Z2989 122) 126),Z6476,(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩,⟨⟨(R Z510 u78 78),Z4492,(R Z7612 u104 104),(R Z510 u78 78)⟩,⟨Z1428,(R Z5135 u78 78),Z1428,Z1428⟩,⟨(R u45 Z2330 45),Z5669,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3399,Z6794,Z3399,Z3399⟩⟩,⟨⟨Z809,(R (R (R Z4785 u23 23) u84 84) u87 87),Z809,Z809⟩,⟨Z1768,Z5244,Z1768,Z1768⟩,⟨(R u113 Z2555 113),Z5972,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3672,(R Z6965 u104 104),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33611 ok33611)

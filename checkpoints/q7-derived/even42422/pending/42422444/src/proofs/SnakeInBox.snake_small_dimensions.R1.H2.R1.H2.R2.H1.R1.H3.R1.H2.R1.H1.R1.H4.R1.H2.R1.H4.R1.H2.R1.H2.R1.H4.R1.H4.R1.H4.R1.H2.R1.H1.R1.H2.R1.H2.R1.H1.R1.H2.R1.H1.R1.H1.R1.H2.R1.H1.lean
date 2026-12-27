import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s32703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 1108000964973756498) (lf 57349)) (node (lf 3020201997) (lf 9298077833243826683932) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 91270270484518) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 747678904554389524) (lf 16174948529) (lf 16174948529))) (node (node (lf 86321394720907) (lf 783715955963707422) (lf 86321394720907) (lf 86321394720907)) (node (lf 1098981675520925844) (lf 9150539918246993887276) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 48933972369477) (lf 82472499068936) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204713140411) (lf 909809593067388950) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 46732801187861) (lf 837769597188259894) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 9372080998813587701818) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 9076437672385918910476) (lf 16711885001) (lf 16711885001)) (node (lf 3408145) (lf 13556842570) (lf 3408145) (lf 3408145))) (node (node (lf 52231030431767) (lf 6346391609265000529936) (lf 52231030431767) (lf 52231030431767)) (node (lf 1459212463588810756) (lf 1157562552718147598) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 778321) (lf 1125976880844734476) (lf 778321) (lf 778321)) (node (lf 3211591) (lf 891803992664358950) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 819744752043212816) (lf 2483200005) (lf 2483200005)) (node (lf 11879702671) (lf 9150368773764572102686) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720623630) (lf 945864784204152902) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104664576213) (lf 882786895388885012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 17043571204103) (lf 783718705078321192) (lf 17043571204103) (lf 17043571204103)) (node (lf 101717107859607) (lf 7822257255745224917044) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 135249057988616) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067245789) (lf 1098960780235964438) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 954862087519273109) (lf 981886984287633466) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9298010295745849426076) (lf 9372062994310682837068) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003676356811) (lf 108861046964236) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440925) (lf 16778215532) (lf 3440925) (lf 3440925))) (node (node (lf 1319071) (lf 9150359758868735950864) (lf 1319071) (lf 1319071)) (node (lf 13893181639) (lf 1157533965952270358) (lf 13893181639) (lf 13893181639)) (node (lf 2105561) (lf 111060204470286) (lf 2105561) (lf 2105561)) (node (lf 3277139) (lf 1107993268392067122) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852274697) (lf 878297595049787416) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 8855419026968287068190) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 141303619682408) (lf 1712209) (lf 1712209)) (node (lf 69827109511223) (lf 9002902902068126203924) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927837190414786698) (lf 837764099630121004) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639541) (lf 9150566944242804670516) (lf 8120639541) (lf 8120639541)) (node (lf 16577667271) (lf 7748380183268449107976) (lf 16577667271) (lf 16577667271)) (node (lf 9445881521099733975230) (lf 111061815083046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48929945329673) (lf 981896879892283468) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292319) (lf 9372063014101892137072) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1098955282677268492) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 909834881834975268) (lf 3424553) (lf 3424553))) (node (node (lf 100617059377319) (lf 9150296712871999160344) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125765) (lf 884769) (lf 119310502125765) (lf 119310502125765)) (node (lf 974887) (lf 882783596854001678) (lf 974887) (lf 974887)) (node (lf 3244397) (lf 137447141638194) (lf 3244397) (lf 3244397)))) (node (node (node (lf 122891) (lf 756694358065217564) (lf 122891) (lf 122891)) (node (lf 64325255864371) (lf 7527082324569524437036) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432081) (lf 9076428662987640897544) (lf 14027432081) (lf 14027432081)) (node (lf 136905775325369) (lf 108861718052886) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 97316510998665) (lf 954858789453594670) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124083) (lf 9372080996614564446262) (lf 4094124083) (lf 4094124083)) (node (lf 1108004269683425430) (lf 7748524298456525225992) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293443) (lf 108864805060676) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1144034163059310682) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 666609719321985036) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 882782500026875916) (lf 6376087583) (lf 6376087583)) (node (lf 3359031) (lf 135247849914404) (lf 3359031) (lf 3359031))) (node (node (lf 101716168335497) (lf 9150296715071022415900) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 6979616801) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639371844329504812) (lf 7748308132271480815636) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3408249) (lf 945864780378947654) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 103365905588364) (lf 9372026939125384740892) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724033677) (lf 141300800766002) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662547) (lf 909808493555646484) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093899) (lf 878304192522305566) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 9371927868729675431980) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 675614717875765256) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204578660539) (lf 7748515298953851863062) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 117108257235091) (lf 927848737836482614) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107757) (lf 9150539933640156676168) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278219) (lf 7231790286609372577804) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178773) (lf 137452510462026) (lf 3178773) (lf 3178773))) (node (node (lf 10551960982613844549646) (lf 7526983229984559317008) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125908377215173) (lf 88520618557460) (lf 125908377215173) (lf 125908377215173)) (node (lf 729169) (lf 666610813532012558) (lf 729169) (lf 729169)) (node (lf 3539273) (lf 945847188192903206) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1543577607) (lf 927831143100301328) (lf 1543577607) (lf 1543577607)) (node (lf 855780697969049742) (lf 8855247890182446678046) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 141300532609094) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 81371108622356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43433863553039) (lf 900812295390167080) (lf 43433863553039) (lf 43433863553039)) (node (lf 855785096552431766) (lf 8855337974269622157364) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 121510330671253) (lf 882780298319003656) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153060609606779068) (lf 13153894436) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1252030384833748998) (lf 1144016570873266234) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 4228341791) (lf 9298276019115222040654) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051466) (lf 9396125708) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3359007) (lf 91262820859940) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 8855247882485865283600) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 1318962) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 134149948997646) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424597) (lf 111057922768946) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92919001391241) (lf 878304192119652376) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686313) (lf 9372026940224896368670) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 141303753916524) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 81371109064724) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9346855575561) (lf 954857689941966892) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 9372026952319524274228) (lf 12416639157) (lf 12416639157)) (node (lf 16577716435) (lf 9076545756577952743432) (lf 16577716435) (lf 16577716435)) (node (lf 1056889) (lf 134151559610406) (lf 1056889) (lf 1056889))) (node (node (lf 84628054252200188107210772) (lf 954876381639639118) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325151) (lf 141298384551969) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 747674510937079820) (lf 16980353243) (lf 16980353243)) (node (lf 3260715) (lf 1098986069003108388) (lf 3260715) (lf 3260715))) (node (node (lf 100067236438178) (lf 7527046284777389129752) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502109321) (lf 16375513121) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161833) (lf 1098956382189010958) (lf 7584161833) (lf 7584161833)) (node (lf 3408241) (lf 891820485607211076) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13624254603) (lf 819744752848519196) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 9150395803058917769260) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855378520966094717072) (lf 6124958618387998687240) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445854497302812229816) (lf 10067214358) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7674638256168252850316) (lf 1135002774548742190) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091634) (lf 9371864826031473524794) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973385289) (lf 945830695518486536) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 13154222148) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020239958028) (lf 1144046259834699888) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 141296639705100) (lf 1450145) (lf 1450145)) (node (lf 1827035) (lf 7748524300655548481548) (lf 1827035) (lf 1827035)) (node (lf 3375425) (lf 1108019656671526948) (lf 3375425) (lf 3375425))) (node (node (lf 101166412513416) (lf 9371702679952213475356) (lf 101166412513416) (lf 101166412513416)) (node (lf 981897982156300482) (lf 17247862820) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16174932143) (lf 9224047658170929299476) (lf 16174932143) (lf 16174932143)) (node (lf 3506553) (lf 108858899759174) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 106663500726410) (lf 3539327) (lf 106663500726410) (lf 106663500726410)) (node (lf 12617883788) (lf 7527046288075924013086) (lf 12617883788) (lf 12617883788)) (node (lf 936861435992506508) (lf 134151224066098) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007157) (lf 1098959680723779604) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 954852741804097566) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161715) (lf 9372062976718496792620) (lf 65425170161715) (lf 65425170161715)) (node (lf 102762974726248130400518164) (lf 9127215112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135045111048782010) (lf 7748524306153106620438) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 99516339658901) (lf 1116992774085738550) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107357) (lf 9372026963314640552008) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 666609717912698892) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375385) (lf 135254024044626) (lf 3375385) (lf 3375385))) (node (node (lf 999903581619609750) (lf 9150296708473952649232) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1026932878649893058) (lf 81372518350868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1827025) (lf 82472901722126) (lf 1827025) (lf 1827025)) (node (lf 3293515) (lf 1098969576328986662) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617368583) (lf 1134996725959720976) (lf 2617368583) (lf 2617368583)) (node (lf 3288719377) (lf 9297978755151535980574) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 1157540566511796298) (lf 113813078204559) (lf 113813078204559)) (node (lf 134705544077493) (lf 7305793440084505690132) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 81605370723245044522893318) (lf 981877088682983464) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1107989974220062870) (lf 8043708256622689763380) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8117540287063797563540) (lf 74773770305544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093889002893577273406) (lf 852004) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12282175639) (lf 954873083104755784) (lf 12282175639) (lf 12282175639)) (node (lf 4228243487) (lf 9298276022413756923988) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 747674506507878412) (lf 6241869909) (lf 6241869909)) (node (lf 3490079) (lf 91266713174052) (lf 3490079) (lf 3490079))) (node (node (lf 1315079681179164676) (lf 9372026932528314974224) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 48933166964745) (lf 17248583748) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 882783596853886990) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 115455700910130) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92369178460297) (lf 954852741401444376) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686377) (lf 9371765736944066543656) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 6124949611188743929864) (lf 5436416017) (lf 5436416017)) (node (lf 1144050661371822262) (lf 1107966880113328148) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 82209907429036952849072140) (lf 1135001675037114412) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9371846809433940754486) (lf 12416622761) (lf 12416622761)) (node (lf 16577618071) (lf 74773770420232) (lf 16577618071) (lf 16577618071)) (node (lf 2105593) (lf 13288128562) (lf 2105593) (lf 2105593))) (node (node (lf 101715094462613) (lf 981901277938794580) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 725160912994074632) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 945832893065084940) (lf 14832803997) (lf 14832803997)) (node (lf 3522863) (lf 1098987168514752548) (lf 3522863) (lf 3522863))) (node (node (lf 22542605918217) (lf 9372026936926361485336) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211819656) (lf 17248993398) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642281) (lf 9076689875064563744782) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539313) (lf 9002920942854914785348) (lf 3539313) (lf 3539313)))) (node (node (node (lf 15944059559941) (lf 927831143905607708) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325524299813) (lf 8043618180232095678508) (lf 64325524299813) (lf 64325524299813)) (node (lf 22683533395) (lf 666607514057605128) (lf 22683533395) (lf 22683533395)) (node (lf 69827377979483) (lf 747680004066017302) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14161191059) (lf 918833290969448500) (lf 14161191059) (lf 14161191059)) (node (lf 137451705696443) (lf 9150512904345811009594) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 1107960283043528712) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 111063962566726) (lf 3547567) (lf 3547567))) (node (node (lf 121508719730837) (lf 5829855753602429288464) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 76973061971980) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 9002920912068589207564) (lf 1827023) (lf 1827023)) (node (lf 3506497) (lf 91266444836902) (lf 3506497) (lf 3506497))) (node (node (lf 1342104577880981514) (lf 7822194192156302082076) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1679437) (lf 891803990382395425) (lf 1679437) (lf 1679437)) (node (lf 16107815086) (lf 107762072190996) (lf 16107815086) (lf 16107815086)) (node (lf 3277179) (lf 9224471024023693590598) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 4630585349) (lf 756694357259911184) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 6862972508620426952734) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 141300398358596) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 747678908983590932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828891648401546) (lf 1116982328389730334) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65425170161703) (lf 7822239241346715402292) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785941) (lf 115457848393736) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419772) (lf 945838392099880982) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 810733705035423890) (lf 900822190994817082) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16980091061) (lf 9371900864724097204300) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 9395535884) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490073) (lf 16509747304) (lf 3490073) (lf 3490073))) (node (node (lf 270367) (lf 6862963493724590800912) (lf 270367) (lf 270367)) (node (lf 5302198343) (lf 88520752660502) (lf 5302198343) (lf 5302198343)) (node (lf 1810641) (lf 91268994875406) (lf 1810641) (lf 1810641)) (node (lf 3539279) (lf 945863679390810162) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 756694357796782104) (lf 4765048839) (lf 4765048839)) (node (lf 7583703085) (lf 9297996769550045495326) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 115459526295634) (lf 122609439662223) (lf 122609439662223)) (node (lf 9150688575524852891828) (lf 9002893894868871446548) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 113811198713999) (lf 1144006675268616232) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 8043735278220454035508) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 747672308289945608) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114816735) (lf 16778215460) (lf 17114816735) (lf 17114816735))) (node (node (lf 12282224791) (lf 1135017068199903304) (lf 12282224791) (lf 12282224791)) (node (lf 12819325103) (lf 9298276025712291807322) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 909804095509135372) (lf 6241820749) (lf 6241820749)) (node (lf 3260709) (lf 115454224252964) (lf 3260709) (lf 3260709))) (node (node (lf 3154452519) (lf 6420178589958019465240) (lf 3154452519) (lf 3154452519)) (node (lf 57729796874249) (lf 14094180434) (lf 57729796874249) (lf 57729796874249)) (node (lf 974953) (lf 78072573624334) (lf 974953) (lf 974953)) (node (lf 3490145) (lf 7248609330) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 1134996726496591896) (lf 1138699) (lf 1138699)) (node (lf 168229171789875) (lf 9372026945722454507560) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948559) (lf 7453115184498247565320) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 10066624534) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97316511015053) (lf 837765199141748782) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 9371900852629469298742) (lf 16711622825) (lf 16711622825)) (node (lf 16577519767) (lf 7748515291257270468616) (lf 16577519767) (lf 16577519767)) (node (lf 3195139) (lf 884786) (lf 3195139) (lf 3195139))) (node (node (lf 119307280490633) (lf 1144030864524427348) (lf 119307280490633) (lf 119307280490633)) (node (lf 2105535) (lf 88519813251080) (lf 2105535) (lf 2105535)) (node (lf 9298154428528259072156) (lf 7305793435686459179020) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3277107) (lf 1098989367538040868) (lf 3277107) (lf 3277107))) (node (node (lf 57727112224777) (lf 6862900449926877265948) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486237360290627659) (lf 17249026170) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930605) (lf 1098956382189486094) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342709) (lf 107759388131396) (lf 3342709) (lf 3342709)))) (node (node (node (lf 42333143932933) (lf 1116982328255512604) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702591025301) (lf 7527172396562072010796) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 666607518621007880) (lf 14698569875) (lf 14698569875)) (node (lf 1702428837122097210) (lf 7231871356900223533078) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 15944596496389) (lf 1080962877555081268) (lf 15944596496389) (lf 15944596496389)) (node (lf 4094124085) (lf 8855419042361449857082) (lf 4094124085) (lf 4094124085)) (node (lf 2040025) (lf 639588115316588556) (lf 2040025) (lf 2040025)) (node (lf 3244301) (lf 134153707094086) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853224588) (lf 6346382602065745772560) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 9530515470) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 76973062553612) (lf 14966972575) (lf 14966972575)) (node (lf 3227973) (lf 882796793409601574) (lf 3227973) (lf 3227973))) (node (node (lf 163831125229578) (lf 7822230220953321111580) (lf 163831125229578) (lf 163831125229578)) (node (lf 42336231399437) (lf 909818394999078950) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188991536) (lf 9932996628) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3391869) (lf 1098989367538286666) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 1098993765584830546) (lf 90117)) (node (lf 7315234853) (lf 9371864809538799108124) (lf 7315234853) (lf 7315234853)) (node (lf 121509793849541) (lf 141298385092646) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753663295664) (lf 81367216193556) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 95117487743115) (lf 810737553727979550) (lf 95117487743115) (lf 95117487743115)) (node (lf 134152768102548) (lf 9298113870836938735660) (lf 134152768102548) (lf 134152768102548)) (node (lf 64327403610195) (lf 675614713312362504) (lf 64327403610195) (lf 64327403610195)) (node (lf 139105067032763) (lf 82470351814678) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10182981059645284720644) (lf 900819991971561526) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094074909) (lf 8855355999663247949896) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 81373255860236) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 13556875338) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431759) (lf 6420178585559972954128) (lf 52231030431759) (lf 52231030431759)) (node (lf 1459212463857246212) (lf 10805739540) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1056863) (lf 9224470992137856385036) (lf 1056863) (lf 1056863)) (node (lf 3293511) (lf 9076689888258703278118) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 837759150552727568) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 7600869293167915466782) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300615) (lf 1157540566243360838) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664576181) (lf 909808493555761172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43431850270727) (lf 810740302842593320) (lf 43431850270727) (lf 43431850270727)) (node (lf 135802102669479) (lf 9150422829054728552500) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 137448081276936) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067245757) (lf 1107967979624923158) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237015) (lf 1080966176089964602) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9372081008709192351820) (lf 1564735) (lf 1564735)) (node (lf 138003407855819) (lf 111060070252556) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473693) (lf 135256305746036) (lf 3473693) (lf 3473693))) (node (node (lf 1319069) (lf 9297933711458680799248) (lf 1319069) (lf 1319069)) (node (lf 113263121064130) (lf 1318948) (lf 113263121064130) (lf 113263121064130)) (node (lf 1777825) (lf 115458251046926) (lf 1777825) (lf 1777825)) (node (lf 3293523) (lf 1126007667169984562) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926016521) (lf 810737553325326360) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702697) (lf 9298140884738121613342) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 141303753916520) (lf 5436465229) (lf 5436465229)) (node (lf 8523800631) (lf 909808495837659156) (lf 8523800631) (lf 8523800631))) (node (node (lf 927837191354318991) (lf 900814494413422636) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 9298140896832749518900) (lf 3825541145) (lf 3825541145)) (node (lf 14564253847) (lf 747672311913824264) (lf 14564253847) (lf 14564253847)) (node (lf 2105473) (lf 115459861659686) (lf 2105473) (lf 2105473))) (node (node (lf 48932092846101) (lf 1080976071694614604) (lf 48932092846101) (lf 48932092846101)) (node (lf 17114325175) (lf 9372081028500401651824) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1125976880844144652) (lf 8389369885) (lf 8389369885)) (node (lf 3522857) (lf 945863679390810148) (lf 3522857) (lf 3522857))) (node (node (lf 819750800968704162) (lf 9297870665461944008728) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 110514274869385) (lf 1319020) (lf 110514274869385) (lf 110514274869385)) (node (lf 581671) (lf 909805195020877838) (lf 581671) (lf 581671)) (node (lf 3309933) (lf 1126034055449444402) (lf 3309933) (lf 3309933)))) (node (node (node (lf 5033287691) (lf 774708756574732316) (lf 5033287691) (lf 5033287691)) (node (lf 33538661834789) (lf 7600869300864496861228) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 5534662808028219293704) (lf 16174948553) (lf 16174948553)) (node (lf 136905641107641) (lf 111060741341206) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 114908697043081) (lf 981880387217866798) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341811) (lf 8043681238323460374586) (lf 4228341811) (lf 4228341811)) (node (lf 1108007568620961942) (lf 891787499989942280) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3318163) (lf 111063828348996) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799912972) (lf 1117024659922944112) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1515697) (lf 10805673996) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 9002893890470824935436) (lf 8523604047) (lf 8523604047)) (node (lf 3522871) (lf 137447141605412) (lf 3522871) (lf 3522871))) (node (node (lf 828759099802173576) (lf 9297870667660967264284) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 113813212455051) (lf 10805379108) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639378441399271468) (lf 675621314945531924) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3424633) (lf 945864780647383110) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 12617908397) (lf 9372062967922403770396) (lf 12617908397) (lf 12617908397)) (node (lf 121509793800333) (lf 10805379122) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846348531) (lf 945837291111481364) (lf 16846348531) (lf 16846348531))) (node (node (lf 112711552835723) (lf 900809546275553310) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 9298239971626505338924) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158293) (lf 9076473698983914684424) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144052860663513306) (lf 882787997316579350) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 99516339626131) (lf 954863187500105782) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 9298113886230101524552) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978123) (lf 7453151215494289850380) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293461) (lf 14093713490) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614550765582) (lf 7600770206279531741200) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125908377247941) (lf 141297176690708) (lf 125908377247941) (lf 125908377247941)) (node (lf 106390194915959185433296928) (lf 666610817424326670) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162443) (lf 945847188461338662) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 954852740864573456) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 9150395795362336374814) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 1107994370789785670) (lf 14027448463) (lf 14027448463)) (node (lf 139104664461525) (lf 1098959680723894292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43433863536651) (lf 918826693899681832) (lf 43433863536651) (lf 43433863536651)) (node (lf 1107989974287311014) (lf 9150485879449511854132) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206549) (lf 891787497707962376) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153060609204125884) (lf 13288128548) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1252030385236402182) (lf 918844286085726280) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 4228309039) (lf 9150566961834990714964) (lf 4228309039) (lf 4228309039)) (node (lf 1126020867820241098) (lf 134149814779916) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3408159) (lf 882796790993436708) (lf 3408159) (lf 3408159))) (node (node (lf 29140078370853) (lf 9371765723749927010320) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 1056818) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 135249460641806) (lf 1990885) (lf 1990885)) (node (lf 3359067) (lf 1098989367538040882) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110511187435657) (lf 900809545872900120) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 9298275992726942973982) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 141304022384748) (lf 7583965261) (lf 7583965261)) (node (lf 16712130743) (lf 1098959680724336660) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175854093) (lf 981879287706239020) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639145) (lf 9298276004821570879540) (lf 12416639145) (lf 12416639145)) (node (lf 14967005335) (lf 9224119709167897591816) (lf 14967005335) (lf 14967005335)) (node (lf 1056881) (lf 135251071254566) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252200188107210760) (lf 981897979403911246) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516145) (lf 17247862817) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 747674511205515276) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 945864778902454308) (lf 3309867) (lf 3309867))) (node (node (lf 1384489) (lf 7822230218754297856024) (lf 1384489) (lf 1384489)) (node (lf 972891882211819716) (lf 16375881844) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121032745) (lf 882783599538503694) (lf 8121032745) (lf 8121032745)) (node (lf 3457393) (lf 9076689904751377694788) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13624270987) (lf 837759151358033948) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 9297969755648862617644) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 639585920856735752) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 134150485868566) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7674638256168252850312) (lf 819754099167117364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12752224443) (lf 7822347331036307374138) (lf 12752224443) (lf 12752224443)) (node (lf 8120901717) (lf 945830695786921992) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 134153572876356) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736230924) (lf 1135043456478969976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 88520081686540) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 891789699281633292) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 1126034055449444388) (lf 3408193) (lf 3408193))) (node (node (lf 828759099802173576) (lf 6715389547731715719196) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 927853687049044106) (lf 135250735710244) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114456239) (lf 9932406804) (lf 17114456239) (lf 17114456239)) (node (lf 3187075) (lf 1098987168515031110) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 872488965) (lf 734170311808974864) (lf 872488965) (lf 872488965)) (node (lf 103365905588364) (lf 7600833264370896437278) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989769868) (lf 137447141163041) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727597867093) (lf 747678905359712276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552966797) (lf 981874339568369694) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 9372080991117006307372) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 107761266884616) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144052310303523002) (lf 891795196571336726) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 117108525703317) (lf 1135007172595253302) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091067) (lf 9298276015816687157320) (lf 16980091067) (lf 16980091067)) (node (lf 12765696389844770185298) (lf 9002677717688710758412) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3408153) (lf 137453047332946) (lf 3408153) (lf 3408153))) (node (node (lf 999903581619609742) (lf 9297870661063897497616) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1026937276696404162) (lf 141297177133076) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2105567) (lf 6124994650483552600078) (lf 2105567) (lf 2105567)) (node (lf 3342667) (lf 1107976775717945382) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764852231) (lf 1144003925214478352) (lf 4764852231) (lf 4764852231)) (node (lf 7583703087) (lf 9371765731446508404766) (lf 7583703087) (lf 7583703087)) (node (lf 14966972619) (lf 141300801011786) (lf 14966972619) (lf 14966972619)) (node (lf 9298276040563618513108) (lf 7453367392674450538516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96216999387275) (lf 1080956280485314600) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 8855364995867386429492) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 1098953083654012936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093889002893308837950) (lf 884772) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 100615985488019) (lf 981894680869027912) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 9372081013107238862932) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 76969169682444) (lf 6241869901) (lf 6241869901)) (node (lf 3522847) (lf 1098969576328445988) (lf 3522847) (lf 3522847))) (node (node (lf 1315079681447600132) (lf 9372080975723843518480) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729259986953) (lf 13288874054) (lf 57729259986953) (lf 57729259986953)) (node (lf 133056209371298) (lf 891790796242845710) (lf 133056209371298) (lf 133056209371298)) (node (lf 3375457) (lf 115455969345586) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109961364504713) (lf 981874339165716504) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686353) (lf 8043618178033072422952) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 630578717978099720) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 9076897043945958047764) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849072136) (lf 1144008874291871788) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 9371864823832450269238) (lf 12416622745) (lf 12416622745)) (node (lf 16577716423) (lf 74774038855688) (lf 16577716423) (lf 16577716423)) (node (lf 2105585) (lf 13556596786) (lf 2105585) (lf 2105585))) (node (node (lf 101715094462601) (lf 1080980469741125716) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564857) (lf 10805641224) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 76972793675788) (lf 16980353229) (lf 16980353229)) (node (lf 3162419) (lf 1107994367903711268) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241189) (lf 9372080980121890029592) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211803272) (lf 16778215457) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129453998121) (lf 9224263827654508593166) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178869) (lf 9224281871739832057924) (lf 3178869) (lf 3178869)))) (node (node (node (lf 24740957921293) (lf 954852741669879836) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 8855274919476792344620) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698586323) (lf 6124985639985762959368) (lf 14698586323) (lf 14698586323)) (node (lf 69827377979451) (lf 82466727821334) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14161207443) (lf 927840490224205876) (lf 14161207443) (lf 14161207443)) (node (lf 16778756283) (lf 9298086856935755857978) (lf 16778756283) (lf 16778756283)) (node (lf 8120901657) (lf 1125974681821446152) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 115462009143366) (lf 3383707) (lf 3383707))) (node (node (lf 121508719730829) (lf 6346364587667236257808) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 141296640294924) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 9224281840953506480140) (lf 2089183) (lf 2089183)) (node (lf 3522881) (lf 91266713272358) (lf 3522881) (lf 3522881))) (node (node (lf 163831125229612) (lf 8043555121041219354652) (lf 163831125229612) (lf 163831125229612)) (node (lf 44535388921925) (lf 891803996489564198) (lf 44535388921925) (lf 44535388921925)) (node (lf 17047339182) (lf 108861583835156) (lf 17047339182) (lf 17047339182)) (node (lf 3309947) (lf 945866979670638666) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 1409392645) (lf 774708755769425936) (lf 1409392645) (lf 1409392645)) (node (lf 3154436111) (lf 7600842271570151194654) (lf 3154436111) (lf 3154436111)) (node (lf 43435743043599) (lf 1107993271278157892) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675407239156768820) (lf 747678909252026388) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 918828892453707914) (lf 1134996726899245086) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 9150404814656219037748) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 9127657480) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658288700) (lf 945838392368316438) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954848893111279762) (lf 918836589504331834) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992669) (lf 9298140910026889052236) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 91268860657676) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522841) (lf 16778215528) (lf 3522841) (lf 3522841))) (node (node (lf 270365) (lf 7527046280379342618640) (lf 270365) (lf 270365)) (node (lf 4899528711) (lf 141297310793750) (lf 4899528711) (lf 4899528711)) (node (lf 2105565) (lf 9529868302) (lf 2105565) (lf 2105565)) (node (lf 3162451) (lf 107759119401010) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 774708756306296856) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 8855364983772758523934) (lf 3288670225) (lf 3288670225)) (node (lf 13893165199) (lf 1108000967859552338) (lf 13893165199) (lf 13893165199)) (node (lf 9298262528114529304756) (lf 7748524305053594992660) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113811198828687) (lf 783720904101576748) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 8855392017465150701620) (lf 8120639543) (lf 8120639543)) (node (lf 14564352199) (lf 7231871349203642138632) (lf 14564352199) (lf 14564352199)) (node (lf 17114816703) (lf 11140481062) (lf 17114816703) (lf 17114816703))) (node (node (lf 819742003801809042) (lf 1144024267454660680) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325087) (lf 9372063002007264231514) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 945832893064970252) (lf 8389369941) (lf 8389369941)) (node (lf 3309861) (lf 6979731492) (lf 3309861) (lf 3309861))) (node (node (lf 3691323431) (lf 6641539518842936737816) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877768) (lf 17248698450) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 860231) (lf 1098956382188896270) (lf 860231) (lf 860231)) (node (lf 3514795) (lf 134148204068914) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 1144003925751349272) (lf 1006739467) (lf 1006739467)) (node (lf 168229171806259) (lf 9372062974519473537064) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448465) (lf 7748263089678137262088) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445145505848) (lf 91269531746326) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 114908697059469) (lf 900815593925050414) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622809) (lf 9372026953419035902006) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621060294) (lf 882780300735184904) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3227907) (lf 16375513138) (lf 3227907) (lf 3227907))) (node (node (lf 7969822190145161576596) (lf 1080983768276009050) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548473) (lf 74773770280968) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 7453367388276404027404) (lf 1826911) (lf 1826911)) (node (lf 3309875) (lf 115455969345572) (lf 3309875) (lf 3309875))) (node (node (lf 57727649128457) (lf 7526983236581629083676) (lf 57727649128457) (lf 57727649128457)) (node (lf 1486230763086635018) (lf 10804936740) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 62129722466349) (lf 6124994653782087483412) (lf 62129722466349) (lf 62129722466349)) (node (lf 3252619) (lf 1098986069003403332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42334217805837) (lf 1134996726765027356) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460757) (lf 8043699245025388494892) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309182611) (lf 666607518889443336) (lf 16309182611) (lf 16309182611)) (node (lf 1702429936633724986) (lf 747680008495218710) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 29139004497941) (lf 1116991674574110772) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 9150566947541339553850) (lf 4094124077) (lf 4094124077)) (node (lf 1777817) (lf 6124958620587021942796) (lf 1777817) (lf 1777817)) (node (lf 3293453) (lf 135253218738246) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 7822122127965194256400) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 17248141326) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1098955282677825548) (lf 17114587295) (lf 17114587295)) (node (lf 3260741) (lf 882796793678037030) (lf 3260741) (lf 3260741))) (node (node (lf 1417261) (lf 9371756723147742019612) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 1157536166049300518) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132188794928) (lf 134150351650836) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3416479) (lf 1098989367538319434) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 141837671120900) (lf 3359103) (lf 1126034055449444460) (lf 141837671120900)) (node (lf 7315234829) (lf 9298113862040845713436) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 141298385125414) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 882786895388770324) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787531) (lf 819744752982736926) (lf 112709673787531) (lf 112709673787531)) (node (lf 134153036538004) (lf 9371900847131911159852) (lf 134153036538004) (lf 134153036538004)) (node (lf 51132995625029) (lf 6124994647185017716744) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578857179) (lf 7305793441184017317910) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10182981059645553156100) (lf 918834390481076278) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107765) (lf 9298077857433082495048) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 666609713080860684) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 134153975529546) (lf 3457297) (lf 3457297))) (node (node (lf 10551816850933027094542) (lf 6641539514444890226704) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 117111747322053) (lf 88520618442772) (lf 117111747322053) (lf 117111747322053)) (node (lf 778273) (lf 81373390077966) (lf 778273) (lf 778273)) (node (lf 3342663) (lf 7748542329347709157414) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 900809545336029200) (lf 4630814725) (lf 4630814725)) (node (lf 11745419407) (lf 7822230222052832739358) (lf 11745419407) (lf 11745419407)) (node (lf 14027448523) (lf 108862456528966) (lf 14027448523) (lf 14027448523)) (node (lf 139104933028053) (lf 945837291111596052) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 25840603766799) (lf 819747502097350696) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505322663) (lf 9297996781644673400884) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771093) (lf 747672307484622856) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153060609606975676) (lf 11140382756) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 17044108140551) (lf 1116994973108994106) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228341815) (lf 9150539936938691559502) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253867210) (lf 115458116829196) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490077) (lf 137455329034356) (lf 3490077) (lf 3490077))) (node (node (lf 1319065) (lf 9371720687753653223440) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 2105380) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 9530310670) (lf 2105553) (lf 2105553)) (node (lf 3342675) (lf 108858631045170) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926082057) (lf 819744752580083736) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 9150666011339979096094) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 141304022384744) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537923153974) (lf 945837292588253204) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 927837191354310794) (lf 918828892922937388) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639529) (lf 9150666023434607001652) (lf 8120639529) (lf 8120639529)) (node (lf 16577667223) (lf 747672312182259720) (lf 16577667223) (lf 16577667223)) (node (lf 1056895) (lf 11140923430) (lf 1056895) (lf 1056895))) (node (node (lf 84626873552489231146975240) (lf 1117004868713644108) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819226783) (lf 9372081032898448162936) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 7231871351402665394188) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 107759119400996) (lf 3162411) (lf 3162411))) (node (node (lf 95668787273890) (lf 6641584554839210524696) (lf 95668787273890) (lf 95668787273890)) (node (lf 114912455614601) (lf 1056876) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121098345) (lf 78072305303566) (lf 8121098345) (lf 8121098345)) (node (lf 3342701) (lf 7748524331441874059332) (lf 3342701) (lf 3342701)))) (node (node (node (lf 614411) (lf 783715955829489692) (lf 614411) (lf 614411)) (node (lf 64325524299827) (lf 7822230229749414133804) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027399313) (lf 78074452492296) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410315284696) (lf 115458787917846) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 114910844559497) (lf 1080959579020197934) (lf 114910844559497) (lf 114910844559497)) (node (lf 8254906427) (lf 8043699252721969889338) (lf 8254906427) (lf 8254906427)) (node (lf 1108007568218308758) (lf 909801898499457032) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326211) (lf 115461874925636) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875768844) (lf 1135039058432458864) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1515681) (lf 76968230133772) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 9076680866765797359628) (lf 6375989279) (lf 6375989279)) (node (lf 3391803) (lf 134148204101668) (lf 3391803) (lf 3391803))) (node (node (lf 101166882300070) (lf 6346436651858344083484) (lf 101166882300070) (lf 101166882300070)) (node (lf 120410282221707) (lf 17247830052) (lf 120410282221707) (lf 120410282221707)) (node (lf 17114734799) (lf 9002686729286012026900) (lf 17114734799) (lf 17114734799)) (node (lf 3449251) (lf 9002956972751445442630) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 11812577420) (lf 9372080982320913285148) (lf 11812577420) (lf 11812577420)) (node (lf 990906280989769924) (lf 17247830066) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577880275) (lf 81370840072212) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293082253) (lf 918823944785068062) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307680295) (lf 9372026947921477763116) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 9127100424) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144052860663513274) (lf 9002893895968383074326) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 117108525670547) (lf 981884785264377910) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107381) (lf 9298140907827865796680) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 7748299120674179547148) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211543) (lf 14093746258) (lf 3211543) (lf 3211543))) (node (node (lf 855771900802154638) (lf 8043492064049366286352) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8412670172896167502018) (lf 891801246838079508) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827037) (lf 9002677718788222386190) (lf 1827037) (lf 1827037)) (node (lf 3244363) (lf 9002956955159259398182) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 981874338628845584) (lf 4764803079) (lf 4764803079)) (node (lf 3288719405) (lf 9297969747952281223198) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 1157560357452955718) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664461493) (lf 1107966880112853012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 43433863536647) (lf 927833893154439208) (lf 43433863536647) (lf 43433863536647)) (node (lf 1107989974287310998) (lf 9371864822732938641460) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704470204565) (lf 909801896485879816) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 13556596772) (lf 2089087) (lf 2089087))) (node (node (lf 10268893331) (lf 918844288233209928) (lf 10268893331) (lf 10268893331)) (node (lf 4228309023) (lf 9298239993616737894484) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967331868874) (lf 135249326424076) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440927) (lf 945847186716147748) (lf 3440927) (lf 3440927))) (node (node (lf 1315079681447624741) (lf 7822338300747308433424) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 2105394) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 137448483930126) (lf 1876163) (lf 1876163)) (node (lf 3391835) (lf 1107996566926999602) (lf 3391835) (lf 3391835)))) (node (node (node (lf 110512261177481) (lf 918823944382414872) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 9372080983420424912926) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 76974940848136) (lf 5436448785) (lf 5436448785)) (node (lf 17114783987) (lf 1107966880113295380) (lf 17114783987) (lf 17114783987))) (node (node (lf 44531361898509) (lf 1080958479508570156) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639129) (lf 9372080995515052818484) (lf 12416639129) (lf 12416639129)) (node (lf 16577618119) (lf 882780298319118344) (lf 16577618119) (lf 16577618119)) (node (lf 2105599) (lf 137450094542886) (lf 2105599) (lf 2105599))) (node (node (lf 84628054252200188107194376) (lf 1135020366734786638) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 466993) (lf 725156514947497992) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 882782497342373900) (lf 14832804045) (lf 14832804045)) (node (lf 3326251) (lf 108858631045156) (lf 3326251) (lf 3326251))) (node (node (lf 26940786663461) (lf 9371765728147973521432) (lf 26940786663461) (lf 26940786663461)) (node (lf 936859236700815496) (lf 17248977012) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047028777) (lf 891790798524825614) (lf 7047028777) (lf 7047028777)) (node (lf 3482023) (lf 909834883848290372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 111060205011083) (lf 900809546141335580) (lf 111060205011083) (lf 111060205011083)) (node (lf 64325255864357) (lf 9371765739143089799212) (lf 64325255864357) (lf 64325255864357)) (node (lf 22683484243) (lf 639585921125171208) (lf 22683484243) (lf 22683484243)) (node (lf 1153058410180837560) (lf 135249997512726) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7674638256168252833928) (lf 837768497676632116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 8043708259921224646714) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385241) (lf 74774039298056) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 135253084520516) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 1144052854756982908) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105505) (lf 891801246301208588) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 7748542315054057996300) (lf 17114587355) (lf 17114587355)) (node (lf 3440961) (lf 882796790993535014) (lf 3440961) (lf 3440961))) (node (node (lf 101166882300040) (lf 6862963500321660567580) (lf 101166882300040) (lf 101166882300040)) (node (lf 981896882577490058) (lf 137449758998564) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17047617742) (lf 91269397528596) (lf 17047617742) (lf 17047617742)) (node (lf 3219847) (lf 1107994367904022598) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1409359877) (lf 734172510832263184) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 8043555122140730982430) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 891820489163980868) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867061) (lf 7231871355800711905300) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 774704907479523466) (lf 1080953531370700830) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633258023) (lf 9372026949020989390894) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785989) (lf 108860778528776) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072701) (lf 891795196839772182) (lf 2072701) (lf 2072701))) (node (node (lf 117110136316053) (lf 1144014371850010678) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 9372081006510169096264) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844770185290) (lf 82472767504396) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3424537) (lf 884840) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627843072142) (lf 6641602564839673528336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026937276964839618) (lf 1157559254585868308) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1826977) (lf 9076473702282449567758) (lf 1826977) (lf 1826977)) (node (lf 3359055) (lf 891820483057057842) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617434119) (lf 734172511369134104) (lf 2617434119) (lf 2617434119)) (node (lf 3288703017) (lf 7600896314765679738910) (lf 3288703017) (lf 3288703017)) (node (lf 13893197967) (lf 1157560357721391178) (lf 13893197967) (lf 13893197967)) (node (lf 9298276040563618513076) (lf 882786897804951572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 96217938927759) (lf 1116985077504344104) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 9150512901047276126260) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 1107960283042971656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816759) (lf 16375513124) (lf 17114816759) (lf 17114816759))) (node (node (lf 10671546515) (lf 1080973872671359048) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 9298239996915272777818) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 882782497342259212) (lf 8389369947) (lf 8389369947)) (node (lf 3178789) (lf 108856349179940) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 5829873772398985314328) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 13557309514) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 945833992576598030) (lf 16443547845) (lf 16443547845)) (node (lf 3408225) (lf 1098993765584617522) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109962438246537) (lf 1080953530968047640) (lf 109962438246537) (lf 109962438246537)) (node (lf 32439284441139) (lf 9371846801737359360040) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 7231754255613330292744) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 9224470996535902896148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 82209907429036952849055752) (lf 810743601377476654) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 9150539923744552026166) (lf 16711622837) (lf 16711622837)) (node (lf 14966907031) (lf 1098953083654127624) (lf 14966907031) (lf 14966907031)) (node (lf 3162371) (lf 14093533234) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507017) (lf 1117009266760155220) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564849) (lf 88519813136392) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 76973062111244) (lf 14832738461) (lf 14832738461)) (node (lf 3195187) (lf 945866977925742628) (lf 3195187) (lf 3195187))) (node (node (lf 57727112241161) (lf 6346391615862070296604) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 16778535034) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 78072574181390) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277173) (lf 945863680867319876) (lf 3277173) (lf 3277173)))) (node (node (node (lf 42333143965709) (lf 981874339434151964) (lf 42333143965709) (lf 42333143965709)) (node (lf 93089501971846011145191444) (lf 9297996777246626889772) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 666607514997129224) (lf 14295916691) (lf 14295916691)) (node (lf 68727731871803) (lf 909809593067274262) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 115458788458643) (lf 954862087988478004) (lf 115458788458643) (lf 115458788458643)) (node (lf 16778772667) (lf 9150539925943575281722) (lf 16778772667) (lf 16778772667)) (node (lf 1777877) (lf 5460875833932270125068) (lf 1777877) (lf 1777877)) (node (lf 3211529) (lf 13288407110) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489035404) (lf 7526956208386795044880) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663171) (lf 1157507577135939598) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 945832894541742092) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 1098969576328544294) (lf 3547567) (lf 3547567))) (node (node (lf 163830319906826) (lf 9297933718055750565916) (lf 163830319906826) (lf 163830319906826)) (node (lf 51132458688581) (lf 891803994342080550) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 111060607123476) (lf 1974385) (lf 1974385)) (node (lf 3342715) (lf 9076743951245441122378) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 2483134469) (lf 783715955024183312) (lf 2483134469) (lf 2483134469)) (node (lf 11142112670088899641358) (lf 8043564129339985739806) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232104534031) (lf 909835987185123398) (lf 52232104534031) (lf 52232104534031)) (node (lf 1675405039931916340) (lf 9002758786880050085908) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 918828892453732493) (lf 1144003926154002462) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93694038668630720082395158) (lf 9297978767246163886132) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 9127690248) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672121417788) (lf 9002956946363166375958) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 954862087250813074) (lf 927843788759089210) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091053) (lf 9371927886321861476428) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 9395650572) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 16375513196) (lf 3375389) (lf 3375389))) (node (node (lf 270361) (lf 7822194185559232315408) (lf 270361) (lf 270361)) (node (lf 5302181895) (lf 1157516373765963798) (lf 5302181895) (lf 5302181895)) (node (lf 1810593) (lf 107761669537806) (lf 1810593) (lf 1810593)) (node (lf 3195219) (lf 107759387836466) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13745036271623) (lf 878296495538143256) (lf 13745036271623) (lf 13745036271623)) (node (lf 7583703081) (lf 9150512888952648220702) (lf 7583703081) (lf 7583703081)) (node (lf 14966972559) (lf 17247862888) (lf 14966972559) (lf 14966972559)) (node (lf 9298276040562678857908) (lf 891794097059708948) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 783713206245908618) (lf 810742501865848876) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825639465) (lf 9150539922645040398388) (lf 3825639465) (lf 3825639465)) (node (lf 16577667283) (lf 7305658325498614562824) (lf 16577667283) (lf 16577667283)) (node (lf 17114783967) (lf 107763280150566) (lf 17114783967) (lf 17114783967))) (node (node (lf 1253401) (lf 927853684363739212) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 76972793561100) (lf 6241820701) (lf 6241820701)) (node (lf 3326245) (lf 7248166948) (lf 3326245) (lf 3326245))) (node (node (lf 3154436103) (lf 7600770210677578252312) (lf 3154436103) (lf 3154436103)) (node (lf 99135754527527676485861384) (lf 1319016) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860199) (lf 1107963581577854990) (lf 860199) (lf 860199)) (node (lf 3539297) (lf 134148204101682) (lf 3539297) (lf 3539297)))) (node (node (node (lf 106507) (lf 734173611149213724) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 9372080988917983051816) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 630578721601978376) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955257345633878072) (lf 10066739222) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 114908697059465) (lf 918829992434565166) (lf 114908697059465) (lf 114908697059465)) (node (lf 9150418326558640242840) (lf 9298276005921082507318) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 999917878626533526) (lf 882780301003620360) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3252619) (lf 16509747250) (lf 3252619) (lf 3252619))) (node (node (lf 7969822190145161576584) (lf 1117012565295038554) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548465) (lf 88519813693448) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 7748515293456293724172) (lf 6376087631) (lf 6376087631)) (node (lf 3326259) (lf 1098993765584617508) (lf 3326259) (lf 3326259))) (node (node (lf 89464347826477860678582280) (lf 7822131141761518780444) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486237360156401674) (lf 108862456250404) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 68726792233005) (lf 7231799298206673846292) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277175) (lf 1098986069003436100) (lf 3277175) (lf 3277175)))) (node (node (node (lf 81000834017446539126980612) (lf 756694358199435294) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103366442524820) (lf 9298077842039919706156) (lf 103366442524820) (lf 103366442524820)) (node (lf 8929206032956583854226) (lf 9002677715489687502856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204713140467) (lf 9076545764274534137878) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 46731190542357) (lf 1135006073083625524) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 9372026955618059157562) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 639588116256112652) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 137452242026566) (lf 3211535) (lf 3211535))) (node (node (lf 34636696838159) (lf 9371648630159615164432) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857270853) (lf 1157516373229092878) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 1098955282677858316) (lf 778333) (lf 778333)) (node (lf 3293509) (lf 9002893904764476096550) (lf 3293509) (lf 3293509))) (node (node (lf 3288703013) (lf 9371765730346996776988) (lf 3288703013) (lf 3288703013)) (node (lf 59928551661581) (lf 945847186716147745) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161131920359472) (lf 135249863294996) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3441021) (lf 115455969525842) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 9371927859933582409756) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 141300532297778) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846332147) (lf 891794094777729044) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049483) (lf 837759151492251678) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098981675520925844) (lf 9298140892434703007788) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327135158341) (lf 675614714251886600) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204578857147) (lf 7453367393773962166294) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 99516071190675) (lf 927841589735833654) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009373) (lf 9371864833728054919240) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 666609714020384780) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 135253487173706) (lf 3490065) (lf 3490065))) (node (node (lf 10551960982613844549654) (lf 6862900443329807499280) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 125907840344261) (lf 141297176576020) (lf 125907840344261) (lf 125907840344261)) (node (lf 761937) (lf 6124985643284297842702) (lf 761937) (lf 761937)) (node (lf 3457353) (lf 909818391442309158) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006706695) (lf 918823943845543952) (lf 1006706695) (lf 1006706695)) (node (lf 12819226767) (lf 8043591150937750011934) (lf 12819226767) (lf 12819226767)) (node (lf 14027448519) (lf 141300532576326) (lf 14027448519) (lf 14027448519)) (node (lf 139104933028021) (lf 81370840186900) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43432789811215) (lf 837761900606865448) (lf 43432789811215) (lf 43432789811215)) (node (lf 135801968320663) (lf 7822320306140008218676) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 74770146426888) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345000124) (lf 409636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30238650343447) (lf 1135009371618508858) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341807) (lf 9298113889528636407886) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051474) (lf 9396092940) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3522845) (lf 137455463252086) (lf 3522845) (lf 3522845))) (node (node (lf 1319057) (lf 7822230214356251344912) (lf 1319057) (lf 1319057)) (node (lf 44535120453701) (lf 11141390374) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712289) (lf 9530343438) (lf 1712289) (lf 1712289)) (node (lf 3391829) (lf 108858899480626) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 837759151089598488) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686383) (lf 9298239963929923944478) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 141303619682412) (lf 7583965263) (lf 7583965263)) (node (lf 17114800375) (lf 945837292856688660) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 927836092177694764) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 9298239976024551850036) (lf 8120639513) (lf 8120639513)) (node (lf 14967005383) (lf 9002758780282980319240) (lf 14967005383) (lf 14967005383)) (node (lf 1056893) (lf 11140956198) (lf 1056893) (lf 1056893))) (node (node (lf 84628054144109948558278664) (lf 1135019267223158860) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 17114325167) (lf 1319041) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 7748380185467472363532) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 107759387836452) (lf 3244331) (lf 3244331))) (node (node (lf 100066833784994) (lf 7822176175558769311768) (lf 100066833784994) (lf 100066833784994)) (node (lf 114912455598217) (lf 2105452) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161865) (lf 78072573739022) (lf 7584161865) (lf 7584161865)) (node (lf 3285391) (lf 891820485338775620) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597722763) (lf 810737553593761820) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 8043591158634331406380) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 639585916293333000) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315284664) (lf 10067181590) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7674566190327676371080) (lf 1116988376039227438) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8254873651) (lf 9298077849736501100602) (lf 8254873651) (lf 8254873651)) (node (lf 1777753) (lf 9002920909869565952008) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 13154189380) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239958036) (lf 1144046257687216240) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105529) (lf 88520081571852) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 9224254819355742208012) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 137447141638180) (lf 3350935) (lf 3350935))) (node (node (lf 96768366002312) (lf 6641584557038233780252) (lf 96768366002312) (lf 96768366002312)) (node (lf 120410416439435) (lf 7248052257) (lf 120410416439435) (lf 120410416439435)) (node (lf 17114734767) (lf 9076473705580984451092) (lf 17114734767) (lf 17114734767)) (node (lf 3473785) (lf 9076743949046417866822) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 103365905588364) (lf 6862963501421172195358) (lf 103365905588364) (lf 103365905588364)) (node (lf 8117504253868195217548) (lf 17247862834) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846315731) (lf 81371108507668) (lf 16846315731) (lf 16846315731))) (node (node (lf 112710479126669) (lf 927831144039825438) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680279) (lf 9298276000423524368428) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762974726248130400632852) (lf 91268592222216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144052860663316666) (lf 9224254824853300346902) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 117110136283283) (lf 1080963977066709046) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107373) (lf 9371927884122838220872) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195859) (lf 666609717644263436) (lf 67626341195859) (lf 67626341195859)) (node (lf 3277079) (lf 134154512400466) (lf 3277079) (lf 3277079))) (node (node (lf 999887088878010510) (lf 8855148803294062952464) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 954875284611965122) (lf 81370840047636) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827033) (lf 9076464695083194810382) (lf 1827033) (lf 1827033)) (node (lf 3260747) (lf 91266713714726) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1543626759) (lf 1080953530431176720) (lf 1543626759) (lf 1543626759)) (node (lf 3288719401) (lf 8855256897381701435422) (lf 3288719401) (lf 3288719401)) (node (lf 13893198023) (lf 1157562556476244038) (lf 13893198023) (lf 13893198023)) (node (lf 139104664330421) (lf 1125981278890770452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43433863667727) (lf 954855490918711336) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107986675685179542) (lf 7822347327737772490804) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9003002018649834406084) (lf 945830694041714696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093889002893577470014) (lf 14093533220) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 10671562903) (lf 927851485340483656) (lf 10671562903) (lf 10671562903)) (node (lf 8523341879) (lf 9372026969911710318676) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 137448349712396) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 91266444738596) (lf 3473695) (lf 3473695))) (node (node (lf 1315075283132653572) (lf 9371864802941729341456) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57730333745223) (lf 13154656324) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 747675606019506190) (lf 1876131) (lf 1876131)) (node (lf 3539291) (lf 1126010965704917042) (lf 3539291) (lf 3539291)))) (node (node (node (lf 110512261243017) (lf 927831143637172248) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 7822230227550390878248) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 630578717038575624) (lf 7583965257) (lf 7583965257)) (node (lf 17114783927) (lf 1098959680724369428) (lf 17114783927) (lf 17114783927))) (node (node (lf 82209907356971112272592904) (lf 1116987276527599660) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622839) (lf 7600896327959819272246) (lf 16711622839) (lf 16711622839)) (node (lf 14161600663) (lf 891787497708077064) (lf 14161600663) (lf 14161600663)) (node (lf 2105597) (lf 13153894450) (lf 2105597) (lf 2105597))) (node (node (lf 84122774184073) (lf 1144027565989544014) (lf 84122774184073) (lf 84122774184073)) (node (lf 96718788214909369626001440) (lf 630578723279699976) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 909804095509250060) (lf 16980353237) (lf 16980353237)) (node (lf 3457327) (lf 108858899480612) (lf 3457327) (lf 3457327))) (node (node (lf 31338833174565) (lf 9371864807339775852568) (lf 31338833174565) (lf 31338833174565)) (node (lf 972888033719779464) (lf 16510099574) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66528037642313) (lf 891790798793261070) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506545) (lf 909834884116725828) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155085) (lf 918823944650850332) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 7527109346167288709164) (lf 33538661720085) (lf 33538661720085)) (node (lf 185823505580115) (lf 81372987424776) (lf 185823505580115) (lf 185823505580115)) (node (lf 2056315) (lf 137449020801046) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 900818892459933748) (lf 10134659219) (lf 10134659219)) (node (lf 137451705696443) (lf 8855364999165921312826) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901705) (lf 1098953083654569992) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 137452107808836) (lf 3514795) (lf 3514795))) (node (node (lf 121506572181645) (lf 1144052856904466556) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445588753034933305504) (lf 88520082128908) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 909804097791148044) (lf 14967070879) (lf 14967070879)) (node (lf 3473729) (lf 909818389160411174) (lf 3473729) (lf 3473729))) (node (node (lf 3959808045) (lf 7527046286976412385308) (lf 3959808045) (lf 3959808045)) (node (lf 981897982089117834) (lf 141304022384676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17047617710) (lf 9932521492) (lf 17047617710) (lf 17047617710)) (node (lf 3244411) (lf 1126008766681940038) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 2483101701) (lf 734173610343907344) (lf 2483101701) (lf 2483101701)) (node (lf 3288719375) (lf 6641611579735509680158) (lf 3288719375) (lf 3288719375)) (node (lf 990906280989720716) (lf 107762944901188) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528305913909) (lf 7748380189865518874644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918820095555379338) (lf 1080971123556745246) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424633258007) (lf 7600878312461798129716) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206611) (lf 111059801817096) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727732084845) (lf 9002920917566147346454) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 117110136348821) (lf 1144021519950659638) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 9298113888429124780108) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 675616916899020812) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473689) (lf 16375513192) (lf 3473689) (lf 3473689))) (node (node (lf 1318945) (lf 6715389541134645952528) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 10805755926) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 9529753614) (lf 1810649) (lf 1810649)) (node (lf 3457359) (lf 909834881834975282) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764917767) (lf 734173610880778264) (lf 4764917767) (lf 4764917767)) (node (lf 3288702993) (lf 8855274911780210950174) (lf 3288702993) (lf 3288702993)) (node (lf 14966972615) (lf 1157562556744679498) (lf 14966972615) (lf 14966972615)) (node (lf 9298276040563618382004) (lf 882786898073387028) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113810124972175) (lf 1134999476013858856) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655849) (lf 9298086853637220974644) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 1125974681820889096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204578889951) (lf 16509747236) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 12282159251) (lf 1117002669690388552) (lf 12282159251) (lf 12282159251)) (node (lf 12819325111) (lf 9372026973210245202010) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 891789696731217932) (lf 6241869853) (lf 6241869853)) (node (lf 3227941) (lf 111055640870948) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 7526974227183351070744) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 17248632906) (lf 57729259970569) (lf 57729259970569)) (node (lf 16376438980) (lf 78072305188878) (lf 16376438980) (lf 16376438980)) (node (lf 3473761) (lf 1126015363751493682) (lf 3473761) (lf 3473761)))) (node (node (node (lf 109962438312073) (lf 1116982327987077144) (lf 109962438312073) (lf 109962438312073)) (node (lf 168228903354419) (lf 9371864816135868874792) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448521) (lf 7305541231908302716936) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950943320) (lf 9224480003735157653524) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 79724190736521) (lf 819750800632234030) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 9298113876334496874550) (lf 12416524441) (lf 12416524441)) (node (lf 16577716375) (lf 1107960283043086344) (lf 16577716375) (lf 16577716375)) (node (lf 3187075) (lf 852018) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 1135023665269669972) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564833) (lf 747672307484598280) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 1098955282677383180) (lf 16980353181) (lf 16980353181)) (node (lf 3227955) (lf 111057922768932) (lf 3227955) (lf 3227955))) (node (node (lf 26940786647049) (lf 6641539521041959993372) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033081294923) (lf 16778272890) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 1107963581578412046) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309941) (lf 945863681135755332) (lf 3309941) (lf 3309941)))) (node (node (node (lf 42334217707533) (lf 1080953531236483100) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 9371783753541599313964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120410819158163) (lf 7231790284410349322248) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827243499579) (lf 82470351699990) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1220629) (lf 981883685752750132) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 9298113878533520130106) (lf 1548349) (lf 1548349)) (node (lf 1777865) (lf 78074720927756) (lf 1777865) (lf 1777865)) (node (lf 3178765) (lf 13288439878) (lf 3178765) (lf 3178765))) (node (node (lf 990895282853224596) (lf 5829873768000938803216) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1728707) (lf 10805690382) (lf 1728707) (lf 1728707)) (node (lf 17114587343) (lf 945832894810177548) (lf 17114587343) (lf 17114587343)) (node (lf 3178821) (lf 7748515307749944885286) (lf 3178821) (lf 3178821))) (node (node (lf 163831125213194) (lf 9371720694350722990108) (lf 163831125213194) (lf 163831125213194)) (node (lf 59928551710789) (lf 1157533967026012198) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129454063665) (lf 9932963860) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375485) (lf 9224317903835385970762) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 4630618117) (lf 810737552788455440) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 8855220868584682405918) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720623686) (lf 1157536168196784198) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1675407238955171892) (lf 9076545763175022510100) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1171471) (lf 774711505823563816) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 7600896326860307644468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 134149546344456) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792886373586534460) (lf 82470620692502) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 954862087519248530) (lf 954865386523361338) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091037) (lf 9372026965513663807564) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 107761535320076) (lf 138003676356819) (lf 138003676356819)) (node (lf 3391773) (lf 16509747308) (lf 3391773) (lf 3391773))) (node (node (lf 270353) (lf 8043555114444149587984) (lf 270353) (lf 270353)) (node (lf 1468216364308684806) (lf 1157532866440626198) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1777873) (lf 108861181181966) (lf 1777873) (lf 1777873)) (node (lf 3227987) (lf 1098986069003108402) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 783715955561054232) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 9298113863140357341214) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 134151224066152) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 891794097328144404) (lf 2023543) (lf 2023543))) (node (node (lf 927828394321764490) (lf 819749701120606252) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639449) (lf 9298113875234985246772) (lf 3825639449) (lf 3825639449)) (node (lf 14564352151) (lf 7453232278088559411208) (lf 14564352151) (lf 14564352151)) (node (lf 17114783935) (lf 108862791794726) (lf 17114783935) (lf 17114783935))) (node (node (lf 13745439023113) (lf 954875282128011340) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 9298276037806919712880) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 76973061996556) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 891820483057057828) (lf 3211559) (lf 3211559))) (node (node (lf 10846928735012546469894) (lf 8855148807692109463576) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912455614661) (lf 2105448) (lf 114912455614661) (lf 114912455614661)) (node (lf 974919) (lf 747675610448707598) (lf 974919) (lf 974919)) (node (lf 3178861) (lf 135247849947186) (lf 3178861) (lf 3178861)))) (node (node (node (lf 5033271307) (lf 878288799225069596) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579237) (lf 6862999537914772619308) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 630578721870413832) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554745) (lf 107762206408726) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 114910844559503) (lf 927837191689322542) (lf 114910844559503) (lf 114910844559503)) (node (lf 1531963) (lf 9372062982216054931510) (lf 1531963) (lf 1531963)) (node (lf 1108007568621060246) (lf 9076680864566774104072) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3260675) (lf 16778215474) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161560200) (lf 1135026963804553306) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548449) (lf 141296371826696) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 882782499758440460) (lf 8523604059) (lf 8523604059)) (node (lf 3391797) (lf 1126015363751493668) (lf 3391797) (lf 3391797))) (node (node (lf 97318121824393) (lf 8043492070646436053020) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290619402) (lf 141300532297764) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441600868396) (lf 7305586274501646270484) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3375481) (lf 1126007667170312260) (lf 3375481) (lf 3375481)))) (node (node (node (lf 81000834017453136196747268) (lf 774708756708950046) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134153036562613) (lf 9371864818334892130348) (lf 134153036562613) (lf 134153036562613)) (node (lf 1744981) (lf 9076464691784659927048) (lf 1744981) (lf 1744981)) (node (lf 140204713140443) (lf 9224119716864478986262) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 46732801155093) (lf 1144013272338382900) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 9298276008120105762874) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 639588120148426764) (lf 16711885013) (lf 16711885013)) (node (lf 3375377) (lf 115462277578826) (lf 3375377) (lf 3375377))) (node (node (lf 52228882882575) (lf 6198817656675055681552) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459208065542299652) (lf 1157536164438687758) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778329) (lf 1107962482066817036) (lf 778329) (lf 778329)) (node (lf 3342661) (lf 9076680881059448520742) (lf 3342661) (lf 3342661))) (node (node (lf 7315267629) (lf 7822338307344378200092) (lf 7315267629) (lf 7315267629)) (node (lf 114912724082885) (lf 91266444738593) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279994892218925104) (lf 137448886583316) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3473789) (lf 1098993765584797778) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p32703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x273c06a80690e0227ec37487f90d312b6e36886cf0b42166c31a863d0c1212c256cc5a506da0dac04e809b00ce03aa569cc0505560a540c04ad186fe2ab686b81ae94db0d9c528c36104fd273e36886cd16421b3c591836706c2184430a8613155a2c6414380f7022e045450189cf0336150c185816b09e60b1c0a689fd8e3e1fec38947cb8dda1f2a4fdc66f0d9a1b3c591859b0b260d841ac82f10a522ba433a8b1c939b0dac1b0820a8f0f05840fd85d900e602745b943bd8cba0ef43f387cd0f0d18f631e85ab0c6d26ae07f80fd13f51d0e378874283031b343698adb0da22b7c0c08ad1122f173c5df41818d9a1b4c56d86cf15c2060456985d7178d06060c0803b0b4a168483186cd0da62b6c3688adf13fa29442e882c5030200ec3678ae1122a245c36185a50b42166c1b6836715b2184c275853b0cba1f8437487a721a2176453690db135600fc4e6815f20aa03dc077849106f210348348416a1a31b343688adf0da62b6c4fe8a510ba230f2834c069002127f60c0803b06d60d9c0f641818d9a1b4456f86d315b60dac1b390690ba229440f686cd0da62b6c3688adf20d21744528804d1356013c4e690eb21d2166c1b68361030227f45198a6d00e64342519c36b06c2084a4fec6cf0d9a2b843698adb06d60d845b985d9042629b20c0c6cd0da62b6c22986d115be13cc0ce859b06da0d8403780d50e061c1437586ed0e2a1dbc3db814d029603dc0c0817713f9060609186cf0d9a2b84361859306da0d642a1830b0b160d3c0c08191146541a636686d315b61b3c57085a50b3630f42ec85d714da2b4c83490ed21ce105c0378091012626ac4fe819f047e150c18590e50e021ba4877c71f02d141a636686d315b61b3c57085d715a6176453686d115be245448b85a106da0dac1b38361058e43ac4e6815f20aa084c0779068a1db2d7c36686d115be2b6427586cf15c2184c361865d0fc61bac38186d315b630f42eb8ad30bb229b41b5836121d2084c872c06f012226ac0cf90e4a1d70b141638a51009e2732874c23d047e294402689aaa1cf1b343698adb0d9e2b841c28ad30bae30f2872c45301a9438e31f84dea1c308fc22985fea1bf1f8486ec7fb0ff1436e2d2836d06d6024407650d98efe1cf40d950d78e761df63d8877ca1ab19d45ec4be996e608045f450d38b360db41b08178a1a305e44fe50cf80c60f6a866c2e72061432e23887a1800a1e843e386dea1930fe410080c91335403e139900ea18f144423745778d9a15dc2d450c58a9605e2861c33b0325430619582b5069d42fe1a7865b21161db285ed08902d542ee36685eea1730d642c98192a16f0c4485ac1a302ed423619f908ca0130d8c1a99008a1670d6c1a982eaa163181c2d950af8482083a856c30d05d542ae27e84b2a12b0dc422b856b214e42542d483e109fa0e52838c6d320e142a62c9859506dd180e3698602a14f15142a38394a14b2e1c5c2836ea1470f8421f50a18ed60d3a84fc001073d425622b90950b5142761f08412a137090c0f6439386e20e4a840d081069d42660d481e2a12f1814328418f8342063a84ac3c1087d424e1498e1ea1230b9c12d508f8de21ef2846c1c10551296e36286c914b5422e37587e2a113162c38f87fb0f69058e8308162a10f0d6c1754275864a09d2842c7fb0f4d1ee637787b90b15420e2c7843ea1031da4402c807100941fe1f085248e1b1fb4386507b83c607260d481c884eb0be415a8255069e41ec13a507d8ff61d7a83dc75f0ff61daa83cc5010cd541de2cb83d2a0eb11ac07a507389d61242838c4630c0541be256827e9383270c30a89c097df2da45b3836e97db2fb45f7836ea0db069482a85a106dd41ae30585b2a0d3022c0085067862a09fa832c45d20c70e141e950618e4a0d3c3778770a0bf1aec2f9505d8aa61aaa82dc33705d5410e1b89042a0b31f1c3a4505787b6406e80d81f682bb0694281815ca0ab06940ae418d83420cec0c6505388de0f74828c78d0f3d412e185904aa09f1ad42f646b38d8a158c359504d8d8a1aca825c6c70a860d3c0b5876b20931fec38f50478d9617f4822c34f0f961f343b75043893a11f23f7c79f0f471f6c3f74795900e1e52371c7a30c3e1b8c3eb47bf8fd61efa36bc1f50e8a1b5c3df85e28e1f1f1c38747838f621e0a36dc6db0009410603283df203607e2816c061043607e2373c6e70e99308e3a586e1800a1b8c3704c07836a1b4c36886cf0d9a166c2c990410c161a2c346902d0bda194428382df0a4a0a242178c072062170c6114c078b86301a820c5c120811bf63f686fca08316f462147818f021fb43ce478d8fb61e323a3c02503651b763a381af0dba1cda39ec6e70e7940fe1ba8405072940f639a8744a0771ddc3cd5013800a404c0d947098fd61c2281cc259205e11ba81bc7b10f4540d63e387a0a06703bc008503188e2096c817c7a30f621d6a816c6d10d9a0d9c1ac865109a20aa2815c7530e6b1fac39a502984d2096237bc7eb0ded409e3e38758a04b0f74002878d0fb61b6a811c0670181408603283dca03f00940d7501da0320dfa80dc74b0f231ec43c850198f161dde3f58776a02f019c06b80c0a02b0014809c7350fd61b52808c0670021403e01081b2a01b1fb43c0500b8fb61d1a39fc7ed0e7d40260d48228a00f113c11e85d30bf9) (ReplayFast.packedGroup 6 0x1b4c041836106d6084c09a41818d9a1b4c041836106d6084c5f48a8c826b081454640878582066c27980fb0291020e36786cd0da62d0c3688b4100de021c4e8819d09e60b1c0418ac9026a060c57041358d9e1b343698b430da22d040418ac90c2a04d4524808713a20b1c279806f0d860d9c1ac8123024e0604156863f0cb21f84374871f091e060c504448f833a150c07d8ae883071b3436886d316821b3c5a18083159218544b389690b360db41b08177030600440858bcc81071c6424786cd0da629641b3836114da09f404189fa8e33123c38c86cd0da629643f189670b4a16841b3836107a600ec0e38a6d0c221e9c13e47e9833a2d2a3d3c6cd0da21b4c5a0808713a213cc0ce86c306ce0d6407b808321e218fc1564719810e015c501471584761bca041c0f70d9a1b4c09a8a490da22d0404389d1058e13cc0ce89670d9e2d0c4b486c306c20d6409180ef0292004438a86eb05d61db457e82ff06520d3c11d82351362020c546448f86ce29445c080f70396097436686d3026a29243688b41010e2744279819d0d860dac1b383590c22303c1f88b9d13f6123c0938181055a18fc878803b03d9123e36686d10da62d0416384f3033a1b3c5a186c302922e6c5cf87130e3200944e786e90dde14ec3d387e9091e1964235863f16e927ee36886cf0b6a27ec59b86330c0a2dd25cecc0f01ee1b3436886d31682021c4e882c709e606744b386cf168625a409180ef0292004438980890dd2282408d8543095a43ca5c0c36706c209f25bec6d10d9a425a5bac5a10b26137a59bc6d10d9e126c3048632965f0d3c0a5876d152b1f9438a4135952a1b34369896712d204d40084ae19412150c07d8ae913fa052209ac59306da0d6409a8190952b0db403390b89357166c1b6836102ed1f8e36986cd12ce25a43f18a95002226ac09a8a4893571b3c36686d316860d843f1896912ce2a54008859b06da03bc0bb8a090616021c4e889ab0c22048c3688b41058e13cc0ce86c306d60d9c1ac8ae10dd21c4c3b587e10296197432c803b0c7e07ac1558a590302076c86b4ae18d9e1b343698b4306c21f8c4b48967152a00442cd836d01de05dc504830b0a86021c4e8819d00de43ba54ac6d30d9a0db41b5835900ce2cdc11490b9152a292405289b1010a020c3c3810d15c230124d5c6cf0d9a1b4c5a186d1168216842cd836d06ce0d8407780f3050212cc0bb8ac9165e26ac30a8b948fc7021c3f186cd0da6274436986cd0b260db41b3835903220aa4524812703012cde36786cd0da62d0c2cd859306c20d64033806916fa301c178852917022bf433a8b368fc71f8c5ce8ae116ea1b343698b11887617b2570c6d30d9a0dac1ac809f043608a454a47e3973a170c5d047298da642ea379c19d029a03540bec7150fca1c0a096c19d0fc61fa437586ef0e061db438c80d1069e05f40a4408780de021c09681230da61b344b3896906da0044394806700d2060c85c8a0914921bcc36786cd0da62d0c3688b410c261854597811515911d8e37887628e53021c091806f0da61b344b3896906da00440338069030642e45048a4915c21bce87b86cf0d9a1b4c5a1830b0a86066c361859b0b260cb40b4871d0e4a1bcc37787291002061c34d85610cde14a459b4761900e1d82570c6cd0da61b3c5a186d116820d9c1b086110c2a0a04564408786d60d9c1b08359010e41b20c1c089181d021e36986cd12ce25a4043801106da0d9c2d0815b0d9e1b343698b430da22d040848107165e18f43098bcc810f0db41b385a102b603dc36786cd0da62d0c3688b410b260d6403381951492060c504811315c202240438b2f0f0e2a3430985dd188d060e0cc806f0d9e1b343698b430da22d0436183610a860c2c574871f0dd21dac4e68a8d030629641628235069e0cb4194818120b62bf20c1c6cd0da21b4c5a0804f00922c444d882370da61b343678b430a86114436184ef03361ed42c5876b0e020c2c2d0836701aa034401d8041030627441a79055057643de0988180a1eb07b4380803b01a942260cd8561211205a2879c5a50b361c7c574806f082d43c61638659029a43b63f490eb8f761c62874c06b0021439e36986cd044a17ba872c6d30d9a17b286dc13120a9435e196834e95d30c2c0b54a558da61b3452a85cf15d1295636986cd14aa2c42868d02f0f651bb63768704a0c71bc43d7502f900e1ca2624c5a10b2603c407784dc981f2c1c5e34b4b829a27f40b54b07960e1e1a590c46d205e095a58fc36706b20aa426c82aa94af06a40f2410d8da61b3c366810d14ae2d0a58ec51121992b4e6078c4906ce0d645694b078d9e1b3458385d70bb62c664e68a92960f1b4c36786cd168627340864ae98baa296252ac5d114a92b8636886cf0226044431e4adf8d9e1b343688b450da62d0c2d285a107a62c542e7804116bd29fe08b863294af176c549410d8da61b340864a038da61b443668b4113a2296458885d5008a2d7a086c5d70bba2a32085c6d10d9e0434085863c8ebf185418282770cba1d7c3fd87e093f70d9c1b0906f04f9273e1c189afa1ae06c23c3c9cd0d9a1b4459086cf16461b4c58f859b06da0dac1b3836114fe176461e85cf0ba22c1c52b81ed007601344d78787140605e436986cd163e26bc22986cf164629fc2ec8b4b061208e4361806f0132)) (q (ReplayFast.packedGroup 6 0x1b0c2c48177013e022c36786cd0da22d144b6896f010616942d0859b0b9e174458a8a5d07a20e14026803b0c6e013c59180111366274c225819f058e13cc06987050f9a1c5c0a680f708ea12ca361c58902ee027c36786cd0da22d14041836d0b4a16842cd836100ce05e4506819b0e4a173c2e88b1514ba0f44026803b0c6e013c4d989d308a60b1c27980d30e0a1f3438b86c302991a66209838e8b1316241e186988e3f0a04606826b15991a6636786cd0da22d14041836b06ce07b452e85d10e490ef61e181ec850f2ab41c041778b1205dc04586cf0d9a1b445a280830b42166c1b5836706c20ef41438699159a174452e81ed0786013c37484b913a603fc59943bd8b121b3c36686d1168a020c39285d114ba0dac1b381ed02ee0f0c36686cf009a26cc07b8637077a00ec3688b45009e274c27982c70e3e1bca392c08b18822f9436786cd06ce0d8413f8c0d04d22b3234cc08b18822f9436786cd06ce0d8434c471f80de1b3c36685a50b36434c20b8a0d00ea2c8a38cc40500d2025a377c7750f1105de0bb858981061b3c36686d1168a245c58a41778b4a05dc2d083d082ef1b3c36686d1168a020c1b6859b06c200ec5df85cf0ba22c5452e8637009e01344e989b3058e13cc22986ef0de603dc0bb80f701161b3c366836706c21622383c28715991bbe03780830d9a1b3c3688b45177e173c58a85d114ba01344d9804f13a616942d083cb01161b0c37486ef14da434c09046ef80de1b3c366836d0b360d841c28b2300ea1bae0bc8a0c8dd3022c36786cd06ce0d845ca8287170e2b341348b8a8d87022c36786cd06da166c1b3836101ee05ec2c4c287141a03ec566458781fa14f43f443bd8076022c36786cd0da22d14041836d0b4a16842cd836b0b12161c229844b13662c8c074804d00960244047806f14ba274c5498a0d058a0c1c3f480fd07791a665c9828704e62b3231bc0830d9e1b3411e823f14ba01344d943bd81ee12e459941658f9e04b63dd8706821708fc22980d08117022c1b6859b06c205dc36686cf02162b340458b8082171b3c3668a0d0216022c30886d1168a020c361836d0b420d9c12e82c115b60de409689d302be00ec1de816516290ef622785cf09de0ef20b2c10b01162b6c1b683670b42057c36786d10c7a1b34506838500962c8c4d98075139a0274109412d8da21b3c04586cd168a020c07d85c51725042e36786cd16321b34367810b0c622b342da808b06da166c1b0816502ee04b20b2c6cf0d9a1b445a285a50b420dac1b381ed07a6297452a8636825b04b40fd85b50b4a166c0b2840d00d2025436786cd141a042c3188acd01161b445a280830d322c542e78be5172606ac07d8a5d0092274a34cc6cf0d9a1b445a28083009a042c52e86310ba22b3431bc1ab17c905960fd86cf0d9a1b445a2808316462b6404e85db187a173c2e88b15009a2972096c5b501161b3c366836d0b360d845198a0902f62a4c591821300f62832085c36101160d9c36786d104fa18f2083c0fd02ee2832045c6cf0d9a25b44b785a50b36303c045810b020e16ac2da89b1081a01a4087cc490021041e36786cd0116041c0858a930da22d1404185a50b420f2c58a85cf02132f941018c3c820f022c08586cf0da216842c98a07095a18cc30284da811728cc60780f70c221b3c36686d1168a25b44b7808306da164c1ac806f0116024404989b3141a08fc2298165080a004407880ef032229345ba860502122ccc31b84eb020e274c1638adf00761bca084c0ef01e22dd431f808308a608fc07b86cf0d9a1b445a286c3021e042456689d305820c0c279812d0cb1059636686cf181e02444d98093141a022c037808308a608fc0cf80f70d9e1b343688b4512da25bc2cd859306d60d9c00880f10a4a2cf429b8165177e1c7c2e887fb21ea2972085cc0f12d201bc08580690112021434c8bbf0d9e1b343688b45181e020c2d2859b06d60d9c2e885cf14ba2c540f683c308191a6630880830da21b34361836b06ce1bac50589f712fa08e418485d9033e114c34c87f90dd21c043e480d521c200ec2e881ed13d11bae60780f70c22020c36886cd0d8616942cd819b0a860c2c0b58a490e421764375840d15221ea41bc84ad20e62a12085c7a706e618444b480f700de1b3c36686c30b36164c1b083590022042c0788a51152627dc185819b0a8605ac39286ef10021a6c33782ef0a4e1c62528cbc704062e92524c54315d227f434f47a781061b3c36681a912da234c58f85d90f4d084e1098786941316942cd8416940f16d459b4a038a860c2c34f816713fb20044fdc7bb0e49274630285b2939f0f0c02b476ba1ba1daa4d8c5a50b3616cc2da841692d325a41b0835905d526962da85b292d326944b38968934b1b3c36686070d1925a61b0836b0412020c36786cd160229dc2ec8be88de31bc4399496797b20b9c5d647198d9e1b345498a8921aa29da086c787021a1c6234cc6cf0d9a2834361859b0b261a7c34c85350cde14a450347e38ba20b1482285fe8f4f2df456947198d9a0dac1b08b73041e1c644be807b13491c6603a807713ed123e1e18052842704345b9418381ee0a1a0c0c4eb03360b1c07e814d13fa059a09ac30b0a861a6c86f86588107020c36986cd06d60d9c1b0835904262a340c0813504062fba09ac1810d9a) (ReplayFast.packedGroup 6 0x2b7e2dc85bf15be3bd2570c22503892b7e57082970b7206a4758820315be3b9c1fb8ac9004a281c20c877916330e8c1d2837e95bf080c4d28f1704d22ab412b83c30eb61d5c81b8adf140d2c5621d83a2940f0194805878d0f6e07d41ed85e1042a281a582c31d0d552c0e133802115a52b862dc85bf15c23bd2580c28915d307240e3821503962ba257ecad303660a2439b81c9201608540fa4ae18b720194758820315fa3b9c1fb8ac9004a10641d183a515c20dfa57eceb103522694032820315fa0a240e481c7042a072c0fa87450e6a26cc78b4afd84063c5c1348aad04ae2b4c1e18e670ea6008439a8df71366053c0e5805695f30e9420c83a295d31b740fa4ae78c0e1a843484ae18ef2402c3db81f50bc208542fa85f095bf11b4403c3f108fe0e3a3eec489100d19162f885ed042a1ab40fa86450fba1d2256dc0270192004c36d86f900f92a36370873b0e962a3256cc26915a7095c566d02b03652b26101806507ee009454883da955b080c13482570ea6326c39a801703652a4e3bc87b70bc52a463c587930e6a1b9c546c1af151307d4543c1cb042a0712542c01d035d26961b88607134929e6243846c94db1ee44074a4980460e0a501d03708d9201e01187fb88da1fb681d83828fd7186412c47e58be217d42f047e38b723b123edc7cb0f651f562a38526877713c41dd436d83320db23e9c23d0fc51f360cd90bc82c7066c0b1469986e21a6209ac6c702691f1e0cd8a488ebf1b1c3af47c18a6e42223ddc2cb2119161e2768586830314f40c047b18336280a3bac19b20951c7e365871e8dd71b1c375476783362ba232ec6c90cb9196e364865a8caf1b2432b4169833605a20b3c19b02cd05ae0cd816a8d631b1435846af8d8a1aba067c19f019d1966364865881ab067c06a40d1833e03422fcc6cb0bf117fe36585fe829b06740a64147833a051a0a4c19d029105160ce8144829706740a5469b8d8e1a6a34fc6c70d3d1a76363869c8bf71b2c2fd47518eea1d42393c7750e4d1cc63dd87308dcb1d9c372475d8ece1d72385c7b10e151bee3d886fa8f2f1f343cb474f8f9a1d3a3d4c7e50f511eb63fd87ac8ecb1fec3b247ab900e1eaa3dec7c70fa91ede3ed87c08df31f6c37c46f58fda1bd23dac7eb0fa5162e3de858a8f671edc2c547718f6a162a3b7c7b30b150d3e3b8834e8dab1dbc1a740058daa0012372c6e500091b6636c800494bb0dc480841878332061a0c4c199031106160cc818481a7067c069418b8332062a3b5c56b0ed51c1e367870694b31b4483c4725834e1c92083c1a5020d042e0cf810a88eb14dc23a4a558d964382528c371214d28ce0d190c4943b06848614a0d8d9e4172076c1a701d9039e0d380e681d7069c075439186e20e42074c1a701d105d60d1817482f3068c0bc43eb86ea0faa0cac1a1032906460d08190871f0dc41c7439586e20e523b6c6cb200d0e361b8838c87470dcc1d1447d86ee11f21f4c37507d10fbe1ba83ee82bf06940af415b834a056a0e2c1a903890fb61ba83ec8d571b3c355466d8da219b20e3c1a9038d070e0d481c28cd71b4433546698da219a2333c6d10ccd19963688664832706840c946c18d9a1b02354c6cf0d511a9e36786a68d4b1b3c35243cf834e0f3a374c1a50dd11d060ee834f0eda1f943a04a0b84b61d640fb4a098d2a1a42503c5f5083217c23b9c34f0b16423c3b947698ed20d3a4fbc34f0eea1dca4f4c25b03f21d6682c875893a7194415384dc8dbf1b7c00241838d9e1b340c149cd88e618ca4d9c269035926c636786cd0a461a2a3eec7c70fb91fc63e387f093572eec2888bb692fb166c2c985288feb1b4c3678083166a19cc57c47ef8cf61fbc238474d8e9a19ec3b387f4811719dc33a808a92df1b3c3c38ae70ce22b924b4c3f71761245e03290568ff329bc4f6807513311fa63388a748e3729c43398a868ddf029c0548a1c8c572c1453c85d916050eee0a683bb0dde1c6a310c6210c5616ca0bdc5a30b2e0c5c0bd47a78ae6136a3c4c15702390f3e233825301d50f361e6859f079d1dae22a90a28e6711742a385a88bfb1b2c2fe472588ca03a238fc2330bf51c1e317854f0d4d1c160d1817a8dd70c2c34e46e982620b3408346c389ee15c422b85a88c6f162c868818a82ef0c14363822d0bba43043b581768b1319d412a8ede88eb066c17e816686db061c28990630e65084e0cd830700e605aa0bbc6c70a76186434f410f8c120ddc078849f08f9041e27d815a8117041c045817700ce1b3c366896d12de0d841ac82130021022e36786cd1356022c50641078b361694083810f081e05dc03586cf0d9a25b44b7836106b200448698a0d0116084e07780f105d62c044b38b750307182c346408b820e022c36786cd0b42166c1b3836109722ccc37481010e0d043e36786cd06da166c1b583611646083c549821300f61baa083c177013e1b3c36686d1168a020c1b685a50b42166c1b0858908ea2ccc275810f0b9e174458a8a5d07a20134027803b0c6e26cc4e9819f08a6034c16387050f9a1c5c0a680f7020d043e36185890d9e1b344b6896f0306043c5c941838d9a1b3c23a8b330da22d140458c410c2e2b341b38361030511d62c484750e3e1b0c36786cd12da25bc008471f8e3e31245c9471f8116310436786cd06ce0d8407b871e88eb))) (q (q (ReplayFast.packedGroup 6 0x303e1fd83f71a9930362438e1c97eb0fec1fb8d44973f13ec26d4b9b875a326a5afc45907452d762f882530181177e2e085de95fb081403e4ac9a0c61e4a556c3f7070528260148a078db62f943c690c08fc7096c3edd0270dbd041e08387bd8b723ac23acc42720b11916349868b076b0c4c355438986321aaa0e1c2cf0cd105ce5fa8096820f05cc083820300ca16fc2dc81c31f8e0ed41fb8025140e0f743bc83830a6219120e1c5b90b7e05cc08382030fc6183c0d48065134a3fac0e183890eb211fc239849d1c7a403c13987370e72402c3de81f71412187a3acc20300ca0e3c1f88a0707ba1cdc283900f08fa03c471e43898b7e16e40d489a51fd6183c1bb85b3040601941c4875919c6005c5748289155a3e923acc5bf0b723094613860f0c7e0f241e38f890a3e0b7c23e81f701e61d247498fa5204e08be14b825a83871e2c3c787930e6a409c37381f703ea08540e18fa482e7041c3f1860f03520ddc2d985b9045e16dc3ac80650c1e080c1da83a30832109c21b84bb15920f6c1ef8c19182e0fc41fd85070b52357c24b8ae70d421a2c2ac86bb02e60baa3acc22f074a3b9c1018c0e876b2a440128ee6845f183c0d483770b66080c0328b9f0fb608bc00b8ae905122bf41d184190976133c1ed83df0eb20fc41fd8507076a11f257ec2030c1e01941d083c1077e0e1c1c490e5099e1d6423e85070a3e40847c083fb16dd1d6600b80f115b2389c5cd8e82845f080c032822f0746106425d83db07be0fc41fd850715fa1d641dac495076a3e045b743b5884e183c1da85770d9e1a2a57ecb5f16ba0ed2117c60f03520ddc2d98065078608bc010827315fa33423edc60f03520ddc2d9878b0f1e1e4c5488735204e1b9c0108017003a07dc0fa8215038608bc1d18427086e12ec6058c0d1aa61f6c1da422f87860e1c5af8b5d045e31e25cfc1a9134a183c1bb85b3040601946208c3f173e2a4457482892186106426783a31d420f0c1c38cef045e2e6c72550c3987e31041ed83f1076a08bc1e18e4b19de133c5cd8ea0973f30fc6208021003a392c6bd822f0816102425d8b9e8fc71f8c60341c384d2070c12b50b985122b62836c1f520da095a853d0a7074541b610a81c2980f16e47854bfda01607da3acc3c30746106486183da856307dc3ac8258855f0ac41a982ae97eb0c6c10541078b82041a5f8c49b07252e7e26385a8969315841b647db881616a2083c1070b723cba3a0c5b521710ed61d18437071e0e8c24a8493084e16a2117c60f01e2127423e838f09760efc28f41078fc60194101810707ee00942df85c10b722d245fa8bf1140e301c39b8779036606bc1c184e9045e1d2c3a287910f7e0f6c1ee85e1088a157429887db0ed908be27482bd07ee080c03281f703ea0be4193906d045e1e2c3a083db07ba0ed42ae85310ee52d26032802507ee43145fe860f040601940fa81f7004a0fdc60383a50746106421384bb07b61e2c3df906d173e065c5a4851e97fb080c03281f503ee00941fb8bfd20da301c3c590c0a18b1d2c3be879106fe430657c83da990f0a546434f898a3e3e22083c5c1020d18c631885b6a0af074c62e4107820e177a28fc5190a3e16a27c4c60f0d2615cc27185a901e6125423e4f8186d20d7c0d181a71807082c04e45df8b7e16e47c041078fc6019460183a3020e1d2c2e085b91f12434c26783c31cf62ccc661410798060e8c27b90e5040601940fb81f505be08542f885f30bea41c423186b906c60da412885a92182183c26785190d221a542a785df08fa1f14078873d020e170486989cf20ad300e3f1806508320e842b88427218a1d2c3c883db0b8216e47c490d307e2300c25d90d0a18b109c2b883a10832430425d90c521a717042dc8f78a18b183c101806503ee0b7c86283db07be0fc428386930d9a43462e085b9180216a424a838ea18b183c10180650f161efc2e085b91802300c2d48519092a2e7c861c3f1071d43063f18f88a17b16d41c84f898b8216e47c450b989360e5256fc2790c711f8e56f87e286fb11b43cf879b0f1a1ddc1ed8af906f92cf659e847097cb2f941bf4c4987be4144237464580ca080c54883db08322ba4144866f140e1cdc0d781b30396071410a81f50e8a1efc2f085e30bea08f422383050c8a17f430a8c48a14f10dc26f50a3863e1a4284bc48b08d9423e82883dea11b0a5c60250898f4211b283cca030e9541ce23f846ea0db0c9c01287350eee1efc0d981af06fe178417c82bd045e113c82350638dce07d282ec3c3072541661df83a2968707445a14b33802e2cca82bcec516e6323a825d03508e11ece398834e8f2f1e5c3d950458a0e11c2803d03d03e9312634d90dd0f91301e1fb8c06988f053c02b4c0f87ee0094603c37f140e1de2602c26904ad2f963bb80048fc717043f14bb1840606ca5d0c21b03e92e7e0fb85e314130b7c5044b9d876e325230ec6550c392e6e09f801500522e56094870f0dbd2e4e01386e097171b843ad8256970f181c34986910d761a8c1b74b818a0a04723f0c7e121ba1a6a5bec40b07292dd600a86e096e7080c5a24b4b88b209443014a4987ee12245244b4583b22d0e00b81ae96830a240e441c3851209540e181cb03592cf6828902095bf2b7c59bc5b91dad2cd61e1838e966700a43704b23a06e1cea58fc6fb0e95) (ReplayFast.packedGroup 6 0x38f62b686890d81311634786930c0e1aaa61ec3430d8130de2f68c358be630ce123860298630e8c5dfc569177d30be16682a8985b15d48704c29a2021a6a613c225039130267d283ad1f3510562a682f2882310542cc841097db01240af4bdf8ca22f6627c866c97a30eb41bf4bcd85ae04ea5e3c51107bd2efe27b836e87bf0f7c5d6d05108e12e9620183c105e52e1e2bc857b0be52dfe59d8382969701843724b3ba07611ba58fc575031d2c6e27a8b118ae20bca586c5ef0be62d2c0e24b078a460fb257dc3f721f50a1e012828694ef0c6c85a4a758bda02e42f74a7380d60fb20e1c64b038529c627c866a949f13d423984de93cf0b6433649c5864a0ad485049678ae6259a4d9c0c3027315d409c83410321259e1a1864f0d811fee12980ec8ed7081457e8b1f21f11416282866c8e67271452780fd13cd188e31185b28e3705641e480528da7148c30783ed000e11f2366c3470bd91b0e2a3854d08f916a604d8097049603aa041c0831c7916960418b868a3f020c28f436f81061cca1b5c0830d850bd6041909485e7020c2d4428581060dba141c2f306a20bd20c1c28506b60a0a084c15512dd020e04181090cde060a1b0c20313650d6603082030b4904264b38083220e042461485bb18790426041910706d60d841058359040604242dd8bde86b31b4c36685ef042a020c8728435220e1fec1b0835903e61d143a487bf0fe21c6c1f8876b0bc60bb453b867114e11c6e04187fb0da60d841ac8b070e36141c33c82ed14ea29ca571c3fd0fb92a2e3ae8258935f00944d783808ff71fec617910701051fee2dd8c448f0f081487c4729916e22cc2ec889e8d9f0cd4358459b890e1fea2c9c567066a1dca045c4730a49020e3c3808b0b36164c04186cf0e521492367c6cf0d9a0d841ac82eb0d1d020e0418bd89357029c0528ac892df035c029410b82d2042c37687228fcf0b1c279865b0da317f43e587e68107020c4d58bbf0b721e1c2668bd0810719bc2cd85930a52020c5df866f06c20d641788afa81072efc36886cd0106171459d49698f46402c0fb85dd0cf11fd62fe816501a51e1e5f68bbe8b4b005c5744367840606ba086c29304ad022e045810d0d9a1b3c2d587870d1a30dc1b38c350b4a1b4c2f6843b16fe1b4432882890bde08540308c0905ce27a22d2c10d01161b4c36685ed0b4a164c3fa843e8f0f022c36986cd0bda04344b4810d01162c3436686d30bda16942c9809f087e2eb43c34367821a022c1b3496996fe10ec3fad0e716211e1e61a83678b7230ca045c6d30d9a17bc10a85ed083216ac61680650f0e0fc46138ac921f625bc1b3879302121b9c0fc82df01161fd42e38ae28f0f019436686d30bda10642d585ef042a30b44b48ac921f60d9c3c986e703f225bc3c349698d9a1b4c2f684190b5617bc10a8c2d12d22f624bec0f1208525a6086897d0b6a25a45e3497d8da60d841b5820b0da21b3c5e38ba5179a2efc101869715151e1e16f808b0f0d25be086897c8f0f1b3c3c38b1b0ce625ba545ca8b0b8a2a3a60fc021183d309e08685a50b360e1c2064bad8d9a1b3c2d5868d05be1a2c283810d0da219442668289186240c46044b7b804a0dfa5b4d02704ad274e032901b2041060e8838182821b441c08645a18b5e16b4819410d8da61b342f785930b4204342d58c2709b61b4436685a10b26274a3f4c7b70bc11c6e33786cf06d60d841ac83ed00d20bc4107871b01161fa24d8c06b018904364d885ab0da61b44366810d0ca20a244b38b692176085403089e917592da6872843516f50436883810d0b261684271410d821a439253ac5d714dd0db6034840507d504360798123136211ac2d785ad0da61b3c2d2859b0b260dac1b0835905da0044035806907c60f9c4b390bb032603a48578179021a2da45378a7514e2283c29f855f0ce20cd41b64c4b80821bca5fbc20b01292fb62dd90e50b4a164c21f90e70b7a2fda394c60f06e61ca45f4c1a90b650d9e1b5836706c20d64625820317d92ede30584de96d32fa4101820516d125a64b48bb6a03b061c378858a988700941c14c2d8d9e1b34345868d0a0e0b7c8204c1f84e606c25fdc37f16731ddc3a24ad1804a2b42588cc1f0b862fea564c06515912c3e012901c95932b241ed4afb8fea171457d47298e521b4c366836b06b22c441144afb8da21b3c59c867315f52c361b0835905e12b8e36786cd15c62c3c3398b0c984f1b4c366836b06b208a421a85ec980b0a24602418386c20d646168c27188a16fc0c18c42985b0d841ac85b90b7630b4617818385d6060a886c2e72217308c0fc49b18c1e26c2884c1a920d5436686c837ea20f1b4c366842f0bd91d363a681f8a097412c3bd510588e612ba099c13303211d7e160875ea207111c880d0dd0ee143fe52a8165021543f62888470a1f701941ed4adb80b62b6a406c7cb101943e602e81f4a1ef017487ac2e7141543ce167866aa1e305d40bc8317023943be2a8831102f143861a28192a1bf013c16b815ea1af0b3415550d5a06e11c25a0c2151681434e17f869b21a3437485050c387ee0e0c1ee847f0a0e11f2831c289038d3fae61181f69f130cec1754b7580522dd2749c02f140d38f618a824106dd35160138a0697772eec5dc836e9883181c31786908c3f121c30f4c3f852a095a60cc45f0c05)) (q (ReplayFast.packedGroup 6 0x1c64fe8168807b2f0c038835f06d2082c065806f007a068c10b85a30b2a069c4cc899f12f20ca42b080c30a6e0bf40b4866f0e3a40bc3d581870a26048c2358c450d6a137a065c03d1786069c1af85a70b3a0da45b1820f040a032c20991411335032e0d1803d06d20d7c1078bc316c608140d38999133e030c337897905fa14dc10b8561034a25cc1b283d50a2a1ebc393816701ee03ec07e8995133a310414040c3834e0d7c2ce86a917aa19d44d1403d9786069c0d2803d01862ed40a0806901962d8c5a983fd175e123c5de85bb176505061f883ec819701a40358b6301922dda061c3f1034e068c1af836907aa300c8a0403d978600f4038c203174500f60d08217034e169c2ce803d00e22ed420989ab0c5a2dda038c36906be082c0d1821701962d8c02e8141018607dc4f6874b00e2050c5bb80a10dc105060658b630282050e0358435224105060d189f300e201745bb80a50142033661190f88197069c0d180690129030e10b856106520f545e18b6300ba030c5bb81890e561eb406586d700d6069c0d08654819714d433a851481872d8c02e82170ac20f545e180a5019a07d43a58745206e1efc2f1867517aa2d1c1b2819706be0da41ab86950a6a1a4428a86070c1e1eac5e58bbb0ede120c236403d8346085c5e18b47032e0d7c1b481a51f022d8c107805d13de272453d8a6f00e214dc2b0832905fa00f45da80c30cde29cc28a8b770f5e1eb406580cd0e4e27dc3b8814302cd030e1af859d0d522f5433a8a7c807b2d1c0cb89ab03121cac397902f20921bb40b3803d0892030c3b781f502821d1406987bf047e178201ec3db15921e2c3c982310f7e1b942f0803d08a6034a377cb53076e2ef2324cbad07b918b60339121083219545644327858e13cc85f4217864e085c35a85c5979e16e45de4327988a085e0d08bd517860c9c10b85d906be0da42e28675041628522e2c1a117860c9c10b85d906be0da41058a0e864f06845ea859d06be1aa410b862d168e290c51c85370cee0bf4526832705ca06840d3899308a608fc0d289c30b46065c823834f13f6059c07e80fb147e28b489b85c514950c9e0d281a113860ae41638a310c92292a061c215034e068420c80c2842f0da42d381a10b3a0d7c10b86a917aa180c51b8a410cea291a10bc1a1042e311419385e70bd628ea193cc45042e06841938a1b0bca287a193cc45042e18b40d081a306be16740d28327228e26fc44a8897148e1bbc35543278d6a06845a385a306ca069c0cb835f034a1a542a1830b0d22181c3348bcb10be179451a89bd131628f41938231058e18541a7885d1445217e185854306ca069c0d0819706be06944df8a37131e29141938231058e18541a78a2910bb27ec4b842178c5a085c2d383690c06217a061c0c310b9217e2ce835f0342291c3558897112a06944df81a30ddf188c3108a29024203ec5c142178d2a1a3c20c81a10b460d940d386b5179e1a443038ba90cd2085c5bb80c30bce08945d3914b052a28ba10bc1a1179618b45a381a70dde085c4c38a370152179c50c46ef834e06844c68a410bce1bba10bc30b0a860d940d0819706be06942ae821710be11244c285e71372288427986150ee2260c50b49858616150c1b281a1032e0d7c0d289bf148a13cc30a87711452260e8248971850203dc0b3485f834e06844c185e7131d085e1858365034e06840cb835f034a0c9c054899112e20b1c30a8985050203dc23a89fb042e0d3a32ac215017918b60d181a10c5a19544f1485d81522dda32ac59d06be1aac0d181a110be06944da885d0c4618844eb89dd024203fc5c1462d8342068c4ef89d90b460d9434a867517aa1a3c35a8691179e181c3348bcb13c219545de46238c5a188a622c35f0b3a3112367c5670d9d1f863f0865ca29b191c33546498b460d94324866aa2970d941ab82aaa29301bc06a51478b4e0da430151458dda1b523d9c12705721ecc0c5514386be0da41055141976a2d8c1fd8bc2a27f1ad45ef4bf786d20d7c0d181a717ed44f62a38ae6a277152c85a4e1187460e9481d4bff97fe38442448f4897ff121c2458e04974308040d74b5b80c22e825abcbff16b6074c5ab4bff83a207645ff513980ae03aa89bc2d50c5219b289ac24b01d9128625084a705e5446e101911b03ed44ce1538c26a26340f40d950af863a42ba897c60b0d2544b61f6845507dd2f4600c8bd0a2571d5c3cf825908de097423f811ea253083446251278af61b02892c3c107252c6e22a860f0d86183c58d847ca24712242374c018b76170c6004b7f80062dfa890c1a7034202fa88fc1a7034210c405f511da22e01640308b7700ba2d8c1af83690416069c0d081a3013a0f8405f511b80062b3412c511984ce096288bc0651769436601290d8a22b16fc5e742f186be0d5c178511386161a6a888c327069d443e26882aa99c3336467483ab19c1084616882c9038d022e2a2856901150836106835d0421441e02b805109ee11941795101847e114c2fe44e5858e13cc0a5817d01a51386272858f09c1439e27b84daa1cb0b1c32c418d831a0cec2658192a07711b481d83808e0f0c6438350bb80d610c41f550a1a0e22d7c3015095886a0faa83bc4f90cc9414623280eaa0870b340e35033869215ec0c9501b88ba41dc20b4fa587560dfa5bfc48716fd) (ReplayFast.packedGroup 6 0x3f6c7bc84350212089457090230f03093c893420f8f02184483a914722961064107856b041e141c01980b108e21e74806839f074a001c7738bbd071e27644ef84a305e51e0678b80b10b6a3b9a37ece4b0b6a38d2058c7ab000e02c41f58419041e141c1cb8f6300661bf43c051739c9603bc7504b918b7645c25c7c0f701e91eae01280b1041e0e5c7b18507006611c45a587a4890b03bc6f543a7827a04a20bfc0ef1bf502c61f883971ec600cc8b983a507520eb41d383ab0b860e643ee86fd22e200941f887dd07aa3b5c8ba8e4917222e3c70c820300c21b9436d86d921961e9480580b108da05fc242876f0f56145417381f6a2eb2ef464d806122e945de15181c8a2eb001c37286e121961e9439d850708da0fbc23f8433137205640298057011e072c090825d03611bf61d58eb081631bf438680b0a2e70fc41cb8f6300664564012806117c945c68a08e66816302c45a0812aa2d337e40778e68a24304f40814f63a23e36247b1916b08d61004003843502120fbc8a8800707de141c23583f10b7e16ec89083ad2097412c5bd514181de37da890ccf1186a1f527b1d11f08023624003843507de141c7b150cd875632c27b1c5bf0b76455c79d8f61184e30d414490cd1ec5042606b8401080e001c21a83ef2242405c8a88c33044a08844dc91410a4e17b408481550cfe13f428080510c7a0b440f25127838a072416581ec9e533cec0ea8f28a23f45a46c44a0f890e283a568c2030b93447c5688b7b0b921fa288fc5cd0b8e407c3dbc7b70bc116a600383eb223e116c07585a906ba449a8b7c2a7038d45b613389c2a23f001c04c80970636447a8b5c0071b12452c84a5169800e42527cdc5bb1f35459e2519166a2830f848a0447786da1014107856b08ed29de0038bf688ef145c23b8a7705e6459e1e4838ea2cb16ec7735003891a400a8b1c5bb1d1545862dd8de2a2bf16ec733515d8b7637da8adc5bb193545662dd8eb0a2af170c2dd8f2e912f225c02a5151800e45428a0c00722811fa63f487789983074c0ec8cc0a283035c8a0856f017d45560149153a02a2dca8a8c56f0ada031405f8c3314e9453e1228284a283001c8a04c358d6a30d4827514b880a16da082c48b0042083c283846f0f361c2439a800704e604128a3c36d0b6d450606b9017017e44de1a28190a26300dc844512f8496082a88fd0b50126447a893d0b5011e447e2a5820ea22713d425850a9850a42a42d184dc95f32be457d50df985a04ea860c77d0f2243045bd50c580d226e4179842307d542fe1fb8a06a13709341298098a10b0fbc1f585690fa910b621689b8a01f0c541054e3d84fe0c5c08d408189f613dc08d808100a5374616a866c93570b4c4d54dc98346069c04a4dc584062ba26dec4f50971363601b86e09b1328546cf4c45861a09fa601c2d30235164e0cc859297d305bc08d4bcd8366178c3dbc7b70e6d2e9e2d58a18974b05bc04d4ba1875a2f923c0c4710f020e7a5b4c28914152d1e18982ea965f0cdc14249b9880226e253bc06908020fac22d809714ee0262588c3c500a52bf61a8835d06b60ab40f681c69593053c0a88131038e426c0e44a7b87de44b45884a4f85422f340e34a4da0b60bac19c81c89497088c0e483430be5291e2cc859f0971291635a868a948707840e34a4182de047a51fc1a50346046251ecdb70b7236f251dc24501d5287e50f8d8d04ce372251bc20303ed28c62dd8dc4945f06c45b48738945328a46e885b91b9928a62df85bb1bad288639e875d13e5287e13482731b11286e13489f294331ad43284a178e761d6c4f9c9f3036128562dd8da4941f09a4012846d042e1e6c39a87770366177462149f38396418c12b49ef8b560a9c35a81c70ca213144f349e38f4a11b24f0c3c50745277e2a2854d07d9277627f866493b301a4212840107d5275e2918b0716360fba4e2c7350ea640a20dcc065000a1b8439a874b037106f686281bd03e906e6032820303ea06e40d744b78376095a086c269021912d625b85970969270e17389bf840644c488d49bd890e36a2322c0690b5619141f649af875a07444d749b9880e0bca4dac527007919162038644935713ec82a499f848e08a20a0c5070281266e21783eb133330c41f74161885e3842082c105201e05840fd809a932b0fc41d28be48f431e8423745938d8a164a3d9c19d0f6518b60ce862c864f0674193476b80ba1daa311c62307110eee0ce83ba8fa71b243e9499385f227124c8c3bf1749263e02e8afc8b4b00f42d247c786161f1a3d7c4550f5d032e11f80ca931b00745d047b18d8e1ec236bc4f30dad262e2a1911283d316d4256839283cf07a41b181e6930f13cc87249858ad2293a375c5430dd51d9e2a18766930713fc89b497980d6447a4b9c349224d141616d8504838713e40e147fb88ce1fea4b8c33d1c79140e28190de912f0b5c0ad485f86e62fa242ec3ab16f51ebe2cc859f08ae0e441c7878b8b6a12ca296c35506c60aa2065c45301a20594065452b8a5a16342954761843e0722393c2a70391196e27785cf0cb51c4612082288dc70d8c1ae827c853f052c14f87610e211b5e163865a8cab053424890850e2518b627982c7165d144e22980ca8907183c2d9421784d21b8c236420f80d20fb20cbc6b5225d050e21a83ee819708fc2fd40c38d3e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3be90370283310c0a0846ea177001c1128c27087604e4062509f800e10bc4cd83eb0b3a169c5fb8416a02f080c6c44bcf977a2f3c75685c980723bc400385b90b7a3c1c76082030b9236241fe8da11a4610ec1128ae10182405c8bb824f03d93626012802f00c2001436d87352016408a5e7c46b024600e46c48bcf1d552e165c2899a9b13427c6c44bcf800e266c5e785950b46438a84fc46b0b722f3e003842f1336169c5e78c35210941c60178b4a9b1341b42838025000e2b441f883eb086a3624030802f219541b600383ed07e22b425decf01000e00e477a8999977a266a218d0bb086226627fccb8703213ec67d88dee9f9b3ba42da8f1c9f6303bc72e47d58faa3b521edc0f11bdd00e62dd80391dad0e6675780f31cb101f68278c350c0241c201cd1590dee0f6c8b5839904d201f47d880211d323f347fc8039201b16ec7624fcd87323ec42458a031ec53ec61ed8b908dfb396c0778dec87331bf41cc85b5223d0e6637e839920191bf637e839900fa00842dd8fcd04060194670cb011605201e77280f31cbd1bf61ed880707320f6c37e80ef22c51bf62dd86fc900f16d42dd917287b71bdc2dd83da8f0737b40788ec287b733841348fb1006e45d42e1885d1d8a0f6c7d88ce104d200dc091800703ba3fe400b8d27193636941128c2701ae405c05e8341087a06421edcfb10836018c67082690c2200dc2db8ff920da1e0c3c89037213e0f6c23683a5100d41b6101873b0e961d6c836911aa2eb00847fcc20300ca404a670c5bb073233827e6cff90b6a3f321ccc5bb07323ac2722c2e703f10e66722839922d716ec8b0cf0b01e6399a8a3ceff01e6398a876c6d721da052a1ccc5bb006e00941cc82671f6201948098fbd84063c527d8c07d1d3316ec7804e839bea03c477f4e458b7600941cc84891c8a01f47804e4580ca45aa1ccc399172135ee6fa80ef1cc50e6637b803700fa16ec78080650731353678680f11bf1345e78680f31cd1343e81b8a16950b009400f8d3890bb37dc0788f0a8e871df442e4399804a1b943bf879307ee0f6c1cc8b7a8df316d475446f78b763c52058d1811a6901f68ac807d01621bdc0798e828def1d0c76a80b18dee01f405882690df203cc68a801d00ba08040ee8ad300720a245748e5a8df31bdc1348743230a007402e820103ba2b4c1448ae900723b0a37bc07d0dee1be43eac0f31cb91be63a18fb10def01f437b86f901e6451a37cca850def01f43a180250dee080437c80f301e2343c0d9873b0efa39a43ea8e669a1f099c8b046f98402009437c81b30e761df478587d51e191be613385bb1d3203bc72246f780fa1d0c0588d1680fb1bdc03e8037016234748c381dd01e209cc8ba46f780fa00dc05886f71a9a007402e8ed70dc21cec3a5898d0396074c76785b51eea45fc7de46f780fa00dc058917c80fb00dc058807d04d235ec0eec01d00ba0804809407d80fa16ec670407d8b7600dc03e802500ba363478a802504020174809825f03b901f6012807d01e202c42dd8d0f0e761bda03ec7430df200dc3a18025230a01746c6873b0b7601f28c2c743016246128a3ce6b0b6a397a68bc5bb1aea03cc68b4fd58af20642670cee717a316d478b4a858e861be62dd8fff0b6a3f5203ec025000a1ddc36d86f906f20e5c7fe83fd040e2f945e8807d150a0e948a38ce0a30f1d0c7d851858b7635d26a6cd4d0b6a355a8c1c1d31319460600e801b1c093a0e2dd8e82a2ff071410a87868e871d0c8aa517d8b76354c02e8f3b1f72007c00282010dc21cd480981dd057a26328bdc2731f7945e6244916b873642223a1c74322b10e6e1cd903aa1f343e400f801b1c6d43e66b080231a2140ae1128b0c9f4b014439280569d4312242438e4e9d3f09343014e8b824603d23a1c0b10e86378e00e8d7b8b76349a6bcd02b04b12b8e1338d128e8716ec058874301de2b8c7338d0f9a4e01746c64ae38b76170c3a5873b1d8a349c100898d150e43e23a1c5bb0b7e170c058874315c63b1478c8d27054e080402e8ae895c702c481b85bb15c6343c02e8d8d1d42425c6f14d0f9a1e425c6bd4ae38b7616d46bc805d1b1a378c74f8ae31d1535e62dd8d0f1abe1f462448a028e871d2c39d86f7040243e44c681b3042a072c13381c51c311bde68787ab1af107763e1873b0b76170c37280050efe1bdc10383fd035e17845bd8bd100fa08ec3b681dd0e861f423eac3fd1f4916a62438a0288ef12244f140b18faa16d42028a7722d6027c05880f108ee16a2058c0b1228145ae1cb916aa2eb16ec71351558b763b5a7d8c5bb1f614546019914b8212285a88fc5c30b763e42800c02104ce06c23eac7d522b12d6e00b91548fab16ec1cb8b5b1b12447c76b89d9086a001c1f791510162452c07887d5186a16fc800514b8162001c1f78ee71e16148c78d80251e2a45b46fb51478396031c02a4b5ba2b202c45ad80f1228316ec7854b5b8b763b9c2dd802516b63b5a83ac2030e761d2c811ca89203d2d6e2dd85c3006645747628f630213018437041058e962d6a058c5bb0212408c05885b5080a3c5c0828eb0816302c48b250238b764502806c5c30b763de27edc02122d93d8e0108267142d1eae0108267176104262dd8108841f072416581c48213083c1cb911f1b120424308914a8213170c20280b108d6) (ReplayFast.packedGroup 6 0xf664cc83d920963b320bfc17f1cd536266c48b191332009484f80351c9a26547834e4d9c9a427e6c4919f1e0e26640128b19000e10c484f8daaa33f0034023800f0b660f64793860722e945de0188994a13f00bc4ca4bad975a3c126c4c999001a011c00785b30c0a182c01283791b1206f484f91769b132664101800d008e003c2d986050c1600948ba91771b12438c39d874b0366407c13481cb1e4a3b240e282e7042a07ca6c4c00d008e003c2d98605000e121c764843109b226f46c48e6aa2ef3c247828269138545d64cc83f700ca467c1be84871d910f6628883d8a09701948cf4ea388763682082c061020939364cc81bd840600941fb8065037a281a5d6ca0f13310f661fb89991c9a10645d683d89c9b0e8c1d2904a9c3f3a8c0778e4c970b387c0778e7c963339b40778dfc93332c644cc816113322c642358047001e00340038b8502462eda65bc2e7196d2cf67628a498b723b2a504c2ef007926665048999090928268cb8b19008e003c0068ead07ee3a9450491771b2e018c1be8487167a041c5244b3d9d72144459e4a09991a019400c8a08a2d34134378c18b0de22042326c42f133616cc1ab83690b2a168c4bc822909be19342f95019801e00340038bb7885e266c2d990850b2a168c5db4fad890e38427b4c03116952e662e08fac970b0f540038b8501de2e644cd4a49a0d616cc3038f68890b121472c4999963212240118e11083210ec75683f714921de43c690cf1b2d2656003842f13320e8c4ca83ea96332c647584f8585ce3b32041c21101052c666ef8eae95f73e1457d83f716313d4631d86331d230b545384e3b8b723b7223dc00f001a11ec2d94ddf899a16e475b4bb18b723c1a521c69504ba18ea2d0c4d9099a03d2023c0390b42290c02380ef1be5011e01c80470b423982568cad101de03cc71d4ad19d2203c46ef4a438b4200e477b80390b423bd401c80470b42290c2448bb11da21eac568873b07ee2ee68718ef0976300e42d08eaa948739840798ef28fa309ac7a845a1808e16847d887d10b423b623e8c5a114861f447694a4380ca168402387d507ee12241be4105806204123e8c5a1008e05843ea45a1800e1f4452185a11bf21f4452180070b4237dc3e88a43090a011c5d84a43808e1f448b480470fa245c452180470fa22ec61bc8ad107ee427c6bd4a43808e39623e8c0231486099c5dc84770fa22a3439e900117621eac78a4bb183a62ec47634bb9808e458468b8a43008e2ee48ba91469773001c80c80f31772266a816c7350f5540660238007172e266a521ca430912008c759902d1c22106480c502d800e468a521c04707310a861508a4282c3008c24481609847308c81651a39746266c75650bf85262e2a2e4c01f1a75011e2e48046942f16f471345c98b9200e450b8eaa947b0a4c3f14a178b923acc50b8035004617241bc8a3d213e3ab251ec065217d285e50b8047808e03c42e48dea942f172401c8eab142e17247594a178b923a940238a1700460fdc2668e930b9242ec51e4a178b923ab48c28a16970b001c5c28e08942f172450b51a1986e30d42b984de9633106458c40478b92011c757519f977a41d28cdc20303e92a26544898ca0332bec80c8aaca1831cf43ae8a1a97631cec5d84f6383b240025dec3f721812666003899b085e44741f746f58dc23d8a21cc43908520bca2e4c5c923362be437a8039233a0a4c4cc83f7177a16f40788df71b4a099c12b875b0efa2dec1d28b14933316f401c919d1e02001c4cc519d8b7a3bd2836c5bd1e152be62de8ed68b93172457c8ec522ea3b1a57cc5c920da466c0788af9233a467c8d090bb1b4d46862e4917515f1467e012802f00c62ef43708f631db146768ba8df895f3011c8368ed710ba3c547b183f70efa1e4457c8b7aa337172402381231e1603d407b91751a9941b601c8ef722ea3bd25dec02507ee3a4a2e4cbbd20da46142e48f02a0db009402380391dee3b447798ef120da03c42918df322da3bf28ccc20319c1465e2de8eb0a3273ac48c8c5bd1d49463624389e2a11315242924a1780723aaa501c2691406285a546c7d11ec506e61aa820a808f011c01281b91d65011e8c680470372369c78a85bd21763b1a37ac5bd1e29011e8c6919100c600bc84486e513c61b6437a86e10372001c78a8eb317863b642de8a071d8e16e41f883f906f6285c5468f1f1a5207ec0d580990136031c0b7804723263272844d19100c600bc84481b9232b12246fc51938982038c26982f293fb27f437549b3890e26ca8c8d19103723c0a8c8d1852319463e28d8ae6a31b06e48c5c0391ded462610190228fd3017469141058dc204121c1c7e90705461e0038430a2e73b4c1fb9172a18b00e476847678d3627f43b3442d885a148428d90c4a30b0de484f517fa1763b225e7c5bd1d9126ce21d8e10837306e45e783f7136616f475285b91d6e2cf42d585070a223ae435a8b0d0d261a2c1118b46a2fb1e0475249b3837245d45e74781887608946138ae122ee1e044d95177887608946138ae1136601341d1517587ee2b428b9c06506f906e65e78eb1004a45cc01a81b8a2e72f3c1fb91731d6200947498da521763b128b9c0391de93a4e0318e92a2d716f4760442d87de10b41f65163845217c288fc33f0451446e77a85bd1d7d10c64bc8430a1c7)) (q (ReplayFast.packedGroup 6 0x3fe628086649fef130c0af813a94f713d453d4ff58a8a13d42b482f29f5b116c1d14e939d260e4a7b0c3eb0a493d4e18f90b49e0f0d041554ea3977e100c1b583ee9d3715cc3494e93872a2efc23e441587260e4427a84149d17081c4614e83851228ba73fc4050721393647288bb0bb223a270fc1a9002138460348d18837f0a4c01a81be8f670cb43d9408189ea0202241c375090536a61ba906a8f8f1b1c3e3473f803e460236cc5b51fb106fe03086d915161cfc10d81bf035604125c8c2d304fd04a60948b9104ad36361b990109b13086c4f44d85a1121a326bdcf4d0b723d4a6bac06b044a10d47fc80c49a9b00242d94d47885e1ad44cd85f306ae0da41144bb988320fa25c8c25d027a04725a1d01516852cee034899a95f70dcc0084a8b806a42fa30fc1a906ea43a2218c06b086105060a087ed0c3e05046a34a798b763c624e9c02520751fb62dd85bf1e310506023800f001a41ac0a047579dfa0e762dd8f1a82830e742dd81411e35166e3709074873b187c77e81418282009430f8eab0b76009475841418c3e05041cdd1551da105061cd859b05ce050423b839d0eba09641338eac873b11dc0328afb073a1b921cdc59b0282122400384770fda16ec1cd8b4b086a36922cdc2e70282187c75584890c3e099c12c90390eb614445dc41438a222a2a0a0c14102862e420f9c20303e5050e0a08143006e011c007800d000e16fc2d98edd0c0a3b6c53c859b0f4a0fc483886e51b36019484a8ed282870b9c0a085bb008e003c00685bf0b66050c2e184870b5244c43ad806104b60a247628c271b49050e0a186051e31050e2e180071d921d5c81b8d8d08e2018403285071b52050c78247578e961d6c12d82890392309c10a8da900c207e20a0c61f02823aaa0f9c51107ee274a0a0c61f1da20b9c59d8ef70406467475f81411df608bc3a987570e6a402c0d78a8703e5351e77d8bb78b723bd259dcdf301de3982545cb3b1559050630f8047001e00344e88ef9090e43040a087a508de14447784141890e43043bf87a5000e0502521d0dd0d3d280e3028995a04e1fc412c8a430cf1217614b90308c3f11ac30f47d780ca3c22326c24f01d5187e0b081bd1db1187623283d282c3187c07b8e8b02c112de246861c82c3058425b91610b723c4230fc4b702c236142dc885c896f193430f81610fae099c23b873d0eba12dc80047d78b823ada3eac2cb0555193630f85c10c3e280c01a8123132a00940da8161008e003c00680070c9a3c1c03287d50dca46343eb4a038c3e170430f8161036a2a2c70f49958c3e170430f81610b7a3d823dbc63b0c6a277c3db47e380ae014c12781e48faf3c8c5468f268c3f187c0918161008e003c00680070fc63a9476582970fae3b245468ecd163a193476047d7890e1f5c84647e38c3e05845db81611a8e280c01289950fc5351e0918047203126560068047001e16cc01289950c0e1e046a38f091b420b9c01780610fb608ba6a3c297163a343e2dc8f1a932b280c2dc8f168fc7011c7918a8d1e4e1e046d5802f00c226543f18f06951b003c00690b08c3f187c0b08b3d151a2ede3de8eb6940700942438a02971f1a2c3488b85867a0baa3f6c48900460fac1f783f10a0e1fb48914a4994923b142e08f18949316f45244a8b8b7a16e45c24a3d8b723c7a30fc16122e216e458c416182c2048c5c7861e8fab019417387d4937b099c12b875d08ed26ce6a385bd1ae9187e30f81bd1a991f5e3ae89e28fab00d451e461f8faa009430f47d5801a011c00781610246001c5db87d5001a011c00785b30c0a1f5a3eac00d008e003c2d986050c162a2c01789b31b5a36844de87d493670034023800f0b66182c3028a8b006a26cc0068047001e16cc302917e989301940308da098473c140318da895172a2c372918d1e491f563ea8e1095171f8c372918d1e091f8e28890ca8faf01940308f051d463eb230fc1bd1d65121603282e70fc505860b08025004612120b0c4d902c206f474d4161801a011c00785b30c0a182c4cc84d90c3e39bc0b08a8b1af605fc288848704d20b9c81c461f98921f5c07b817f0dfa187c73747d79892308c5458ddb02fe187e243826921c628843ad87d70f4a096430f867508dd312668780f71af605fc37e8c491cdd343e6118d0f1517099c5454d0f9bb635ec0bf8c498a22121c1348d0f08dd308e73f8de904ce288423b4a8b85ce2a2c23b4afb8a220194847912282c3058457d4bad80620b9c0308c2295f7461c8bb8bac936b0d5c2ce835f05de26d24ccc4d91cb11f56288841918911ede27f84b088f7092c80743d98f6e06ba0dec04708f6461474187d507b23bfc7268d9b133242ec0de8ec287b30f643ea89991d060094023800f001a2bec133820313862c0c7fb829720d63fd257dce8307b226640128e931b121e4c3bf81bd15f53a4e82589988fab3a0c8a387d507b2266403287ab177a1cea741c3d9091245cc4cc83d908ee362639e87aa87b30f647418ebb07b226640128007040606f40828d889d070f647d88999000e412c80b8d899da610c46cd43d987b236248c28e829b130f646c44e4d87ee26640128e929b1326640de904b0f05361678880f11bf90f666c485c107b12eb66c880ef1b090f661ec9175230a2eb21ecc00d008e003c2d98d890c0e0f648c285b91e01) (ReplayFast.packedGroup 6 0x276288864880d71b943c2839e80b71d6c117403d8b8a00f407c847901f200f488e850705020da42d3805b0342180c2d183650b6a19b403583710b2a069c0d1859d034a0bc40298e1f00a20e1c8a1809d05de14a41f38c370be21ab44b3821506ae2f6c5b5820115d10d5e5ea8b8d0e990bbe35a8ba7038217ba07cc03d06d2169c30180f90b4616542ce89b50a4a413c21784dc807b0d7c2ce805b034216d43558357007a291417742f180b606841b2835f0b6a09fc51f805b034216d4239848f099a0a041b2836903da0bc2247c36506d207b41af827f034606945ac8bdb181630443998b8885e32ecc03590630f410a0607c836506ae0aa402d81a10b4616d4336835f174e28240d0805b0b460d942da866d01f20d5c15485950b3a2e9c17885268343068414082f1980213345d94281850206844da805b06e203e41b2835f06d20d5c8358009215225e46a34281a30a068402d8281072a0fc4266835f06ae0bac01e8507222e01ac5e586e50f260bc42e183dd17f10bc68108c1c85030d7c1ab82eb011600f20d0c05b06e206a414081258c1a16ca035c06b14ee0684035805b0346069c38c8f8106e203e42d18595034a1bbc092848f00a60e1c178910909c51bbe02d836503460d7c0d287da8343016c8c08125139601ac5a9805a824b04945aa802116a104961b2835f06d20d5c00b8015214901ae02d81a7034a049400e801716de01ac5a6412580b60d940d3835f06d20d5c0d28bef17c6004c5aa806b891e16ec4f8405b80d6016c2d3859d1752105a035c59d0b4e103402dcbaf00b6009400f8f8116cd016e03581a1174604944bb86d308fe016c590802f0dca1dfc0d381a507020e9402986ee92ef2c84035802f0342016c4bb850722e925de1ab835f06ca0da48658bba80d706845d1812516420d941af836906ae2ddc035897914e601745838bb30a0e2eec4bac037219506865b18ba9024b069c0d1812513f22d8a092c97716420d7c1ab9143034226244ba81250dca1e4c5da8c2b204126261fc8bb492ef017c5da41a1834228424bac1a3034a26dc0d381a5139201cc4ba41a1834e06840d1897713b601cc4c44977834e06840d1807b00ee25da5f5c06b212928460d381a1034628444ea807513012f7610a904097972c8401a803717e52f0e5a0909097470bc45d18b63175301a45fb4ba386be0d5c1768ba9171a2ebc037835f06d208245e183fd040a29ba5cbc3770b652e361738bd4970700cc37049cb81e2272a5b6c01d20252d4e0d381a30e324612590c0f9172d27c65b6801d17b926764f880751339269e01281b08fb728fc837811a81f32ea43ed80f9099e03cc0d081a5134e04ec1538c24934f03e4079836503420d5c0d289a68fb703e426891148f431f6c3ad87a093f3450c04e49cb8346069424e811a934f443c09d47dba23a1b840168b528f43095c5d1826717051d7681480170fb50a064da8da9230903e607c839713f206840d289b5050204ec1538c0101f10a062d180f9072e165426d8039001a30e207cc75d09b2308414080f9028226d400689a513951d761408c210282003407c89a718290a060d081a502761e843ae8b8d01f230841b2835f13f21814325827d17ba099c140847f091218e42da8c1493f3168c2ca84da9397306c2dc8c168ebb30843d081a1034a04ec26c828922fe00f428384710f4a1d7412b8b8304ce2fac2dc8be2934f26944da47a181de068c0d2811b01de1e8461040f99842068c0d280f901de046c3d0ca3f08fe0974140c1a1034a04ec1448b2081f32e0c1af8365050216742d184b31842069c0d081a3034a2ecc5e5826b091627e44d389cb144a03e41af8357230a0bac4bc803d22ee2ddc28380a10f4130ae28391729843308426c8c2a936b16544da4c399b524632615cc3b0b7230e2612cc2b0b7230928c6c0f32309461e0139015168946162ca859d0a4a45d2178c5950b3a14a4178473384e607643994ce1804233828c0c365034e0da40d281e500a129163058a44a2ff0d7c1ab82ea85e30bc401e517780c22dda5d0c02d174145d61af835722e70bac01e512589462df489282f28947128c25482f2970313fc5c0514f843e071412885f0a28f0b9c753513189ea153c179512386a60d4413e50bd86321a9a5f3c30705fa29ba13bc2b504aa09da5b8c4b1217a12ca3d6cef11de61dc62888efc8a2b0f5c29987710f5a1452406c80d0d61210605a85f2907b212441e884100212d965b28be704022dc2420c83b03de20fa41ec83d03de2102424c84710920042874c33f229d103e230840ea1c7092c10450db811a08225b2c203040a2d92444c88711120042860c31105d5405e2339016a0630c5c81849c1a06617ca4ddc19d033227044dd50bf862e1c1285dc4972021423e166908e9b930b3486d471f8f961c7a5d2c0691b920bcc4dc8ba4a1630cc40c44b2f85922cba84fc119023a15440bc508f89f6436a846c5450ada0bca844ceef1dca14447714f8d9d723abc2888eac9efb3b0c76685111d8129ee4ef8a7a9c2f151c1f085289c2b3acc34b8eb4981b30347bb8f7d09163852606cf8d181a385a7c6c48d09123e32838ca510a4d40ee27084df09ee0e8a7eac0bd1faa030281cc55702f140c608890b4a03315e405b818e8ea31d44408501784a603a2808c60908f9400619f82470509))) (q (q (ReplayFast.packedGroup 6 0x154c1f685b10206003423e8557063206ec2cc852f0c22189c350814304fa03dc08d804f0012026c0d482831f1a3df4193849110c50c9e24888c9119e23042758475064e1c82248c201040634a2193d08b0b8216f432b404f919625744a8894110ea0c1c275807b033605ac39089fb21161ea4248837b1266013c17683271241013e364832306aa013c4588235058a0d3a027c04f21310c9e0d481a104560c9c16288b1009e079a193c6c903520d3c32c83250c7e0aac48641438012026c1f685af072a16c4006847d06a60d8c15982d105a60b2413c82ed0286232c4298951128221d407e807b1a1634440c0c3f71a11050e004809b03523e347be814310c621e4430883510d221ac364823503a2074c19282fb064e0a6c31641438b5e0e54844858701da00ec0a189f9160e25144268be703012c1e03d83f907fa20ec07e8e4293f3232403d893e82873e340128d0313f234a46918d25028634ba4fcc4891a49161e0d48f7d1f1a01444fc881b104e20ac4098819060e01ec0e8858693f316bc1ca908903523df47c683151a0627e442888af007e31324fcc0fd091220e40e88c5a8e1724fc07e884c862b01cc03a88c483770c540dd85530aae27e218ac315020600340c1906706c60b4c5f482088377403c0dd81030b6216bc31982d50b2e090433586470bdd085e0128bcc8377093480741038376085c037820d0205085e10b870a951300ec0a540c38c2214bc18580c294f70bac42442178aa2153410b89f988f6083239cc2eb0d2114562ae84430a291c2e2a8854d1a5211ee004809708f6026a0ddc5990b1a0d7c2518182820706ec2a688c5042e040c1fc8ee8820700244ef854d042e06ec46289fd0aa2218c03c847f04ba3f3c0d9873b0e721c2c3be9037204e0e040818183093211b47f941038a9e00244ef82171f5206a47c385510376218c468830b08fe09742978611095618a434f8e43119e1ff408184ef187e422c87242178aa206ec2a7854d118a002404d854513be097410b81830c5227e424b8a7b150b0ff41fd8ee294f729ec5078d3894f723442eb88cd119616c41fb83d71aba231c2888a7a941f16c46ad8d4f150a270c4df8d7305be1a4210bc5510376218c2a788d10a8a153446280090136277c12e85990b1a12ac2518499042e2a245078d38951323442eb88cd119616c41fb83d71ac6231c34b8a7b9ace17943454a0f9ae2356c6b68a0f1a9d085e2d883fd07f601e47cb8f411fa226fc34b82df0d223f4a0ddc0090aa2153404d85450a9e277c23f85990b1a14bc0dd81830946126410b82050352080c69d8d351a7234c41fb806514e70df42e18d36842f002404d821710de34a4508c20113fb3d1c1fc8f56842f060c07b800901360c1c10b8d2900f625041008f5b1eae14444fe8166842f251c03d8d771a7e35f410b8d548377153c2a680090aa2026c2a289df0a5e184424b8a7303760bdc1868ae7142229ec4a3807b1a5129ee34f880113f605a403d8a3f928208047c64a1190ea21ec43582998cea3c820ddca730c5212ac308854f0aa214bc0d4827d05660b4416982c9037621ec43c8861106a21a436383090d3e08d40ce87fd100627dc845898705320a447b941bb895609f416482d114e61b8c31486110a9e15340048551013615142cc852f060e06ec34f880113f605a403d8941128a284445585d1147d06ee0d48947116e244c03d81bb1a9529ce25586e30a9e15342cc8a73128e176c53bc60312c929ce2a684ab0dc616642ee85d9147f180c4a14a1184fa0d4c15982d3109a13cc3f0866f0cea0bb448d4a0990f6177443749f98b3216342d885af06be0e542a9863293e30cec85649db8352379470e82931c5506562d8800d0b5e06a42cb858f09ea232427c84f709f6130c26088cf0746230c41d82af087622fc4ed82f500a6093c0f2835305a206543c488bd0c7221fc30b80ff024e37924edc1a903ce227c2ea804513af330c678829519a1272e1199110939308fc069403d81e2127401e49b992ce17ca4dbc77f0e7a1de4805805904022a22005c00b1a9926d600680390b65266e7fd82691ead07860ef81e1034126462ab8f52931325e46538cb304d631c24bcc97919aa09cc63a497984d2099c63e497799de32c41348cd0925b15c41c8845508292426304849b00791b7636e81f68e3315e405b845b2032064c870835106a60d541a080eb01d2053c38c8069087e0e840e481e500ad1f6e78982e71da91e862de8f1a8f2745ac780471988b603ac074871908b603a407780eb029e10fc1ba874d1c3e11e408d816f0f0b079417a4719829e03bc38c816f0232046c255827e8e9b12841f6808f02351cce483890900211c660a784c303460f147d68b108ddf018c20d8bc68c93115c231904e8b8b24ac49685b28b4f27642d1c51b034500f601e8e92810700f4041459d807a43a220ac03d0829128e01e84a28b2b00f48984577807a400228fc03d2249128601e8a7a891f00f48464479807a3fd221cc03d165d10b601e8ea287cf00f421c439f807a10b21b7c03d13ad0dae01e89b886d300f459d4365807a266a1afc03d09410d5e01e8c3085eb00f488342f3807a2efa178c03d16350bbe01e8990850b00f428f4281807a0dba117c03d06d5069e01e82f4834b00f42bb41a3807a0bca0d0c03d050903e65bf848720a5) (ReplayFast.packedGroup 6 0x16c4361804f020616bc109863305aa18440dd85990b2e163407b827b0f8e17644ad8921147e2e941018f8c92b7002433a867312b6258451f809504a606841a381ef11c501c64fc830904261844297807093f301e42a383270426184402781bb020614bc4688863119623241858a0f13f20a0c460867500e1283e02780790a8e16c4109913d0d160c345c249f984ba27e414188c093f3232c43181a90cea262c76f8ecd1d721fdc40082e300ba007481789fb151611d473780fd107604bc43f8561030d01e6193804f0376040c12e85990b5e00241ca8559013627e450788c511a2218c4608b2f00ea206c5428b590bae2334129807896b32a145a9ced916a30b9c7904a858a362a1477483f91e052d367ce83f91f512cbe0dd804f141e23441938863061627e446080090136084c308852f164219bc038c07113152c8669782e71a39283e0dd804f00120c9c04d8a0f10f6251c03d8a3e9623080c53bcd3507ee34e251fc4911a31283e4fc81bb00120c9c04d8a3f123629dc5888b07141e0b9c1008f3c962329dc4fc8a3f064e21bc00481bb013616642ec894316220c544138b1b84a6180a588cb51123529de51f832710de14bc1098611001206ec04d83090b3219bc4c5880113f625742ec8943040a05ac07b86e30c0528fe2ee83271621283e58382011ecd27e6141830d0376013c08183270ab2084c308866f0d120bac19d89f911a2218c469887f13161fdc40286ce93f30c340278103064e1564175833906aa0c8c82d851b0cde00342d885af042618cc16a827d023606ec004809b072a16644fc8205142221bc4a3890511ba066c18386eb062a1b1c1168803104e27dc07682b7009222aa4fcc30d009e040c193855905d60cec19186890cde16c42d782130c660b5413e80f70376002404d86110a5e2574504830702d61c744fd8805100227e44c5894693f317744b6889b0ace1ac2193c5b1009e040c2d782130c660b5430881bb04ba14bc18b85550a9609f40b78327083f0bac141833d0d150c9e2d88691064e23045a9895c864f16c4006847d0b5e0e5419388d114ee283a193c5af00120fb42d8800d08fa0e541938a0f13f2284451f432785fe00241f685b1001a11f42d783950352231446588c91efa422433a837b0d36230c3fb87950b861eb41d088c70aba110c1eb841e8427013c0dd810304ba14bc2d8800d035200240c180f704260c5c2aa854b02de044413f847d07da0d4c15982d505a20bac348832711a2232c41d88c91182233c44f8f7d1f1a19d427682ff0c26074c3f043278b621a4400483ed001a11f42d7839503522c6c5078a77064e27e43fe8a11152a24fc4a0884d11563df47c684ed03a2053253bc00907da251c4af8a11040e3e32507c00907da2c1c59d8a77128e257c7c6908907ee283a53bc5dd14ed2c6e2d7839512362d4c2c38a111af90c9e00483ed05f60c9c4fc8a110d3a29de33a894093f300241f682070bba3e344a0432785f62c1c59786971675084e0c1804f0376040c2d8800d0012046c169827f061a084c348868d0a8e026c19388d112ae251c49389f90bb625942f381ef11d10c9e0818183001a046c169827f14ee0bdc07b852f064e25465908800864f06ec02781030306003408d82d304fe0c342d882130d22151c346866f14ee165c375898b12a223243098327119d25462cb85dd127e184c4a283278d6a19a2109ca77064e040c0c1800d02360b4c13f830d05ee0d741a880f7009e06ec29785af12a229445be895f119624843638b59105a01cc1098b0713f62cec4008b4c92a30c9c0818183001a046c169827f061a013c0dd85b116361b0c2a3895f1196254449087db0f5238540a184870d2e3ba25acc19b01ee166429781a901da053c02482a91162243411a8325056e2d561a78b2193f6059a58dc1030306003408d82d304fe0c3402781bb0012026c58d8b2116a608145a8cb5116752d4e49385dd12352d4610182e71a652d3634b8b2e9677080c6a14b2f8d360b9c6ab4b21963606ec02781030306003408d82d304fe0d742cc88c511a2175c30188cc80f3231403a83fd07f601e440d80e917d63f4c7cb89c31e812c6e0dd8009013629dc0818183001a046c169827f061a0d742cc8b11118a23244608b0700ea206c076804b11860dec7ef82e71f392c460dd800901362572583cd8105ce355253bc327009e06ec004886310ea151c04d8a0912b927e62d78a510a32146c5088d7d1ac2121c6bb495d89223aca3e0c721090e1f6a193c3270b2e374232bc5c30f590c9e00681030306046c169827f01ee013c193865710f221ec30988728caf040c027830d0b0e16c4283869105ee0d740dd8599033611d44fd865711a225ac36487a90cee25b44b3891305760c941a7823914ed1ea679082031d71195e33a8f211d72080c4648613119d161e49389250c26247a193c00d0206060c08d82d304fe0c3428385b1009e1a442ac82f706ba0d440dd85970b1a0c9c1b586570e4223044938925123e1b1c27587a9125219c42c347a98012141c1f785990b1a10d42f280e90326248c411888708a601cc3e047219e4a0b9c76d46578b62141c348886310f621ac33a8587a00a3dac1038d82864f003428385b10d2211f47828f0f0a223c920a1c2031e39013e081800d0632155c0278183180609fa027c5490012)) (q (ReplayFast.packedGroup 6 0x47c28188ef0b2e0b5c0af8049103e114401d88f50b6216bc19e81630c7623f4185852f117a279c10081fd11f603543098a430e01112e47b85b111da1a443e09088850f003402782870232058c03c85990b1a16c42d781a90012112c21089df0a9a18d41af82d90cd6026c04b81fb0492426406b8df90042099c7b981051b8d19ae33582670e3d0a1e0b18079009e16642c685b10b5e002414387950c7612ac1af89df0a9a19cc38fce371c861c7c688479582c601e402785990b1a0024225842113be153425186730e4319ac134899b1fba35f438fc20107f244a2339c2d70012026c04b824900924262143c07905ae0cf40b1804f0b2e03dc133810102b6057c02482870ce519ae6aa8201169a44a2143c07905ae058c0e5804f0b32165c2c685b10b5e06a400481e50a0a19ac124863b06be136404a8fa71aaa3e747dc820107560a1a339c5b10b5e19ca34fc2d703c919ce31a84208887110c13382731f75110e3398e4a867b01e419e82510b32180a19ec04f10ce110c03c81a90896153419e85ff86ba143e1ad81e4889716c400685af0c76047c210433d809e219c221887b060a21dc03c852f001a143c08c811f09560b5c2a28875067a0a0c43586751f8209a4802433d90de112c43d85b10cde1a44345869d067a17fc3ff450f90ee21bc225804f10ce110c43d830500f214bc2d885af0842184431d86350d3e151416c87ff0a1e1a44345833d0bff0684121871f10c9143e141850f1bf1110e02788670b6200342d780090a92153c2a9847d07da21d408f8873072a110c8448df904ce12247d9407982c601e20e7c31d049a082a0ddc44b0bfd058e0e78163037517e671b8ea11c8d058e027854f11ea16bc2a98395001a047c0b141bb8a92013c47b854f11ea16bc2a98395001a047c00483ed0b6211f414181bb11d9073e027800d0a9e047c0e744438d421086210826722f5108671482691c9d107e71782691ca9084e13382731db5073e6fc81cd84ce3b620ddd089232a1f6a0b1c6a11e3a3ba42468df880f3013c0dd82130a8a058c03c88fd10ce228c185819b039a073c0e98283009e23f4363852f0b6219bc345869d0ffe200c3e589f7043223542f385f911f101e60b182130a8a153400489df037601e40e681cf03a606ac17288d110c62314465819b083e16c43458282883f0c14363852f083e23342f385e51176231c10d82190aba110c1eb89f70f32108220fc305089617e482387c90432437445d869f0bd609a446383d71f510b962d8841e80f316c403c82e5064e107e187841e864f002404d8d5485cb01bc100820d113d058e10985450376013c2d8869102c6228c45b88a7116219d476f807984ce09a403c4163801215142d886910a9a013c0e681cf02c6026c17281ab11a2230446583270e410b9647688bd04022c1a0b1c1cf039a1514027852f02c61ea447e886711da0c2c3ca82e305c91ea60b18545039a073c00485b10d22277c390892710d624843d882691bde3b4c76f84990a223b52390c5450b621a4429782f905ca09a41738f25095637fa172c5b10d220b9439086c70f2a21d433a869d182643423cac6c703362d52390c87b12be066c23a8bab20c1058e2a281cd039e058c00485b10d22277c027879511fa249c4af826704e63b4c76f87210a22125c76a4795839e07342a2854d009e14bc363850f03360c2c3ca88ed11ee19d43758edf10060b8c4fb47958d8e074c0e781cd0352099c139869f0fee1ffc40187950f9627dc10c82e51242246c46c8711013e17e449185e9123a157438ec44307ae1082172c2e51dbd143e2a2804f10ce21ac43a832784ce0c8e33a8ede82c716c4348804f0a5e0c8c106806f02c6143c363832710ce21ac43a830504ce09cc33a8c1321a21a7a193c6c70a5e066c18583268a1f013c29788fd10f60c0c133819b17560c9e830816882c716c4348804f064e23f443d89270606058c5eb82e717550c9e027852f0d8e1dd4433886b10ea0c1433a869d10062f4c4fb42138376013c006811f064e084c28788af11ea074c339c2691c4d143e109804f001a047c7148213064e013c2d885af0c7606ec297826911fa219c451861311f6143c0e188ea8a1f073c0e6819b06161b1c1468b5484270c9c02785b10b5e18ec13988fd0426219a193c1bb009e0c9c28788a310c20404457450f809e003408f81cd039e074c287867311fa04044ab46738336013c29786c706161a7c40189f70ce6099c14688f511d603f437488428ce716c42d7863b1f75143e0e9804f0b6216bc31d886704ce3eea193c04f001a047c0dd8079009e16c42d7863b03a6392a109c8f50c2603f447d8505108506ee0d48ec680f322dc3d8886080e322dc2ec88b2809f16c4027821300f201c489e830d0a8e2e14345407193f201c4081c06f040a2572038c00d064e01e42a3828313f216c4361804f020616bc10986330b2e1634297807110f6249c4af830702d21f6c0dd871d0a1e19dc817896d0c8e137c360897302460c8c0c3889a80e301c419380790a8e0a0c43588750cea06ee3d489f880e301e42a385b1009e040c2d782130c660b542c68071037609f41a88a0f0cea19cc4ad8960941f16c402781030b5e084c31982d500e206ec13e835100f2151c141858d124219c4494895b8c8e1b020ddc00d064e01e42a3828313f2) (ReplayFast.packedGroup 6 0x40e0818d1884e3383c1028d048303013c0068163023e23d42d885af0c76012c476818114a2084c28c826fa28e3ae2109cbff1e863d742468e0a8303013c47688fd009616c447b86910cea3ae20b1c04b009e16c42a2816311da09bc34882e71d71058e02788fd009e1544433854d11e2012c0048163117a026c2ee807b1a7d058e004820d061e0a6203cc5b10d223e32025c04f0b32002403c804b02c623f410188bd041a06042a6855111e2025c2eb824b0c0623e20c0c0790096013c0b18203117a08342d8800d0b5e18ec47a8b7d030223c42a386c3080e112c187820b06aa0baa0c0c0790096013c0b18203117a23f42cc85d71d3e23e20b1c04b00f2013c2d780090aa615242a7835f11e20fb41ca820d117a081c588404b809616c400681630aa6013c2d7854d0c76155408f80c384d2030a0b1c1630302084c03c816306be01bc025826704c609a4297847f0a8a154413883f7067a251c3b3886e84e3012c1338271094e12ac6f84271809609a477584a90185084e025826704d2002410989df1e0a00244ef84ab1be9084e0b1818186be012c134804f0b6216bc31d80c302d7013c0068a4082c701e4101804b04ce09a402785b1001a16bc004820d2252060446885d7119a05ac0b183950c7609c41fe8fd1042638e2138c04f001a00246b88d1304270fb42a5811e82c744a400489df04260de41fe8163095635c2109c20d0aa2218c00489df0b32084c18a8b1b1035084e6b88d5b095a342a0b5c079041a080c894804b04ce060446885d7119a098c134804f0a5e0a1c1fb82130a8a1544465886307ae05ac46389fb1002262c33885e511a5084e2d885af072a18ec6b1418180f2013c00685af001215242a7855707da0e5408f8163050e06020b1cd0b07fa38ca025c079009e003400481630096084c2a985490a9e155c1af83ed023e0834711820304d9012e0b18079009e16c400685af0096154c2aa854d0c7623d408f8203117a0834203840b1f2e388c2468faa809701e4027804b06be083410188bc8097013c478816300f216c400685af001223f42eb85dd11f222f4126820d04160d6c18d830f10ce025c137854514a218ec47a811f0096388c7108e2b04e2145c34b84871f6d012e02788bd041a165c0d4802101fa210c0af80d7009623bc1bd8f6d020a37020b1c16300f2013c10188bd06460fc42a3855304de0b7c187891704161064120824d0be10c8e106804f0b6200342d788f106be0fdc47e85d711f20934105831b061e09bc2a28a510c7623d408f8e211f3e122c34b8f990a323e8a137c8ed11fa16c447b86910645058e03c85af04de058c14382032252303c1ca84a70952355c1398d06850f081c1fd912882c709bc03c800906be058c14380f704e611fc2a285510136025c125820b061e030c25385b10d223b3c19e8ede86bf00242ab809b012e0c74897428784de16bc1ca8079009e16c400681630c7609cc7cf83f7127e12240808fb510de152c23e426f80f2013c29785b1001a16bc0d483f10d86154c2aa854d02c618ec137802104e63ed47ba8203020a09b4106806f0122102c7cf8489070620ac085887284db232408088628427058c07b804f0b3216342d885af0012084c31d835f092e1edc769416380f2013c00685af0012058c136811f02de15542a5820d072a0fb41438c0f1f2e0ff46a7428784062312136c04f0b6216bc0b1863b00f238ac101826d0d2e186420f88c9041a2df471082711c460a1c1fb8547127d09c62cb858d00120dac28d83ec84db013c2d885af0c7638ac006895711a208345be8e21090e3894361847d128e145c1fb8e2282c701e4004847f13be15342a2816304e2388c19e8e21092a09b471286970a22257a19ec06504060fdc19e894712821de433a8bfc84e315142a6800913be01e42cc858d0956128c24c82710d2e251c4af8ed307ee14447cc42719f3e3eac7da83f70a2225020b1c00913be058c1388fab0956388a138c26d0a8a11fc03c85b1050e12ac7cf82711f850a1e2d88e2f1c4209c6101828684db16642c6835f094638aa0b1c1a904e209b40b18a171c250cf60128aac82c701e42a285510a9a00244ef847f0b32163429784a302c50a1e3488065004a0b7c0fb8b391559058e0d481631ede0a1c7d74299a25e025a143ca451731058e0b18fa3020e29147d0416380ca080c01283f7155a0e0c43787790d96066c0b3900b13f607dc4e581f4818737ec1338eda80f301e42aa80090a960fb42d885510b5e0e5402785570c76030c210816f0e41030e03c85550a9616c42a8800d08fa16bc1ca804f0aae18ec47a8ee9018617e47509002818701e4027816f041a22f41008d2880f3013c00685af001201e419e8163050e030c08f88f50bf60924106820b16fa0d6c18790990532151c47880970ce6013442188ef01fa0dec71b45fb809e0a1c061866a864f16bc0048395013635846be848d1a21030e19e8163009e0a1c47e830b00f2072c297800913be15342a288f111ee0a6416f82e5117a026c10081fd01860c9c6be8d6f07ae23cc38f872313f61f2c40086eb0a2219c46bb88ff092a35842f283f30bf623e238fc16b138a307a14cc8f711fa16c44768691053119ae47a85b10b5e0cf40b1863b11fa01e42cb88bd0cd6279c100884311f603f430987c68cd7013c1438079001a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c859891904aa09de3b38ca684eb067417e85510cbe198c308800d05b20b5416782db05660d6c1a980f7023a189430e8277091e1c5448188ef12722094363823b04ea1ea6175891884eb09d412a87668e2b123c025800d0232047407b83a30b6213c43e482eb02f201bc23c86910ee6208c48e84490e291dce3d4870103a6326a13bc8a5114622a445b881909e20c14020814d0e2641f413b872385d6229a30ec00d023a127c1d185fb8b22136a247c03f008a209217ec5510cbe198c00682d905aa0b3c16d835b06c60d4c17e811d0232127c25686250c3a0e8c2fd848f0b2211841d1820b0ee616c439c800907d6012c292448f8c3a16c4076808d05d61dcc348848f0d1917ee42288431072003400483a30fee212a17ec5510cc6003400482d905aa0b3c16d835b06a617ec39183a30e3e0bf44258845108620e43fbc7c90fab095453d47c98f2a1e643b342fd86b60d8c10582fc8f8303ec3e347b78d721a2a17ec35b06a60bac17e477385da1dcc47588a311da23bc02287010ece1ea40e987b1852a33c23d4c1a905ce332a3b3c1a90ecd1dce3b988a51152229c12a8799199a333c1d58cd08f3330241d983b71f291e566538f3507663cea3b9c1a90ee623044808919035601146538775996a0a54652477383521dcc34f804504aa230c0d58f288ee706a438081ab117e09543b3ccb903a63342380ccb7194d0bf633185510bf61c8c02582d905aa0b3c1ad90b505fa21b4433886110d221ac431804504aa06ac65342fd833a198c2a885fb0e460b6416a82cf05b60acc17e870101f603f447588a311e623b447788bd11ea08d419284f1088a189447e86c70a861dca391c04b08ca0f44390c4c703451c0638f81810e02228c477804518dd1c7e2d78bf08e03003438086eb201202d409d872103562294453871f10f91c8645f88c110fe1c7e12a81271cb91c060d48701035622fc46088c3036e09540228cb88e03227c0f788a68dd722840d588ba8d430a4c14a8de68d3f229402289028ce7012c2a745fb8cbe198c16782db0bf60e8c339869d8aea136a339c3a3001a14ba335c0ff01f621ca2fdc663009611942a7c54f0345154633182d905b615422fcc04b00de0824382883b00f620d22c4c0b92011155e45b88b10b12229a2a8c04b00ae014423281a30aa2125e2b884968aa3119480480b90a9f15cc61b43038096068c1e584c709610bf617e83070606297a297c13b09c112a61ad8a0c889706a4165844a894f09440d4869e893306a43ea42c18c2e0b0432c4111822209f224bc5730be511364cf85ec88970d0c155441f87f21712203c4bf03210e0e121822886bf012c1d1833d8ae2109c0d140cd840200740664299835200ec01f82988647113429f80d10d3a4374380429983ce228a136c10101fe20d2130c26d117908664b589570c2e23f20ffc1a903cd06060d48e011c0a31c470683b703aa22a20b5c3cd00f205ac6548cab0756058a0b5c1a900f2075479583b702c724dc2e8893480f322cc45a85cf1151013e02985b1001a16bc0d4900f041604641ad831d03c620c449c863511fa22dc021898880970024025804f0a9a153c2a889df00f205ac04d81630302251c468807b1a7e0a6453b4163809e153c2a6807902d600242a8809b13be058c025886f10c6282479e8d3f13fa129c2548f6504d6383a0c0c18103fe013c00489df08fe058c02585990b1a06a402e82191e623cf47ab8f6504d6383c251849913fa3d1c7ad85c306fa3d3a10cc07902d6002402789df0a9a058c02582050432231425483fb0645060602781ff094e060410cc07902d6002402789df0a9a012c10288c507fa0fec7a041ff809e153403c816b0012154404d89df08fe012c0d48d311a7234fc03282991a6a29dc0ff8d41092e29cc69d41ff80960024027854d0aa201e40b5809b1a7e277c14c8a77225207fc69c80651a6606a469882df02c609ac130877504320a344f442998012013c2a6855100f205ac04d804b094e12a414c43239e6e38241358f5880f30034027854500f242ec24c816300963a9c1918eb485cb25cc1a484d1032105ae027854f0a8a0b9203cc009009e277c2a78545009616c4348807904de2482027c04b009e16c400685af02d6154c2a48557072a11f408f833d04260e0c464835f04190e0e0b58553009616bc1ca804f001a155c08f85b10a9211f419e8213127e21cc00481fb00f6026c14c433d8b6200340b5854908fa00242a983ed0b5e0e542ab804b0d420d7c1068f8d10ea2504465807b162225720b5c04f0b6216bc31d804b1d6a013c006816b023e012c0b18ea7064709ac6f5430f84d63cf20b5c5af009615541ca816b1d510a666a08163009634141358d3282d705ac0c0c04b1d6505ae2d8800d0a9611f4004855507da16bc1ca804f0c76058c02581811e6e3d647aa826b090e382449f816b07fa29da0c0c5b10b5e1554027863b02c6012c1fb8947127e186475a416382c6012c02785b1001a16bc00485530a92153c2ab839507da23dc23e88f5023e084c3508f8c82c7012c02785b1001a16bc00481630c7623d40c085550a960e541f688f708fa084c0b88b8f1f190606027816311ea16c42d7863b0096003408f818105060a64528851904250a660b1804f001a047c47a85b10b5e18ec025847d0ab2084c205820d117a) (ReplayFast.packedGroup 6 0x342d78009059e0b6c028898912ee047432385ed077615d40d1845f08c60fac4558391074622a4257876710f611cc13488b107ae339a1ddc81900a222b441c88a5001a002409d887d017e049c0538c6284eb0b6416d883905aa228c167835b06a609d42a883bb0bf2118c32385ec8bf320e42a888a50b5e0e8c4548041103211841c8879904aa1c8a1ddc4f903ae199213ac4f903ae199416d82cf05b213e402581a30ab600ec41c88a506c618fc26986470aea0f4445c887d11520cbc0938041103203ac04f916883af012c16c82db0cc6075c13a883907760c0c2a8c45b08ae20641f3c04111510eee0eb8663009615c40d1845b04ea0b640eb855106b60d8c22c845504160bfe45588b31032002404c889f00ee176c62f427583ae154432f86630096003416a82cf05b60acc1ad836306a60bfc20e84410b22116c22b845904ea123c1dd8581027616143b9811d093e136c1f381928b0b123c13b88211206243c11d84f10ba632c40d58267117e1bcc0378208877709dc0d481230b06138c481890f072e174c1dd82671961160e14b8293199116060d48c891906074c642457f83b239ea17fc04b11d6210c181845b08ae116424788ef05fe23e220ec04b060715c40d142ff8ba621d213ac1d708aa116c16d85f91099075e2a8865f0cc6184402585b10b5e0b6416a82cf05b60acc1a982750ab615f42bf81a303ae0bfc45188ad0ac6157445c88b10d8225c433f866f114e18ec45b82f908e6261434d84db02461ff482c8a95096203dc0a442ff8cc6012c13a855b034616142c1857d0cbe18442d885af05aa0b3c1598353060623ac47985630aba23fc47b86c112e219fc33788ed0c7623f419282ff08e61a6c26d8803074627dc232823b103d0c0e1a982b305b60b3c16a82d90c22197c2a8827503ae198c025855b03460d6c3ba841d0ac60c0a20ec277120e0954175891c8607154416782d90cbe09d4331804b0ab6068c1a982b305b60b5430881d70eea09dc2c0857f00120d6c1b1855d0c3a119422e879506060fac11d80f70de60534037871704121bb4069809f083a02a480486eb1959187613a855d059e0b6432f86630096156c0d1835305660b6c16a86110aa2075c3ba83a30f8e18743b947c78b6216bc48689150d82136c33f87b188e618ea3bac1a9008a00fc17e87750ac615743ca84650d3e24ec499825512e224623cac821106620b412a897110451dd6497846510510bf679481d103b23dc20ebc5850b0615f42ad800d0352002442288431072213c2b1855d10b6214c36089710cfe19bc424885904aa0c9417c82770d363ca440181d713ed09d616d835b06c609d417e87b08ce7010c42542fd85b609d417e88130bf2213416c883905aa210c16788450aa2197c33185b10b5e06a40d586730c7641941d1884b00861dd43ca467385b20b6c13a883905aa210c17e88130bf2213416788450aa2197c331800d0c4a047433987738ee609da339c0430ce6212a3e0ce0103aa38322fcc2db05b220e416a884300960034004835b06c60fc43e08625023a21442fc820b107602640d5870504da34123e0c81306b60d8c42c85930f63082c41d459387e200240fd81ab00ee177404c8d3e84eb0bf42a8865f0cc606a416c82d5059e0b6c159835b06c609d43d888a5114622b440c84490f82082444f8301046e164c45580770f8e189445b85dd1a96355414a8d7e8f8f228c025800d023a22bc38284ed01fe14e44308b610f99164e025845d03460f4c1c288af05e615d42b984ed116221f445c85310b251f0616c87b105fa09d433187c10ce622aa3e0c00906b60d8c1f887c68f631ec413a82fd0cc6002416a82cf06b60d8c1a9803f10421f0433987c784160262339c45d0ce51f0640f81a90412206c0d58f2904aa0bac41147b184ea0bf42a88663001a002416a82db06b60d8c181811d095a0f4c22e820b0132427a38ac90d11ee095449045fb83a632b2181c5510cbe198c16c82d5059e0acc1ad836306a60c0c31285fb114a228c457877301fe31d22fdc2770bf61dcc38a890b01fe31e40e98c708bf709dc02581a911d6207c47987b111ea112411d8cc918e613b414b80fd0296219c38b87050dda4522181c611009616c42d781a9001218ec2fd849b0606117423183eb0416026438287c104ee1f1c3d888f1197e2fd466247c78ee62414410891310d2243c18a80fb0bae1f1a3e0c8a3116e22ac459889f10c2175c50887c08bf706a42fd88a5114621d43b985bd19711dce38a829510ee32d238ac1a9194a099c63945fb809612c438a85fb07a11c5613b804b0b62416423c81a30aea15cc26a868b05da1dcc6408901024e221a13ac2fd0aa2197c2d782d905aa0b3c1d18275072612b446989031152123c38a88751002074c65348d391a60114020881891a70e8c38a880119ae16fc66748018f62200443b8267114a074c63c48018b8632aa3d8c8eb114621d414a81d319691c561d181a9199216fc65e427587460bf42a8865f03520b6416a82cf04ea1c543d88801114a2064020876710ea21ec133887718e521ee66683ab199d21de133829518fd21d60d489d68f6306a447588a3091e1f243b3886d0f62330a436c1d319760eac65e48018352123c3e4876704ce31e43fbc1d318e51d9e65590cd19511c562a882d905aa0b3c48188a911de)) (q (ReplayFast.packedGroup 6 0x4a24b6c06906dd25861a8835d0451257e0de8d8c8cc716ec75f44a58c0e198c2528ade80b72dd402d492f8ae224ba4aec60d08fa145c25e81a292b702e451d495984d200741008ad283d7090c114835303d524ee16482ab06a209fa499c6b5209e30dc3008c18925f0e441c98455094524562aa811a91ff146c34281a308c617b247bc8f707562e6a47bcb9d1de921de564811d0236084443b48d39592227671e811c90ef0c5c13f485b8be21dcc2f648038efa200a427c35d06c609fa41ec3fd040e4362419cf4b04d23f92401c79121852006878811a8943128423e47fd89f6046a3fac0dd017d1e2e3c584b08fe3148c23e47d5848a4142330c3490cc11f3618f811e8f8f1ad42f747b38d8e0ca48694751a09a1d4410e47a985ae078a3cac32d0aca062a3bac041057213c40a546a187860e8a14cc6a10532376a3b9c3470d811c8e133826b1d691c5e2e18ecc8e073b1c2e18ef68dd70d5436046b78b5611f233dc42f20b2125424987208017002c1b244a9a20205942544673847e173c8234669825e0642332c6250cd1040e2488102858313ac16046538332112405386378aca18da080c25d0ca611fc30b863d06f6040471c46618af606422c2c54d0b0711740d1455b8c8e199a280c64714e112a622989c8891f0eec7a782051a6d0eee10182011ad50b6e22a909c857f03fc22882bf18950b661f885dd06f60e3c6b042cf8672068212cd027206a1fc412c846f0c3219e213ac019003e313a0ebc67b03f21ab410a85f2825b04b42b8812d00960b6416782db0776211413a869f03ad09d628084570345075e16a82cf077623ac16d8845025a09d40eb804b001a0b64159835b06c6015c4c48b810346110422d84590b090eee096827503ae012c2d782d905aa0b6c27c81a30882116c22b845908aa0eec32f839107a2123c40f88f90952174c47744a9847606a46618661036e2352247c277009600340d484a913120a4c08e858109a212ba20fc84310aa212c2e9897687a3123c339881285330a5c84941458352160c13b412d809604b40a2820989f2068a0a2c29904ea051413b866503ae06a416a82cf05b6107c2c082930952210c0938575110505163328299025a09d40eb804b05b20b5416782db06b60d8c02880570a023fe40d1863f0ab61af42f99009016a132404f80d704121bac0a2884f129e231c44786c5060208d43d94145856605141e8819d024e1ada1e8c85b107620dc362832f0d660c0411a81992101051604f804b0346107c2ad82b3028a20ec1e881ab1ce505160ce81450d6f227443f86c5065e1ada0a2c04b065a062c3968731152a203c0a286b301ee03fc25989588dd7210c47988ff11060cbc35981270de1199614c812d04ea075c02581a905b20b5416782db108a23ac0ce86650dd612a2332c2db059e21140ce82d511d604b413a81d700960b6433286eb80a2015c2808ff9034618fc48382b306b60d8c35e85f3122a402405a86c501ae22141048335117e1ade3598301046a4202332c2cf05aa23ac14c81d70b7a25da14dc29b190e322a11ec23d046a23322abc00d001220f220fc00d0aea04ea14dc1a90b060a6c66b4299825a012c27c829903450bb617c8305124d0a66096803b05da09d40eb81a905b20b3c16d835b06a60bf414c83d1008a1a7c12a87a887a30034004835b06a61f5442242ed807604b413a81d700960b5416d8843008a23bc28081a30533140433284d307a104b613a82d505b604b417688430532011440f846511dd04b616d82d90cbe167c13a81d7009616bc00482d5083e23cc2ab88ef025a119c23088f907d60e4447885d319b633941bd83d711ea441447b412d85b60b5416c865f083e210c2ab88ef09e223cc16788eb0b3e110413a81d70566207c35b823b2012027c069866504ee1bfc381812d0c7e201454a87cf02961db414788f90d66179c47f45578b3e075c23185570bd91ade40f88f30352002446a80c1036e02a46344661a012027c3fa465f80a2119402b42ed8cbe119416d82cf05b209d430e859f03ae00340d4800906b60d4c33282fd0c9209541768823007e212232fc2db059e0b6413a861d0b3e075c0d4835b06a6199417e82550cbe0114247891908ce413c176465f801a0024425884900860bb44098467209d1876422869f007e1194410441f883e167c0eb85578c8e199226bc90f21fe2082254c41d1971107e0eb82750b6216bc0d4800906b60d8c4bb8277083a074c2f6846708be118c850820b07d60e4404c8cad0ece32a420f8c4e883b331c1348ca484eb075c13a9076879715cc2f643bb8b3e199213ac27505aa0b6445182db1072075c159835b06c619841dd841d08b6115c22c84550882014440c88a911660bfc4c484f1047e082407b806f0de50eee33082d505b2228c16788a503ae012c16d835b06a60eec30e805708ca068c1e586b70ada1a9c17685568797198402583bb05b60b6430e805708ca068c45682d5114620e416788a503ae16c400680091172134c26b85750ad20f2c43e83ef1162049c32f83d7115612a41c288b70d160474457867101fe37a232fce971cea09a4740461d8776198413a82d505b2228c0eb804b001a16bc16d83631312047408c86470bf2068c07684d30992023c1e88391095d17e623385ec87770b64456866104ea0b5445181d70096) (ReplayFast.packedGroup 6 0x204a5ffc5e701812ff6004824b048203025aec00904422d725fcc8a30e520c3a56fc26d15be210a5fbc1a91e0d2fa65c983e787a220641f3883896b306a402283b716b2210a5c9c98911f6228c4778b7f8baa326a3ccc1a90f320bf44544a1f8352303448f88c903de2382439c851115e00fc415486d835221b4457895511c2254c2e884431e5e086c6db486d8352084c6068443143e074c10d88a082d7015c41c88a3115201e440c804112ed058e02b81a907a2244c0d4816b10da058a42ac8551076176442c4315862a22aa335cc59020e31822a1c12d056621cc4ab89550a8618543f0426d84da19ac42848fd8012025445e8867114623e447e881f00e617645fa496598a2415c62741b986a206e2174c96505d223122fdc04b0b6205e435183110d190a1e22b8053001202640d481e70aa20f442fd8cb118ba0a1c676455188ae116c02a85511071258e0d4834121ad24de1a08498926b24d44b185d3126d24d62e885d5126917ee0d48ce50bf632fa2a8c4550aa20bfa272c03f09c9271e08180fb90c622f407d883a862b22cc2ed889e85d3259418a88628337233445f88631182206c45e86cb047e0c940cd82e892cb259403989c692cb205403b886e84e309c410082031a2124e62d78395104e20945c9882a9227330c487c5c319c520c62d783f103520e4402a8831126a240c49c88db0bae06dc7c78cc503b23cc2418c1a916c220c4474882f11ca243c02181b716fd23a62e985d71fd20eb4676483183522594418891311d2174c02181b71985271e18a88268c57072c02a85af072216c45fa84210c56271c413442188422fa25fac1a91a9634fc0e88c5e862b0c5403d881a97e7206c020883a809306a4127804903c52fc606a823f046223925f7c20319d9032e03b85db01952fae0d482d700a6079a5f4c8cd0bae2342368c5e7018240ca32ec6d10cb92f9e2e8904697c717547c94bdb8352116c3f185f08f2f0a348a2471d8e3a14cc3cb4bd58856002406084670be1037e21580090442037c06049519316150c4a847f58352002412181e30fea08a25e5cbcb110202a440b4bcb815e029c40e4bbb825a2eea5dfc46708c601525ddc1a915a5039635d81a10c0203942f8845700a92ed60d48e7d043636525d9c009017a116c06249c78086271a5d7c5370a6621ba29fc53b0a7e24fa258c59f0096002425887af07fe0faa3f1c2450451160635c81a28aff06a43f141d5835216040ea81d10afd07560d485811ce2075473b47c98b5e16c431c839303521f2410983b712611f260d486f10b5e16c431c83930f9223bc5ac89888f9316bc2d886390f922d8413388f511f6123424485d51ffd2eae35a82aa975306a45d481d503b236ba5d4c1a91b6e07446df4ba585260a5c7654a7f8b6216bc18b827d14fe09fa5d1ce5b052a39b23e8c7d104ce09a472047d18fa2381a5cec2d118892e6e0308d88973306a419c896105d52e5e0e785ee8f8306a43e04b9386f62d822eec12d0cd910862ed85dd12c90c3e2108e0f061e3d922c9c59311b92b8e0d488b3126a233457188f88b27228446a88bb103a164c4744b8f8856068a5c6c5b10b5e0ff458889c71713010c40d4b858d961b244b14b6183520edc5b081d903a23de25b0c1a90ece336a50ec34706721a323b3c86d0ecd25fe2b78a1c8fef06640cf897e8f830cdc15546f18fee2d843e046af8ace1bc43574b818b7a3b9a5bfc3b710da330a5bbc3390be5151e2a3856b20fd2dd62a3856903452dbe0228acd9516336c0e98cba854b09a41039029003a2b32151c2a5054606825b5c52307d12d9e67c82051b712d8e53b826b04d23412583c591160d019e03380d71fa905860d4837302c20042506c061233527be05f9137018104961bb81249213001c2da890883bf27bc835415987921c6c0ac80e903be015a3e6c017172507a60f4838f0aa60e243e68a0c96c307440ec8e1896732ce46f28e8d09123a7259ccb391bc212347444b5983b2110a59cc48b090e3772597cb2f15060c0455f4b2f86120c145324b1783920792502c52707d128065028b170a7614f45004b17940a27fc2a18b16940b14e429f854114092c6e05a8c2c961f154c20642d586320b52583c433186d2b8e0d583b695bf03ec07e88f495a709440f24aad825a29c21dbca8b0ece0edc1d68f4c951732a47a281d51e551fde63c87f718e1271e6278c5d18aa074c1d58c5110be315a274c4e909e2271a4eec62513b92a167998cc703b23e4253dce251c56121c7104a779a822b8c6ab46279ade080c69c42d585aa189c13f4a7385e615a4204841494bf16442cf84dc94a31324827845f0345290e1ff81a2948311e41f44a3b8846416250bcd75086a292a507c47d0f63131c24a81a28d070fdc58783dc8cab182434187b089db13b432a43e3800e16ac263847d09760f8c28b83bf03451fae22b8465017d11be34a9035204e182c35a8a450d1a141c16f87eb08dd28262da8bf0925f24bc1d1495b88b6256a4fcc4bb03450d0e012801919190ac62b485288447088c58683430391000e00182e70561277e1ba906893af183c5cb47e980ca1fa24e5c59f2105264e120820a8ecb15bc87043e3871e0f8c1d142e985f209544c9876505d1272660681d10425271611a8301069d0e7e034839e88730c3421c49718ae21052094c70f204e))) (q (q (ReplayFast.packedGroup 6 0xffe49a82878352079c41c88a5116a01e416383fe82f706a402981e709ce167c2d7800906c60acc252900f0c0605ec04c83f1050e20e445288b500f20ffe1838cc2850f06a4378893519b61f7467441638b3e013c0458317018204e42ba804b109e0e2413f900f05a205e40c88603050e130c0b1872887a306a467d8cfd052a3402143c575001201bc0c88193098a027c12685e517fd0936029877507a224d443a84d6831b1ad426d40d580a606a423481e70aa224d4143408b809e035418f85750b620034004899103c640e408e8595031a0d24349808b080206e404c418d81aa013c18f804b0d5615d406a800d009e264408e85950182064c21484f5027216c424f86251432136a06ac04f018216c42d780d509ea063431a812d03c6453434641e380960cec3e890b6831b15d402584f5034616c42d7818d03c61a2c34883490fa1078e27a83fe831b13d402585b10b5e05d485b84b90d2229cc1c840d580a6012c2d8800d0b5e06a408e863b216a42dc1ae835b0d1a078c2ad8be8809f03042ba85b1001a16bc00480d5012e02540278119031a195431d86d1049a3062368c26d001a04642584655809616c42d784f50346102452391130c6a11cc096914d0d150636027800901aa025404b806f018204e42ba81cf063a082c1158249048206342ca84550be10636006811900a606a413686f11072229445988a9103213a415c844f1895013e00480d5012a025c060804b001a063434a82d5009e2c1456f86e28c5316c400685af0c5106362ba804b0b6200342d789f10d1a1a44819818d034611e427c8629823618cc0c1418d88aa2ff480740d5818215d402585b1001a16bc0c689f101aa060c40084f5034618a434883ff88e6022c25783ff072118a6025818d071203560c680c101aa07ec09c800d0b5e002431482d50c5e1e141c9811b0dc6306430182e908b209c469483eb16221c2c43746298aea06344f880c1027216c42d780090d1a1a4481986290caa18cc23c808b08b2117c1f54655809613e40d185e717a918a63c286471d21063606a800d023206342eec26d04e112c607d812d17b106360c680c1027213d425885dd0f0912c62ba804b09ea068c0c6800d0232030409c85b10b5e1e14096862514e2191c346868b0caa12c4045418d801a04640608575009616c42d780090c5213d40d1845908be0fac1c88b71011612e40c686350d463e243688692831b00242ba804b09ea068c22f845907d6022c2d886250d221a2c5ff818c8c5309b4006811904e2035207dc053035207fc378816a81ab083406a80c100a604e42ba804b001a22fc461881b10c62fcc15c84f108a203ec0ff889f047618a407b88010de613d417481a308be260c3c24629913e230c0c18c6f01fa23243148b7f119d03ee006811901f631ba06ac0c10272211406a820d10750356425881308a220d40298c0100e607fc41c83d1056e2d3c06a49039a0e08047014797835232941008c50860f0a4c14a90ec81ab06a4183823700e60354628879718a5205648885d512051dd60d4805303ce22944548839103201e4459804114aa330c66887cf052643ac3ba47858352014c0f3820d0f0a22a441c889f103201e4430804100e631723c2c20d00a606a41e8823d04ee1a746018935198633b410288cf1186233445f844f052a1f9a34ec1a912c9030660e8815181e15d402584f70346118c34e8c11025e002411781390b6219bc3c28f890d221a4c81980c1215e271e081819a8f0b003408c8575009606a41ae835b0f0a426410689c71829307640a8c0f182204bc02585b110e605e487790a290e7012c00690f0902b303c439869d182204bc004804b045e15d427b81a308ba0fac2d8800d0b5e205433f8635183a022c8784c1d841a0024025822f07d600342d782e9023230741ca826d04e2342c6848d1107ee231260ec4732155306e38885f0982f08cc11f881c981f00242ba804b09ee068c22e8099012e0c6c231822f041609042f84873825a13dc8a688158aea012c27b81a308c608bc2f6469d982204bc004804b045e15d427b81a308ba0fac23185b10b5e06a434e812d05aa205404c887303061b8c85f827d0c520ba418683950d1a191c3c290990cd6219c69487290842303a335c66b18bd21ce0048575009613dc0d1845d045e118c40a8099182204bc1f58c170d7617b234ec575009613dc0d1845d045e002434e8099102b06e48078bfd03251a76608812f0012012c117857509ee068c22e83eb08c616c42d785ed0692305c0c1869d0c66022c8568c408d3b08342ba804b09ee068c22e8009045e0fac608812f08c617b41a48c1702ea0ba40c1904f0b6200342d7862f0cfe11f41ca8c090d3a0b441e288671a523054335887301fa218401f8814982f012c2d8800d10021f440458c4107121a4256fc62f0235219e106883b10722134609881284db09b456f8866982b06a43788271113d304e03b8b1117e930462ba804b045e00244f78b1e981f00fc41344118012118404a84109817012c355442988520e8a4e4c5af0b6213d426084bd0c72084e3e4821311451f4600682eb06220c3408c42138352079c0c185af072626243cc87d1042624c45ac88ae842706a410989c908860ecc4544c098b6216bc0c1827d0d4618ca601c835107601cc40949db8c2e276a600c19f033a) (ReplayFast.packedGroup 6 0x12c00681a900122ecc0628571034613d427d811b03fe03ac0fdc6f108f609b2075c00d023616bc1c88861115e20e445488ab01fa0dec71a8c77076610ec71840e584960f3c075845b0be1025e027800901ca085405e809709ee13ec02984f903fe0f9c12081fb043631aa120c09709f613dc02981ff07ce13e40d48cc303f701e404b859f1d3d039604b84f709f6014c27c804f035200240fd81ff049a0f9c0728cc280f324d403c41fb812e13dc27d805309f2013c00481ff049a07ec072c0e502ca24d42f480bf037507ee04b84fb09ee014c0ff83e70b5e163c2cf841509ea139c106806f03f6013c0048cb119b600941438241017e10ec4874241848206a44b0820a850f0f9c0298cb1001202f440e88db11c220fc4508c6b047600c403082bf2025093604b84f709f213ec02981ff009e002420c80bf037622845e58165019d06ee2d881a90e22287435d81b9839e17b20b2c8db11ce175445040e5915a22842f4807881a3239440e88dd182e06ec0b28bf0812f03940e7804f009606a40048097049207941a98beb045e093204bc0d101ca0c740e7820d009e012c2d8800d035200240dc82790e2217c42f787c7045e19fc0d2805506be11543d3809708fa42d44ee8113126a0f9c2ef8cf084f302fc21e8b8e81a3039418e81cf041a01bc40c89931166114c11f804f10fa19bc45080a501a21bfc402902f04f219fc4588561216109e636788b881cb0834025800902da068c072845f213605ca072c04b02da068c02781a9001206e40728455049b02fc60d42138b62430434640e5809e0024106816d012e0c6c1058241017a09241b1822b0372012c0d1806f001a06a433785f10bde1f1c117842701ca0aac53884e314fe04ec0af811303c624e40bd8831111a029446e41e390fa206445088b7115622cc45180a5060a175c191417d8982068a0bdc935019d05b62d885690f6d05ae0d481e702d60f9c13b8935083e262434e8cef1962330c16188ef11f62564278830682c72f2c4478829014a237a09ac8871046029446c410b8352366463281d11b2d03b643e8819114222ac45988a3114e218405282f90a8201d408540cf975231aa060c59f029e0f1426e404f819e03040278b1b1381033e06080cf12fe013c2ba804b0b62002422d81a301da2c7c58d819320661c6425f83510d1a42d42a38b970135045e4988953165e23d44aa85cf0a8503b60d184fb01d9040653d848b091a3e62076c0e901ce093c17a40d983521f8a067c0c10aea16c40c9903306761a4a060c04f0aea16bc00480b70182167c27b8415022e03b433f83ef161e013c05b811701da19fc06084fb09ee033c4b784f909ce06a433781e701b222d44568839115622c4364819d0a29036606084fb09ee033c4b7804f016e045c06c80ed020215d41a48407074613e427a804b0f920c6485a847a82030d2427d84f50096003408d811d02da068413c838881db033c2ba80c1022e0d2420384fb09ea013c05b804b0b62003400480ed0236078c0478f610d2103b606084f50b6213e42d7863309f613dc067896f0aea045c1a48407009e02dc1d1818303fe084a067c575018213ec2cf804f016a04e402580cf226a438c12582f506b62c5a067c0c109ea16c427c85af01da18cc2ba811709ee167c20a84fb009e02dc025800d0012033c1ad889d030621cc13683210d120fbc20782712252230c46488cf10c6040445e40cf818213d42d884f90b5e03b43198575022e0d2420384f70b3e105427d84e7027200340d4866f028e046c31480cf02c620ec45f88d11192233c43188bd0572185460682950269058e06084f509f203b400684fb028e046c31485dc828f012c0bc40cf8b6216bc319800d023618a413680ce81db03b402780b7018213dc27d80b50be215fc3fd40ed809e030427b85750b5e167c20a804b022e19fc3408349080e13ec27c84f509ce02d409c85b1001a0d8c1ad80ed21c600ec17a82d1023a18e44398a1f04da033c3308715024613142ab81470e2641240b182951bf9058e43484751201045e02780b71081033e4818a7b1191030602780b50aea012c5ea81a2812734fc6aa82691af9013e2ba804b009e13ec0d1812f00122c7c21589ee8117191c271404f8aea012c2d8804f01160c5c0608093025a13e416a81a313e21a341a4903301be0682060c3170096045c85a4093818206a4029808b03ce0f9c0278317027216c4004809306a60d541a4827f0ca217ec0dc809918320634452807910e9024e06081a900a6022c0f3804f062e04e42ba804b0b62002404989f102f242d40c881930d1a1a4c03780f70246027c0bd81a309ce101c0678163039e30dc2a38098819f0f9c41c88a91032051c228817d019d05ee2d783930352014c0f383e702f609340b188a909d20a1a126c00908be073c04c41638352014c0f383e70319024e06081a900a6022c0f383e7009e0c5c09c8575009616c40068163080e11f40d181790322064c33f806f09a2027c5ea842b0bce11a412680930e52063649a8c9a82c703042ba816306be06320bdc1a903ce09dc66888a900f22d7c43d41638b5e03041c981a900a6022c0f383e704ba16c40b186330d2a05ec6698ccd04ee329c1018025115222bc1bd8bcc82f7058c273804f01160c5c0608053027215d40bd81a119360ffc2f28b5d0325)) (q (ReplayFast.packedGroup 6 0x1ca40e88a8482a335f47fd8dd921923f7209fc00901322324457882b182624fa085c0ed1a823d247b28dbb0192004c1fe876a81db186410c40a5811a06a44bb82ff04ee16f420e409b809605ac04d835d06c60294355816d0346013c025800d0b1e13d427d8241113a42d2052c09b06c60d540b5808d009e16c400685af088216442cf81810c02037c17c835f0cda01e45ed813b0586057c26d803d014a03b408588eb11de207c021887482170c044bb8b89118503b64518301113d0296571817b114a228c454887d116a20643fb82b5065a19ca04dc16b011a013c02585b10b5e04fc27d835f02a20d4417b835b05e20be40d181230882141416184db0302057c07b803d0136042c03c80a508b617b4076867f02f6229445188a9116a22dc453825509de1d7a0bdc079038503b623085af0b6200f4006847d02260982052c079030213ec1af808d009e012c2d8800d035200243378279045217bc2f884550132029423e811305d203b40cd82bf035634f2052c08d0012026402784730cfe092c2c9817b127220c4052888c821704fc0a8835b09f60d4402582f1034606040af835f02d6141416184db05f2048c046804f03520024233845f08b209e411485f302c606ec239867f0b26042c45288a910fa22d445688b710320cac27786c90a7e194a0ddc5b1001a11f408981ba813716bc2d8813f09f60d7c0a882f102d6012c0d185050586136c1ad83510302057c01e800d00120dbc17c812305ee0234027866f06260c4408f84730d16026c2f2831a813706041af804b00122b8c208809b04c209e41748b990c56305c0f1426180f22e140c0844108b62f6c04f82610387070c15b82c51221098645288a910fa22d445888ad09de06641968baf0c6d070e57181a9047a070c823832304c221d43cc828d05223e4a130c8bf035623aa0e1c1a916ae2f820c0c055177e03745ed4151827e13ec025815103421aec0e181a30ae206020e1c6bb05ba0ce40a9c5ef08b217ca0a8c16b027e070c27d835f009e012c2d8866f06a604b40a9815105860b3c0d184db04c2302c239873884c30034004836f011a013c02585b108fa42d417582dd0cfe0c14130831b88ce117c2f381ba84c316bc1c981a9001210445fc809b0de2040c13043058012116422a845b00f223f4174809b088634f216ec04b0b621aac34642cf82460d7c02581a90ae215cc26585f309661f2411488a510fa22d445c809f065e190435741c389f60d7c0e18353025a0b0c18284e2858716c450c41c385f206842b8857303032ddc0fd413f82d6013c006813b05ba04fc44e84f505f215c42b981fb05e20b3c2f9413f82d60b74006804f027616bc0c081c30726068417882f909f20904109813f074612ec21d85eb0bca21b4161413f830205ac16e81a1009e0bc4006813b05f2090418f85af09f2015c2cf81c3072602340d48b930c062fe437881d516b204fc42542f98b620d7c89f84e285e305b418981fa84270c7c10942dd825a0b720e1c04b001a16bc27a84b909660d7c1c8847305e22944271816d076a07ea0c0c04b0b620d4435d818109ea12cc23986ab0d15060635d835302d616c45ef86bb06a60d44027804b0cde199c85a818082d7013c02585b1001a19bc0e1816b06a20d4c35d833f066e1a342f785f303f61a4c22c82f908f21ba489d818082d700340b5831d211e0c6c08e431d8352015c6238c2e863713d40b5804b001a06a46e48119063612bc239831d05560d6c02585b10d561ce2191cf4d0b863cba06ac45b08aa116406a431d948a065c18f82ea86370c6c02585b10b5e00f418e864f04260c7c355431d89b61e9c2c88571186d05ae0e1804b001a16bc0d486e900ae0c7427a84b909660e4423982f114a20abc26581a308c2117c204816a863b1ba402b831b038606a418e88a3116a20e445780ff0c2e38742e18e40863b1ba402581a90de209b44c890b504260d6c5d5431b83520d7c26084c3055d06062d7839300ae06a413686f10302228c454887d1172296c457886112f2110c1dc84e90332159c367853d14d90c1617581fa85f3068c2ca84fb11390b662b3818a85ab16c40d4884f059224ec21c827f0c9e0c6434642c3801a04ec44188eb11ea210c0938b38857f28fc45e429996c629dc1398d32849b060c478890513b62512068ce4d049a0342120c00d09f604ec120428790fe029440d424d91b6239c2e788e4849722a444f88af103222ac45b807705b1090627a84fb001a046c0c1826d09f2012c0d482f513921bc407588a4841713dc23281a283f716c42b48e9a8377002404d80c502c60ba467b41b98012031404d901702c60ba41e840fd89f213ec328813b2075025e1498b9a811b012c04b808d045e13dc23281a30ae606e40b640e3910a241c05788d6811b025c125808d01c615fc1ad820a81d70a6471685c11c25038e1068097011a038c06b804b09f6068c2b8816d0376073c2f840e5834602462b883ca811b06a40f3820d012e03944ad81bb01b602442d78391011a012c00680eb10c222a445581fb14ea15cc0d184f509f213ec08d88af00f220e407e837b1c6907ee106809701ca256c0dd80db0496180a075c09712b606ec10680db0496180c106809701b60234048804b001a06a453a8573034613d427d811b03f5039604b80e5041a025c0468091009e) (ReplayFast.packedGroup 6 0x2542f8822f08aa10941748391053236f445e88f511e22c4419340d7814a019c038804f01da17cc2b8810a814b019c038804f0486024c07680cb0215024e0338071009e012c2b986bb0d6a024c0d14067813603dc0c18071009606a427a84fb09ee09b405286bb01d2014c12780670452035c0ba4067811a026c07b818309ea13ec07f804f01f603a401d826d0096019c17b90b481ff22f441d80ff119103ee0cc819d106d03a60ff807080cf029435a80710d76126427d84f9013603dc0c1804f00ce220c47588fb1086235419681270d9208b43164067801a013c27d80a50d6a01c435d84990276026c07b818309ea09b427b84f909ce163c2cf808d009600244c4805301d20dbc25d81751322019c047816d139603ec422885910a221340bb883e81f703fc448890b126225244708957065a049c22280af0a7e18da074c24f01ee060c136804b035240ec27085e5087603a40f2808f06b61aac1878855084203fc49f40a5813603dc0c184f509f609b402581512169026e04d80fb02a201c4027811901da042c2b880a482a30d44109411989ee13ec07d80710352079c08c85ed0afe014c2c485ee823306a4038804b03ce13d404d800d04a207941688789216903ee04d8071009e012c00685730d761ad407d836306b60b5c1688093034613d408e90b481f71ad403885730136023406884fb09ee037e2bf81fe81a3012c0d480090346295c30081e706ba090c12785f1045e1154213857f0132138c0a78704813701c40d480df01f604640a886bb013613e427b82eb01a2143a0a8c04f00e2037c07d81190196042c27b84f901a206a40a8835303c90546038804f01be032c08584f7023203ec27c80d10352421c0f2414980a607fa085c04b0012068c09f81530352042a09fc42b0bf209e208cc0fb01be01c4027804b0352002427d82d701362fb413c84a70bde042e19c8382819715c406540fb80e2037c5ce800d01f60464085809b80e20234027804b0ae61aec35a809b0345042e004808d00e20b5c02480950096003407d810b0b5e04fc0a4847308f2129c2578649209e0b6c1c841498b621a2c189905b17bd04fe004804b009e003407d807105ae012413c810b0b621f0409f868b06260bac5cc8355162d04fe0d48985022f053c0f3410b801a046c08f82d3188903ee27a87fc81bf037c076c071035217fc16e40eba0122b4a06fc00d0012013c0fd8071011a012c2d781a90cde1aec35a84990136068c27384f509f213ec27b83930276046c0c180d101be03ac25881e701f617ac076810b06de12ec21f410b943e17046fe40ed86b6060c2d783930096019c21a840f0d5603b408b40fb835201c40fd804b009e023435d86b50136068c27c85af09ee03ac0f384fb001a13d408d80d103061264258813b01be0e4c27380090b6219bc81d85f106de11f4114867f12de045c20780ed849a10846fc40eb83f6012c027808d00e21aec35a809b034613d4006849909f604ec08d8009035217942f380c501da03ac07140ed9b1e17046c340df94ae01c2068c183049e094407d409b809606a400484410b3e024c1ae83630c02037c121824f0ab617c404a81e7045e1154213803b0afe0ba427186ab029e034467a8271050d024e2cf8499009600340d4800914ae0b5c09d813f06be138a038c08d009e012c2d8800d0cde024c0c1884f05aa03dc04d80ed04fe31141a882f7062e0c64348868d0d6a156c08584fb022a068c0a4812300e2224443e8899110a226c275853b0c260adc0c287e10ba22252038c44102a206140b5889f116a22dc03888af0c263c720b5c32d033205b415b817b02d608f45f388cc82d7066411a86d50ed20d3c3e5902f13f605ac2e885fc82d705ac49141858bca179c22f81b882f706640b68879119e25544b582350a762d520b6c6c70d9225aa0b5c1a9030e06142be809f03de059c114886482a3066445f8911114a2404434890b046a1b2416283290a7a2d520a4c00d009e024c0c182d501da16c413f8319188a1a4434686b5021613ec1a8809b109e012c0d48009027e0be2085c13b130a2272076c0930136060c07b82d5109e013c025800d035200241a982b3025a0b4c161813b05ea03b409f810b0292229440a88450d3e330c2e08cf082930664046832d028a22a444f88b5107213bc3648127029243ac0a8834f06120bec45b8681114d054611c822d1166179c4504145835207540a2812705fa215c425829705262f8a085c00d05a604ec43e810b110904fe11784f70416068c05f846322c5042e169883711160754022814481db0d6c1a982eb05b9026e0c185710ae607ec17885f317220ce43e840938096026c11780930ae607ec065c2f1014b17cc19c82ea8127026c27b804b045e023402781a90012068c105844108ba1fac231864907d602642f685f10d76258480486ab0556199c05280cb012622344628905128a250c4a388ab03320cb418085d90fa5024e2d885af08420c3c01e8093169a27f44cd826907f23f72065c883117a207c47c88f311e2029c06540a5811a0024025809b041613dc0d1845d013208bc1f5864921ce1d641e280a5117a228c40f8c1311e10296046804b0136082c27b81a308ba002411783eb08c619248738759078a12bc09f804f0fd617c480481a90cce2584355821501320294076810b02a2)))) (q (q (q (ReplayFast.packedGroup 6 0x13d402788e10a7213dc46d837b09f620fc27c88e7058e019c30880f709da00ec02281ff1141013e03385b1008613e42d784f509f618e427b804f05a2037a027c043011a026c0ca822d009d032e5f78cb0809f032c02184c1098613ec2c7804b05ea13e42d785b100ce13d4319808d09ee139c308804f0bde1a042ab80cf00f222a445a88b3058e113c32e40cf83520abc0c680450d3e051444540cb808613040d484c3055e023427c85af09ee065427d858f00960bd42d8859f082a0024301800b04a610341f380990f2e326c14d88151149026e02184f9012a13ec2cf804f001a002404d860304a602f44e5836f01960b0c29740cb86c60d5402181a90a5a02c626282aa8137010c27c85af0b62019c27a86390c6613ec027800d035217bc3e386bb0cfe4044270813b05920aaa04ac043011a163c27d804f0096025404d809f0162032c17a83cf0be1032e058804f011a010c03384f90b5e16c427a86390c661a8c04a82d1049e417c0d040b18086167c027808d00ce163c27c85af0b6213d431c86330d46025404d809f09ee0e8c12e841509f6003400482152012091406c859d22721aec07e81cb06de06a438180cb040602c44638ee108363b8a065d1571d5502c6506903d134d026e027808d0086019c2c784f90b5e16c427a86390c661a5404a84f70b3e13ec12e85af082a012c04d82f505a215fa04dc3a3035200240f3809b018a30cc03c80b11fd2170c7c740b18352079c1d180b1113e230c4648b61076e0dec10b40b1874606a41018322813706a40f383cf013601e46ea82031b6d025627b83a30b1e16bc2cf841509f606a400480bf00a6079c1f3809502c6026c636820318cd02560d484f709f2079c2cf80719866015603c8c9a8087023402785af001201c404a804300aa02c41f580cb08ce2efc231809907460e44068848f019e035c508862717ea106c45640d7927a22340538826819f081406740d190fe231c053881a819f00241f5848f1622189c20d893c8197015404a809f0096068c0fd84970352033a058c0550086012c22f854e80ab012c0728043012a027c038808d009e06a4004866f0b22024c82785ed2012258435d822917b60aac058845d0132015432f83c509c6051c0a786e305d6271a02ac0b108ba06a40218591209e025404f804f012640242f686bb0556258403385b1001a16bc52c80d101ae137c7fb813b00aa010c058845d012a027c2f686bb17b6013c04682e90012026469480cb020621fc05388c68197209c065881a81af010c2c88067209e02c422e80d10eb202340048095013e17b435d8bdb01320fac0d4804f01264024155896100e2133c82a8867028e0ba43358d29062a075401f861d024e205a068c3cd0e82439a058c1a9008616448278095013e013c04990090bda1aec1558bdb12c2019c04680710b6200342d780090746060423484db09c62ab41b7871f027610440af80558222044c31c4043812a01c4046804b045e15c40d185af08aa0e4422c845b00aa002404c8427084a02c444f88c3103623344628b610086174c5c68cec816301540048099091e02c402a8009013206a4454881905fe170c06483b31a9102c624785af072202c44958c13104902c60d48b61076e0eb41d5820118b90256038808d009616bc00480b1045e15c40d1845b08aa026402a8391084e10ac04a40cb8bb620ba058c04b0162034422f81a30ae6032c0fd40d1816201c4027804b0012024482781a308ba11841d18279155a01e46e685bf1bad02c6038808d009e012c2d7800907d602c45ae827901a2024482785ed0346082c220842901ba036c1c884db01ae2ab4075867f01d2040c46240eb80ce16c42d789cd0d2103a68278067011a013c2d8800d0b4a1a4423e810f025a11fc3178b8515c603ac2ed80e881d721fc46388c31196233c0cc856509de1c7206bc5af0722019c046800907d6013c2d8800d0d021a2423e810f08fe035c21080e9113e230c46688d111d22d82074c08d0352123c508866b1aaa305469f8d611a96099c4d740d78b5e0e442d888c5115624f44a1888d0b8a25044a3848f16ca1b2c3b6856516c214d43e783a90f710346004804f01620314113804b04f2119c0d181fb05e20baa058c071009606a405881a303f6024424b80cf8672267a058c08d0012012c0d480b1209e17b42f886bb2012258406c82ab0132029445f83d102f20ba2052c0a516cd02c600485af177e118c23383a30722026404ac09501360296100820319fd026e0d4889f1186033c5d48766812b36c45b38db318ce0eb446140938be2119c0b14071809e012c0d4800900e2024c2b881a3027e11642f7824320120792049c071009e30dc2f685f3009606a4004813f01d501c6027804b001a06a400485730d761ad422581a300e2090c2f582290fea1fac21482d70276138a038c04b0ae6068c0d480710be2118c2338beb15a501c6027804b0ae6068c5d9808d0d6a112c35d800d035200242f2845b08aa109c04c84e3027601c43d4814f01260ba451f80948047008401180b0812b22fc45d828707a1024e025817480e30234004809900960d740bc835d001a013c225813b011a06a433782eb022e0ba41ae82d70012026413e8a3f0335019e046804b0b5e0024038809b01ee060c03380a501ae15cc35a809303460d8c127825101a2) (ReplayFast.packedGroup 6 0xe477b826900e206d405680f101de00e40018ef31dfa16e477d8a17030a3bc20b6c071036a02b407780391cc101c603885bd033505460138c84819700bc0148c6880e301c401c8ebe80e3001c1b28071008e02b4065816d033603dc37e878302a2323c1e183a308323b042dc8ecb09a613040788bc71d9a1d640b981a309460b7c1c782a50816346a0a8c26900e205420cec40b071d066e762816d033645c48b0909722e2032c816879a833700e477a816d021a1d543868293006a0e9c065816d021a1d4c39a8269008e066c00b8203035a072c4e78c9a833705b4065829304062b620b6c0470b6a05b478b418d874e273a0b6c0470b6a2f3a090c00706ca3c12070cf0f01e237ea065cf150b7a3b1a047c00706ca023c055cbb11e01023e0478a3d1e29023e03280ab04d205b40018017003a023c0838d0e811f03c407780470f02088c00383650eb216ac007800d19423c9c69683c30746429c2b8859709ea1c6c8b384fb0a4a0384047913902420784311830d0d2102660da80ad01e2001c1b2812b0a5609a40238759033606741d18c37070e0f0c0c6864f043e1f540e381ed0196084404c849114c629841eb8a66833b011c0da80ad000e0d94134812b03361d6426984a308320e84260838f03460fc420587e9092243ec48b8a91003a2c820cdcf0300063c220c6c047070e09a400381c9038a449c14481cb009a09244ac8a2f0132005c626412b808e1d6426984a3000e0d940788173186a29341898a450a8e0e841c740ad815a02ae02385b5000e04ac055878106ca063461180212332070a0c6cc49004205b40c68207005e369a0c6c267004228840c68c4902d906363d290971a2d05b6101816c815704ac0108039015606348b68ef6831b011c2da80391fde3fc41018ad90512309c6e280611ba502ae02385b50072003c006818d03363fb40ef86b51d2a2c341128dcf00c202aa0cdc0390b723fa20c6c7ab0e6e402c0c6820300422c0c1448c271b8a0184514418d8d6a2c3410a8225141a367a095c039025637ca001c2030006270a0c2c6b5161a085407d87450e921cd43da846f06c204de2e5861a8257011c2da812b1c9616e42d08e52825704ac72485b90b423942095c12b00ca080c09b816da172371209bc20304d2000c2d081371a1e395a09bc12b0b42041c6fe412b800e0d946fa40ad8072446c2d08b3c815700bc1034047830a0674030816d015a00bc09585bd015603c40c6819b008e081c75e412b808e3aa2056c0ab08d6011c40340ab82da011c2de8ebd033607bc09180f50156011c0d540ab837202b421780ab008e04ac77181370eb643542839089148a05cc1898a4c826f06140ce8061008e04dc5e38eee826f05cc16f8a4d0626096c52282890a0e2f740e4412b808e07ea056c1d5042a072409b85f3092e193c81d40ab8832075410a8185033a02ac05680af0256066a0b3c5b91f9504ae02380391dc2085c107812303920a2402383a302561c3c38686df0f3a005c0b38cd90be2453c1e2860282cf059c023821308e1083e0e48289041e011c10c8167026e3a1c7448b1d149617cc74786b50559086602380391d0a03bc103818c842f00e402381c50be209448508f3e840f008437a41d583aa07bc103879f201606e40b38185033a0184023819b1dc605940fc8eef05be16e40b98eec8427078c84442078246011c01c800708e2141c1f790891dc2078e1d184f703c640ec32491a083df011c0dc81ef09b207ee2dc8eec83df011c72f41e38b2246820eac0471dc9070e0238fcc830b06140238ebd008e00e43c08ee083772c5421d807c8373011c01c8ee0835703c4772419d808e36720cdc0471d9d05460a88b330e7506560a887cd0e7505ce2d58172831b011c6f841858b7a05b20bdc20716d905de16f8507032d05ce26986b51b0a065a0b6c0471dcd05ae003836482cf0e8c00383ef05e60faa0b2c0651c89058e28b81a282bf09a40a84133868204ca0acc80d0a25054e1e1815312e20e8a0a9c7af20b105460ec80170361051e1998750828b06643d940cd80ba033208cc2b9053d019e192806681ab115c06a40c18b220302080c6110201045e5d28ba28223167c0ac410b857a271200cc019174103fe185895081fb0f0c49740fb80ca466a076c53702cd03ae2bd82e481d314842d34081800e0202011c0f70045039619a82d881bf183c3f840dd89fe199206dc02504e9035e00789b481a300941c040cf89fa1612065c20d049205ca026c465009a193204dc371002102560328ed2811b3b5c1498ec480e30194760405f87f6017c288902480df15ac70b406784aa0a72027c345067e04ea021c1a90b5e16c402580670086163c27a84f909f613dc31c8095009e01bc3719123181217a411482d10b1201e421d82f507ce244a037c04f012a019c02184f90b5e13dc2cf84fb094a15fc4ad81ff07ce07fc038404580760104022895b03fe2062027c09500ce16c402184f90b5e13d431986a30c7202342c784f70b3e105427d84e700960034004804f1176239c41f88db058e026c46e840d082e0f8403780cb04fa03dc3a6881d08a208dc62540cb91b620fc02582d105ea22840b280450195026e02184f7009e236c27d883f09ea238427c85af0b62019c31c858f0b3e105402581a906f6026c60482d105ea2dbc450409b8086)) (q (ReplayFast.packedGroup 6 0x294018802702da3144652883d198905b60b68201036a34a20d6c9ed13d627544fa89e5056e05120b6cca9004e36c206dc0db02da432c0d6801d002632a20d6cd35002e315206dc0db21962f940028735037a349c0d68d3a837b0ff47fe8f8b23063d6a0d8c21f149e068413d863111a5020e04187108183010c4ef80c0835b33040d8417183a22a2a060c1710182003c2178161135624544004171818210bc1d184d50986117417783d282db3ddc66c8f431fae07440aa40c1885e0da41d184f708ba0f0c0b080df0182068c2aa89330236053c26f40c18b1a105a007c42f01820d441ae835b02da047408f84fb06220c7c0b8800f07460d5c22e85810d1d003e21784fb08620fa429083a30346118c1e286490be217b482a908f04521a1400781c682db0d741a8842f086211fc27a839f07460d9402c816116d6290423183bf078a17c410a822902da3b94236879f201606e4774416d86ca016421783a3074a10c41a183810ef21dfc3bd877720161cf481a846d000a07040138caf231233aa0b0c3a3070a06b2060c161085e0e8c0608a3b070a2902060c161085e13d41cf836500b20e8c1d2909f08fe10c40d68b6b07d2290429084630182192481d85f1042a2b240b680db07021de43bf877b201640d40de81c1814a07d20dec0db1ed206f43c38a0d1a6106f62368f8a82db3b940de8cdd1ef6372c7a38d610062005c0b641bda0f206e60fa81b5840a080c69a41ad874611742a6841682c310bc08e811f09f60e7c0bc8a330aaa0fa20aac203200e06b20a5c065002e454a080c05d202a01c2079c20100ba1cf43739022809b0b9c2888b1d0c861fba007c67f001e01340aa85010c79019e163814a801f019c112800f038215142398765027613d4564878a809b17ac0e0800f044a15b408080f30a060e8c02640f3844a070400780f28203089400781c1020203ca0aac0670bce089400785eb038212fc06f81c3050a04ec56485ad0352140c5f68469002201b420485b68203090c0a781ec81e71d9409d4067844a15b400781c1035216cc42f8377009b1d945cf813a801f06a4007802b029a013434285b2809b070c0a6866f01de00ac00780070246090c1a381a105ee17ac0e081a907de058427382250bce2a342d986870cfa13d42808067179203cc026815502022abc55a8ab1152e288c5598ab70a620aec2b081450fc217dc614415581e62bac5768a35153e2b3c5788aef15e614c42b082b5065a1f8434d8c290bee4342026c4e70cde0bdc02681019bf61c8c76d40f38d961b1c3648b3e809b03cc364804d1792055408081b518510136223844508922aa402689a8836b14ec29a8ab882ab15942ae8a2681e72af45608a2b15962b1429d855d03321b1c881869a80cf13d40da81bd00ce05540f6406789ea139c07780f3024626ec27b84c300ce076c55e81b915822a8c5158acb153614ec222855d064a1b1c80e41db8d9204043098aa715322a845128ab91576111419285350b9e18dc77a841b1e01040655f8ac7154a28b454e8ac30a62111c19285652039019e015839300ce185c30a8b0b15ae2cb457b82550b9e3b5a033c1b9088a019c5988aff15ba095408040678d8e186456a8b2b15ea0ad4033855d0a6a1d8c2c541bd837a2abc55a8613156d06f60ed81bd1649076e30b8619165106f630a8b2682c3076c0a080f3000e15cc26d8161037a3eca0edc0f30bd6090c3d383a3077a3bb40eac5b91dcd070e2bd822521c105361a385730d8101ee1fe8d2480ef13cc8458a950dae076c0a6407380e625ec03b89fe80e701cc03d89ac835b080c0d641b996122aac30c8b128357357c2dc8d64816700c467c405780ae014405982450e49066e021906a800709a40014185804a281a0bfcd790e8d05b61008b4282a71b6c372878d0efe430a0a8c409071d04ae2ba8668824313ec5ba40f58aca061a038c0cd150e2632023c49d093e16da01cc0fd02a500ae01c812100563ac40158ea700564644003836500563ab4023807100560e6407a8eb9020e266475b40478056011c753412180563aaa023c02b00723aac023802b1bbe3ac207ac51121aa1d2c3ad8bc302c9011e0038365024601c401580470b6a03d475a81211d5e3ac42dc8eb702563e3475c90d50d2e0b9c3f98678824300ac8c940e98a5a447a038ceb3005700ac03890c4813310cc0d1402b80e23b64038802b1dad02560108098805700ac03880e9008e001c64883c306ca0e8c20c8fb102460f6c07a8ed51da602545e38edf0b7a16e475d812b1db903a603880f70b4238ea015c0711dae01c45b9873b02d603a404a801700e21b8401587811d7503a65b9873b01d21f346cd40e980ca01846e140cb819603a45408619151d03a630b86151505032e5358a690c262992056c0ad006a032a056c0ad1b2600ac63140ad806200bc0a84099891609cc84b80990f36072c3849121139d026660f8b23212d023e16b904280e3023c03881b5015a03dc02385b501c200e477c817f1e3a026400383650f0204846118b5b193e0f0c1d18419178e3c942dc812b1e4502660478bd1008d023e04c8039011e3bd204cc0e9011f01c43c08099011d03a61348071036a02b407880470b6a00e40b6819b2316000c6cf8ef31dfa00bc03085b903ba2d6c77d8d21192a061435a8ef10c8a10148b380e88337) (ReplayFast.packedGroup 6 0xf2000c42f0002002c1d184d909aa01d423190a10dd630da007c00f1599002e1b4800a801f2a2c0b881d91ef1002e005842f0002003c00d83ef01060fa41d1845d07e201642358431082e16342a9854d207601ec7778eeb1a3e3ba410286970bc61f1437380b303ed01ee61b86470c7a097468f807b03ba3aa2041c42f0746020c1f4401b8a0e003c005846b000210bc842805900361a8477784710f3e402c3d180b303ad006e000800b08d615a429385450a9605ac00f801a80f7397c0178d9c803710c400d80ad0002002c23585690a4e1664217908500b2141c61b89670392071c10a81cb08e21e7c3cd900b0e6a01ec4c687871d65006e005846b000215a42938599085e421402c8507186e1ab423890cb0f3e402c00d8d2916421fbc59d81f68037006c00e801318e101ee59081f8803f047c4d5811a801f003c000842f001611ac84280590862007c86584710f4a02446c88d9719ee03cc03d4091805e00c468a8e5901e6396a00fc42f0a0e0fa42178001001611ac84283a307e2003c1d2843100b22f941bf801f00f6032c733407b805e00d46cc401f803e00bc6cb89b719ed007e72c89b71a29003e000842f001611ac8428025003e3842005c001085e10c4005800f00f60fbc03480910192030478940c9885e01ec1f783a307d20e941f880690016003c048837f1a4a26dc75740c19b463b545d68ec280f7002c007836500d201ec048c0250b9101ee21880010016003c1b2805900d210bc2b485270b3230dc4b38091041a0f9403d80c11b6a3cb479c8bad1ebd0306141820313660ff43ed8a6e80f70004005800f06ca0164034842f0ad2149c2cc8c3712ce0244141820d06f20e8c27b83d30a92152c1d281c704460784190825d00f63abc10190d8812335dc7fe8f5b003e16f41008ae91f1501d6000842f0be217b40488772801f003c21783a309760324060400f80ea003c21784cf000205ac21883ef07d2133480884c709762c7c02c806907e20e8c1d280c90346154c06780d31a52036c6d340d38506039c0698d2d01b636aa073cd1d1dbe007c102869715260dfa069c29701a634bc6d680db803e00bc5f240d38d2e0b9c5798a3913d2282c057820519ed033e7928f231e3a34ac76d8297040a43d203ac00f085e133c000816b08620d9403483a3163e131c25d83a5019203040d183e92022154c1f882831cde39a46c88d151cba39ac00f82e70d2e01d457980af1471032e2de8e5a81931644000842f08c617c42f684cd0ee5030628e8162814307dc81e8b44801f10bc1d184c708e6033c1f4400b8016003c33d842f07460d941f180830729003e000842f01420fac1f480690a3a145c1d184f7099a003c231885a80e701cc61b40a1885e0e8c26384bb06d6133421783f1000211741b28059014202ce77780a385ce3b3a050cee91a3e08140fb87450f7e30dc3b987e4801710bc00583a31dca020e1778573160d01ce3b986c10be20d5460c402385ce025a005cf0d1dca10bc1f4800107d615a450285490b3210c403486a120e2039c2da8c991b4608347898d251e1e040c0648697134500060b58001085e010c1b483a306ca0e9402c800b134a020c0508073004609c4051874b0efa40dc059837f16f61cfc68240b387e20ff41f490451a19008e0118489074a3abc10180a30e961d143be873516f61eac1fe8d508047010c4d28023074a0e043bc877b201640d40518205040611b469d40a38086269427b81f703ea0b7c10a85f108c6463c007407380e6002c0218f1506d226940b5800121f20284041842f074613dc1b28059074a10c46c58e0f04e2391c2de8e1b13a611fc05183e90a0e148428d90cb0346009c1e28c7a81470e8c03e83a507e2117480d84170aa643640f182a104ba296431e40a186d205ac21780df02c22daa039c3690086002c6948083041a269421783a302d6000405083f116d60fa4290851b222605d41058073133a12247864073840201cc2448f5a81430da4081842f07460e940418eb3039a4362041c42f0746010c1ba800b0c0e16cc03e8369041a269430884f706ca01640b580010cde10c4041803b078a30dc00790330a362b9c1f482df07e23f340da81f70e961d1437d87bf0bc617840d5873f131e01fc11f845313161ffc37680d30dc202840518a12810710bc1d1804306ea002c30385b300fa0da44d284f708620f4c23185f1042a020c37c8d9d1a3e009c066400f8346105c2b483e8801710bc1d184f70016003c51d8387186e0fa435c85a28107336c2dc8cde801f16dc005c42f0746002c04183e908ba003c61b86b905dd020e21783a309ee148447f400f86d2083421783a308ba0da420b855307e2003c021848302d6000425a837520d641dc05980831bf61f7477540b39e1e020e08180ca80eb2fec3c3400f82d6060c000c42f018210c41f583a307d2146c29084f70346118c2f686bb0be2003c1df8b6b0c92137c616837500861a142d9867f036208a41b1806912c228cc07b82ab02760454500842f08620fac1d183e90a36148427b81a308c617b435d85f104520d8c32482ab045601a44b08a33078a07ac33f80830d1230b410a8b6b1d220efc10583a50a0e016412e866f04fe184406d800102da06b480381b301661fe40a2807501fe29f2059c0b31a6105164d08981132e268c15d814482db))) (q (q (ReplayFast.packedGroup 6 0x30421f408b80860a0c0d888d904363642011c00f0062012c2c8859f0126038c19e808b0045010602980430506003400481b11902212448c80411045008e018800f08b6115c029845902ea010c0d481ff07ce01e46408cc318d6008c6794093801e11642f740318062003c2bc812f031d00c6018800f009610cc21280a88063003c021828300960034004817d012600c4444892111b206642b08331012e36846d6818916f2142c8178571014a02bc1178d9f0882116c22c89190ede208c49183b1075e12a204bc09300860a0c018800f019a04d2018c00f0086024c07680af08ae115407a846b0b5e0e4405980a702fa04f40ba82e704de0b8c04b8dad0fae0094471888111ba00c42998b4905262e5207ac0430b5e0e4405980a702ea1f6c173826f012e36b401288db11ba00c45a5837b13c503b6007804301da060a04bc2e7043636b2049c00f0086025c052809281db170c053c175008606a47c240a5886e109c05740978352003c2f480430bd625840be8283009600340048889124224a44918561066a029c05280cd104605643388096814f010c14180a7001d036632b807a814f246c22a80a6819b116c053c571015d0296021804b0bae025e354892680e7010c02580090b22149c896400f80e6010c0078093820605d40d482e70e2d003e00780a5098e135404b400f814e012c02180a500e6003c0ba80cd09f6045c0d182e71b5a3c2420d81030746133c1e2809320120572066c17500e6010c052807b014e0b9c0a48dad1e12106c08184d90b823c9a053c04b008602942948073001e05d40d4894b014e01ec7c687db05c60b84173814917a636b47848bd70246086c018850d0a12237c06690e1111e061c39587312092203c0b486b110e2253c818834711e608a412f822b069d029e0258043014a14a44a5807302ea16c400681a908fa029c75c8dad1d9a086c46f900901b217b45698f1b03a622b206cc00f0086029408b807312ce1dcc0d984d10361029e021800d001219dc33a894f129a259c383873304aa23ca052c00907de0fac007812100120fbc1f5800f0086012c2c8859f08be117429385f120121d942f68773068e1fd40c084d120a901ce00780430506002448e807307d60fbc05380a511b102be02580a989f6068a052c121080211841068823118202a405240a7801201cc1f783eb00860a0c48e800f035225844c988c1014e17b422f8120814f0034004804305061d94444856d068e036427d882306d6029c0524073835a00340048043050606d4444891d001e012c27d80730ae6068c07688d9015e012c27d81a30b5e06a42f884a708be118c4538bbf17520e441d189190ece31aa076c573001a0024444891d008640242f38773068e248c32380d90fea24940de882280e7003c27d80430506248448e800d001206d44448565009616c40d489290be60cd44b0900900e6240406e8809101e412439880f5012e056c23e80f7021e045408986a711da21ac17680ec81bb010c141892102ea16c400681a90d624134338863f052a19044938f7d124a037423e40f582460cd407a41bd914e029c5d485d1095106d658f812f001d045e0978b1e801f003c07181170be506ae021804b0ade14a208bc00d0352013c22640e3808600348198967027501ce0d48961201215dc2f6400f801e010c141800d001206ac039884900860a0c48e800d00122c7c444811701c6010c4dc4117801a00240218283163e222407480e39202049c0ba81a91cc6045c6c8841b099a3982039c1ab163e003c03981b101c603a40d9c00d0b62141c23e84f502ea010c02581a905ce3c246d68ecd0526241c44283d70836029c48281031042118439040e9835203a2071c1b1163e05d402181a905ce3c246d68ecd0526086c07188df055e133420d8102836305d402182e71cdd01ce0d58b1f001e01cc6c881ad1296224c053882d036202bc47141b183621b3406c41b1a01206a44b0817500860a0c123857704521c54891810f04fd06b6021804b056101ce007804300960ac458f80430352214c4498127121a14b44b380728357003c04bc14900860a0c295892100f605d40d58e6f012e36b20d5c1ab1b46008c73241ab8a22398c04b8da0829301ec0ba80430b5e0b9c1378e6f1b5a06fc0128017004202cc6518dff01fa05b203dc0430a5605d414181a91efa3e144904073a23e17ca007c0430012421400483ef07d6010c141804b0352147403981a300f60a0423083a300a605241f381ab11ee02cc00788a68357010c141891903561c02039c00907de14741f580430b3e12f403941ab80860dac5a98b21041a3a2a0cec5b1001a00242504183886e040a0bec043009615ac294417595f206a475d4171809616bc1c9839509ee160a0b6c5c3020505ae20c8bc682c718344ae851d08f902661f484250131007e24e838f0786007a0b0c4a3071d007e25d849d01e2131c267838f072a0efc2d58a0f0346152c00f41458086275a08dc3c109ea0e3a081ced105ce3bf2073c0f1003d036e2da86091ea2154c3a040918786032c82e8091071e1a642d586c2819f125435b80ce81a712540ce40cf892a2df2064c3bf01920e32065c3bf071e032622a90588183134c0be40ad878e068a048c02b0725020e4848741085a282203dc403148501d62838bb88037130c0d1400b8c1a) (ReplayFast.packedGroup 6 0x11600780410036012c01186bd17aa068c35f8009018e13147ea404180860a0c01185eb123a179c491801b0d7a00fc480863f001e027c025800d0012191c49282bb0082222405f8565065a082c48c865b0fbe40bc0c4404180860a0c00d80230bd61af402580090cc203ac26c8527210a0364490402380860a0c01f8901003618fc00785b1001a002449486510d8a008c197812d11b2088411381a105ee010405a812b0176208c424891d0bda1acc5dd88a718020ae4408823b13ed010602182831252008c46c803f0b62006c32884f912020cbc31f800f013e05d4025800d0012222413c813f0ace02e40d1904d123a132440790850e6201ec1498794807f006c31f800f013e05d40218283001a06a4004804106960d3401f892512ce04e449488890046159c46c904d044e202c407908b0e62039409182a90f760b3416488a7109223b403b826b130d010602182830082259c4944041803618fc007809f02ea010c141800d03520024362802311b2089c01f8925027222240cc8567066a4134405880f100a422c39880e502460aa415982cd05921da442488ed04ca261a01fc64b0035008e356801b0c7e003c0218283009608541998bd50be610d421e817d034624842af904d1016422c27c80430506003c21a817d1242012c21e81a30876006c31f800d0b5e0024492822f09f6105425e8919109242243d683ab0dad006e02182830046006c09c89008037010c141802312e624a400d85f3001e10d40be89210abe236405b88230462067c0258b8717aa068c27383330bde1b140ba81a9007e0a5414581b7209a229c40588111776094484589f7124a196413281e505a223b201fc0430506008c4b98929003617cc007843502fa24842af88d9016e208c1188bd5170e027c02581470c820824492401b80460d1400d81230aea064200dc0430506008c00780bb123a02d44118449013e0034004801b12c62fdc49b8849025a229c492823b09c9006e02182830046003c05d80b500960024480803f13de01040d180430506008c4b98929065e0034004812f00362122020c0430506008c4b98929001e02ec48e80b5104611240cf85630bda1b1404f800908c6117c48c83eb123606ac490871d09e204bc423403f8aea008e0218283004624a40a680430506008c494800d001222240078175009606a446c80c5017a2ecc21a843d0bca06940be8c3d0d82248c273892112020d4c1aa82330ac22e94018c0430506240446c8331001e027c0ba800d0012062c396872f152a1d3c10e828b036e229c024907b15122122011c00d0012010c1418889001e027c0d486ad0ace0cd4018802312020abc09180e50e5e1cc43a7880f0d6200fc46c80c5176617bc21a817d124219c449381cf118208b410e804b001e10f40d18043050610d40be8921087612fc32b403f801a002402182831112003c04f81a90062008c48082af024603943968a950e620cd43628199067e0884155849902620d6c09682c9114e212449288ed09e6019c0858087007e230443590db1045008e006800900860a0c44483350ace1ab4007809f02ea012c14b864101ca249439884f9025a203c0118279027e02e40d1856907de0372018c00d0012010c1418889066a159c007809f209a203c39881888047012c00480c517660c0a00dc12302ea010c14181a909ce130c26284f509f213dc0b889251232190400d8efb1dda0ae41d683ab060d006e08c8f7f075a3e0a007c03100860a0c004800d009e212400d8b1f111201444808127001e012c11789190ae2008c2d881a9084a068c27c804111b240242f5857f008a194414d8c848083010c141804f0096003c2b88023084a068c27a891f09f216bc117897100120d94018800d1092006c58f888900a22404093891902ea06a402084e1176a067414a806f1cf20dec48d4041924a16c431f86510bca248c119804080a300c40218283001200340278849001e012c117891909e2006c58f88890ae2008c0d4896701d20abc325892911b218fc49283330ace0b1c212904d0346202c27a908b123e196416086110b0e42f4476404f8046010c00480a70b860d940814041889e173c3f3401b8046003c02585710082108c00d40418062003c2b8804b00aa0bd411780230352010422d845900e60f9c2688aad00a10106007857100620034027813b03260d5402080e30c0617ba02ac00f0ae200c4006804f0276064c1aa835314ad013e007804b045e008c018804f0b3e116c22c842300e6014c2688055059642641aa849880ab014c0d483e721e6014603c8912809f003c2b8804b045e010401880e30b6200342d781a3098a13d427c85ef009e0d8c16482cb023a18e489c805117d1013e0d482ab06aa180a020c0230062003c025800d03524024212804f0866064c0d180b10275008e018800f004601542c890e10116003c018805508ae116c0298023035207ac1f380410352323a045d009001a06a4027813b0e220aac32580d48083003c0118055084e115c22d803102ea010c14180e900820a4c0b6890080ab008c00785e9201200c4025822f0ae2068c27c857f03fe256c1f380548047003c0258023012601ec0458571003610fa049c00f009615c44fc843e8117008c007817500860a0c025808b0526024c2b8843f034612ec0a440938352240415785710096)) (q (ReplayFast.packedGroup 6 0x1b842dd875b21223c6a057c05f008200d4033800d008602bc35a802500ca0504586821522f202c405980ad0dc21d2c2dd8da5141a3c52059c2a71592437a058cdf7016637e2057c6b52055017e8ac804180ce010c02080af00be3bdc77e810303e5017e021800d00ce00d402f8040815f01040338035001a010c02f8ed11dee0fdc1018065004a02c4574879105120f740bb8a0a80bf00940a084d90172017c3c08065016e00bc3728a0721961b8436f847713c60fdc1f983f50a1a1cec3ad8df908fe12045e28bc10f7227cc094826304be0a24147834f03fa2ba2020c067006a11ac0218eab017e3ae47c68ea71d660fdc07c8eb50c0a010405740bf80ce00d40218eb307ee0dcc032837d090e3ad4020819a817b009c00b80b48177343c2dc804d1dad02e68258e68816f412c6d340ab8052432a033c0671dca00347858043015616ec77940b380ca0fdc3a1907481573abc8258f0c814f1e046d1406780ce3b9c0598034812b00a405a4067806a025400684d10086011405380ab004a183403340a7814e03c4266809a814f183402184cd014d02ae01580aa816b01942428b412215025601a80951dce02ce26685bb1dc10256021800d008a13441bb8095099a009430680a700cf16ec78a8e67006e019a053c0251dee019405340ad806e00cc6c840958056066a022ceb1099a011201ac0951e3202b40218eb7006a003204ac1d50126010c00680950f7902c60329074815b16ec77d40a7900641d204ac5b920963c52049c5bf176d02363d58dfe80bf412c76c4059852e00bc5c540359dda412c78f400d8086003475280591d9a00d402f8ecd1d923b1c0018eba80bf019476286630b6a3a94762807d1d8e323c0ec801704061b741738eba806b010c00680591d9a3a94524803500be3af4288802500ca3b1c1fb82030d0617342e383d880bf198c2668ec280b3003401a866300b200340218a491d4a017c03d8ec900ca3b1c1b8846b1d7609a40468021002e37b464780fd078600ac26983a308320f7c2838759148a128c0f4408d937e0b7c0b9819a80bf003475280351492010c75e86631d8e01941fb8203177a1d2c3e180fb0bc208542fa87c680b30034761800d006a29242668662806b3b14006ca490086017c1b8809308d616f404a8eb1001a14ac78d803503ce029a024c3710b6a029201ac07d078600ac1d18011083201645e3400d88d60dc403d819b1e2e136473380351dae0234134810d00921d5464d870d098206340b989e7001a2e9a053c2831d62326c78d8ed703a214441738a5281373bf477b8ed100c73f6c6f9405f97022924049809b0086465c3d08095004a16f478a83f709b2399c01a805f1a4e029c6d28063015902be8a390210f1e40d4839899481372e0404a8a490136465a056c0350309026e01285bd1e2a080c08281bb1b490026004809a8157002409240a98012077a053c00912bd029600489d08147002424140a18012188204fc00914b900460048010813b00242d940978a0e2912049d06d012602562de85c31de9024e2668a488117328c79280951bfd022600f849d01e2032c04884bb098e2dd406781a2810f0194865407d878624b41d1407b8012269203cc0a300ca28da03bc1071e2901ce0228eb080df041c76c406780ca054a025c1071d65010e3c9804b1d5a010c1b880ab1e023b4c2dd8ef109821e0426987591b42068c0378f0504d2019c01584d91e06398c0178073192e0f0c04a8e1f1bea0164251838f081605ec6914073802e0764741807280cf00247568ed300de3c141348f010b763bc43c987811b42012c055804306e211ac01c906b192e3c2400b81d9004e28bc144806680df002478085bb1de21e4c3c08da11da63ab4021804b08d616d44d280391e123c0c64b820305ce0184050405b85ce01843ae405585ce016a021cead1dc602ac03b80551dc6010c78180250f2601bc3c0873b1b421364731802f0211010e02a800900961e4c0e58141038a071c1448ed3137a37d478081d9192e2bec2608ae1043e134c021806d054605bc255827b023d01de782804b0f2600942d4873b0eb6286c76940738f26309c1ac8da080df080c80f40678f26072410a80612219012e02580559d323bc2028c3ad01a1013e26684c7097616d424d80db0192068a025ceff1e0213345d84049802e07441498a2e80833ac402080458b763aaa021c1a3067a2782020c04100023ab2020ceb30df20fdc0218d9700c60104758802b0b7a16e47528eb7099a088c7578ea706fa11fc2448deb008a130426c80490f1e409c025833d02de047c12e827b04ae0784831404b9d6216e475b84cd1d5e3acc37c83f7074601f404e8eb88093018c1ea90cf07ba10640f18f8c808b018c64683431a89010e75885bd22f901060048001013e00ac0368afa807f00244ef4031879202b2011c89700a5006e2aa808902f1003e1ca802b023d003619b82cb0551002600485bd00190026004817500860b9c78d400d814e002600780430506012c004801b00461af40208bd50346003449185e5018a1314330400d80860a0c00d85b1007e012c01186bd001e01045ea81a309ea247c273890111b20cac31f809f02ea003400485f5046617c421a817d124211f403d8293036e229c0228823016e093c4448561031600c4396812d05a2422c49282c111d9) (q (ReplayFast.packedGroup 6 0x28c00f80251f89003e0a0800e803f0dd4015910901463f144198fe51fce3f8451080590fb212dc568401d82823b82006c001001900560008eab00020054020802100f600741ba860700c202741dd801f0a46037c02380a10d220b7c01e8fc91c7e099c0bf401f877601847f08d691f8a3f8c1fe907501e61df43e2801f16f5010600a800100823bcc2db80a2808300540008ef300170514291800b01bd00864b68ef2802b000433780150c2200fc03d8020807b2da46e240219dc234840108ef6803b009400e8d58802b000401f800d80c2348400a8ef8800f00ac003836d080a00341f6403b8b7e3efa01bc003006e0894613843513622e1c09940398b7604046a94013803a004a01bc61f000500d677e80631ded00c6790808d1dbd00be2dd8fd8805b340c3c38df8805323dc1bf4009854e1c9c8b787610012437a013c5b50c1200f2011c47f0da5005610080148043080402e801d01e641d41fe877f0f8a1bec2f1807f1886122407f401f8b8e178200ac01d16022562009c05d00250006000800280270804574828921ed0046013805a8017124c005400f82ce3f1a006c1a71cfd002e1c584950131002604781ec800700d4021800900260054032800d001e000c3ab82e70a2243f45e3879f0832402c3d181d680071d5c020800b0b763c540018fdb1e2e014c6fb400b9dee026c001800b0b6a3be2007c39b001b010c03280150026008c004803506e20034260802d003e11ac29580310052134c3c087590346003c03e83c3005616d41d18011083201b45e3840b02c2022a007cca318ca144401790cb003a00846268c6f02de102c28f84a30ab2003c2da83190d4900a601b80291e36052c790403180ca39bc3c08d91006200e4640403185ce02f200fc01f099a01dc789402d8982019476f8e5d0062144426987810eb2068c6cd802f2196007401080171a3a37bc0168c908063133476a402d8816128c59a40158026002401a800d0086182c00a802d00ca011403d86b52056013401885bb1b4a106c11183df0a0e1a4c5a38a4480631ad40328ef51df209a4586821501f605543a287490f6a11bc09b402d802a00d400480130046003402580410086182c025802d00ca0dc4026803b0d6a035c81580ad22b6387c586806d042a03ec3a586e100424574305849d12fa132425e8519050a00c40a8403b80ca013403d86b51df22c34134821501f605543a481cb204e30140e3402d80ca00b47328f0d16b63c2a016c017007601940268203009e00b40a590131cce099c1348df700de014e2da800a809f39845ad8ef4809b1bdc77b404b808613340254015806a0024006801507360116021846b0095005676a8009099a0e6a009c023001200d400680431cb20194753804d1d720a0c0228eaf0a563e340278eab002600e4646401380ca013c75584c105ce00a48658013002a34646f584d30eb2068c28f816f081600ac759912b12d22b92027cb1d0dde0a246138d96809b01cc021800d006a0024022804b86e21ad40cd81730eb230dc58682df149a0c4c20c8215012e4102011c009006a0034021872709a2085426c801b00460104025839d02ca1d2c81b90fc80973bf4081877102ca1d2c3a4903704b2431c77c847f0b6a280a020d1411de5008e26c839a80370dc403d80a8801300d400680430012012c00d8eb71dba3c9c736802308d6138403280370072328201bc2e7002e0252011c0411dba3c9c00f806680370024021801b009a0024025801b0086003401a802308d60dc401b807d078600ac8538e1f0b2e167c27a811b09f6014c0428698804711ac7538eb9228e3e3442e8e588037024c00480430096019401a8b37180e12ec00d804f0786008c1d184c708b61ec40d180d30121013e2dc8e671e3637dc02a8c9a8037003400d8034803f16d4027807d1932005c02f401b86e203c400f8089093a004457e801b01cd017e7898e650fb6025464c404b809601040258092809b16fc768804d1df9012e0068043001200d40258eb71dba3c9c02f80679e46000c78f405f9e4e0b9c0328eb7024616d4027807d1e2232842888017010e3c64013805f03b236ac36e826704022c6404f8d2c8097012c00480bb0085012e0048043006a00340258067099e3c4c76a80779e1e000c7864067899e3aba025c5b5009e01f47578f130fb63b5464c8017016a009c0534039878605ac1d1403780ca16e478d8c9b1cce144400b80aa801300240498040801300dc235800d0086012c75b8edd00ca3c7c10180771d6e010c0328edd001a00d478c807b1e4609a402f8ca100720f0c033802b214e00242cb859f02360204209406787860e8c077814f00a621dc26a845b0945017e75b81950f0236aa025c0670085010653c8efa806f1fb401b80431df6041c77b40378086012c021800d006a00dc02f804100ce010c78f8e6d1e3201941018b5b1942022403bcce11bf901be78e8f1716b6327a033c5b900ed017e267804b9e22041c786404180de3b7201bc04b1d6d00d601b803522ca3b8201ac067006e010c754846b006a42247778ee900f243543a54035801a0dcc033803700860194754803508d63ba4101819b02e60b7c526831303ee29143a5850721a900de02180af00ce017c0208035001a00dc2dd8f1b0dde369201bcc2722660194144802522aa02c401b915e8163) (ReplayFast.packedGroup 5 0x400280030b864032002d11b000700dc0069159000600140068007004a4592003c007001a378c002c011000a004c006800b000600cc004806117061cec007803f01ae183401d400f80e23552004c033002e3e6a002c00300c200340028013002a2e0c39d874b0eb627cc1338df901e200fc69480f1007e003c100898d039607140e38215067e015c0f8808f029e0b7c5a8800905590056006800b00260054030802f17061cec3a5875b13e6099c00c803f01e237c200cc3670396071410a81b8802f01842cd40158066166a009c0030026002c0068061170616ec39d874b1dce46247864013801a00cc005806117061cec3a585bb1dce050401f8101231234a2005c00d001628c4005800d0006001c019803880170044005800d0006020c0308b830e761d6c50d85bb1e2d002e0058011942a0032005c00b000e000a005c00b000a00340308b830e761d6c50d811100660e5c1118491035e072c0e381c5043e3e940ab814f055a012400e801b14be13742b891a080170034019806117061cec3a5820704e206bc0e581c5042a00b2002c00522aa0032004c523032d0016002801722b60032002c00d142a000c0068009001601840198397169600143bf87350022004c00a82e71fd616ec7de401599463c845b98f1a802723dc01480d107e2008a008c03300c2001439a860906ea004400982e71fd616ec10186d90139004e777802700610046291810f01063b9c6f88f631925002e004800d001601840198b4b0dbe00143bf90270e6a286c030846b193e006402883f108fe1b4c79282e7002616fc88c8d2b1e4603844ec81628017018401980050e6a00540058eeb02be3b9a005c03300c2001439a800b003a00440af8f1a803b3c9417381431fd5005664f82692026080c64e400b8c1e035c0054009801a45040068015003a00cc03086e122ca0eb40a080190b7e0fc483a801f1cd2002478f401f92ea01d4035401d80660184649859b193900560068015003a007c25685b5207e0e541f8849100c22b6c8c38d26803f00cc030800522961cd41348f1d16e63c5a00ec00d003a16d41ba800d22a2099c05285bf1bf900760619150802b0dd401980610dbe001481387351436327c2da80a50b7e3282007c3770029003600780011da2000c00f806906ea0004006801d002a00d200ec01f000200fc003801d1de5001e003803e803f00340008efd0026348200ac0f11c3d0036000800d1da1003e0008eaa801b000c0008d9f000200540068375005644246bd400d86ea0054015800d0c0e0272006c015000200341ba802b2212001c00780610056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32703 : (runProg 6 (evenMask 217) (s32703,get4 s32703 0) p32703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h57 h66 h67 h77 h82 h85 h89 h107 h116 h117 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s32703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7821 u116 116),(R u1 Z3 1)⟩,⟨(R u21 Z1101 21),Z5163,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1954,(R Z6426 u116 116),Z1954,Z1954⟩,⟨(R u119 Z2876 119),(R Z7202 u82 82),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z275,Z4198,Z275,Z275⟩,⟨(R Z1356 u89 89),Z5491,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2138,(R (R Z6764 u13 13) u77 77),Z2138,Z2138⟩,⟨Z3135,(R Z7345 u89 89),Z3135,Z3135⟩⟩,⟨⟨Z478,Z4470,Z478,Z478⟩,⟨(R u32 Z1530 32),Z5752,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z6899,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3393,(R (R (R Z7462 u13 13) u77 77) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z743,Z4769,Z743,Z743⟩,⟨(R (R Z1736 u33 33) u50 50),Z6168,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z7030 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3644,(R Z7599 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u119 Z1184 119),Z5232,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2001 u55 55),Z6574,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2978,(R Z7238 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z305,Z4258,Z305,Z305⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨Z2176,(R (R Z6791 u13 13) u77 77),Z2176,Z2176⟩,⟨Z3190,(R Z7385 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R Z511 u66 66),Z4534,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1570,Z5815,Z1570,Z1570⟩,⟨Z2335,(R (R Z6937 u13 13) u77 77),Z2335,Z2335⟩,⟨Z3454,(R (R (R Z7482 u13 13) u77 77) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4810,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u107 Z1796 107),Z6260,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u112 Z2482 112),(R (R Z7074 u13 13) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3703,(R Z7695 u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z159,Z4068,Z159,Z159⟩,⟨(R u96 Z1229 96),Z5303,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,(R Z6664 u116 116),Z2030,Z2030⟩,⟨Z3006,Z7262,Z3006,Z3006⟩⟩,⟨⟨(R Z349 u67 67),Z4326,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1426 32),Z5644,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 Z2223 107),Z6811,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3260,(R (R Z7415 u13 13) u77 77),Z3260,Z3260⟩⟩,⟨⟨Z580,Z4602,Z580,Z580⟩,⟨(R u96 Z1604 96),Z5870,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R Z6956 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3510,(R Z7523 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z967,Z4934,Z967,Z967⟩,⟨Z1846,(R (R (R Z6329 u13 13) u77 77) u118 118),Z1846,Z1846⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7118 u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3813,(R (R Z7726 u89 89) u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4126,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1311,Z5434,Z1311,Z1311⟩,⟨(R u112 Z2071 112),Z6729,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3088,(R (R Z7298 u13 13) u77 77),Z3088,Z3088⟩⟩,⟨⟨Z391,Z4394,Z391,Z391⟩,⟨(R u21 Z1471 21),Z5707,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u107 Z2239 107),Z6849,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3325,(R (R Z7444 u13 13) u77 77),Z3325,Z3325⟩⟩,⟨⟨Z671,Z4706,Z671,Z671⟩,⟨(R u96 Z1651 96),Z6035,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),(R Z6996 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3572,(R (R Z7555 u82 82) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z1023,Z5070,Z1023,Z1023⟩,⟨Z1899,(R (R Z6377 u82 82) u116 116),Z1899,Z1899⟩,⟨(R (R Z2757 u50 50) u53 53),Z7181,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3859,(R Z7776 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5189,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1963,(R Z6504 u89 89),Z1963,Z1963⟩,⟨(R u113 Z2927 113),(R Z7207 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z282,Z4212,Z282,Z282⟩,⟨Z1360,Z5502,Z1360,Z1360⟩,⟨Z2145,(R Z6773 u116 116),Z2145,Z2145⟩,⟨Z3147,Z7355,Z3147,Z3147⟩⟩,⟨⟨Z489,Z4484,Z489,Z489⟩,⟨(R u32 Z1534 32),Z5771,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2300,Z6907,Z2300,Z2300⟩,⟨Z3412,(R (R Z7467 u13 13) u77 77),Z3412,Z3412⟩⟩,⟨⟨(R Z748 u13 13),Z4775,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1752,(R Z6190 u89 89),Z1752,Z1752⟩,⟨(R u48 Z2465 48),(R Z7042 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3660,(R Z7612 u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4018,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1195 u85 85),Z5243,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2010,(R Z6584 u118 118),Z2010,Z2010⟩,⟨Z2988,(R (R Z7243 u89 89) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z310,Z4274,Z310,Z310⟩,⟨(R Z1407 u89 89),Z5613,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2180,(R Z6796 u82 82),Z2180,Z2180⟩,⟨(R Z3208 u118 118),(R (R (R Z7401 u13 13) u77 77) u82 82),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z536 u9 9) u43 43),Z4550,(R (R Z536 u9 9) u43 43),(R (R Z536 u9 9) u43 43)⟩,⟨(R u32 Z1575 32),Z5835,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2345 u77 77),(R (R (R Z6941 u13 13) u77 77) u118 118),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3460,(R (R Z7490 u82 82) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4834,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,(R (R (R Z6306 u13 13) u77 77) u89 89),Z1820,Z1820⟩,⟨(R u112 Z2487 112),(R (R Z7079 u13 13) u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3710,(R (R Z7707 u89 89) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z184,Z4080,Z184,Z184⟩,⟨(R u96 Z1238 96),Z5309,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),(R Z6684 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R (R Z7278 u116 116) u118 118),Z3032,Z3032⟩⟩,⟨⟨Z354,Z4342,Z354,Z354⟩,⟨(R u96 Z1440 96),Z5649,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u107 Z2227 107),Z6816,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7420 u13 13) u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z588,Z4622,Z588,Z588⟩,⟨(R u96 Z1608 96),Z5902,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),(R Z6965 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3522,(R Z7528 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4957,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1859,(R (R Z6337 u13 13) u77 77),Z1859,Z1859⟩,⟨(R u51 Z2635 51),(R Z7125 u89 89),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3827,(R Z7736 u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4142,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,Z5440,Z1316,Z1316⟩,⟨Z2079,Z6735,Z2079,Z2079⟩,⟨Z3101,(R (R (R Z7302 u13 13) u77 77) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z403,Z4414,Z403,Z403⟩,⟨(R Z1489 u13 13),Z5724,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2253 48),(R Z6863 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3331,(R (R (R Z7448 u13 13) u77 77) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z695 u13 13),Z4720,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1655 96),(R Z6048 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 (R u107 Z2428 107) 112),Z7002,(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3614,(R Z7564 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5087,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1918 u117 117),(R (R Z6384 u82 82) u118 118),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u119 Z2823 119),Z7187,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3863,(R (R Z7782 u116 116) u118 118),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3886,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5213,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R Z1973 u118 118),(R Z6522 u89 89),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2946,(R Z7212 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z289,Z4226,Z289,Z289⟩,⟨Z1373,Z5507,Z1373,Z1373⟩,⟨Z2162,(R (R (R Z6782 u13 13) u77 77) u89 89),Z2162,Z2162⟩,⟨(R Z3156 u117 117),Z7363,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z497,Z4502,Z497,Z497⟩,⟨(R u96 Z1548 96),Z5785,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,(R Z6912 u118 118),Z2312,Z2312⟩,⟨Z3432,(R (R Z7472 u13 13) u77 77),Z3432,Z3432⟩⟩,⟨⟨(R Z773 u77 77),Z4781,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1761 u66 66),(R Z6211 u116 116),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2474 112),(R (R Z7053 u13 13) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3668,(R Z7620 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1209 32),Z5256,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,Z6604,Z2016,Z2016⟩,⟨Z2992,Z7248,Z2992,Z2992⟩⟩,⟨⟨Z326,Z4294,Z326,Z326⟩,⟨(R Z1412 u89 89),Z5627,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2184,(R (R Z6800 u82 82) u116 116),Z2184,Z2184⟩,⟨(R Z3235 u55 55),(R (R (R (R Z7405 u13 13) u77 77) u82 82) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u107 Z548 107),Z4562,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u32 Z1580 32),Z5850,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),(R Z6946 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3465,(R (R Z7496 u82 82) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4900,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1827,(R (R Z6312 u13 13) u77 77),Z1827,Z1827⟩,⟨(R u113 Z2519 113),(R Z7085 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3756,(R (R Z7712 u89 89) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4094,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5362,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z6718,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3047 u115 115),(R Z7285 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z377,Z4362,Z377,Z377⟩,⟨(R u96 Z1450 96),Z5671,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u107 Z2231 107),(R (R Z6833 u89 89) u116 116),(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7435 u13 13) u77 77) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z594,Z4654,Z594,Z594⟩,⟨(R u96 Z1643 96),Z5962,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),(R Z6985 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3543,(R Z7536 u82 82),Z3543,Z3543⟩⟩,⟨⟨Z992,Z5053,Z992,Z992⟩,⟨(R Z1869 u116 116),(R (R Z6344 u13 13) u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2646,Z7143,Z2646,Z2646⟩,⟨Z3832,Z7745,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z258,Z4158,Z258,Z258⟩,⟨Z1325,Z5459,Z1325,Z1325⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),(R Z6750 u82 82),(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57)⟩,⟨Z3108,(R Z7307 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),Z4434,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5729,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2260 48),(R Z6872 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3339,(R (R Z7453 u13 13) u77 77),Z3339,Z3339⟩⟩,⟨⟨Z716,Z4734,Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6081 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 (R u107 Z2432 107) 112),Z7013,(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3618,(R (R Z7582 u89 89) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5095,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1924,Z6413,Z1924,Z1924⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z7192 u13 13) u77 77),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨Z3870,Z7795,Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3986,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1159 21),Z5224,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1977,(R Z6548 u116 116),Z1977,Z1977⟩,⟨Z2965,(R Z7221 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z296 u66 66),Z4242,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1378,Z5591,Z1378,Z1378⟩,⟨Z2169,(R (R Z6786 u13 13) u77 77),Z2169,Z2169⟩,⟨Z3180,(R Z7377 u116 116),Z3180,Z3180⟩⟩,⟨⟨(R Z506 u66 66),Z4514,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1558 96),Z5801,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,(R (R (R Z6932 u13 13) u77 77) u82 82),Z2327,Z2327⟩,⟨Z3437,(R (R (R Z7477 u13 13) u77 77) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4802,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1771 51),(R Z6238 u82 82),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2478 112),(R (R Z7069 u13 13) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3688,(R Z7690 u89 89),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1216 32),Z5266,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,(R Z6630 u116 116),Z2021,Z2021⟩,⟨Z2996,Z7254,Z2996,Z2996⟩⟩,⟨⟨Z336,Z4310,Z336,Z336⟩,⟨(R u32 Z1419 32),Z5633,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2188,(R Z6807 u89 89),Z2188,Z2188⟩,⟨(R u119 Z3251 119),(R (R (R Z7410 u13 13) u77 77) u82 82),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u107 Z557 107),Z4582,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1600 96),Z5866,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R Z6951 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3493,(R (R Z7515 u82 82) u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u51 Z943 51),Z4923,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1837,(R (R Z6322 u13 13) u77 77),Z1837,Z1837⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7090 u82 82) u118 118),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3762,(R (R (R Z7718 u89 89) u116 116) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,Z4114,Z194,Z194⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5414,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6723,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,(R (R (R Z7293 u13 13) u77 77) u82 82),Z3075,Z3075⟩⟩,⟨⟨Z382,Z4378,Z382,Z382⟩,⟨(R u96 Z1457 96),Z5692,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u107 Z2235 107),Z6841,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3319,(R (R (R (R Z7439 u13 13) u77 77) u89 89) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z606,Z4670,Z606,Z606⟩,⟨(R u96 Z1647 96),(R Z5986 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2399,Z6992,Z2399,Z2399⟩,⟨Z3559,(R Z7543 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z1005,Z5062,Z1005,Z1005⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6348 u13 13) u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2749,(R Z7164 u118 118),Z2749,Z2749⟩,⟨Z3849,(R (R Z7754 u116 116) u118 118),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z265,Z4178,Z265,Z265⟩,⟨Z1349,Z5464,Z1349,Z1349⟩,⟨(R u107 Z2122 107),(R Z6758 u116 116),(R u107 Z2122 107),(R u107 Z2122 107)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7322,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z470,Z4454,Z470,Z470⟩,⟨(R u32 Z1520 32),Z5743,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6887 u82 82),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3375,(R (R Z7458 u13 13) u77 77),Z3375,Z3375⟩⟩,⟨⟨(R Z721 u77 77),Z4753,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1712,(R (R Z6111 u13 13) u77 77),Z1712,Z1712⟩,⟨(R u112 Z2436 112),(R (R Z7022 u116 116) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3635,(R Z7591 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5120,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1931,Z6418,Z1931,Z1931⟩,⟨(R Z2862 u55 55),(R (R (R Z7197 u13 13) u77 77) u118 118),(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3874,(R Z7805 u116 116),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7824 u118 118),(R u1 Z4 1)⟩,⟨(R u21 Z1102 21),Z5164,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1955,(R Z6428 u116 116),Z1955,Z1955⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z7204 u82 82) u89 89),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z276,Z4202,Z276,Z276⟩,⟨(R (R Z1357 u82 82) u89 89),Z5492,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2139,(R Z6765 u82 82),Z2139,Z2139⟩,⟨Z3141,(R (R Z7347 u89 89) u116 116),Z3141,Z3141⟩⟩,⟨⟨(R Z483 u9 9),Z4474,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1531 32),Z5757,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R (R Z6902 u13 13) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3394,(R (R (R Z7463 u13 13) u77 77) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z744,Z4770,Z744,Z744⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6174 u13 13) u77 77),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2459 48),Z7035,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3649,Z7603,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u119 Z1192 119),Z5239,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2004,Z6576,Z2004,Z2004⟩,⟨Z2979,(R Z7240 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z307,Z4262,Z307,Z307⟩,⟨Z1395,Z5605,Z1395,Z1395⟩,⟨Z2177,(R (R Z6792 u13 13) u77 77),Z2177,Z2177⟩,⟨Z3191,(R Z7386 u116 116),Z3191,Z3191⟩⟩,⟨⟨Z512,Z4538,Z512,Z512⟩,⟨Z1572,Z5816,Z1572,Z1572⟩,⟨Z2338,(R (R Z6938 u13 13) u77 77),Z2338,Z2338⟩,⟨Z3455,(R (R Z7486 u13 13) u77 77),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4811,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z6294 u13 13) u77 77) u82 82),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),(R (R Z7075 u13 13) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3704,(R Z7696 u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z160,Z4070,Z160,Z160⟩,⟨(R u96 Z1232 96),Z5305,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),(R Z6668 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z3017 51),(R Z7267 u118 118),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z351 u67 67),Z4330,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1430 32),Z5645,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2224 107),(R Z6812 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3264,(R (R Z7416 u13 13) u77 77),Z3264,Z3264⟩⟩,⟨⟨Z581,Z4606,Z581,Z581⟩,⟨(R u96 Z1605 96),Z5871,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R Z6958 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3515,(R Z7524 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R Z984 u115 115),Z4935,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1848,(R (R (R Z6330 u13 13) u77 77) u118 118),Z1848,Z1848⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7120 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3816,(R Z7731 u89 89),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4130,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1312,Z5435,Z1312,Z1312⟩,⟨(R u112 Z2073 112),Z6732,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3094,(R (R Z7299 u13 13) u77 77),Z3094,Z3094⟩⟩,⟨⟨Z392,Z4402,Z392,Z392⟩,⟨(R u21 Z1477 21),Z5712,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u107 Z2240 107),(R Z6850 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3326,(R (R Z7445 u13 13) u77 77),Z3326,Z3326⟩⟩,⟨⟨(R Z692 u13 13),Z4710,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1652 96),(R (R Z6042 u13 13) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6998,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3579,(R (R Z7556 u82 82) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z1036 u82 82),Z5071,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1901,(R (R Z6378 u82 82) u116 116),Z1901,Z1901⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7182 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3860,(R Z7777 u118 118),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5191,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1968,(R (R Z6510 u89 89) u116 116),Z1968,Z1968⟩,⟨(R u113 Z2930 113),(R Z7208 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z283,Z4214,Z283,Z283⟩,⟨Z1362,Z5504,Z1362,Z1362⟩,⟨Z2146,Z6777,Z2146,Z2146⟩,⟨(R Z3152 u117 117),(R Z7356 u116 116),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z491,Z4486,Z491,Z491⟩,⟨(R u32 Z1535 32),Z5772,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2303,Z6909,Z2303,Z2303⟩,⟨Z3418,(R (R (R Z7468 u13 13) u77 77) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z749,Z4776,Z749,Z749⟩,⟨Z1755,(R Z6192 u89 89),Z1755,Z1755⟩,⟨(R u48 Z2471 48),(R Z7048 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3661,(R Z7613 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4022,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z5244,Z1201,Z1201⟩,⟨(R u119 Z2013 119),Z6594,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2989,(R Z7245 u89 89),Z2989,Z2989⟩⟩,⟨⟨Z316,Z4278,Z316,Z316⟩,⟨(R Z1408 u89 89),Z5614,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2181,(R Z6797 u82 82),Z2181,Z2181⟩,⟨(R Z3210 u118 118),(R (R (R Z7402 u13 13) u77 77) u82 82),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z4554,(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,⟨(R u32 Z1577 32),Z5844,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2346 u77 77),(R (R Z6943 u13 13) u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3462,(R Z7491 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z894,Z4848,Z894,Z894⟩,⟨Z1821,(R (R (R Z6307 u13 13) u77 77) u89 89),Z1821,Z1821⟩,⟨(R u113 Z2508 113),(R (R Z7080 u13 13) u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3733,(R Z7709 u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z185,Z4082,Z185,Z185⟩,⟨(R u96 Z1241 96),Z5310,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),(R Z6688 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u107 Z3035 107),(R Z7280 u116 116),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z356,Z4350,Z356,Z356⟩,⟨(R u96 Z1444 96),Z5650,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u107 Z2228 107),Z6817,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7421 u13 13) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z590,Z4630,Z590,Z590⟩,⟨(R u32 Z1629 32),(R Z5934 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),(R Z6966 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3524,(R Z7532 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z989,Z4984,Z989,Z989⟩,⟨(R Z1865 u116 116),(R (R Z6338 u13 13) u77 77),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u51 Z2637 51),(R Z7132 u118 118),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3829,Z7739,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4146,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z5441,Z1317,Z1317⟩,⟨Z2083,(R Z6742 u116 116),Z2083,Z2083⟩,⟨(R Z3103 u116 116),(R (R Z7304 u13 13) u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z404,Z4422,Z404,Z404⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5725,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6864 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3333,(R (R Z7450 u13 13) u77 77),Z3333,Z3333⟩⟩,⟨⟨Z697,Z4722,Z697,Z697⟩,⟨(R u96 Z1656 96),(R Z6058 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),(R Z7004 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3615,(R Z7565 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R Z1040 u116 116),Z5090,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1920 u117 117),(R Z6394 u82 82),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u119 Z2833 119),(R (R (R Z7188 u13 13) u77 77) u82 82),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3866,(R Z7784 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3974,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1147 u82 82) u118 118),Z5214,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z1974 u118 118),(R Z6529 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2958,(R Z7216 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z293,Z4234,Z293,Z293⟩,⟨Z1374,Z5508,Z1374,Z1374⟩,⟨Z2164,(R (R Z6783 u13 13) u77 77),Z2164,Z2164⟩,⟨(R Z3157 u117 117),(R Z7364 u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z498,Z4506,Z498,Z498⟩,⟨(R u96 Z1549 96),Z5786,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2318 u13 13),Z6914,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3433,(R (R Z7473 u13 13) u77 77),Z3433,Z3433⟩⟩,⟨⟨(R Z774 u77 77),Z4782,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1762 u66 66),(R Z6212 u116 116),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2475 112),Z7055,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3670,(R Z7621 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1210 32),Z5257,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2017 119),(R Z6608 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2993,Z7249,Z2993,Z2993⟩⟩,⟨⟨Z329,Z4298,Z329,Z329⟩,⟨Z1413,Z5628,Z1413,Z1413⟩,⟨Z2185,(R Z6803 u82 82),Z2185,Z2185⟩,⟨(R Z3236 u55 55),(R (R (R (R Z7406 u13 13) u77 77) u82 82) u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z550,Z4570,Z550,Z550⟩,⟨(R u32 Z1581 32),Z5852,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3467,(R Z7498 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4903,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1828,(R (R Z6314 u13 13) u77 77),Z1828,Z1828⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z7086 u82 82),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3758,(R (R Z7713 u89 89) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4102,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z5368,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),(R Z6720 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,Z7290,Z3052,Z3052⟩⟩,⟨⟨Z378,Z4366,Z378,Z378⟩,⟨(R u96 Z1451 96),Z5679,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u107 Z2232 107),(R (R Z6834 u89 89) u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7436 u13 13) u77 77) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z599,Z4658,Z599,Z599⟩,⟨(R u96 Z1644 96),(R (R Z5970 u13 13) u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R (R Z6986 u89 89) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3553,(R Z7537 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z993,Z5056,Z993,Z993⟩,⟨(R Z1870 u116 116),(R (R Z6345 u13 13) u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2647,Z7144,Z2647,Z2647⟩,⟨Z3842,Z7747,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z261,Z4162,Z261,Z261⟩,⟨Z1327,Z5460,Z1327,Z1327⟩,⟨(R u107 Z2110 107),Z6751,(R u107 Z2110 107),(R u107 Z2110 107)⟩,⟨Z3109,(R (R Z7309 u82 82) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z447 65),Z4438,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5730,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R Z6873 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3341,(R (R Z7454 u13 13) u77 77),Z3341,Z3341⟩⟩,⟨⟨Z717,Z4736,Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6084 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 (R u107 Z2433 107) 112),Z7015,(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3619,(R (R Z7583 u89 89) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5097,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1925,Z6414,Z1925,Z1925⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7193 u13 13) u77 77),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨Z3871,(R Z7798 u118 118),Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3990,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1160 21),Z5227,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1990,Z6562,Z1990,Z1990⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7222 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z298 u66 66),Z4246,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1380,Z5595,Z1380,Z1380⟩,⟨Z2170,(R (R (R Z6787 u13 13) u77 77) u116 116),Z2170,Z2170⟩,⟨Z3181,(R Z7378 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R Z507 u66 66),Z4518,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1559 96),Z5809,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,(R (R Z6933 u13 13) u77 77),Z2329,Z2329⟩,⟨Z3439,(R (R (R Z7478 u13 13) u77 77) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4804,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1775 51),(R Z6240 u82 82),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2479 112),(R (R (R Z7071 u13 13) u77 77) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3697,(R (R Z7691 u89 89) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,⟨(R u32 Z1218 32),Z5288,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2022 119),Z6646,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2997,Z7258,Z2997,Z2997⟩⟩,⟨⟨Z346,Z4314,Z346,Z346⟩,⟨(R u32 Z1420 32),Z5634,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u107 Z2217 107),Z6808,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u119 Z3252 119),(R (R (R Z7412 u13 13) u77 77) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4586,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1601 96),Z5867,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R Z6952 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3495,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u51 Z945 51),Z4924,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1843,(R (R Z6324 u13 13) u77 77),Z1843,Z1843⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7092 u82 82),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3763,(R (R Z7720 u89 89) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4118,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5416,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6724,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3077,(R (R Z7294 u13 13) u77 77),Z3077,Z3077⟩⟩,⟨⟨Z383,Z4382,Z383,Z383⟩,⟨(R u96 Z1458 96),Z5704,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u107 Z2236 107),(R Z6842 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3321,(R (R (R Z7441 u13 13) u77 77) u89 89),Z3321,Z3321⟩⟩,⟨⟨Z614,Z4694,Z614,Z614⟩,⟨(R u96 Z1648 96),(R Z6005 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,Z6993,Z2401,Z2401⟩,⟨Z3560,(R (R Z7547 u82 82) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z1008,Z5064,Z1008,Z1008⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6358 u82 82) u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2750,Z7175,Z2750,Z2750⟩,⟨Z3854,(R Z7756 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z267,Z4182,Z267,Z267⟩,⟨Z1352,Z5476,Z1352,Z1352⟩,⟨(R u107 Z2125 107),(R Z6759 u118 118),(R u107 Z2125 107),(R u107 Z2125 107)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7326 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z471,Z4458,Z471,Z471⟩,⟨(R u32 Z1521 32),Z5744,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6888,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3378,(R (R Z7459 u13 13) u77 77),Z3378,Z3378⟩⟩,⟨⟨Z723,Z4761,Z723,Z723⟩,⟨Z1723,(R (R Z6112 u13 13) u77 77),Z1723,Z1723⟩,⟨(R u112 Z2437 112),(R Z7024 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3637,(R Z7592 u118 118),Z3637,Z3637⟩⟩,⟨⟨Z1095,Z5126,Z1095,Z1095⟩,⟨Z1934,Z6420,Z1934,Z1934⟩,⟨(R Z2864 u55 55),(R (R Z7199 u13 13) u77 77),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3875,(R Z7809 u118 118),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3880,(R Z7847 u118 118),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1105 21),Z5176,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1957,(R Z6432 u118 118),Z1957,Z1957⟩,⟨(R u113 Z2921 113),(R Z7205 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z277,Z4206,Z277,Z277⟩,⟨(R (R Z1358 u82 82) u89 89),Z5493,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2141,Z6766,Z2141,Z2141⟩,⟨Z3143,Z7353,Z3143,Z3143⟩⟩,⟨⟨(R Z484 u9 9),Z4478,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1532 32),Z5759,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R Z6903 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3395,(R (R Z7465 u13 13) u77 77),Z3395,Z3395⟩⟩,⟨⟨(R Z745 u13 13),Z4771,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1749,(R Z6178 u82 82),Z1749,Z1749⟩,⟨(R u48 Z2460 48),(R (R Z7038 u13 13) u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3651,Z7605,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u119 Z1193 119),Z5240,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2006 119),(R Z6578 u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2984,(R Z7241 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z308,Z4266,Z308,Z308⟩,⟨Z1404,Z5606,Z1404,Z1404⟩,⟨Z2178,(R Z6793 u82 82),Z2178,Z2178⟩,⟨(R Z3206 u118 118),(R (R (R Z7398 u13 13) u77 77) u82 82),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z517,Z4542,Z517,Z517⟩,⟨(R u32 Z1573 32),Z5820,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2343 u77 77),(R (R Z6939 u13 13) u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3456,(R (R Z7487 u13 13) u77 77),Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4812,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,(R (R (R Z6296 u13 13) u77 77) u82 82),Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R (R (R Z7076 u13 13) u77 77) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3706,(R (R Z7699 u89 89) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z161,Z4074,Z161,Z161⟩,⟨(R u96 Z1235 96),Z5307,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6672 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3022 u43 43) u57 57),(R Z7272 u116 116),(R (R Z3022 u43 43) u57 57),(R (R Z3022 u43 43) u57 57)⟩⟩,⟨⟨(R Z352 u67 67),Z4334,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1431 32),Z5647,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u107 Z2225 107),(R Z6813 u118 118),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7417 u13 13) u77 77) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z586,Z4610,Z586,Z586⟩,⟨(R u96 Z1606 96),Z5872,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),Z6961,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3517,(R (R Z7525 u82 82) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4939,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1851,(R (R (R Z6331 u13 13) u77 77) u118 118),Z1851,Z1851⟩,⟨(R u51 Z2633 51),(R (R Z7122 u89 89) u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3817,Z7734,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4134,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1314,Z5436,Z1314,Z1314⟩,⟨(R u112 Z2074 112),(R (R Z6733 u13 13) u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3099 u116 116),(R (R Z7300 u13 13) u77 77),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z398,Z4406,Z398,Z398⟩,⟨(R u21 Z1481 21),Z5720,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u107 Z2241 107),(R Z6857 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3327,(R (R Z7446 u13 13) u77 77),Z3327,Z3327⟩⟩,⟨⟨(R Z693 u13 13),Z4714,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1653 96),(R Z6045 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6999,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3591,(R (R Z7558 u82 82) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5073,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1906,(R (R Z6380 u82 82) u116 116),Z1906,Z1906⟩,⟨(R u119 Z2821 119),Z7185,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3861,Z7779,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5192,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R Z1971 u118 118),(R (R Z6512 u89 89) u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2933 113),(R (R Z7209 u82 82) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z287,Z4218,Z287,Z287⟩,⟨Z1371,Z5505,Z1371,Z1371⟩,⟨Z2156,(R (R (R Z6779 u13 13) u77 77) u82 82),Z2156,Z2156⟩,⟨(R Z3153 u117 117),Z7359,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z492,Z4494,Z492,Z492⟩,⟨(R u96 Z1546 96),Z5781,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,Z6910,Z2306,Z2306⟩,⟨Z3424,(R (R (R Z7469 u13 13) u77 77) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R Z771 u77 77),Z4779,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1759,Z6198,Z1759,Z1759⟩,⟨(R u112 Z2472 112),Z7050,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3665,Z7615,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1203 32),Z5245,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,Z6596,Z2014,Z2014⟩,⟨Z2990,(R Z7246 u89 89),Z2990,Z2990⟩⟩,⟨⟨Z319,Z4282,Z319,Z319⟩,⟨(R Z1409 u89 89),Z5624,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2182,(R Z6798 u82 82),Z2182,Z2182⟩,⟨Z3211,(R (R (R Z7403 u13 13) u77 77) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z542 107),Z4556,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 Z1578 32),Z5848,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2347 u77 77),(R (R Z6944 u13 13) u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3463,(R Z7494 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4869,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,(R (R (R Z6308 u13 13) u77 77) u89 89),Z1822,Z1822⟩,⟨(R u113 Z2509 113),(R (R Z7081 u13 13) u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3735,(R Z7710 u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z186,Z4086,Z186,Z186⟩,⟨(R u96 Z1242 96),Z5312,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R (R Z6716 u13 13) u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u107 Z3037 107),(R Z7281 u116 116),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z357,Z4354,Z357,Z357⟩,⟨(R u96 Z1445 96),Z5652,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u107 Z2229 107),(R Z6829 u89 89),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7422 u13 13) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z591,Z4642,Z591,Z591⟩,⟨(R u32 Z1636 32),Z5954,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),(R Z6982 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3525,(R (R Z7533 u82 82) u116 116),Z3525,Z3525⟩⟩,⟨⟨Z990,Z5001,Z990,Z990⟩,⟨(R Z1867 u116 116),(R (R Z6340 u13 13) u77 77),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u51 Z2638 51),(R Z7139 u116 116),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3830,(R Z7742 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4150,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1322,Z5453,Z1322,Z1322⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R Z6743 u118 118),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57)⟩,⟨(R Z3104 u116 116),(R (R Z7305 u13 13) u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z405,Z4426,Z405,Z405⟩,⟨(R (R Z1514 u85 85) u89 89),Z5727,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z6869 u116 116) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3335,(R (R Z7451 u13 13) u77 77),Z3335,Z3335⟩⟩,⟨⟨Z714,Z4730,Z714,Z714⟩,⟨(R u96 Z1657 96),Z6066,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z7009,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3616,(R Z7578 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5091,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1922 u117 117),(R Z6398 u82 82),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7189 u13 13) u77 77),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z3868,(R Z7789 u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3978,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,Z5217,Z1148,Z1148⟩,⟨(R Z1975 u118 118),Z6534,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2959,Z7217,Z2959,Z2959⟩⟩,⟨⟨(R Z294 u66 66),Z4238,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1375,Z5583,Z1375,Z1375⟩,⟨Z2167,(R (R Z6784 u13 13) u77 77),Z2167,Z2167⟩,⟨Z3158,(R Z7365 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z501,Z4510,Z501,Z501⟩,⟨(R u96 Z1556 96),Z5788,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2319 u13 13),(R (R Z6917 u13 13) u77 77),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3434,(R (R (R (R Z7474 u13 13) u77 77) u116 116) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z775,Z4800,Z775,Z775⟩,⟨(R Z1763 u66 66),Z6224,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2476 112),Z7066,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3680,(R Z7688 u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1212 32),Z5260,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2019 119),Z6624,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2994,(R Z7251 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z334,Z4302,Z334,Z334⟩,⟨(R u32 Z1414 32),Z5629,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2186,(R Z6804 u82 82),Z2186,Z2186⟩,⟨(R u119 Z3248 119),(R (R (R Z7408 u13 13) u77 77) u82 82),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u107 Z551 107),Z4574,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u32 Z1582 32),Z5864,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R Z6949 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3488,(R (R Z7513 u82 82) u89 89),Z3488,Z3488⟩⟩,⟨⟨Z936,Z4904,Z936,Z936⟩,⟨Z1831,(R (R Z6318 u13 13) u77 77),Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R Z7088 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3759,(R Z7715 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4106,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1255,Z5381,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z6721,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,Z7291,Z3054,Z3054⟩⟩,⟨⟨Z379,Z4370,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5690,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u107 Z2233 107),(R Z6836 u89 89),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3317,(R (R (R Z7437 u13 13) u77 77) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z600,Z4662,Z600,Z600⟩,⟨(R u96 Z1645 96),(R Z5974 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),(R (R Z6987 u89 89) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3555,(R Z7539 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z999,Z5058,Z999,Z999⟩,⟨Z1871,(R (R Z6346 u13 13) u77 77),Z1871,Z1871⟩,⟨Z2648,(R (R Z7158 u116 116) u118 118),Z2648,Z2648⟩,⟨Z3847,(R Z7748 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z262,Z4170,Z262,Z262⟩,⟨Z1328,Z5462,Z1328,Z1328⟩,⟨(R u107 Z2113 107),(R Z6753 u89 89),(R u107 Z2113 107),(R u107 Z2113 107)⟩,⟨Z3115,(R Z7312 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4442,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5735,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6884,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3352,(R (R (R Z7455 u13 13) u77 77) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z719 u77 77),Z4742,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6108,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R Z7016 u116 116),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3620,(R Z7585 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5100,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1929,Z6415,Z1929,Z1929⟩,⟨Z2840,(R (R Z7194 u13 13) u77 77),Z2840,Z2840⟩,⟨Z3872,Z7801,Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3994,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1173 u55 55),Z5230,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1992,Z6570,Z1992,Z1992⟩,⟨(R (R Z2970 u50 50) u57 57),Z7224,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z299 u66 66),Z4250,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1381,Z5596,Z1381,Z1381⟩,⟨Z2171,(R (R (R Z6788 u13 13) u77 77) u118 118),Z2171,Z2171⟩,⟨Z3182,Z7380,Z3182,Z3182⟩⟩,⟨⟨(R Z509 u66 66),Z4522,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1560 96),Z5810,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,(R (R (R Z6935 u13 13) u77 77) u89 89),Z2332,Z2332⟩,⟨Z3451,(R (R (R Z7480 u13 13) u77 77) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4806,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1784 51),Z6244,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2480 112),(R (R Z7072 u13 13) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3699,(R (R Z7692 u89 89) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z146,Z4064,Z146,Z146⟩,⟨(R u32 Z1219 32),Z5289,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2023 119),(R (R Z6656 u116 116) u118 118),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2998,(R Z7259 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R Z347 u67 67),Z4318,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1424 32),Z5635,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2218 107),Z6809,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R u119 Z3254 119),(R (R Z7413 u13 13) u77 77),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z565,Z4590,Z565,Z565⟩,⟨(R u96 Z1602 96),Z5868,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R (R Z6953 u82 82) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3496,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u51 Z955 51),Z4929,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1844,(R (R (R Z6326 u13 13) u77 77) u116 116),Z1844,Z1844⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7093 u82 82),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3764,(R (R Z7724 u89 89) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4122,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1307,Z5417,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R Z6725 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3078,(R (R (R Z7296 u13 13) u77 77) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z386,Z4386,Z386,Z386⟩,⟨Z1463,Z5705,Z1463,Z1463⟩,⟨(R u107 Z2237 107),(R Z6843 u118 118),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3322,(R (R (R Z7442 u13 13) u77 77) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z616,Z4698,Z616,Z616⟩,⟨(R u96 Z1649 96),(R Z6006 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z6994,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3561,(R Z7549 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z1014,Z5066,Z1014,Z1014⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6366 u82 82),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2754,Z7178,Z2754,Z2754⟩,⟨Z3855,(R Z7760 u118 118),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z270,Z4190,Z270,Z270⟩,⟨(R (R Z1354 u82 82) u89 89),Z5479,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2134,Z6761,Z2134,Z2134⟩,⟨Z3132,Z7330,Z3132,Z3132⟩⟩,⟨⟨Z472,Z4462,Z472,Z472⟩,⟨(R u32 Z1522 32),Z5749,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R Z6890 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3384,(R (R Z7460 u13 13) u77 77),Z3384,Z3384⟩⟩,⟨⟨Z741,Z4767,Z741,Z741⟩,⟨(R (R Z1733 u33 33) u50 50),Z6120,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z7028 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3639,Z7594,Z3639,Z3639⟩⟩,⟨⟨(R u21 Z1096 21),Z5137,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1943,Z6421,Z1943,Z1943⟩,⟨(R Z2865 u55 55),(R (R Z7200 u13 13) u77 77),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3876,(R (R Z7818 u116 116) u118 118),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z5186,Z1114,Z1114⟩,⟨Z1959,(R Z6500 u89 89),Z1959,Z1959⟩,⟨(R u113 Z2924 113),(R Z7206 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z281,Z4210,Z281,Z281⟩,⟨(R Z1359 u82 82),Z5501,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2144,(R Z6768 u89 89),Z2144,Z2144⟩,⟨Z3144,Z7354,Z3144,Z3144⟩⟩,⟨⟨Z488,Z4482,Z488,Z488⟩,⟨(R u32 Z1533 32),Z5760,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z6906 u89 89),Z2295,Z2295⟩,⟨Z3397,(R (R Z7466 u13 13) u77 77),Z3397,Z3397⟩⟩,⟨⟨(R Z747 u13 13),Z4773,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1750,(R Z6180 u82 82),Z1750,Z1750⟩,⟨(R u48 Z2462 48),Z7040,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3656,(R Z7607 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4014,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u119 Z1194 119),Z5242,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2009 119),(R Z6580 u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2985,(R (R Z7242 u89 89) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z309,Z4270,Z309,Z309⟩,⟨Z1406,Z5610,Z1406,Z1406⟩,⟨Z2179,(R (R Z6795 u82 82) u89 89),Z2179,Z2179⟩,⟨Z3207,(R (R (R (R Z7400 u13 13) u77 77) u82 82) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z518,Z4546,Z518,Z518⟩,⟨(R u32 Z1574 32),Z5821,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2344 u77 77),(R (R (R Z6940 u13 13) u77 77) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3458,(R (R Z7488 u13 13) u77 77),Z3458,Z3458⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4831,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1819,(R (R Z6298 u13 13) u77 77),Z1819,Z1819⟩,⟨(R u112 Z2485 112),(R (R (R Z7077 u13 13) u77 77) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3708,(R (R Z7700 u89 89) u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,Z4078,Z164,Z164⟩,⟨(R u96 Z1236 96),Z5308,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6680 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u107 Z3031 107),(R Z7273 u118 118),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z353,Z4338,Z353,Z353⟩,⟨(R u32 Z1432 32),Z5648,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u107 Z2226 107),Z6815,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7418 u13 13) u77 77) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z587,Z4614,Z587,Z587⟩,⟨(R u96 Z1607 96),(R (R Z5895 u13 13) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),Z6964,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3521,(R (R Z7526 u82 82) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4945,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1857,(R (R (R Z6332 u13 13) u77 77) u118 118),Z1857,Z1857⟩,⟨(R u51 Z2634 51),(R (R Z7123 u89 89) u118 118),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3823,(R Z7735 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,Z5438,Z1315,Z1315⟩,⟨(R u112 Z2076 112),(R Z6734 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3100 u116 116),(R (R (R Z7301 u13 13) u77 77) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z401,Z4410,Z401,Z401⟩,⟨(R u21 Z1484 21),Z5723,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2242,Z6860,Z2242,Z2242⟩,⟨Z3328,(R (R (R Z7447 u13 13) u77 77) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u13 13),Z4718,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1654 96),(R Z6046 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z7000,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3613,(R (R Z7560 u82 82) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5075,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1912,(R (R Z6381 u82 82) u118 118),Z1912,Z1912⟩,⟨(R u119 Z2822 119),Z7186,(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3862,Z7780,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5211,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1972,(R (R Z6516 u89 89) u118 118),Z1972,Z1972⟩,⟨(R u113 Z2936 113),(R (R Z7210 u82 82) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z288,Z4222,Z288,Z288⟩,⟨Z1372,Z5506,Z1372,Z1372⟩,⟨Z2159,(R (R Z6780 u13 13) u77 77),Z2159,Z2159⟩,⟨(R Z3155 u117 117),Z7361,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z495,Z4498,Z495,Z495⟩,⟨(R u96 Z1547 96),Z5782,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2307,(R Z6911 u116 116),Z2307,Z2307⟩,⟨Z3427,(R (R Z7471 u13 13) u77 77),Z3427,Z3427⟩⟩,⟨⟨(R Z772 u77 77),Z4780,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1760 u66 66),(R Z6209 u116 116),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2473 112),Z7051,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3666,(R (R Z7618 u116 116) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1206 32),Z5254,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2015 119),Z6600,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2991,(R Z7247 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z320,Z4286,Z320,Z320⟩,⟨(R Z1410 u89 89),Z5625,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2183,(R Z6799 u82 82),Z2183,Z2183⟩,⟨(R Z3233 u55 55),(R (R (R Z7404 u13 13) u77 77) u82 82),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u107 Z545 107),Z4558,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u32 Z1579 32),Z5849,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2348,(R (R Z6945 u13 13) u77 77),Z2348,Z2348⟩,⟨Z3464,(R (R Z7495 u82 82) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4875,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1826,(R (R Z6310 u13 13) u77 77),Z1826,Z1826⟩,⟨(R u113 Z2510 113),(R Z7082 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3741,(R Z7711 u89 89),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z187,Z4090,Z187,Z187⟩,⟨(R u96 Z1244 96),Z5345,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),(R Z6717 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u107 Z3044 107),(R Z7284 u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z375,Z4358,Z375,Z375⟩,⟨(R u96 Z1446 96),Z5655,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u107 Z2230 107),(R Z6830 u89 89),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7434 u13 13) u77 77) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z593,Z4646,Z593,Z593⟩,⟨(R u32 Z1642 32),Z5955,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),(R Z6984 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3540,(R (R Z7534 u82 82) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z991,Z5028,Z991,Z991⟩,⟨(R Z1868 u116 116),(R (R Z6342 u13 13) u77 77),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2645,(R Z7140 u118 118),Z2645,Z2645⟩,⟨Z3831,(R Z7743 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z247,Z4154,Z247,Z247⟩,⟨Z1324,Z5455,Z1324,Z1324⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6749 u13 13) u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3105,(R (R Z7306 u13 13) u77 77),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z434 65),Z4430,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5728,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2259 48),(R Z6871 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,(R (R Z7452 u13 13) u77 77),Z3337,Z3337⟩⟩,⟨⟨Z715,Z4732,Z715,Z715⟩,⟨(R u96 Z1658 96),(R Z6078 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),(R Z7011 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3617,(R Z7580 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1044 21),Z5093,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1923 u117 117),(R Z6400 u82 82),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R (R Z7191 u13 13) u77 77) u89 89),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨Z3869,(R Z7790 u118 118),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3982,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1151 21),Z5222,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1976 u118 118),(R Z6546 u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2962,Z7220,Z2962,Z2962⟩⟩,⟨⟨(R Z295 u66 66),Z4240,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1376,Z5590,Z1376,Z1376⟩,⟨Z2168,(R (R Z6785 u13 13) u77 77),Z2168,Z2168⟩,⟨Z3163,Z7374,Z3163,Z3163⟩⟩,⟨⟨Z504,Z4512,Z504,Z504⟩,⟨(R u96 Z1557 96),Z5800,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,(R Z6926 u116 116),Z2326,Z2326⟩,⟨Z3436,(R (R (R Z7476 u13 13) u77 77) u116 116),Z3436,Z3436⟩⟩,⟨⟨Z777,Z4801,Z777,Z777⟩,⟨Z1765,(R (R Z6234 u13 13) u77 77),Z1765,Z1765⟩,⟨(R u112 Z2477 112),(R (R (R Z7068 u13 13) u77 77) u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3684,(R Z7689 u89 89),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1215 32),Z5264,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2020 119),Z6628,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2995,(R Z7252 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z335,Z4306,Z335,Z335⟩,⟨(R u32 Z1418 32),Z5630,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2187,(R Z6805 u82 82),Z2187,Z2187⟩,⟨Z3249,(R (R (R Z7409 u13 13) u77 77) u82 82),Z3249,Z3249⟩⟩,⟨⟨(R u107 Z554 107),Z4578,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1599 96),Z5865,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R Z6950 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3491,(R (R Z7514 u82 82) u89 89),Z3491,Z3491⟩⟩,⟨⟨Z941,Z4912,Z941,Z941⟩,⟨Z1834,(R (R Z6320 u13 13) u77 77),Z1834,Z1834⟩,⟨(R (R (R Z2574 u82 82) u116 116) u118 118),(R (R Z7089 u82 82) u116 116),(R (R (R Z2574 u82 82) u116 116) u118 118),(R (R (R Z2574 u82 82) u116 116) u118 118)⟩,⟨Z3761,(R Z7717 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4110,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5389,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6722,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3073,Z7292,Z3073,Z3073⟩⟩,⟨⟨Z380,Z4374,Z380,Z380⟩,⟨(R u96 Z1456 96),Z5691,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u107 Z2234 107),(R Z6837 u89 89),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,(R (R (R (R Z7438 u13 13) u77 77) u89 89) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z605,Z4666,Z605,Z605⟩,⟨(R u96 Z1646 96),Z5977,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),(R Z6989 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3557,(R (R Z7541 u82 82) u118 118),Z3557,Z3557⟩⟩,⟨⟨Z1001,Z5060,Z1001,Z1001⟩,⟨Z1873,(R (R Z6347 u13 13) u77 77),Z1873,Z1873⟩,⟨Z2748,(R Z7161 u116 116),Z2748,Z2748⟩,⟨Z3848,(R Z7749 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z263,Z4174,Z263,Z263⟩,⟨Z1330,Z5463,Z1330,Z1330⟩,⟨Z2116,Z6754,Z2116,Z2116⟩,⟨Z3121,(R (R Z7314 u82 82) u116 116),Z3121,Z3121⟩⟩,⟨⟨Z459,Z4450,Z459,Z459⟩,⟨Z1519,Z5736,Z1519,Z1519⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R Z6886 u13 13) u77 77),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3372,(R (R (R Z7456 u13 13) u77 77) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z720 u77 77),Z4751,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6110 u13 13) u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2435 112),(R Z7017 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3632,Z7590,Z3632,Z3632⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5101,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1930,Z6416,Z1930,Z1930⟩,⟨Z2859,(R (R (R Z7196 u13 13) u77 77) u116 116),Z2859,Z2859⟩,⟨Z3873,Z7802,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3998,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u119 Z1181 119),Z5231,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1998 u55 55),Z6572,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7225,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z300,Z4254,Z300,Z300⟩,⟨Z1385,Z5600,Z1385,Z1385⟩,⟨Z2172,(R (R Z6790 u13 13) u77 77),Z2172,Z2172⟩,⟨Z3184,(R (R Z7383 u116 116) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R Z510 u66 66),Z4526,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1561 96),Z5813,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,(R (R Z6936 u13 13) u77 77),Z2333,Z2333⟩,⟨Z3452,(R (R (R Z7481 u13 13) u77 77) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4808,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u33 33) u43 43),Z6256,(R (R Z1787 u33 33) u43 43),(R (R Z1787 u33 33) u43 43)⟩,⟨(R u112 Z2481 112),(R (R Z7073 u13 13) u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3701,(R Z7694 u89 89),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,Z4066,Z158,Z158⟩,⟨(R u32 Z1221 32),Z5296,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,(R Z6662 u116 116),Z2025,Z2025⟩,⟨Z2999,(R Z7260 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R Z348 u67 67),Z4322,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1425 32),Z5636,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 Z2219 107),Z6810,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u119 Z3255 119),(R (R Z7414 u13 13) u77 77),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z567,Z4594,Z567,Z567⟩,⟨(R u96 Z1603 96),Z5869,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R (R Z6954 u82 82) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3500,(R Z7522 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z957 u17 17),Z4933,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1845,(R (R (R Z6328 u13 13) u77 77) u116 116),Z1845,Z1845⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7101 u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3810,(R (R Z7725 u89 89) u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4124,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1309,Z5432,Z1309,Z1309⟩,⟨(R u112 Z2070 112),(R Z6726 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3082,(R (R Z7297 u13 13) u77 77),Z3082,Z3082⟩⟩,⟨⟨Z389,Z4390,Z389,Z389⟩,⟨Z1466,Z5706,Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z6846,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3323,(R (R (R Z7443 u13 13) u77 77) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z617,Z4702,Z617,Z617⟩,⟨(R u96 Z1650 96),(R Z6008 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),(R Z6995 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3564,(R Z7551 u82 82),Z3564,Z3564⟩⟩,⟨⟨Z1021,Z5068,Z1021,Z1021⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6368 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7179,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3858,(R Z7762 u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z272,Z4194,Z272,Z272⟩,⟨(R (R Z1355 u82 82) u89 89),Z5480,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2136,Z6762,Z2136,Z2136⟩,⟨Z3134,Z7331,Z3134,Z3134⟩⟩,⟨⟨Z475,Z4466,Z475,Z475⟩,⟨(R u32 Z1523 32),Z5750,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R Z6896 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3392,(R (R Z7461 u13 13) u77 77),Z3392,Z3392⟩⟩,⟨⟨Z742,Z4768,Z742,Z742⟩,⟨(R (R Z1735 u33 33) u50 50),Z6140,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z7029 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3641,Z7595,Z3641,Z3641⟩⟩,⟨⟨(R u21 Z1099 21),Z5158,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1951,(R Z6425 u116 116),Z1951,Z1951⟩,⟨Z2866,(R (R Z7201 u13 13) u77 77),Z2866,Z2866⟩,⟨Z3877,(R Z7820 u116 116),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32703 ok32703)

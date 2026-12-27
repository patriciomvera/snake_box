import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40194 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3211639) (lf 1098959680723795988) (lf 1335435)) (node (lf 11812593806) (lf 1117009266760155220) (lf 9076861041537218084932) (lf 11812593806)) (node (lf 14027448465) (lf 1080963973643829302) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511283) (lf 1157560357452955718) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 9346855575561) (lf 107212584845336) (lf 1107993268392067094) (lf 9346855575561)) (node (lf 12416639145) (lf 6862900447727854010392) (lf 12416639145) (lf 12416639145)) (node (lf 135254427492550) (lf 9150666044325327929434) (lf 135254427492550) (lf 135254427492550)) (node (lf 1144052309766652090) (lf 1107960283042856968) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 972865490711117960) (lf 927833893154439208) (lf 127550328487972) (lf 972865490711117960)) (node (lf 17114325151) (lf 774706002158518302) (lf 17114325151) (lf 17114325151)) (node (lf 106390194915959185433296928) (lf 141296773971982) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277079) (lf 693631311247785996) (lf 3277079) (lf 3277079))) (node (node (lf 270367) (lf 927841589735833654) (lf 13288128554) (lf 270367)) (node (lf 1486246156383649867) (lf 9298140890235679752232) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 139104396091627) (lf 141300398063652) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227975) (lf 1044913185855143950) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10403029131) (lf 3473789) (lf 8707745989688981749780) (lf 10403029131)) (node (lf 11879702673) (lf 1135039058432458864) (lf 9076897092324469669996) (lf 11879702673)) (node (lf 981902380739748034) (lf 8855364999165921312826) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139654621749430) (lf 1157560359734657128) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 6493974569610265067656) (lf 810737553593761820) (lf 10335076378) (lf 6493974569610265067656)) (node (lf 104466222637210) (lf 9372062965723380514840) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885013) (lf 88519813185544) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606975676) (lf 9127149576) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120407194837147) (lf 94568939323436) (lf 1062957271447273508) (lf 120407194837147)) (node (lf 2105535) (lf 6862999530218191224862) (lf 2105535) (lf 2105535)) (node (lf 7047274567) (lf 10805739540) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 1107962482066243596) (lf 3473695) (lf 3473695))) (node (node (lf 1324114369164197927) (lf 954865386523361338) (lf 1044946171204288554) (lf 1324114369164197927)) (node (lf 59928551661581) (lf 918828887084433452) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523751471) (lf 141300800765990) (lf 8523751471) (lf 8523751471)) (node (lf 3490125) (lf 108861181181966) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112710479093899) (lf 783715955024183312) (lf 1125984577425457174) (lf 112710479093899)) (node (lf 134702859460757) (lf 5829873768000938803216) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311307530389) (lf 1080977167783411784) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641238745) (lf 7453115184498247565320) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5704687637) (lf 774708756708950046) (lf 1125984577425588250) (lf 5704687637)) (node (lf 8389107741) (lf 8043537106642709839900) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 1157506477490077708) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 8560181037701221892104) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280084) (lf 107214061240366) (lf 129749620178982) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 981871586225750046) (lf 1613893) (lf 1613893)) (node (lf 13282160193960348811304) (lf 107756703195158) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506473) (lf 8707745985290935238668) (lf 3506473) (lf 3506473))) (node (node (lf 1044936280432255112) (lf 117660831105096) (lf 137452107808836) (lf 1044936280432255112)) (node (lf 936861435992506508) (lf 9372026947921477763116) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153054011597390000) (lf 13154656324) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3440993) (lf 8707809036785230168078) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1215997190170869775) (lf 1134996725959720976) (lf 115454224187414) (lf 1215997190170869775)) (node (lf 135252682408119) (lf 9371720687753653223440) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426781003847) (lf 9298239989218691383372) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243696219) (lf 666607513118081032) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 47832447000599) (lf 963859941058854942) (lf 8707809043382299934746) (lf 47832447000599)) (node (lf 8523341883) (lf 9298113862040845713436) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 1157533965281181708) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 9002650696090946486284) (lf 3293449) (lf 3293449))) (node (node (lf 52228882915343) (lf 819754099167117364) (lf 1098986069003108390) (lf 52228882915343)) (node (lf 13826056386) (lf 9372026940224896368670) (lf 13826056386) (lf 13826056386)) (node (lf 8255266891) (lf 17248239642) (lf 8255266891) (lf 8255266891)) (node (lf 3506491) (lf 9529638926) (lf 3506491) (lf 3506491))) (node (node (lf 103365905588364) (lf 1144026466477916236) (lf 134154512400466) (lf 103365905588364)) (node (lf 936862535504150670) (lf 9371873826633658515502) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528305913909) (lf 891820483057057825) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309933) (lf 84672327663636) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 22541666230281) (lf 3424633) (lf 945837291111530516) (lf 22541666230281)) (node (lf 3288719405) (lf 981902379597906006) (lf 8560235114981610897478) (lf 3288719405)) (node (lf 1080978823360118928) (lf 8855364996966898057270) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 66528440148023) (lf 1157552661139882058) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849072140) (lf 963859940656201752) (lf 945866977925742614) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 7822176175558769311768) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 9372063002007264231514) (lf 5973401673) (lf 5973401673)) (node (lf 68727732019293) (lf 9127100424) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 963862690173468712) (lf 13153894436) (lf 1269787)) (node (lf 516129) (lf 7895981169550786134046) (lf 516129) (lf 516129)) (node (lf 2105553) (lf 882794047180668942) (lf 2105553) (lf 2105553)) (node (lf 3473689) (lf 9395535884) (lf 3473689) (lf 3473689))) (node (node (lf 1319071) (lf 963870386754863158) (lf 15838576682) (lf 1319071)) (node (lf 113813212455051) (lf 9372080988917983051816) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091597) (lf 141300800765988) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424585) (lf 882783596853903374) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13624369291) (lf 3383707) (lf 8707809040083765051412) (lf 13624369291)) (node (lf 16174686381) (lf 1135043456478969976) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 8855401027962940342330) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 1157562559026380908) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7674638256168252833928) (lf 918823944650850332) (lf 1044919782924927002) (lf 7674638256168252833928)) (node (lf 137451571470490) (lf 6420178592157042720796) (lf 137451571470490) (lf 137451571470490)) (node (lf 1794139) (lf 909815644542287880) (lf 1794139) (lf 1794139)) (node (lf 8523833463) (lf 1044909887320309768) (lf 8523833463) (lf 8523833463))) (node (node (lf 120409073901723) (lf 954857689941966892) (lf 1044943972181000228) (lf 120409073901723)) (node (lf 2105533) (lf 8043591150937750011934) (lf 2105533) (lf 2105533)) (node (lf 843815) (lf 1157536164841340948) (lf 843815) (lf 843815)) (node (lf 3195173) (lf 909804095509184524) (lf 3195173) (lf 3195173))) (node (node (lf 22542605918217) (lf 981891933633462330) (lf 1126010965704917034) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 9150503889449974857772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521123394619293742) (lf 141304022384678) (lf 13503521123394619293742) (lf 13503521123394619293742)) (node (lf 3424597) (lf 129751902421006) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112711552868493) (lf 837759150552727568) (lf 108856349065238) (lf 112711552868493)) (node (lf 134152768102548) (lf 6641539514444890226704) (lf 134152768102548) (lf 134152768102548)) (node (lf 134704738771141) (lf 1144034160575987784) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812360920) (lf 639585915353808904) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46732801187861) (lf 810737553727979550) (lf 115459056353306) (lf 46732801187861)) (node (lf 16980091067) (lf 9371720694350722990108) (lf 16980091067) (lf 16980091067)) (node (lf 120410617757850) (lf 693631310643806220) (lf 120410617757850) (lf 120410617757850)) (node (lf 2105597) (lf 8707773004689676255240) (lf 2105597) (lf 2105597))) (node (node (lf 103914386186389) (lf 954858789453594670) (lf 13556596774) (lf 103914386186389)) (node (lf 178126521434181) (lf 8855355976573503766558) (lf 178126521434181) (lf 178126521434181)) (node (lf 136355549880488) (lf 111055640731670) (lf 136355549880488) (lf 136355549880488)) (node (lf 3244331) (lf 8707754992490189996044) (lf 3244331) (lf 3244331))) (node (node (lf 1342130966965370923) (lf 136350381572168) (lf 129755660517446) (lf 1342130966965370923)) (node (lf 1695823) (lf 7527091332868290822190) (lf 1695823) (lf 1695823)) (node (lf 8255348851) (lf 17248632906) (lf 8255348851) (lf 8255348851)) (node (lf 3539297) (lf 9076842997451894620174) (lf 3539297) (lf 3539297)))) (node (node (node (lf 96216999387275) (lf 734173610880778264) (lf 13288128534) (lf 96216999387275)) (node (lf 1515577) (lf 8855364976076177129488) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 8855401038958056620110) (lf 52232641372183) (lf 52232641372183)) (node (lf 114248139091603013227069530) (lf 7231790284410349322248) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 47832447049751) (lf 1116982328389730334) (lf 9076897047244492931098) (lf 47832447049751)) (node (lf 4228243487) (lf 9150566931048665137180) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1157559254048997388) (lf 8523604059) (lf 8523604059)) (node (lf 3326221) (lf 666609713080860684) (lf 3326221) (lf 3326221))) (node (node (lf 52231030431767) (lf 918833290969448500) (lf 945864778902454310) (lf 52231030431767)) (node (lf 57729259987013) (lf 819747495990444072) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 909811792090505242) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 1107963581577740302) (lf 3440961) (lf 3440961))) (node (node (lf 129754989961356) (lf 963883583041880142) (lf 134155988795496) (lf 129754989961356)) (node (lf 1712209) (lf 9372026949020989390894) (lf 1712209) (lf 1712209)) (node (lf 13724918087124272185396) (lf 1157552660737228868) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3285391) (lf 81366679322644) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1188989886728962057) (lf 3539321) (lf 108861583835156) (lf 1188989886728962057)) (node (lf 3288703017) (lf 1135024764781297750) (lf 9076843028238220197958) (lf 3288703017)) (node (lf 63228026200147) (lf 9371927874227233570870) (lf 63228026200147) (lf 63228026200147)) (node (lf 69826975031351) (lf 1157562556744679498) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015053) (lf 1116982327987077144) (lf 84665214205978) (lf 97316511015053)) (node (lf 16711622809) (lf 7896017195049270280216) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 9372081032898448162936) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 945830694041714696) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 1080971124227833896) (lf 15570108452) (lf 3959660571)) (node (lf 1056829) (lf 9371720695450234617886) (lf 1056829) (lf 1056829)) (node (lf 942187) (lf 1157540562485264398) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 1062926485121433612) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 1080971125167358006) (lf 945863679390810154) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 9371729710346070769708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399416012) (lf 141304022384676) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3162443) (lf 1044913185855160334) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217707533) (lf 3506559) (lf 9076897043945958047764) (lf 42334217707533)) (node (lf 8855234388183685070992) (lf 1144052856904466556) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327135158293) (lf 9371927876426256826426) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445145505848) (lf 1157562559697469558) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 221207) (lf 963859940924637212) (lf 10335109146) (lf 221207)) (node (lf 4094124077) (lf 7526983236581629083676) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 1157554855733985288) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 115457848393736) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981886983818403978) (lf 1080958479508570156) (lf 1098993765584617508) (lf 981886983818403978)) (node (lf 1450145) (lf 9297978755151535980574) (lf 1450145) (lf 1450145)) (node (lf 1908841) (lf 1157560354097512468) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 108861046964236) (lf 3162407) (lf 3162407))) (node (node (lf 89464347826477860678582280) (lf 1135009371618508858) (lf 1126029657402867754) (lf 89464347826477860678582280)) (node (lf 130305886871749) (lf 9298086849239174463532) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695729) (lf 141300398063658) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424599) (lf 8707745986390446866446) (lf 3424599) (lf 3424599)))) (node (node (node (lf 918828891648401546) (lf 927831143100301328) (lf 311318) (lf 918828891648401546)) (node (lf 65424767508519) (lf 7822131135164449013776) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070630109380) (lf 8855365009061525962828) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854496202495295672) (lf 639585916695986184) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 117110136348821) (lf 878304192522305566) (lf 135250265948186) (lf 117110136348821)) (node (lf 12684992669) (lf 8043618171436002656284) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 9395511308) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 639588115316588556) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228692) (lf 981880387217866798) (lf 16375513126) (lf 846764701413228692)) (node (lf 116561924366530) (lf 9298113863140357341214) (lf 116561924366530) (lf 116561924366530)) (node (lf 1925227) (lf 141303619682326) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 8707809035685718540300) (lf 3391797) (lf 3391797))) (node (node (lf 33538124898341) (lf 927853686511222860) (lf 115462277578826) (lf 33538124898341)) (node (lf 43435743043599) (lf 1144009971320029230) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332435) (lf 17248698450) (lf 8255332435) (lf 8255332435)) (node (lf 3260771) (lf 81366276554772) (lf 3260771) (lf 3260771)))) (node (node (node (lf 113811198713999) (lf 878296495538143256) (lf 15838576662) (lf 113811198713999)) (node (lf 8120639543) (lf 702645109585575960) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 9372062995410194464846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067163867) (lf 74769206788104) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 84628054252200188107210772) (lf 783718705078321192) (lf 108856349081636) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 9372026939125384740892) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 693632410155433998) (lf 6376054815) (lf 6376054815)) (node (lf 3293455) (lf 9002677717688710758412) (lf 3293455) (lf 3293455))) (node (node (lf 86441664369572614550765582) (lf 981883685752750132) (lf 1062960569982205990) (lf 86441664369572614550765582)) (node (lf 57729259970569) (lf 9297996775047603634216) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1107970178647597082) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 84671925010446) (lf 3547567) (lf 3547567))) (node (node (lf 34637770743847) (lf 1117005968225271886) (lf 135255768875116) (lf 34637770743847)) (node (lf 5436448841) (lf 8043618184630142189620) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 1157560357318737988) (lf 136905641074869) (lf 136905641074869)) (node (lf 3441009) (lf 945837291111481364) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 11275468937) (lf 3375485) (lf 129752305074196) (lf 11275468937)) (node (lf 7583703081) (lf 1117012565295038554) (lf 8707908148962381332554) (lf 7583703081)) (node (lf 7718232147) (lf 9372080996614564446262) (lf 7718232147) (lf 7718232147)) (node (lf 140204444672183) (lf 1157560358258262098) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114910844559503) (lf 878288799225069596) (lf 945840589646364698) (lf 114910844559503)) (node (lf 67623924883483) (lf 7822338305145354944536) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901657) (lf 141303753916449) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 891787497707978760) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107160603) (lf 783720904101576748) (lf 16778215460) (lf 6107160603)) (node (lf 1564861) (lf 7822203200455068467230) (lf 1564861) (lf 1564861)) (node (lf 1597603) (lf 1157560353694859278) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 9395552268) (lf 3522845) (lf 3522845))) (node (node (lf 160532187676709) (lf 1144021519950659638) (lf 909835981346619434) (lf 160532187676709)) (node (lf 59928551710789) (lf 9371756731943835041836) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399170220) (lf 1056806) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342667) (lf 909805195020812302) (lf 3342667) (lf 3342667)))) (node (node (node (lf 86321394720907) (lf 734173610343907344) (lf 10334978070) (lf 86321394720907)) (node (lf 11363464596172608667668) (lf 6420151563962208682000) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 102762974726248130400632852) (lf 9298276008120105762874) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554745) (lf 630578717441228808) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3556974613) (lf 1134996726765027356) (lf 1044919782924959770) (lf 3556974613)) (node (lf 4094074909) (lf 8043492070646436053020) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 1125988426656464904) (lf 67626072629275) (lf 67626072629275)) (node (lf 140754603163838) (lf 135249057988616) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 51129237069845) (lf 810743601377476654) (lf 344102) (lf 51129237069845)) (node (lf 1614019) (lf 7822257243650597011486) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 17247322134) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 129751768203276) (lf 3309863) (lf 3309863))) (node (node (lf 101166882300040) (lf 113260637044808) (lf 127556503011396) (lf 101166882300040)) (node (lf 114912724033677) (lf 9298140892434703007788) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 141303082745898) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539291) (lf 8560199055398266290190) (lf 3539291) (lf 3539291)))) (node (node (node (lf 25840603766799) (lf 981874338628845584) (lf 134148203528214) (lf 25840603766799)) (node (lf 11437512784544570728470) (lf 9297870661063897497616) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1098997070629994644) (lf 8855401037858544992332) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69827377979451) (lf 7453124191697502322696) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 116560313417877) (lf 918841536971112478) (lf 7748524308352129875994) (lf 116560313417877)) (node (lf 1564735) (lf 7822338307344378200092) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 882782497342234636) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 7305550241306580729868) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 1116988376039227438) (lf 909834881834975270) (lf 17044242358287)) (node (lf 1468229558850879559) (lf 9298140884738121613342) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 7315742763) (lf 141297579278362) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 9003074034455920082956) (lf 3359035) (lf 3359035))) (node (node (lf 59926403964941) (lf 981896879892283468) (lf 135253487173706) (lf 59926403964941)) (node (lf 114912858300559) (lf 7822347324439237607470) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329415253) (lf 17248977012) (lf 68727329415253) (lf 68727329415253)) (node (lf 3211625) (lf 945837291111366676) (lf 3211625) (lf 3211625)))) (node (node (node (lf 927837190414786698) (lf 819744752580083736) (lf 891820483057057814) (lf 927837190414786698)) (node (lf 3825541145) (lf 6198817661073102192664) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 9298276022413756923988) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663447770) (lf 882780298318888968) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 119307280490633) (lf 837761900606865448) (lf 107756703268900) (lf 119307280490633)) (node (lf 12819292319) (lf 8043537107742221467678) (lf 12819292319) (lf 12819292319)) (node (lf 778273) (lf 88520215789582) (lf 778273) (lf 778273)) (node (lf 3440913) (lf 1044912086343401484) (lf 3440913) (lf 3440913))) (node (node (lf 104464343359642) (lf 1144013272338382900) (lf 1126015363751493670) (lf 104464343359642)) (node (lf 99135754527527676485861384) (lf 1144006672785145896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429788193594314408012) (lf 10804871204) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3293509) (lf 78068144439310) (lf 3293509) (lf 3293509))) (node (node (lf 3154468879) (lf 963886879429279828) (lf 137455463252086) (lf 3154468879)) (node (lf 5436416017) (lf 8855419039062914973748) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 1157552660871446598) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3539313) (lf 9932423188) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 1597579) (lf 3252619) (lf 1107966880112754708) (lf 1597579)) (node (lf 104465417232526) (lf 1135023665269669972) (lf 8560199086184591867974) (lf 104465417232526)) (node (lf 16174948557) (lf 1116992771199664182) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511271) (lf 1157562556476244038) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 44531361882121) (lf 918823944382414872) (lf 945864778902454294) (lf 44531361882121)) (node (lf 12416639129) (lf 8043492068447412797464) (lf 12416639129) (lf 12416639129)) (node (lf 135254360342726) (lf 9298239996915272777818) (lf 135254360342726) (lf 135254360342726)) (node (lf 2072701) (lf 84671522357256) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454292) (lf 927848736896958504) (lf 134148203560996) (lf 972878685320454292)) (node (lf 9371806279240076607646) (lf 7527046288075924013086) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1777873) (lf 9529729038) (lf 1777873) (lf 1777873)) (node (lf 3375385) (lf 84671790792716) (lf 3375385) (lf 3375385))) (node (node (lf 270365) (lf 927848737836482614) (lf 13556596778) (lf 270365)) (node (lf 1486246157188956235) (lf 9371927866530652176424) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132507057873069) (lf 108856349065249) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293511) (lf 1062927584633061390) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624254603) (lf 3506557) (lf 9002893894868871446548) (lf 13624254603)) (node (lf 16174686383) (lf 1135039060579942512) (lf 16174686383) (lf 16174686383)) (node (lf 117661972979906) (lf 9371873833230728282170) (lf 117661972979906) (lf 117661972979906)) (node (lf 136356019486902) (lf 1157562558757945448) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7674566190327676371080) (lf 819744752848519196) (lf 882790193923670042) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 9372080980121890029592) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 9127862280) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606910140) (lf 882780298319052808) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 102814874558603) (lf 107213927022636) (lf 1098986069003108388) (lf 102814874558603)) (node (lf 1548473) (lf 810734799177547806) (lf 1548473) (lf 1548473)) (node (lf 7047274535) (lf 9933168660) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 9395585036) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 963872585778118714) (lf 1062960569982205994) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 1144008871808401452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7583948847) (lf 127550328455201) (lf 7583948847) (lf 7583948847)) (node (lf 3277139) (lf 111060204470286) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112711552835723) (lf 878297594512916496) (lf 2550431766) (lf 112711552835723)) (node (lf 103366442524820) (lf 6198817656675055681552) (lf 103366442524820) (lf 103366442524820)) (node (lf 134704470319301) (lf 1144027563506122824) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641238713) (lf 8559919828922833928200) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29139004497941) (lf 878296495940796446) (lf 107762474844186) (lf 29139004497941)) (node (lf 12685107381) (lf 6862963500321660567580) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 76968028717068) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 9002902895471056437256) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280076) (lf 918829992434565166) (lf 135247849406502) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 1134993975838048286) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757367775272) (lf 141300398063638) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3522857) (lf 9076680866765797359628) (lf 3522857) (lf 3522857))) (node (node (lf 32438747504683) (lf 119857706909768) (lf 111063962566726) (lf 32438747504683)) (node (lf 1062963875027697804) (lf 9298276000423524368428) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153054011328954544) (lf 17248600134) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3473761) (lf 9002956941965119864846) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1216014783430656015) (lf 1144003925214478352) (lf 127550328487958) (lf 1216014783430656015)) (node (lf 16510288055) (lf 9371765723749927010320) (lf 16510288055) (lf 16510288055)) (node (lf 47834326425623) (lf 9372026965513663807564) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243696187) (lf 666607514057605128) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 3691241495) (lf 981874339568369694) (lf 9003056027753991962650) (lf 3691241495)) (node (lf 4228309039) (lf 8855401011470265925660) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1157540562351046668) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 9076437672385918910476) (lf 3178765) (lf 3178765))) (node (node (lf 52231030431771) (lf 837768497676632116) (lf 1107993268392067110) (lf 52231030431771)) (node (lf 14362927298) (lf 9372080983420424912926) (lf 14362927298) (lf 14362927298)) (node (lf 8255266859) (lf 882790193923629082) (lf 8255266859) (lf 8255266859)) (node (lf 3350935) (lf 891790796242731022) (lf 3350935) (lf 3350935))) (node (node (lf 129754989985965) (lf 954876381639639118) (lf 135254024044626) (lf 129754989985965)) (node (lf 114363102478478) (lf 9371900848231422787630) (lf 114363102478478) (lf 114363102478478)) (node (lf 68727329169461) (lf 1157533969039278148) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342701) (lf 8559982885914686996500) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 40133852274697) (lf 3449251) (lf 1062930883167993876) (lf 40133852274697)) (node (lf 3288719401) (lf 1080981569252753494) (lf 8707809067571555745862) (lf 3288719401)) (node (lf 1728595) (lf 9298086854736732602422) (lf 1728595) (lf 1728595)) (node (lf 69826975260759) (lf 1157554860163170378) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 82209907429036952849072136) (lf 963877532842246168) (lf 1062960569982205974) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 7527046284777389129752) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 9298276037806919712880) (lf 8120901719) (lf 8120901719)) (node (lf 68727732019261) (lf 882780298319003656) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2080612379) (lf 963877533915988008) (lf 13288128548) (lf 2080612379)) (node (lf 499769) (lf 8043555122140730982430) (lf 499769) (lf 499769)) (node (lf 1712289) (lf 1157532865903755278) (lf 1712289) (lf 1712289)) (node (lf 3490073) (lf 882782497342259212) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 963877534855512118) (lf 16375513130) (lf 1319069)) (node (lf 129207314784459) (lf 7600842279266732589100) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091565) (lf 115454224138273) (lf 139104396091565) (lf 139104396091565)) (node (lf 3457353) (lf 891790796242862094) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1155085) (lf 3408255) (lf 9003056024455457079316) (lf 1155085)) (node (lf 11879653521) (lf 1135043458626453624) (lf 11879653521) (lf 11879653521)) (node (lf 51132995625029) (lf 8855419042361449857082) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440295481) (lf 1157560360539963508) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 188437) (lf 927831143905607708) (lf 1062934181702844442) (lf 188437)) (node (lf 137451705688218) (lf 6715326497336932417564) (lf 137451705688218) (lf 137451705688218)) (node (lf 51133398278219) (lf 1157540562082611208) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243728991) (lf 107761266884616) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 837756402579759242) (lf 963864889196724268) (lf 1062958370958917668) (lf 837756402579759242)) (node (lf 1515697) (lf 819741998432305182) (lf 1515697) (lf 1515697)) (node (lf 7986798663) (lf 945837291111456788) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 1062926485121482764) (lf 3227941) (lf 3227941))) (node (node (lf 57727112241189) (lf 1080966176089964602) (lf 1098993765584617514) (lf 57727112241189)) (node (lf 114912724082885) (lf 9298077842039919706156) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584173789402480686) (lf 344097) (lf 13503584173789402480686) (lf 13503584173789402480686)) (node (lf 3490133) (lf 134149948997646) (lf 3490133) (lf 3490133)))) (node (node (node (lf 112711552966797) (lf 89619861930000) (lf 115454224138262) (lf 112711552966797)) (node (lf 134153036538004) (lf 6862900443329807499280) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311307415701) (lf 1144046255204073544) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854497302812360888) (lf 5682236760618164142088) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516339658901) (lf 878300893987373086) (lf 127553684439066) (lf 99516339658901)) (node (lf 12685058221) (lf 9297942725255005323292) (lf 12685058221) (lf 12685058221)) (node (lf 137453652033690) (lf 1157509776025010188) (lf 137453652033690) (lf 137453652033690)) (node (lf 2105593) (lf 8560235080896750436360) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186381) (lf 954870335063883822) (lf 14093533222) (lf 103914386186381)) (node (lf 178126521466949) (lf 9298077834343338311710) (lf 178126521466949) (lf 178126521466949)) (node (lf 16108036264) (lf 111061479538710) (lf 16108036264) (lf 16108036264)) (node (lf 3309867) (lf 9076689873965052117004) (lf 3309867) (lf 3309867))) (node (node (lf 1417261) (lf 138549404860488) (lf 134153707094086) (lf 1417261)) (node (lf 44535523139655) (lf 9297978763947629002798) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 14093533217) (lf 7852679251) (lf 7852679251)) (node (lf 3162467) (lf 9224416950041839468558) (lf 3162467) (lf 3162467)))) (node (node (node (lf 113809185431691) (lf 878288798956634136) (lf 13556596758) (lf 113809185431691)) (node (lf 3825655861) (lf 9298239956233342550032) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907479) (lf 9150666037728258162766) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204713140459) (lf 7305577260705321746440) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10256777044239291973655) (lf 1134996726899245086) (lf 9224470999834437779482) (lf 10256777044239291973655)) (node (lf 8523341871) (lf 9298140883638609985564) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 1157562552583929868) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 666609713483513868) (lf 3211535) (lf 3211535))) (node (node (lf 86440483642843358226989070) (lf 927840490224205876) (lf 1044943972181000230) (lf 86440483642843358226989070)) (node (lf 40136939708425) (lf 8855256902879259574312) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 909815645750247450) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 693632410356760590) (lf 3473729) (lf 3473729))) (node (node (lf 1062952877965025420) (lf 981897979403911246) (lf 135255500439656) (lf 1062952877965025420)) (node (lf 5436465229) (lf 9372062977818008420398) (lf 5436465229) (lf 5436465229)) (node (lf 13724936101522781667380) (lf 1157554859760517188) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3309935) (lf 9932406804) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 92919001391241) (lf 3187075) (lf 111060607123476) (lf 92919001391241)) (node (lf 3288702993) (lf 1144031964036055126) (lf 9076861042636729712710) (lf 3288702993)) (node (lf 6107603027) (lf 9150666024534118629430) (lf 6107603027) (lf 6107603027)) (node (lf 113038991888536552793096246) (lf 1157552661676752978) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 114908697059469) (lf 1134996726496591896) (lf 10335059994) (lf 114908697059469)) (node (lf 9150418326558640242840) (lf 9371765728147973521432) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 88520082333708) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 1044909887320260616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 1116985077504344104) (lf 15838576676) (lf 6107144219)) (node (lf 466977) (lf 6641611579735509680158) (lf 466977) (lf 466977)) (node (lf 194621209395302) (lf 1157552657113350158) (lf 194621209395302) (lf 194621209395302)) (node (lf 3440925) (lf 1107962482066227212) (lf 3440925) (lf 3440925))) (node (node (lf 1315079681447624741) (lf 1116992774085738550) (lf 1062957271447273514) (lf 1315079681447624741)) (node (lf 8634058123378647646346) (lf 6862999537914772619308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135039063399415980) (lf 10804871206) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3195211) (lf 9529802766) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 9224470996535902896148) (lf 42334217805837)) (node (lf 1482805) (lf 5756068777307456864272) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 9150666026733141884986) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955257345633878072) (lf 5460866824533992112136) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 679959) (lf 963877533110681628) (lf 882790193923702810) (lf 679959)) (node (lf 4094124061) (lf 7600770212876601507868) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 1157559253780561928) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889919) (lf 127552476479496) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 981886983952621706) (lf 1116987276527599660) (lf 1062977062656868388) (lf 981886983952621706)) (node (lf 2105521) (lf 9371765731446508404766) (lf 2105521) (lf 2105521)) (node (lf 62129454243913) (lf 1157562553120800788) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211559) (lf 111060070252556) (lf 3211559) (lf 3211559))) (node (node (lf 89464347826477860678565896) (lf 1144016570873266234) (lf 108864805060676) (lf 89464347826477860678565896)) (node (lf 112713566560397) (lf 9371873825534146887724) (lf 112713566560397) (lf 112713566560397)) (node (lf 111225898279994892218925104) (lf 141300532297770) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3359067) (lf 8560181040999756775438) (lf 3359067) (lf 3359067)))) (node (node (node (lf 918828892453707914) (lf 927848735286345744) (lf 108856349081622) (lf 918828892453707914)) (node (lf 34638307581975) (lf 7895918111459421437968) (lf 34638307581975) (lf 34638307581975)) (node (lf 972894631594852500) (lf 9298086866831360507980) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056315) (lf 78074452492296) (lf 2056315) (lf 2056315))) (node (node (lf 98966516727957) (lf 89620801454110) (lf 137449289236506) (lf 98966516727957)) (node (lf 16980091053) (lf 9297996768450533867548) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 10805673996) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 639588115450806284) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 981891932828155950) (lf 16509747238) (lf 846764701413228684)) (node (lf 1630279) (lf 8043744273325080887326) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 141304022384662) (lf 893035) (lf 893035)) (node (lf 3424565) (lf 9076743917160580661260) (lf 3424565) (lf 3424565))) (node (node (lf 24741897609229) (lf 954875282128011340) (lf 127556905664586) (lf 24741897609229)) (node (lf 5302214671) (lf 7600977388355065577518) (lf 5302214671) (lf 5302214671)) (node (lf 2007157) (lf 17248878696) (lf 2007157) (lf 2007157)) (node (lf 3309923) (lf 9932292116) (lf 3309923) (lf 3309923)))) (node (node (node (lf 113811198828687) (lf 783715955561054232) (lf 16375513110) (lf 113811198828687)) (node (lf 3825639465) (lf 7526974227183351070744) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 9372081009808703979598) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 74769341005832) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210760) (lf 878297596123529256) (lf 127550328455204) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 9372080982320913285148) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 725164211931660302) (lf 8523604047) (lf 8523604047)) (node (lf 3326223) (lf 9076464693983683182604) (lf 3326223) (lf 3326223))) (node (node (lf 105014032031887) (lf 1080962877555081268) (lf 1126010965704917030) (lf 105014032031887)) (node (lf 99135164195684672269221896) (lf 9371783751342576058408) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930605) (lf 1107970179386490906) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 8559982882616152113166) (lf 3178821) (lf 3178821))) (node (node (lf 25841409253391) (lf 1135020366734786638) (lf 137454792163436) (lf 25841409253391)) (node (lf 7583965261) (lf 9297996781644673400884) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 1157562556342026308) (lf 139104664330421) (lf 139104664330421)) (node (lf 3457393) (lf 1044916484390027284) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 11275534473) (lf 3391869) (lf 134150351650836) (lf 11275534473)) (node (lf 7583703057) (lf 1135026963804553306) (lf 9224434997425697816650) (lf 7583703057)) (node (lf 7718264915) (lf 981886979388538938) (lf 7718264915) (lf 7718264915)) (node (lf 136905775308983) (lf 1157562557281550418) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 97316510998665) (lf 756694358065217564) (lf 1062934181702828058) (lf 97316510998665)) (node (lf 11585104751533025091610) (lf 8855419023669752184856) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384981) (lf 1157502079175065608) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180221) (lf 909801896485896200) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50031738740763) (lf 810742501865848876) (lf 891820483057057828) (lf 50031738740763)) (node (lf 1564857) (lf 8043564129339985739806) (lf 1564857) (lf 1564857)) (node (lf 15705063586) (lf 1157562552718147598) (lf 15705063586) (lf 15705063586)) (node (lf 3359007) (lf 882782497342275596) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 102265520717882) (lf 1044943972181000234) (lf 30239724216359)) (node (lf 42336231399437) (lf 9371765739143089799212) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584178223) (lf 2105382) (lf 7584178223) (lf 7584178223)) (node (lf 3391821) (lf 1044913185855193102) (lf 3391821) (lf 3391821)))) (node (node (node (lf 95117487743115) (lf 878288798419763216) (lf 882790193923571734) (lf 95117487743115)) (node (lf 11363716799950966136852) (lf 6862873421732043227152) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400518164) (lf 9372062984415078187066) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775456473) (lf 76974940848136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5704458261) (lf 1144003926019784732) (lf 1062934181702877210) (lf 5704458261)) (node (lf 8389107765) (lf 8855148809891132719132) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 1157562552315494408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754603131070) (lf 137448081276936) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 51129237069837) (lf 819750800632234030) (lf 107756703268902) (lf 51129237069837)) (node (lf 1630403) (lf 8043618172535514284062) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 270358) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 134149814779916) (lf 3326247) (lf 3326247))) (node (node (lf 127555698294953) (lf 113262784528456) (lf 129755526299716) (lf 127555698294953)) (node (lf 130306155323533) (lf 9371927868729675431980) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 141303619682346) (lf 132506789224625) (lf 132506789224625)) (node (lf 3318163) (lf 8707773007988211138574) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43432789811215) (lf 1080953530431176720) (lf 135247849373718) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 9371657637358869921808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 8855419052257054507084) (lf 1761367) (lf 1761367)) (node (lf 68727732068443) (lf 8559928836122088685576) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 2080579607) (lf 927831144039825438) (lf 8560181047596826542106) (lf 2080579607)) (node (lf 4228341815) (lf 8855355975473992138780) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 882794047046451212) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 7453124193896525578252) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870935) (lf 1135002774548742190) (lf 945863679390810150) (lf 34636696870935)) (node (lf 1468229559387750471) (lf 9371927861033094037534) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1007723) (lf 10335035418) (lf 1007723) (lf 1007723)) (node (lf 3391803) (lf 81373390077966) (lf 3391803) (lf 3391803))) (node (node (lf 59926403915789) (lf 1080976071694614604) (lf 137452510462026) (lf 59926403915789)) (node (lf 114912858267791) (lf 8855364992568851546158) (lf 114912858267791) (lf 114912858267791)) (node (lf 64329148440629) (lf 17248993398) (lf 64329148440629) (lf 64329148440629)) (node (lf 3309929) (lf 1098959680723664916) (lf 3309929) (lf 3309929)))) (node (node (node (lf 927837191354318991) (lf 837759151089598488) (lf 945863679390810134) (lf 927837191354318991)) (node (lf 8120639529) (lf 6346391613663047041048) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068102) (lf 8855419057754612645974) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1144052860663447738) (lf 891787497707847688) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 119309428007061) (lf 92369916067880) (lf 108856349114404) (lf 119309428007061)) (node (lf 17114325175) (lf 9297915704756752678942) (lf 17114325175) (lf 17114325175)) (node (lf 761889) (lf 88520215805966) (lf 761889) (lf 761889)) (node (lf 3457297) (lf 1062926485121318924) (lf 3457297) (lf 3457297))) (node (node (lf 855771900802187406) (lf 837769597188259894) (lf 1062977062656868390) (lf 855771900802187406)) (node (lf 1663051) (lf 9371900844932887904296) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314407980) (lf 294945) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342661) (lf 9529753614) (lf 3342661) (lf 3342661))) (node (node (lf 3154436111) (lf 981901277938794580) (lf 7748524331441874059332) (lf 3154436111)) (node (lf 7583965201) (lf 9372026952319524274228) (lf 7583965201) (lf 7583965201)) (node (lf 136355885252788) (lf 1062958370958917665) (lf 136355885252788) (lf 136355885252788)) (node (lf 3178869) (lf 882786895388786708) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 13020446858) (lf 3277175) (lf 9932455956) (lf 13020446858)) (node (lf 12752117902) (lf 1144030864524427348) (lf 8707773038774536716358) (lf 12752117902)) (node (lf 14027432081) (lf 1144014369366540342) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 1157540566511796298) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82208726765350394861289480) (lf 927831143637172248) (lf 1044943972181000214) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 9371657641756916432920) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 9372026973210245202010) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 8559982879317617229832) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972878685320454280) (lf 954855490918711336) (lf 135247849406500) (lf 972878685320454280)) (node (lf 516157) (lf 7600833264370896437278) (lf 516157) (lf 516157)) (node (lf 2105561) (lf 9530515470) (lf 2105561) (lf 2105561)) (node (lf 3408153) (lf 8559982881516640485388) (lf 3408153) (lf 3408153))) (node (node (lf 270361) (lf 954863187500105782) (lf 14093533226) (lf 270361)) (node (lf 1486246157188972619) (lf 9372026945722454507560) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104127639757) (lf 141300532297764) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342663) (lf 1098956382188896270) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10403045515) (lf 3539325) (lf 9076689878363098628116) (lf 10403045515)) (node (lf 11879686313) (lf 1144046257687216240) (lf 11879686313) (lf 11879686313)) (node (lf 119860996235458) (lf 8043735281518988918842) (lf 119860996235458) (lf 119860996235458)) (node (lf 139654554370230) (lf 1157559260491448428) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 7674638256168252850316) (lf 837759151358033948) (lf 909811792090546202) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 6198817663272125448220) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 1157532865501102088) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204256956) (lf 891787497708011528) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 120407060603019) (lf 918828892922937388) (lf 1107993268392067108) (lf 120407060603019)) (node (lf 1548465) (lf 7600869293167915466782) (lf 1548465) (lf 1548465)) (node (lf 974951) (lf 882786895388745748) (lf 974951) (lf 974951)) (node (lf 3522847) (lf 882782497342308364) (lf 3522847) (lf 3522847))) (node (node (lf 26940786663461) (lf 963877535123947578) (lf 1098989367538040874) (lf 26940786663461)) (node (lf 100344237589254090412032012) (lf 7600977387255553949740) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523472943) (lf 141302814277670) (lf 8523472943) (lf 8523472943)) (node (lf 3293523) (lf 115458251046926) (lf 3293523) (lf 3293523)))) (node (node (node (lf 95118293082253) (lf 810737552788455440) (lf 294934) (lf 95118293082253)) (node (lf 134153036562613) (lf 6346391609265000529936) (lf 134153036562613) (lf 134153036562613)) (node (lf 117112149942421) (lf 1080983764853276744) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641107641) (lf 8707493781512778776584) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46731190542357) (lf 783715955963707422) (lf 108861986488346) (lf 46731190542357)) (node (lf 12685107373) (lf 7527046286976412385308) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 76974471168012) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 9076689871766028861448) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736230924) (lf 927837191689322542) (lf 13153894438) (lf 85837127663781805736230924)) (node (lf 1459212463857270853) (lf 1144001175227007006) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136905372803241) (lf 108856349040662) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 9224254819355742208012) (lf 3162411) (lf 3162411))) (node (node (lf 1342130966160048171) (lf 131952334995528) (lf 115462009143366) (lf 1342130966160048171)) (node (lf 1062962225558880396) (lf 9372080991117006307372) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445818463007429755056) (lf 13557309514) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3490145) (lf 9224317870850037137422) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1216014783430770703) (lf 734172511369134104) (lf 135247849406486) (lf 1216014783430770703)) (node (lf 135252682408119) (lf 8043618164838932889616) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426781003799) (lf 9298276018015710412876) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243499579) (lf 666607514191822856) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 5838725143) (lf 981891931754414110) (lf 9224416956638909235226) (lf 5838725143)) (node (lf 4228309023) (lf 9298122869240100470812) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 1157552656979132428) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 9224011624975863758860) (lf 3244301) (lf 3244301))) (node (node (lf 34636696838159) (lf 98966985834548) (lf 1126007667169984550) (lf 34636696838159)) (node (lf 44535120453701) (lf 783718698971414568) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 1157532866709061658) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 945833992576483342) (lf 3375425) (lf 3375425))) (node (node (lf 129754184654988) (lf 954876383787122766) (lf 137453047332946) (lf 129754184654988)) (node (lf 114363102445710) (lf 9150666020136072118318) (lf 114363102445710) (lf 114363102445710)) (node (lf 13724936103172250681428) (lf 1157536168062566468) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3211631) (lf 9002704743684521541652) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 40134926016521) (lf 3473785) (lf 1098959680723828756) (lf 40134926016521)) (node (lf 3288719377) (lf 1080981571400237142) (lf 9076743949046417866822) (lf 3288719377)) (node (lf 50033618231379) (lf 9298113876334496874550) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975260727) (lf 1157559258209747018) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 82209907429036952849055752) (lf 981874339165716504) (lf 1098993765584617494) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 9371720692151699734552) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 9372063014101892137072) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366077) (lf 891787497707962376) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 32437673631771) (lf 981877088682983464) (lf 13556596772) (lf 32437673631771)) (node (lf 499761) (lf 8855211861385427648542) (lf 499761) (lf 499761)) (node (lf 140751985574048) (lf 1157533965415399438) (lf 140751985574048) (lf 140751985574048)) (node (lf 3522841) (lf 891789696731217932) (lf 3522841) (lf 3522841))) (node (node (lf 1319065) (lf 981884785264377910) (lf 16509747242) (lf 1319065)) (node (lf 120410282221707) (lf 8855220876281263800364) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057627309) (lf 141302814277668) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490121) (lf 909805195020779534) (lf 3490121) (lf 3490121)))) (node (node (node (lf 24740957921293) (lf 3441023) (lf 9076843000750429503508) (lf 24740957921293)) (node (lf 16174686377) (lf 1144050655733727352) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 9150566947541339553850) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305946681) (lf 1157562559563251828) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221205) (lf 927848736091652124) (lf 1107970178647638042) (lf 221205)) (node (lf 1548349) (lf 6862900449926877265948) (lf 1548349) (lf 1548349)) (node (lf 67626206978123) (lf 1044909887320236040) (lf 67626206978123) (lf 67626206978123)) (node (lf 8523800671) (lf 108860778528776) (lf 8523800671) (lf 8523800671))) (node (node (lf 981871590655615114) (lf 963877534184423468) (lf 1107994367903711268) (lf 981871590655615114)) (node (lf 1515681) (lf 7600878300367170224158) (lf 1515681) (lf 1515681)) (node (lf 7986798631) (lf 1044916484390002708) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 1125976880844193804) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241161) (lf 1080971125435793466) (lf 1062977062656868394) (lf 57727112241161)) (node (lf 130306155323595) (lf 9371864818334892130348) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974385) (lf 1318954) (lf 1974385) (lf 1974385)) (node (lf 3539285) (lf 135249460641806) (lf 3539285) (lf 3539285)))) (node (node (node (lf 774704907479523466) (lf 107212047974416) (lf 127550328438806) (lf 774704907479523466)) (node (lf 1098981675520925844) (lf 711647910793822224) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771093) (lf 1144050653250650184) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445854497302812229816) (lf 639585916293333000) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117108525703317) (lf 819744752982736926) (lf 129752707727386) (lf 117108525703317)) (node (lf 12685058205) (lf 7822239228152575868956) (lf 12685058205) (lf 12685058205)) (node (lf 137453651968154) (lf 76968230133772) (lf 137453651968154) (lf 137453651968154)) (node (lf 2105585) (lf 8707908112678497615880) (lf 2105585) (lf 2105585))) (node (node (lf 103914386137229) (lf 963865988708352046) (lf 15570108454) (lf 103914386137229)) (node (lf 13691822274) (lf 8855364983772758523934) (lf 13691822274) (lf 13691822274)) (node (lf 16644907176) (lf 141302814277654) (lf 16644907176) (lf 16644907176)) (node (lf 3326251) (lf 9224263826554996965388) (lf 3326251) (lf 3326251))) (node (node (lf 26941055131685) (lf 139648916504648) (lf 135253218738246) (lf 26941055131685)) (node (lf 52232104534087) (lf 927837185985019950) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255365235) (lf 14094180434) (lf 8255365235) (lf 8255365235)) (node (lf 3195235) (lf 9224434964440348983310) (lf 3195235) (lf 3195235)))) (node (node (node (lf 96217938927759) (lf 756694357796782104) (lf 14093533206) (lf 96217938927759)) (node (lf 3825655849) (lf 9372026932528314974224) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 9298239990318203011150) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140443) (lf 8559955857719852957704) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1253401) (lf 1144003926154002462) (lf 311332) (lf 1253401)) (node (lf 8523341855) (lf 9371927859933582409756) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 78067540344846) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 81373255860236) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798358) (lf 954862087988478004) (lf 1107994367903711270) (lf 86441664369572614550798358)) (node (lf 57729796874311) (lf 9150404808059149271080) (lf 57729796874311) (lf 57729796874311)) (node (lf 137454793089226) (lf 1157536165243994138) (lf 137454793089226) (lf 137454793089226)) (node (lf 3506497) (lf 693632410490978318) (lf 3506497) (lf 3506497))) (node (node (lf 1433647) (lf 1080977171206242382) (lf 137454523727976) (lf 1433647)) (node (lf 5436465225) (lf 7896026217641687826484) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 1098986069003108385) (lf 139104933028053) (lf 139104933028053)) (node (lf 3342703) (lf 882786895388770324) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 92369178460297) (lf 3219847) (lf 115458653700116) (lf 92369178460297)) (node (lf 7583703085) (lf 1080983768276009050) (lf 9224434995226674561094) (lf 7583703085)) (node (lf 7718215763) (lf 9372026953419035902006) (lf 7718215763) (lf 7718215763)) (node (lf 113039213249465437307715638) (lf 1157554860700041298) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 97316511015049) (lf 1144003925751349272) (lf 882790193923653658) (lf 97316511015049)) (node (lf 1531963) (lf 8043618169236979400728) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 141300398063649) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792886373586534460) (lf 9127116808) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738724379) (lf 1134999476013858856) (lf 16375513124) (lf 50031738724379)) (node (lf 401441) (lf 783713201413275678) (lf 401441) (lf 401441)) (node (lf 1925315) (lf 1157554856136638478) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 1125976880844144652) (lf 3473693) (lf 3473693))) (node (node (lf 160531650773029) (lf 1135007172595253302) (lf 1098986069003108394) (lf 160531650773029)) (node (lf 8634058124478159274122) (lf 7822230229749414133804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080994218401956012) (lf 17247322150) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3244363) (lf 882783596853936142) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1207006484530069517) (lf 734170311808974864) (lf 84664811470870) (lf 1207006484530069517)) (node (lf 64325524299813) (lf 5829855753602429288464) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045637) (lf 9298239979323086733370) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554793) (lf 630578717038575624) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 679963) (lf 1080953531236483100) (lf 891797393312661530) (lf 679963)) (node (lf 8389107771) (lf 7822131141761518780444) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 1107974028146950152) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754603163894) (lf 129751499767816) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 1108013059601661988) (lf 1286173)) (node (lf 2105505) (lf 837756396941819934) (lf 2105505) (lf 2105505)) (node (lf 66527500755017) (lf 2416189462) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227943) (lf 115458116829196) (lf 3227943) (lf 3227943))) (node (node (lf 128104984289417) (lf 112161125400648) (lf 111063828348996) (lf 128104984289417)) (node (lf 130305886871693) (lf 9298113870836938735660) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856721) (lf 141300800765994) (lf 132507057856721) (lf 132507057856721)) (node (lf 3391835) (lf 8707754993589701623822) (lf 3391835) (lf 3391835)))) (node (node (node (lf 918828892453732493) (lf 954852740864573456) (lf 115454224154646) (lf 918828892453732493)) (node (lf 65425170161703) (lf 8043492064049366286352) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098997070630109332) (lf 9371873843126332932172) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69827377979507) (lf 7231763262812585050120) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 116558702772373) (lf 107212987498526) (lf 8707745992987516633114) (lf 116558702772373)) (node (lf 16980091037) (lf 9371783744745506291740) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 9396297740) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 639588115719241740) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 1080959579020197934) (lf 16778215462) (lf 846764701413179532)) (node (lf 47834058006599) (lf 8855419026968287068190) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255283307) (lf 84664811528218) (lf 8255283307) (lf 8255283307)) (node (lf 3506485) (lf 8707908114877520871436) (lf 3506485) (lf 3506485))) (node (node (lf 59926403964965) (lf 963882481382768716) (lf 129755928952906) (lf 59926403964965)) (node (lf 5302181903) (lf 8855355985369596788782) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867123) (lf 17248911468) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342691) (lf 882786895388655636) (lf 3342691) (lf 3342691)))) (node (node (node (lf 783713206245908618) (lf 878297595049787416) (lf 16509747222) (lf 783713206245908618)) (node (lf 3825639449) (lf 8043483061248158040088) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 9298239993616737894484) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 74769609441288) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107194376) (lf 810740302842593320) (lf 135247849373732) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 6346436652957855711262) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 1157509776159227918) (lf 6375989279) (lf 6375989279)) (node (lf 3375377) (lf 9395421196) (lf 3375377) (lf 3375377))) (node (node (lf 855771900802187406) (lf 1116991674574110772) (lf 1098993765584617510) (lf 855771900802187406)) (node (lf 99135754527523827993837576) (lf 963862685005971496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129722466349) (lf 1157560354500165658) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195205) (lf 9224065669270903930894) (lf 3195205) (lf 3195205))) (node (node (lf 3154468903) (lf 1135020368882270286) (lf 135256305746036) (lf 3154468903)) (node (lf 5436448785) (lf 7822338320538517733428) (lf 5436448785) (lf 5436448785)) (node (lf 138555110105300) (lf 1157536168196784198) (lf 138555110105300) (lf 138555110105300)) (node (lf 3482023) (lf 1062930883167944724) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 92369178460297) (lf 3416479) (lf 135249863294996) (lf 92369178460297)) (node (lf 11879702701) (lf 1144034163059310682) (lf 9003074072938827055186) (lf 11879702701)) (node (lf 12470512453668972429395) (lf 8855355991966666555450) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 140204310192311) (lf 1157554862176436328) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114908697043081) (lf 774708756574732316) (lf 1107970178647621658) (lf 114908697043081)) (node (lf 138001394393243) (lf 9150666008041444212760) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 725157614459142152) (lf 16711885015) (lf 16711885015)) (node (lf 139104664527037) (lf 1044909887320277000) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107389979) (lf 819749701120606252) (lf 945863679390810148) (lf 6107389979)) (node (lf 1564849) (lf 9297942726354516951070) (lf 1564849) (lf 1564849)) (node (lf 860263) (lf 81366276644884) (lf 860263) (lf 860263)) (node (lf 3408159) (lf 909804095509151756) (lf 3408159) (lf 3408159))) (node (node (lf 1324114368627277863) (lf 918836589504331834) (lf 1062958370958917674) (lf 1324114368627277863)) (node (lf 59929625469003) (lf 7527109346167288709164) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584145455) (lf 141300532297766) (lf 7584145455) (lf 7584145455)) (node (lf 3440973) (lf 1062927584633110542) (lf 3440973) (lf 3440973)))) (node (node (node (lf 112709673787531) (lf 756694357259911184) (lf 1062934181702746134) (lf 112709673787531)) (node (lf 93091568025198314593222676) (lf 7526956208386795044880) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 1080976068271767624) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456441) (lf 7231754255613330292744) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3557007381) (lf 756694358199435294) (lf 1098962979258712090) (lf 3557007381)) (node (lf 4094009373) (lf 9150296715071022415900) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 639588115115261964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 8560172030501967134728) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 837765199141748782) (lf 108856349114406) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 9297996769550045495326) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 1318934) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424553) (lf 135249326424076) (lf 3424553) (lf 3424553))) (node (node (lf 127555161366664) (lf 116559171977288) (lf 134153572876356) (lf 127555161366664)) (node (lf 130305886822541) (lf 9150666019036560490540) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011597586640) (lf 141303753916458) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3375457) (lf 9002920913168100835342) (lf 3375457) (lf 3375457)))) (node (node (node (lf 43433863553039) (lf 1080971122617221136) (lf 344086) (lf 43433863553039)) (node (lf 12752191671) (lf 6420223621556246741008) (lf 12752191671) (lf 12752191671)) (node (lf 48934106587207) (lf 9298140910026889052236) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732068411) (lf 8707502788712033533960) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 30238650343447) (lf 954852741804097566) (lf 8707755000186771390490) (lf 30238650343447)) (node (lf 4228341807) (lf 9298077833243826683932) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 1157532865769537548) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 8559928838321111941132) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915351) (lf 1135014320159031342) (lf 1044942872669356070) (lf 52228882915351)) (node (lf 1468229559387799623) (lf 9150666011339979096094) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 876619) (lf 10805788698) (lf 876619) (lf 876619)) (node (lf 3440955) (lf 78067875889166) (lf 3440955) (lf 3440955))) (node (node (lf 130304007577741) (lf 1117004868713644108) (lf 127557442535506) (lf 130304007577741)) (node (lf 113813078204559) (lf 9150512897748741242926) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 16778535034) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178861) (lf 1107966880112623636) (lf 3178861) (lf 3178861)))) (node (node (node (lf 927837191354310794) (lf 878304192119652376) (lf 1044942872669356054) (lf 927837191354310794)) (node (lf 8120639513) (lf 6420178589958019465240) (lf 8120639513) (lf 8120639513)) (node (lf 118761685926086) (lf 9150666042126304673878) (lf 118761685926086) (lf 118761685926086)) (node (lf 1144052860663316666) (lf 909801896485765128) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 119309428007049) (lf 107213658587176) (lf 111055640805412) (lf 119309428007049)) (node (lf 12819226783) (lf 6641602572536254922782) (lf 12819226783) (lf 12819226783)) (node (lf 729121) (lf 141296773939214) (lf 729121) (lf 729121)) (node (lf 3490065) (lf 1107962482066112524) (lf 3490065) (lf 3490065))) (node (node (lf 104464343359630) (lf 100066497462326) (lf 1108013059601661990) (lf 104464343359630)) (node (lf 50033081294923) (lf 8855419032465845207080) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429734148749316948012) (lf 107756703219745) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3162439) (lf 891790796242845710) (lf 3162439) (lf 3162439))) (node (node (lf 104465417232526) (lf 1080980469741125716) (lf 8707908145663846449220) (lf 104465417232526)) (node (lf 14027448525) (lf 8043618185729653817398) (lf 14027448525) (lf 14027448525)) (node (lf 138554908508340) (lf 1157554859894734918) (lf 138554908508340) (lf 138554908508340)) (node (lf 3277173) (lf 945837291111497748) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 1122313) (lf 3408249) (lf 882786895388819476) (lf 1122313)) (node (lf 1450033) (lf 981902377450422358) (lf 9224281872839343685702) (lf 1450033)) (node (lf 16174948497) (lf 9371864823832450269238) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 1044946175029739594) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907356971112272592904) (lf 954852741401444376) (lf 1107994367903711254) (lf 82209907356971112272592904)) (node (lf 12416622761) (lf 6420223625954293252120) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 9298276025712291807322) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084829) (lf 74769609555976) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 7969822190145161560200) (lf 954870334661230632) (lf 137447141097508) (lf 7969822190145161560200)) (node (lf 516145) (lf 7822194193255813709854) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 882783596853862414) (lf 1777825) (lf 1777825)) (node (lf 3424537) (lf 8707556834106585333772) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 954870335600754742) (lf 15570108458) (lf 270353)) (node (lf 120410416455883) (lf 9372062974519473537064) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307900154029) (lf 111061479538724) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408201) (lf 9529769998) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 7748542319452104507412) (lf 13624270987)) (node (lf 11879686289) (lf 1144046259834699888) (lf 11879686289) (lf 11879686289)) (node (lf 119861130453186) (lf 8855392020763685584954) (lf 119861130453186) (lf 119861130453186)) (node (lf 2039929) (lf 1157560360003092588) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252850312) (lf 89620667236380) (lf 945840589646381082) (lf 7674638256168252850312)) (node (lf 1126004373065261210) (lf 6346391615862070296604) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1117012018962530456) (lf 1157533965012746248) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 2089087) (lf 909801896485928968) (lf 2089087) (lf 2089087))) (node (node (lf 120409073885339) (lf 927836092177694764) (lf 945864778902454308) (lf 120409073885339)) (node (lf 1548449) (lf 7896017198347805163550) (lf 1548449) (lf 1548449)) (node (lf 843847) (lf 1157533965818052628) (lf 843847) (lf 843847)) (node (lf 3178789) (lf 891789696731267084) (lf 3178789) (lf 3178789))) (node (node (lf 31338833174565) (lf 981886984287633466) (lf 1107996566926999594) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 8043699245025388494892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584177088205996078) (lf 141303753916454) (lf 13503584177088205996078) (lf 13503584177088205996078)) (node (lf 3391829) (lf 127552879132686) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112710479126669) (lf 819744752043212816) (lf 107756703219734) (lf 112710479126669)) (node (lf 1098981675520925844) (lf 6420178585559972954128) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470319253) (lf 1135026961187029064) (lf 134704470319253) (lf 134704470319253)) (node (lf 136904835801273) (lf 9076428662987640897544) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801155093) (lf 878297595452440606) (lf 111061009776666) (lf 46732801155093)) (node (lf 12685107357) (lf 9297933718055750565916) (lf 12685107357) (lf 12685107357)) (node (lf 137453652033738) (lf 141296639590412) (lf 137453652033738) (lf 137453652033738)) (node (lf 2105599) (lf 8560199052099731406856) (lf 2105599) (lf 2105599))) (node (node (lf 86322065875085) (lf 927848737299611694) (lf 13288128550) (lf 86322065875085)) (node (lf 178125984563269) (lf 8043699237328807100446) (lf 178125984563269) (lf 178125984563269)) (node (lf 16644964585) (lf 141300532297750) (lf 16644964585) (lf 16644964585)) (node (lf 3195179) (lf 7453376395475658784780) (lf 3195179) (lf 3195179))) (node (node (lf 1342130966965354539) (lf 131954482479176) (lf 127556637229126) (lf 1342130966965354539)) (node (lf 1062963875027648652) (lf 7600869301964008489006) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986913395) (lf 13557047370) (lf 7986913395) (lf 7986913395)) (node (lf 3514795) (lf 8707908115977032499214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 87420906365067) (lf 878287699444989976) (lf 13153894422) (lf 87420906365067)) (node (lf 16510337207) (lf 981863889644355600) (lf 16510337207) (lf 16510337207)) (node (lf 65427317907527) (lf 9372081008709192351820) (lf 65427317907527) (lf 65427317907527)) (node (lf 67627683373115) (lf 81372987424776) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 5838921751) (lf 1080953531370700830) (lf 9076861018447473901594) (lf 5838921751)) (node (lf 8523341879) (lf 8855419025868775440412) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 1157554856002420748) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 666609712141336588) (lf 3293453) (lf 3293453))) (node (node (lf 52228882882575) (lf 107214463893556) (lf 909835981346619430) (lf 52228882882575)) (node (lf 48933166964805) (lf 7600842277067709333544) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846266603) (lf 891797393312587802) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 1062927584632946702) (lf 3408193) (lf 3408193))) (node (node (lf 1062952877965025420) (lf 963883580894396494) (lf 129757942218856) (lf 1062952877965025420)) (node (lf 113813011087502) (lf 9298239972726016966702) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724936103172250681396) (lf 945863679390810145) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3244399) (lf 81366410887188) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 40134926082057) (lf 3506553) (lf 107762072190996) (lf 40134926082057)) (node (lf 7583703087) (lf 1117010366271782998) (lf 8707908146763358076998) (lf 7583703087)) (node (lf 5839167571) (lf 9371900852629469298742) (lf 5839167571) (lf 5839167571)) (node (lf 65428660084791) (lf 1157560357721391178) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 79724190736521) (lf 1080953530968047640) (lf 1108013059601661974) (lf 79724190736521)) (node (lf 16711622825) (lf 6715425574329711493144) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 9372081028500401651824) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658419804) (lf 909801896485879816) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50029859676187) (lf 1080956280485314600) (lf 14093533220) (lf 50029859676187)) (node (lf 499745) (lf 9297933719155262193694) (lf 499745) (lf 499745)) (node (lf 942183) (lf 1157536164438687758) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 909804095509135372) (lf 3375389) (lf 3375389))) (node (node (lf 1319057) (lf 1080963977066709046) (lf 16778215466) (lf 1319057)) (node (lf 8043708269824413548682) (lf 9297942734051098345516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127393965) (lf 141303619682340) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539273) (lf 945833992576614414) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42333143965709) (lf 3473791) (lf 9003074038853966594068) (lf 42333143965709)) (node (lf 16174686353) (lf 1144052854756982908) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 9298140900131284402234) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 1126035157578367094) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 679957) (lf 954852741669879836) (lf 1125984577425555482) (lf 679957)) (node (lf 4094124085) (lf 711654507863588892) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 1157552656710696968) (lf 67626206978075) (lf 67626206978075)) (node (lf 8523800639) (lf 111059801817096) (lf 8523800639) (lf 8523800639))) (node (node (lf 981886983952629915) (lf 981879287706239020) (lf 1062960569982205988) (lf 981886983952629915)) (node (lf 2105529) (lf 8043600158137004769310) (lf 2105529) (lf 2105529)) (node (lf 6912794663) (lf 1098959680723755028) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 107761535320076) (lf 3326245) (lf 3326245))) (node (node (lf 57727112224777) (lf 1116994973108994106) (lf 1108013059601661994) (lf 57727112224777)) (node (lf 114912724082829) (lf 8855364991469339918380) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194665) (lf 2105386) (lf 7584194665) (lf 7584194665)) (node (lf 3359063) (lf 137448483930126) (lf 3359063) (lf 3359063)))) (node (node (node (lf 918820095555379338) (lf 918823943845543952) (lf 135247849357334) (lf 918820095555379338)) (node (lf 1499191) (lf 7526983229984559317008) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1144052852273938504) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302006923448) (lf 639585916427550728) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 117110136316053) (lf 837759151492251678) (lf 134150754304026) (lf 117110136316053)) (node (lf 16980091061) (lf 9371765730346996776988) (lf 16980091061) (lf 16980091061)) (node (lf 1126020317460381850) (lf 141296639754252) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3187075) (lf 9076842994153359736840) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 963877534318641198) (lf 15838576678) (lf 720662262378037388)) (node (lf 14228693186) (lf 9298086841542593069086) (lf 14228693186) (lf 14228693186)) (node (lf 136355549880488) (lf 141303082745878) (lf 136355549880488) (lf 136355549880488)) (node (lf 3375413) (lf 8707773006888699510796) (lf 3375413) (lf 3375413))) (node (node (lf 59926672416811) (lf 927853684363739212) (lf 137452242026566) (lf 59926672416811)) (node (lf 5302214727) (lf 1080959575597318190) (lf 5302214727) (lf 5302214727)) (node (lf 7986896979) (lf 14093918290) (lf 7986896979) (lf 7986896979)) (node (lf 3228003) (lf 693635708220522516) (lf 3228003) (lf 3228003)))) (node (node (node (lf 113810124972175) (lf 774708756306296856) (lf 15570108438) (lf 113810124972175)) (node (lf 3825655833) (lf 5829873772398985314328) (lf 3825655833) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 9372026966613175435342) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204713140411) (lf 9002677715489687502856) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 13745439023113) (lf 774711505823563816) (lf 107756703236132) (lf 13745439023113)) (node (lf 12819325111) (lf 9150666010240467468316) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 141296773808142) (lf 8523604055) (lf 8523604055)) (node (lf 3260687) (lf 8707529812508821061644) (lf 3260687) (lf 3260687))) (node (node (lf 86441664369572614550798350) (lf 963869287243235380) (lf 945866977925742630) (lf 86441664369572614550798350)) (node (lf 57729259986953) (lf 8043618178033072422952) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1157559254988521498) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 693632410759413774) (lf 3522881) (lf 3522881))) (node (node (lf 26941189349391) (lf 1080977173353726030) (lf 134156257230956) (lf 26941189349391)) (node (lf 7583965263) (lf 9371765743541136310324) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 1157559257807093828) (lf 139104933028021) (lf 139104933028021)) (node (lf 3408241) (lf 891794094777729044) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 10201727113) (lf 3244411) (lf 127553281785876) (lf 10201727113)) (node (lf 3288670225) (lf 1080983770423492698) (lf 8707809069770579001418) (lf 3288670225)) (node (lf 6107619411) (lf 9372062982216054931510) (lf 6107619411) (lf 6107619411)) (node (lf 140204444672215) (lf 1098993765584617505) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697059465) (lf 734173611149213724) (lf 891797393312612378) (lf 114908697059465)) (node (lf 67624059232299) (lf 954846689523990552) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973286937) (lf 141300800765985) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245805) (lf 882780298319020040) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959676955) (lf 1144006675268616232) (lf 16509747236) (lf 3959676955)) (node (lf 96718788214909369626001440) (lf 7527055295275178770462) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925283) (lf 1157559254183215118) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 76968632827916) (lf 3490077) (lf 3490077))) (node (node (lf 160532187643941) (lf 1144014371850010678) (lf 1107993268392067114) (lf 160532187643941)) (node (lf 1679437) (lf 9297969755648862617644) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 311329) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3293515) (lf 891790796242894862) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1207006484530167821) (lf 734172510832263184) (lf 84665214124054) (lf 1207006484530167821)) (node (lf 64324987297813) (lf 6346364587667236257808) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 9372026955618059157562) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 630578717172793352) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1220629) (lf 1116982328255512604) (lf 945840589646413850) (lf 1220629)) (node (lf 4094074925) (lf 7895918118056491204636) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 1157560353292206088) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153061709118619838) (lf 134149546344456) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 15944730714125) (lf 1144008874291871788) (lf 1126029657402867748) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 7527109338470707314718) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 17247272982) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 127552744914956) (lf 3260711) (lf 3260711))) (node (node (lf 128105521160329) (lf 112163272884296) (lf 115461874925636) (lf 128105521160329)) (node (lf 130306155323589) (lf 8855419034664868462636) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 141302814277674) (lf 132507057856689) (lf 132507057856689)) (node (lf 3490139) (lf 9076689875064563744782) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1171471) (lf 963859940119330832) (lf 127550328455190) (lf 1171471)) (node (lf 65424633159703) (lf 8855148803294062952464) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 9298113888429124780108) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827377979483) (lf 7305550239107557474312) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 116560313385109) (lf 918823944785068062) (lf 9076680874462378754074) (lf 116560313385109)) (node (lf 9298010295745849426076) (lf 954848888547246108) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869853) (lf 17248124940) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 78074720927756) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 1080971124630487086) (lf 891820483057057830) (lf 1302559)) (node (lf 56630687899719) (lf 9150566932148176764958) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742795) (lf 88521021145114) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 9076842996352382992396) (lf 3424567) (lf 3424567))) (node (node (lf 59927477723179) (lf 963882483530252364) (lf 134153975529546) (lf 59927477723179)) (node (lf 114912858300615) (lf 9371864819434403758126) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528306159669) (lf 16375881844) (lf 66528306159669) (lf 66528306159669)) (node (lf 3178857) (lf 891794094777614356) (lf 3178857) (lf 3178857)))) (node (node (node (lf 927828394321764490) (lf 810737553325326360) (lf 16778215446) (lf 927828394321764490)) (node (lf 8120639541) (lf 9371648634557661675544) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 9372026969911710318676) (lf 135804250415303) (lf 135804250415303)) (node (lf 138004481663163) (lf 9126985736) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 101715094446217) (lf 819747502097350696) (lf 344100) (lf 101715094446217)) (node (lf 12819292335) (lf 6862945487022662680606) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 78067741761550) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 909804095509020684) (lf 3408145) (lf 3408145))) (node (node (lf 87971601793166) (lf 1135006073083625524) (lf 1108000964973576230) (lf 87971601793166)) (node (lf 99135754527527676485877768) (lf 981877083783888936) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792233005) (lf 1157562553523453978) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227973) (lf 78067876003854) (lf 3227973) (lf 3227973))) (node (node (lf 4228243499) (lf 1144027565989544014) (lf 137455329034356) (lf 4228243499)) (node (lf 7583965257) (lf 9298113875234985246772) (lf 7583965257) (lf 7583965257)) (node (lf 138555110105268) (lf 1157540566243360838) (lf 138555110105268) (lf 138555110105268)) (node (lf 3506545) (lf 1098959680723779604) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 9597722763) (lf 3441021) (lf 137448886583316) (lf 9597722763)) (node (lf 11879702697) (lf 1117024659922944112) (lf 9224435001823744327762) (lf 11879702697)) (node (lf 120410953392339) (lf 9298077849736501100602) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654621749462) (lf 1157559260223012968) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 114910844559497) (lf 783715955829489692) (lf 84665214222362) (lf 114910844559497)) (node (lf 138001528610971) (lf 9372026936926361485336) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 74769341095944) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606975724) (lf 1107960283042988040) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 102815008792731) (lf 837764099630121004) (lf 1044942872669356068) (lf 102815008792731)) (node (lf 1564833) (lf 6715425577628246376478) (lf 1564833) (lf 1564833)) (node (lf 7986815079) (lf 9932382228) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 1062926485121449996) (lf 3440927) (lf 3440927))) (node (node (lf 1324114369164148775) (lf 927843788759089210) (lf 1126008766681628714) (lf 1324114369164148775)) (node (lf 59928551710733) (lf 8043618180232095678508) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523751503) (lf 111061479538726) (lf 8523751503) (lf 8523751503)) (node (lf 3457357) (lf 107761669537806) (lf 3457357) (lf 3457357)))) (node (node (node (lf 95118293049483) (lf 774708755769425936) (lf 1098962979258581014) (lf 95118293049483)) (node (lf 134702591025301) (lf 9371630615761105649680) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771155) (lf 1135019264605519944) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775325369) (lf 7305541231908302716936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5704491029) (lf 878294296917508126) (lf 1107970178647670810) (lf 5704491029)) (node (lf 8389107757) (lf 9371657643955939688476) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 1157503178955145228) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 8707745983091911983112) (lf 1056895) (lf 1056895))) (node (node (lf 85837127537679366701088780) (lf 95668450951214) (lf 115454224187430) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 9371783745845017919518) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 2105366) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3457321) (lf 137448349712396) (lf 3457321) (lf 3457321))) (node (node (lf 127555698237576) (lf 117658683621448) (lf 135253084520516) (lf 127555698237576)) (node (lf 1062963875027697860) (lf 9298239971626505338924) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153054011597586608) (lf 141304022384682) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3408225) (lf 9224281842053018107918) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43433863667727) (lf 1116982327450206224) (lf 108856349114390) (lf 43433863667727)) (node (lf 135252682408119) (lf 7527046280379342618640) (lf 135252682408119) (lf 135252682408119)) (node (lf 48934106488855) (lf 9150666036628746534988) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727731871803) (lf 9224011622776840503304) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47830836387863) (lf 954870333990141982) (lf 9224281848650087874586) (lf 47830836387863)) (node (lf 4228341791) (lf 9298086840443081441308) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 891789696731193356) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 8707502790911056789516) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 1144009973803499566) (lf 1062957271447273510) (lf 34636696870927)) (node (lf 117661570228418) (lf 9298239963929923944478) (lf 117661570228418) (lf 117661570228418)) (node (lf 876587) (lf 10335821850) (lf 876587) (lf 876587)) (node (lf 3473723) (lf 78068144324622) (lf 3473723) (lf 3473723))) (node (node (lf 130304812884109) (lf 1135019267223158860) (lf 129756465823826) (lf 130304812884109)) (node (lf 114363102478534) (lf 9298086850338686091310) (lf 114363102478534) (lf 114363102478534)) (node (lf 68727597867061) (lf 17249026170) (lf 68727597867061) (lf 68727597867061)) (node (lf 3244397) (lf 693635708891643924) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1187857) (lf 89620398800920) (lf 1098986069003108374) (lf 1187857)) (node (lf 12416639157) (lf 6641539518842936737816) (lf 12416639157) (lf 12416639157)) (node (lf 135254427492562) (lf 9372026971011221946454) (lf 135254427492562) (lf 135254427492562)) (node (lf 1135045110511911098) (lf 1044909887320145928) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 828750302635262088) (lf 918826693899681832) (lf 115454224187428) (lf 828750302635262088)) (node (lf 17114325167) (lf 6862963501421172195358) (lf 17114325167) (lf 17114325167)) (node (lf 663585) (lf 88520215838734) (lf 663585) (lf 663585)) (node (lf 3522833) (lf 693631310845132812) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 918834390481076278) (lf 13153894442) (lf 1318945)) (node (lf 12175328519692063703115) (lf 9150566937645734903848) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13429788191944845393964) (lf 107762944606244) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3211591) (lf 909805195020763150) (lf 3211591) (lf 3211591))) (node (node (lf 12752126127) (lf 1080980471888609364) (lf 9076843027138708570180) (lf 12752126127)) (node (lf 16174948559) (lf 9371783759039157452854) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 1157559257941311558) (lf 2023543) (lf 2023543)) (node (lf 3342709) (lf 1044916484390043668) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p40194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3460a86cb182e301429b84950d92306435e9317101215c45318049180d064e2e9834f08521b1c3668c150d96305c6028537092a2ffc3648c190a1238742b985711736301c4cc83c7005601240258a63159e202413d82770325266636386cd182a1b2460c8bff0d96305c60285371c3a15c460385731736174c1a784950a0a0cd4197844f133200ac024804b14c62b3c404827d261d266636386cd182a1b2c60b8c050a6e1b2460c8bff1c3a15cc9938b9a869f1b1c4cc834f0d921b1c60c8c0f0d9a30546028bff132e26642849331265a301a998c571068637aa997c6cb0d9217d2996c3bf078e2cce011800490131b243638c190582138c3668c1507f6086c0c386cb182e1af419a8633100e202436b86d90e221be43e0814301121404084816100ae05ec599532b86660cbc0e0532980520012993c333065207aa0b4c6c90d8e306435e83350642138c160850102860c5c0b4810902f22cca992c04300094c8e1ad932186924c7e923877ca63b14141978104a637086c1fd85b2a6330aec34a53178582138c3198695262b201c989c81d10354c3e0818a92a46748cc0e352958bba124426d863308721e9c4034e1f86961dec93f81988ef31cb4397c7bb0ef1064e6c68de903261cbc94a834a97ff2ffc36389971332146a709c6df0e192ffe194832f17fe1b2c3649315048617da6c7ce231c1212cc7094c118ba6091a5ffc0b70ade1b1c3658c170d92306435e8c1117fe2fbc2ef82bb04ee363c2c38c0709be1a543a9c81f0db21d4c11d4d8f8d8e1b2c60b86c9183230445ff8bef0bbe17dc31085670aa21b3460a8599250e0e5c1de8e1f0a6e4c4a608c5690d9a1b2c364850906660ca40f085990782304422785f498234c3c6c74bff8d961b24197832917fe17d41224bff8ace15a436486c718320ca419080d1159e4c5c15384cd17fe304408a865f1aed4c3e36386cb182e1b2460c832f06524c3a98bc6c7132e266498453158d8e1b2c60b86c918320cbc194824d17de177c6ec53139c5637bc71685cd0a4a0d1c3b9c5130ee64c4640987caa61f177c1228beea61b141419a832f0205363e6dd8ce90d8e0ccc1948d8f03c2074c5cd530b804a04ca70ace150166353a984c021000949561cd9254a60f0e6c0e9808114bd4a2e33c84c31ac11cee39d928b06b54c160128004a60708dc0cc53018d8e143297fc12502a52b1e11281b895872b0c15a82b1158d2b0e56182bf15a54bf624586c304e20b8c30492fb862e18c497cd2cf0ed105ee190817aa5ef048c00252f580420142964c501259210ea979c6bf09a21994978c5010d62209c3de52ef83161432976c33f08f94bae0c582c705de0cda974c2f704b94b9e21184c8a5cb0cac971c31b03f9337612b8f1899b7336c66e83368b8b1b342e252e1870e0f823b3c767062d4b7e1c383c2a5bb0ce41a752db8e2e0a6c36e8760a5b30cec00252d78ada146a96ac02100992a8635f86c315414b4e36f87c8a5a31afc3618b86a59f1b6440452cd8a021c4440e87bea5634ac409e52cb8316012c0a952c98f7e1e9e40e87a68f8b1b743e285008f431f1c3d048279052209a963c38709911d4640e87509b030c5c3a8881d0ecd35fe6c08d7f066d4b162b38596a587159c2ca52c1844a4afe16581e0a57b06340828505066d4aee11e87132573202c3a952b78596091295ac2cb044a0cda07fc18d01fd05d60c48174a567159c28d52b18e2e0c5c36e876c9b5f36bc6d683369b27364c6ca8336a55f0bbc15052ab81a64aac06c529f86724a7a956c28d2557128c08252a9a4a6071a082c18d02091bae37588150f251cce289873303394a9e03286ed0f014a9603287350ddb200c376475990521d621afc33b06bd4a8e40e8710a5430c5c3f987f50ed54a7e2228424902f200c40b47b38a021ecc41487bc8f5f20a43d7529d8e8a1f7640987dca537494c1c147018fd21c02639c6cd0d921b1c63985a118d94a660fa81fb1a011e0e3dd8782a52f07cc0e4474da4d21cc236ac6d50e994a5636a877aa5271594948c38524a60722947c6d50e754a3639d835d25171b543c25289902a1baa940c3d125014a1e36686cb0a8d4a163c187bb0e714a0e1b4834d1be1304e36686cb0a7614f460952818aae496692c85128f2b200c3ca527f8daa1cba93ec1d524f7066493cd2690e8930262d285a118111e963dd87a4a4ef144c3e887a38fd21e8a93ac1f5038949ce28987338e6620543e6527183f60682937c3cf1c0135866b0926d816234fa935c4430be949a64098726a4cf1b2c364832f065217dc92e8242a4cb204c37152638aae49863698382a4bf48bc3ca525d8d961b2422385f4a4b7007c03c52598fa649063cb8384971f1b343649241171d495e1948321054149561c19249068d494e3a587978f761e5a369c7970a261b4c3e9525186ba493e3bf8792a49b0e64925c383069649263c8924790261dca922c6cb0d8e11e430f5243803e023c03c52418d9a1b242ba857717cd2e3e5c7857117191b463a386d10e66067291fc5170a2a48f600f8004a4770e641a552398a260d7491bc7cd0eff20543bf52318a2648c40e4474990061d223e7c7cf0a2548d62ba85771905489e91392338a2648c63a4922f90061f3a916c74724572054399522983ea157c0e4522783ea0722912c1f50341488e199832f0375) (ReplayFast.packedGroup 6 0x1334264865308161a4440f86d90f524cd421c4d6f8d8e1b2c3668c8d09221b2464785dd071a0b042718183265a1af42848505066a0cbc6a88a9f020602dc0a087130e2e1b6436e87a9104610ec34a834107822a4c1a783a119d13546248818304fa03146a7c0f514c605021c6c6c70d9a0e340148a25144e001269bc1e10b2530de194832105450e3636686c90d8e0cd4190817916c20e34642810f186e35dc2b58678986f1b2436386cd191e0ca419086530cbe0a9461b438d8d921b1c3668c8f0582138c0c1932d0d7a14242828335065e1c4469b8a9f020602dc63781411ade1c5c1a786dd10461a541c6930e9a6f070436386cd06420cd40bc80db16c12e6e16084e30d224c543174711816207021c6c2c109c61af42e9926b0719070636386cd265a0ccc19481c103c22f020e0c6c90d8e1b3464784e30306070436b8711065e1af43658c8d103634dc2b78c5517f60ca416086950ba6093405b8c6317364cb45128a270a120cd419981cb005a29b46a880a49a6f4cb46638d4f0d8e1b349968329066607ac5e081db1a6d2e6e99686cd0d8e0ccc1948a93173607ac5e08bc50066339a5cdc6c90d9a4cb45cd5335816e03140818a9ea6674cb436686c706660ca401981e717814c9e0f383c3178a2a4a6a8c0050d921b1c3668c8f0582138c99686bd0a120ca41908025004e0f0c2b785930d26159c26682a7264d070636386cd03064cb43658c8d0a120cd41998705100e4ccc5fd8d51153e126413e80f301e2001c05b80a914da00245c286bd06660cbc194824d0382174c29886329aa31b1c366933317f61b2c3648505066a0cbc0818c6f019e17d46a853338d8e1b2c3668c8d0e0a4ccc54f930d0d921b1c3668c8f0d9632342ef8233265a28945138d510bf20d3c0bdc44f02f60012999c2770306126406180f08e7f1fd439f4a31830a28c2935c6cb0d9249aa3b4c31701e61da4383c80b0e0d4cc63b483168fdf0cd400f87eea65b1b343638a25144e00146b0c0211ac14c9e61b865f19094be697c8316a63b061407a808d0e0e202c37c531998ee03445fd47ab8dba1eaa637c6c90d8e1b3464786cb191a17742ef8c77019e2fea1c6c4cb0ca61a421c4d2cd028505ee36686c70a120cd4199832907820e34013802907123214052815302f631bc5368af116c2016c0878cf4a61f15bc1e3525d84fa18bc07a9237901e1c2e3e3870a9b3b083c2d94d8f9b3a07d46d94ca7804e0012652cdf9079e3822631c2c1028931562ef93189333329c4cc8de306de37a25c4c6cd0d8e315429b8b8898ab1b3436392371895305e280816f15471b8c3de46fb8e0e202c3e046db8db61bea3dcc6df0f711b8e414871a80d701ac00246cf8f221b3c371803686a30ce41a84a3181ea298c0a24801902a20021a7d32f15261b3436486c7088e0d3c28a8a27146216442b88e148fdf00840bd434f95263154551834f088e1fba5bcc54703751fbe6038bc51c290d3e36686c90b321fbc2c880cf0a2e2f5c1a7801695472a4c36686cb0d921b1c199832f15464a1c6528ca71896313460b85910ace15a40e0925d16f2131c29c8d8f1891305e60b928706660cbc0e08c62994f26641b88ca6994b2a8c94386cd0d961b1c199832f194a378c6f4836f1896313429c81c116f1305e36686c90d8e313c2b88c4a95474a1c5514bc58d9a1b243638c17178a323a633c2330bed2a8e5499327263a2a8a631c6cd0d961b1c9878e1d191a312c5c4c53d17092a8e199832f03821b2c36486c718ce4c3c2b88c91189e2a8c5c4853718c54c9e19d86cd0d92142419983290b3216442b4851703c20d8491e83e2a61f1b2c3638e1d1bd632c41b892371899497e6f883991c1d48de29c8b789c4b1b2c36480cd019617e2657c0d10be92f162ba8bc4982f1b343638c16994f0dac6fc4c678d9a1b2c2a786c7191a2a7c5c28c4b0a7a318e0078cae982f15c42bb8bc095271b3436486c718c6319c5498c170ae6301c5d64c55889e4cba3bcc779068d305e5498dd4982b0d2c3bcc779032d303e54986c70d92319c3668c6306660ca40f58bad0ae63752602c6df0dfd2ffe91b851297df144c92f838095272a4c5eb408181024c1468b4bd78d921b345cdc59906660ca40f04acf868e1de40ca4a938d921b343638c630a120ccc19085910ad248fc10183e317ae168c62a4a638e22207438247f38db61fca4cccca7194a0da46574809901a1e2e3fa878a8fdf1b2c36485f6869f00ec002419380d200120b4c6cd0d961b2436386bd0a0a306460a8c17180a0fdc24a8537069e064c4048a93030a09f46078b9b042a15cc2d987f10db21c1c3c4816901ea26641bc416982d200ac36388091526301428483350666001c00580a914c505a636386cd182a30141fb86cb182e14dc3648c19181e2e6c2b986bd042a16cc3f986db0f861dac3f886d90e0e1fbc36b871103262ffc71285df17de2024549827d030a0d3c24a832f0652093405b80d101e205a45674c0f97fe301e199832903c526661a080b708b11d0e36f874290130d3c36386cb182e2ffc1998329180e266498680cf019a2fbc5678277101207aa4ccc34f0d8e1b2c60b86c91832177c4cc8bee980f064c1a786c70d9a30543658c1717fe1b2460c832f06522e6c2b98e250bbe2fbc067824c83274a1c0c94999819e4c32404c02b0d8e)) (q (ReplayFast.packedGroup 6 0x4a841e78d0ea677116c91c524fa49e0e1299cc50508f94cde9908358a66b4c7c1a353338d921b1c33d532f8d5202025bec6c90d8e2df2996c42d06914cae0ab8064868b0da41a246f38ec61bca378c7bb0de136562978d94a64f11b41ae53199b6636dc1b48db0a62318a4309530f89820e525bfc55d070920163f4880496fb131433c4b778d962df45bf853716ed2f7e36686c917b615cc5ef52e186ba4af63bf8746a5430f4c1ea8df4a5230e649314c8983321c9e28993110e4d05a65b5816897071b2c3638081191214e45c14e258d9a1b240408c830cb230aa6cdc35d0b5231343c04c6b8b5e16a261ec6cd0d8e30f2626c8030fcd31163b9834a9847158425c838496fb1b343658c45190214f45be4c2190061f9c2d54c1398e22f742d08c6a981330240b44c038abe48c25b5cb6b1b352e263c1835c970f1b2c363808117122e1c29d8c4c9803130423e4b6d969a1b343638c210b42308a3e8c7d10a252da636686cb16d2304c600853918052dae6ed82571a7d2da636686cb16d62db429b8b689c3349cc0cf4daf86660c8419783291b5d2f862b286c90d8e2f845ef86590cae4a426fbc3cf1b852e1e36586c717122e1a5e6c6cd0d962f745ed8537179936963c985ab0fcb20543f24d95a51a06826b7ce2b1c3249ac6f847d58faa144a3e6c7cd0a2535962e68dda9a9f199432f86de99d30e5c9304ce3879e37f25c6c3991ac92e2e5c6859f1715335e3638bb30d9a2ebc2d08b8a999707e40e24c5d83f20722629c369068d2e96675839f1c512d362d285a3010129a61cf803c8fdf317462d8573174d00f654986cd0d9231442cf8ba50ae6314a01dc7ef0d9a1b245ed8b4d18da0164534803d007631442bb8bae987f0ef42c84c3d979a310c2d08c40974330fc5d08573187932ae0c180c504f203d2513c0f506ee1c36513870c9937002c109802d2639324636282190a7616ca0aac507059a0552647c227014932362ae85a907021fae3cb87ea98ff03dc06b4c77880e08bc053482985aa1a8a38dc3fd25c10c360b7871b10521bd43878089061a050a631c5f30d41313e364828b0bde1932625c18b02a930ee160869298631b8c3814c1185062d6a551c54500310ea61a183f107511ee62808aa302e10dce247834306e51c960b684bb0f721c92607c187005e13840a24bfb83060af40168144978b1b0426d85e30d292f0611b9010970b0cfc223842496e709f424c86fb8a021bec0784b6180460e3a5adc49f02052cfe0fa8da48dbf4a1c36f4af18a5e1cec0cf46df8d921b1c3658c9101021b7c6e94aed83c20f042cc4ad583f607e46ca4a9f84f606ca536c49907f6086c0c38537001602341bc86ff8dfe289e3b8878e9037031426e8a308e2f1fdc37ec7c70df91c4610d83fb01111b7e29b8c4e8dbb07546c646d989c6318c1ee86948daf0cec1a6446b89c60b0434a814107bb208c1c6c7c70e2d05ee0bd8aed15aa046c55f417b82f62cfc0878c30869f0cec1ee8360866b1b7c392424da54216ca0e0c0810d961b1c61d853916e505ee08a810d16b5020e14c81c681031b343638509066a0ccc1948a27144a4cb40418af102aa054c04081c11c4a001401280a5002d02060e08081265a1b1c366808315e20ca419a8155144a1b2451386cb049a05ec2fc424d8d8e1b340418af106524cb419a815501a24cba0e0c1c11bb10206194932d066a1b1c366808315e205541a781c119d21424199808083830ca499683350d8e1b340418af102aa1b2464786cb191a17742ef9318810302a4536832901062bc40a98a25144e02046594083a65a1b2436386cd191e1b2c6468509066a0ccc19783290642070436c80a9257a29b454f8083152600bc64d80ef001233045c2834f19d2177c5fd92c10b322f1467340838d8e1b2c3668c8d06660c84194832f0db24af454f827d0932142419a932d015229b43648c8f0582138c041838d0bbe2fec3888c4b001631bc05b824c871b020c284932d071a0f0c2b786c70d961b34646833306420ca419786d9257a2a7c13e8499066a02a453686c9191e1af46599317001214c49958b8481071424996838d07820f0c2b786c70d961b34646833306420ca419781c10db24af454f827d09320cd40548a6d0d92323c16084e303061af428285d324d61a5440d86d70f7e201c31785ff08fe31fc232846b19c632ac04185008db30e340e086c90d8e1b3464782c109c64cb451386cb191a1af42848505000e1b6463b8b61153e126413e8c110ba61b7460783c3078215bc221869510361b5c403862f0bfe11fc63f846508da0d8c6fb46dd83061b2436386cd191e138c16087110dba050c9968333065200cc5e081e7265a0e5c5eb4c118d921b1c3668c8f09c60b04003871116c22a7c3658c8d093209f463780b701862fec1978329048d1b7636386cd000e2d8454f86c9191e138c16087110d96323424c827d18de030c5fd80b7065e0ca460887170dba208c36386cd0d92323c27182c1265a1af434a8cd7265a0e34284856f07864ccc5494c859ada0e7c6654c6f8306353a5b0c711071a1b2436386cd191e0b042718183265a1af42848505066a0ccc1978329020631bc05b81410e2e1b7441186950ade4c9a36cc38d0d921b1c3668c8f0582138c3658c8d0d7a141419a832f064217742488d6f021205e45b0810f190a) (q (ReplayFast.packedGroup 6 0x8fc2fd535d8042051c92e812d01aa036414e829f03124d729cec1d91e112e2628983d117114dee292836107924dea9cac54726cf0ffc2e04d1d8166419a2f3c29524b90956977812c84a31bc43a54239816641a20fbc1f70bce4d9c9ce86530a5a07d49ca80b50f9a144c3e787e510021e5c3a487d707060e040e281c90952073c0ec81d7052a08e4362859f0c2a0954128829b0eb24d2c0578d55199a497468e539588ca14b49ca851283ef4d9c32985e7273a0e640fb839908ca411a9cec1d526ce14b49ce5367a1da179c0ea85250a261f3c3cb87490fae07149cd839922894d86374877a8bcf194c9b093a10bce4d9c9d293a8a75708840ff53a983ea14b43e6851324561e5c1c083cf274f4e4482453a5868207da9b3c5e726cd169e2d787cd0a261f3c3f287970e921f5c2d38383039215e435384a9052a1a0c33e475d8daa07122f3d3970a5a0d0432985130f2e07dc95a42398af2169c34186a70cf907de0fa852d0f9e1d240e281d7039e072428987a5016a1f2c3e487cd0fca48ac1ce85750aee16a40fb85a706fa1afc20e80af0e66068414d826d0c0e1d843ae87590f564ae49a5823909fa179c21d53a388020f7a9d0c52d03aa4e763e7874924e94e660d48194a7030ff41a65361a6c243b20fbc52503ee1abc2d3537ba6f6144a9b0d39926c2075429287cf0e9207143eb85130f2e4e6c292839727024e729cfc3cf06b94e7628987a50f9a1dfc20e837d06ba451a9b0c52503aa1f3c3a481c50fae144c3cb936127370e042d1857ca6c3102c2ff839706c64d841a8539988c2451c9cbc45b06c54e563cb90470732105c1c1539383e64e4612b81a0a71f02cc828538d8a5a06829c5c723062d4e26967882ca70f07cc0d0538584aa09443b75383815e3bb29c0c42906a14dfe96e849b0a194df624e864ca6f71e5c9585279a4f20712924d24907014de60f18936a6ef1f3c0f993758e920712209c34b08260e0a9b9c1f303894dc631485e8a4a30f449288380a6db0a749b6536f880a029a9b6c29f066d4dae25280d6a6d30b546254807900e4c4c348536788c2119482452b5a56a0d829b2c1a303294d8e16986a4a6c3126c23f535f87920d829aec289066d4d6e3bb87d70afd4d6601093578672001298bc6290f9a200430945b18b62073c2be530f8f8a20c2979c6830b5a15e295ac3c907014ac61c09295872e0d3292ec021028e04c26cec39f0701366e1e8835c9aa3051c06c4cab8fe61f0264dc44f06a10c360c1830c944f125c513472583021c9262ac183256130ee17092f297370fe464d4b738a4e366a40ec6c11735206e0c28b728db3060c36c48158d824c5a409c6c324b9202e14092e89007124c40d47fd89ba3542235c18308d51fee36092948feb00a498747e9892632aa1b9c3f106e50ea626c83a88fbf1b0461d47c78d8631523ddc6c51b391ede14392b48ee30a0412e46338d8618ca318c6c30c61050e0c181428283060c0a0413d830604f209fc183027d05160c181448d631afc3584085830e0212043c187010d18be361862e811b061c0464089830e02222d9c6c50b6503d60c280f481e3061407840f3830a03ca348c6c10d211a5636086948d1f1b0434746938d821a4a38cc7710e311e363e387b68ec71f1c3c647238f8e1c8a374c7630dd11b9e3dd86e68dc31eec370479f8fea1e7a3d8c80b0f611ea640587a88f13202c3c4475790161d5a3dac81d0f691e6e40e879a8eb720743ad47d98fd21ff23ebc8030fbd1b9640186e48fa720543ec47c990261fea3e1c8130fad144e3e985128a031f2428047c18f8614023dfc7c10a011ef63df85008edb1ef428043178eda0c5a3b5c76b062d4d56354855b0a4a16aa9a9c339247905b60c0816c82df06040b7416b830205aa045c187011505c60c08170a67f156c99f4b7d8ad62df2648c3f719214d4629781a098c71b2463148298d9220a2647c18f191d2d6e0c68b5a96c30cf45b04bc585762f12388c1870e214c6e362931aa5ff062c97f534f850e2b1a639cb4d18e502a60c780a88147063c05140a1831e0282053c18f014d05460c58150814b063c052414f8316053a0a9c18b02a50e4619e839082fb06240be4179831205e22e1c6cd0b85170636685c08b7f1b342df45bd8d9a16f2211c33f0845108619f8420a5a715941c1436386760d8a1b0c33b06c1109619f8424872b0cf41ca4107831a041a080c18d0201040e0c68102871f0cf41c74393867a0e4a352c6c90d49194636586508d771b1c35d464f8d96193a326c6cb0c99192e365864a8c931b2c32452718a5249c20bbc18902ed1ae636386b88d6f1b1c35b46b58d8e1ad2351c6c90d451a8636486a08d3f1b2434f4c77831e31da1a6c339069930460c68c10a5970b44965473d90161cf23b7c3170a024b4c3b74765862e0a6c3ac8764a69b02cc822534b8eca0c5a9a4c3170ee21dba9a3c01f011e01429a2c08f00314d0e2b085630aaa468a9a0c08f00e94cfe2af8553236148be91791f90ba2478a917c5cf0b9a47923f3c513245e1f9a89ecf9b03ea3e42102c1fb03f244f2100c201063a081201ec509077e343c68a8d0b073200f299ec55d07014cee3bf87289a7f0e646f147278e4e06523e5c7cb0a2531c66e880b31a7d1b4e369838509524cec213c33f084d310e36586c7010231c429b8c42a543) (ReplayFast.packedGroup 6 0x5a661e816899fb171c9884bcd883e11425b6c1fb03392bb62e5842d0839098692282608b0f243c48b85a111e105a636386c902d2159c33d867919fa13240948bcd15da00842c3833b0d9a142498485910b26012403a83e316da2514689c95f0b3e255267ec6c70d9205a42b3928a82d305a46ef4cbba47e346a639c7490f2a0724638cb4d0709304e92284c697d70cec284833328112f9e98987bc97cb4c6c38b871097c3151c6db4bd78ee60d220b4c16917c92f3e920874a82d317fc197832104c217fc3548168979b2f945f385cd17ae147c2c3833b17c2146c3548daf179a2d340fa8bce97cf161c19d8be10a36159c6ef4be59bb6161c9228c7097af4a1c6e94bcf8ace1544199832f06520c846d48da1179e364a5e8cbe50d9a1b2c3638c12979f144c3cb87d50daa1b343648bef070a0e5c6a793bb0b312f3636586c717d6020429b8bd097230e1c263481d8cae20725b6c333065e0ca4190929916da364a5c5cdbb03f2345a2c3d2870b0d2db60fc81f519f92cfe36686c71715161e5c8833917c2146c59f8c3d1b6a14241ef83290642159c5eb8587179a2ecc0e182a316d92f3661e8b3f0ace38446da855f1c12147428483df0d9a1b245e78bcd17ca14dc0408d7f17cd2f5e5eb8b91187f0ef41a64be18d9a1b2428b8c3f17c12cfe61e850907be2cfc5e74be18d9a1b2419983290a2e34da59fc55d187a14241ef8d85079e2cfc5e68db717c2344c7114b3f98e62cfc6db4c738a1230f41ef8c731b0a0f3c2ae941117220dbc62185a11b1e32ec6f4c6550cae496265dc6cd06660ca46df8cbb03f2346c9218ceb03c236440e98bae9b1f1b344f68d8d86724aca6c2d4110a1230f41ef8df91b0a363c5e64d859b66157436686c9169a2f9429b808117ce344c7018d7f8caa19649184d138d9a1b242b385910b260e5c0e5941303892f965a686cd0d961b1c5f2859f17d52e462848c3d07be2f3c5c88d0d9c1237d41b48de49723504436686c917220e5c68683cf1a2637a46c28e230ace1642689c509187a0f7c5e78999179a35fc6894d0d8a1230f41ef8bcf133237e46f18d8d179a0e6c1e98ce124863432a08c5270a3a37e25c8c509187a0f7c5e793190abe266436486c7172237cc2b394112486344ca0981c9052a19eaa09c6c90d8e1d2c3cb92d3095219e2689c5050a1230f41ef8bcf263207e46c68d0906d2344aa08c509187a1b3436483c10b2137ce7018df306d2388a5c8c509187a0f7c5e7931913321b345c88d851b1a2f841e98d0d24860f045498bd58b3e2f526c6c509187a0f7c5e79319133207e46bf8d0c9b0b142461e83df179e4c644cc83cf06d22f840fc8d131aff490c5764b91979e4c642af8de31bd20f3c5e68c43070231cc3ca86550f9d2bb636686c90a120ccc1948aec97172ecc5c58b9099cb0ccc1978329064236346bf83691b093386199832f06520c846728ce106d2336a5d9cb4d0d9a1b1c5d785a11765503e2b48023076a0e4261ec5690d9a1b2419983290b2616441da81e0979f1b343638c3d169a2f3c2cf8bd08e4f074c393540d86d24cd2a05d31f06b14cd699a8358a8134c240525407829e054c16680d6a80b0b1c0a954039696043456e537b8fae1f3a685c3d303f24dea684cd091a1614329bdc7cf0e921e54626937aa8030a0c12f53ff844202a29fec0b521414fee1e78380a7f302d47d253f79e0602d479a53f5a6261d9a9bdd37b03894fce17982a0a7e3116c9f7c429084517ae21485eaa7db130c21353eb85860a829dfc399277d4fa619f9308a7cf0cfc98253e589861a029f1c2cb043a0cda9f0d3cd0cf54f7e20185c4a7bb10b480053db8946040a9ecc2290b814ac63e7879525611cde40287368f671ecc25d53bb8396071a9d7c3d10701179e25485e6a74f11841ad539b87fe0d8295ad35307c5446e1178078a1e302bc7fc504783b200d23aec75d0f3107de87885250a261cbc3e78795256a07dc9cd904707024b4c1e784a92776446a823d0f1208d4dee1c085750b5143c629287cd24561f3c62687950e924ad40fb939b0ade17fc9bd81c50392076414a90f107024b4c1e783d309523df478693530a2e4eba878c5250aea16a41e793a721e14dee29285130f061f3c3ca92b503ee4e6c0fa93d921e14ad629287cf0f2a4ad49bd90478a4a1f34915939b073243bc0fa9047271b095c9c653d58daa1fb20fbd39b03ee443a9cdd3d50a4a1f3c3ca81d50fae1d240e2939b073207d48a253d5a7aa4dec29287cf0f2a144c3c181d50e9207140fa914727b30f3c1c284a9084e116c9cf53d783464d129eac5250f9e1e540ea87d70e9207149cd839903ea07dc8ad85250f9e07543a481c503ea144c3c181f727aa14948b483cf264e41529eac5250f9e1e540ea87d70e9207149cd83970dad4f4e9af8384a7a3108c239850ca79f1a0433c82c90d494f3616786a4a7970a1432653c3a786013a958c3d12561099e1cb835084c7099c18d8262a7770e649dd53c98a264f1e39793baa78b12a41cb92d2a7870b440f153c18f9e144c3ca872f277f0e0c9dec4a927771094214834aa773110c96e472589d61c929dbc4c308494ed63cb92b4a767095c7b053a988b64ea29d8c28f0c994ebe340867f084a110c35283190d754eb62218422a75312a421344138f9e144c3ca872f08254e96048804ca743)))) (q (q (ReplayFast.packedGroup 6 0xf7c2a885310d9a14141b693191b6a36ec1e7926b08f631a21b6c36d06d214dc04086010c0a18ac28483df0d9215ec25486c70cfa0a5429a84950a6214143ea87cd0f96144c36a877f0fba1e5c2d88c870d5e366c0e381c9069a07640f689991a12490c67046af869a34322d8c08109d205a435e839727f6382c64b85790b6215f435784d5057e1dba344c50907be14dc040857b09d214d424a85330d9a1b2435e8c991c1e3804937836d250631b41cb84d5191a1f1417588310d6115ee29b80810a6a05a4284857b0c0229ac3448e0f1b7a38041b4836f1be232dc19c9283072e0f0c1ef926f191a07b40fc92431a311a2653585310a6e14f42bd8b5d0d8e1b2c30f86210a6a0204300868906422dc43b88b7696e305a436686cb0d920ccc194841f25ba17d498c81e319ca07545df85d51bb12d7636386cb0c3e29ac99c4a9d989604aa535cdc91b5e15ec29b8535010218043448533145638c454e8a6a95df1b34199832f0376243a54ec51106c20f241c287990daa1b243638a9d0cfa0a540e48ae383ea369a54ec50506c62a6e20f847e94d7020430081690d9a1b2c364850925ba17d41df925f1c5617546304a2b8d8e1b2c310832f06420972344c51102d21b2c3638e270c42187c63c85e588b605a470585090a0a37f41b4836f190e37ac658839707864b749288d15011e005c608844508f915ee0b4857b1c1614d40b48db90aca1794289879727a5179629a81691bfa36e4643856519d115ee29b80810a6a125429886cd0d921af4284850506660cbc19483210d161a243e887cb0a261e8c3ee87970af215ec1cb83f1069a309c51581cf03b217941cc839d19b60e141e484f30a0230141b089991bc6001c940808d1a12023c53545e58a620e5c1a686cd0d92320c6868de5068631d41b1845b083e179470246898d1614d429e8689072e15dc1a68a2b15361f5493f81951b112a6e3ea85130daa1e5c63881c4945736d41cc8db08d17155c2ac8db48d1314d493085350a6e05a42848689077e4b7469484290d961b1c2e986290bbe383c30f845b0d16381493b841c8d171b341978329083e11141238bf88d1314d429b85310d9a1b2c3648c5b0fa20d343d18d0d1bca0d8c22d85e51c0a491420f85f516e2383a2f2c6cb0d921074576842916b914ce36586c90ca614cc04085e50aaa28ac32c86570caa1a24345868515362a7429a8ae315de49845aec5f51c192bbe366850902d20efc3e5924718b6020436586c7085230d430f8c590c0a0d2c6f84ae3a5ba2bbc57187d10f4610a41a0926b089e2d7422d841d24c238125aec0810d9a1b2c3638c7b0c0a187c6b780af1a612bbe32984c724d62b8e9308e0c953b02040b486cd0d9614246408c3318be131c266812702520f0c1df810915de2d7401592dd05da13dc0a18445186a1c3c9868c7d0dc62a7406f816c953728ac29980810cb2194c36686cb153630dc6194a9b945614cc04086570ca60ca41908a9b021213341538e24953714cc1cb8a2b0bca0d3429a86850aaa020436586c9153613cc5c6839915c6319c7064b8d810237a46f24ae38bca14cc5158577010214d432a8555073232246c44a9b8bca0e5c515834d171a309c24a83f10d121af43de8a9b25462b8a613cc950732325a5c6cb8d1ad92b8e32985330bca020451586570d121a2c61386850a621b2c3648ae30732343470685f5186a0d8a571c0810d9a1b2c36486c71bca37bc1cf85f5028630d430f8ae30c0a497a613c3970d9a2b9c1a6814307420e7c6f24a9b8bca28ac34484950d7a0fc43e283970d0a14cc04086570cb2194c36685051536309c263834d24be181423f8c7a984f28ac29980810cae1b3419f8c270246049c50a8004984f0e5c2f28a2b0d0a14cc04086570cb2194c36686cb0d9238941a6925f0c0a30a461a85f5184e0d0c6f74a9b901e194c0b486cd0bfe18bc13e82771536131c093833f13564b5a54dc6cd065e0ca454d8bf91827032c121438983060af4019838894571b2436685331446288461c45e58a66194c0b486cd0d9217945108a2325ad17960b48e0b0a6602043298657145617946dc4a2b82d21b3436585210a3e14d46fe8e27182632022f2c6550cae19642b08c730f9d14ce2f285330a6e28ac2d78c42990f05a41b4834d1bd5310e0b485610ca614242b68c8719c60f7c6f48c42990f158436586c706764d7c6f48a2d0a3531e69228e14945714dc36586c9145628a461cc65302d24b5a5c0c7c90f95179629b86530a6205a436586c90a120ca419085e51a1a37941df8363170231941a18c79186a321c6a782a318712e060b48e0b0d9615cc2b88c07175117960b48e0b1b522e040b48e0b0aaa14dc29987d10fb24b7421485e51a533834935844f1a5238125c0c5d10b922e026d4c6851c1a49ac70292dd089e34a60578d288e431b6c3904d8f835606726c2c237032d35fe0e993029893007c96c4c35883e131a3aec5650eb92e0e2ae92608ebb1d741c04b819c0a49ac7064b718c5238320e0cb71038105a669b8168838307046a78b8296e31b3436586c91702353c32b8c35187214e45b84b818d9238946248539170219645b74c498d961b2464386591859099e263841f04cd311e36486c71836312432c8c469a6f0ccc19081fe96fb0ca4190933316fa0a8268bc55f038930f628e85251c41) (q (ReplayFast.packedGroup 6 0x2d345ea4a5f8a120f8c2d38a5f02b2296c5824a5f8a120f8c0b48d11253e00f252dc6c902b200ec2b98b4e8dbf0ccc19082030a120f8c2d38dc919ea35641e981f917be2cfa2bdc1650a660cec2bd80050d921b1c28b86788af714cc19d80050d921b1c19483210a2e19ec09382a082cb059436f832902a607046bb862d0b4e1b2452d8a5f0af6007c0208d1b02b22c3c2ba8b4a94bf296c36f832902a607046bb862d0b4e15c42b98167003e010468d81591605296e36f832902a607046bb862d0b4e1b343648a5b003e010468d815916be2d242bb8b0c94b7059c2bd46df8c5a1b7c0b38a3f8b4e07046e481690a120ccc1948021004a36fc0f383c3014a2e946758d1b0e2b07645818a5f00b601643ae46df8b4e07046e481690d92142419983290af600846df81e707862e9467581d9175518b6190817902fa0094299833b0c5a001436486c70d7b145c33c81290cf518b6316832102f205f4012857b8b4e0704299833b0d9200140b28d910af624d2357c08f002d18b6190817d02f200940b3450582d214241e19353077d059e2d3853306761b3436586c7065e0c84002816504ba18845b5891d0ae6263a0b2c169180d0206190816702ca05e40b485090b4e0db41e180810dbe15cc299833b0d8e0ccc19493792611059e28481690b4e0db41df83c30056020436f8573038214cc19d86c70a0a0cbc08180b725ba033406781670582138c0a2838d10461a442ef8b9912f24c920b3c8bb264a2b220b2c1690a12169c1b683c30056020436f857303821b1c35e926d0d5e296c5428a77151a060416084e30286012438a838d254628fc36d882304360fec388869102ca059c18b862d0f79296e0b485090b4e0db41e183bf01021b7c2b986c701b60d040158b110092296c5368b448fdf050c38886d78db61c52357c50902d2169c1b683bf06820f0c01580810dbe15cc363804b008e2a345308a6d1745070694381c086db1abc54942678d9a1b241338ba7177215c45db426783961b3436492350fdd09862d7932e8383374c13084a90ca60ccc197832906420a8c0dd81c084c3374c6e485610ca614cc366836d099a131c9228bb1175e1b5c2e687cf0f2a0e141e4826716ba4fa469b826116d6302449d426786da194c2998dc90ac2374c263924517622ebc36b85cd0f9e1e541c283c904ce0d7a36bc3970a6605a471386d724bd2ec629992451b9215846b29261175f148c28f8da686db374c329836d186e311a5d4c29903911b761cc875c8a6714241ef928717521b740b485331c3a36dc6e486cd0d920ccc19481e317622ebc2b88bb30eb92ea62998ca48dbb14cc36e8db695e311b412b8af0971b14a40ce4b8b8a5e06725c3c52b264d2dde2e6851295d730bc0868aea96e72b5462f47ef8d9a1b243f74b718fba1e425b4c1d90eb92d76199832f06520c845ae839f19b60e645aec1691bd60e6c6734aef8c4211fa315c50906660c841f1862a95c71e5c39646ff8dfe0dda56ac6cb0d9231942b98ba894d70e6c5f74a69a59e1efa3f3d3550b9a1f9a4ccc021028e014a36ec1690dba3872400c52106b11f4e29487ce8ee31f5c2be46af810215c436f468ba4e649c2344c02909820e4a128c15903920944032462b84062cfa314c5750ae6307a309c00b263917961cb855707021e443ee86130b5e17942be46138a120ccc190820307c61b34365861317be07e45f046138a1205a4199832104060f8c19481e3167d179628483e306660c841018ad517bd17560b4850906660ca40f383c319ae2f7c53481f9199d16c62ab8d0a8a6714cc2d3453f998e02ac660453386da3724366850907be16bc6fb8c4086db14cc199832106da14241ef81ff17a114ce2998ddf0b6237441b685a70a7e28ac6ed453f8a3a154c2e7853e8b63169c2989245187a1a2c2d3836d0b62175429fc333065e0ca419085af26be1f3c3e68c4d0fa620041b18c6b0a7e116c309819b1b4207dc6c945d58b4e49146de85b10f9e31349af8ae318d516c69228ddb0b6214c491145b1a48a0cbc1908b870c1a09945b445a782d23752130c32f064209822bdc1d51b7d0db629885370a7a2bbc1b683610af61b2419d851b095205a4363850906520c8400283e3004a15b4150867c8a6b0ca400f802502a50db636586c70a0a0db430f853524ce11f229ac6c706da1b2c30f850508fa14d436586c706da16c4310861f0d9215ec25486790aa217942ea85a70849175628485b10d8e1b242bd84a906da19e41ef86cb0c3e116c2a8853702d238346ff836906de0f3c6f78cb316e60d340f68b8b24860f0a2d3c6c70b621424364857b095219e41ef85510a6a14dc3158db31bea351c34485a70c520d3469f45a78d9a1b241be8b4d18c217542d346898a1205a41df84450156349a315c5090b621b1c364857b095219e41ef85510a6a14dc29881690d9a0ccc190862b1b6a1abc1e1923f1a1e080c95081f917b518ae0b486cd0d920ccc194862b0d120df4636857703c62eba344c6cd079e3142315c397079e18a636686c918da17545f745b186da14c429b853d15de14d429981690d961b1c2848e291c2237cc701868b06720d341cb83c30a36187c22d925119750db6299853106da37cc71892dd0c5238b4935844f1c3602bc699436d8d9215ec25486c70cf2370c29b80810a2a1a2430286290a12) (ReplayFast.packedGroup 6 0x174c2f885ef184a2bac26e849316153216638850b06621b14641c5c1185532066388c8318f632040c68a9503162b440c78a6502fe0c5c63a8c1a9907062459d818b05da0b940bd8c7917f931ee0c58c7115a2062459d832705720b045f88c7b15d531d638586fd092e31d2640c18f14ca085c10d8b6f18da30aa63ec6170d7531ee2f786a48d5b06240c5810d18f205ec0c78a5507f60acc283817f189e4f2c5418b590cfa174c717869110461ab43e24c79863e186435d4c7580160fe407a8137011931c60888c7098e7002410b8bbf01e919ae335851a98e306240c58ab9822e2ae2130c31f0ca61ae41304b578e2204dc0784ae995d204345ab4a83821a138c5ac4a758312062c0c68a83021a29d2636c50b066215142e242618312062c130817a98d71b6c3b54261864e194c3518b3d04c2062459d818b02162b42634d28f26a1319e06e826f271605c259ec1890316199432c826684c306240c5865704c22cf2632cba70555318e6318ff7085e448a631c42d08623fb2630c1d30329317e6e580b31a752abe0c18181155d316e62d8cad0356327a62dc1a9035e368a62cc1f90abe16a2628c12102a5311e24484ed0a01310e00d80a698830a2c2f88650987b089c0544c3989461142224c449055530de1658242986b0b4c10e81e09867159c3404c2f87260ff41ca4c298ace1a5c33f4c2787fe170a60fc42901b130760f289249813157c2894c078ad64f3a5fcc3fd084e28ac2124beb83fe01d25f0c1db03292f7e3a6819497b706a45674bd58c6a17da5e9c6850b922f469bd857e97874b4c2b292a88e1f05040b686e30e1d2efe3839330977b13dc176816e97730b043484bb782861b5c0444b4b8c6a1532578c401169507a61b58af083cb079419281e8976715749fd4bb187fe0f7a5d7c3f509b21efa5d5c27d0c5d2e9e24d8362974b0bec30e86ba97470b3c6314b9da736170a5ccc5c3171f101c00c4b7d8d2e19ea5a6cb4d16e70f4c1ea91c296d70c040ba4b5f880202a25aec5df20e52d367d083cf1f452d2e110807101492d2633a86b6968b0bfc35d4b3f84461712588c5af0af92c2e5f3869095ff0e6c924834a95b7009c2b483910b260eb42e14ad5a38e0dac8dc4ad387fa0f8a564c36b068d2b1625f842695370f4c1c24a9385f205f2546c2f302f92a1611282c5055129de21b834894db0a8c0954a618b26297e16786a08fb70ffc11185c28a8314841b4854106b21e0c3ed4a5b8806170a51fc44525b928ae24d82aa8fcf12fc1c947b787320e0238ac2f3025205e236fc2d102a11b3630d93ca8d97127432746c989362a6a363c0c3091a03c2316c2db04d61d9a315c4e3006615dc0a183dd0d2518a6017813e8c070bec30e86b68c0315640e245e585a6163c35145a7845e02a22bdc4a5020505360a680d28a7f12943284535897e1092299c053009e089c053450d81b2035414481048a1341b42169066807700ec9f1450580764d721d9c03b26fd095601d825486db00ec9e8433780764db2199c03b25dd0cbe01d87b6865300ec97542ab80761432154c03b066d092e14c8fe084930aa418c82aa82d3092c1918248807700ec0b4856b16f90c861cb83c90721099e5758b5884c3043c56941c18a4a1f9a0b4c169038237520f5c5ab03cf31343e941c19456377c36686cb1bb609842a38dd2807b0ecc1a6403b807a070401d8d5282cf2454487857311dd00ee01e85a71b9214fc0b3803b03ce14141338cee807700f42d38dc906660c841cf8399198e350c00f92870af633bc1018d4d07a616bc01d41e7807a059c69c8dc90a120ccc19081e7003e33bc1f1820307a607e45e941e78b4e0db4190853f02ce07ac0bc81690d9a1b2c199832903ce054c29a8b7283d700f469c85a70a6637240b4850906660ca41908021004a0f0c66381e702fa2fac677839f0e2900f60b3803d0bca1b2c3648333065205a42d381eb0d9a322c2ba8bc303ce007c19745e58b4e07ac01e8533067605a436686cb06660ca42b88577143e2ef40f3851b247e0cba2eac4f705da4bc2197c03d0a120ccc19083e3065d099e1e985e483d700f40f5850902d2099c1df853f0a660d842bdc509256914fe0008166865f080c5e84267807a169c0b486cd0d960ccc1948c5f03c62b520f5c5a702d21b34365850906660ca41e181eb16e500f601e81678a660cec36586c90d8e0cbc1908167000a09744ca862116d50206261812c807b0204316803d1ac2099c29a802506660ca40b481e70b4e142419083e3040614fc65f862b03b2340229fc5a71b920f4c2ea453586660ca40b481e70a120f0c2d38dc90d921b1c92b867d0952132429f857b16ba14d41a8457b8d9a1b242bd86010c523072300c6cd0d92500c2b98b49021a2b6a2bdcb9d158a0434581453f8a6649142d38dc91aea3214301860124c514d62d38dc9073e2d74222853e84cf28fc0e08ceb02d237245d284cd1aee14241e185a706660ca419081e71b7e0a9c13381d902ca046c5ce4165954e2c2c08a8afe8083107c264403d8c5a02042d3853302d214241998329064205942bd853514be4bfc0928041007e13241f182030dbe0d7c20f8351167e298452d803c94c32d345c78a6094bf14d431680811b92169c36486c706660ca4190867d024605440a98041007e099c10186df096a297c1be8a618d9a))) (q (ReplayFast.packedGroup 6 0x2f7e5ef8bb89aef08dc8f74d7584562b426b0c42f1ac135be217842d205d1e363c688229adb384c41247f983621d0c3fc4d65a282076c78b4d61885a40326acc559038d09461ea81f904a1354e262839495930dac5644d4f8d06333a6a6c07f0031351e35385aa9a87023c00a4d3f811e013269dc5cb23d134e615988029593502c5644d3786d23a4a699d111035a43b2698c1ab1b0934a61b58358959f0dc40d78ace998f331c2be4d278ba23eba53bc36b14ed346e93f8d8495d32ba400c4d0d9a1a00523b8c7710eed34661b59336950716a45418bb89a2b08841544d1185fa05e2687c42f06d20d2498f846306b5343600c80fe9a17126c2294d09828e0352680c02319660aac1eb839099fb0ff41df4cf5845208bc0284cef809a4dbc0294ceb8596078a674c245059a0352673c28919c533960588e4899c7127c0824ce18316063c0264cdb8936116266bc2c30489333e0cc857f198f1f5c3954cc1877632fe04e80509977157c3ea4cb98a06120265bc127195932d617782a899670ebc1554cb18d7619ea656c2c702a132ae0be8a6c994b1ae43104bed985e0aaa58fc50308b12a3e5f68b1f01be2a3a548cca5164e03745484ca581d2038453f4c9f809e0b440284c99879e3eea64bc2fd02f932562a98512992708840534c8399063eaa645c3fd06c1080e110820299133d84643c0b11ee1321617f86b8866b0cd440841df83be07741544c83846e3d6a640c0af1eb531ee24f801a98f307d45dc4c758aba3e8a639c299245131c66388c251ec931c60598fa498db189c2f4473783561cda07bc0f700352eae2b283848e6f14b412b819f0e6e2eaa633c3691681311e240842297f3130c92e47e7897e1f9c5fc8394988312842114c3b8aae4efa207c5130e5e103c1a44c338aae30b61cc8c44985718ec30f4c2581663d8260dc4cb003930160c28c6684cf124c1334ac18d8a2b02085c185021509360c3824c82b706140ad4261830e09822eac1810ba90e26270838884ab008412a4a27830a289a5fec4e918751dae16d876a97e30fb46234baf830e2eba316c2af0c592f4e2e3937083ef155c0fb4b9b892e2e6a40dc6c310351b6616086d890270614409412f858a04ba314c4e10c511b1e13a86c68c570afc31547b78aae1eda5dcc5231b1d2eae28f8cfc973f14ac9d34b6f8a4e4e7a235c6c108d5044e24c811296db138c5dc41bf889e4b720dec1bf065606f25acc49917552d5614181028fcf15ac3f34b5383b218025a4c52916d92d1e2b28380968314bc1ad47f5867e1fd23efc4e30fbd04e617a8138967b0be40bc4b3b89423102597c3010d6d2ca6180817c8a7f0a4429f46cd893a1b322d3c4070b4d15ee148857a96370bd45a44ae9851a040a568c40101492ae61ea81fb1b292ab618e832b04b90e9e26c83a68c2b173430a4a83989a1cd253ac21d03f91dae157826b0ed5299e7d983cf1f711da610f86ad85ee07f233ec32b064a090a2c1c3ab069904e633a86b8825f19dc151411384fa18c200ec12f003a047400e812f022604e2133c0c502f703d421d87a70e0904e609781390039059638380f2827306240c581191559042e24c827d0ed100760c5801d15a204bc0c48ab8803b04bc085810d02ca04e400e818905ba2c6c198831f03fd04e60c78189025e042c0868a550272062c36286c114ce2d642c4858b168e01540178c9282cb063c0c4812f0216043452a821b14ce04e40c5821302ca160c47188e50a3500760c4812f0216043453a801d092e2d0200ec189025e042c0868a75027215bc0c58b3b04de09f413a8b2f15d22ca463c817b16aa099c541867d167a1f7c4118819104e2dbc2778b530c3600743568a6696df063c0c4812f0216043452a817f0f8a0fec3588a670bfe00725aac139064e17bc61986a09677063c0c4812f0216043452a82b314ea05fc18b8c751681042e097818902162cea126c21b07f60932573c4d50d1d2b061fd8cab2635299e0c4818b15ce04345aa401d8312062c097831f0d6e05ec283832d0c9e29d40c7818d0a8a00745608b6f0012003c5334ac18312062c560810d15f12dbe65c86a919692ba60978ae91859099e09781890316099a574c18903162ba25abc1d319111f4e2af81f526ea1f4a585c479084d2bae3038d94952b4f542d54a6587ba050a30ac5250d521852403c56900460ed41c9412f8312062c0978d5c8cd7110c21241398312062c09781391ab9140636b808c84c309e463941638c6a151a0b0c4b324c1057e2aa8bd282bb0f4c0fc875c82b709f424c92fa8273056c08e813882b704e40c4818b02b6044c556415b823204e6638850b066204e4641413b900e18ca09cc18d18e22a541308c2d093209f4642818b15a2063c5328189167605fc193833102b62bac351813b02720af40f18b9e8277269c4d481891676062c176866b02f504e60ae83fb04361dbc18b813902761bf4385871102b203c20aec21b02b9056e10d849904fa0b040ad815d82c605840ae83170dfa1c2c5ab415b8582138c1fd821b093209f43b7850102be056c6028711026e206a130cc8518e2063454a818b15a2063c532818916760984283832d02fe0c9c63d8c8104f209bc13a8b6f17fa2fc46368c79185605ec1fd84f716161a943268aeb0bfe306c27184970ba92c2e0c68a9503162b440c48b3b02fe) (q (ReplayFast.packedGroup 6 0xc6412e48d983020d4459b88d511be0d0c46b88d90009237e46f88dd0009235646988d500092cd601f8181030a01a64358869000900fe01c8dab030a061c0c0801f007e330c51a806914fa070ca028a80962b2cd40e18b14998700e4141801f1673097418c8152966f33640e98d7c96332ce40e18b18962f2c5c0e18b36919707540ec8ccc847b207c95c823c807f00e400f8187030200fc52282d102a500fe01c801f012a00fc2cdc2d103c100fe01c8097004e007c0c2818114f600fc0a783c1019a4b7201fc1810072009c00f8b030b3602c401f459b999235a41cd834d1ac500fe6618d4907360d346a040399b56060470b803f0b3645c406688cb0072338c5808b071a4a0d4458183431a8202c46b14d25880a355419280a499c734940e98ce2919700fc70b859b002645c4065818111864abc45f8d2b11954abe0c0803f1c2e166c8b888c30026032c00288c9117a4a0e0c88d7aa2e3385c2cd803f1b56053c01c809b22e20a0c194818122ea070c8bcc8cf11a200128bac181118723044618004a2e3166c0a78e170072026c8ba828302fe060415482f722e145d62cd814f013600e40c0831903fa45c6463916f918a00122cdc187030245bc2cd8a4aa2df00fc0c38181148a36ac0e18a470ed2006201fc2d1214e054c01f90af830e060441d88390009385e0c28187030228d470b90a785a201140a94e17830e06040c28a351b5629ec2cd8a81038629f417b82029bdb0b1c1504c8f808a323a6aac04702a534be98a86329a570644692cd3501623552671ccc90162330a3e1c40726a91eae3d58de71a5610dc70b47ab8f5634942188dec8f5710b42178d2e8eab0b34121454385a20aa411285428b370b1c9574543844e00522a0c28319c5067e1418104833b06ac2918369250615041ac93370efa1e143bf84d924d21f0c94781970a86067c0ce82b704e212442f080c104761d543d584390b3610543e64cb585d205ba5c6c27f19691b860fa8b8c80231b843978011069203b421480d6a14b111c2118e1126321202548c15301a52a3e5488a8e8e9b06a40cb874d1715033e067810298cb31941f24f1da2e245641d08f1c9c4b38948bc90a7097245ba712ce25096e12cc8524e259c4a42ba8b0c38709991d7e3f9875e9ffb3ff48ad916108623fea7fed17527ba3ff28bac437085e45d29bac36109054dc60bc8074a6df177c40a534b855e4d2a9b6c4070b854d2e139934aa6bf032c0a8535d80de05da9aac22f01494ce62ca859105a61a82999c49b17d94cbe960854aa64f17d41678242a64b277c60e857313b54c669b585faa6230e6c1c1530d8a9a4c0e2a3822d03714bfe17c825e8cd312cc2b08668a5f730bc98052f18bee17d431182cd04fe034412152ef84924bae15182f30259322e24e86170556322c23d52d7828e04b2962c52106b54ad614081b8a5530a1c145854ca54325944b5835512dd4a660ed8920a27707ec89d528b92aa24642b9895a9bb710b46ed5287986205ba402c529100930161728c0484a3157c12852838a425032133c4dd04cd2b060c38ac0849b1b1412645d58d7e1752718c52d2725389e2ae8e309bfb0dec71347e7867a37f22b5c56b0fcd1b6636086d88107158c0414e2b8ab238aa5d4c5631751370e0148dc29aa700a46a95277850e06e2939c147025549be1448244a4db0194254829502ae04ca935c559199d499e16282a0a4c71a5c33c525f9c2a0d82472c15911c9329e19e8ca6a4af09fc7024fb39f6648fa926c697258949261b491ea96af157c5ab524586d2461a91fd22b205e2e2a6e1c56b1b85354e2b58d52a46b189c2a652298ad24622911c49b0c45481e31a838f02c615348cfc40322e546662a69173845a17028a1c5690a35450631a85f4a24715a42e050dfa1be481c2b2919ea1bf158c2b09198a1531a5c2c8508b863a1aea6a3cd470d0140be0d1854a9977149465d500d86021aea402c55f1009402600d8017045606ea30ac5250ab618527d9c5ad0b51380e34b8e0318513c5e34b85fc9c63157c8d14e2f8ab646a2716c55d0ab6486a715c5630aca486a714c4991025389e2ae855b21bd306e1cd81d317851ebe3d78470854b0c7c19382a51835389625a91729c47089c6754cc7998e0652710c5290a4a450a70ec5290a4a42b270dcdb30c3d353e1198d4e9c2b18d40b1854d045a4d9a402c7cd245607d49c846158fa2201430a4e118c6a17ea707c6350c3d383622985fa9c1746342e6918e9c133ebc2e48faa9c0b0bec12e4e038cf2380617a86ba9bff0a2c3654d018ad634026fec56b0a3537e68f185c723c137de7d685cd1f5d37d68aa85cd22a537ce2e690d29be3155c9264def8d7218926f5d28900c937a612b901c9bcb01341e348098c6220241bb4de387760aaa6efc1d503892a0e2a985291505376e21b90088f5b0e642ab93b48e331c643d64dd987b60aaa6ead3b50e59374e26288069ba30c740f14dc983e62ee26e1c4c5072507062ad81c09b7f17448e74dbd8a3a14a48544dbb8a3a14a48a64db98ee20d2a6dbc5cf03ed32361e98c8c9b6b023c0274bdf835607d45ef4db38c460bec35c4db1845e08b400c4daf85e605e26d4c3d1249e366a541c5af1505369e3cf87c08f3b0de43c4879c9b471ea421c4da18166422a687c5211a1d36460ec8d589b1f06ac6304d898356) (ReplayFast.packedGroup 6 0xc9c0f081e3031e062c027800100060084959825490e32f3c0e2486b8372152a433c1f31b110956266825490771da4198832703c2078c1de8dc08fe30f541ae47a7816a37323c6c0d5046610a460a478786d614bc99a4769864e0cc402181e08ec704b415047438abe071a39fcd3d0162357239ec1f31715095600e850703120c9c285831f04a9010e0218397064e0cc40f183b50b1a1cf2153c55d2495095612a82a68087142c1a0837b0782010c1cb818f03120cc418f81ff00ea072c19683310ec61cfc0dc87428ec735e40ae8cf88e87142c1bd83e306620c7c0ff832d064e1d0c6508d9319fe0f4c0fd81a916cd1d0e2b2815d193a33ec0fa927927311d060fa83cf0eb91cf60e5873d0e7f063c0c680168e7b32a46c3832d066206e46cf8bdb06e2152c703470188960aaa37fc28d16b51a56250936a89ff0e6c92544fd804e01f227dc49f0946108a067c4a3019d13e611580a888773e341e78f8a86ef0a64849431586360c6412143138512032c08141b38cde2cba0d8c26b0475064e1a6845282ab03345ad4123892a003429e86ff011501ae19e932880cf0df426987bd0f6a12f201cc03905f205540334039824600e40c181870302290444c8897032601aa0bfc35506ed01ae0c180390302061c5208123012e02540bf8abb036601ac2ff826280d706040c180390246061c5208897113201ac01c818303022aa403381871482004c5528aaf1b5613fc27e83150626001c21d880d0c622af427c878f0e8606c227cc37704c60d5430d8ab688771cfc0d841b38a62170a0bfc18303022aa40c3817f148106c60fa81b082ff225c44c85a300d701ac559412380ce00e46d584ff062a060c0c38181000e048c5498a41155e004c3e18aa5157614ec0bf8ab315a22bc41138aa9154e06cc39e87f10b6607e40ec8cbc83670c5418981b1036607cc0e98cbc82ff061c0c081831482167c55f82fb0b46080c55441239526019c01c8183030e06045208aaf0026027404d8aa5024614c429d85c31575048e0c180390302019c0c38a410026026c55781231b56001c21d86ad02fd10ee0c18181154a225c44c84ff09fa0c5418981b10e821d8c1bb835316660f9a091c361024505fe0fa8aa88247048c0c1818100722a4c55981810306226444b930907aa33c40588cec82472a4c01c8d45024602c46b341238306060444b88992611019e0c28039030606045378a930072060c0c2818114de061c519806710ca219c0024039824600e4092c2f904b9048e0bf812481d701a4075812300090cce51c8a37038628ea194c1b1047b1d0c408417f80720be40aac28304b9048e43781c310e503ae43881c310e901a643d887d000900e60c280eb0302048c01c802100d1048e0c0818501d621ac43480391b562ab42cd8a7b02aa0b1c1668a8114fe070c53e8123250629e2091c1230ed1055601c80eb03020614435886925ee36ac0758181030a2ab42cd8a7b030e28d40bf8a81038629f43c381258502006a091c125261503ae14187011b5600e40aa80eb028e0524184843b02fe0a0c3c380cd01f206041948b1509f22364202833281d705540658181030e29240918a59019a29442f1883b107200e40a48147016e08f497b80eb148a0c3e11281e0847b36ac27d8313061e061c0c08a430f1a29144658191047a1a523c6c28303c21c0618e825c8247061c0c081230e0229140aa80cd14a200e40a4814709fe13f40038a4d03c2079411482250ade163c52b8a431922293c29d87f706861d8c1bc470182460a0c07586ef85de0972075c18702aa03340c08a510196292441d8839007236ac0c2824f1496070c523880b1486064469a90af024a009452a8cf700c21bbc38080eb08b610342108d8a8247055406680390292051c1418dab02fe0604184843b0f0e1e3409184f916291e360bf80f91b56236420282aa89f30604091802925ba2cdc25d84f88f0f0bdc68a443b802603340658147016e13fc27e84fb062a0c4c0c08007166a00a401287c315ea2c045838afd161a14ec3c683790f0e1e3c3d38743087606c42ed87d28f1b0d041a18b03097710141e04155918e4da425d88c700720554608818118960c9416888c316122c3c5808025014a1f0c5688405161a1664582835f160615c41aa8dfa8613089c0f04155918e0a0c184815502050c2625d8013118e304401c8dab0302294c163830916462c9c59081c316262bc4592835f0f19294e4638c4a89f32c5c1a18b1886130604184928315f50c26163818106124a0c57b43099196042427d830f061213e434988d1903222fe3ac829a8f1b0d5466f81d31b0513e60c0865f1af6064445e88bf024a2be225dc8c718220a0c01c81870302294c62582c705aa0b3452593db0302061c5248a59107620e408484fb061e29442f1812514aa197c25d878d0d2104960928004897713ec27c865f081a12ea132c2ef04c9231e01c8021215e00e41418b391992052c6d5817f0302023c04d804706520aa417b8ccd11a2070c4634ccd830236ac58a8b17050633349ed8b18999b00840c0842906860d4468381f922dd332601091749673304414181870302012c0228a4f14a6040c2518a4d06a2108c52883431a82379c23183631bc12cd60c088c3215e00fe1688227008a078201cc03f00722cd404790ae966b2cd41418b389987))))) (q (q (q (ReplayFast.packedGroup 6 0x34ae0ea875c9a4b000412482f1149934862208422862b19f418a81fe9a2b126c9db81789a0f26241aa897c9a03087c0fe4cffa0ca413c00081cb03a6014477e4cfb8016259267cc3f509be022434993130ded33de2c6804903c933ce06480c710c933c60008517075e0e44200804e982b305448d4ced9452280c2f0897699c705a4144932699c300044d3810f22f1337e201854699b33f440598ff099a703e406a4ccd837a0a349814ccb9fce3fb47318ff306e206b447d4cc9996633247458e8d06d232f2664ccb3035a43bc1b88cbd939214e44e24cb3921e244c29b88fa9953005c448887f10da14f4749800d1069328600b8ceb03c6034c19182d3037221844e585f712ee24540068a40993b27c41aa89c8992b0b24151437786ee43da645cff503b23ba21bbc3772231318e631911d226210dc7f84bf5800207941628bf487bb0f740a04c65846e3bb2618c56f03b60e7c60e4c098972302260ac92901922272604c299134d2fd6027822703c52fb68c5823720092f6e6ed91910862401a5e7c0331e552eee6b09194975b00041a880531e823d6421b8eee971b124c13e85dd10292e2e1128b69858a07825b2c28d0002014c02782251673004c0dc4b379e72074c57c8c1c966b16340f24b278b2e072c3e94b25a02e08dc8f44b23892a1f1a590c0c701e91f1e13b87c70bbe34ba58cc2d30b162c5e11481e287e70fcc2d94b15a04235bc8144b139aee4062587c1f512b52c360e98f38961308740ff4b0783a63c7a582c9150ae6243a581c30102f12c0618086b895ff000469f4afd87ba2db257dc00105864bba57cd1bb0736475257bc35506e52bd679f82991e052b4656881d51e4a0e647944ad19e160e647874ab1933a278432c8a7b1562076c0ec910694f73ce453d9136957b15dc2354abb835604ea55bc31715670e340a04ab19e2a07547964aaf80b2227a554c8af068622a2553caa703b6074c85d4aa79e0e07547804aa5925200cc4e94a9993a603144414a97805a00bc4924a8b8ad60782543c01902092a164ad8a210b4627ca540c89b106e22d4006853b0032152c74e819f0336228a1f5c51707d607923dfc4e5081a121c6d187be87d7164411481e080cf139c1f5806694ff00040278e2300a529f653e81d323460e6c8c94a7da2420e6c8974a7b83a646c2537c2f327d529b65d3892906c6127424f847712660d84490886f04c629bc48e8a6d0036005c11581bb06360a1c0be8c7f123617ec46085e1018e03747ed4a799a12090a539c1bd11de21bc4998929123617ec06b85e1018e29047fb81af205529be1ed82a9174e4b74494834f093a127c23b8921126621bc131891d14da006c00b86af045601bc1e085c31182249449880dd068614dc83e4a6d837a23bc29e8a5d801e3aca52cc27b0a7218c252bc3e3100e4d9a52ac21b0115294e9c681592549294621e8a4fa7020aa2526c12d058e0a8a345c55b0a521a2a522c2d502a129067448eb7046e399a51ec34d07fa0db251ac4cd084d28ce19f92b294570ee41b649c79c564d0c7168557235126de3d38393008e0352461c52125012266297928d171521f64da89b70a3520ee2938c94803b00746454701803a1c023d3c01d26651da600e92fa8e7f00745f6465d803a28aa32ac01d1719167600e8c648a8700742a1456b803a378a28fc01d1bb1144600e8d008a1700742b54507803a32ca0efc01d03bd112600e844887670074542403b803a00ea1b6c01d07650cde00e836c865f007419b432d803a4c02155c01d065d0aa600e82aa84ab00741544247809230f20c7c51f188906362888afe831711e41b1401d848e21f400e89c71a41062623c93ec81b7154c713404389660e0a00ec01d146a1cfa00ec01d113234f200ec0db0a1600741e08dc10086007c0c6818b01aa10a40c7876925aa0e5c69e834b0eee02c43ca8cf31aae0f4c5a340db8316142c00e83c11b82063c3b492d5118500766e0801d01b620ec00e80db1b861e9a06dc0db031e062c12a805519a5036e69e825503120cb406d8506865b0e6c6e2418983120cb2283c18b031a29cc0c7818d151600b451e4189831e06240c58507156200b45274507831e06240c5803300622902196c18f0312062c5818aa7005e2912193c39b25a50c7e93d9372848f02ac69e401d864e0c7c1518dc11bba36b42b182470e7e0074254818b031a28d45198dc519a603541cd82a58852492a123cdc1054a375c1938507065a091c22c8d21086e293439f8a35146637141cd8cd2854b0a9469e818b031a02ac690844701a90e2e32d865517760e2c5d6457d8e961f845a981c70afe15f42ce865d181128d60c4818b005228d40964a4d831606345fa8ad901862a62525c0c3152d2926618816a8f4f1e9c6ae4a478aae367251dc1fb038128e60d481968e774d44297873a946f2d9452e800b150d28d626084c5054928ce0108043831e062c6708043009d20ee193831f097e0074150883b064e0c7c01482a0938f062c0c6844501a90ec61d8834c8cef19dc28d48758a3e4c5a152c2a50312062c193831f10ea0a8c014812a92830e7c0f98b6891b326ec4a085a3138d232e0fc81c0918f15940e248c39ad602c46a548998156348243ecdcd016634f243ac327063e0a8c263801c907706240c58327063e020453643318abe332a12ac83b0662) (ReplayFast.packedGroup 6 0x44ac78681d921f53f460ea81d31e912c8613a8b209f1f127c1544f8d87fa4b7a7acc0df01e516661cb8577068616641a88f409e5b3e3c0fc913e82c317440b0439f8aba076c1cf85af198d3c9605a90c69e2b10f41544bff879e07d49494b9f8a56173c5ff8b9e8343068491688c689f3100427c4f0b815a3faa6fdcdfb132d0a16142863f9cc23a52142c8791ad239da130c2610c7e0a3c1488285055210041ff801b0a96376e6c986478c72376c41a42858c7e0a3c148864700363772130c63f050a09846ab8d9284cf25ac13389729e0f0cac2e14e619cc239da780c219042224c2774c94513da16844fb4e658a2e00041ca8b4d13d503ae00080ea9cc3095c75c426184c2191c1544d419302066c4a24bcd9a8221e2142c261050a0aa231ec1ff00f10a1631f86471a65099e2d1893884c318f4148828f0036140c31f82670002145c145826112d60d844b28285080e10144b9854b07220d344b4853b1d7a3b04763834325420df44b68bcd12e10a16148828b051e006c130828512c218fc195831b03fe21144b58001127201e40cd805d1c9d18f631f863d1a65385e0078639127e101c2d189c49a1f221400789b88c7b0a44147863f06560c6c0ff82850c9218f400085170a960d8420384030c7201e41c8888510e620d402e843a8c9335bc43c463d9a82066c007893e84c318fc18d8e951b2618f435d864903360cac18d826103fe257a324c285132e098631f8d9304ce290405b863f050a0cac18d81ff04c225144c0819b1d29098635f863f04ce0a1414883230b4a167c439893b12aa0b9c20385b5108224fc352849712b60aec130463f851e0cac18d863f0c92398448046499a1e18fc14782670c920aa2687cd0f051e0a14148849d00363992324c50307fe152c324463f9a1e0a2c14788f5052221b4133826906460cac31f8e17055210041ff83fd07d2005441e88fb121e381c52084970436078405b802b2639385e147829100363ba431f8d0f051e0a141488e650c2e0aa448b8901080e385a774c28f0c7e18f46878285052200547598e650c2e3a3c1548403069a0d846eb88fa9ce320f400a890110da23dc00088bd00ee037402d8e489ccb21b46bc8e769a1f0a3c1488d0f1cca18f47384e9185420a8c33a81090ca6019c4864e8f921e24042cf89169ce321b4715836111f6002c41e8405069a2b52732c28f052221b46878e2b12020cac18d8e6183fe1aec47885a5122d343e68782a89c5b41a4230906c9c2f167c4874d0f800e0a3c148886d050a127425086471af223ec1b192dd1a1e190e1b5836f20f9099e14782910c8a099c321886d1c2e0aa4715c4011c4f20f4711c00b11f5385e14782910c8621b4133864505520fa42008e17092e23ea70bc643051e20f414588f5052221b41338d570a2e09a4191832b07fe0ff4487821b1c0e078c0f08591005617b498e80c71209381e47f890f107a000428b805111de165401885751c8937ee4c785a11275379e6998de39d6639c40d58e729bc306bc82b46438c86355c6eecd331b25367620f85fc9a6734cc0d481af2299099e6ab8643051e0a441338d9d10da20d46c98ddb801a21fa6eccfe7035a3fca6d1c3970002145c0e58191006215dc02885971e212ac64928ab113bd367e0d58e8e9b3b099c6ab8643051e367c96e844f277236746d1800f001620f26d1ce67015e3ac26cfc36104ce355c321828f1b3e311c41e800b1b45375e75583691d5937160d58e9706d23a626d6c1ab1cc934de7468d371d15367e6ab8643051e367647d86391b25362e48088fb06aa242231cc009001e212a133cd570c860a3c145829106460cac13380d701a6113c2f683610c72362c203840506c2145c2c881e31b39362e05480451b3918e64368361188e21fa133cd570c860a3c148826706c24ee431c887f10da311e6cf8ad51b1518e6322864304ce0d8431c8323065636b40f181e1009237142f68c46827b0ae409e4dcd8926125c4de4d3991ea2594450896d001e34e26e2c5171b834db42c84dad85160a3c3218d5704ce0d849dc8d9d9b3a23d44b2800f1b2536766ce88fb1b572b546d1ceab1d5a0da47594ad595aa0dbc1b891b29b3f3a24885836f222136766c9800f124206446994d939d12362e74a81ab1d65361e08690389b0723c40c8891884cf19141338d7d880a0aa26bdcd791fa535be47b800f12f9099e6ab86390c8619142e9828f05160a14148826906460d341b0819308f6099c43f8883110e2224442834306aa46ca133c361069a099c6878d639ac62592687cd671af2003c756426786c20d349508d6304ce358462580451ade35dc6878d7991ee03844844d0f801e06447488ccb1d16343c7494d77924e0d544954d6392fa23ec4df89bd01c235140638d63199535be6bb8355120235bc4934d77921224ac6b7c00f032239c26b4cd69131203744704d6b86c20d3443c887f1106221c444888510d20d0c1aa80e920f135a606f80e11199359e83c908506e239ea6b1c1a91cc1099e6b183551202273c13389e29ac724244fc89d504cf003c1a182669ac3229c45883551155357606380c3115d355e14782910035352e1958d49863607fa6a2d05320b6118482a4d4190da066c4394d3990ee34e44b14d3d9232011444f4d3589e213dc5094d2f890a128c2528985132618be2f082770c5d)) (q (ReplayFast.packedGroup 6 0x2d240fd8735189a16a27eac6970b253ede33085aa9e533cd4719c0b31de936ae0568f029a233bb40558ef4983f01dc6888078826b49949238037069604d460f4bf783aa231a5dac1a9035e3ffa56ecfd715ba3f72217cbb51fb641fc217908c976b2ed47ec843720f52fce0d78b24976b10c42168fd4874713641d14b9780de05f25c9cb93172e0ac45f94b93857e0aec15a8b92972b2e545da82b717ed2e5615f82bb172935b61fc87bc98af0d5402d8fb6978b0d546b34ae184ea0ae406192bb02812b762308fd895b32b5c6b68bc494970ae413a8c6e87470fc41d149678bc6032423549239246259c26d84dd15b9259e4918ad909c6315a491c4d909be138457048fd801638ca1d1c3430745220614e867a909b04c40bc458b8b1608b487f458ba80a0aa42528f290bde1a54250833d067235ec2c5800300a24da4426801b1b55213606b801912ce248c47e884d14960024440540b830e1f12a04c5ed08a1162e114858b0b8936ae19c833b1b555016117936ca8073f4c9fdc23720e53ca679485ef859e17ba794c5810d2a0aa26bdc589077d16062c0826127a62c646bd82a9093a1284252887710de21b41b192dd10fe006c6b14d7b855209849e9849d094203b447a89051e52031c31b82631af5358e0c8837081db03b400d84a125ba12741b1842327f6098c6c9800f1ac54fee076801b09421274211863727df364c9b5d2dd001e4dac4de4f29a5ba108c58c88ef11ea241447d8c631776031c0ea8f29162a162447f53eb8c7236b29f1c49d05514f7606180c512d939c60768e271ce14f5631b82a8a7a708b40dd50ef84c627344de896512fa21fc4df80c701c218447ee4e6387da1afc279879e86e329c469b837106d644a2590c49d09012b5e2498b2094e33a2c88f81ad21dd292e0c88e6314962b5c0638a70949703245254dad9cda36b473153319c6a390c0d58e36a0fb0fc426c907c85d71afc17593309513123c24b8a88a3571294148864ea1ff0a3c0dd479f89b2123c3e0879f075143e61b48e789ebf06a40d58ea897b707d40fd8f5e946f43fc881842d21f10cce51b800f001a0cca5ddcbdb177646aa7a7d015203610b48074f298686403a787cf291e9e075478745818a3616042de4da787e21eac1d484d91b4d16162c286a28bdf0a2c2f7824495fb0bb4358414395fa050a68dc50308f92f4e20182a88fff08dc5e981ab1a361ffa752c52f22710eae1d582a89d0f3a9474391391d5206f40d593d186d223ea34ec69d0be9498e2b3926296ef14ac5bb53cf8c424f2e17a86b8a77f051c06953bb8742076c9ad834aa74f009c2854b818b8e2e045e945018426140236fc04f0dbe01426cec6731b394c8e33e86548a1f143c991532186d24c84633417b892605ea9d2c31b06460a8a927c3cf249e2dba9d0c3d907214e7e0398c96a6c313048c94c93a6c20d2a54fc401192508f629e849504ee08f454f53938c6a11429c8c39902b94e2e17782f90255015602a859725ea29129c4cc77014e4dfe2028594a6fb007c9d24fcf816602bc7e7537b816a02b40588fd89b4b15746d28a9aa6f3140c1f04a9b8aba2a6a3add1e1085e46f2316c2af0c5a1d6c14d536b9ffa06a4631472181121c847fa53558946140c96e83c0a687084c271850094c70bc41d945118d721aec1f283e308ee144232ac2c30ca91b1e06182b90d8e298c0a0533787fa0aa2527c36325ba0d8424d8a4e94a311e41af8a5125b94cd619d851aa667008c28552238942488a994c319064a07f2993c3a103b215fa1acc3d106b11916322844d27414c7e9778360a62f108c23a82a8a62b04cc09682c718954c0e5d392dc992701c464952e3843e4b8c0dc530183a6231a68bc1f51a2d0e061e9855d07360e0212fc27f04be4bee18c8244a5ef1b4494b52ef869a4b741fe8700a5bf0e846224ce999d2035a964c427084612a42148df0a55f04b45468130a54b00840a3925d18922a3409643498692144a946c3d10da54a0e291921086931e0c397835b08b64fbc1a442a5884612a41525281864a0cac122477986e206bc3bc43218f061cbc1ac8321068d31b62148c6ca4f7024c0275279888a4eda8cec3971331314e1b4919d18a546c622393b6a347501c06a519da63e4b128cac49f01a9464e21387a708493f462778fd0a3231a8452f82d501b114065fd802d0a01096e136819b04b545d61fc8fec8df7061426e80c50df545c62f0827694b301bc59443298a720ca452c47f99922003429d87f8a2df0a340dc513f89d20b9c30386b1271218c20a1c4e30582050a89bc36307c944c617f86b6986b164461a8594a25f0b2412a512b8ba2434a891c33f067a131a890c6c50d82288a88ec3f9092e002c13a80c3263938ce01780c31c65441e2e58eb6a1f7111c21150afa2460e1c2cb509b8306138c5f387dea0fb123c1a192c8a0f30b546aa427784ee18ca82bc5ed0ca1415620f8192a057128415450298c760aa2810c64105513fd616f816e9fe716242e04ff18bda193277fc58925ba0f1a553caa71dfe42440ec909a9fdb0164106808a8c5f037413780f2892312443174bb789ea1ee21b9c291094a0412183cbaf0f120dca182c307060a2eda123c405048d3f9e25282910c993f4630886b09e4f185c9be470f89e203a43874a5587f62952786cf0d1fa246740ed8f269e1b) (q (ReplayFast.packedGroup 6 0x17d4145801d059609544f7865505e601ec17a856704a216342b785d30a36090c0f080b70056011418881830db2280c4e589f313be398c517407b8d2e159c78b8b31059617d4145803b04520954128807b0cee00744f782f50b1a15bc0dd88d913ff146c4ff81e08cef3c5c59882cb0d2e17d4145803b0452095400e89ef05ea498c2c6856f0a8a19dc50ac1e111b227fe47f8901120a23ec48b802b1cc527be2b38697282523562e185030c9d094617f82f10cf501ee03d81a30d2e17d478b828b16620b2c01d858d13de00041f583610032013c609864713fe12742408001166200ec2c683511e2e0b2c34b85f5051608a412a94150ace45043598de30cf60a541288a0d11aa25f406e887e941b371469b49ff8346006456f8d6a93df0074959495785e604a40ba425b85c60b9c5f4403b8d2e17d412d8f171662152c32086970ace00ec2c848d98302061c521425b8d2e159c2c88f1716620b2c2fa828b04b6193c8d588d912ae0ed435d831d03c126b6180807c9323390c09b8e849307393c72d81ab1c99255e78b8b3105961a5c2fa828b25ba244402580d50485254e3238de291b33c5c34b85f505162cc42b3859104b6193c33d895712a63c5c34b85f505162cc42b3859104b637fc327926312ae236495f495d92ba02c47e790c892bb4dec81c4957a4c61a5c2b3867b1e2e2cc42fa828b098a0cbc96e81dd1221240e09392ca91b30ed421184c884b71a5c2b385911e2e2cc416585f50c6e1ef412d8a8a8f7b0eb4154425b8d2e17d431b85670b22096c1db82a884a33b047548e8504a2396a3d4ce4f07aa3a62238cdad176a376212dcb31043a089c11281dd0d2e17d431b85670b22007478b82cb051615bc2e9865304b619fc33d93370c2e18641e092e70a360d7c1f4801908e21ea400080790f79207e45a889f0b4622aa3dec373165221a446988db1ad22f12238c00102ae06043d4812b09e2304c238870f0f7a278c5e289bc8f7b121c3de425b966208740ee831d0d2e17d431b85670b22007478b82cb04b6146c15083c1276e0ff41b0847d0f53282c4a685a313cd11ae24785d484b72cc41138225043a1a5c2fa86370ace164400e8f1705960a2c2b785d30ca6116c46c8243016e096c33a86190a360d8c15483e907fa00644ab8a85021211ac4ae848709b6240c40f88210f521fcc21c840d142a270c648890c92bb237408f88ae92af00040848157030213c40968c1308e21b04387895705ca05b438e931315ce240c4fd4957931a261426887be8e1f055c22d8d6901d221e2238c9cb13e626540748bc484b73c5c59882cb0d2e17d41458243016e4edc0848225043a18dc2b385ff0b2215bc2e9865324c6503409382a9266e0fa4556825a862322ec44f85a51155096e12d84870622255c387847105ce3f44415931312062c742d28b4e92af121c0c084f101d2255a188c487062211c40c084f112af1ef46058bcb0b4a3062238cb2b15550c46188870f05ce3f442778487105620b498987b108e2240c5a18355169d240e26d868e8e1f2d8c2358abe8623121c0c084f105ca1ef40b68acb0dc6137438783110ed9096e48184f112ae03a4172816d0e3e1c8c3ab88311fa22dec12d8be292af2b342358c0c92072ad42358b508f7b1b0426d87bc91b3254c598401d9e2e2cc416586970bea0cf419f801d11b2240c4a9c31d24cd244628183c092070a2c12a82f50992498a46cc567099219fa42ec6bf10a713dc83e47bd8f7a4c4c3474843830e12246b6403b8ad64b0200ec6970bea3c5c1458b310596159ca0a8591003a210c19c833d0076000c18e82f506020784025812a90870ce419e85670d2e19ec14f803b83be0f0200ec6970ace17d478b828b16620b2ca0a85910ba610141dd801d0cf6498c09392c1186e035400c8372803b159c2c883bb080a0ff428183e922420cfc165828b0ade007499782ab007609542a58019040e193c30c895d11b230dc05b88431306251c481885313de09b40cd87f89087244433a885d0b46253c4a5895312ae210a42ec9ff10ba283450b895789b6061c3df491192ae24442d188f292af0ce419d837118b626444a7894b1086255c24484ed09b614ec56049918b4626b44c889ff141a0ad416e826d09b64d245f8495d944627d42d1895ca65f0a2c359932f0c9d50562b3869704520cbc12a94138cf61acca0885030b6a193aa08d0210b8550362b386970cf6498c09484c8a237088c88d5237893a11f2579c46504ae262256fcd691ce2191c73b4acb95be2bcc2d28acaa11702d481c4e03815a3f4a3bcce81209e423c3bc9080966349342b386970b26100c2fa8b31055218dc7014b318ace493434b8593080617d478b828b166219ec1618243246e4084845540588da471291bc1270552129406a508b880648da598c567249a1a5c2c984030bea0aa43208637165b422c2e14b2b965a2cac59884ed07da1b0484d52f38586090a572c4dd09b62b9291bc5c3063a0a82538c00f14e23af40d58e968227044c24c923701e14b568a092f302c52c462a98b1094a707ec5294ed19da207647c140cf8512033a95dc01f011e4dc2368c1f30da24dca87fc6351c1e423631186b304b941fe0a392d4a0f71304014838f07ae109432e84269fff2d2491683309fbb1b849168d169fb7151c25092dc9fb31a5c1e14fd787aa) (ReplayFast.packedGroup 6 0x172c828829506c641a42af852f244d20be33a8a070cde284426a82f50302194c1318aad04ba186432a81ff04d2283c4b785f7129a177c15d82e920b21b04348882503ea4d244a6820703fd20ae12a93291299209e4af860512b11ee64d98605135d10ae230846520bd05662329404810b26cc4af81c3126d012e0ac808500961ee421547bb876e0d323dcc46108da098c836850927da108c22f90390942098432690fb1c0510ae02581590f7602141b1842a8a131814304899688bf28b430889928857098c83482ed08ca1c3c4cb91c50c0a108c4c980cf23563f9c852857a80970564042804b04c626241b182eda0d2095c8a3404b8f76284c0ac808508be2b142848a1305da1afc69a81810ca6098c4c48607141e098432685d30856222408281030ea627e4025896f189e09046098a1115ca22c45b682a910460fa452187c48097007405b85d3046609ac2fe80d90d32012c11d87510ece081c0f1892b0426084442b80131211012e0008517055e0adc4d1892b0ce6079402583928ea702dc2e985ed0be20334508896f116209ac15d875316d910ae5098607141e183456282ed0d7e34d428b80dd20da10ac2f68679098a422a215d051158a41b482e90450a5606044fc801d092641c40ea855912561f343ea8b9f03ca1dfc36a803d06ba4dcc83383ed08561ee2284c2631312181c50784a1094a27e444489bf25ba0374833850906d241cc320906e88bf284c0ac87bb010a117c242852b05da1afc0c08263131218343038a0f0942129421189f9111226fc96e80dd20ce41ac82e906d068610ac1b2856524a22edc5f745d5a7663e1a22fc1590f76021450982631312183430380e3141e41ac82e82610aca07dc326907124c612a49274219850e335a0acc7bb010a41d40718085043241d44c4815921a24fb48f1846306c647320acc0850f76086483a88271a6a194c4cb8afd105a4b3c4c4870f021205647d6882b1146043c4c6867306c626548e684e308c6117c2ea91e307d213ec154482b80020b1c9af81530542258418d82f11a5e4d04082482793121c3c28b867b12f60d8c8e6846323c64fb421190d1021a228c0668a448f77021447688e104c623343c7c61101ce41d210cc263010b000432985ff0c4a187c1308b1d0bde021410c88e111da232427786bf0f76108c46e84870f1e19cc8bc82e125ba1ac441688310e0e209c252863b0c6e1a544348c631ffa2ab456b81a9037622f2413d3370552235c1f4840109b2502c41c478f8a2e1e3a3ddc21911da23842778085163a187c13086250bfe145c3c784a10bda1afc2f788c90002194c339933722f20aa446b834d05c20abc1ff8401163e1ac44738839016e20ac419821b030e4a8c9a48c0f04ea225c06688688433187c130862525d208621d3c3d90401086630f82610c4a330c30f82610c4a1bbc10c861f163a021469a818104c217fc00085170ca61a041b1882705524cdc1f483ff08020d3403a83e706f62b14a048587168614c431a86a50ade165411281e1158e00ac0038b5115fa20ac417879b0db61fcc3dd83a712923fb442a47bb93b61eec4a14b51944a27344f08a050d8a1e7a5a1c08505524cdc30f8b1d04c21894328869716852d3e2438a43948626fa5a1c40107fe098455689ef0376078c00c8e06904f0d8c2f782610c4a145c28184850c76128431b869507be162c21192dd0d4a0e1c556856f0b2a06ec0f0891711f6241447f802b0d7e369a10cc085163a187c10c83ff2052162a10cc0850c3e1894130825d05de0d8c16c8aad03462c7469a81810bde17fc329854b169e140c1fe84010ca2415c1a680190d2e2d0c0f186bf15fa2b7c41385a104312d3e30f85170d020d8c0d18d35030217bc2ff865307be0aa45628387094a128431b8695069a006c5a186bf15fa209c10c820b169e2eec0fa8ffc969f26849a5896c96870d344f089cd140a2cae1a1803a95ef163c02581e4810b187c13086250a2e02143c7c6ef0d01021630f8b1d0c4a17fc00086530ce62d0c16c8319063a0bdc03e808511da236c2d288c4810b098404281bb0a8a2b2a042cd35030217bc5958a13136627dc4bc891712be0abc139820b00be34149a59349062e1b8c3c786fd1fea05c4084810d01be22ec44a8a4502a60dcc066802b000e2814042886320f2273457b89e09657060435f8afd104e2d3c2d28219927223c459582190422255458c8918969f267c4b58901128a082c9a54b438c3e0984598c25d0c492cae49e934b11e12c7630f82610c4a145c377867a962b049c6f647af89120d541f687af0ed919de06c8b15162625b44bb88a112ca19dc48d4b15a51615dc2d089308aef15d42bb8a2096272c4c8894ae781b2145c2cb8a0513c224dc45d8979145e03242bb8b14956b2ad44a14adf921e27144988d6312e52b36200801895973ba4560cd130b4a168c5124abf93c2250c2d289ce956b23c449c89191082368c4ad4aab9082016c4a24a8b87221322521c48f091227e2511d267058a049c1f581df17e9285e26f84e1117111ae4e988d708d62782471c27f04b904566708115021a238a4f7c007037a0dcc3238e2b10d919de01985988623277c4929343115101ee36286c3143d00ee1b8803b035e06a48ae403b941a3af200ec6970bea2cc401d8229003a0ffca08401d80763c5c59882290d2e)))) (q (q (ReplayFast.packedGroup 6 0x5c44be871f09120d543d8846e8ea717fc131816506c6042c02580010a2e11943ab88cd0ea62b5c230842b15ba260457e807700fa10142038093186a3c340f2891c95fb3d8c0f98ae580b624ec42382ff04052b761318001168a100449d807503e63d8a56bc46504c60004830908312fa0d544c08b45080224ec03a81f31ec91d4e46680e502150596085875302ca0d8c15484a509f6188c2328ab30eae23340728abb89f638b2559c4a50c460d8c83a84fb156602cc9064ab389f6290e23191e2931b17ec07c8ce288cb3514232916d08c645da232c46508da45a23abc2571c5905961b187530eae1ffc085870f02ca20944c687570ea61ffc085870f20ea41a47168c9d158a0f7a0b2c75310f226344c9827d0216123446684f112fa1d5c2a68547045a012c3ff870f148626045a2893b0d760f94174831b00ae06e40b8800702ca1c7a521c35520d1225e0008896931b1d4c3ab87ff02161c3c41882a8912f07fc100822100ed20c613084a125ba19041b1842319d22b740b4842f12da20ae9fd90448fff40a4311475782161d4c387875704c21ffc15486372446108c96e8ce9201210bc0de8de712091ffe130870f0c9e0d8c25092dd201206f46f388fb15aa39da3abc10b0ea61c3c31187570ffe06f447b8913104b182483a47ff8ea6042c38790510ea6188c085870f20ea1d4c412810b0e1e012c1b1801b002e08ac0dd828720d241bc230906d084e108c33682a9085217dc69090730ffe3f4a412c10b0e1e41123abc75302161c3c0d1801b1bcd1c3e3878d6910d11d4e085804b05f61d4c195826105020a0c0ff854d0b861d5c00d87638ec620946f181a91bc120963da88251062037c474882b11cd20c6448888f105714e48a6482583ea3d7a3dac8c501be21ca3b1c7631032037c47488c50f6a239a40cc891111e21cc3dac539220207d487947639bc6410c0d6904c8eaf22f443680df196641ba3a9ce0500951c8e2fd92dd0e46318c1b889bc8e4717ec96e8c4712ca2fcc52044d589aa06b40d78f768c4f000404c807489ab3e040d48f90861707e40fa8f8684b3096489c421180020c2a0f7c21103fd05b6100894c82172384025810b03de1acc12e898901c605b2185c09700e909660fd8f928423027c10f801882db042c02581ef0d6609744c488e102da268c16f905d208a41440fa894d03fe2c2410f8221044624ac4848857141607540e8826d035609320f7c65302da07bc507804b04b219b410889a314220ad41b188e120ea417482890690a5a045c25482df0ca640e414d84c50ec241ac39185651b5205aa108c9a314220ad4131898911c203744448fe7094a15ec2e980b70ea627e42fe84db06261a444588823021a2aca0f7c2631312042c0b6804b0616084433681ee8423189c1318989142213544b785f70bbe084226aca1111c2098c4c480dd1112189c4d18001019e12f44fc85f5025622c42ee810d219d0c2e313810b02da268c470804b00020964336830b097a04ac6c388b086172844313830b12dd12f61668243195e091212cc26303de2622085c8e102da268c16f818106360cac191826904c2283c12c8889097a25bc13f82871ad2242426a810b05660ac415a88b1125628440f08045163200542a48de689ab082c0ff894c8217126436183172692042c3858811000e03c46f380b70a6205a42e98632897b09644448261141e1b0c195831b11c205b44d182df055e12f413182810bfe24240ff894d0416056c29e89be897b08cc12c888904c2283c0b6804b131235a431181ef0cda2844185c5f716b909661308a0f02da012c14182891312188c4b781ef0cda28442fb85df20e608468a8825723e907be4d188e10002281c099811b21a240e412b90a082db012c3378a1102da07bc25e8d69111208441308289061508460b6804b0cde28440f784bd1ad222242e988e105ea19d45038259084e000466b896f0bc6177c4fc8a0f094211449ed834d019a04b41549267076e0ee4553892a83df1d5c0b688e100960bd433a8a0704b213ac3378a1109aa194c1088a0f04c209744c48d6905ca22243b1896f057609ac0f7476380020b0c609876284231d5c0b688e100960bd433a8a0704b213ac3378a1109aa194c3da89891ad20b941388889042207bc15682bb058225bc60988b083df1b040c0869110322094371934902de081c02b81ef10550846360818105120a344b7890905761a4440c88250dc64d240b7820b0422015c4a68a7512551ed63378a110d820bd40c08263155a097414085ff0caa07fc1348283121225bc4a6888905760ba410592f916b11d5e0b688e100960bd433a8a0704b219bc50884d50ca644e43ab87b5141e20bc4c48aad04ba0a0432a8269050624244b785f711120aec8818499157520be89c824f04ae188c8c647b58002098412e8d69111242c48c584a50af604b418980cd0bf91d5e89c816d11c2012c17a8675140e09643378a110ba612f44c48d6904ae2224858918d053a188c13084a506e614fc12a82a90d1f06d42dd854a897b098c55686190caa0c2e50785df12dd05b682e88e100960bd433a8a0704b219bc50884d50ca620bc41889890ba60b940b6872484b3042408782a1058e22c20b6c2e509d61354329816d0e3a1c7c98987b50eae1a4434784bd061636dc12c4831809641cc33a842720da) (q (ReplayFast.packedGroup 6 0x79442d884110c2212441b883f038615c45e74c4f952e1fba188c311109d306641f800b10dd303e5b584c507cd302e521862304c22f140258517181610142c88c0d981a2ca259cc22b167130361b18099012e024c0dc81e516a1302e025800106c60c045e28bdb97b62aaa5f4c08d043608344aa4be7924213b44214be3913a35847864bdb8a2e07fc1008b09043e4df42c98b509797284449a872913952f16025830100020ffc2038ad715552efe28b892110fa229c31589ca80bb000420383ff00f2100c1a6851707220d8c67a82290b7208b42dd8763171e2d445db892110fa26e402e893e976f003401d83711b8a4cc47438ec11d9a3a7476381db07421d025dac53d06e22d7676681d51d512d4648488ef12021ca447d4b43920a245444d896711e92b5e11181fe957b0c04000832b03fe2aae03c8b28948740340254a179652012a45fc11f0cfd1f0614687bf802e06f23d7c9310ae224d202ec03100ba2b4476f476390ae20fc428884b0e530d54786470d90ae211c41e883501c2379a0d8c847108a212415781b08d271a4c49543dd92fe276c4ce83dd12d11a4e498892f124a24a436284d30f7d06ce00081b30cda04c20d8c2db036222fc3a7462d92ee25a448d862b114111be4c089ed133e25ac1eec6c506530b6c316420591f632cc1aa921083df445c0d591ea82cb11940b28171948647320b2caf308da1d5c8939209035623da085cb6d09c60f7204fcd612399012e025810b02ca140c1b181710652098404f82630c9e07bc3878373000e1f142a58013168a2c7410241efa10e2d1458e8f69168623140f783ff080e2aaa0f7d05b209e07bc1fe8401247e33fc2a5872926c907be1ea8944813f0ca4130816506c6042c02586b30c321f0456b809f03de11bc307c21f03fd11be20083fd07d2000428b8653163a0f9c617866d0cea164423788e711ae23ac2b8907088df1a4c386860f08de24f2307c4f103023d8402c893f1286256c24482b50c1d1c3623789548d2713c40c0884f109621844248489056a216c307c4df0d8a15c45f3869283df225c58e81ef11b625144f686c5041e183c23788508c1f26044a282e3030208ac4dc81b904aa12240038013055a2214317826f177d07be44b8b1d07d207bc087822b037206ec00380130a62183c02f893b127e21cc244817f0e1a18ba307c8c50b46239a087c10f118a017441c41ef9ec63d741aa8bdb127d027e0b283630652012c35986190f822b5c0858b51013e0062087c05f00b6210204fc32902ca042c1b1804b0c321f043598ad716a2006c2bd80b703de084413081710a06145c2028401013e02742a5860f04aa194434c82410ba616442fe81e5019a0b5c40f867503061ebc3b18a172542043c1aa8d771a820644821410f8a2e270c4e5887d1242043c55e4a17a0a641240d590848f5f23ec487890111fe1b1450b87ae96a30dcc5a884050802152c1a68de711f62f144804b59921e24042d188f096a3152c4a9886d107a23ec551800b07fa39fc73d834d21f12b5e000851707fe100c203889707221f141b984691546191c7398e7b1cfa0f3c6a04aa39ce221b2234c26108d11f162038261171e2a8c9e947c180960ca430c86b304c205941b1810b0e1e0dcc00381ef04222b5c009820508d315149e942058f822314469883911ce122410285a311b50816362820d030e0fa400085170ca60ff41f388d7185e19b433a88eb22f2137c2b882b50d26208441186db0f8a022c23482048f830fa40008517030213c4074893b131e25f442386c5091245d436d87c10b4626041fe83e712fe30bc26f866d13292b5e1088b5d171e1d8c074893b131e006420085a313011d8e46688c50336239c89c88d30a9614ec0fc8f90865305941b1810b00962d445ac83290d66188c100825d05020a0c2a687b500362b5c06f88bd0ec60ffc20388db0c8e20e4469835500ba395a56bc01b0a9a21b43b183ff0806101c442834d0c8e32a443f83551b8a3b02194cb5916a205c40b283630a06042c02582630e1e0ca41468105000e004c56b80e912fa211c5da83ff18ae26025dac97d1326151c4c781bb0a6e087c8be8fc9235e07cc49d4ad795ae233447488d304e22ed42a388e70a6e47aa5dac3e907fe4f4c46d853106aa2022194c2630a9a2d745da8329119a23a410088c5033645f429e88d286531534074899309160ca4100893a865309ec003820b0d760c745cc898f0a720ca47e481f3235d2ed6281810516f70c6c35d4b63a1ea06bc8be4b5982ca2d640254b5d91ee03a445e4b5182ca012c5a88b59963a0bfc5934b51840205c483a804b0d66188c12e82810506153400d8de711e20c2c5ed91389687419482d81f31ed12c9e35d81ff155a188a58ec00100ea100403e4afd80622b96006933095bb135c26988a895af122c24489c88ea714dc3e3460f89e213b446d445389b6137c4e942ed8a06160c22941718bfe05941b1810b0096098c3a9840b27da2b1421384230cda19d421481710e1e11b430782ed218a23344bd810d1145183e066815106464f6a0b8c5ff02e2183c828852d20ba41ac2b281f720e22b5c1cb83b7188a419a56bd05d0a2e2c9a3d8c51707fa0ffc2c8417184c60004466897b02e226045a284011276211c03a846f80b23d820b8c8cd05be05c47b0805f15c905c646684f100ae) (ReplayFast.packedGroup 6 0x117c50741b1826e012c0d88bcb88022f165658b5585fa4eaa4f7c5470c3e244c4368cb30a1235e484741b1836227ba284c5091426181c4c4460f85fa183a4f7c01b026e18144f78b27964e287c29d89c8964f14e429e89c493df04dc00d86050c8e152475946058a92187c48b8913107a24244368cb311f618140058ece826f012c09b8b02822709f408947bf8c8e18641e78e991d8206ac74646199d8e367c74d41b18a8e1efa09bc1b1148604dc30c8bc500960c041b180010a2e194c08493ed02420afc61782d5142e015c12e8b27155a0a0413f82830a9227bc5e58b5510da21bc40c819110ed2f2e1418281003618642a4827f057e0b5408f81210a06166c0f1802b008a051c2b78c29157a4e042288723107a243c5daccb317c92d561418281003618642a482d50bfe000428b8b2b157a0ff40288595069a312c35280b70ba62e843238b551c5227225d0c3fd1c56381a5aac647176e38a442f4b2b8a92145c202840113720d342ca89f11202249c50cc00f176927be14182810c3209fc03d85ff06c6140c28b83c9157a1014049834d1896078405b80d70b2a11445a885d30e52061470b8a188e53222443f872910dd1266489883d10da23fc486849913dd2b960df83c4943338a450789f113ba286424680668363290c09b8619178a151c0d8484d80022caa0d8c84d036204dc0258301069a0ff45724b2b8cda19bc0984b0f913a246c061886e95fb243c2ba88ee95cb2af412e41938f5e064c44e4ac39f763ec41cd8ede909b012c42693ed160521360d88a43026e1864025830106c6140c426845111c62aae06c8b55002e06f4391883d11f623d4436800b1481213652181370c32012c1808001155617dc336866f10992aae09b8aab00952a5e2ef81428363012c18081b1012605f20d8ca43026e186454b866d00962f1455584050a2e16442a3834d08020c040f281b127da05e2555c30111c52a5e5e28a43026e18642a38405069a1004025830106c6000428b8653084e2a5c2c8867f17ea014c5f1845d058206c4991865525020b0c05b85d30542042408541b186c6140c2fb845101b22d540d8801b050240220d8c1bd03612a5e02580010cde04c458141b18e462d4209bc04b0602000409b866d0cde06c442647af952e00b43d74a97906e00c44544a859916074c0ea8eee93df061c03341b18362285a45fc851030e11ba430c3e7169a27b20d8ca430c4609840258301026e0b5412a82070bde19bc5e283e90002015c04c81b1189615ec01583dd0d4a43fc43083fd00f2005c10f870d030e022436d8ddb0d25218604c8057040e09841f4800100a22c24112854300f21c344f7818701161b6c6c98693921e23dc47c88f50d8a1daa1eec5170776077c02a41b1978a290c31181370cda109c16a826100960c0412a80990d2617bc28180d7020a06c42e983dc8d27140c2f694090d4a4e041db84088363290c311826100960c0409b82d504aa026405b8bc5160604240a382070a06041406681b107bb19440da854a8363194c5218623026e17bc33781b1030e145c000866d185e2f141f4801d03ca4b741e2869307ba2166018882395a23ce2410c351109e212c595885489cb0dac0d4916a826f012c1808137071b05e415fc517024222fa120d20f06d63b3209bca430c462f1402580010ca60afc272838d026e07940278093165104de329804b14862f1431182bf071a13940d1800100a604dc200854b04821d8c54b87af8326213a3b1c1a30032152c315857717422b9442745778aee1eba315cf1f1e2206a47224241834600640008053106e22744548afd114d064e54b8033107d04de329804b14862f1431182bf071a102409b8097165104de329804b1486188c1308bc5057e0e341b184e50002014c22e8be30a06068c2a586510ba618ac1a68301048211c4083813702f22efc9f6803b03262a641a18aa48483138c2e982c10d2220843f981a30a960d34204830106c602dc085810916d60264036825504822b7c3b189270b4624623b1c0330ae632444da462b8602050c0848178871b13940d1826106c6140c1f4800107fa10142a580190ca2174c3158f01009a1d8c5f1845d0d82138c5b6882110464c4c36d838d10b200b45fd808d016e041c323485992562f9c493462b8602000458481e500f2207c0158b6b0212050c54244e58602000428b84e4857f2f1402583010002145c15f84e58f6216442c9840516122aaa15fc001158619d45218623178a012c18083630ca60afc1fe840517b511760f28bcb13e50afe213826106c60fa40008bf500a6216415f884f13b627544ef88a913b230743628573152e13947868f5108ba426a15fc2610002014c42c8517185e109c1b1862b10c20f9c02b8073126a227445c82130aee00c415f8cf8926b2a5c5878931126a086c2b882c119f12c3e1098577057a3cac78f8cf9161d302e44d891511de2a5c1608c5690c30984204885988023032315c85b10c220dc42c883f0ae200cc787862b096a3d425e7c3cf1e1d2b0e28b867f178a0d8c02580010ca6302c1fe84010f62013c0f28c0f00ae01cc561884f13b6277c4ce88a9128630742b98a9703863caa561c001009e07945e78c5b113a2b0c45c803118ad316e0f28a9718b624d42bb8f3898b7079454b82c118ae24c42b88f3898af084c2bb8cf8979f))) (q (ReplayFast.packedGroup 6 0x59c9b7462d8096005413f8261063617dc426817889db2bf447f41af8636012c0d7817889c7098413488af1406280427185df0275099e6798d5d110d06ce000804d1236228447a897312ee211401685730c5506be00a827f01a6036c191832b03c6098418d805d0096194c0848d53055212140d9861f157a2ca442681ff0b8217dc03d81af04ce25bc48d896b114225cc4bb84ed07de15cc84d42678a922c4c82281671032006c111ca4101de11c20d7c5490bee088c1e1808f04ce2c94520862d035e23ba316cb1303222c12111c5490bee18b45898b250aee27744ed853911fd06ce1318014824b187c131401581b6098414983230656078c18d805d009600041548179002a354c09281b3003602a402983bf089611240b441b38636012c0be812500da05e400a805d01b609841498623065603540b485f5036604da092c04b063600540be832b000218f200ac31b009605f402b805d0552036c191832b03c60984000865300de013400a81250c8a035435287010a9a0f1c2e28222824b0c6c02582610c46049435d8aaa84471c340c98763181623fa092c0db04c20a4c0b4805d055217cc25340db8636012c06d8b97024904de2e08aca824b0d7c191832b03c60004025805d050e034c06d812500a60e5c14082610c46068c18d82a902f205f424293ed1aa6023c1df81bd0a624b7422485470d4a16b411185bf16260a0431c9403026e44e48a58db7229104de1408af304ae04dc8c24639a08a43b4579910e8b7f25bc4b0825b8eae1192111d18d222e088c589855903aa331a111c35f12364a840ea9212826f0a1c140826104d2264c48e8961114626542ef81d51029049613082810c460cac18d80a9014a06dc036806f0b8a1aec56540db850e034c14082610c460c8c19581e300ba012c000804d024a036c130831b1f1a0f1c1e186bb180e11242fd412580020c8c19581e3009a0c6c02e804b024a0f0c6a98178824b0004191832b03c6013413086230096036e0c980db08be3cf206dc653160604240d9862d0bee3cec6328f0880bb012c0008503026e04941ff8403080e0d3412d80db00ba0c6c191826115562c5c35280511952064c111828702f2034c9f68e0c8447005c1b1854d16a2191c998405d824a101c06d801700ba096c201834d0a2e00041ff8391026e0d8c02581b90b7e088c58c8051036232a45a88639032618ac71c8e411c7a38fc71b8e35100707541cc87408b7f049402e840701b6005c0dc825b08060d3428b800107fe0e4409b8503009614642df867b0cf20bcc1978cd7162a4b9c06984588b7f101c00b8403069a0ffc1b1800116321a949e68051055a0b540d88b5101a6064c5f182790c72200c58f8a4112d9036e092805d04b6101c1ff804b0002036c11186a50632255a111c1370096041e28b867b0e2a19e206dc12507fe101c09b804b0e522f2c092805d04b6101c20181370096000458c869901b60144654405d8446017206dc403080e2c5c0c9800100a2145c1ff83910b5a0d8c12a82f905fa189403c80db0b7e041c0d1854508be3c847a58ee318a314a47eb41078a062e3c2a681070bde17b406c4bcb84b60494203840307fe04dc1b1804b00020cac191826105060a340f1861f08be15340288b5115561a9465481931e263c840d58f5695570c8c18d85170cf619e409482a084b7049400083ff080e012c2dc8aab024a16d412d850327a62e3c082425b809604dc09283ff080e1ca434d86970b72000412d824515570c6c4abc1ff00f205f2394c5170cf60bcc4ab425b824a16d42038017037a16e4201834d07fe04dc1b185030096000434b825b063609840ff829300f205dc9f68c0f08a22aaa12dc125080600042038b1900a21a6c34b85b50b72145c1ff81370a06012c32882550c3e0be417982fd08be1a0403c817718a24fb406981931ea602bc7794125826e012c5e5812483631ca44424125809604dc0d882610a06096c29881250c9d2f9e6078a4492af000428b867b0cf204a44ab93f300f22cc619281fe824b049431248b596122b2a428c3191ba1096e025813703620984281825b05fa183c2a58b310c9d096e09b825b07fa2b2a3d7c60f1595096e025813703620984281865318b61894327864d18ae322c654836303ca064c3d78f0d07d2214479c8be7144a282c42d89c513b6263c12d88b50d7e13bc0c384891fa213849874be78aea27842d0894290a3000428b8201273e015c1c88f0f079e21444f689cf0aea2f923d7c93712622f9c2cf939f124d064e3d78193124932be5428eea9953145c60781530d320b1c33d4c8b8002014402782d103c608942a54c5b83620984092804a98af145c8544c0f8a2e048408f86808c33005c28b8595000201440de8ba10c8e18647498e4318623b325d0c40100322e844364bf5835630320d8c04b026e06c45e58bf51596183c17e81ff0656140c5434c0d83a63f72455c001009a22ac42889b913e227b4493802d0a6e3d5a5fac61f0a122f2c1b183c907fa4e7c2a3834d08be187c5fa917d22c645b41b48bfb939a27142d0893e97eb0d3422f861f17f62fd4892912d220a0da40fa893e97f7151c22f861f23d52fd62a3834d0002145c0d58cb3051a06ec11280510b2a2f9c786819d2402465c0ec8f4297cf24dc49885a112312f6e99d81948a130be4a00445f8a12) (q (ReplayFast.packedGroup 6 0xb5c00e816888570b5415f41b19aa60174154809f09424b741df829d055a0f0c252835f02120004329884d01aa014c16b845d03622f8c0b485d30286042c0628aa487870174154809f09424b74252804b066605cc00a825d1aa64fb460786250d7a17bc1e1832505a61a64164869b0c960efc215854508df07fc565442b86be000402981b101aa006c5a880a904f24dac0c98a411a710f0e02e82a909424b7400a851704aa08549be891107861a5c2ca85b70c950f0e10a85ef0942129435286412012081210ac001044e087403c4205837a03541af937d16a206c440c8be2813f012c1998173002a09746a9805d013e08144178c0f042a09549be86bd0d2e3f6455f42158a2e1a64440420580960ccc0b9801504ba188c35d804b066605cc00a8204813f012c1998173002a20bc04f8205916a059628b8b1904520cbc33d409f80960ccc0b9801504ba20bc22f8c0f00ba0aa42428653013e283c4c488b11426279c49586c304e2060c17384f3057a1ac44168833259e4d243188207042a14c421585bd1415027e417804b066605cc00a80010a2e0f0c215809f2236165204fc333009620bc607801502e60f0c215937d2502097422f86231aa60d7c02e82a90a2e4d5404f87150cf2162456585470c1e2d548048abd0f7e22aa04fc35f06660054025817308560974311845f181e01741548d5326fa4d5410393ed0212145c329867b013e16240c18acb0a8e11bc3078b55201205944a982048857145c19782550d3619ea1e1c04b105e303c1998173002a09743118d5306be4fb402e8001157e0f0c9be8aff009a0cbc0dc806d0a9a05942154abf8c46117c00080531e7a064c036800100a63cf455f89271232169449b4abf86be3c346b08033157d20be025833302e60054380c25d0e0120963ab8f3c8857188c1af882512f624ec48e81c320ca10ac830482586be188c4128623141e264c4ac89af126611940e18757105e4192199c04b16520cca62dc44d00392e360fd81f922711ca647a816716250cce02e82a9002a012c28c8c0f0666187c31b84a50c76128480480d502d22e342c08c770e51115e13393dd10ed0cce62d804b181e354c9f6805d0552005428b92ff02fa2a3418c831d05fa19ec632833308ae17cc122445780ba0aa4250804b181e4fb40698acb0b821e2c2c4834d08ad0cce06a824301aa0aa400092dd094e43bc5658b1908d250446bd8c4300362dec0298193231a391c0fa833298cb2acc50989e70b4a253262dc04b181e354c9f6805d002a145c2ff8c5b025219ec97f82a90a1217fc1af845f02fa17bc18e82fd0b7e2b2c15484a104ce4b742f7869500022c6423494111af6310c80a8b7b00a6064c5798ee68a1317fc252850908bd316e00092ae971b08045654015971a4fb400a805d18b6319407e82a898cb0984146854d06c60a2415484a301f61c8a62dc01500ba0aa41468909050623dc13089130c122aca605cb9717e7191c41e8e2310d92f2e2388bcb10fe259406188a69797003c1b88bf310ed2e5e2a68a411b2623d256acad51a6623ea00ac015171b012c18d817896f744e47fe89a11252070c4a4495792ea21dc4bb896d171a2282004c887120a002442a4819a7ba11c2363c26708e2244c482883d113617840168ef0891707cc47843ef90ee221c43289671125036e436890911ea1b1c44d401584c2122c2a6801b27da0054195805d0096036c15484a707de09fc2e1878b103221344ab93bf160b02a43024abd8a9a006c224495788ae30fc9b4481984c21e2c191832b0a2e0afc2c9859101a607841de84568f171a5c2fb43ef87de036a380c6230d75036e2458015063601740258aab181e1a5c0be82610c3e098c149816901aa117c2a6801b06c61c043c5806f103227bc32380db1d9d1e2e195831b03fe1e2a40ccb190b1241fc406c1931e791e2e130854d0656000403c936d1595122e9f6801504c20c6c0258281050e122c5558c0f08be1a5c069862d08ae0d340be85890a8e1f04037806d159518b6311862d0f16224443b88870bc2099c80d478b82fe264c4b089850bc2031c818462d941e27e44b785e119e6406a245c28107df09843118b7a802b0cac02e85c1002908f61af84650eae05fe070907480cf1b0c0334015802a0c8c025817f0d4a2aac15f8b0282ff005418d804b02fe08f46078178847b0984191805d00962ca415486451896151c35781bc82ff005419182610636012c0bf827f047e188c0a886bb181d05fe13085490ba60c8c19581e30c5a006c40c8b271e02098413483ef091608f43198a0b138a27b4447880d001e0fb43c5817e8917122c24a89be87df0d7c50789c9112232740078ec0847b0fbc4dc896b124e343c0c8823c87df09a4319880d0f160cac18d83ef0b4607fc49f894d10e6003c0bf48199202243c195831b0b4607fc478462d84c21524195805d0096006c40c8605835e11264368cb311f620f40058eb2835f006c2a48dda81b733246e28cbc802b0c8c19581e304c20174025800101b6005413f81af0c5a2aac35285fb0892006c2a688190b8a01343028647078e064c998462d835e005413f80db00ba012c31689568ae7223c43785731125255e19186a505521214069832b03c6098400d854d0b8a205440c81b30c8e290240cc06f188520561308269122623d444d89151966) (ReplayFast.packedGroup 6 0x15bc58c858d122a23fc26f82c10fbe00bc532482f90be22dc017802d13ba2cd4499482d802e068c2a68dda904b005c40fc5471033376c224c0170a8e06f422447ff802e151c0de81e50ffe23ec43688ef107a32cc44d800b005a390a3ffc547002e376a3fbc0170a8e06f400485170b22315c2ca869b03c24a040698abd08e2115c1e1865c8fd3501c06b842b1895083e107821b10811c4649389310b3e24da325c5ef04c2002435e864b1e4d1c362f980d48d273b7c7888f1f1eaa3cac7a08f4907aa06747ff464b8be217bc15f80d488af099c22b88a08c7b064c18886398aee3ce22dbc03115a218aa2d9c9dd11522a5c4ef41439126050c43245a5819a04022c0c51702ee2ca454693e48a1301e424ccb291595117617e81fe878b002459e82630c3a303c17c825d050609fc069828100362aac191861b02122ab454980010ca615340d782a9036211f428584c3276e0f0c3c5844303c60f1422e83ff0802376c5d0445d88ba101c5e2445d8a9a376c48092d109310f160008405009a0f121e1cb1f0f761a920d8c3db06c106be2a6849b08ee11d42fd813d8e46005447a40eda3962f0488540db82d22224448887710fe224c44285df06aa472a064c2a1058e0b0c069405d837206f411685468097001c007800b11ea211411581b8802b06f496e8ad514810026004805d0552012c28b8b0302f236bc33d8319063a0be417e86810c4a00540648ac501b64d7496380ed23c6454c8c691cd20ea07d4231894c81db2c0c31280010a12117c25085ef01ae054436f81e1032618f206dcb0302f20bf418e80010a2e0e447f98aca8193012c0048b0302f20be431285171b5e1a0402e82a90a3213249738d210942117c86880ad2039027e4c0893b0b4a265a00ac517009600245818daf0d0205dc02e82a90a322e9c1a792e680130174025809f0362002415f8af71b860d8c1ef4009819206c404f805d0552005402583630012128422e871125fe05cc0378017158e1aec0b281af13dd002600a81b10192035461b805d0552129c1b1809f0212012c388817300de097400b8ac701b61ffc31b800910ee03b447a400981aa099c00484711af221b206dc1b1002a032404f804b06c61c440378017158e05cc02e82a9094e036c325854b0d76059206dc1b1002a032404f804b06c61c440378017158e05cc12e805701aa30dc02e82a9094e0424320801d0bfa1c340f2884d05a600ac877825507f2081c04486f70df24a8c38380db04ce11c409e889a81b721dc4b688a111ea33ec3f440c9836201741548015094a128c06492b7186e00742fa8cd310a2213422e825d08be07ba064c05d05520d8c25184a527da036422e80c8801303541338a4108e2002444d84dd01b506c61b181b0840b05a412186990be906c600a804b03621c440b9825d0002027c037804d0212017415485810c72005c102845d0c4a1ffc91183df0c6e21340de92dd1b8605a41e3856f07de03b45a142058b0218e400081b1013e012c388806f009a05cc9f6805d0552121400a92ff0d26128496e83c302620a741978243040e18f40c986b1078e20642b7801d0d76192c87785310b6e08141fb85b30fee1c2c40f817f116224ac0168856903f09bc2df8267202a03c45798ff88c7b005c000804d0c7a16fc1338eec87870174154809f009606c4388806f0d26128496e801525fe160400b8639000201349f684c50782064c1e1863d1dea337440cc8a3123a25f44c2884707f2031426e800b0a011c4604f805d00020f84380c4c5255d1a4e0258a43002a4bfc22f85810c7206c49f68001009a005c31e86b120ea1a4c75c46b190ca21bc01688348d2703bc80e463d87863bf472380ef1de518e60d8805d0552005428b80d301aa1284226845d048a335c18c82cf196116060d893ed00ba0aa400a804b094a128c22e92ff0192334c0f7900d0a1107be2528ccd0a9a2acc50789bf121214f40f7917c88bb0054846861e8193017415484a3094a338c2fd92dd002a012c97f80c908ca2acc22e8aba819317ec50788b113f225bc06485458bc2406a0d8c05d055200540258c0f060206c4252870088bb16fc31c825715e6405411b875b13090f0e44488790667209423242d7830e0b5a0d8c04b181e0c0400a842b057e027c02e82a9142e097419984a70bde06c2199c30124461aea0d8c04b0602005412e805d0552146425380d718961abc0d883330b0106c60258301002a097412a805d036206f4199c7ff0d750b5e0c28834840b282c44780e1106106c603780730461027e084805d05520054025865306be354c199805702e6097404f84a509424b741e181b104aa081c10a86bb0ffe18dc8048ce902d206f4102811f057e312c2c5802b01222b7c45f870d0e221efc0c386db0d25081602e82a9013e129400a84a100960ccc0b983c30362095435d863719d205a412e87ff2012085496e8d530a2e21349be82051222165a0d8c3c300ba0aa404f84a125ba1294025833302e6005412e8d5302120004192842b109a03540d88c3705ae0efc0f28923009e1abc03681b908ba152c40f845708e221b46bc80da88bb0c9400a833300ba0aa404f81b11aa6012c0b983c3085621349ec82d789424b7425280010a2e077c488859108d2006c054863c83630174154809f09421294025842b01aa0f0c426829d0362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f41ef925a88b300b410a8c0f0602030c16a83c50012197422c86a50d96098479346cb802e20942dcc5b90b6a1b2c12a44598012000428b802d042a04843d380c30cba126c6078301023e0b541e286970bda116462581e523622b942c183ff0d7b0d8423e4583802e151c20481bd17422c9c30c445982120b5400b82d70002194c2c1805108060ff466f807b06c206f41498255040e22fc3df84588b07005c16b8b1903c601ec2a38207044a376c22cc8f711ea0ca447c4215805a030c16a80090002145c52283f702a6035c32e817906021a040208143075e1a5c4288050818700b40048517057e030c10a85f707ee1126416867a87ef0bcc0648cac842b002424d82a9057e145c10a81430cf219fc18080c88287126c0a142158012126c0a7845914560d32061c0170012145c06b85fd02a232b419283230cf606e47938c0a805b005c1e28009000200b4015804f009a030c0698215089217f41fb82290b1a100c0f193df05520c8c24e8ac70a990fde22b80d30fe6081c11283f68893002428b849b05520ee42018b1f1a1617dc20f82610cf22b1c30b854b0c9d08560618001005a0134027802b078a002458c82d30b1e21440f18207044a08741fb865d07fa08540ba884d15950fde2a580d3002e115c238886d11ee243c47d883d151209bc1fb861281870004016804d009e030c34185ef0b1e32849b1870d0cf9030e00484490c961af4176849b0552030c59444498012145c537867b16d6030c154865d093a0bb606a85f502d1030e1dd83fd042a33aa016c0090a2e030c1768a6f0fbe05a48d1849b055200b433f8143883e01042c18450805b002406182ed0fbe05a48d1849b0552005c0a1802d0bde0b3c2a68245063605d441884490c8e2c9c750933103a63a4a418c00107fe2b5c03c47df81860bb400b8143005a072c00085170ff21f7c2f785f30ffe153496e80d50cfa4f7c2e2819307fe32bc79c839115a22a6445447df801200b40e587f901860bb453780170286000428b867b0cfe0c043ef8c7d0bea1974020882f87fe100c1c847df8a961ffc30b8dfe85db00b41e2800901a61f7c41782ed08ae1fcc00e8caf150a402c0ed8fe88fe7005c1db85470fe61b2e0de8292876f098424e86ca85db20bc3ef80d3002e002424d82a905da11641a683b70ffe0984365c86b0ca10bb6004849b055220bc3ef80d3005a072c06180170a2e1fe43ff82610bda06e42a586cb0c2e19ec33c8d9d05da0102417c0d3018600240008517105e126c15483ff08060e441a6804108b220c42fb869927e62c0c34048318012145c000849b0552100c1ff8391008217b433f867905e631f2417c02d01a6115c45a46c78d8e23d23efc0c30fbd1fce00b805d0a9a0f0e2388abc805b030c01683c30fbf0c740bc470981a60aa41fe87b10fee315c488402d805a030c00b83c500122474490883f113a3064137849707f21c243ef814311de085c3f980b723464c7424d81930552100c3ff854b16751fce477892102d2399c06289290be21534499853d13211c2600b87f90e1223bc0a180d311551c263fc856f107e24841fc849704de30640048217110205a405b91a3263a03d424d81930e120aa43f98403192224c23fcc0090a2e1a5c00e924d0b26126c5e947df81a62c3c73343c3805a030c00b80090a2e07941e181e116d2034c18c83230d3606e433d87df1e4e2e5c3238e268fbf002463e878a805b030c00b82d7078a194c43c887f106a2194016886f03ca15bc1e1887704d60ae43fc81e116d20c8c34d887b0372224c16d886d0d821f7c10b93f48ff3081c112821d045221b45e687f9111d0f0e0f280010596078418e9281043a19f41148175003a315c03c844d266d00b641a8865002e00b40a1886d0c8e20ca0a1c28700ba06e4940867d0be2468a016c83510ca00b410981cb10fe0fe400b82d710ee2214323886d028606e418d832304c205d49f9889100ae21ec36180890db61daa0a1c325043e4fcc0758f228187005c1e280090212050c130849d0552192c06980c310f220d4432887704d60ae441781cb042600b4442864710da11a40dc81bd043e223c192853110e61b141718c55049a115c2b985ed078520be06181430c96034c004849d10de20bc0f286bd0d2e2442061c1430c96034c004849d002e030c41786bd106224442f684571119244613080170ca222ac58c8ac70a9522ae00b892112363064520488d8d2e18d40f281bd27d623ba418c009093a09847f893b708fd20be004882d860231f2325c00904c2192c2f782430d7a0c6463e40c384c2005c06189651142211402588328d634b340a040c381a6005c35888850016030c41b46b18186229a0a1c109002e194c412882d106201741168323050e07840698881028621fc45380c312c9050e3298109104a20b4418801700ba0a1c116832303c222040a1889110be22dc4178975042644720a1c3c5002e194c0848825105a20c402e8269050e06f4298822d0646078444088ab01a60b5c3618495110a244441a86b110ee084c194887b0252223489f8895109a050c2ef88929223002c41b88450187030c45aceed1fd6074c80248ab90f2211c451896101862e6a442ce891d42074c71d488181a6005c4908b0f1832399a418c01711f621b441e889b001620cc477883103c920ce0168e3a9063) (ReplayFast.packedGroup 6 0x164416981e1044a0cac0168c350856021c00080750032152c3288587164e041c5c6893f10820034759410789aa396a043c02d000219bc336813280cf07942158590805b019c0bb802d0012041c1b08087098611f2083c02d010e019c1e28009093a041c261813c827f1c1438592a3101e04fc45088b722e222ba09ed37516521882083c06702ed00b60338177005a019c2008087098a0f8a04cc9bd13fa2e544b68a010a6e138a04ac2a9093e0252043c0671652021a04ac0a5014608ac00d408780ce145c546868080cf00b404c8095027a019c023810680cf0024016806f00da021c04c8095093e1abc09e866f0cda0afc1808d1506c2140c1b6849d093612140008653071a151c2a685b9163201742fd8053064605440848067110e03ac5dd40678bf6145c0008395030a0fdc03389d287ef10bc7a780ef018e3abc75683cf12d5019e4f189fb00ce28021c6c02d00de145c0008099027a19b41ca8009010e127c04a86af0a060db424d81bd071a23ec480890511fe24341a1837d23690e360048087093e025435781bd078a00b4037806d0132024409e866f0cda0afc1808d1506c2140c24e849b0e4611c40b482cf1852078c2e280c31bce03bc22c42bfa4ba2c0a061cbcd018504f604a8009010e02641808d15093e126c016806f0002145c09e80d5057e0fdc0238a8b0cfd04f60048087093612742fa849f012a1abc04c83011a2a00b4037836102d20e3402e854d02790e360048087093a127c04a86af093617d40b483c5052606f42a38531005a024404c83011a2a140c1b684850ca62c0c15f84570b8209042b789568483090415d82b9117109067a784e2812b002404380990602345424f849d09361214281802d00de000428b80950bea090461e830903ca089c2cd8b69000e006c19182cb0ade035433f81bb08ae14c42a3895719ee0e4449184c902120fbc52588b9116e177c80d42418012021c24d849d012a17d404c83011a2a140c1b6849f071a0c8c67481690fd209021c6c009010e126c24e809501320c0468a850306da127c12082bf02a509062fa80d505da14d204ac009010e02641808d15005a01bc1b0850306da127c24e849b0002145c336839504820e34215857304aa08ac04a854d15aa3a844428d931fb915ce16a82cf0d32035429ac457036510ae1698308871b12ec89c9149228a3c648768c310736074c59b89250d360c22120c02d0012021c2818099093e126c19580a900360a1c3f48107909a2c0a04cc02d00de01b4565802d013202540478009010e127c00d850306da126c2e185c1036e007467481690fd2115c08384bb19ee14d40d9c8b51e9e24a2083c0990012021c24f801b005a145c28180950b8606dc2e081070cf619e42cb82f31445041e28b8001005a01bc1c88009010e126c04c80950a06170400e849f0036170c0db8ce902d2023c3f4845706da2c648078eed202622d41cd8924813300b4037806d0012021c281849f093a126c0008acb045e169c2e1854d0b72017406b8aab17ce2c647f98052810f00b4036806f0552101c565802d055201b40d880970126026404340c381d644e2043c02d00120aa4203830118fa151c0de83c508fa2c0c9db84c3010e030c2d287a70525030e19183090212101c2a381bd080a0d340048653109a2efc0618ce7188e244c24a88148187101c20285170b2a151c0de834d0186041c0b3889b11fe00cc47741678a8e2c9c120803a820f101c2a381bd080a15cc2bb928b1656168c4ed40c38a8e06f4061857302ce003c99840c38a8e06f43158cb31ea9021e0008255065e10ac098402d878a00240008517005a127c15483e9010e030c0838057036211f4240862106022c0c9db8831071a01e41fe81b3051a1bfc0de81bb02aa02dc0038225009e213418885950753064c31c41b3819e0424004849f0002145c3298019020a16941958323009e21340f08597156a06cc0c98bbf150216cc3b1893510790e3622e860f06562a1a083c087001200b424f83c50b022ca457740c3810e0024016849f055200042a3854d07fe0d84307847d00f21602043c009005a127c15483e90002145c13083730af6001c3e280190186041c2f7838d02ee05e46d78057183e06c418c831d05fa1a041fe83d9090206ec02085310c6a036435281530ade00ac043885b10c616844204087810e2f9437b89c513fa276c3cd83a8889321145f28972871b0024016849f0186041c2f78373003215ec1308517181e03642f69057036a0cbc34084c308fa4c7c22840c386021b2c30b8480805b002428b802d01861e9c1c6864b0bde29bc22447a7859a03440a881690be60afa1c6c017018616e40de8bf3005a0b34000838d06360c741808245003a32a4428805127be0f766c98cb31d650e3600b80c30b7206f45f9838d07b91b2e15481b102f90f7696e82a9037a364c75988fb19664e6c6eb438da5ba005c06185b9037a2fcc11983dd071a17d43418eb51d56364c7508e8903aa23ec48285590686333a2dcd2a9261911662388b27015e3b2a1c6c02d01864f341c643dd805a030c1668017003a4a0412292a91032140c2e14215802e2062061c02d078a002406182d5042a303c180845901ae1fa441685fb0d4a374c1ee86cb05510f7600b83dd0b720a4c386c5470f811b2e8068301002e140c0d784770c1e)) (q (ReplayFast.packedGroup 6 0xd0c062900e82cb01241a68045044e31dc053840119e20d840b2893f128a10ec12c88f10a96041c0d68a0c84b306f456382610a8d05961b0816504b209ec1b583079f1207d47ca427b9f1607d47cb4259938a168c4dc4041805a000402081ed042b01d412341659ca207d472740bb827a2e3489e40418012010424f80170a06127424d8485021e00ac05d8225037a2b1c9a7854706362c642e08ad712b615bc420893f129221cc49c800b15b102ee2a680bb043a170c10a413d964e32ca05dcbf3108224fc4a4895910e623c410b83f904f602ec98e4089927e256429e88f0808300b40008165008207b45c680751ef207d47bb404182ca00240208b19011204f42a382d30a9608940f18261158e001c2b782a907fa0fa40d183c90a62043c015845b04b2080428f910b113243b20b2c00900822c64044813d0a8e0b4c2a5822503c61a5c36682611e4e043c0ef8ac7002e001c00082a907fa013c0d181cb02c909664aa88411286083c1f9871717d1059615483fd005a000428b81650e7e1a04178829f00ea32b41f380cd06a6081c123c30b04b1081e46289551082257c49f8943129213dc362848f060d059600482a9079200b422d84a90ce60c0c0f68201074e147c0b28899238646040eec55d10e1059689c91490abe06545718384827b010458c802d000201dc1008acb0112010458c8009055210242a3858f10a231f2044c247011200646ee408980820b4c58c810f005620f4044821d027a078a044c90f07f6086c01688bd11e2016404486f50dc6161c337866d11f22434275811b196904f60208b19121e20f401688bd021e00ac004856f03ba1a5c09e88f11612080418d80570ca22ed209ec90f107a01645f28019076e32ca020c10f005600b40008653055204f42018cf507fe013c03b82d103c615bc2da8201040e010418d87c107ee2e6415d88d9122a23fc48988fb1202059436084951d210aee0008077040205dc26a898282cb22f441e88f1122a23fc47c820d00b20ad467c4041827a043c00082a90806013c1688207005a0ffc03b8cf503c608042da856f06c200ac00485170ca6077c25e81bb1732010417a86b30cfe11ec2618165117a20f4478891511fe23d41068059057633e20b2c00100ee08041c64041821e000467a81bb173200b403b82010a2e0e44004867902ca010426f838d82ee1354672838c89bf043c000804f05a2078c2b7802d1429081e154810f0002100c67a81e30b6a145c1ff83910012098446a86510c2e0074a0a80410cf104f6154810f005a0024000813d10a2081c1fe807714ea137c63e8aca89bf0ff466f8309048f08943e081ba840f043c09e885105520fa4015802d00120004329804f05a2078c103832b044a08741fb8c7d097a091a1fbc5170cf22c5433d424787ee000403a854909be14d42b8824713ba14e47d3457180f6239c50f885b12e628840c082e904f6022415d8c6a848f091c4bb89750ae214e47e342479f4e14e442f8247145114d649c895512b62104123894289bf2e3449c895512b6250c4ac893f164e137c2b88b2287ef22f441e88f1122a23fc48788f500b2091e15d857119f104f628b856b0b21043e09e8009021e14d41238c7b07ed14d6087813d03ca163c01680090002145c29a83fd04520e1c33c867f05ea1aec584807508b1043e0f2813d0b1e145c5c592c1021e19fa29ac001005a01dc100813d03ca163c2c680090a2e152c1848261093a1944327801d0c2e17c4087867888b30ff4215c3e5078711dc154430980321524000807502ee10ac5ac422986da0f02087c00903ca04f411483c30b360c7435d861d18fa00b416883090002087403a92cb02120894103858d0ca6240c2628ad300321524000807506c222fc430810f0b4623c4215cb27020d0f0e0f2813d0b1e145c33c89030cf508a611483c3027a07942c783f7085600642c6802d00020aa43d883ad00ee080422c8b69063a499c09686751595116601680090002145c33f812b00820364080442b83ca04f42c7858d0012145c1468b8b044a19ec0f081bb063231f42a343f79afa04f21e1c13d04520f0c6be8016878704f40f2858f0b1a002428b8247103e0984563854b0ca2193c99b801d0c2e0d8433c841f08f90b7e5f98d928453079409e858d0012140c24d849d093e03642a38457045230f40de83c28453402400b8323061104f60f281cb001204f458c822907d62da42cd831906460b2c58482df080e169c154865d19a6127c00d845703460f167fc8fdd20090b7e28b867b0cfe00b4004800100ea0b7c1c887b105520f9423b86ba85bf00b4000812b0012010400e8f2701b22d6c00b845700ba2fcc733413d83ca145c2c882d303c20cac2158c57001204f4154865d093a127c3fb82bf99d2312a09ec1e518ae145c2c882d303c24a041128207063a00b461a8001085601d40e58503027a499c0a98019057e0f141fb845905be2e3442042df805a043c2b781870a6a0b7c02c889f1272255415c8273049a14ec49f4535805a194c47388c911b61b143848329033e233222cc53508b22e3446245359072043441b4459821a2aba1fbc8cf1092016449e43c5844a394c2a584d4871b3db472581a91ed50afe45e883d11e223fc48788f511f2226c02c82af021a138401787ee82ef043c5c68944827b140c0f28c570a2e) (q (ReplayFast.packedGroup 6 0x230402c883e842b10040008214866f02ec00480990a2e010412082bf0802005c14683ff0b2a140c1f48007005a19440dd831d064a087c0a98c4b0d4a189c6e180cd07ee0f9c35d83530bfe0cdc123893f12b214dc4aa43f3923221040188942866f3e9c5c6893b127e25244ac848f04e2202215fc2a90936127424f801704560afc0dd8323050e31fc62542bf8a8e06dc2e08ce926d2165a05dc009013202ec062c019003610047c740bb8012026419b80bb093a194415483ff0a9502ee0048099066e0afc1208041005a000428b854d07e6116403a80c5059a0b5455a859726ce02ea062c2410132010401681531b86031222cc2410132010428b87db03fe165421dc3190d4a09421f9c0090132153419b82bf04820d34020802d0a2e0c7419281531896370c06282010fb6165409e86a507ee2d141c681b10c3203341f9876310422edc4da803112410fce47d88ef120a20f447f8915006216621c6c2a908ee0f7a15fc401055202a424d849f064a0afa19bc24101320104016831b06560c8c13081ff02a6370c5af80c58a9a000428b807507c60ffc2c18595027a03143528fa7171a2ad2120c009013200b400083fd06da0aa424d849d093e090419b940707820e1c98a8ce901ae0cac14392a90b86006c5824337848200b4004809907fa0aa424f849d0936011c00b833719d2081402e8bf30a9a2904464896111ea21dc06e8de6866f00b4000831b06562fac1f94241805a002404c83fd0552127c24e849b090a0db402080010ca603540b48457070a0cdc09593b7025a19cc1c383e304520efc9be86af0ade0cbc0de85310482255a19bc00901320ff4154849f070a126c06a816908ae0db40208001066e0f0428581b2866f00241fe82a9093a126c02080010a2e0134115838d06360c8c15083f3011e06f42a385c11fe60ed433f83df066e4b1a1f9c00915a611641c383b50d76301a1c6c22b07fa01740dd808f0a8e2b4c52b85c11fe642ba1c2c49b093e03540b48457093a116c00d854d035e0e3480d4099808200b400480010a2e0264100889700ee0c6418d831d05e20bfc12882450d021a940d682a906da197424e849f021e33a428584c302a2115c1c284bb1fe6023c2a3805d078b11c4665813d164a23d21c2c2a9093e115c00080530152006c0d18267916a0f120d6c40726fd0316166926e813302646a9838481330004016807d013206b40bb8407045e1f0c06285c0835b0004016807d00823dec1238f93123207540e98fa91dae0316a07830a813306b404c8acb000200b403e80410a2e3dec1238f711f26031448c88c5023607544a88fa90cda164a062c9ab127a168c4cf4099835a00b4004817708760264130849d1e4e1944181854b0456095204cc43b001200b40bb8361000201f4020851707e608ac04c86a50b2a1014052940f028902660168009008206b40bb843b07e608ac2a381bb050e03140de801306360d84000807d0a2e194c2c9867b0d76125404c8405013a0e4454888610b5e2c4a04cc2a906da1974242847501ae054404c82671e9d12561b084950552197423a80d702a22c941338cd8892b101404e815309290fce2a3836102ee000403e8517027a0fcc062926f02d24a0400d8c431a364e245c68a3f279a24fc478928b02cd10ee00481ad005a05dc1b0800100fa010428b8319064a0c8c21d82cf059a164c33d8c7d0a8e06ec24a84050552127c62144958002014c5c68919128a0f54786443b864600240168041018a10ec7938aca88770c8c1928547037604f41f9cb8d1b0644420d6c1ad070b0004016807d06170d840a241ad8012000428b850b07220e5433a810f17a62b2a087c49d0c424dd2062c93912d6017c4644049919a260402f893a8083043c02080450092089c004834d018a02740d6830b070a402400d8323050e078c1f980d30f16336a1f9c385018a06b48048041044e0c8c0f1810f0092145c6e080c5070a006c0d690090502043c0208045013a0c2c004845b01aa0a1c22b82a90bf6406c1c6862108ee089c19181e3011e4b9433683e5100e05121c6d01d202e3fac7e987371ff10e160878041018a02747c7800886174f8c00441ad821e0104062809d001206b49f18546835b14c40878041018a023c04e8049069a0114113800916320aa424d849d093e334c17685fb08ae08042e0856f12ae06b41f2847319b2320c5c68f4f129106b60878041018a023c02480010a2e0d841c88145969a091c4a240c5818a0514563825906362b5a0a2c10f008203141008093001205140b2d3e30a9905160878041018a2a7c100809306c201241a68045044e002428c851726da2c2418c831b10a20bfc128856f0d2e0edc95b865d027a03641548b97093e115c5e58d2d13fd0316087804100920d3411380c518ee029c0b282590a9610041b08b8d127e255447883710a7600ec2728d92818b043c02080450092089c015802d0012194c58e82a90936127424f80d5035a05142a680c508e2115c176816914fe2c6462b40c581aa0d3444d890510da23ec47f80c5068609ea0a2c49f0936035424e8485069a06f4563934f04b214c422b8b190b82248c2b7895704f605144e487c7139509ee13d8ffa828b248c55482b9028a138c3898343259e45c44ee427b83ea401a0d6c04501aa01241a681cb1a7a250c49f894910e6) (ReplayFast.packedGroup 6 0x24845db883e86a3152c00c800100a23c341db8351121e23ec41e88ff1c0e0dbc0188be486a30d343158a7d06a10ede1a6854b0032000402884ed06a216dc2ba885a86a30d3428b887d176e213a197c32f036709040b28033008200b400082a90ff206cc20280190a9601dc15d820111e106ce00081b300fa01dc0d88897012e024c17f8711069a145c000839106a224044f689cf0aea0e1653e862a86a30d341a889db0b3e27821a8cf0d0a960d4457e857515a227141d0803a86a329f45e741b38a2e00041c8820103662462197c24102ca00cc020802d0002145c15487f9080e2e3c2018077069a0e44100825086173b440e981d51dbd09ee4778921020e13545064251800201444788919128616dc420416582ca09060f6802d05522c74123419f83a6076c7ce41658066010401680090002145c0b2819f0a160aa43fc8241105e2552120c2a9163a000448c81a30b5a09044a2933708020f5c1a689431082014423d85750062058c349424187921af20cfc04102ca2464019802d05521fe458e819f080a101c20081b3928625544a283610aea06cc1ea83d3240906ce0d98f82833f2c7448c819f15a625140bb836103663dfc1e78f7c836706cc7cb81d51f6906ce64c81d5079e3e620cfc841123200040288943069a21620b2c033005a002400085170402087c10a81ff063609440dd8697055206c404b80771c2a12020a9c91b10de031c494414d830206144344087810e33b42ee897482870bc4680411389364652064c42526e9028636086c31451026633788f8812315dc5898a3f15f23ce2043c5e319d9015620083fd07fe160a019c09100aa00cc14182810012021c366800900360aa432e80d7035e098a048c05506560c6c0ff803305060a0419180090d9a010401685170036153458e80910d4a06b404c859507fe0aec12388f0813316241fe8308812300b402a832b063607fc58e800900661b34140854d0506006c2818323174a021c02080010a2e0fdc33d80d319de0a84050808108aa115c53984710d8d01560048033174a2ab401980410012145c048825505de19ec34086a500aa02640648d1b06c20ff41ff85948193140c04380410012000420f84c319d203640a98cc1033d0266154865d093e33a202ac0910a2e00cc12a82ef0cf61a9434082f7010e00243668041005a02640a88c4b098a03242ca8055080e4db42a681b9011e0f8c18540c98002162402383bb0a8e01d40dd83e30611026660886cd000204ac06484570132162496e8547037640241e240c98286197204cc00100a6304422b835101320aa413184750365026628b800100a606b40b24091998600ca043c0090a2e4a0413f825f0caa091430e82cf0cf500ce020800900020264120803300a2014c20082a90936127c04383e31b86024406b8ce925020a1c62140918012054452283190a220fda043c0090132010400082410066014420082a9093e127402986af010e0c6419182cd05aa053402e83f7035e1aea043c0330012026402080010482014420082a9093e1abc04880bb005a12740298517010e095413d81690b720a1c05b8147184e03242ca813d01864f8435d85ff0226379c52e88d301ba25f2089c8f7117a244c06e811284f702640208001048200cc02880bb005a002420082a9093e127424d8053069a035c1498151037a370c9db8531071a1aec103823118c609ec15fc2370eb509ee1a68f4e846324a44a488dd130a221c5008a05056e082417286070d86056a103c8c912c225b443b80dd085d021e019800901320104000824100a21004154849f0d5e024405d802d093a126c029851706360914674805d02a2153419793b7184e0c0c0618595010e4fbc39440bb80e20802019c03301764a0422c81ff25524bea05dc0090082026412080bb0066081c1a6802d0002145c06980d9093e1144154841f01020ffc2ca82310cfe1a0435282ff166108c61788b310541081e5788193069a145c0b4816519b6115c24f82a9040e0ffc1d3896d0b2a2eb44b48ad11829081e79d82371e1105960c98eec806702ec0048099048201040168165000e081c154849b093a127c669816908ae3bb41a6823104f60afc5528385068600cc490438582d225a42a289dc857f2aa445342319232227c0198942840f145c1f4840107fe2c740c98595040e246444f89551082250c27085010aea02dc58981691271081e5c68ed303ea3b520b2c0bb0482002404c8041040e05941c282a908020ffc1184165857e0ffc0b28c26857f145c2ca854b076e0afc09e840103263cda19bc1d50fa50afe15480a9093e1ffa103c0bb04820264020802d000213e40de819300ea081c8b781b904c20a1c2a380d307fe167422b8eec840f00b4000824101760104004834d0a2e194c18e8325065608b4940805d0b2a12743268f270d4a0aa42ff867b07d20a840848081177e114457389230cee11aa05dc24100120264020802d0002145c05d820709f206f410a8075057e01740dc8f2708d20c7419283f70b2a1a9215fc32304c2054c2a38dc307fe0f8a10ac21f1a9206e2103c0bb0482026402080090a2e0afc1ff8595066e06d4103843b03fd081e00480bb0132145c0208241057e100400b828d07fe0cdc2a38f270a06001c016800100ea055425d8353042a081a25dc00900020f9c285847c892b)))) (q (q (ReplayFast.packedGroup 6 0x1f1611b89628f8705a400482490e2e03b44b147bf8012424c3df84cf147e3c2a3dfc7710012092484990f7181244323d3c771001209247f08c0920091dee056901e8ee300243b2d0d3016241da3b1d18923e60a6486646df80461b7a3adc56926711d361ec82a88e77101c03c473783c6327c0f247239cb23a6c0f98ea68e333f143428fc28e2f46048628299239d1c4e03780168e133b1407790248e0b48ac9c646f588e61bd237dc31b03711b460ea86d08deb0eac1a646cd801228ca365c02727411b1e38c81408d7b0e5c0b045838f32160a152c479054a2c2a35dcb2900651ace05990408d3702c483646998ee20d1a349d17f0532430a33cc237221d19de05790188ceb41b405890c88cdf3a8472981f31d2919b67588669816639da185d051016242820cfc30b1daa067c7bc464b816a434231cc1d3073618e498046459c22353c8a046398e961d14373872f24d200d41a3800d032918ae00d80a88c4f074c7c941eb8a5215740f5461da2ca12cc8ad46198356386230ac5cd0ac21f52309c1ab0a4607cc39946018abe1cca2f1c0d1189516de77a80b11e0516ce28e8c028b4f155c91d839926b516961ea92e104dd142e014850a8b3f4eb4335859d88b612a46d4459987363754630458f8a5e34a22c1c77b1875160625185a48aeb0bc48974573893a35f22b8c8f311e200122a4c33b25d9151624b80f082df13d40b7448d892e12345ba4539804a01f229acfcd242a0f4490d4519880a028a271c31d09c51446010927289f30cf459944f7879e2e1a276cb2f09cb131c0994421887e11d421044e384564dc226fc49f0d5d12d625a91e50972474225ac4b5096e476a26ac5cb0ba247da25dc54d233e151a183c30703f244ea255c6351b66383a249c1fb191911ee109803119f111ae57a8f22868b0da41a293f12589116624986fa88ab113498c443b8b8e21d20a2c3e702890fde1ff8ba087c7157492743c587a636920b0c56102c10ede2018efe82470fe409140878852021a085c2c102150dc62ac8dde861b15649934305891a3d62174c5d10cd109ce2148b4e84df157c62e42358942415a102c3050619073e2e68614836718d42fa82cf1c2105ee0f28225278505960ea872d0e9606540cc81c70c0209cc105823505ba1d92083c39903aa492c91d84ab0eee1dec3a487d724fe071c300857f032a066416e820b056a1a4413993f48083149c3f840338c4a48dc310402d880a4b741df4009801200cc083849b093a17ec0168315005a06cc0198009020e127424d85fb00821fe4281849f0c8a02ec54f805d17e6059205dc0bb002d05962dc805d02c900b60d980330012041c24e849b0bea1a642fd80410ff2140c1b6849f090a000428b802d12322564439893f04fa05ec4a183bf078e0e1c01581cf048602dc4db884107f2084c30941cf927e21cc14392a9003623c4044800f02cd05ee0048107005a24fc24f88730936252424e80330bf6140c1b6834302f6081414392a9003629c4478417b8012041c24d802d1292136449f8343093e21cc24e895904fa00cc2e980b70c8a05ec003800f00ba23c2016c1b300660024083849d0936127c2fd80410ff200b4143805d002e4024115939481330534434887f110e2a8444a8853110501ee02383c6807709bc13e8992805b00b40048107093e053424e84850066174c020854d003600ec23b8a6d04c6082404c807b027a377445e891310da23dc174827d0c6603744089063209a07449a4416796ba3a4a04cc1070012010424e854d00661fe428185bc80770024083849d0a9a00b424f814d0066126c2fa80410ff2121428185d30b7a01ec09e803b117a23bc489886d05d2082413e863310224d242c382b1013100ee0838503001212742a6803300821fe42de813d093e006c01d892114ba21ba01dc20b0012041c24e813d093e006c2a6803300821fe4281836d076e059c01d8371039e075474343b78012041c24e807b005a127c0a68033093617d424285d311a627144e4887f05d2168413e8633139a204433793490562266a0e7c03b09ca0dc20d9c0330012041c24e80410ff2140c1b6849f06c2073c1db81b300362e342a6891912b221cc49f8a1911e106ce004802d0082041c01987f9093a126c2fd81b30a060a1c11581bb22e6151a1dbc1cf00ae08021a8c0b120a1073e004802d0082041c01987f9093a126c2fd85f50d0606cc281849f039e0cbe8cc854683af02c47b041cf84660db422d81cf00360a1c80441cf86c200040de832f00fa07b459f807b027a073c9078ecd22f61d3489941cf837a0d840e788ef124224a4437803b06e20d0c007926b1d0d073e1b0835122523a4c8799101223e075c0e7836b11a626e443f873b09ea30121a8c1d52272466c3a68ea8865f06f463b827b027a3e6c7e381d51f0106ce1b0850306da127c24e800100ee005c2dc81bd17e606cc0bb827b1cba39440ea8e4c836712742dc81bd0a06059659f83dc820f00b4083805702ca06cc1548407040205da120c9cf11ae016c42741b383660596083805704820594019804100020aa43fc840107fe0ff40288019040223c448c894312aa21042ba80310c55041e12081650066010419782a90ff20ffc2a5840100320d4410088f112aa24fc29d810686a30ff41a683ff0a96100400c800100a20f6428f835111de) (q (ReplayFast.packedGroup 6 0x11cc24e871704c60eb43fb87db06d22c9c4e6897d13922264256c60722a50eb62a680bb042906c63b881810012132c20f92dd0d26043408a80010a2e0e441b08717036225144af893f0cb20da44ad87f706ee1274154840315810dde2a38589097506c600481810002045428b839106c21c5c1cb87710996107c96e869308b6314c0d843578c0e41d20d8c181022a0ddc08687710012132c20f80010a2e0e440d882a9093a4c5c1b08717072e1fdc2a3854d0b5a068c1ab83b50ec6155466381d522723a94705873286af0604154849d0fee151c7c780090996107c96e83c72346501c2b78589062a17d4125895683630024000851707220ebc1d6840308d607943b181db0e2104361bb8181022a1dc400480010a2e132c1ab841f25ba1a4c256839106c21c5c0869131262e11d430b81b119be0da43fb410d8002045428b818106ae1dc400484cb083e4b7434984ad07222c0c27e88c5095e42c47c9810d02ee227c2028047012912be3b881810012132c1ab841f25ba1a4c2568001022a145c1c883610e2e24fc1b58b0309fa252414c82971ee205dc20280950ae6011c7c78959113e1ff443944ad8012132c20f9161190a10364a18949068624fa1abc1810012132c08a87710002145c1b1871706fe0e446428b01129a0d3449f840d0d260da41ab85630532432c85084ad09f60aa41ff86b5247e058c3e685c9219d12b64a687b5207110368588009190a2c0408b88c486ff00240c084cb06c61c5c1bb8115070e0dfc3de850703621d8c23581e503b635da1bfc00908460d8c38b8d21087e05a412592a0836300243de85070ec611ac0f2929883031dc40048249081a269c2568299022a0dfc1b181b1140e06048c2846320b912b60048249081a269c1bb81150a2e00041c98771216212c449785e5143619642568a1c881b00241248771022a0dfc1b181b10302145c0008393072e12bc25c85631346192c0f68c851366198432b89b10bca247c25b90c92126428420681d303aa14bc6228f03219a0ef486144b78ac612dc5d4914b0e9214bc3e7464b897204540c084af0ee20024124893d0c9612dc0fa914a8c9712e4004824906fe268c08a818106c606c43f990c8897304540c084af0a2e00041c9877106ee199432f84b1097212b625687688973002451785e5126d12c600481d303aa11ac4038762895f1dc485884b7230912b61bf81150302002435a86b91c360c6418d82fb0602128431b84a5048a33a496e824b040d0dfe08a80010a2e30bc3b88009049212b40d8834f07860dfa256c5170002045439f849f093a0e54617836d08b606041e487710012092425690c92162428489585630a5e48e2256c4ad134e0a643fc44ad800212dc25784b1236e461414c899b135e01a41b280b1015a206a0d8c11503021dc40048249218a1c5c8e284b7134d06060008517232504563b88009049204540c084b90fbe06c451a84ad218a30248c044ad884a126c0048b0b0a3e0dfe35a82470402257c4a88665127906c63ef84b903021dc400482490fde269c38b837f0362196a1bfc77109721fbc08a87df0f4e270c0c080090492269c38b881f079212b41b683c305521a4c917849b13f60d0c1bf87950f9e14b432591e28f4f060400482490fbe269c1b187168cb7091c100895089730604004865b099a20420c0c181081f431c1e6c0b120d5060608a8009079a28d4266842509360aa41fe834d07fe1004214845b07921dc42568249103e14bc1ae877d0f02491c3a48795184642c48618bab168e4c8491d8181073621244d5929717c90f363b880090492133c32d87ff0012133c3b8865b0fde207c2978115079212b4864912b24b104563b884ad001209243d38115099e196c40f87ef097214bc4f583cb079a1ffc6af8d5b219244ac3e88513252249843d18783073620542078b40902b0d543cf841c8cb700242678249218e196c25a89a689731dc400482490fde20544d341158ee2002412487df022a204440c89a709720d84862481f8ee2002412490a1181244e240cc009102b0d8438b4811801209248a491c30cb62c2c835826323b2095c4bd41158fbe1e9c213845b084a10a408a818113d60f3c32dc771218e0a648c141818ee212b433388110a5e144c622878306ba0df408e90c6822b1f7c21284290f4e1dc425680090492267c4d38115030112b62b1856123050606408852f0ee21f3c622874906fa431c6399182822b002412489a7084a10a4213845b0ee200042e486610cb626cc4d88b030c0619748bc897b07d20b9428783670302431c8eb8115170a291445241818302139c1e884ad0972357c60b48118ee2452425c90a08fef1dc48c3829921951efe4cf89f70cb227ca0a2c07d02891e9e3d387710012092486191b50f7e45fa3f4d3fd2295092e1bb877117da0a643f4824a86ef00241bb40df82d200044b19179134601a406f87c590563f4a3dfc4cd18111e9e3b8800904921efc3ef87c50f4e1fdc3ffcc090ff302d48c247f78fe243223f9c46320711fc605990388fdf12cc25c90c88f4f1dc40048a3f25ba19ac3d381690fde1fc44b8865f12ee1a7c3dd8f148fe31e9c3b88009049208dc8c58c09219d1fbe3b880090492269c4b184b90fd308dc86747c58ee2002412490c723060a644d384b5147e19ac80981690f8a475a3efc0090999) (ReplayFast.packedGroup 6 0x5cc094811f12aa006442082a312a2227c56e828d07660ab4627465781be0024000851700e601c400b8019093e0a3437f821f03760aa43a6847d090207fc1ff83fd06320bc40b1899d0256144412286a10b3630d40488962874b17940048055074a140c1ed84010902195c64282150c420dcc5f98eac8caf002449e893f10824f3c7568373001621ca1d2c05500120aa424f83a50cae0d3c239864b098e1a4c49f887312763984007800b11e2210411593a503711a4e00480731a49195e154849b093e12742f28693127a01c432b46938552126c1d28483084a127c24e836d00aa037c09381130d2606f4354807105e21ab2354c93f10e624ec6b382570e111a4e2dc83ad0bf603b449c43a58552127402a85e50012188464293cf1279015600482630a82186c02a83c3074a0bbc15186398646097202ac3d907fe0f6c02a45e5852a192c31c8263155a186c32d869d074a0f641ff8055880201542a3825917e61a4a1d2c69d155a098c30d865b0012180c1548485093611d41d286a90bca0bdc1d686ad97e62b5c34946a984c617fc06f8001127e25644398075108209f40b983f900160974404828101110e9602b80df02120024000807100de02a449f895f118a2524985812b0056011c5de84c71286103438e837b07e213643cd83a48d3b2ab4131861b0cb617fc004860300ae037c08487130036005c40582810376100432e895910e6257c46285311b9a09f45de83350c61196e24f854105060aa404b83ff16f2006231cc2950c960f2431c849f05521d341ff83fd08020d3400490df239e46048e185290cb600640d186e10e661ce433392408cb70dcc0828ead0a8e0a3456a4639852a192c06f865b05521d341ff83fd08020d3400b8ead2302442c8d991c317e618e412c92f51e61196e14a864b20d2127424d865b127625f443c8071075a005c42387db037a002c349c13d1d81196e32b807100de21cc06e88c48caf005c7568bf3037a16e41d6893901ae17ec076464b81be00241a7851f07b611cc1e184c7093e098c985807300de1c4c49f8873127621040058e608bcb202c3104573859e0b34176450780020ffc39d44fd8012000435c8c85135912de58e82a8896307d48d3446ba446188c130863b0c6e4b748048ce902d20e1e00a820686ff35a4387888880d301a44cd800b1091099e99492e50485092e3da894c83032ab4356415188e239b473593d11cd1053e18e81158d722b2a086cd071301037e08682470302045400484cb04ce1d3427d815103020024265811504ce1d346908423087e05a48b082490002037c389806f0dbe053c125899d133601a4424896311fa2292125c15103020024265811504ce1d3469091610dbe053c211843f02d2092c2358969114200bc42240df82a2060400484cb022a099c3a68d21084610fc0b484a11c361ad4124826301be117c1258a8f20e9099e0a88181001204340f684cb0846045428b834f049200041c8807906fe10144cd899f13460aa41aa8d21087e1f0a0a8c10d03da060408a80090002132c20f8151070e099c03e8079080a35f47c7817906320c6c6aa8113048613f2133c247021908be058905c8363054c0f681c301d62684063896282a304540c080090996107c08683ab262e0aa4131847309f6000428b8391036207b412483e50d6a12c41178c270b8215340d184b700de0c0c0a892bb036e468ca0382550d3a05a41334151822a06040868009099606c40008517072212c40f683ab055211cc1f2822f184e153427d841f0b7206e406b832302a213f622b900503ea3fe225bc00126e2005c37d422f80020c741179370896304540c080090996107c08683ab262e1ad4000851707220aa423983e504c613ec0d881ed0492151c412806f060612c409e8b27037a4aec80491a3280e0a1c133c45704cd12c63b8800904921fdc8f586a913650eae28b83aa8363145c24e82a903620eae3658246836307b400083870ae601e4123410d822a002412480010a2e04340d883ab072212c424e87bd0a0e12da258c10d0012092400081150a2e0eac1c8899b135e13f43de82a90a0e100c66f81e51356247c29b84b1222113f60c081b10012132c124810d127a11d48988263136625ec30390d1016241d21d5c009049204340c081b10996107c4d092dd08b624f408a83c922c232141d3899d1366266c1549317068611cc24e9145236646fc57589ae83630024124810d127a060408a81b107560e9c26584b998820aa225bc1e5123e12c487b939d222512c6257918903b63c8a257c1d516190eae08680090492267c00081150a2e0e444d181b106c61dc44cd8355218a46045d4874b0e5e0eac21180b523890eae1cb842909420d2c1d591b283630024124810d127a32140048249021a268c49e8181022a187c3dc81b1074e132c15484231e2a13ec5d391bf13360eb492491cc8363268c1af899f239a0d544cd410d8362043400081150a2e0dfc1c8410d836204340c081150ee200248b084cb084612bc4af865912b612c425085ed05521a7c1ff875a896306c44a6810d0ee2187c41390d105324632257c771001206048b081150996108c1a6869306c61c5c1d382a909f63484250843f075a05a412587f706d225920d8c10d030204543b8800908b6132c20f92dd0d2606c41e49161081a0e9c154931709f6))) (q (ReplayFast.packedGroup 6 0x59c02a81ed00ae037c004851707d2140c1ec83fd07b6100468d8b1d002e05cc08186b9016e188410c865103762e14192822502424d1c2ca81930d460c442bb8f2b03ea3c7a10cc621016e10041fe83e9000e037c00085170a6206d431a8255193e052415583b304320b242ca8193062202442bb8448855710041fe80df00120004098841f232203643d882ab07522ac2114c0f102ce01540f6805701be002400085170a8208a424e861705521d3428f847d096e0ffc1fe840102e60edc0de81b9158e18d4192859500a2091435082a3156202444228b9312ee15dc4b189791236196423d43b78a962fcc75983171d2a07b40cd8586862f25f447b853b131d08a6078816700aa07b4310805d0a9a08a4171c3dd052f002428385c3063a1ae2114c16700ba15342a080f100aa07b451e8bf30c92100403783c3024605ac47d88bd01ba190c6b3416b801e379c06e88d28247153443f8891179a21b429e915d06d645aa078c16700aa015c32382a9090a127424f849b045201742a68123052e0b3c32482e301e2377443640f180ba19242a680df021200ec6ee8905117a03740b5871f0e0e03c405b80c725e623d2167c54d041718fc30e412382ce191c154849d0452017424f805500ae28f40378bf3059e0d4c31f88f7041625f44c988f70246211a167c49d00ba153424d849f01be120c21281210226054422b8243059e0bb214bc647062d0a4e0a582548453191c154849f02ce01540f680090e2618bc11486b5060508a618c82a9093a127c8048547003614c435780070936121402b80df02120bd411482190486174c2fa80b7076e026401d80f50e061c2c371880f0c6628b45de88e884530aa424d849f093a121402b80df0212002400080d70bf6312c350812d08ae0a4c20584c104521a4c01d80f5052e1c0c10b86e3177a265a317c6470552127c00d8167201206d429886af0e26001c24d849d090a015c06f800900021adc12a82ad0c5e0b0c16482c7025a115c149840b098208a449186570d27221c04380988caf037c084803b052e31bc10b88a28c5f191c154849f0e260c5e06f930b05260e9426083de852f000447488c911be23ac06387fa85270024241834f098d059e06f800106360c8c13086ad02ce12b432382a9093e126c389801b0d5e04ac14380d71895059e31782610a82059c4488879063601540f680090d6e191c44a82a90c0e126c4438293050e21dc2fd85e123e90a4e2a68bcd10da2d8c74f41678a820984191832b00aa07b406f80090002145c14b82930a9a18bc18b86470552126c32581131a1208fc31581e100ea2fcc090842509062e74536813d14c2059a325c47111ee093c07946478a060f6c2404317852e0c5a317c261063612b60048ca4862f02dc130854d063603cc25686210c5e34cc6b78317122518be730861d9b2623da256c31b06af002435c4317816e03cc00486b71cc2245c0778356852f1504130831b00aa07b400481bd050e14c42a385070d720aa431084850936035c079813b1cc2093c07781f520b9093e6f48fd282770c8c00482610bf61a843568269132625ec4b08997130a265415785e10cb2136c09d40f3a0a23a540778ff880ab0024127893f00aa03cc2a08873062e24ec14b861d063609844ac86b912be18842564297927e00042b88297001e127415483ff12aa152c29d8e9c8c3b06e4115884100163a5218bc263155a186c95a8297927e00042b8854d0112003c74e42538d5a1bba079c24f127e015c06f8109000e03cc3898873118a125c10b869d1275085e17280dd149218ba079c007049e015c06f8109093e1aa4154893d0d3a0ffc1fe8401127625544a1884100321b1410d8a55030e1bfc37b86db016e4a8c3b586291272032c44f405580aa116c1e488990346031422d83c900aa22640d18d95049e24fc2a0887301e6100403782a9118a127406e854d1bcd03ce0078497030a09b402b80df0012000403a884102e60fe410b808b0df21bf438380f304a63aec7508ca3062e0ab414b82a31279093e02a845b0792002464280710c3a365444c824f034600642a086471cc2188424e82a907fe152c6c9461d80e201541a9861d0a820eb45f98e94875b06f410f83ad0bcb09840dc45418a82179230ec07100e6002464280df0002145c32b801700320a5424f828d0dfe087c09582a90e9a120499b81bb25de14440a4831302aa0ffc2cd8e11186a1a8455885771e3a46ec1bac39b1e7101561ba805506da18741a791468c3b00242639147074b11cc28f436d80e6037c349930a80ab0dd406f8009127e0db402a893b0bca21cc30e851f07b60f0c9818ba7093a1ad41d2895912be3424303900320b603bc74f461da0a63a6406e800b118a01bc42045e58012127c1b981050a3e120418d8ca486db0dd41b6849f0a3e451a1b6c3750e261abc58e84b706da451c1d2c49b00120d3c2398229098e10344a8861d22b10dd600483a506ea0d3c28f83db08e60f0c981864b174e127424f93cb098e098c38986af0d2624ec462822912b221cc4af80dd0c0e10348404375874a001c2f2805701be04240048657127a24fc35488730e26125c25b88c5093a126c4ac894904fa1ab480485312796257c5de871f259e1c1c3c4863301ea10dc1ba46ad80124e92354c05701be0424004849f055212dc1ff83fd0802) (q (ReplayFast.packedGroup 6 0x5a452088f5141a259200ac01b06c6037c004800117e6100403780a9055204ac288814b1c36098431d84a10c6e090c00a8965009621da038c05500ae006c01c836301be0424048840100de0dfc0388de710da23dc45e848d042e02543118625097211ac19640958072242447d8363012a182448984b904b50256847836f210d01c601c8055012201bc1bf80710802015c00d83630a9a028404a86490972030c232875720e9030e4848889001e26fa04ac37f1cf639cc04a8bcc8143189431d832c812b39cc73a80df021218fc74088f712762624466846704f207c494383048123015400d803917e602842a6854b012a0ffc13080df001205cc35c809081432fcc02a803901be002400080a100ea05cc6f78bf30036082a050c055003600e40048c8500e61f6c312837f0c7e0c5c73f40558402015204ac37f1ced024615486250c82128431f8ce902d20236520896081132fcc00d89531cea39cc2458e4880ab01541ff808880ab006c02a8bf300720d8c2a588251d660984044850307fa193c1a6808d0122097417c866f049502463128b2906fd02365f9801b12a639ec9e88e78811300e489b405580720d8c20083e48073037c00480010a2e00e402a808d0552127424f849b0a9a006c0448a9f012a029c63b8d09063a0c941138aad0cfa04f40be82a3018617ec75981330d421924114859102d61ca2044c03900aa0234154849f003612742a68bf3104a1f6c759866f0111023602a8039147a037c00480010a060ffc1fe840102aa152c00c809117e6023402780a103ca1ec416981e1063a32aa046c055080228f401c850307fe0ff40aa809117e600642a583e901be002400080c50056051c64f92f5039603c404687b110a2078c0be8a7505460cac33e813320aa17f4206865114821c8c09e896907323b32046c009011a1a82078ce551d7a3a5c75188671d1502365f980190a96364c2e98bf3001223ec436890f11fe20f424b821b0686023448286f9174617b496788f5027a09dc48940c580aa100451e80390a060ffc1fe815501222fcc00c854b01be002400080a103ca166c16887b1063a312c0be82a30266131c20f80d70bde2092050cd9307ed024600c854b01be00240008517020a0dcc673810106360cac19186ad027a05f409585110b0207842fd85950d4204fc79c8ecd1f8e48648d69133260e47f202ac039147a037c00480010a2e0154050849f051a2ce415483ff07fa03140aa80f10a8e06ec18e8325044a05f415180510b2a04cc0958829098e0c4c2fc813f1e72024443e896913a6277c4ee89db091e136c3a9409194fa024448d40f1851a041400383fd07fe040c06f80f1062605240a3830f051a2ce400485170b2a20a42fe853f0a6206d412a82d9027e3ce457c815282ab0aa406f80010a2e0f5c600873e82a725fc4b48c1d13b6213c13582b7049904fe28b85950aee4c92078c3fd07fe0fa405b828d16722d9406c85ef25821ec431e40c5893e0aa406f800900020554957841f08fa0f5c26340a1807228f406f80090002145c05082a907fe0ff4200801725c606f412c854700a2165413081b9063a0c940be82a30d4604cc0958c4b018a107c9c986c8818b037c0be80010266151c13085170b2a01440048ce90c6a11fc35b84c1156215dc5618f39237629f424a840c814300e406f8503093a126c0508d0901ae0254143801700b90286062849b093a12142818055007228f406f810900120004078805d000e402400b80bb0a62151c04a802b0d6a081c546817d05b20c6412185fb0d42028495784570452014c4918b17027e15bc15583ee814302842fd80df0242323c023842509062dec1a9823102a606c45dd8949140a28044438985172a0824303815a836306c40758949018e24e2118d005049e03ac4be897f00760fc451342078012031424e80f100ba402435a80390a06005c04a802b036a14c405d80070936015451e813b05260c6412185fb0d420c4465b8c8f084a081c1188c63057e3d3a188c49b093a121406f81090012000409684570452248c349813f055700ec07a429381be0024000825507660b1c096805304531c6c2398b908277037c000812b06060a4a078c0c50936121428180550072002418d832b25ca0a1c0be86b701e2029c0de8531027618fc1238219927e21cc005884081e30c8c004849b093a0a1c2fd86a10002037c356812b18964b941958503147a145c00b81b7191e011c2cb85c507ca11cc1038b13048e4a2a062c503007211dc1f240558072098c556861b050206ec2a383ff085500e606f8009000201540f680c504c62ab4301861b04a617fc32d80f1050206e412e800700721c4c3578319096e4c2c0958485093611d45c88c4b016e33a42e98099102628b447489c9140221744ee40f1818a098c30d8aad0cb601540f680df000203c4154849b02ce09fc12e831902e6090c03a8d090c55059e24d801b01ae06ba078c54d00360ffc2008604818b08a40628229000e03c42ff816700aa07b402b80df0012000410c850708d236c49e982a90c4214c4242849f093611d435c87130d5e0e349e785c106320dec985812b0ade2e4462580b719d2174c155887f10f2224444382710c62203c44187a107450aae06f8109102623a410b8992843308a40b382190552127424f854720110866114800701e2) (ReplayFast.packedGroup 6 0x3cf40b89065181a413a062c0c501e30ff41548095001601a41468b39002a00e40048485094a13ec2518ccd01f2117c5c88ce3156626fc42b8a13141e27e44b78a0707f2061c35f849109a213a453440c5805e002c034828d167200e41b180df0002145c5b292f5023e049c0a38a6300ea0e4c9bc8102805f02540058069051a2ce400a803901be002400080c5005e2d9464f92f5028e304c112817b02064f6c2bd85fb037615bc242845f0d4214c45598a11141e25bc22987c6818b02540058069051a2ce400a803900120ff41548485094a13ec2518ccd01f2117c5c892dd19c62acc50385fb137e215c50989a313f21eac1fc8bfc805f005401c80950c4a002c034828d16720d8c1a680f1005e10a421180c5027a04044258847068618448df413d88ca265c4e68757068646fa080c2730c4a04043c7897c820313bc35f8baf0f120fd431283430202117c8df410186e646ac003853106f1031600a8039012a10a42118273001601a41468b390012145c43e897f109e26744f083f90c22061c5fe8ab313b20aa426383a70756250a017c0f1002a00e404a8625005e25fc3c789e0805f03c40058069051a2ce400a80df021200bc42588631092215424483f10d7e13bc06793db019a211405b8837055e060c27086b0805f02540058069051a005406f8109030e04044cb8a051366128c06793db019a0b6c1548979016e22ec1ff826b055e00bc2708a2519aa0312080c0f1002a00e404a8625001601a4146810109c21e3c09dc985114603349ed410181e213bc35f8095001601a414680df021204044be898510864f6c06692a3016e18a4451410181e2005401c80950c4a1e3a078c01500720254312800b00d20a3459c80df0212215c4c48a1313aa268c0c386bf05ce02844fc84a3019e4f6c154896f016e03341ff826b055e22c450584e1018b086c55b40a190ae26fc1fc89d5069a037c084800104e613641a180a1125608940bd92c103c2166c169856f12de22c44b38a1081431afc0c380090062084c1588f431e363d143559384812b002c034828d1672005401c836301be00240008263155a202c129825d0c3e06e40dd831905f212942bd8469000e14c40b182a90256084428886a107d20ff4066859b07ce1ec409f837b15623ce40628273014202544df40c590aa00c449440a1890e2fec04ac3a306861e72034c015001600e402a8095050601a204ac0a1002a00e40058055012a0dca050c01500721894005805506c61534050810125de02ee56a82ce814300e4005801500aa025600c84010551015625284fb0946153430f92dd04c6117c0f78ab301f2242450789bf13f2338c29e85fb12de44d415f902c802b002c01c835705f60054252800900a90056005801506ae0c6c034c2a9159a041200ac00b0072002400a832d094a1ae400482fb00ab188c35a4015802a002c14680090072037c00085170a060ffc1fe810306ae0c74180812b0a2203342cd84230b2a20a409f91df009702cc838400b80d2002c00ac2f506ad002e01c805508020d8c15483e500d2094c01c86250016005402a822b037606e4025871306fe0244039c45f20e901a6005801500aa08ac0dd81b90802012c01c80df0012000428b82a900d230ac131807304aa0254389813302562e442a182d50122165c19740919856098c1bf84a10c824b746748090812b08ac0be8d7503fa04ea039c06900aa10040058015045606e401c836301be098c05d8072812310bc83a89f9130a18445024073860605cc1f2406980aa1004154804b00720d8c0048a5906ae0bec23586b480ab002c00a80390012005c0dc831d155a37bc0058015002e06e418e8009064a0a8c556822d158e0eb402580390d6e005c0008dfb0c7e086403480170c7e015460c81c3227246148c68af320b901564e685a11389002e00a803900120c6c13082810d5a0a1c31186b708be01cc56b8055002e1f04298808d1d720864048897d10f2002c423409185ae02444448835112221ec10680948123188c048800b041a26fc4e4899b012b0abc97e409182fe215a046c01712c2259443b8845001618fa02ac01500aa00e4130828100120c6c31186b708be0cac04681b7014e01bc038408d80e6005402a8f0680e700e4130801500aa0a04004831b0c461adc22f83630a8e06f41f2871300e30dfc83a405584c201ca025c01500aa01c4025807387fe1004386404b80aa00e400a80710502188c143804b084e037c260842306c60f841548d21087e01cc31f808c80e71ab419180df00021abc3898a9c80e3015401c842701be130400a836300ba4e8c00b40558096005401c80090002145c130846909720ff4200801703722b1c192859500a21a8c09f8eb4809700e421180150012001c025826108d212e40dc8ac707fa100418e8325155a37bc00485170b2a1a8c0008051027e1284130864d088e312c0c98f388097005400381bd0072109c06f84c106c62ec42a34015802a01c402a8039009601cc13084b904ba0bdc58e4073807201c413180091c35012e01c807104c6015406f817300e601bc12e82610a9a187c14b8824802b01c41298aad04c6015400d803901be0054025930b06da05cc12e82610a9a0b8c30f404b807201540388263155a094c00a801b06c600242638b910e9a0d3470d82610c76128431b8eb319d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2940bb809f0baa3eb2009c2a901aa037c069823300160024000851702261134220844b0026097c02a831b0d5a4aa414386b90262006c22f84c7072201141cb877880ab097c004824506321ae422f8049a0ea011605991e28027187c92b9222800f002400380850d71001e0428045000e012404c80130552127c005836125ba188406f937502fa109409080d500aa0284075857304860374954801b017503ae06a800b06c2188406f8109001217ec22b86a1049e0ab4169898110f2264c4cb898512fa2584451891d07da00ec36184f30bc203b426e845915c21ff40c881e92045028606a80a101ba115c7fc40dd8ae60a1c12140a180160d84310801b059e2fcc03680f3024501568a9911701aa41d480e80d508ae15cc121828700360b3c07781a910d9004e024804508be0264211800b06be1884003808501d6037c154817d002601542fd80a10242032e83a801582e2005450940a1801215cc351800b01be000428b813101aa131c1c88589062a2b2a02ac0090d42297c16a80d70c59004e22f8621001203c4350805503de2acc192832305aa0b4c0dd801315fe268c4c489f914260ddc05040998092011432e845f00160d7c0048ba30c420aa404c84a30d420b54069805b239a4a848a9824f23ea08dc88b40998552115421f91e300bf02bc80e405b80160d7c08691cc80930214022825d00921974092404980120c8c13f85fb0d41001e04280eb008a037c004800102560b5435082a901ea19742fd88e30012000406f80eb02560b5435085fb01ea127c22d84850ba6002c28b810f0fea032c02480dd00b6001c4f8860713ed001e003805700be080404c405b91d2181c476400785b6016c06f810902de0cd400340dd935e181c4d9405b9392181c4e6400780160d8406f810900b6224410b8007001e16e40de891280b7037c084860704e218cc44a80dd042e0dbc8344049829a002400080df01d604ac16a86a10ba620a40058109130221e44c9897b132e23344c2897d09e600ec36183ed00923fd438f86e3259e1db431984d90a6e040a024c8cd0016260402b805b0092080c42340cb8c42032c2548100820725fc2c4898e8203002c1b091cd07c6476207ac61f04c6117c03880f1819a07ba075c0091929032e06f8009000204b409982d50545021604282a88153091c04c409f8016027a04cc95f12b2181c49d4085810a002418c86a10d460c7418d800b01be000404c8ba7087e02a4a0784c7026615d40a240a98196021406f80990936002418c86a1089a0c7418d804500160004625812b0aea0bbc17a807d24460dfc22f80a502ee3da204cc485010a032c00483190d420c7418d80450016037c2fd82431a12129c04c80a5002e06e42dc8bf301520bfc301817713062a8a054c31b063a005c0dc8bf3001602a417b85c3061102a631082ce8133032c06f83190636011400486a10bf6090c68480b7010a174c18e82d900160424000805700ee14e405482f705fe001c804853106ee026401d80f50e061c2c371880f0c6627c40b788e8810b0be402283010202117c005835f01e2002418c86a305fa037c154862105e605cc06586a1063a0c6c00084a7002e402421f80a50a8e0ddca078b19098e014c732918d00160d7c0758085002a08f42328981127625fc1be84b0820303c406f81730196002418c86a1063a0c6c022865d002e17ec53c80a481e30c0406f82f9008a05cc065831d0636029c0dc862101b32fcc16740cb80120c64350831b008a032c18082a9093e033402e80548197002418c86a1008a032c15480cd89462632065c31d0636037c00081b90552127c25185fb19c6032c02a82f50255011602280c7894a0aa2062c0df0012000417a84ec812b0f3c5354045812a4084022408d80160d8431f810d1cf5011607885ef012a17b406b80c501b2312c00486a304c2193c80481bd0b1603340228263011a2fcc31f8985018e21e2078d3d50129011628b8047008a165206cc09527aa17bc04a85ed08ae0aa4066c0d704c2002c24e8641084640240de847104c62424436823d11ed031604a85ed0bde098406f800105aa0b2406c812b0552129431b864108ae4bfc80481bd08e2192c43640958bde098400580df0012000428b86a10d3e0c6419282d5059204c4154849d094a128434a842325ba115c2638391281e162404a863b0d6e11ba04ac00b06c240240de80a917e60542043ce451d7e0e6c764402f810e00bc4b640698502017202cca4d026500e618e8325054500c600482c3054500be0438ced0bbe280200aca070d4e18940048015134619948fc40158d4e189406f8009023e0dfc692906520b607d44a6400b81be042401c800b002a01a41468b39012a00bc0628b8b01e20d3408089bf10ae284c4ea892b07ea00c40668129024e23844588d3509c2081402b805902d903361468b3910ae275401886bf07ea061c00085170726281c56884e909a61e7c4fc92ad27b6033400380b70a0222c2080cb8b0c4a0a3459c83630202265c4f089cd10c624dc1f884890062040c21383328207037c0848129024e23b445d84f101d233141c44101971618941468b3906c6037c08186110202049c40641018346109c080410389de1afc1a680df0212000428b897d108e25fc48e848907e2061c0188389114604ec093879f07262b42080c4650c22) (ReplayFast.packedGroup 6 0x2b2a01cc009007100c601f801500260984003800b00020d8400d82a9093a128401d92dd00ba00c403e825300aa18dc31d8cd719d20e1a018c05d0036037c00482f11a4a00c4093805a80bb006c06f8009023e04a457d805a80ab004c154849d007e098413284a10076006c0058361151a0dfc0468bf3018619240538465044208f45e6404585ea2b2a01fc013007e011415480df000204cc130800b0012402400d863b08d22cbc3d74045800200fc005801304c2011423481b9043e08ac03c800b0002037c24c8132808b0aa406f8001007e04cc098851700160e5400a801304c2001c004849d09420d8421392dd008a33a468481490c6e19041e08b2f07d6165c2de8ab1027e2b54043404584c21d5425092dd00160d8424e80090bfa01740228b2f21de01540768a4106d646f202ac26325ba002c1b0896d10ee16fc9508709085d011624e863b00aa11c201fc0df007e048400982a90942035400a800700e2325c03683150c1e005c5f9804480e3004c01f82a904c2002c00480732012006c31d846900e101ce0038013002a4f8c01f80df02420aa4000800b0a2e0024250803b098e0e4496e826100e611a40dc8ac70456164c6f2407389420354005800900b605a433e86370c82296c038cb2f1595016e06a85fd08ae011402e900103523fda022c0d50bfa115c737403f80264f8c06f8261007e09741bf80010256002c0048517112e01f415486b9094200ec2638091072240240de8089008e146201fc0df000204ac005831d008a14e417f800b000201dc01f801327c6098400380090a2e0aa4250803b25ba131c048839115b601ea022c01327c60054004804505f60aa41bf86b50c6e41ca022c01327c6002c1af8201063a000406f812b000e002c28b804502ee323c05280470b2e04da022c00b0a2e0c74009826101be0004022839109820aa424e809114b62b2a022c31d0016004c0038009159611a400d8c4317e6397c72b8e59079e1efa00ac013205600542e9801304c233a401d8045202a174c0b4896d085a016a022c013007609842e98ce9002a001c022805ba5ba403a022c5d30012405426a800b0002145c216900513c6221c501901f0ac61a1c02287d1188a2f5c3d183970722016c80984b313f5016e3608275030a405425480b30a8a2bb47098bf0808b14a47fc40158ba6004c05b81692056005444380b912d9005600985d3016e40ac01d8169086e10c433c8013002a00ee9f18422802b004c154800b093a0d8496e92a123f5004e003800b0026011400a82f904c609742ff8323050209fc2fb8a930552121402d802f09362e9c2a6801b00ba036c2388de701de088c4ba89650a7a00ea02dc5f70016406c02d849b174e153400d805d01b6379c077822325423b0a02dc0df08ae048462584251a8606bc02ac00b06be41cc8e591e11d6e118c07788888077002c950896b12ea259413e83ed101100560228013000e037c00a8121055200ec2fb80710076011400a80df02421c54009800700122cbc02d865d08ae015202dc5f700160d7c22f80db20ea016c0708a0f142201a64b785df23e900ee02280150552037c09087150026001c004816905da10fc32e8ba724462cbc22f9075001205c44d18a11142619648fc4015808a004c00380df0012000401d81690bea0aa421f849b174e488c597845f20ea005457d8130802b117c00a403b808a01a417e80070016004c00482a9095a2cbc0428073007501a600385f7008a004c03482a9007601c6911802f08ae406a01dc4850bee002c0048b2f010a0d7c213845f01b601c401d8a0f1422284c458896f140e177c40e4069808a037c08f80070bee004c0058001055202643109223165200bc03c803f00d2406a04cc00b00122cbc042807386be109c04c407180160d7c2fb80db047a016a022c0df00120004022812d0266349416382a305ea0bbc31080730552021403840738016000403e80a880d305a40d8918a808b011432e8007002617d40b4802f2036001c00980450cba17d40b4802f015641ca02ac6210bea05a40048ff9049e264c4ca897b132e25842ef8659206501160098055008a0dfc31180730c46037c0048001163604ac35c83191895011606f800100890156003801301be002c1af800100aa094c1318aad0256187c978814b05f6036c12a82810a9a006c02e8de708e203bc6c9405d82d2002c1af88f51b1603b202ac0df00020dfc311805502562c6c039405586fe001c00980df00160d7c004814b00aa1ae418d82430bee41a400587c525410156311837f00e5011612982630256187c62582fb0c71004e06f8013008a04840a380070016000402a801b00ba01dc5f98e5302ee4b9425e80d70cba0604311828480bb002c06f80a327fe14e202ac0df002601140908147000e002c02a822b014a14e402e865d0bea035c1438ce880bb0024405837f0c4641d4898845e80ab037c00980450242002c0008077002e01a4971805d02ee0a1c06b865d06fe3d82022c00900aa037c0228001160204ca02ac0df008a00040998055013e187c310825d05520a0413f8166813f004c0058263055202141af8d210133117c06540858016126c064405581be004c0a3831b063a05cc17c80a50c42005c02e80d8808b037c00981470292002c0048001023e049c1518d25063a0bd4177807d0c42)) (q (ReplayFast.packedGroup 6 0x146c2a8852d0f9a48ac91290b08123095c81c408d8a5a1862042c39b2781004e1318012808b14b486e83cf008a07d49a88d950e6a182c610403f807e0d8a03ec0732719004e00990a10fe2430c863909300fa0212044c5572199021685890c51006433203ec00114664322038cf71247a3c0a009d0c7002601c403e90ad21ae021487440878aae0592042c001085a172c19d852918664acc873407d80e2004c86390c300f201f421690ce80fb15742e785250f96491c91d90cc80f7171c867407980020cec959401380020cec32990c70ba6146c009855100e201e46b88d73213a42fc85690d721ce075408383990fa649d4208929a80f3173c85881f7219901c6000833b0a361544009807121ae425485190d5216607540fa927520761c143a3407186c20f241b18e1d218e01c403c909d215a439c0ea81f50db901e61b083c900f243343db87930f3248ac36a90a1000207d4938927517ee2a9c6248f6a80f301e40fb87b70c1a1e4c3f285ab03ea428203cd0ab04ae40f2038d0c7216e42ec85f909f00e211cc1cc851f04023dbc56981fb179101ce947858280e3427c12b903680db065c1198e1080d30f540fd889880cf0c8c955405d80024cd202dc0010a3501563b98a7680a3149c2d24045997607d4634403f874a0d8201dc00125b100e6000833d228500c600084f8805b155c1cc82a4802b15649bb401380024aca006cfdf015640d2005cae9002d00262518016800f107c6854005800a00060008007002a10142018201001100060068007002a101400c800b000201e430780768013019c4aa820f1082002c4a28013000e0fa406f810900122b2c01c93cb118a05dc49e84f50e41005600a80010016145c1c88013001a019c003834d0812027404b803f035a3ce4100891915a2250a00ac0010016145c1c88013001a019c0038407171e01142da8069069a05ec4a1805110462462009c067000e00ac0168013002a101c2da806903ca0fca009c00d000e00b4009800b00021014018807908ba01da018c201001a001c01684050806004c0158067001600c418c81e1123200e40bb86271ef500c600580070806002408a402d801a001c0058009008a0054202801700320a340dd831d043e045200ac02d0056003403380070a2e00544a18c350062025c1004031805630740f2800b01be002400081931052277c0188077023e04844ce89d90cbe29ea018cc1d00ce250c0058c970482067a016c02b0016002428b8397005a07942c88c3505a6053c0f0402d872e002c00384090a2e0e5c2ca80150002002c1c8800d00ce001c04b834d14fa080448c40158056003400380df001200042b781e5027e1a8c41482c90632064c095809702f9003600680150a9600540068055042a017400580090076045200ac00d00aa016c03380070016037c00480010a2e16b420384030b6a16ec034834d0722271c4a2807904321ea400a825125ea24640d1802d033d00560008736801b019c003800b0002145c0de8015080e100c1b0834d072201a44a2884111e224fc03c800d141a00c2034c007080e002c06f800104022b5c0b98076802b06f4033800b0012000400a8571190a3a3a00ac015037a001c281800b057600e422e832b020a0b7a01cc00b0002142200ac1bd00ce001c00580df0012000428b840507220d3401c84fd012600fc0d68acb1d1e1c445aa8015025620a409f83851561019e003800b03da091c28384fd159501760038407045617942a3405b80160d8202ac0070a0604141b9828d0a9901160038407171e005c14693d2807f001c202851700cd00ee18d831d002e06e201cc2010a96002c1b0894512aa24fc478853b0063299c1ea83d3240500be1e89292805b07945c68c511e1a2462009c68f000f00e4018800b007e0d7c016801301be00240008517007615ec3118045005e2ca415486b709f6128c066800706320bd40628ce30b7e04ac1c880ed1896011c08681770ba900be01f8039002600ec2bd845f0552001e01f8039002600ec2bd8623000e128c0788ce3005e47d2022c03f0072004c01d857b0c4600b4003800925ca099c9ed85f7005e44c4022403b8062004c07c82a8807300fc009803904c6031c30f40398072004a018c03f002600c41b9803a8063004c01884a3055100c6005803f06be00b4009800701be002413183730bea00c408280ff03de333496e845f06ae1534597913106320c7417a8511048a029c0f0802f02ee09ec77086271f0900c6003801306e617d4131803f06360a24018802f008b117c8fa403f9f1e004a016c0131f1e004c0638013005a00ee311861f00730a0c702402d8016037c0008039005a05cc03e402d80720bdc17f802c807300c4131802d88be00b2018c0090d6d00b6003802d002600c45078039019e17d44fc85dd23e900e650785f700d100c60098ab3055100b6005835f13e628444e5899514520d5430491cc802b00e400582f108ba225a009c0070016145c0098261002a00fc0188469007206e40dd8361005a1abc5b482a90b261274250864125ba18ec01d8cd719d20f1c132813f162616fc910402d805a002c009803108d200fc0a18044805b00fc01c801304c200c40dc8017014a002c23485170286001c06f800900020a8c1d982c70b26014c02a8129072a40ac01640558016037c000812d0272) (q (ReplayFast.packedGroup 6 0x3e7a025c19300f2037c0b5800d03f6012c02f807d0312477c8c28a4f019101f68e48b4d230234ac1cb8399069a46ca02fc1fb00be01f452780bb019304c43a5833b06c2033c1e487ad12823cba05dd1df23e241c440280ab0b8e40648d891ee80fb46148c4918d02de45fc03e905c80bf47248c091cd030a41a2025c0df00be02ec06485ad009646242948493035b0e5c1cc834d22fd0326064804b8a52012c09880150e96059e20d817a81934624294816323160324527917e817707ec8e48b4d2302075429485b10836077202fc1ad00be16b40dd8a4f0361017e02f8167017606c202fc1b90b5a06ec0d881bf036a017a0ddc1fb0aba38848c683d30b52173c0f341b98aba059c0d8854b037e068c0da91f10a521b420dacdb70ced06c60d891f1237e07549c841b19b6e012a0b3ce21231a173c8178166835b47248c08db7239901e60c980df035a01e41f38b4d0ace016c1008f9303ea251a0d6c567035a0d4c1e883e700b607ec1008946835f30a47009262835b159c0d681f30402016c02e83e7169a251a0d6c56700ba46020cfd27d17ed06761e989468327037c0b5800d031e130c9f6845b23063e8c32981f30326470c297819d23aa04c43a3877f16e60d720ced1c31f4614c42b78b4d030e0d720c9c6cd1616475483591d9030b0614718418f81be06360c191d0830f1e043768749189a0f542af826f0662316403185ab05c2074498d875f053506169168130830702cc8354181815e404a0b5c16b03ad05fe942858e82f71e5c54d416d8aae05b20bbcb4900d21ce422d8797084e05c62548a9a82df294496e8443087a02ec1548403069905b61cc925108b64b220b5c0df079a08bc1e9811682cf07ec2ae8732823b173c2e591f48233172c8e5411783e604749448065022e0464949411d8aca1d1c3c9811d252d05968e98dc92305056e1ea81fb0089050e0f987390e96050a08ec11d175505560589044821f472475681d5021d054e2ac87d482a302bc0598fd2829f02cc82e4121835214a4090414d86d60c8200ec429003a28da0a5c0f90d5d05262da83e4828b172c8de414397720dc48f3413f867a037209ec0ad1eb504ee0589066827314bc1ea92e11a2d00560ea8014826f02d434d413183e60dc2093c523035604962ac86d0824714b4941412183ea180208fc1f50b6504568ee8f351f4a040c8c2410f83523f72086c0ad01623f4a083c0b120d1040e0e9886681e70e6c0c740a9879e02a2053cb85014e43ea062c39b03a61d0205cc2e50e4902a60c684290171028e0e987d28133171c0424089890212742fa402d8a4e0f3c369400d801a4282009c44501524a7a006c7f1001a36f48648013001a00b48638107011237f484990c5018a431c6fe810503560ce486790cd01e61f2c934809917c24a7c03884a911850226009800d005a431c84980a32196431404481ab02060ce4222929f084612a422d8da9219a0e7c0384107a77200b2009d0c90316004a082c7bb01973c5496e40c5a18e439487185c9018a133494f40c38aba030a006c7f10019029636a8d5880f70ce402d8c9b089e06cc2c29140801b14a401680132192003403d90c7147e37f49dc80a501e61f2c93487c91fc208dc6c281a325ba31b42a6400d801a426203dd0c70146032c527807b147e040e7f08101815640e203dc089216e438403d90d88197028c04490992122294484b80cb079e1e4c94a933c805b1fc401640ff8966144c39787a5265a49641aa8aec81eb433c079c5c921a503c60d58369079e20040ce8bda805b004c01680f1218e42c4862809f21a503c68648479146900b63f8802c800300049ab40ef80024a92076c001260901ae000806a81d7000462440e18002329a06fc0010fcd0376000923c81b700049f440d980024f9a06ac00126b1033e0009308819b00049a940cb83ea0f3c02240c98aae10b42e58c2c818f0f3c0fa819d1b11030e0ea8c79245a49d2016c02d2191021e1cc80870e5e1e5c91d83470f6e4b4c219843507da139c3d9402d800228cc849802d219a431c8618399216207543a090c4805b004c06190c3005a431a061c00114664332046c3990aae191421485a71c3e1a0c1198bd480f707d41e78bf70e8e011629787e51f65004e85090d1008a004c03d90c70a5a1acc35e834c80f7424c0228013018601ec04690c68133432c8678d311fc102366fe8099011903163ea927f0672436c7f190e3018a4a347b940c5800248f47828d7f217101ee864804500f6004a061c0c32192431c86985610a5a37cc3e887d90c2a49fc51f92dd0852433c7f082371b0a17a40d1923481874ee486440bb8a96151c7ed93b080f71334335400d947e0032022d0d100261fc486490c7149e01149dc807a81731094054c423014f12a422d83e2808b0004519855d0a5a1f343bf804503ee42d427b9036808b14b42ae87cd0efe437485d8b6f079e07d4022861103d502967f280ab207d028e0008d8c81431584295846116ee1e945cf841d06860582009c01321a1027e297856103ea0f3c04b809f0cc6199c2d587eb1755027e1e781f50a5e15845ff81c90cc22a5204bc1f50ac248c492c866503d50236048808d219501c60008070802308cc00840138026025c85040998b8e17348754097a18e025c86290b121a607d41e781c0812f02440008df30676) (ReplayFast.packedGroup 6 0x32039c04b01c601cc0c9c001208901ce02580e30002445c36690f7222601cc718416f84ae173434540e38316038c7d68faf009606dc7b040e3835e012c2ae8529035a06c41e981fb02de47e40c986f3251e038a0b7c1fb0b9a4e3404c873902de2e120d7c18b009606bc0c2804b0aba06d47d68faf036f095c9cb81ce836b012c0d8c5290faa1bcc94783d303f6038e93880e300c906be7b081ada0ee41d41e98a3a834347b42e491e8833f462c2e4918e832f44542e4911883270f4c3cc87ed1f6e2a6a0c7c0b120e5061e7f580ab208903ce80c80ab20e1021e0868fe0810341cc055901a80970204025915303120c2a025c087229a020402e9051016242849db91b124f2012c214913922a2451478c85650b8e03ca042c0851dad06160c285c90b8e47e20c2d1f50b9a47da0bdd1f30b9247ba0b7c4a902f5021e04086cd02de0d44329837b0816003489c90ed00ba45146cb914f1b32021c8d891508143173c05040978a52025a0c1c21f09c504060568100824714bc0914181816a1fc20bfc2cd0bc505ae2aa857c810344e40c58080818f3d840558f5a813341dc055901e8103454c7c3915507a6232a02ed05101563fe2000c00102d605fc022400180ba02048ee8045230a2fd479a801f013200048db4099810201748ee80df23a24614063804502d602640bfc0df02ef03640b84099813202040229185238a2fd4083409982d6020402e804501be47748e391d302ee405c0758f37230e1594058800d031249e48d891eb237247a4296809882ef02ac0b54171816200320b5c05d20de05ac19f804520ba2fd406e8ef482d70204836416581ba3cc20a8c0ad202d039e11d8d231a3e3602040c0b3008a0544073808082a3419c0b5816501e205420b5c05d20dd059606f906a82a3011406f80b502a2003207bc1ab0e4d02e60db80f680bb011402e80d90171043e80880ab20d101f603e906a80bb017405c804501cf0094000408d8aca166202ec115011a011406f805d021e3ac48c291d10352039a087ceb1035247448c28565238a03ac2cc8f3480bb19a40d4816500ba039c0a7405d808a053c2b280b300ba05ac9cc872d021e03ac3d68375276901762b3805c82d7075425780eb2391017602e906882cb037c0c1408d811a045668e91b6811b050c0c780450172009409d8005007604243298115238a373c6e5816b1e6a052c047816720fe15ac0e591df010e4784836847d011a05948f1416b808a02e4012803b018a47120b2c26308da095c4c54115831e050c2b2813b0172011405981650a5e04541cb839b1dea059e01281471b69059605c804502a3009401d90688287053c8c2413b82a24054055906c823f1f3492c877f082e0d7208ac413082a106c925410781d63cd2064c181211202ac81340c3839641fa05cc0b901be00340648a3f021902e605c80df0276003205cc0c90186037c00680b9045e02c419f804501ba031477a40ef9e6635fc8eb40e7879e05fc37040c3808a030c01f80c98102037c34d800c8187037c083800c81773cd40fa839b03a61d7205cc0df081d020606f8079816a0032025c1470042130c0408a8d24b901160258f9301be011403c804b1f463ea40618fa68097011403c80df02d6003405c80bb01ce03244338127095e477c02584c3239241c407780ab2031039e29181ab019207cc2b288670286049c39981cb095e1e5c057841b2032467496940c9a31207ec1e98a828177475409391828173011403c80df02d600348e980b923ba4edc8c3842923ce07cc0a1819f0e5e48ec8dc8443088a2c9203cc04501be05ac00680791f4e30947d293b708524fb42618f9318ea116c0d58bdf03ea073405d84791f422d3444c40bb88b6148c6828d030ca63eb40d78fab0b8e10ec5c08329023d01e603c804501be05ac00680bb0192148c0d58567040215740fd8bb91b121ccc39c87310e6a072c3cb92690e9231340cb80e702ca072414a817702ce176c6c285d702e219fc0c28189022a497480a4185969a0f9c5b38bd917ba0a3c11a417798524f149264165a30a06240bb918081cf07ec5dc8735189a1d2439892690a4615740d587330ace039c08181c9052a05940b385c71b0a478c79e8bf92039059e8f084c307a6351a0b2c5670d2e49347ea867b08062cb2073d185231a130c2e381af231503268ee918703e64fb422d84c307a603240c491c720de2ae45b780e3254d03268f581af23d2171c402906e817701e405c8523035615740fd87331772059c39c40b9808a02cc8374079808a037c0b5800d1f46474c0b2918300f21ce408191d10f063ccc26193ed08b602e48e18c67187e46d205cd06b01de01f6055901280f3474c0d5816523061ce4398886702061cbc93481cb1e6602bc0cb9013046626646a88397077a10a41a591b480970f44297865323be46249f681f30aca116c6cd8da924a236543c084d30dda019407180b8808b01e40c980df02d600340258353169a011202fcc811f4901160228f931f5207d4695839707320d347cf40458a5e14c432981fb008a017c03e813103aa34ac3a381a103ba0e743bf92891b36019407380b880fb194c8ef93ed08b6061c6cd405f8aba14bc8c4918527da116c0d69250808b07ec2ae852f008a1e4c3e6841b1535012e03c819300963e847c98fa903ea2fdc3a58a4f0f5a)))) (q (q (ReplayFast.packedGroup 6 0x4bac92e41e783e64bda0aec429029f4edc8584145828a46da08cc39b277a0c9a035c06b0175012e076804a81ef04648e240ed8002097a066c0010375029600f83b924f5025e69d91dc80f7441c758404b947e01ec025918480f7053c025c0a50762012c52791d123ca027c8e2404b80960ce4138404b80f6097c05280971936079c1cb804b019a349c2e891db02ba3cfa066c52903de03da04bc07b04be055402582751b76084203dc25f012e012c066807b01da099a04bc25f009601ec13a8a4f01da025a108c7d5251e31e40f780a31db903de10880f71db6058477242119f7205847e541ef8c264ddc05981d31df103b6059834d072e14bc3e7879501462ecc77b409781463d347a380971db102960a18529014a03b40dfc27323bd03b612f80ed014a4cfc3ea928f18f2479a052c0a504be07bc0df801501c23e920f7c25f014a08440dfc1bf02a903b6052803d03de01ec12f91df267e038407641ef80f6029412f85590f961f741a681bf072e084407081ee8423005405980e11ec101ee0aa807b245d03b60598f6704224dda052c0a5230a053c052c52901da02948ef40ed837e05541a68397138e097c19c81d502a61f2c36a87dd014a07bc076800d01064792052c33904e2097c4e381bf02aa4c7c052834d072e0cdc4e387d504ca1b547dd823f26e502961a683970f961f7405281ef242e487c90e920b04a23f020f7c0150e3207ba052c34d072e02946d082658a261e5c137853517dd02963e587dd002a07bc0528fbd0d0a3efa052c5130f2e09bc93080a50bce099213bc4c724b909d606a807884e717448f9427181da01e2137c4b325a509ae63990c484cf4c7c11c4265816a3dd207fc56101fd02562ae80948267004c099402586f60092130c4cb00d6131a0b5c1d902d503fe2e880fe84bf080c0dd409787a6025a12dc33b019d06260c48baa84b32d4c94e830c84a70f4492c42518b924ac2127c3d1023d06b629381ad0f9d0936295852123fd04f609e8f7082a3054486541ad8dda06b2125d3831e69089679d85c91e7d04de09b800c831f03d4112818e848f040404342439e4a4742120cc83033108fe0e98f0e845700a4115423da3a217448ed4235a3ae17248ed415589aa0552118c0ab20dd020604c85c9010108be0e98f32845b43ec2ce8b84836718d42fa81b30d4507be2ac81ee845715a49b0414982921652114c55100a108962e48764844734249378d50844302ec334421b80623cd210ccd5109464efa10bc03f037508560c0867482ef05dc8354213800a009c8c141c98b920722108c1d303aa3bea103c427040e1092107c0d9218900b62ae802c84170cfc02d4209867e0372103c45b0852143a0b7c16f23b1081601381ae840700fc0fec013221507de11f878a83df07542bf41ed96222dc45d941eb879e291a0f4c41908360f8a0f3c3bd193502960ea80a502a507862af9232812b149c04a41cf8ab6157c8c7406785460b0c03341c9846e2d5a0e3c08f1a19001e00384aa837b02cc83b4155a3ca17248f041339fde02ac82440e587720d32009c01321ed01461b58348802704cc02883cf06f6157c29381bb067e004c7bd81f922124114058800d019e3c241cd838124a21e4c0728dea826706ec06c815480a344340dd81bd02aa149c01484c11ef60f540fc842708b601441ae82950f0204cc376932a837b009c0dd81af867e00120c3c4c1084a109c24d8480814312cc05040af8ad2016a009c0af0376004c0c340af815e44320d6c7490f2a06b20cbc021035902be0cb81bf1fd6071c0d780ae832f43b41d890f701be065c0de9112838f02b484941bd83ea149c2af87d50daa2d4c01e8f08835f130433540af815e06ba0ddd34d221d06e61548441262d06de28987830e5e0d120dac3690642144a0d8c3c916c106be055904a82ab055484941578ad2009c3a687bd072101860ab8060835b2a6c1e981f924da09ba0c4c6eb00c503de29180f68177009401f818c804b293c0c4800d004a0cec06780bb035a06bc719934d06c20f241cd8b470f2249940e9808d006a068c6a641af86c20f248848f2f0002074c8e084b303ea07720d6c025031200340a780bb8676033c01f91b7221e46141b083c9017500965278189001a00940d6833b0312003406791451f0e43b478c839b02b906b60a7803f229505760e9815c8077074c0e34025804a00ea0c5c1f31751047608e8df8831302d401f869a808b454478c8ff91afe43b201fc03f0089012e2ae804a82e3154c96f416f8b9a476a025c55f1c5d0116022816f00950436086800c82df1bd41b140ef853209ba071c4c10052464a039c0ef20250116025804500e63ebc7c38f61036e3eb458584c1190d01ce025804501c605c40b790670a52156c0c580730b9a41d40c484c1161501ce03990388317062c2e485cd20ea11e42119073088e04320c5c5290ab61f3c3a48c73045d05be0b780b100d606260c590d082e3038c8a290510ab602c485084c11616454c6fa852500e5038e8aa91c120ee07ec05890d320f60e5c2608b0b23f24e349e3873880e7130483d83972791012e022804b2292476c7d1818b23b205bc835404581be012c88680452291012e02580e300023dec02580e3000201cc822837b031205c2039c04b01c60004039904500020dec88b910907a602ac5298feb24f2) (q (ReplayFast.packedGroup 6 0x15629787cf0e920004919808315ea00d48ed404d83a60992014c013000200a4026809f027e021c02a81d5007206fa02ac00126e6219c02a409f8026000402681e9047901360148031009902461cb81b0809b0134017852f01220034058809f03ae08b4835409f815a04f4030901281230cfc0678028809b0824014c02f00260004086802904ce074c026808702064dcc02ac74702b60152043cd271f490136070804c80530434009802f009a00a45c284c101c216dc0e98b85098243ec22d808701620242043c1d302723dc2014c24700260434017804d010e34440e98001005213041158425084e116c04f92af01224da40bf80ab17aa046a04fc1391bed024609c8f60810f027c0098001203e173480e810d005e02440e9804d010e08ac2609019084a0e8408d842902c616b46dc409f80260434017804d0202009c2608187040e10841b4874d05520e3c20181630461024677680011e7e173479e804d1b56009c11584c104a210841b4874d240e3cda026c5d30122013405b90fb170a116c25480c5013e074c06081391f450316048804d170a12a405b85d3013e05dc060c1d3081649541088c1b09fe0d9c26e82b3022202d63638438809b0134048409f80020992048c001047a03141334055a3ba17448f6404d809a0004809809f203d0136688804d0e5a1cbc3cb80ab023241aa026c1d3000231846c78199034601341cd80bd0182324a026c16f1696474a017c10d002614bc017804d0a261f2c93480b50046015400880e100c631c401d821480c714bc3e6922b0f9e1d24000806301c632249bb9297270e072c3b28299012208fc0dc90d081c719bc75d8ba91d05015609d80130a5e0434026802f01c601540ea81cb016a008c0798569281e0ed40da868902920542071c13f0169031e297814c816b038404c40af9e52074c9bb8c708133028c29787cd1dae184c0ad8f3680ab1f2c934937704810136017810d002600040aa804d00aa04fc0c78063804613040a392ae80ab00040aa834101d2407c2e4901a809b004c000802f067a043411281d3009a03847049373063e1d141198135074202bc0bd404d8026000402a804d01e901563bd85c9015a406a026c013000208940e98155030a00bc0868341098209440718425084e0da42b48429163e06840bd81e501320cbc1d093bb0c2e0e2a017c10d00260004017804d00aa018c8ed80731f46007c0d7818c80e714bc3e787490316431c010803a80c701340868013005e0154015852f0002018c039808101ba01c41278061219101c69fc80708103133c124800d016a12d48f28299135101ce29780010f9649a4289801100e600840a3803b01023e947d780ff1f55020629787cb24d21f3c3a4813304e6072c0ca819b118d01ce7588ebb01fe3ada031c013000201cc006806100c501ce0868013009a00bc02a8001004200ec031c063013e3eba031c33f021a004c026802f01ba015629787cf0e92000402a91db1e66074c9bb80831f46431c06c818c80ab02dc0008065006a09c2026c10d002614bc01787cb24d205a402680632026475c6c28055046e068c7579345169a0f9c10081f5178d018e09d810d005e004c026852f0f9a48ac3e787490412031c0f99377252e4e1c0e58062809b14bc3e5926900e60134032c52f0f9a48ac3e787490a261e5c378878303e64ddc1e8825306b24ebc94b93870e7a4c040e881cd00ca134c275836706ca0b6c1368cd519a21dba026c52f0f9649a428986e7009a01fe05e8034809b0004138402f821a004c0008235009a063c0008155018a0894010814701b24abc70484a903e606240178319052a05f4288406187a2045a026c0130002020201dc1470a5e1f3c3a485130de207cc9bb929703960a54026851100fe0182008c1a906d6004451c40358a5e1f2c93487cf0e92144c3cb86e703a61c9c535839b006a00dc988803b273206640d283cb0116044426b82b90dae050205ec1d3073600dc05e8198821b043412f811f1f3e46cc13a8125007246ea092c52f024a04c40d5874702b646e213ac11f04be000413a411f823e012c087411f823e097c297827904f600541d8804b01e5047e12f827b04f2012c000827d277203241e8852f013e047c8f2427d821a09ec13c825f0a5e06440f9804b02d208041f38b4d178d06460f9937703221cca13cc27b009609e409d83b104be4ee4000817b0262049c3a3815b034109e6025827d027507a60f4827884fb14bc13d804b021a09f40f9825f000205a411a83d1013e08041f3901f23ee08dc5e3427d8b3e01f213dc10d0096031a086c10d040a04520f4c1e9047909e604f91e4840b012c09d41338a5e4f5c70c410d840a043400091090002012c099410d821a09d68da91b3013e4702086c0d90096043208dd0191dda404480b83a106d216bc2a98698808715840214025a38a009475840e9815a03d4260842719b61092031c5650f9e1e543e6928904a62e241e893af00c601941cb807f023603a497a903884e7007c69f4271813e3cfa054c0a9005909be48389870336252a133cf3f0ba23cd2132cf3f013e3cca128c4c1040d05360a68512847f008c1d78cbe83bb3cfc76b818b1e0506260cf81f307a2062408b80f4831307bc254818903ba01fc06142298ad2082a0a6c229029908462b2839b0d9e4c420f7c1470042) (ReplayFast.packedGroup 6 0xa492a404d80524c42024c02916ed011e01492d4808700a46dc403b805236a201ac02917a100ce01487d4805f00a43e5401f80521f3a00dc029070500660148578802f00a42bf40159aca0754583400d80520142001c00301b9002e0018004801305f409540038006002419d833d07ce023c0054003803e002419d833d00063e1c100803321e200ba001c003011e490c03b82fd002a07fa004c01b003e002407c9051001a005c047800300ee0bf40ff821f0031006e19f801f0012414400680f9067a006c99b81670991006e004801f01f20cfc828800d002e4e7c3f4800325ad005e047833f0676000c28a833d248601d41ef847d07fa059c01a8b031b5e132423286811c4a2822006c33b067a3e1c1008033016600ba004c01f06760cf400480170136023c7c3801b03460034019c3d507a6459a006c25f0066080419d833d07ce00bc4dd803b072e0d0c4f2800d277e01e2006c0b7000600ac0688053256e33ac2e985f30ade003201dc9d1008e1e34069403384020cec19e83e71f0e0ce48ac83070339003645686d913e900260048287003500260218503067e352c01d832306560c6c00f8515067a4efc06980d708aa003415084c9001200cc8538047017238942e1867f25861a9201dc31b0006023c01d8075277e05e2021c017013a0aa2019cf8720a205d447240198136006200fc01f063600cc02180ed009a2a4c89180ed067e000c19e8048809b355c19f86230a9203f4911801b050e035c09d404980b204da021c33f06760124021862309be11f2024c28f0522350a019c33f0676120c1318033009a00cc19f906d067608e40c98056806741d4059833f23c5007e19f801f00920cfc00f803304c60cec241804d00aa08e402bc339067a41ac83380a120ed015619f906c809b0cfc19d825702b2262a019c33f0199007e12f804d003e0cfc19d800300020154047807502e6097435c803280ab0004026833f00060cf402a825d05de0be427240558002013419f833b00061aec02a912300b1015619f833b0d7600040268003067a139417a8032806b0cfc19d8003011e4aec03a8035160600ca026c33d067e04da00fc33f067a06ec0008137067e0ce419d833d0402007c026805502e6131c9854055811e07fc0ef907f002901361788b310545010e14182811a8500ee14482871a8500d600182f705f201d2017c33f06760cf41f38f2d128d00b63e680298aba00a40e780df0002157c87e40298abe44e2012c51d0a4e45aa00fc13f003e023c012924300170f7c281800a804b0054014401f811e052c00f816720fe009499b9242804b0874014401f8296007c92192bb06320c7415481e307fa4d1a00fc01f004a00a6047801f03fe0c6417e81e300ee33f49a3402583064d1200ac32b043e071a008c529002a00b40908029004a00c40178015005a1f5436a8001002207740358e3a805f00441a780248053005401680a2804b005401687d524fe009400880290166088451c81911ec100a600a8029005a00940008011024202ec75d8eaf02c20e6c0758e3a805b00942e88015000206f2012c015002200fc016802523a2028c10d4025802a00b4008803f06a60484012402d802a00a40008011007e0554917802d1f4a00bc8e8803923be049c92f91dc805f004401f8015005200b47d281f3000247941a980250352079c3318667078900b61a7803f06a6474401281a9011a041a014c011007e0454008803f0409005610b8011802a004411c40158a5200448e28035067a00a400091cf005a1f5436a802f1e6209ac2608807239200540b28fa0806b004411c8011238600bc29480111e6200a4000802d0a261f5437887970daa00d47d09297032e1c5a01ac011238a0cfc0b2402f8052028c016c011005a442c0008dbf238900b600880290002473c2e491cb005a00bc8e1402d802200a40168fa10002473c2e691cd0b92472c0f9810d002241a408780b1088e43ec5c290c508ea12a415480351e6234246a8823319ce0c7c04e80c2806b0c9c9299300805f41a408780b1170a1304862402d802241a4058820e8053442c008c10d0026000401785d3005200b400880350086008c09d804d01663d8401d8180809b14bc3e7874923ca3e940c5803b2191010e29780ae806b174c07080118022010c1218043006a00ac000808100e201840064043806a0084021803b18e1010e01a8021019206b402f40358a5e010c05b803526ee019411740359f4600d476b40438a5e1f2c93485130dce0324125806500fd0046000804d0022020406e401180aa072c008808f20fe04ea008c52f0f9649a42898797000204ec4cc8011072e3ac475780431d75015629787cb24d21f3c3a49399032a07140cd81330cd9013602b804d12ba02dc02a81d327ed015602a800c809b14bc02681d31e51013608487cb24d21f3c40b87490a261b9c0ca8199038a48cc0d381a503e20abc02680b70476317c3a7875125721d643b382eb05361b046e782e91b8d0136064824b017a039a016c52f021a004c014802d009a026401180c700e6018c12340738a261e0c2608425084e10a422d8c4501220d72026c0e1005b14bc0868013005200040268085005a4a348ed807300f900b60168fa2810b14bc0429377251a08ba042c0851f45013619f810d002600a406e80570002036400680ad009a))) (q (ReplayFast.packedGroup 6 0x10a41a5872f0052006c1a08027083e00ac25f84c1000e430402490be8057431c01984c3009212ac8d34027803200341d0842906961dd43bf802900560d048c1842708b610fc001803f00823e4c3a68027071e12ec1e3863519710066014924507420034214834b0eee1e540f583a1001a10a41a587750efe00a400d8019005a109c22d852706b500661d080290a42015c00d8207002f42c42609182801b00a41d0801b001a109421184a908b6014400b8c530059005e1d0800d068e00a439787770f2a00ec21284a900a2006c858842500064edc01984c1036601248d3400d80520e8401c8683001a011400b81db2205003601c836900521094006837b0006082c338856c801b0e84341800d003216b42118425003600b4023801b005a00fc5908546801b1094254801b00060cfc3f087d70f2e0134016800d036619c402d400d801a109201cc3690052006c01c87e10fae1e5c0228425095201340169141001b0034293801e808b1f843cb803b8036011201cc029003600ec3cb8039008b42f421284a9098201348d2403986d20e8400d803f084a108c254804d007200b2006c00d217e431c2e684bf218100369db84c1001900ee1b48029003620ec212842308b600ec022814f1c150116254914107c600b201dc42308b6109425490bd09820f8c8d24039808e0222019c4c300bd00b68d084c1217100a61d0801b03b200a401680370dce1f8418684db0e962d4c6c882dd056a05ac4688690805b00a41d0801b081600b418687e10fc61cbc36a83471b220d9c1598032805b00b405f810a805b0b041d0802d068e0d9c019c0bf09ba02d2016c3a10e5e05aa014c1d90742006c1a587770e5e1b943a487d7006e2d4c6c8830d05ba05ac16088d116d9006e058801c801b46a42e691a68007003c10181050d9a15bc00d852f002245fc01491870066067c01680531f26082c00692291d42002c00180951e4500ce00d80110052461c366918f00663e4c0fd83d5038246342558b4b08b6068c034403380360044082917f00660dac750833f00063c8c05482128067006c0088029230e04148bf852f0d9a01547058207095600e4254845b0016014401d83cf1e463e4c022803180063a82014c01b002204148bf80f10452460a00dc527020a44e48a2801b00661b54366915500c600a48a4822b214203bc0418f8703a60182014c063012a01640148f1880371b3400d803900624522031ce95001a003a030c0031e31006e0cf80110036455202fc4c1235101768a493a722a9003e01f800f2301013e1e887850f32366c9d48b7e808b06a46948d190efa10a4934806c80133c640048ff88063029c02e402580b24522010c01100890076828801120b9006e2e49150801f00448a34009801e002403b82a8801f036c007821904c2003c92e82c303dd003e06d800900ee266400782a90432006c001814726fa49dc26280d5077e316c12d811309520e5c02f801d08521284311811d0a9a06ec000914917060a9c03d401d81b6017c00480771332003c15484c501aa0efc62d814700364df4001825b0432044c254839720fe342411184a522de0b0c2888b55019e1534311811d004200041378123003a007c3ca92d3221900862329139134a24b40e1894e803703540048999072e003c26280ed229212a400d8791248e01dc15483bf18b60184214834b2289003e12d800f001201dc10c82a8801f003c92e829f0042051c0be812c801f019492e829f053a051c004807701b600ac05b937d019e0aa412a85050caa1214089826901f60a1c9118465141224b4459890b1116270426b82bd001d002e0089182801300c40048319063a078c033829f0ace144418080d516fa0c6c18c80db048a01ca004c1470042009400482c505461c040a38021004a072c0048295058a0a8c076800b072e452403584a9255d002e0278025028e00840058532809f00940a3802100120b1415180ed052a072c95784a9025e19cc262914900d60e5c0278063080e16440f1406b978644e2033c0db098e07ba012c147004a000c2888067052a01c411981cb010a00040cc80750e5501960008084804b036c0018071269e08cc07581cb028e008403e8031004a01941548429014a024c228804f0be20e5c1dd84030a9e07f40008e1f00f24522012c07d0062036c02f800300e24d3c165823301d6072c0a38021005602dc2818485022601ac0ef8c5b04d20a2c14482230852112c012804f00de033c3118085000201fc040846502522694459890b1116270427082b3001f003c518408581b606ea012c00301d6072c1cb858d0a9e009203fc0011c3e4144059915a80f709348ab402581b6009407b8097028a01ec5678012804b009403f406b99d60354035407d81b601c416581ef0062131a038c003028e4efc10c807125560dcc195832303c607dc151815700f901c606a8d5101b601c2040d14908ca28244eb837d13d101fe019927f033206ea03ec0db04ed01e68ae915f03da455a012c529004901de83f8405133101d63a48743227101ce6a8807198724efa035c3bf00c501960be80030a19018e0a38021009e089c4cc400b8042002a030c0210446051c6a883190586002202fc14700424e2c12e828304fe4efa014c0031f0d0046014801080b300a49464057805206da02ac0290691014e014815a80a3) (q (ReplayFast.packedGroup 4 0x46248bf918f2772012c8c5819f200a1a1401792dd046e1f242f54007800a003c0099139228a149c9dc9151002a001c78c800900ba072451f8ff88013003c0038f19000a45149dc91390006453c0f58791147e49a40104007800a451407280ca800b003c0028003229e001c89c801d0162005c0558008800b0d0419f8011001a00640058023000900661a0800f0022003400191890a5e0e640b683cf1f261e1c018400d801e000c8c4917f001a3c8a00ac0130a4e000c7c381f9003217248aa801b26662b1400a845b06624af4020401b9f0e000c8a4804f0daa0dc48a7401983f2149c001801f0e920cc41b8801522be00f401240078a4e00340ec80070742006c0af802700320d2c02187770dca1d243eb9047006e2d4c6c8830d041a0fec16082dd05361d8437e83310116168c564401983b20e842ec8435086e096418687e10fc61b9c36a80371b220acc00c4027801a07641d0800702be006c0a981e102e200d437486d5086a10dc346803716a600660a082dd25b5005e00890a0801b001c2e9801b001a12a4293801707422e0c6f8815d033d005e006801b002d0036006801b2161003621283a108520d2c3bb879503d6001c1d084290696174c39791830a16067c41d40078052462c1d0800d08520d2c3bb879503d6006400684470742) (ReplayFast.packedGroup 0 0xc00880010285000e9c7914b0003003c0018013000a001c29780110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40194 : (runProg 6 (evenMask 217) (s40194,get4 s40194 0) p40194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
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
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h67 h75 h82 h83 h85 h89 h100 h110 h111 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40194 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3852,(R Z7224 u83 83),(R u65 Z29 65)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4662,Z7761,(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2065 112),(R Z5668 u100 100),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3000,Z6596,Z3000,Z3000⟩⟩,⟨⟨Z354,(R Z4084 u100 100),(R Z7360 u75 75),Z354⟩,⟨(R u96 Z1444 96),Z4926,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2240 u75 75) u111 111),Z5863,(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨(R Z3157 u121 121),(R Z6777 u75 75),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z613 u75 75),Z4282,(R (R Z7506 u82 82) u85 85),(R Z613 u75 75)⟩,⟨(R u96 Z1608 96),(R Z5212 u100 100),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2471 48),(R Z6124 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3427,(R Z6934 u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4482,(R (R (R Z7634 u25 25) u85 85) u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5410,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2762,(R Z6364 u82 82),Z2762,Z2762⟩,⟨Z3645,(R Z7089 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3877,Z7252,(R u65 Z225 65)⟩,⟨(R u96 Z1235 96),Z4714,Z7846,(R u96 Z1235 96)⟩,⟨(R Z2130 u121 121),Z5728,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z3047 u115 115) u121 121),Z6668,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z400,Z4138,(R (R (R Z7412 u25 25) u83 83) u89 89),Z400⟩,⟨(R (R Z1513 u85 85) u89 89),Z5055,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z5982 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3207 u110 110),(R (R (R Z6818 u25 25) u85 85) u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z648,(R Z4330 u100 100),(R Z7526 u82 82),Z648⟩,⟨(R u96 Z1647 96),Z5236,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2578 49),(R (R Z6190 u25 25) u89 89),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3464,(R Z6969 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4526,(R Z7661 u85 85),(R (R Z962 u3 3) u17 17)⟩,⟨Z1943,(R Z5464 u100 100),Z1943,Z1943⟩,⟨(R u55 Z2796 55),(R Z6420 u83 83),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3677,(R (R Z7119 u25 25) u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z282,Z3994,(R Z7306 u75 75),Z282⟩,⟨Z1352,Z4751,Z1352,Z1352⟩,⟨Z2166,(R Z5764 u100 100),Z2166,Z2166⟩,⟨Z3092,Z6723,Z3092,Z3092⟩⟩,⟨⟨(R u9 Z469 9),Z4194,(R Z7433 u85 85),(R u9 Z469 9)⟩,⟨(R u32 Z1535 32),Z5083,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,Z6036,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6850,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z694,(R Z4384 u100 100),(R (R Z7573 u83 83) u85 85),Z694⟩,⟨Z1712,(R Z5272 u100 100),Z1712,Z1712⟩,⟨(R Z2651 u50 50),(R Z6253 u75 75),(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3514,Z6996,Z3514,Z3514⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4568 u100 100),(R (R Z7696 u25 25) u89 89),(R Z1041 u82 82)⟩,⟨(R Z1972 u110 110),Z5505,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2890 u119 119),(R (R Z6494 u25 25) u89 89),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3760,Z7153,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4042,(R (R Z7336 u75 75) u85 85),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1409 u75 75) u89 89),Z4812,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2203,Z5812,Z2203,Z2203⟩,⟨Z3117,(R Z6748 u75 75),Z3117,Z3117⟩⟩,⟨⟨Z522,Z4230,Z7469,Z522⟩,⟨(R u32 Z1576 32),Z5176,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z6068,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩,⟨⟨Z739,Z4422,(R Z7594 u83 83),Z739⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),Z5309,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R u49 Z2698 49),(R (R Z6308 u25 25) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3595,(R (R (R Z7057 u25 25) u75 75) u89 89),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4618,(R (R Z7715 u25 25) u89 89),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2025 u111 111),Z5565,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2962,Z6533,Z2962,Z2962⟩,⟨Z3816,(R (R Z7191 u25 25) u89 89),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3860,(R Z7231 u85 85),Z158⟩,⟨(R u32 Z1203 32),Z4676,Z7776,(R u32 Z1203 32)⟩,⟨(R Z2079 u100 100),Z5683,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3009,Z6608,Z3009,Z3009⟩⟩,⟨⟨Z377,Z4098,(R Z7370 u75 75),Z377⟩,⟨(R u96 Z1451 96),Z4945,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),Z5867,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3166,(R (R (R Z6795 u25 25) u82 82) u89 89),Z3166,Z3166⟩⟩,⟨⟨Z618,Z4290,(R (R (R Z7512 u25 25) u82 82) u89 89),Z618⟩,⟨(R u32 Z1630 32),Z5216,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2484 112),Z6130,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3436,(R (R (R Z6948 u25 25) u82 82) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4490,(R (R (R Z7638 u25 25) u85 85) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1901,Z5417,Z1901,Z1901⟩,⟨Z2774,(R Z6372 u82 82),Z2774,Z2774⟩,⟨Z3654,(R Z7097 u83 83),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3881,Z7273,(R u65 Z238 65)⟩,⟨(R u96 Z1242 96),Z4722,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z5739,Z2136,Z2136⟩,⟨Z3054,Z6688,Z3054,Z3054⟩⟩,⟨⟨Z405,Z4154,(R Z7417 u83 83),Z405⟩,⟨(R (R Z1517 u85 85) u89 89),Z5059,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨(R u55 Z3222 55),(R Z6823 u85 85),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z660,Z4342,(R Z7533 u82 82),Z660⟩,⟨(R u96 Z1651 96),Z5242,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u55 (R u49 Z2588 49) 55),Z6204,(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,⟨Z3489,(R Z6974 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z992,Z4536,(R Z7666 u85 85),Z992⟩,⟨Z1950,Z5478,Z1950,Z1950⟩,⟨(R u55 Z2810 55),(R Z6448 u83 83),(R u55 Z2810 55),(R u55 Z2810 55)⟩,⟨Z3710,(R (R Z7123 u25 25) u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z289,Z4006,(R (R Z7311 u75 75) u82 82),Z289⟩,⟨(R (R Z1357 u82 82) u89 89),Z4771,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2176,(R Z5782 u100 100),Z2176,Z2176⟩,⟨Z3099,(R Z6732 u75 75),Z3099,Z3099⟩⟩,⟨⟨Z478,Z4202,(R (R Z7437 u25 25) u89 89),Z478⟩,⟨(R u96 Z1549 96),Z5101,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6041,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6858,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z703,Z4394,(R (R (R Z7580 u25 25) u83 83) u89 89),Z703⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5281,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6261 u75 75),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3521,Z7004,Z3521,Z3521⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z4578 u100 100),(R (R Z7700 u25 25) u89 89),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1977,Z5523,Z1977,Z1977⟩,⟨(R u49 Z2898 49),(R (R Z6504 u25 25) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3764,Z7161,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z329,Z4054,(R (R (R Z7344 u25 25) u75 75) u89 89),Z329⟩,⟨Z1413,Z4879,Z1413,Z1413⟩,⟨Z2207,Z5824,Z2207,Z2207⟩,⟨Z3126,Z6754,Z3126,Z3126⟩⟩,⟨⟨Z531,Z4242,Z7486,Z531⟩,⟨(R u32 Z1580 32),Z5184,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6092,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3380,(R Z6903 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z743,Z4434,(R Z7598 u83 83),Z743⟩,⟨Z1821,(R Z5353 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z6317,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,(R Z7066 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4628,(R (R Z7720 u25 25) u89 89),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2030,Z5583,Z2030,Z2030⟩,⟨(R Z2970 u50 50),Z6548,(R Z2970 u50 50),(R Z2970 u50 50)⟩,⟨Z3823,(R (R Z7203 u82 82) u85 85),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3864,(R (R Z7239 u25 25) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1212 32),Z4686,Z7785,(R u32 Z1212 32)⟩,⟨Z2089,Z5701,Z2089,Z2089⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨Z382,Z4110,(R (R Z7399 u82 82) u85 85),Z382⟩,⟨(R u96 Z1458 96),Z4985,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z5872,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R Z6799 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u9 Z624 9),Z4300,(R (R (R Z7516 u25 25) u82 82) u89 89),(R u9 Z624 9)⟩,⟨(R u32 Z1635 32),Z5221,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u49 Z2499 49),Z6144,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3452,(R Z6954 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z894,Z4500,(R Z7645 u85 85),Z894⟩,⟨Z1920,Z5430,Z1920,Z1920⟩,⟨(R Z2781 u114 114),(R Z6400 u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3661,(R Z7101 u83 83),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z263,Z3885,Z7290,Z263⟩,⟨Z1250,Z4732,Z1250,Z1250⟩,⟨Z2146,Z5746,Z2146,Z2146⟩,⟨Z3077,Z6712,Z3077,Z3077⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4166,(R (R (R Z7423 u25 25) u85 85) u89 89),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1521 32),Z5064,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,Z6012,Z2311,Z2311⟩,⟨Z3234,(R (R Z6832 u25 25) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z669 u73 73),Z4354,(R Z7549 u82 82),(R Z669 u73 73)⟩,⟨(R u96 Z1655 96),Z5256,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2628,Z6228,Z2628,Z2628⟩,⟨Z3498,(R (R Z6983 u25 25) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z1014,Z4546,(R Z7681 u85 85),Z1014⟩,⟨Z1956,Z5486,Z1956,Z1956⟩,⟨Z2853,(R Z6456 u85 85),Z2853,Z2853⟩,⟨Z3719,Z7132,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4018,(R (R (R (R Z7321 u25 25) u75 75) u83 83) u89 89),(R Z296 u66 66)⟩,⟨Z1369,Z4777,Z1369,Z1369⟩,⟨(R Z2183 u110 110),Z5792,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3104,(R Z6736 u85 85),Z3104,Z3104⟩⟩,⟨⟨Z504,Z4212,(R (R Z7442 u25 25) u89 89),Z504⟩,⟨(R u96 Z1559 96),Z5143,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R (R Z6057 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,(R Z6887 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u110 110),Z4402,(R (R (R Z7585 u25 25) u83 83) u89 89),(R Z720 u110 110)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5296,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2681,(R Z6284 u75 75),Z2681,Z2681⟩,⟨Z3564,Z7017,Z3564,Z3564⟩⟩,⟨⟨Z1100,Z4592,(R (R Z7705 u25 25) u89 89),Z1100⟩,⟨Z1990,(R Z5550 u100 100),Z1990,Z1990⟩,⟨(R u49 Z2910 49),(R (R Z6508 u25 25) u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩,⟨Z3771,(R (R Z7174 u75 75) u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z336,Z4064,(R (R (R Z7348 u25 25) u75 75) u89 89),Z336⟩,⟨(R u32 Z1420 32),(R Z4911 u100 100),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,Z5836,Z2214,Z2214⟩,⟨Z3139,(R (R Z6765 u75 75) u82 82),Z3139,Z3139⟩⟩,⟨⟨Z588,Z4258,(R (R Z7492 u82 82) u83 83),Z588⟩,⟨(R u96 Z1600 96),Z5189,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z6109,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3388,Z6914,Z3388,Z3388⟩⟩,⟨⟨Z749,Z4450,(R Z7607 u83 83),Z749⟩,⟨Z1834,Z5371,Z1834,Z1834⟩,⟨Z2748,Z6341,Z2748,Z2748⟩,⟨Z3620,(R (R Z7071 u25 25) u89 89),Z3620,Z3620⟩⟩,⟨⟨Z1159,Z4638,(R (R Z7725 u25 25) u89 89),Z1159⟩,⟨(R u48 Z2041 48),Z5603,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,Z6564,Z2988,Z2988⟩,⟨Z3828,(R Z7208 u82 82),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3873,(R (R Z7243 u25 25) u89 89),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1219 32),Z4698,Z7803,(R u32 Z1219 32)⟩,⟨(R u9 Z2099 9),Z5707,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3032,Z6648,Z3032,Z3032⟩⟩,⟨⟨Z389,Z4124,(R Z7404 u82 82),Z389⟩,⟨Z1486,Z5022,Z1486,Z1486⟩,⟨(R u48 Z2261 48),Z5946,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R Z6809 u83 83),Z3191,Z3191⟩⟩,⟨⟨(R u9 Z631 9),Z4314,(R (R (R Z7521 u25 25) u82 82) u89 89),(R u9 Z631 9)⟩,⟨(R u96 Z1643 96),Z5228,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2520 113),Z6164,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3458,(R (R (R Z6960 u25 25) u83 83) u89 89),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4512,(R Z7652 u85 85),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1930,Z5442,Z1930,Z1930⟩,⟨(R Z2786 u114 114),(R (R (R Z6407 u25 25) u83 83) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3670,(R Z7110 u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z275,Z3982,(R (R (R Z7296 u25 25) u75 75) u89 89),Z275⟩,⟨(R Z1328 u25 25),Z4737,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2159,Z5750,Z2159,Z2159⟩,⟨Z3082,(R Z6719 u85 85),Z3082,Z3082⟩⟩,⟨⟨(R u9 Z462 9),Z4182,(R Z7428 u85 85),(R u9 Z462 9)⟩,⟨(R u32 Z1531 32),Z5068,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z6026,Z2315,Z2315⟩,⟨(R (R Z3261 u111 111) u119 119),(R (R Z6837 u25 25) u89 89),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z678,Z4370,(R (R (R (R Z7567 u25 25) u83 83) u85 85) u89 89),Z678⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5261,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2646,(R (R Z6248 u75 75) u85 85),Z2646,Z2646⟩,⟨Z3505,(R (R Z6987 u25 25) u89 89),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z4558 u100 100),(R (R Z7691 u25 25) u89 89),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1963,Z5501,Z1963,Z1963⟩,⟨Z2882,(R Z6476 u85 85),Z2882,Z2882⟩,⟨Z3741,Z7146,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z308,Z4030,(R (R Z7329 u75 75) u83 83),Z308⟩,⟨(R Z1383 u25 25),Z4782,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2188 u110 110),Z5803,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3109,Z6740,Z3109,Z3109⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4220,Z7454,(R (R Z510 u66 66) u73 73)⟩,⟨Z1572,Z5158,Z1572,Z1572⟩,⟨(R u48 Z2359 48),Z6061,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,Z6892,Z3333,Z3333⟩⟩,⟨⟨Z735,Z4410,(R Z7589 u83 83),Z735⟩,⟨(R (R Z1788 u3 3) u33 33),Z5305,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u49 Z2688 49),(R Z6304 u85 85),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3589,Z7028,Z3589,Z3589⟩⟩,⟨⟨Z1105,Z4602,(R (R Z7710 u25 25) u89 89),Z1105⟩,⟨Z2007,Z5559,Z2007,Z2007⟩,⟨Z2952,(R (R Z6524 u25 25) u89 89),Z2952,Z2952⟩,⟨Z3794,(R Z7181 u75 75),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4074,(R Z7353 u75 75),(R Z349 u67 67)⟩,⟨(R u32 Z1430 32),Z4921,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,Z5850,Z2229,Z2229⟩,⟨(R Z3152 u121 121),(R Z6769 u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z606,Z4270,(R (R Z7502 u82 82) u85 85),Z606⟩,⟨(R u96 Z1604 96),Z5203,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2460 48),(R Z6114 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3394,(R Z6926 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4466,(R Z7617 u83 83),(R (R Z773 u75 75) u111 111)⟩,⟨Z1844,(R Z5381 u100 100),Z1844,Z1844⟩,⟨(R Z2755 u50 50),(R (R Z6354 u82 82) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3639,(R (R Z7083 u82 82) u85 85),Z3639,Z3639⟩⟩,⟨⟨(R u55 Z1164 55),Z4650,(R (R Z7732 u25 25) u89 89),(R u55 Z1164 55)⟩,⟨(R u48 Z2048 48),Z5643,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2995 u121 121),Z6580,(R Z2995 u121 121),(R Z2995 u121 121)⟩,⟨Z3832,(R (R (R Z7216 u25 25) u83 83) u89 89),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7225 u83 83),(R u65 Z30 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4666,Z7770,(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2070 112),(R Z5669 u100 100),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3004,Z6600,Z3004,Z3004⟩⟩,⟨⟨Z366,Z4086,(R Z7363 u75 75),Z366⟩,⟨(R u96 Z1445 96),Z4932,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2241 u75 75) u111 111),Z5864,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3158,(R (R Z6782 u25 25) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z614 u75 75),Z4284,(R (R Z7509 u82 82) u85 85),(R Z614 u75 75)⟩,⟨Z1624,Z5213,Z1624,Z1624⟩,⟨(R u112 Z2481 112),(R (R Z6125 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3432,(R (R Z6935 u25 25) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4484,(R (R (R Z7635 u25 25) u85 85) u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5411,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2764,(R Z6365 u82 82),Z2764,Z2764⟩,⟨Z3649,(R Z7090 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,Z7254,(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),Z4716,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5731,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3049 u115 115) u121 121),Z6672,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z401,Z4142,(R Z7413 u83 83),Z401⟩,⟨(R (R Z1514 u85 85) u89 89),Z5056,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z5987 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3208 u110 110),(R Z6819 u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z652,(R Z4332 u100 100),(R Z7528 u82 82),Z652⟩,⟨(R u96 Z1648 96),(R Z5237 u100 100),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2579 49),(R (R Z6191 u25 25) u89 89),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R (R (R Z6971 u25 25) u85 85) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z989,Z4530,(R Z7662 u85 85),Z989⟩,⟨Z1945,(R Z5472 u100 100),Z1945,Z1945⟩,⟨(R u55 Z2797 55),(R Z6425 u83 83),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3703,(R (R Z7120 u25 25) u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z283,Z3996,(R (R (R Z7307 u75 75) u82 82) u83 83),Z283⟩,⟨(R (R Z1354 u82 82) u89 89),Z4768,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2170,(R Z5767 u100 100),Z2170,Z2170⟩,⟨Z3093,Z6725,Z3093,Z3093⟩⟩,⟨⟨Z471,Z4196,(R (R Z7434 u25 25) u89 89),Z471⟩,⟨(R u96 Z1546 96),Z5091,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,(R Z6037 u75 75),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6853,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z695,Z4386,(R (R Z7576 u83 83) u85 85),Z695⟩,⟨Z1723,(R Z5275 u100 100),Z1723,Z1723⟩,⟨(R Z2652 u50 50),(R Z6256 u75 75),(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3515,Z6999,Z3515,Z3515⟩⟩,⟨⟨Z1044,(R Z4570 u100 100),(R (R Z7697 u25 25) u89 89),Z1044⟩,⟨(R Z1974 u110 110),Z5506,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2891 u119 119),(R (R Z6500 u25 25) u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3761,Z7155,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4046,(R (R Z7337 u75 75) u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z4848,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2204,Z5813,Z2204,Z2204⟩,⟨Z3118,(R Z6750 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u9 Z524 9),Z4234,Z7476,(R u9 Z524 9)⟩,⟨(R u32 Z1577 32),Z5179,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z6076,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,Z6899,Z3372,Z3372⟩⟩,⟨⟨Z740,Z4426,(R Z7595 u83 83),Z740⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z5312,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u49 Z2699 49),Z6309,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3613,(R Z7059 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4622,(R (R Z7716 u25 25) u89 89),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2027 u111 111) u119 119),Z5571,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2965,Z6536,Z2965,Z2965⟩,⟨Z3817,Z7196,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3861,(R Z7233 u85 85),Z159⟩,⟨(R u32 Z1206 32),Z4678,Z7777,(R u32 Z1206 32)⟩,⟨Z2083,Z5685,Z2083,Z2083⟩,⟨Z3011,Z6612,Z3011,Z3011⟩⟩,⟨⟨Z378,Z4100,(R Z7372 u75 75),Z378⟩,⟨(R u96 Z1452 96),Z4957,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z5869,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3167,(R Z6796 u82 82),Z3167,Z3167⟩⟩,⟨⟨(R u9 Z619 9),Z4292,(R (R (R Z7513 u25 25) u82 82) u89 89),(R u9 Z619 9)⟩,⟨(R u32 Z1632 32),Z5217,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2485 112),Z6132,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3437,(R Z6949 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4492,(R (R (R Z7640 u25 25) u85 85) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1905,Z5423,Z1905,Z1905⟩,⟨Z2775,(R Z6373 u82 82),Z2775,Z2775⟩,⟨Z3656,(R Z7098 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z247,Z3882,Z7280,Z247⟩,⟨(R u96 Z1244 96),Z4724,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2141,Z5743,Z2141,Z2141⟩,⟨Z3061,Z6704,Z3061,Z3061⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4158,(R Z7418 u83 83),(R u9 (R u1 Z408 1) 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5061,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2300,Z6004,Z2300,Z2300⟩,⟨Z3223,(R (R Z6829 u25 25) u89 89),Z3223,Z3223⟩⟩,⟨⟨(R Z665 u73 73),Z4346,(R Z7534 u82 82),(R Z665 u73 73)⟩,⟨(R u96 Z1652 96),(R Z5248 u100 100),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2589 49),Z6205,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3491,(R Z6977 u85 85),Z3491,Z3491⟩⟩,⟨⟨Z993,Z4538,(R Z7670 u85 85),Z993⟩,⟨Z1951,Z5479,Z1951,Z1951⟩,⟨(R u55 Z2813 55),(R (R (R Z6449 u25 25) u85 85) u89 89),(R u55 Z2813 55),(R u55 Z2813 55)⟩,⟨Z3713,(R (R Z7125 u25 25) u89 89),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z293,(R Z4010 u100 100),(R (R Z7313 u75 75) u82 82),Z293⟩,⟨(R (R Z1358 u82 82) u89 89),Z4773,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2177,(R Z5785 u100 100),Z2177,Z2177⟩,⟨Z3100,Z6733,Z3100,Z3100⟩⟩,⟨⟨Z497,Z4204,(R (R Z7438 u25 25) u89 89),Z497⟩,⟨(R u96 Z1556 96),Z5113,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6044,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6863,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z705,Z4396,(R (R (R Z7581 u25 25) u83 83) u89 89),Z705⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5283,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R Z6262 u75 75),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3524,Z7007,Z3524,Z3524⟩⟩,⟨⟨Z1095,(R Z4582 u100 100),(R (R Z7702 u25 25) u89 89),Z1095⟩,⟨Z1978,Z5530,Z1978,Z1978⟩,⟨(R u49 Z2901 49),(R (R Z6505 u25 25) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3765,Z7162,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z330,Z4056,(R (R (R Z7345 u25 25) u75 75) u89 89),Z330⟩,⟨(R u32 Z1414 32),Z4899,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2208,Z5832,Z2208,Z2208⟩,⟨Z3133,Z6755,Z3133,Z3133⟩⟩,⟨⟨(R Z537 u3 3),Z4246,Z7487,(R Z537 u3 3)⟩,⟨(R u32 Z1581 32),Z5185,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z6100,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,(R Z6905 u85 85),Z3384,Z3384⟩⟩,⟨⟨Z745,Z4438,(R Z7599 u83 83),Z745⟩,⟨Z1822,Z5359,Z1822,Z1822⟩,⟨(R u113 Z2724 113),Z6318,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3617,(R Z7068 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R Z1147 u82 82),Z4630,(R (R Z7721 u25 25) u89 89),(R Z1147 u82 82)⟩,⟨(R u48 Z2032 48),Z5585,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2971 u50 50),Z6552,(R Z2971 u50 50),(R Z2971 u50 50)⟩,⟨Z3824,(R (R (R Z7204 u25 25) u82 82) u89 89),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3866,(R (R Z7240 u25 25) u89 89),Z184⟩,⟨(R u32 Z1215 32),Z4690,Z7789,(R u32 Z1215 32)⟩,⟨(R u9 Z2090 9),Z5702,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3023,Z6632,Z3023,Z3023⟩⟩,⟨⟨Z383,Z4114,(R (R (R Z7400 u25 25) u82 82) u89 89),Z383⟩,⟨Z1463,Z5001,Z1463,Z1463⟩,⟨(R u48 Z2255 48),Z5879,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,(R Z6800 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u9 Z625 9),Z4302,(R (R (R Z7517 u25 25) u82 82) u89 89),(R u9 Z625 9)⟩,⟨(R u32 Z1637 32),Z5222,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z6148,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3454,(R Z6957 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4502,(R Z7647 u85 85),(R (R Z905 u17 17) u50 50)⟩,⟨Z1922,Z5432,Z1922,Z1922⟩,⟨(R Z2782 u114 114),(R (R Z6402 u83 83) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3663,(R (R (R Z7107 u25 25) u85 85) u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z267,Z3886,Z7291,Z267⟩,⟨Z1307,Z4733,Z1307,Z1307⟩,⟨Z2150,Z5747,Z2150,Z2150⟩,⟨Z3078,Z6714,Z3078,Z3078⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4168,(R Z7424 u85 85),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1522 32),Z5065,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,Z6020,Z2312,Z2312⟩,⟨Z3250,(R (R Z6833 u25 25) u89 89),Z3250,Z3250⟩⟩,⟨⟨(R Z670 u73 73),Z4358,(R Z7552 u82 82),(R Z670 u73 73)⟩,⟨(R u96 Z1656 96),Z5257,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2634,Z6232,Z2634,Z2634⟩,⟨Z3500,(R (R Z6984 u25 25) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z1015,Z4550,(R (R Z7688 u25 25) u89 89),Z1015⟩,⟨Z1957,Z5487,Z1957,Z1957⟩,⟨Z2866,(R Z6460 u85 85),Z2866,Z2866⟩,⟨Z3733,Z7139,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4020,(R (R Z7323 u75 75) u83 83),(R Z298 u66 66)⟩,⟨Z1377,Z4778,Z1377,Z1377⟩,⟨(R Z2184 u110 110),Z5794,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3105,(R (R Z6737 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z4214 u100 100),(R (R Z7443 u25 25) u89 89),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1560 96),Z5146,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R (R Z6058 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,(R Z6888 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u110 110),Z4404,(R (R (R Z7586 u25 25) u83 83) u89 89),(R Z721 u110 110)⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z6292 u75 75),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3566,Z7020,Z3566,Z3566⟩⟩,⟨⟨Z1101,Z4594,(R (R Z7706 u25 25) u89 89),Z1101⟩,⟨(R u55 Z1993 55),Z5551,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2946,(R (R Z6512 u25 25) u89 89),Z2946,Z2946⟩,⟨Z3773,(R (R (R Z7177 u25 25) u75 75) u89 89),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z346,Z4066,(R (R (R Z7350 u25 25) u75 75) u89 89),Z346⟩,⟨(R u32 Z1424 32),Z4912,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z5837,Z2217,Z2217⟩,⟨Z3141,(R (R Z6766 u75 75) u83 83),Z3141,Z3141⟩⟩,⟨⟨Z590,Z4260,(R (R Z7495 u82 82) u83 83),Z590⟩,⟨(R u96 Z1601 96),Z5192,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),Z6110,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3390,Z6915,Z3390,Z3390⟩⟩,⟨⟨Z764,Z4454,(R Z7611 u83 83),Z764⟩,⟨Z1840,Z5372,Z1840,Z1840⟩,⟨Z2749,Z6343,Z2749,Z2749⟩,⟨Z3632,Z7076,Z3632,Z3632⟩⟩,⟨⟨Z1160,Z4642,(R (R Z7726 u25 25) u89 89),Z1160⟩,⟨(R u48 Z2044 48),Z5606,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,Z6568,Z2991,Z2991⟩,⟨Z3829,(R Z7209 u82 82),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3874,(R (R Z7245 u25 25) u89 89),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1221 32),Z4702,Z7811,(R u32 Z1221 32)⟩,⟨(R u9 Z2102 9),(R Z5712 u100 100),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3035,Z6652,Z3035,Z3035⟩⟩,⟨⟨Z391,Z4126,(R Z7406 u82 82),Z391⟩,⟨(R Z1489 u25 25),Z5047,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2269 112),Z5956,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3193,(R Z6810 u83 83),Z3193,Z3193⟩⟩,⟨⟨Z634,Z4318,(R Z7522 u82 82),Z634⟩,⟨(R u96 Z1644 96),Z5230,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z6168,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3460,(R Z6961 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z941,(R Z4514 u100 100),(R Z7654 u85 85),Z941⟩,⟨Z1931,Z5453,Z1931,Z1931⟩,⟨(R u55 Z2791 55),(R (R (R Z6408 u25 25) u83 83) u89 89),(R u55 Z2791 55),(R u55 Z2791 55)⟩,⟨Z3672,(R Z7112 u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z276,Z3984,(R Z7297 u75 75),Z276⟩,⟨(R Z1330 u25 25),Z4740,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2162,Z5751,Z2162,Z2162⟩,⟨Z3086,(R (R Z6720 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u9 Z463 9),Z4186,(R Z7429 u85 85),(R u9 Z463 9)⟩,⟨(R u32 Z1532 32),Z5069,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,Z6028,Z2318,Z2318⟩,⟨(R (R Z3262 u111 111) u119 119),(R (R Z6838 u25 25) u89 89),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z680,Z4374,(R (R Z7568 u83 83) u85 85),Z680⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R (R (R Z6249 u25 25) u75 75) u89 89),Z2647,Z2647⟩,⟨Z3506,(R (R Z6989 u25 25) u89 89),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z4560 u100 100),(R (R Z7692 u25 25) u89 89),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1966,Z5502,Z1966,Z1966⟩,⟨Z2885,(R Z6484 u85 85),Z2885,Z2885⟩,⟨Z3756,Z7147,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z309,Z4034,(R (R Z7330 u75 75) u83 83),Z309⟩,⟨Z1385,Z4783,Z1385,Z1385⟩,⟨Z2189,Z5807,Z2189,Z2189⟩,⟨Z3111,Z6742,Z3111,Z3111⟩⟩,⟨⟨(R u9 Z513 9),Z4222,Z7455,(R u9 Z513 9)⟩,⟨(R u32 Z1573 32),Z5161,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z6062,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,Z6893,Z3335,Z3335⟩⟩,⟨⟨Z736,Z4414,(R Z7590 u83 83),Z736⟩,⟨(R (R Z1789 u3 3) u33 33),Z5306,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z6305 u25 25) u89 89),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3591,(R (R Z7042 u25 25) u89 89),Z3591,Z3591⟩⟩,⟨⟨Z1114,Z4606,(R (R Z7711 u25 25) u89 89),Z1114⟩,⟨Z2010,Z5562,Z2010,Z2010⟩,⟨Z2956,(R (R Z6528 u25 25) u89 89),Z2956,Z2956⟩,⟨Z3799,(R Z7185 u75 75),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4078,(R Z7355 u75 75),(R Z351 u67 67)⟩,⟨(R u32 Z1431 32),Z4922,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2236 u111 111),Z5853,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3153 u121 121),(R Z6770 u75 75),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z607,(R Z4274 u100 100),(R (R Z7503 u82 82) u85 85),Z607⟩,⟨(R u96 Z1605 96),Z5206,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2464 48),(R Z6118 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3395,(R Z6927 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R Z774 u111 111),Z4470,(R Z7618 u83 83),(R Z774 u111 111)⟩,⟨Z1871,Z5402,Z1871,Z1871⟩,⟨(R Z2756 u50 50),(R (R (R Z6357 u25 25) u82 82) u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3641,(R (R (R Z7084 u25 25) u82 82) u89 89),Z3641,Z3641⟩⟩,⟨⟨(R u55 Z1167 55),Z4654,Z7734,(R u55 Z1167 55)⟩,⟨(R u48 Z2050 48),Z5649,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6581,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3842,(R Z7217 u83 83),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3855,(R (R (R Z7227 u25 25) u85 85) u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4670,Z7771,(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2071 112),(R Z5671 u100 100),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,Z6604,Z3005,Z3005⟩⟩,⟨⟨Z374,Z4090,(R Z7364 u75 75),Z374⟩,⟨(R u96 Z1446 96),Z4936,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,Z5865,Z2242,Z2242⟩,⟨Z3163,Z6787,Z3163,Z3163⟩⟩,⟨⟨(R Z616 u75 75),Z4286,(R (R Z7510 u82 82) u85 85),(R Z616 u75 75)⟩,⟨(R u32 Z1627 32),Z5214,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2482 112),(R (R Z6127 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3433,Z6940,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4486,(R (R (R Z7636 u25 25) u85 85) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5414,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2768,(R Z6368 u82 82),Z2768,Z2768⟩,⟨Z3651,(R Z7092 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3879,Z7263,(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),Z4718,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5733,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R (R Z3051 u115 115) u121 121),Z6680,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z403,Z4146,(R Z7415 u83 83),Z403⟩,⟨(R Z1515 u89 89),Z5057,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2287 112),Z5992,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3210 u110 110),(R Z6820 u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z653,Z4334,(R Z7529 u82 82),Z653⟩,⟨(R u96 Z1649 96),Z5239,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u55 (R u49 Z2586 49) 55),Z6193,(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,⟨Z3467,(R Z6972 u85 85),Z3467,Z3467⟩⟩,⟨⟨Z990,Z4532,(R Z7664 u85 85),Z990⟩,⟨Z1946,Z5473,Z1946,Z1946⟩,⟨(R u55 Z2807 55),(R Z6428 u83 83),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3704,(R (R Z7121 u25 25) u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z287,Z3998,(R (R (R (R Z7309 u25 25) u75 75) u82 82) u89 89),Z287⟩,⟨(R (R Z1355 u82 82) u89 89),Z4769,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2171,(R Z5779 u100 100),Z2171,Z2171⟩,⟨Z3094,Z6726,Z3094,Z3094⟩⟩,⟨⟨Z472,Z4198,(R (R Z7435 u25 25) u89 89),Z472⟩,⟨(R u96 Z1547 96),Z5093,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R Z6039 u75 75),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6854,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z697,Z4390,(R (R (R Z7578 u25 25) u83 83) u89 89),Z697⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5276 u100 100),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2672,(R Z6257 u75 75),Z2672,Z2672⟩,⟨Z3517,Z7000,Z3517,Z3517⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z4574 u100 100),(R (R Z7698 u25 25) u89 89),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1975 u110 110),Z5508,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2892,(R (R Z6502 u25 25) u89 89),Z2892,Z2892⟩,⟨Z3762,Z7157,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4050,(R (R Z7341 u75 75) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1411 u75 75) u83 83),Z4854,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2205,Z5814,Z2205,Z2205⟩,⟨Z3121,(R Z6751 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R u9 Z525 9),Z4236,Z7478,(R u9 Z525 9)⟩,⟨(R u32 Z1578 32),Z5181,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),Z6080,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨Z741,(R Z4430 u100 100),(R Z7596 u83 83),Z741⟩,⟨Z1819,(R Z5330 u100 100),Z1819,Z1819⟩,⟨(R u49 Z2700 49),Z6312,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3614,(R Z7061 u75 75),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4624,(R (R Z7717 u25 25) u89 89),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5581,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R Z2967 u50 50),Z6540,(R Z2967 u50 50),(R Z2967 u50 50)⟩,⟨Z3820,Z7199,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3862,(R Z7235 u85 85),Z160⟩,⟨(R u32 Z1209 32),Z4680,Z7780,(R u32 Z1209 32)⟩,⟨Z2084,Z5691,Z2084,Z2084⟩,⟨Z3012,Z6620,Z3012,Z3012⟩⟩,⟨⟨Z379,Z4102,(R Z7380 u75 75),Z379⟩,⟨(R u96 Z1456 96),Z4965,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z5870,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3176,(R Z6797 u82 82),Z3176,Z3176⟩⟩,⟨⟨Z621,Z4294,(R (R (R Z7514 u25 25) u82 82) u89 89),Z621⟩,⟨(R u32 Z1633 32),Z5218,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6136,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3439,(R Z6950 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4494,(R (R (R Z7641 u25 25) u85 85) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1906,Z5427,Z1906,Z1906⟩,⟨Z2776,(R Z6380 u82 82),Z2776,Z2776⟩,⟨Z3658,(R Z7099 u83 83),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z261,Z3883,Z7281,Z261⟩,⟨(R u96 Z1245 96),Z4726,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,Z5744,Z2144,Z2144⟩,⟨Z3068,Z6708,Z3068,Z3068⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4160,(R Z7421 u83 83),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1519,Z5062,Z1519,Z1519⟩,⟨Z2303,Z6005,Z2303,Z2303⟩,⟨(R u55 Z3228 55),(R (R Z6830 u25 25) u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z666 u73 73),Z4348,(R Z7537 u82 82),(R Z666 u73 73)⟩,⟨(R u96 Z1653 96),Z5250,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2590 49),Z6209,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,(R Z6981 u85 85),Z3495,Z3495⟩⟩,⟨⟨Z999,Z4540,(R Z7673 u85 85),Z999⟩,⟨Z1953,Z5480,Z1953,Z1953⟩,⟨Z2840,(R (R (R Z6450 u25 25) u85 85) u89 89),Z2840,Z2840⟩,⟨Z3715,(R (R Z7126 u25 25) u89 89),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4012 u100 100),(R (R Z7314 u75 75) u82 82),(R Z294 u66 66)⟩,⟨(R Z1359 u82 82),(R Z4774 u100 100),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2178,(R Z5787 u100 100),Z2178,Z2178⟩,⟨Z3101,(R Z6734 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z498,Z4206,(R (R Z7439 u25 25) u89 89),Z498⟩,⟨(R u96 Z1557 96),Z5131,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6045 u82 82),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6869,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z714,Z4398,(R (R (R Z7582 u25 25) u83 83) u89 89),Z714⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z5288,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z6272 u75 75),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3525,Z7008,Z3525,Z3525⟩⟩,⟨⟨Z1096,(R Z4586 u100 100),(R (R Z7703 u25 25) u89 89),Z1096⟩,⟨Z1988,(R Z5543 u100 100),Z1988,Z1988⟩,⟨(R u49 Z2904 49),(R (R Z6506 u25 25) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3767,Z7166,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z334,Z4058,(R (R (R Z7346 u25 25) u75 75) u89 89),Z334⟩,⟨(R u32 Z1418 32),Z4900,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2209,Z5833,Z2209,Z2209⟩,⟨Z3134,Z6758,Z3134,Z3134⟩⟩,⟨⟨Z565,Z4250,(R (R (R (R Z7490 u25 25) u82 82) u83 83) u89 89),Z565⟩,⟨(R u32 Z1582 32),Z5186,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R Z6105 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,(R (R Z6906 u25 25) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z747,Z4442,(R Z7603 u83 83),Z747⟩,⟨Z1824,Z5360,Z1824,Z1824⟩,⟨(R (R Z2731 u85 85) u119 119),Z6320,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3618,(R Z7069 u83 83),Z3618,Z3618⟩⟩,⟨⟨Z1148,Z4634,(R (R Z7722 u25 25) u89 89),Z1148⟩,⟨(R u48 Z2035 48),Z5592,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,Z6557,Z2984,Z2984⟩,⟨Z3825,(R Z7205 u82 82),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3868,(R (R Z7241 u25 25) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z4694,Z7790,(R u32 Z1216 32)⟩,⟨(R u9 Z2093 9),Z5704,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3025,Z6636,Z3025,Z3025⟩⟩,⟨⟨Z385,Z4118,(R Z7401 u82 82),Z385⟩,⟨Z1466,Z5007,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z5914,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3184,(R (R (R Z6807 u25 25) u83 83) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z628,Z4306,(R (R (R Z7519 u25 25) u82 82) u89 89),Z628⟩,⟨(R u32 Z1639 32),(R Z5225 u100 100),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2516 113),Z6152,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,(R Z6958 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4506,(R Z7649 u85 85),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1923,Z5436,Z1923,Z1923⟩,⟨(R Z2783 u114 114),(R (R Z6404 u83 83) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3665,(R Z7108 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3974,(R (R Z7293 u75 75) u82 82),(R (R Z270 u2 2) u5 5)⟩,⟨Z1325,Z4734,Z1325,Z1325⟩,⟨Z2153,Z5748,Z2153,Z2153⟩,⟨Z3080,(R Z6717 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4174,(R Z7425 u85 85),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1523 32),Z5066,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,Z6022,Z2313,Z2313⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z6834 u25 25) u89 89),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z671,Z4362,(R Z7555 u82 82),Z671⟩,⟨(R u96 Z1657 96),(R Z5258 u100 100),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2636,(R (R Z6237 u75 75) u82 82),Z2636,Z2636⟩,⟨Z3501,(R (R Z6985 u25 25) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z1034,(R Z4554 u100 100),(R (R Z7689 u25 25) u89 89),Z1034⟩,⟨Z1960,Z5492,Z1960,Z1960⟩,⟨Z2878,(R Z6464 u85 85),Z2878,Z2878⟩,⟨Z3735,Z7140,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4022,(R (R Z7325 u75 75) u83 83),(R Z299 u66 66)⟩,⟨Z1378,Z4779,Z1378,Z1378⟩,⟨(R Z2185 u110 110),Z5795,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3106,Z6738,Z3106,Z3106⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z4216 u100 100),Z7448,(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1561 96),Z5147,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R (R Z6059 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R Z6889 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R Z723 u110 110),Z4406,(R (R (R Z7587 u25 25) u83 83) u89 89),(R Z723 u110 110)⟩,⟨Z1770,Z5303,Z1770,Z1770⟩,⟨(R u49 Z2686 49),(R Z6293 u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3569,Z7022,Z3569,Z3569⟩⟩,⟨⟨Z1102,Z4598,(R (R Z7707 u25 25) u89 89),Z1102⟩,⟨(R u55 Z1996 55),Z5555,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2947,(R (R Z6516 u25 25) u89 89),Z2947,Z2947⟩,⟨Z3774,(R Z7178 u75 75),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4068,(R (R (R Z7351 u25 25) u75 75) u89 89),(R Z347 u67 67)⟩,⟨(R u32 Z1425 32),Z4916,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z5848,Z2218,Z2218⟩,⟨Z3147,(R (R Z6767 u75 75) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z591,Z4262,(R (R Z7499 u82 82) u83 83),Z591⟩,⟨(R u96 Z1602 96),Z5193,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z6112,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3392,(R (R (R Z6921 u25 25) u75 75) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z771 u75 75),Z4458,(R Z7615 u83 83),(R Z771 u75 75)⟩,⟨Z1842,(R Z5376 u100 100),Z1842,Z1842⟩,⟨Z2750,Z6344,Z2750,Z2750⟩,⟨Z3633,Z7081,Z3633,Z3633⟩⟩,⟨⟨(R u55 Z1161 55),Z4644,(R (R Z7730 u25 25) u89 89),(R u55 Z1161 55)⟩,⟨(R u48 Z2045 48),Z5618,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6572,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3830,(R Z7210 u82 82),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z193 u66 66) u100 100),Z3875,(R (R Z7246 u25 25) u89 89),(R (R Z193 u66 66) u100 100)⟩,⟨(R u96 Z1229 96),Z4706,Z7824,(R u96 Z1229 96)⟩,⟨(R Z2104 u33 33),Z5721,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3044,Z6656,Z3044,Z3044⟩⟩,⟨⟨Z392,Z4130,(R Z7409 u82 82),Z392⟩,⟨Z1502,Z5051,Z1502,Z1502⟩,⟨(R u112 Z2274 112),Z5958,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3202,(R Z6812 u83 83),Z3202,Z3202⟩⟩,⟨⟨(R u9 Z637 9),Z4322,(R Z7524 u82 82),(R u9 Z637 9)⟩,⟨(R u96 Z1645 96),Z5233,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u55 (R u49 Z2576 49) 55),(R Z6177 u82 82),(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,⟨Z3462,(R Z6963 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4518,(R Z7655 u85 85),(R (R Z959 u3 3) u17 17)⟩,⟨Z1932,Z5455,Z1932,Z1932⟩,⟨(R u55 Z2794 55),(R Z6416 u83 83),(R u55 Z2794 55),(R u55 Z2794 55)⟩,⟨Z3674,(R Z7113 u85 85),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z277,Z3986,(R Z7302 u75 75),Z277⟩,⟨Z1333,Z4742,Z1333,Z1333⟩,⟨Z2164,(R Z5757 u100 100),Z2164,Z2164⟩,⟨Z3087,Z6721,Z3087,Z3087⟩⟩,⟨⟨(R u9 Z465 9),Z4190,(R Z7431 u85 85),(R u9 Z465 9)⟩,⟨(R u32 Z1533 32),Z5070,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,Z6029,Z2319,Z2319⟩,⟨Z3264,Z6842,Z3264,Z3264⟩⟩,⟨⟨Z692,Z4378,(R (R Z7569 u83 83) u85 85),Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5266,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2648,(R (R (R Z6250 u25 25) u75 75) u89 89),Z2648,Z2648⟩,⟨Z3510,(R (R Z6990 u25 25) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z4562 u100 100),(R (R Z7694 u25 25) u89 89),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1969,Z5503,Z1969,Z1969⟩,⟨(R Z2887 u119 119),(R Z6488 u85 85),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3758,Z7149,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z310,Z4036,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),Z310⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z4785,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2191,Z5809,Z2191,Z2191⟩,⟨Z3112,Z6743,Z3112,Z3112⟩⟩,⟨⟨Z518,Z4226,Z7456,Z518⟩,⟨(R u32 Z1574 32),Z5163,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),Z6064,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨Z737,Z4416,(R Z7591 u83 83),Z737⟩,⟨(R (R Z1791 u3 3) u33 33),Z5307,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z6306 u25 25) u89 89),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3593,(R (R Z7055 u75 75) u83 83),Z3593,Z3593⟩⟩,⟨⟨Z1137,Z4610,(R (R Z7712 u25 25) u89 89),Z1137⟩,⟨Z2016,Z5563,Z2016,Z2016⟩,⟨Z2958,(R (R Z6530 u25 25) u89 89),Z2958,Z2958⟩,⟨Z3810,(R Z7186 u75 75),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4080,(R Z7356 u75 75),(R Z352 u67 67)⟩,⟨(R u32 Z1432 32),Z4923,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2237 u75 75) u111 111),Z5857,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨(R Z3154 u121 121),(R Z6771 u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z611,(R Z4276 u100 100),(R (R Z7504 u82 82) u85 85),Z611⟩,⟨(R u96 Z1606 96),Z5209,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2467 48),(R Z6120 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3397,(R Z6930 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R Z4474 u100 100),(R Z7621 u83 83),(R (R Z775 u75 75) u111 111)⟩,⟨Z1873,Z5408,Z1873,Z1873⟩,⟨(R Z2757 u50 50),(R Z6361 u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3642,(R Z7086 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4658,Z7754,(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),Z5658,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6584,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z3847,(R Z7220 u83 83),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3859,(R Z7228 u85 85),Z141⟩,⟨Z1201,Z4674,Z7775,Z1201⟩,⟨(R u112 Z2076 112),Z5679,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,Z6606,Z3006,Z3006⟩⟩,⟨⟨Z375,Z4094,(R Z7368 u75 75),Z375⟩,⟨(R u96 Z1450 96),Z4938,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),Z5866,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3164,(R (R Z6794 u82 82) u85 85),Z3164,Z3164⟩⟩,⟨⟨Z617,Z4288,(R (R Z7511 u82 82) u85 85),Z617⟩,⟨(R u32 Z1629 32),Z5215,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),Z6129,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3434,Z6941,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4488,(R (R (R Z7637 u25 25) u85 85) u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1899,Z5416,Z1899,Z1899⟩,⟨Z2770,(R Z6370 u82 82),Z2770,Z2770⟩,⟨Z3653,(R (R (R Z7096 u25 25) u83 83) u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,Z7265,(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z4720,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5734,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3052,Z6684,Z3052,Z3052⟩⟩,⟨⟨Z404,(R Z4150 u100 100),(R Z7416 u83 83),Z404⟩,⟨(R Z1516 u85 85),Z5058,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2292 u100 100),Z5996,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3211,(R Z6821 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z654,Z4338,(R Z7532 u82 82),Z654⟩,⟨(R u96 Z1650 96),Z5241,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u55 (R u49 Z2587 49) 55),Z6200,(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,⟨Z3488,(R Z6973 u85 85),Z3488,Z3488⟩⟩,⟨⟨Z991,Z4534,(R Z7665 u85 85),Z991⟩,⟨Z1948,Z5476,Z1948,Z1948⟩,⟨(R u55 Z2809 55),(R Z6444 u83 83),(R u55 Z2809 55),(R u55 Z2809 55)⟩,⟨Z3708,(R (R Z7122 u25 25) u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z288,Z4002,(R (R Z7310 u75 75) u82 82),Z288⟩,⟨(R Z1356 u89 89),Z4770,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2172,(R Z5781 u100 100),Z2172,Z2172⟩,⟨Z3098,Z6729,Z3098,Z3098⟩⟩,⟨⟨Z475,Z4200,(R (R Z7436 u25 25) u89 89),Z475⟩,⟨(R u96 Z1548 96),Z5100,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6040 u75 75),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6857,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z702,Z4392,(R (R (R Z7579 u25 25) u83 83) u89 89),Z702⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5280,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z6260 u75 75),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3519,Z7001,Z3519,Z3519⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z4576 u100 100),(R (R Z7699 u25 25) u89 89),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1976 u110 110),Z5513,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u49 Z2895 49),(R (R Z6503 u25 25) u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3763,Z7158,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z328,Z4052,(R (R (R Z7343 u25 25) u75 75) u89 89),Z328⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z4863 u100 100),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2206,Z5816,Z2206,Z2206⟩,⟨Z3124,(R (R Z6753 u25 25) u89 89),Z3124,Z3124⟩⟩,⟨⟨(R u9 Z528 9),Z4238,Z7481,(R u9 Z528 9)⟩,⟨(R u32 Z1579 32),Z5183,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),Z6084,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3378,(R Z6901 u75 75),Z3378,Z3378⟩⟩,⟨⟨Z742,(R Z4432 u100 100),(R Z7597 u83 83),Z742⟩,⟨Z1820,Z5332,Z1820,Z1820⟩,⟨(R u113 Z2712 113),Z6313,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3615,(R Z7063 u75 75),Z3615,Z3615⟩⟩,⟨⟨(R Z1145 u85 85),Z4626,(R (R Z7718 u25 25) u89 89),(R Z1145 u85 85)⟩,⟨(R (R Z2029 u111 111) u119 119),Z5582,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z2968 u50 50),Z6541,(R Z2968 u50 50),(R Z2968 u50 50)⟩,⟨Z3821,(R (R Z7202 u82 82) u83 83),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3863,(R (R Z7238 u25 25) u89 89),Z161⟩,⟨(R u32 Z1210 32),Z4682,Z7782,(R u32 Z1210 32)⟩,⟨(R u9 Z2087 9),Z5692,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3015,Z6624,Z3015,Z3015⟩⟩,⟨⟨Z380,Z4106,(R Z7386 u75 75),Z380⟩,⟨(R u96 Z1457 96),Z4979,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z5871,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3179,(R Z6798 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z622,Z4298,(R (R (R Z7515 u25 25) u82 82) u89 89),Z622⟩,⟨(R u32 Z1634 32),Z5220,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u49 Z2496 49),Z6140,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,(R Z6951 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4498,(R (R (R Z7642 u25 25) u85 85) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1919,Z5429,Z1919,Z1919⟩,⟨Z2780,(R Z6392 u82 82),Z2780,Z2780⟩,⟨Z3660,(R Z7100 u83 83),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z262,Z3884,Z7284,Z262⟩,⟨(R u96 Z1247 96),Z4730,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,Z5745,Z2145,Z2145⟩,⟨Z3075,Z6710,Z3075,Z3075⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4162,(R Z7422 u83 83),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1520 32),(R Z5063 u100 100),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,Z6008,Z2305,Z2305⟩,⟨(R u55 Z3229 55),(R (R Z6831 u25 25) u89 89),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R Z667 u73 73),Z4350,(R Z7541 u82 82),(R Z667 u73 73)⟩,⟨(R u96 Z1654 96),Z5253,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2591 49),Z6221,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3496,(R (R Z6982 u25 25) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z1005,Z4542,(R Z7676 u85 85),Z1005⟩,⟨Z1954,Z5484,Z1954,Z1954⟩,⟨(R u55 Z2841 55),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3716,(R (R Z7127 u25 25) u89 89),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4014,(R (R Z7318 u75 75) u82 82),(R Z295 u66 66)⟩,⟨Z1360,Z4775,Z1360,Z1360⟩,⟨Z2182,(R Z5788 u100 100),Z2182,Z2182⟩,⟨Z3103,(R Z6735 u83 83),Z3103,Z3103⟩⟩,⟨⟨Z501,Z4210,(R (R Z7441 u25 25) u89 89),Z501⟩,⟨(R u96 Z1558 96),Z5137,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2347 u111 111),(R Z6056 u85 85),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3318,Z6872,Z3318,Z3318⟩⟩,⟨⟨(R Z719 u110 110),Z4400,(R (R (R Z7583 u25 25) u83 83) u89 89),(R Z719 u110 110)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5290,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R (R Z2680 u100 100) u114 114),(R Z6276 u75 75),(R (R Z2680 u100 100) u114 114),(R (R Z2680 u100 100) u114 114)⟩,⟨Z3563,Z7011,Z3563,Z3563⟩⟩,⟨⟨Z1099,Z4590,(R (R Z7704 u25 25) u89 89),Z1099⟩,⟨(R u55 Z1989 55),(R Z5547 u100 100),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u49 Z2907 49),(R (R Z6507 u25 25) u89 89),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3769,(R Z7173 u75 75),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z335,Z4062,(R (R (R Z7347 u25 25) u75 75) u89 89),Z335⟩,⟨(R u32 Z1419 32),Z4904,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2211,Z5834,Z2211,Z2211⟩,⟨Z3135,Z6761,Z3135,Z3135⟩⟩,⟨⟨Z567,Z4254,(R (R Z7491 u82 82) u83 83),Z567⟩,⟨(R u96 Z1599 96),Z5187,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R Z6108 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3386,Z6912,Z3386,Z3386⟩⟩,⟨⟨Z748,Z4446,(R Z7605 u83 83),Z748⟩,⟨Z1828,Z5368,Z1828,Z1828⟩,⟨Z2734,Z6340,Z2734,Z2734⟩,⟨Z3619,(R Z7070 u85 85),Z3619,Z3619⟩⟩,⟨⟨Z1151,Z4636,(R (R Z7724 u25 25) u89 89),Z1151⟩,⟨(R u48 Z2038 48),Z5597,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,Z6560,Z2985,Z2985⟩,⟨Z3827,(R Z7206 u82 82),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3869,(R (R Z7242 u25 25) u89 89),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1218 32),Z4696,Z7798,(R u32 Z1218 32)⟩,⟨(R u9 Z2096 9),Z5706,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3031,Z6641,Z3031,Z3031⟩⟩,⟨⟨Z386,Z4122,(R Z7402 u82 82),Z386⟩,⟨Z1475,(R Z5014 u100 100),Z1475,Z1475⟩,⟨(R u48 Z2260 48),Z5922,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3189,(R Z6808 u83 83),Z3189,Z3189⟩⟩,⟨⟨(R u9 Z630 9),Z4310,(R (R (R Z7520 u25 25) u82 82) u89 89),(R u9 Z630 9)⟩,⟨(R u32 Z1642 32),Z5226,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2517 113),Z6160,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,(R (R Z6959 u83 83) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4510,(R Z7650 u85 85),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1924,Z5441,Z1924,Z1924⟩,⟨(R Z2785 u114 114),(R (R (R Z6405 u25 25) u83 83) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3668,(R Z7109 u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3978,(R (R Z7295 u75 75) u85 85),(R (R Z272 u2 2) u5 5)⟩,⟨Z1327,Z4736,Z1327,Z1327⟩,⟨Z2156,Z5749,Z2156,Z2156⟩,⟨Z3081,(R Z6718 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z459,Z4178,(R Z7427 u85 85),Z459⟩,⟨(R u32 Z1530 32),Z5067,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,Z6024,Z2314,Z2314⟩,⟨(R Z3259 u119 119),(R (R Z6836 u25 25) u89 89),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z676,Z4366,(R Z7560 u82 82),Z676⟩,⟨(R u96 Z1658 96),Z5259,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,(R (R Z6240 u75 75) u82 82),Z2645,Z2645⟩,⟨Z3503,(R (R Z6986 u25 25) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z1035,(R Z4556 u100 100),(R (R Z7690 u25 25) u89 89),Z1035⟩,⟨Z1962,Z5499,Z1962,Z1962⟩,⟨Z2879,(R Z6472 u85 85),Z2879,Z2879⟩,⟨Z3739,Z7143,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z300,Z4026,(R (R Z7326 u75 75) u83 83),Z300⟩,⟨Z1380,Z4780,Z1380,Z1380⟩,⟨(R Z2187 u110 110),Z5800,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3108,Z6739,Z3108,Z3108⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4218,Z7451,(R (R Z509 u66 66) u73 73)⟩,⟨Z1570,(R Z5150 u100 100),Z1570,Z1570⟩,⟨(R u48 Z2352 48),(R (R Z6060 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,(R (R Z6890 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z724,Z4408,(R Z7588 u83 83),Z724⟩,⟨Z1773,Z5304,Z1773,Z1773⟩,⟨(R u49 Z2687 49),(R Z6302 u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3575,Z7025,Z3575,Z3575⟩⟩,⟨⟨Z1104,Z4600,(R (R Z7709 u25 25) u89 89),Z1104⟩,⟨Z2004,Z5558,Z2004,Z2004⟩,⟨Z2950,(R (R Z6522 u25 25) u89 89),Z2950,Z2950⟩,⟨Z3793,(R Z7179 u75 75),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4070,(R (R (R Z7352 u25 25) u75 75) u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1426 32),Z4920,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z5849,Z2223,Z2223⟩,⟨Z3151,(R (R (R Z6768 u25 25) u75 75) u89 89),Z3151,Z3151⟩⟩,⟨⟨Z605,Z4266,(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89),Z605⟩,⟨(R u96 Z1603 96),Z5197,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R Z6113 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,(R Z6924 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4462,(R Z7616 u83 83),(R (R Z772 u75 75) u111 111)⟩,⟨Z1843,(R Z5377 u100 100),Z1843,Z1843⟩,⟨Z2754,Z6348,Z2754,Z2754⟩,⟨Z3635,(R (R Z7082 u82 82) u83 83),Z3635,Z3635⟩⟩,⟨⟨(R u55 Z1163 55),Z4646,(R (R Z7731 u25 25) u89 89),(R u55 Z1163 55)⟩,⟨(R u48 Z2047 48),Z5636,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2994 u114 114) u121 121),Z6576,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3831,(R Z7212 u82 82),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3876,(R (R Z7247 u25 25) u89 89),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z4710,Z7826,(R u96 Z1232 96)⟩,⟨Z2110,Z5723,Z2110,Z2110⟩,⟨(R (R Z3046 u115 115) u121 121),Z6664,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z398,Z4134,(R (R Z7411 u83 83) u85 85),Z398⟩,⟨Z1508,Z5053,Z1508,Z1508⟩,⟨(R u112 Z2275 112),(R Z5977 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3205 u110 110),(R Z6816 u83 83),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z647,Z4326,(R Z7525 u82 82),Z647⟩,⟨(R u96 Z1646 96),Z5235,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u49 Z2577 49),(R (R Z6189 u25 25) u89 89),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3463,(R Z6966 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4522,(R Z7659 u85 85),(R (R Z960 u3 3) u17 17)⟩,⟨Z1934,Z5459,Z1934,Z1934⟩,⟨(R u55 Z2795 55),(R Z6418 u83 83),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3675,(R (R Z7118 u25 25) u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z281,Z3990,(R Z7304 u75 75),Z281⟩,⟨Z1349,Z4750,Z1349,Z1349⟩,⟨Z2165,(R Z5759 u100 100),Z2165,Z2165⟩,⟨Z3088,Z6722,Z3088,Z3088⟩⟩,⟨⟨(R u9 Z466 9),Z4192,(R Z7432 u85 85),(R u9 Z466 9)⟩,⟨(R u32 Z1534 32),Z5072,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,Z6032,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6843,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z693,(R Z4382 u100 100),(R (R Z7571 u83 83) u85 85),Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5267,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2650 u50 50),(R (R (R Z6252 u25 25) u75 75) u89 89),(R Z2650 u50 50),(R Z2650 u50 50)⟩,⟨Z3512,(R (R Z6991 u25 25) u89 89),Z3512,Z3512⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z4566 u100 100),(R (R Z7695 u25 25) u89 89),(R (R Z1039 u82 82) u83 83)⟩,⟨(R Z1971 u110 110),Z5504,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2888 u119 119),(R Z6492 u85 85),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z3759,Z7151,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z320,Z4038,(R (R Z7334 u75 75) u85 85),Z320⟩,⟨(R (R Z1408 u83 83) u89 89),Z4804,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2198,Z5811,Z2198,Z2198⟩,⟨Z3115,Z6747,Z3115,Z3115⟩⟩,⟨⟨Z519,Z4228,Z7467,Z519⟩,⟨(R u32 Z1575 32),Z5170,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z6065,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,Z6896,Z3339,Z3339⟩⟩,⟨⟨Z738,Z4418,(R Z7592 u83 83),Z738⟩,⟨(R (R Z1812 u100 100) u115 115),Z5308,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R u55 (R u49 Z2694 49) 55),(R (R Z6307 u25 25) u89 89),(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,⟨Z3594,(R (R Z7056 u75 75) u85 85),Z3594,Z3594⟩⟩,⟨⟨Z1141,Z4614,(R (R Z7713 u25 25) u89 89),Z1141⟩,⟨(R (R Z2024 u111 111) u119 119),Z5564,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2959,(R (R Z6532 u25 25) u89 89),Z2959,Z2959⟩,⟨Z3813,(R Z7188 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z353,(R Z4082 u100 100),(R Z7359 u75 75),Z353⟩,⟨(R u96 Z1440 96),Z4924,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2238 u75 75) u111 111),Z5859,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨(R Z3156 u121 121),(R Z6773 u75 75),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z612 u75 75),Z4278,(R (R Z7505 u82 82) u85 85),(R Z612 u75 75)⟩,⟨(R u96 Z1607 96),Z5211,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2469 48),(R Z6122 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3399,(R Z6932 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z777,Z4478,(R (R (R Z7633 u25 25) u85 85) u89 89),Z777⟩,⟨(R Z1892 u33 33),Z5409,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2759 u50 50),(R Z6362 u82 82),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3644,(R Z7087 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4660,Z7757,(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2064 112),Z5662,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,Z6592,Z2999,Z2999⟩,⟨Z3849,(R Z7221 u83 83),Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40194 ok40194)

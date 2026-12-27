import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s17921 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 693629111821877256) (lf 2113546) (lf 2113546)) (lf 105015642742935) (lf 14967070927) (lf 3416479)) (node (node (lf 43433863553039) (lf 9076473702282449567758) (lf 43433863553039) (lf 43433863553039)) (lf 17114325167) (lf 1684412239320891446) (lf 7895918118056491204636)) (node (node (lf 50031738740763) (lf 82470620692502) (lf 50031738740763) (lf 50031738740763)) (lf 42336231399437) (lf 3260675) (lf 8043708244528061857822)) (node (node (lf 828759099802173576) (lf 1107976775717650470) (lf 828759099802173576) (lf 828759099802173576)) (lf 9076798002144061472918) (lf 3178821) (lf 88520216379406))) (node (node (node (lf 13356032135) (lf 909801896486141960) (lf 13356032135) (lf 13356032135)) (lf 12416639145) (lf 1810649) (lf 6862900443329807499280)) (node (node (lf 82209907429036952849072136) (lf 7453232281387094294542) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 9445588753034933305504) (lf 2056315) (lf 7527082315773431414812)) (node (node (lf 6241361947) (lf 9224119719063502241818) (lf 6241361947) (lf 6241361947)) (lf 14027448519) (lf 3244303) (lf 7896107279136445759534)) (node (node (lf 12684992653) (lf 108858899480644) (lf 12684992653) (lf 12684992653)) (lf 14564270233) (lf 3359055) (lf 891801247240732698))) (node (node (node (lf 7379454317793767399556) (lf 675616917167456268) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4094124085) (lf 1621361843598065704) (lf 5829873772398985314328)) (node (node (lf 151738242203676) (lf 909805197034340366) (lf 151738242203676) (lf 151738242203676)) (lf 44535120453701) (lf 2072701) (lf 8043681221830785957916)) (node (node (lf 8191210140627843072142) (lf 91264028819492) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14027448521) (lf 3326235) (lf 725156514947497992)) (node (node (lf 7583703087) (lf 1107994367903989830) (lf 7583703087) (lf 7583703087)) (lf 1126021967399051466) (lf 3195235) (lf 891803996489564198))) (node (node (node (lf 9887797121271134789642) (lf 9224119711366920847372) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4228341815) (lf 17047617710) (lf 7896026202248525037592)) (node (node (lf 7896026205551422750854) (lf 82470620135446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 43435877294091) (lf 17114783935) (lf 7379508364282998194206)) (node (node (lf 161631833538599) (lf 1107994367903711268) (lf 161631833538599) (lf 161631833538599)) (lf 5973401671) (lf 3359023) (lf 747686058225090572)) (node (lf 20535787574) (lf 14832853197) (lf 3211639) (lf 1126008769299300422)))) (node (node (node (node (lf 9798992004) (lf 9076491713382424199176) (lf 9798992004) (lf 9798992004)) (lf 855785096552431766) (lf 17114587351) (lf 3408255)) (node (node (lf 43433863667727) (lf 693632415188598798) (lf 43433863667727) (lf 43433863667727)) (lf 516145) (lf 136905775308983) (lf 9297870667660967264284)) (node (node (lf 10404369013426501148682) (lf 891797393312612378) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 114912724082829) (lf 3326211) (lf 9150566932148176764958)) (node (node (lf 828759099802173576) (lf 891803992932794406) (lf 828759099802173576) (lf 828759099802173576)) (lf 5973401625) (lf 3342661) (lf 88520752660502))) (node (node (node (lf 40134926016521) (lf 909801898499457032) (lf 40134926016521) (lf 40134926016521)) (lf 1531963) (lf 1777873) (lf 7895918111459421437968)) (node (node (lf 114908697043081) (lf 9224119712466432475150) (lf 114908697043081) (lf 114908697043081)) (lf 178126521466949) (lf 69827243630683) (lf 7896026204447548293148)) (node (node (lf 990895282853224588) (lf 84669643653146) (lf 990895282853224588) (lf 990895282853224588)) (lf 14966972619) (lf 3522833) (lf 8043618185729653817398)) (node (node (lf 11142112670088899641358) (lf 1126010965704917060) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 67626206978075) (lf 3277139) (lf 88521021685786))) (node (node (node (lf 1812062219) (lf 693631315408535564) (lf 1812062219) (lf 1812062219)) (lf 4094074925) (lf 62129722712141) (lf 8043483061248158040088)) (node (node (lf 47832447000599) (lf 78072574181390) (lf 47832447000599) (lf 47832447000599)) (lf 57729259970569) (lf 16980599005) (lf 8043744272225569259548)) (node (node (lf 270361) (lf 91266713174052) (lf 270361) (lf 270361)) (lf 16174948557) (lf 3522847) (lf 88519813136392)) (node (node (lf 7583703057) (lf 9224480033421971603530) (lf 7583703057) (lf 7583703057)) (lf 1126020867820175514) (lf 3342691) (lf 1125991177113255974))) (node (node (node (lf 112711552835717) (lf 1125976880844406796) (lf 112711552835717) (lf 112711552835717)) (lf 4228309039) (lf 13577380161131920359472) (lf 7822347312344609701912)) (node (node (lf 101715094462601) (lf 7453232285785140805654) (lf 101715094462601) (lf 101715094462601)) (lf 58829979639883) (lf 1056889) (lf 7379535385880762466334)) (node (node (lf 95668787273862) (lf 1107996566926999588) (lf 95668787273862) (lf 95668787273862)) (lf 7986667591) (lf 3277107) (lf 76973061971980)) (node (lf 12617973941) (lf 16980353229) (lf 3408249) (lf 1126010966175072330)))) (node (node (node (node (lf 10134560903) (lf 909801896485879816) (lf 10134560903) (lf 10134560903)) (lf 9076653869361651826838) (lf 778321) (lf 7379382255796850196496)) (node (node (lf 783713206245908614) (lf 891790796242845710) (lf 783713206245908614) (lf 783713206245908614)) (lf 1564833) (lf 139654554370230) (lf 8043537106642709839900)) (node (node (lf 120409073901723) (lf 1107970178647621658) (lf 120409073901723) (lf 120409073901723)) (lf 1695823) (lf 3514795) (lf 7379517376979811090472)) (node (node (lf 12483674284) (lf 909818391442309158) (lf 12483674284) (lf 12483674284)) (lf 8120901657) (lf 3260743) (lf 909815645481811990))) (node (node (node (lf 92918464454789) (lf 1125974681821478920) (lf 92918464454789) (lf 92918464454789)) (lf 8254873627) (lf 9445732885817342951584) (lf 8043564121643404345360)) (node (node (lf 10335994003) (lf 78072573886478) (lf 10335994003) (lf 10335994003)) (lf 179226167279687) (lf 140204713140411) (lf 7822257242551085383708)) (node (node (lf 52228882915343) (lf 891797395863027738) (lf 52228882915343) (lf 52228882915343)) (lf 13893165199) (lf 3326229) (lf 8855419042361449857082)) (node (node (lf 11745419407) (lf 135247849947204) (lf 11745419407) (lf 11745419407)) (lf 6107521051) (lf 3318163) (lf 8657600548))) (node (node (node (lf 15944059559947) (lf 909804095509135372) (lf 15944059559947) (lf 15944059559947)) (lf 8389107757) (lf 68727060930605) (lf 7526983234382605828120)) (node (node (lf 100615582834835) (lf 693636810550755350) (lf 100615582834835) (lf 100615582834835)) (lf 972891882211819656) (lf 14093889002893577470014) (lf 9371927859933582409756)) (node (node (lf 1319065) (lf 111055641018404) (lf 1319065) (lf 1319065)) (lf 185823505596500) (lf 3309861) (lf 88519813693448)) (node (lf 11879686313) (lf 8389369947) (lf 3342697) (lf 10805411908))) (node (node (node (lf 918828891648401540) (lf 909804097791148044) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819325111) (lf 16980582581) (lf 6420178592157042720796)) (node (node (lf 1269787) (lf 909809593067536406) (lf 1269787) (lf 1269787)) (lf 12175328519691929477130) (lf 2105593) (lf 8043618172535514284062)) (node (node (lf 26940786663461) (lf 137447141605412) (lf 26940786663461) (lf 26940786663461)) (lf 135804250415303) (lf 3350935) (lf 747686058359308302)) (node (lf 3691307031) (lf 8523604059) (lf 3506553) (lf 639585918440816648)))) (node (node (node (node (lf 11208351879) (lf 1125974681820889096) (lf 11208351879) (lf 11208351879)) (lf 8120639541) (lf 1827037) (lf 6862891436130552741904)) (node (node (lf 927837191354310790) (lf 1107963581577854990) (lf 927837191354310790) (lf 927837191354310790)) (lf 1515697) (lf 13872528070709319761976) (lf 8043564128240474112028)) (node (node (lf 981886983952629915) (lf 7453232287984164061210) (lf 981886983952629915) (lf 981886983952629915)) (lf 12322848423588720623686) (lf 3326217) (lf 8043681228427855724584)) (node (node (lf 1417261) (lf 1125991174495862822) (lf 1417261) (lf 1417261)) (lf 14564384921) (lf 3244363) (lf 1125988427595989014))) (node (node (node (lf 6198790635083801870468) (lf 7305550241306580729868) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819325083) (lf 62129453998121) (lf 7527172381168909221904)) (node (node (lf 5704687645) (lf 891790798524825614) (lf 5704687645) (lf 5704687645)) (lf 113263121064070) (lf 139654890217658) (lf 9150422815860589019164)) (node (node (lf 105014031999119) (lf 9224281848650087874586) (lf 105014031999119) (lf 105014031999119)) (lf 5436448841) (lf 3326231) (lf 8855355999663247949896)) (node (node (lf 105015105872015) (lf 909835983628353606) (lf 105015105872015) (lf 105015105872015)) (lf 121510733373595) (lf 3490145) (lf 111059332055076))) (node (node (node (lf 42333143965709) (lf 1125976880844144652) (lf 42333143965709) (lf 42333143965709)) (lf 16980091067) (lf 17114734799) (lf 7895963151853741735960)) (node (node (lf 7895918115861830975622) (lf 82467935780886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 118761216090248) (lf 17114816759) (lf 7527046288075924013086)) (node (node (lf 160532187676709) (lf 137447141310500) (lf 160532187676709) (lf 160532187676709)) (lf 1744981) (lf 3260711) (lf 725162012774154252)) (node (lf 3959873589) (lf 6241820701) (lf 3441009) (lf 909835987185123398))) (node (node (node (lf 17043571204107) (lf 675618011847245838) (lf 17043571204107) (lf 17043571204107)) (lf 12819292335) (lf 2072757) (lf 7379409283991684235292)) (node (node (lf 50029725442059) (lf 1125982378402545686) (lf 50029725442059) (lf 50029725442059)) (lf 14631403723) (lf 3195139) (lf 9371783745845017919518)) (node (node (lf 57727112241161) (lf 891803990382641190) (lf 57727112241161) (lf 57727112241161)) (lf 1108007568621101254) (lf 3473729) (lf 909805195020738574)) (node (lf 65424633159703) (lf 6376054815) (lf 3244411) (lf 9076437670186895654920))))) (node (node (node (node (node (lf 1106053) (lf 6125012661583527231496) (lf 1106053) (lf 1106053)) (lf 135802505322663) (lf 17114587355) (lf 3506557)) (node (node (lf 25840603750411) (lf 693632410356760590) (lf 25840603750411) (lf 25840603750411)) (lf 17114325151) (lf 1684415537855774774) (lf 8043492070646436053020)) (node (node (lf 50031738707979) (lf 1107967979624923158) (lf 50031738707979) (lf 50031738707979)) (lf 59928551710733) (lf 3285391) (lf 8043735266125826129950)) (node (node (lf 101166882300070) (lf 1125991174495567910) (lf 101166882300070) (lf 101166882300070)) (lf 1108007568553853078) (lf 3195205) (lf 1107974028549603342))) (node (node (node (lf 1122313) (lf 1107960283043233800) (lf 1122313) (lf 1122313)) (lf 16711622839) (lf 1810641) (lf 7379409277394614468624)) (node (node (lf 82209907429036952849055752) (lf 747675610448707598) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 46734412161093) (lf 69827377979483) (lf 8043591149838238384156)) (node (node (lf 85837127663781805736280076) (lf 891797393312874522) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 122609439695047) (lf 3440913) (lf 8043708253324154880046)) (node (node (lf 103365905588364) (lf 111057654333508) (lf 103365905588364) (lf 103365905588364)) (lf 16711884953) (lf 3162451) (lf 909811792090505242))) (node (node (node (lf 1006739467) (lf 693631310845132812) (lf 1006739467) (lf 1006739467)) (lf 4094124077) (lf 8255283307) (lf 6862891440528599253016)) (node (node (lf 1237015) (lf 909805197302775822) (lf 1237015) (lf 1237015)) (lf 57729259987013) (lf 14020102025499227553852) (lf 8043699236229295472668)) (node (node (lf 1318945) (lf 891803990382395428) (lf 1318945) (lf 1318945)) (lf 16174948559) (lf 3391773) (lf 725157614459142152)) (node (node (lf 3288702993) (lf 1126008766681940038) (lf 3288702993) (lf 3288702993)) (lf 999920078253801626) (lf 3228003) (lf 91270270484518))) (node (node (node (lf 95117487743109) (lf 909804095509397516) (lf 95117487743109) (lf 95117487743109)) (lf 4228341807) (lf 16107815086) (lf 8043618169236979400728)) (node (node (lf 1253401) (lf 1107967979624366102) (lf 1253401) (lf 1253401)) (lf 58829979623499) (lf 9445881521099733975230) (lf 7527082316872943042590)) (node (node (lf 100617059377319) (lf 1126008766681628708) (lf 100617059377319) (lf 100617059377319)) (lf 5973401623) (lf 3506479) (lf 88520081833996)) (node (lf 3825639461) (lf 16980353243) (lf 3252619) (lf 111059332333642)))) (node (node (node (node (lf 9463472261) (lf 747672307484622856) (lf 9463472261) (lf 9463472261)) (lf 1107989974287311014) (lf 14967038111) (lf 3506559)) (node (node (lf 9961593105863934074890) (lf 9076491716680959082510) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 96718788214909369626001440) (lf 139654621749462) (lf 9371657643955939688476)) (node (node (lf 120407060603027) (lf 909811792090529818) (lf 120407060603027) (lf 120407060603027)) (lf 121509793849485) (lf 3350935) (lf 9298140884738121613342)) (node (node (lf 101166882300040) (lf 9076689888258703278118) (lf 101166882300040) (lf 101166882300040)) (lf 5973385289) (lf 3162439) (lf 747686058896179222))) (node (node (node (lf 40134926082057) (lf 909801898767892488) (lf 40134926082057) (lf 40134926082057)) (lf 4094124059) (lf 2105561) (lf 8043492064049366286352)) (node (node (lf 7674638256168252850312) (lf 891790796243107854) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1630279) (lf 69827243499579) (lf 8043600157037493141532)) (node (node (lf 17044242358287) (lf 1107970178647883802) (lf 17044242358287) (lf 17044242358287)) (lf 13893197967) (lf 3178773) (lf 8043699252721969889338)) (node (node (lf 11879702695) (lf 7248609348) (lf 11879702695) (lf 11879702695)) (lf 8255168603) (lf 3293523) (lf 91270269943844))) (node (node (node (lf 5033287691) (lf 747674506507878412) (lf 5033287691) (lf 5033287691)) (lf 4094074909) (lf 62129722712109) (lf 6641539518842936737816)) (node (node (lf 47832447049751) (lf 1107963581578412046) (lf 47832447049751) (lf 47832447049751)) (lf 114912455614601) (lf 16980598973) (lf 8855419025868775440412)) (node (node (lf 270353) (lf 1107976775717404708) (lf 270353) (lf 270353)) (lf 14027432081) (lf 3178789) (lf 747686057956655112)) (node (node (lf 11879702701) (lf 137447141638248) (lf 11879702701) (lf 11879702701)) (lf 1126021967331803290) (lf 3178857) (lf 108862456250436))) (node (node (node (lf 112711552966797) (lf 891789699013197836) (lf 112711552966797) (lf 112711552966797)) (lf 4228309023) (lf 140753663295664) (lf 8043744270026546003992)) (node (node (lf 119307280507017) (lf 747680008763654166) (lf 119307280507017) (lf 119307280507017)) (lf 58829979607051) (lf 1056881) (lf 7600896314765679738910)) (node (node (lf 100066833784966) (lf 1126010965704917028) (lf 100066833784966) (lf 100066833784966)) (lf 5839052823) (lf 3309875) (lf 725162012908371982)) (node (lf 1499191) (lf 14832738461) (lf 3424633) (lf 630578721870413832)))) (node (node (node (node (lf 11208302727) (lf 74773770305544) (lf 11208302727) (lf 11208302727)) (lf 1107989974220062870) (lf 761945) (lf 7895891089861657165840)) (node (node (lf 927828394321764486) (lf 909805195020763150) (lf 927828394321764486) (lf 927828394321764486)) (lf 1548465) (lf 2039929) (lf 7379472334386467536924)) (node (node (lf 120409073868947) (lf 1125984577425539098) (lf 120409073868947) (lf 120409073868947)) (lf 44535523106831) (lf 3547567) (lf 7896026211044618059816)) (node (node (lf 1425580) (lf 9076707902657212792870) (lf 1425580) (lf 1425580)) (lf 14564384981) (lf 3293511) (lf 88520753217558))) (node (node (node (lf 110510650499205) (lf 639588115316588556) (lf 110510650499205) (lf 110510650499205)) (lf 11585104751533025091610) (lf 2900074) (lf 7379517363785671557136)) (node (node (lf 3557007385) (lf 1107963581578117134) (lf 3557007385) (lf 3557007385)) (lf 179226167328839) (lf 139105067032763) (lf 7896044218846057807900)) (node (node (lf 52231030431771) (lf 909811794104107034) (lf 52231030431771) (lf 52231030431771)) (lf 8191291231262545068174) (lf 3211543) (lf 9150566947541339553850)) (node (node (lf 1433767) (lf 137447141638212) (lf 1433767) (lf 1433767)) (lf 8255135771) (lf 3375457) (lf 108862456250404))) (node (node (node (lf 42332338626571) (lf 76972793561100) (lf 42332338626571) (lf 42332338626571)) (lf 8389107741) (lf 62129722466349) (lf 7822131139562495524888)) (node (node (lf 118207768879251) (lf 7453178242589612261398) (lf 118207768879251) (lf 118207768879251)) (lf 114362699792520) (lf 115457138711704186634616894) (lf 6862945487022662680606)) (node (node (lf 1319057) (lf 6979878948) (lf 1319057) (lf 1319057)) (lf 22683500628) (lf 3326245) (lf 88519813726216)) (node (lf 11879686289) (lf 6241869853) (lf 3178861) (lf 135250735710276))) (node (node (node (lf 918828892453732493) (lf 76973062553612) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819325103) (lf 2039989) (lf 6641539521041959993372)) (node (node (lf 17044376608779) (lf 82470351962134) (lf 17044376608779) (lf 17044376608779)) (lf 12175328519692063694858) (lf 2105585) (lf 8855274911780210950174)) (node (node (lf 31338833174565) (lf 135247849947172) (lf 31338833174565) (lf 31338833174565)) (lf 119311441649815) (lf 3375425) (lf 88520216051726)) (node (lf 7986405415) (lf 6376087583) (lf 3539321) (lf 7305550239107557474312)))) (node (node (node (node (lf 13355835527) (lf 7453232278088559411208) (lf 13355835527) (lf 13355835527)) (lf 3825541145) (lf 1827033) (lf 7379400270195359711248)) (node (node (lf 9346855575561) (lf 1125977980355772430) (lf 9346855575561) (lf 9346855575561)) (lf 1515681) (lf 16712130777) (lf 6715425576528734748700)) (node (node (lf 981886983818403986) (lf 747682207518474266) (lf 981886983818403986) (lf 981886983818403986)) (lf 12322848423588720590862) (lf 3178765) (lf 7527172396562072010796)) (node (node (lf 59926403915789) (lf 1125991174495895590) (lf 59926403915789) (lf 59926403915789)) (lf 14564368585) (lf 3260747) (lf 88521021095962))) (node (node (node (lf 7379382255801213173892) (lf 7453124193896525578252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16845889723) (lf 66527500509225) (lf 7822320286348798918672)) (node (node (lf 151736094523416) (lf 891790798793261070) (lf 151736094523416) (lf 151736094523416)) (lf 117661167575174) (lf 1144052860663316666) (lf 9297996768450533867548)) (node (node (lf 8191075032088930599054) (lf 84669643948058) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5436416017) (lf 3424537) (lf 9298077857433082495048)) (node (node (lf 12819226791) (lf 9076707920249398837318) (lf 12819226791) (lf 12819226791)) (lf 138003676356811) (lf 3514795) (lf 10805379108))) (node (node (node (lf 42334217707533) (lf 747674508521160716) (lf 42334217707533) (lf 42334217707533)) (lf 12685058221) (lf 17114734767) (lf 6715425574329711493144)) (node (node (lf 7896026205551489900690) (lf 891795194289356822) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1663051) (lf 17114816735) (lf 7895990176750040891422)) (node (node (lf 1324087980348211239) (lf 909835981346619428) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 696389) (lf 3309863) (lf 725164211797442572)) (node (lf 168229171806260) (lf 6241755165) (lf 3457393) (lf 909835985037639750))) (node (node (node (lf 25839664226315) (lf 675618013994729486) (lf 25839664226315) (lf 25839664226315)) (lf 12819292319) (lf 16980287669) (lf 7526983236581629083676)) (node (node (lf 50031738724379) (lf 7453376400973216923670) (lf 50031738724379) (lf 50031738724379)) (lf 14631420107) (lf 3219847) (lf 7896107270340352737310)) (node (node (lf 57727112224777) (lf 909818389160558630) (lf 57727112224777) (lf 57727112224777)) (lf 999917878962077846) (lf 3506497) (lf 909815644944941070)) (node (lf 101717107859607) (lf 6375989279) (lf 3277179) (lf 675614713312362504))))) (node (node (node (node (node (lf 1204357) (lf 7453178234893030866952) (lf 1204357) (lf 1204357)) (lf 135802505322647) (lf 14967070879) (lf 3539325)) (node (node (lf 43432789794827) (lf 693632412504244238) (lf 43432789794827) (lf 43432789794827)) (lf 516157) (lf 140204444672215) (lf 8855148809891132719132)) (node (node (lf 10404224882845128286218) (lf 747682203089272858) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 59928820162629) (lf 3293443) (lf 8043744273325080887326)) (node (node (lf 96768366002312) (lf 7453376409769309945894) (lf 96768366002312) (lf 96768366002312)) (lf 5973401685) (lf 3260741) (lf 1107963582316724238))) (node (node (node (lf 22541666230281) (lf 1125974681821151240) (lf 22541666230281) (lf 22541666230281)) (lf 12416622761) (lf 2105565) (lf 7526983229984559317008)) (node (node (lf 79724190736521) (lf 747675610717143054) (lf 79724190736521) (lf 79724190736521)) (lf 178125984563269) (lf 69827377979451) (lf 6863008536317934354460)) (node (node (lf 121506572230797) (lf 909811792090791962) (lf 121506572230797) (lf 121506572230797)) (lf 13893198023) (lf 3457297) (lf 7822239241346715402292)) (node (node (lf 1433647) (lf 111057922768964) (lf 1433647) (lf 1433647)) (lf 1794139) (lf 3195219) (lf 909815645750247450))) (node (node (node (lf 1812045835) (lf 6125012663782550487052) (lf 1812045835) (lf 1812045835)) (lf 4094124061) (lf 7315742795) (lf 7379400274593406222360)) (node (node (lf 30238650343447) (lf 9076707889463073259534) (lf 30238650343447) (lf 30238650343447)) (lf 40136939708425) (lf 14020102025499227422780) (lf 8043708243428550230044)) (node (node (lf 270367) (lf 909818389160312868) (lf 270367) (lf 270367)) (lf 14027448465) (lf 3359007) (lf 725162012505718792)) (node (node (lf 7583703085) (lf 111057923014730) (lf 7583703085) (lf 7583703085)) (lf 1126021967399051418) (lf 3260771) (lf 91270270517286))) (node (node (node (lf 112710479126669) (lf 76972793823244) (lf 112710479126669) (lf 112710479126669)) (lf 4228341791) (lf 17047339182) (lf 7822320290746845429784)) (node (node (lf 1677910025) (lf 1125982378402283542) (lf 1677910025) (lf 1677910025)) (lf 50032947060747) (lf 1056895) (lf 8043591150937750011934)) (node (node (lf 819750800968704134) (lf 111057654333476) (lf 819750800968704134) (lf 819750800968704134)) (lf 6376054855) (lf 3162419) (lf 891801246301208588)) (node (lf 4094074917) (lf 14832853149) (lf 3277175) (lf 1107996567665557578)))) (node (node (node (node (lf 9396355205) (lf 74771354386440) (lf 9396355205) (lf 9396355205)) (lf 1107989974287310998) (lf 14966972575) (lf 3539327)) (node (node (lf 9961593105864873598986) (lf 747675606019506190) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564857) (lf 139654621749430) (lf 6862945485923151052828)) (node (node (lf 120409073885339) (lf 84669374955546) (lf 120409073885339) (lf 120409073885339)) (lf 120960239378634) (lf 3449251) (lf 9371927861033094037534)) (node (node (lf 12550791341) (lf 9224263840848648126502) (lf 12550791341) (lf 12550791341)) (lf 8120901717) (lf 3211591) (lf 88520752922646))) (node (node (node (lf 1188989886728896521) (lf 9224281838754483224584) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 67624059232283) (lf 1777825) (lf 7379454313390888255504)) (node (node (lf 7674638256168252833928) (lf 909805195021025294) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1468220762757857351) (lf 67627146502203) (lf 7379535384781250838556)) (node (node (lf 34636696870935) (lf 1125984577425801242) (lf 34636696870935) (lf 34636696870935)) (lf 14966972615) (lf 3277077) (lf 8043735281518988918842)) (node (node (lf 1450159) (lf 135247849914436) (lf 1450159) (lf 1450159)) (lf 67626341195803) (lf 3342675) (lf 4563697697))) (node (node (node (lf 5033385995) (lf 76970377641996) (lf 5033385995) (lf 5033385995)) (lf 8389107765) (lf 59930564993069) (lf 6862900447727854010392)) (node (node (lf 1252047977422454807) (lf 1125977980356362254) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 119310502125705) (lf 1153060609606779068) (lf 9150566931048665137180)) (node (node (lf 1319071) (lf 1125991174495322148) (lf 1319071) (lf 1319071)) (lf 16174948553) (lf 3195173) (lf 88519813398536)) (node (lf 11879702697) (lf 6241869909) (lf 3211625) (lf 111061479538756))) (node (node (node (lf 774704907479523460) (lf 891789699281633292) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228243487) (lf 2072825) (lf 6198817663272125448220)) (node (node (lf 119309428007049) (lf 9224119716864478986262) (lf 119309428007049) (lf 119309428007049)) (lf 12175256455500821782538) (lf 2105599) (lf 7822257243650597011486)) (node (node (lf 100067236438150) (lf 7248609316) (lf 100067236438150) (lf 100067236438150)) (lf 7986667543) (lf 3326259) (lf 725164211931660302)) (node (lf 3825655847) (lf 6376087639) (lf 3449251) (lf 639585916293333000)))) (node (node (node (node (lf 13355786375) (lf 74774038741000) (lf 13355786375) (lf 13355786375)) (lf 3825655833) (lf 1056857) (lf 8043465042451602014224)) (node (node (lf 927837190414786694) (lf 78072305188878) (lf 927837190414786694) (lf 927837190414786694)) (lf 1548449) (lf 13872528070710259286072) (lf 6862972507520915324956)) (node (node (lf 837756402579759250) (lf 747682205102555162) (lf 837756402579759250) (lf 837756402579759250)) (lf 43435743043599) (lf 3178761) (lf 8043618178033072422952)) (node (node (lf 1523884) (lf 9224281855247157641254) (lf 1523884) (lf 1523884)) (lf 14564384969) (lf 3342663) (lf 88520753250326))) (node (node (node (lf 110511187370117) (lf 6124958620587021942796) (lf 110511187370117) (lf 110511187370117)) (lf 12685107355) (lf 66528037642313) (lf 7896026197850478526480)) (node (node (lf 5704491033) (lf 1125977980356034574) (lf 5704491033) (lf 5704491033)) (lf 118211393167559) (lf 140204578660539) (lf 8043618171436002656284)) (node (node (lf 86441664369572614550765582) (lf 909811794372542490) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5436465229) (lf 3277079) (lf 9298140900131284402234)) (node (node (lf 1564847) (lf 1126035154961088580) (lf 1564847) (lf 1564847)) (lf 104576584825608357357895706) (lf 3408225) (lf 111055640756257))) (node (node (node (lf 42333143932939) (lf 76973061996556) (lf 42333143932939) (lf 42333143932939)) (lf 12685107373) (lf 13429734148749316948012) (lf 8043492068447412797464)) (node (node (lf 118208171532435) (lf 9076491721079005593622) (lf 118208171532435) (lf 118208171532435)) (lf 118760746303624) (lf 14093889002893577273406) (lf 7379454321087469649950)) (node (node (lf 160531650773029) (lf 7248314404) (lf 160531650773029) (lf 160531650773029)) (lf 22683533396) (lf 3162407) (lf 1107974028146950152)) (node (lf 16174686381) (lf 6241820749) (lf 3244397) (lf 137449758998596))) (node (node (node (lf 918828892453707908) (lf 1107962482066784268) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819325087) (lf 16711852213) (lf 6715326497336932417564)) (node (node (lf 32437673631771) (lf 82470620397590) (lf 32437673631771) (lf 32437673631771)) (lf 120410416455883) (lf 3162371) (lf 9150422816960100646942)) (node (node (lf 22542605918217) (lf 137447141638180) (lf 22542605918217) (lf 22542605918217)) (lf 135804653068487) (lf 3408193) (lf 141296774184974)) (node (lf 7986405399) (lf 6376054863) (lf 3187075) (lf 7453124191697502322696)))) (node (node (node (node (lf 11208417415) (lf 747672312182259720) (lf 11208417415) (lf 11208417415)) (lf 8120639513) (lf 1827025) (lf 8043483056850111528976)) (node (node (lf 82208726765350394861289480) (lf 747675608032788494) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 2105529) (lf 16712130745) (lf 6862999529118679597084)) (node (node (lf 1946378253) (lf 747682207786909722) (lf 1946378253) (lf 1946378253)) (lf 114912858300615) (lf 3244301) (lf 7379508373079091216430)) (node (node (lf 11068532865974057410572) (lf 909835981346619460) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 14564368537) (lf 3293515) (lf 747686059164614682))) (node (node (node (lf 7379454317793297612932) (lf 675616912335618060) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16845856923) (lf 1621361844068098088) (lf 8043708236831480463376)) (node (node (lf 151738242007064) (lf 9076689875064563744782) (lf 151738242007064) (lf 151738242007064)) (lf 117661570228358) (lf 138555311210682) (lf 9371783744745506291740)) (node (node (lf 8191210140627843104918) (lf 1107970178648178714) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7583965201) (lf 3244315) (lf 88519813898248)) (node (node (lf 11745419407) (lf 9224281872839343685702) (lf 11745419407) (lf 11745419407)) (lf 122610245001371) (lf 3539297) (lf 10805411876))) (node (node (node (lf 42334217805837) (lf 7453232280287582666764) (lf 42334217805837) (lf 42334217805837)) (lf 12684992669) (lf 17114456239) (lf 7379508360984463310872)) (node (node (lf 7896026202252887867526) (lf 909809593067274262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 50033081294923) (lf 17114816703) (lf 8043564129339985739806)) (node (node (lf 161631296618535) (lf 108858631045156) (lf 161631296618535) (lf 161631296618535)) (lf 14765719765) (lf 3326247) (lf 88520081571852)) (node (lf 20535754804) (lf 8389369885) (lf 3482023) (lf 108862456528966))) (node (node (node (lf 25840603766799) (lf 7305586271203111387150) (lf 25840603766799) (lf 25840603766799)) (lf 17114325175) (lf 138555109834932) (lf 7600770212876601507868)) (node (node (lf 32437673615371) (lf 891795196839772182) (lf 32437673615371) (lf 32437673615371)) (lf 1679437) (lf 3227907) (lf 7822338308443889827870)) (node (node (lf 97318121824393) (lf 91266444984358) (lf 97318121824393) (lf 97318121824393)) (lf 1108007568621101206) (lf 3522881) (lf 909805198712061966)) (node (lf 135802102669479) (lf 8523603999) (lf 3309947) (lf 675614717875765256))))) (node (node (node (node (node (lf 1204359) (lf 693629116385280008) (lf 1204359) (lf 1204359)) (lf 135801968320663) (lf 14967038159) (lf 3383707)) (node (node (lf 43433863536651) (lf 693632414920163342) (lf 43433863536651) (lf 43433863536651)) (lf 516153) (lf 140204444672183) (lf 9150296715071022415900)) (node (node (lf 10404368998033204142090) (lf 84666959036442) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 59928551661581) (lf 3318163) (lf 8855419026968287068190)) (node (node (lf 101166412513416) (lf 891803992664358950) (lf 101166412513416) (lf 101166412513416)) (lf 5973401673) (lf 3293509) (lf 725164212468531222))) (node (node (node (lf 40133852274697) (lf 891787499989942280) (lf 40133852274697) (lf 40133852274697)) (lf 12416524441) (lf 1810593) (lf 7600770206279531741200)) (node (node (lf 97316510998665) (lf 9076545759876487626766) (lf 97316510998665) (lf 97316510998665)) (lf 178126521434181) (lf 68727731871803) (lf 7379517370382741323804)) (node (node (lf 990895282853224602) (lf 84669375217690) (lf 990895282853224602) (lf 990895282853224602)) (lf 113813078204559) (lf 3490065) (lf 8043618184630142189620)) (node (node (lf 1360121175547961358) (lf 1107996566926999620) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 6241869851) (lf 3227987) (lf 88521021653018))) (node (node (node (lf 5033271307) (lf 693631312992616460) (lf 5033271307) (lf 5033271307)) (lf 8389107771) (lf 8255266891) (lf 7895909108658213191704)) (node (node (lf 47830836387863) (lf 9224281842053018107918) (lf 47830836387863) (lf 47830836387863)) (lf 57729259986953) (lf 14020102025498287898684) (lf 8043735265026314502172)) (node (node (lf 270365) (lf 91266444738596) (lf 270365) (lf 270365)) (lf 14027432137) (lf 3490079) (lf 725164211529007112)) (node (node (lf 3288670225) (lf 1107996566927245386) (lf 3288670225) (lf 3288670225)) (lf 9224371956933029609626) (lf 3309923) (lf 1107976778603741222))) (node (node (node (lf 112711552868493) (lf 76973062258700) (lf 112711552868493) (lf 112711552868493)) (lf 8523341883) (lf 13577380161132188794928) (lf 7822338305145354944536)) (node (node (lf 84628054252200188107210760) (lf 747680006079299606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 58829040082955) (lf 1056893) (lf 8043600158137004769310)) (node (node (lf 100067236446375) (lf 111057922768932) (lf 100067236446375) (lf 100067236446375)) (lf 6376054807) (lf 3195187) (lf 909815644810723340)) (node (lf 434213) (lf 14832804045) (lf 3342711) (lf 1126010965704917025)))) (node (node (node (node (lf 9597689991) (lf 891787497707962376) (lf 9597689991) (lf 9597689991)) (lf 1107986675685179542) (lf 17114587295) (lf 5829855753602429288464)) (node (node (lf 113811198828687) (lf 78069889269774) (lf 113811198828687) (lf 113811198828687)) (lf 1564849) (lf 136356019486902) (lf 7379454319987958022172)) (node (node (lf 102815008776339) (lf 84669643391002) (lf 102815008776339) (lf 102815008776339)) (lf 120960239378572) (lf 3482023) (lf 7379508369780556333096)) (node (node (lf 12483674284) (lf 909818391173873702) (lf 12483674284) (lf 12483674284)) (lf 5973385241) (lf 3227975) (lf 891801246972297238))) (node (node (node (lf 1188989886728962057) (lf 74774039298056) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 67624193450011) (lf 1712289) (lf 7379472327789397770256)) (node (node (lf 10403111059) (lf 78072305451022) (lf 10403111059) (lf 10403111059)) (lf 179225630408775) (lf 13946306040904549089338) (lf 7600896313666168111132)) (node (node (lf 34636696870927) (lf 7453376403172240179226) (lf 34636696870927) (lf 34636696870927)) (lf 122609439662223) (lf 3293461) (lf 8043744288718243676218)) (node (node (lf 11879702695) (lf 137447141605444) (lf 11879702695) (lf 11879702695)) (lf 8255135819) (lf 3391835) (lf 10805084196))) (node (node (node (lf 1155085) (lf 891789696731217932) (lf 1155085) (lf 1155085)) (lf 4094009373) (lf 68727060930637) (lf 7379409281792660979736)) (node (node (lf 1252047979033116695) (lf 693636808403271702) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 118761216090310) (lf 2089087) (lf 9298140883638609985564)) (node (node (lf 1319069) (lf 108856349327396) (lf 1319069) (lf 1319069)) (lf 6107619413) (lf 3260709) (lf 891801246032773128)) (node (lf 16174686383) (lf 6241869901) (lf 3309929) (lf 10805379140))) (node (node (node (lf 918820095555379332) (lf 909804097522712588) (lf 918820095555379332) (lf 918820095555379332)) (lf 8523341855) (lf 16980582613) (lf 6346391615862070296604)) (node (node (lf 972878685320454280) (lf 891795194289618966) (lf 972878685320454280) (lf 972878685320454280)) (lf 12175328513094859710474) (lf 2105597) (lf 7896044219945569435678)) (node (node (lf 1384489) (lf 135247849914404) (lf 1384489) (lf 1384489)) (lf 65426780905495) (lf 3359035) (lf 88520215789582)) (node (lf 4228309031) (lf 6376087631) (lf 3473785) (lf 6124958618387998687240)))) (node (node (node (node (lf 10134610055) (lf 1107960283042971656) (lf 10134610055) (lf 10134610055)) (lf 3825639449) (lf 106390194915959185433296928) (lf 5829873768000938803216)) (node (node (lf 927837191354318991) (lf 78072573624334) (lf 927837191354318991) (lf 927837191354318991)) (lf 2105533) (lf 113643749955258445145505848) (lf 7379481341585722294300)) (node (node (lf 981871590655615122) (lf 7305658335394219212826) (lf 981871590655615122) (lf 981871590655615122)) (lf 52232104501263) (lf 3293449) (lf 7822320299542938452008)) (node (node (lf 1523886) (lf 91266713714726) (lf 1523886) (lf 1523886)) (lf 16711885015) (lf 3162443) (lf 1107974029086474262))) (node (node (node (lf 110512261243017) (lf 639588117464072204) (lf 110512261243017) (lf 110512261243017)) (lf 16845873339) (lf 66528037642281) (lf 8043618164838932889616)) (node (node (lf 5704687641) (lf 7453376396575170412558) (lf 5704687641) (lf 5704687641)) (lf 117661570236615) (lf 139654890217690) (lf 8855274910680699322396)) (node (node (lf 87421577519247) (lf 9076707896060143026202) (lf 87421577519247) (lf 87421577519247)) (lf 5436465169) (lf 3293463) (lf 9371927876426256826426)) (node (node (lf 1433743) (lf 909835983359918150) (lf 1433743) (lf 1433743)) (lf 138003542139083) (lf 3473761) (lf 111061479538724))) (node (node (node (lf 24740957921293) (lf 1107962482066227212) (lf 24740957921293) (lf 24740957921293)) (lf 12685107357) (lf 13429788191944845393964) (lf 7379454317788934766616)) (node (node (lf 6715326495144419672198) (lf 747680004066017302) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 972891882211819656) (lf 14093889002893308837950) (lf 8043537107742221467678)) (node (node (lf 160532187643941) (lf 135247849619492) (lf 160532187643941) (lf 160532187643941)) (lf 22683533398) (lf 3211559) (lf 725157614727577612)) (node (lf 16174686377) (lf 8389369941) (lf 3285391) (lf 909835981346619425))) (node (node (node (lf 1171471) (lf 1107962482066817036) (lf 1171471) (lf 1171471)) (lf 17114325179) (lf 2072789) (lf 6862900449926877265948)) (node (node (lf 50029859676187) (lf 1107967979624628246) (lf 50029859676187) (lf 50029859676187)) (lf 13826097355) (lf 3187075) (lf 9297996769550045495326)) (node (node (lf 57727112241189) (lf 1126035154961088548) (lf 57727112241189) (lf 57727112241189)) (lf 135804116066455) (lf 3440961) (lf 891801246435426318)) (node (lf 34638307581975) (lf 8523604055) (lf 3219847) (lf 639585920856735752)))) (node (node (node (node (lf 13355901063) (lf 9224119709167897591816) (lf 13355901063) (lf 13355901063)) (lf 12416639157) (lf 1826977) (lf 6346391609265000529936)) (node (node (lf 82209907429036952849072140) (lf 7305658328797149446158) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1450145) (lf 1153058410315055288) (lf 7379508363183486566428)) (node (node (lf 4093878299) (lf 9076545766473557393434) (lf 4093878299) (lf 4093878299)) (lf 14027448523) (lf 3293453) (lf 8043618181331607306286)) (node (node (lf 11879686285) (lf 108858631045188) (lf 11879686285) (lf 11879686285)) (lf 16711885001) (lf 3342667) (lf 88521021358106))) (node (node (node (lf 7379454317793767399558) (lf 675616914483101708) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1126004373065261210) (lf 1621357445551554600) (lf 8043735258429244735504)) (node (node (lf 151738242203672) (lf 9224263827654508593166) (lf 151738242203672) (lf 151738242203672)) (lf 1646665) (lf 139654822838458) (lf 7527172387765978988572)) (node (node (lf 8191210140627843104910) (lf 1107970178648211482) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14027448525) (lf 3277083) (lf 88520216551438)) (node (node (lf 3288719405) (lf 108858899759174) (lf 3288719405) (lf 3288719405)) (lf 138003407790235) (lf 3162467) (lf 91270270189606))) (node (node (node (lf 9887797121270329483274) (lf 747674511205515276) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16980091053) (lf 17047617742) (lf 7379517368183718068248)) (node (node (lf 7896026205551489900678) (lf 82470351699990) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 58829174317131) (lf 17114783967) (lf 6862999530218191224862)) (node (node (lf 161631833489447) (lf 108858899480612) (lf 161631833489447) (lf 161631833489447)) (lf 1761367) (lf 3391789) (lf 141296639705100)) (node (lf 20535787572) (lf 14832853205) (lf 3506545) (lf 108862456561734))) (node (node (node (lf 43432789811215) (lf 7453160223793056235534) (lf 43432789811215) (lf 43432789811215)) (lf 12819226783) (lf 2023543) (lf 7822131141761518780444)) (node (node (lf 50029859659787) (lf 909809595080851478) (lf 50029859659787) (lf 50029859659787)) (lf 59928551710789) (lf 3252619) (lf 8043699237328807100446)) (node (node (lf 101716168335497) (lf 91266713419814) (lf 101716168335497) (lf 101716168335497)) (lf 1108004270018969750) (lf 3547567) (lf 88520216346638)) (node (lf 135802102669463) (lf 14967070935) (lf 3391869) (lf 9076473698983914684424))))))
set_option maxRecDepth 524288 in
private def p17921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13dc1524a8d8b260aca092c117029e049421845438762150a0fcc1f9019d0bbe15e82bb06220afc1774a8b82ea0552544c01b003e21ea543c1f902c12a1629980ce8a8f151c1454a8386221c32540c0b703b929a653482b294ff10ac15849d185fe274253ec3a506ad29ee240843b02bd29e616182b094ef0b1c1584a758b1a0d4a539c5050ad6077235ec1370d7929c6110820c94df12fc25e84dd09960a82536c34b0155136e26d845e94d717fc26249dd862a27720ebc34303ad29a61888483099e11922eac5d50571075e0eb8a2c94cf0bfc532c35b0551298e0bd815494c305bc0aa4a5f85e60d7c18882bc8a870bcc2d385b8838307042a149f98b5615420dec1bd02d1180615f82a48bef079c2fa45c786b6171a02fc09b13d6147402f45f583ba165e4fc815885df0bbc2cb82a48bd7079c4f145e38a22182a2ebc2ff0551175618882ee8b9b13e42e5c9d50561171e1a98a11055116f60f0856d0b3d16ee17f82a48b730ec41ab45b7862a0aca2d8c4670bb615e22b8c48306ae133c1d284be89ab0e942dc449989d2126224bc4e9092d134e27284d289a3139426a414b89ca134204ec14b0139125627484948987139c26140a38296028a073c14901cd131627384c4898f139c263446789d6119a2a3c5bb0a8d00062b880008adb15c42b645418ae2150229cc5710a7114c62b885308a3315c428c45378b6214da297c5b10a5d147e2d8851e8a2f16c428b45af8c0216ba29fc5d70a7d14b62eb852c8b6b178c2ea451d8bc614722d9c5f70b9915ee2fa85ca8867171c21944178b7a105a2bcc5b7082d14262da841689e316cc20b428b8af60a2a277c5790515000628480008143052c0504135828a04d2276c4010bd5027e0a5809e815b054c05640ab82a602aa0a0c14d028104f60a6813c81df0544077449f89e2127a09dc14d027504fe0a6813e89c713b427144cd89de13322dcc4c1097915f614584170b7215f22b9c573051515fe145857f0af927d6198801b0579181e17f89f48ac3181c2b04a5d8346064a52dc1eb03c129661148a578332065252ac2fb02220262529c1b1003205b2528c23d032d1cee39d81e0949f276c1574a4d874a08a45034a1f83e6287a020c0490081292e2b389fc8bcb175c2f245fb8bae17ea524c063034528be0ac854b886628bc2a54a1f943e0582510c9cf0b0517161ab84430b89287618882fa8e7728742b6471b802e1c6a39cc1a50ad117e625785f906ad1cde2d283568e3702bc09b80e08aaf155c0af470d802e04dc04c45c98b9210ca37cc35f056518c62218a268a4313f431580890c6113f603f80810db9023639d871b08a21ce2020c12b011a000427e8520807f0104001803e85ab10241bc42d385a610a416a45eb867e17aa368c34707c210c2234c4eb08d104a60a781288d7b005c0484525882e149409a45ed8002288408245778362065a293c5bb0a4d027e0e4833d013d15260058008853b0a7436886bd02021a2a289c32505f50a7614e86f901ee1cda212c5130a910a7607d80f50e190a5e14e829703d210922a1c577051514ee29d85ed0a45048e2a181228a4b15142d9450f8a1e14922a2c6070a8917862fb85e0948f08c44f84a4586a628140ee4a438552275e51981568a53144c294442b93ae10ca212c4f109de10ac212835d08f929062c082a88b7f16fc21949d1886627441774a3f854a28f651981548bb7143c2ed4a3b815e002251cc1b302d928de4f4858a8bff18042ff4035806a002251ac5890aa60562519c5510b0f16c42c34a31854a16062198581145f17d42df45a986ae140600085a90bae1402016c02d0aaa14562fa8514824f053c09344f3829e0f94200843088d713cc1a6846a945b13cc23545eb85ea0cca2bac575051516e628985bc8a1b14342f54543882e150c30085b48abf18042af45118a2216e420b475f86d62582299c5f70a6514f62f1853c8ebb1d7c3ae82a08b4f16642d34a2b8bc614822b7c6070add28a626c849089af139426b45dd89d611a414585db0bba15e22fcc5a70bc617e22d0c6070b41174e2fa85d2944f155c0ae45c18b8210ca29ac5d70a69164e2d88592944b003c0494a2393ee1552510c4fd0a79157618889d28a17142c2ae4a1f8aba2876159850b0b2915a627d81608a0715a42818a1b8a02000250cc369142f0acc50ac3570b1b16342fb85a48b33178c2cc4a13855213de2c084f709eb13d400045538a16154a508c9e90b45278e00089e302b114ae2fa852a941f07cc1b48a06941b004400445ab8b6216aa2e2c5c50865282e21983550b8b1714504c5d70b51155e21985570bee1702503c35703c228162d585b10ad5280e0bb815e940307cc4f8c43313e2078227dc55709f6159c0f049ff89f6155c0af49fd83e607824fdc5c5086527e62b289f78bea152a28dc5f50a3527d622284fe93a327442cc49f38866077c4f8c5c513df175c2b444fd8bc613f24e9c9d305e516762d8859c93db0bfc17844ff85e2166427f89eb89fa00024e9c9d30b31165e2cb89e98bea16024f3c16113b327642ab45078866171c282c5070a0a00024f2c00113c7152c2fa84f493c301340cd8303023a01824efc00f0011277615989db8b1a276627d84f989f200024ebc5c113ab17dc2c649d389fe170e2e1843293a3178c2e149cf8bee155a4e6c2b5059d) (ReplayFast.packedGroup 6 0x76e14d8153029a053c14f81510e920394012878901ae076c33c868f0302058c04886230d2d076e0a8814d0e9203943c480d7004a0a6c0a9829f0166076c38786e10302058c048871d0c4701f43b741db85360a540f440558536054c0a6814f052a0a7c148876316ae0154311867916c22d4a02acb570ec6001414d8153029a053c14a829f052201541148b5f022a186c3ad8b6101fa1c5c27a405596ae1d8c0a9814f00aa186c32780b503b62b6c2b5405596ae1d8c14d8295053e0a445ac8b610cae1d8402a86a703d6056c2aa871796c61d7232bcb5716c21d8c14d8153052a0a7c14881510e2e1d0401f875d16ba195c0b186a68e2f2d5c38b864f03b62d6c2b545038a0607825b1c9e913ee0a9c05b815683b702cc0ed4b6182a605440b78025007e1d025afc005029a053c11480f5022a1d6a327c055000607ac327816f02d5193e0a8814d00aa1d8c14d8153052a0a7c148875d16ba1844327865f0cca02e40ab855116b7141403c8b5b0ead2d7605a80b30e552d6e0018b1896b3000c0a9814d16b5015602a8b5782a21d8c32f835b0cc9197e216842706b901565ab815302a200fc3a0842d084e02d432f802500a9197e2168153084e0d7431d463382a60544388865f004a18ca5abc761000a000c0a6815116ae07ac06b81f10eb12d5e0b7800302a605340a88b570c22193c5ac8b5b834a01f4048875696b31d8c14d8295053e0a443ae815b0ab615542c389f7054e02e40ab4b5782de1d8c14d8295053e0a445a9c0b501661cac3ae471780460a6c0a9814f053e054430d8645004a1a3c32b8b530d4f05440a78645029a19e4002800301ae1a9c06287588caf053c0a6867902a6186c00180910d2e01f43ab4629885a0a6c0a78427053e05443df874d0f5e06040ba868f0cae02d402ac35d0e2d014e0a9814f00a6015430d461385920b0c3a7453b8c520314309438383920cf423440e7843a0e44073853b01410dfe1c1841b06fd2d5603e826d0269073611081cd16a7058c0c44b51843a1252207c40f02812d3e1a98a1194220a9a54dc32705ed11ae2358a9b14592d3619582f684030074100816c96970dac1a94b4985b20aea1f4c3e309990e6e162839a8447088c150425987d209625a3c403096a138a58ec28104ee065a13cc27916392d160cb8b4388ba12fa12cc69304b213325a0c45f157f11940e7c1cf14591b4617b82fb05720af41ffc3ff0da112ee11e845d09750fae55f84c4823708f408d412987d604a259fc2c905492cf601082b896770ddc06e4b3980420af212cc25903292cde0d982548a3314642c44b3581ca00ba2d3c3af0b4d00de1d08036965306c400c8b290aed09560cb8255032506ae0d581d503252cce0d98192966308d408a825d03291b461ca86d08b4f0bcc2d38356965f06cc5284b2d865a0af2595c2370329043612b810d024d2c9e0108b26965305a40c9827104422c7a593c1690442065c1388b219642065a592c1b3164a2c3413a8141032600740b6816903f62c7a592c40d081e1192591c1a103292c860c98b1f83a209541504b1d84e2065a58dc01916292c660a9814d16292c5e58982a8962b06c40484b1394220d52588c36b142d2c3e0ba815d15272a4c2aa4b0d8366065a585c0cf056614e42ca4a3b802228ea584c40708612c1e26c848a83af118423281d702d12c1613a8405022204f2524c1d314912c0e0f88ab6838b11440e24219843212520e2c1c508cd2c060cb819304aa074c0d1469384be1332317c69300b2017431746938d26016c30d4acb82f21104565815e81bf007c1bb82bc81b7036c00380de94df01d403781d301550a5e14b8a6e824b0a5c09246d1852e1b42279c29709e510c614b843085430a5c1504aff86d20ab250ec3a514392bf617e8afb86220bda57cc229032d2bde571870a95eb03dc35d4af3808614124fcc15913f20d524ebc56d03bd1cae4eb82a68dff01341d884fe8c8f1a0406286468d871b0c37f80f50e550296052803a95e30b942834aef847a0652576c22903bd2bae22285068bdf11a42ed85ee95d30694573c17902b9174e17983110ba60af2572c9e515152b8e39a80f50d9d2b861d8835495bf01341794add93de077256dc587054d10e621c8154947b28f41534ad9834a064a546c35f15192b5e009800895ab012c2824123828e093c02e81228ba70d7c1ab44578ba6115a569c17702b92b4602384fe959f05dc0aa8acd94460572565c50b0ba12b2600a854894eb29d41594a7d94fa0bea563c56b03c117ee2fd84ae958b01242824ac38b020a9a560c01500112afe2ff8508957b0ebc1ab4abb83e227c202fc04300bd2ae60aa89ff93fe153255bc9d902bd2ad61618a3e9567004c0b44ab186d6171a557c2c307352ab651b82ae87370abc548858a84ff0b0c5184227804205b2077c27f027d00de01b822701dd0e4e1cd8393056d1dd63b9877508612aae0f5816a8c03180415c4aa983ea0782553ca1b0a7e041a552c1f302b52a8e1a48a2c95430c0c17f885a953f143424c41f986da07e254ec36905612a6e1a182b88b770b242dd45d5874a0d522ccc353057e0d7c15d41658316059226ec22109ba0832109c9eb151e16642ea420f84260a341074a9985860a9254bc1a502c12a560bc815e8bab0afc2ea45d38ba616fa549c9f715152a464f482a4951f)) (q (ReplayFast.packedGroup 6 0x5340a78af48c93054c0a68621067a0cdc37984590dd5190e0a6814f02a2190c07b864c845f14442f88494845b128420f8291094a138c23f8427052a13340a9814d028610bc14f8151145a192411686f10c6e1cd433187330e62139c129821d072207245b485290afe04bc04fc11d013d08b60a9814d028608b411784d701ea1c24385862b16de1c1a324c1530286053c0a886b50d9e1b3430e86490d9608b41178b6f89ce08741c881c916d715fc5b4c5f30929178e07a83dd0e15135e0a6814f02a2195407a8648894b109c14a84a1099a054c0a6814f085e0a7c14e84a516d218dc26b81c916d9135e0a786b5084e0a5425084cd0e6a0f74129814d0de20ff413784e5028610bc14f85e30afe183426b847f16d62db6516873096d7050c0a8866302a618dc216829b067a15f41c8849f0e65178e0a686f107fa09bc0a8866302a618dc272842d0536050c10a821d042e1ca4399872715ee1cc419e849f08ea11fc244872d09ae1cbc1c285e295ef10bc14f8a2c89df028428784ee8a8f031410a8547026912960a6814f0956129457b4b69829a053c2518af595ea1bda50ec5830b0a275450482af143a0d520e5c1cb03452d9e00382b9057a2d9615f835f169d2d86280835496932d845a44a7f858629fa205c40b027904a60358128815b074c0564b63809200022a1c04d0a852d8615d834105792d7e12d81e8867f0be419f82fa8a5b286c29689ef01822d7607d81de93f30d6c4efc2a70b0a282458747758b1216b41ad8b0f05ca0aa23b0c1e70e1f056436dca5903bd1a7e15282df055d191e296854e8c47002c4ef41138036024a029c427083e014c1e183c10226093e0db8a5083ef00140374113884e107c02983c10786054c0a6814f085e08f408a800502260c3403741138226010c025876682271dec0238756810f066c0aa405383ee191c155808705ea10b420f8153029a053c2178427074a044c039806f0016066400282d100a6093c3d7877500921e7c08a82290c9d093e0cc82c50e920d6c4fc41f78656021a089c41f010e191c1558311085a0a6c14883a516ae093c08980af032e0dec0d2845d036607dc10483550b4a273c31184910d3d188e3ac86230ec1093e5ab82ab085a107c0a9814d029e054408a8229049e1d5c3b18b5d06f61d641b58627140e14ec3b0870f00f606cc36d4b5d829a05445ae424f96ae053c0a68115045210b420f842f084e05440218775049e2d765ae81eb01b60d7c50b4b5d96ae053c0a68115045207842b58b5b8b562c3a127c043055610b420f837b0ed60dac0288a0683ef093c02181f696b30c943bb49f983ce27e2323c087064a1f7404382f516b20cac2168153029e10bc3bb8647008601bc16787cb0016184c02a4b59864a021a5abcb57008601243ad4b578eae01143b640878d52021a5a9c4d908bd021e17b82fd010e2c543e74adb82c20784318c1a515f1021e17b82fd085a107c0a9814f085e109c0a8830f010e1dd4518876f15b601b40cc8a3f02de05dc0bd87710e86004c01c4087885e0a7c5168049010e2d4c3e88a250c612d4e17b82fd162b29942c28a09074a2c3e1ad835495b7109c217841f085a1dd415f82c90eca1d0a518c427085e107c2168775009e002c16c874305920152318c7af0f3e1efc1df81770c621f52512c1b308c51d960a981510016076c01d469f80861a7a029c05300a91d0622184328e7b0db4503471d85360a44105471781ae036c00f83788e1f054c0a6815100f2032c29d469f8f0610b420f829b02a6053c148837d0ed608341b681f50d3d1b861b4836b0f2d1afe1ad8b1680a3054c0a6814f02a20142323c76500861dda313c36b03e2281a043c153029a020c043807b0c4d014632380510a7518e60a9814d1449014e0a9814f00a618e402886be8d53054c0a681b70656025a353c153029a006c19380928d3f18d402886a883b700542168153085e054416781db007d1a5e15f8a308ccb1d343d78b0f0f7d197e0ba8a3e8caf054c0a6814f000a001c32b806e8cbb1e8416287468caf0bd4049464f83ce165e2cb81de8c8b0b1402a463b836e0242314c1750f11188e0f881608c3706dc0cb461182a605340a78091012e000c17a806e849f10b420f842f084e0d6c3ba41f786b61d8a0edc29b053e062c009818280ab054c0a7815100aa186c30880b50cbe18ea04ec253098901560a88055029e191414d82950cbe199405c81e90cb9015602a800b000a000c0ed809d0e9a03943c681f703ce05440a680d703d629ca0fbc003000a05440a6809d00aa002c3a680e50f1a035c01281db085a107c14d8153052a10bc213862903d2079c370870f00f2058c0488774813b000c00280550016076c0a681510c9e009431180b501660a9c2c189cf013a1d1406b81eb0cae1a7c0fb81610e95027602a8003000a002c0ed86230166193c012809d0e96195c0fbc153029a1a5c14d814d052a07da04ec6230006001402a800b03b602cc05a82a70b12154c0ac824f0b06273c32781c7004a086c14d814d052a195c34f809d03ef01e40f486e0813b1cf40a1809d0a4e0a2c0fb81608d3f054c0a681a500f602443a146238006001402a800b0c451a5e58a87428caf054c0a7800109ea2a3c2c489f705fa0a9c03980b703320562327c1db16ba188e0a781db05360a540f481e70d3d) (ReplayFast.packedGroup 6 0x4bc37580e7013e190c04e86b90722053c33b83d30286048420b852909e2168428885df01f2054c310842d085e1bcc37a8467067604b4374802305ae0aac5758318825f039c04f8643013a1ae41c8814d029e01fc33b83d30286048420b85290a22177c07c81530c4210b414d842f053e116422e86f30dea11a419d84370dd21b4c096802305ae062428282270ad6296a096c52904c9048604f814d00fe0fbc375845d032d047e26c842d083e0de204ec0e7029a01fc04f814f023e048404e83ed07e21bbc115829c81cf053403f842f053e13ac0734121829a01fc0a78677013e190c1c786ed08ea02cc36f411f829a054c310842f053e03d619e80e7945a1bca04ec09f029a053c03f867707a6050c2888603013e05340a7807f0cee0f4c321822d029a053c33b809d0dee11bc05a86ec80ff054c0a7809f01ee186457b86b7067a053403f829d09ca039c1f98643045a050c14a842709a2182c25f84cd0c9a0f4428883910d7218242ff860b0286053c1e884c50a2209341c7869d08ea1ac203fc14f013e03dc217829f00fe28b435b407f81ce053c04f80f70c8608b4216829b029a054403f80f50d720f5c11586a501b603143cc84d9093d03d60a9814f01ee186434a807d067a072427580ff07e6190c0a18391074e144427885630bbe15140d4846916aa10dc0628ab680ff039c04f8153029e03dc30c833d09d60fcc321814308ba1abc03f811f01ea1ae41eb822b0d4a1acc06283890a4903d61c880f4823f053c1e883cd0d7611dc35840f582a6053c30c833d039213ac2168143085e144427884170bbe168429484690636028421a82ab00460b5c35640e782a6053c04f80f70c3203fc321822d029a0a24137812f025a09b4135829d0d2a1a9422d83d70d6e1ae419e80e7004a1414346855b02c6056c3e484d90e39027e07a842f053e2db40a880f50cc6052c3998391043a069c0a786b502a618dc0a686f10286072419e8121023e027a090c1510cc6054c31b814d0de204bc096826d04d6039c38f8729004600940e68714813f027c19e81c9024215f204fc1c9026604c41458527013d052e0d380f502a2198c0a781530c6e0534378822d038e052c10a82170e521c9c57b83d70e620a7419e83fd02a2198c0a786b5029a1bc40a1847508e21cb457183d9071e0faa0d3c0f5085e0a7c2758b6c829703d410d81c7029608b40d3421b829a1bc40a7826f04d60a741eb8728838f053c07a86b5029a1bc412582530e4e11c457141a782a2198c0a786b5029a1bc40a185750bfe069c05a872c834f11bc57183dd0989052e0a9863703922bdc39840f5845a054c0a6814309ae052c07a82450c56071c20a8413071e0e4438187090436098414381a70afd0a1e0a6821708ea1b92130c14d0c0a11bc1d4422b885a0a6c242849e843705340a7826104ce1b9c1eb829c838f05340a580f502a618ac12284d7045a050c0a7822b0dae00940e3821b050e0a741d6870709d60cf41fb82610dce0f5c3848437023a028c54f852287ef086c0e380250516149c13243ad82a60534315814308b2116c38080970dba0cdc27e82630e7e13ba143c4d70436054c0a680f50c56071c012824502861394133857f05160474306852701461044268422b829a052c07a81530c56135c1168143029e08ac1d68287042a087410b86e70e121b9457b8707067a0f5c14e83f908fe122438283f709a6182c28884710bc50fe6216829b093d0f5e216829b090e127a1d6c14b01ea05341eb826304c21b741d686e687af052c07a8153029a18ac1eb81a78392069a1ebc14b01ea05341fc86e509ae050c11582450afe18141eb847b07f702d438143f9829602cc26b43d78296091407a822d029a178c1d4c4c50e150cee013833b04cb0474051422b829a13ac0d3caf70e0d052e26b814f02961b3c0d3847108de1a8c05b86c6834f053c0a6868304ca135c217829f0d9a28b436583a90456053c0a9861d067a07241c8821d09d2053434181430afe15cc14585f30ac2149c24c8435086e1b0434883d7034e01f403f869908ba1b120d3c14d029e1a0c0a18547034e1aac1d6869887af053c0a9861d029a1a0c216842f07f60fe409886c50d92028415a802305ad0eb614d829f02c6060a1d4c14f02961b3c2138295097e13320a5c14d029e1a0c13284d7048e052c366821d09ce053c0a9861d028610bc14f8a2d0d96072419e857f0bba181411684c3029e0a7c2178a2d0d9610d4360814d089e1b0c216842f084e0c34117c513059d052e12384e7029a053c341826502a6187426b822d085a0a6c0a1842f053e08bc14e8a2d093e1b2c23f81c90296182430685ff0afe131410b83d70d4611d4363422f8982107c148822f097a138a117c4c1029a053c34184d7045a054424384850d56036c06284bd0f3108b620f829109421294271822d090e12141d98231029a05442138295094213340a98143029e10bc14f86f10c6e1cd435a86630e5e1ca427383dd04a60e241fc821504d628b439881c9067a15f2116c4a5084e0a5425084cd029a053c116822f020203ec2538688845f128420f829109c611fc0a9814f0d7208bc32480f70c320cf419b86b708b21aba117c6430722087421382950942133432684e7075a0ea40a1822e8deb054c0a6862103921bca35cc14d029e1bd407b86b88c9b))) (q (q (ReplayFast.packedGroup 6 0x11142e444c586b60a9a261c36b071d12161ad848488ab0ec40268b60887310e422a44c189b22afc5a942b386d60aca25ec32b05ee0c24258c1b7038a28b4231433d86d60cf2257c1b70325129e07c80c0894b13dc0504499929e0d6c24c42ad86d60b0c23d82ad0b160bf4548421786b6085a24cc32b042d125e17e8b16891314045a5448786b60b0c242c2a7146e11ea229c2c313ee27a42bd81551532114c21f447b86d60ac2228c451111d11e645284431151049e093806b08f10196093806508f30f9417c447788da12e2228c35b08a10c761168431063a0bda191c323045911d60368a6d00e911ce164817b0e5511c60a7815300d911be5a582c5142111a61618ac288cf07742fa85670332273c54b819288b728141a94459946a0aa2228c891038621e2227c5950b121a7c2e44437858a2a3a156c2f905ee0e9418883570b1a0ab221ac445075910660038b37036607140b6819704e20a82116c309045909ce1388273044d095e12b8126867f0bec19f8b08882b136425b441382fe05aa208c589054d103e202813a87f305bc0f5816687ef055c56e854e87e71dec0c3c1b3030d0fc62c485530ada0f621f7c2c313bd0fae15481c906a90f7626c848c85e30ec417843db8aa215ac1ecc15702de2aac0ee43d78b4616b44fb83d38ada1d821e8c4450b02299a1e5c3250da10f260d98080875b013428343a98b92154c0ba8a8b0532289a1d3c55102ad0e661ef83e705f10e3e1c785ad0b710e461148738871f013400043898806117a18fc31f06120bda1c1c58b05610cf61d28a168677164c2d5833785660c6e1888a7c86330b0c1538a3715390b6655682a685ab28dc15842b58016283214ec1751516057414cc19915b10a5e5208af11415088e514824104462c1a145c04d09fd0a261bb8287803e0aea142c4cf095d0a0e1b58a7e84ef0b8c1738b6084db07ac1af8a2884d7111417f8a4084cf099c22384431185099e46384451199099645f84431175098e0bb82c30e5509862e481f104a7142c4f882518c620582126c1eb1451092e16281750e55091e1628245943a0a9a120c1a1165508be11883b3140d08b6185843084570f1403f421d87fe0bea10dc399056d085e17b821585f60bf41d28b16839b282c52081c9874a071e17e82f8838b067c0d6819283870dac1a985a50b4627544f482a915fa0aca0dec04b13b9048e1ed8122835311144e8412f838604ba0d3c07f052d06760058a3a830f2c9c11340a5801602920c2c0190379058e0c382990309050e5948a5282670534592413183661192040c01d010104a612e812882330a0c20740f584ee2d1a050c2c9054d027e1e5841907910206103816c804b01fc0a6814f0d06027c0a6814f02961a241e8867d07de10bc14f8025010228b43424081829a053c07a814b0d12139c0a986170cfa0cdc0a184170a52144430181c901420204338818d0cde094422884c6804b05340a8814f0c82054c30b8023004a19b414d829f0315027e0a6814f0d0601fc0a5868907a203d40a8864102a6185c0a184590d0a13ac0e4833d08ba19c404f868707ae08ac33a8681042a09a41f6857d049a11cc339409f829a053c0a88641043a054c30b84590d0a0cf40e480f5013e11a454f85d8813f05340a7868300fe052c344813108fe116434284eb01ea054c30b8143085e109c21a867902661a041f68119089e19ec04f830c826710b415a82d48263053c0a9814d0c2e1164342833d039203d40a88641026604c20a5c295084e12c426641318bde04c2099c14f02a6053430b84590d0a0cf427580f5085a050c21784350cf204cc2f8851107da27343404133829a05440a78b510c8104c610e8496825f016c0ce412d859e00ea090c4d9097d01f60a9814d0e0218f403e8722823f0cac17d411983920cf42d840e78f3e10b4217865d05a2015203fca57029a053c08c807f0f3605340a7811900fe1ea407387a5088a152c0aa816f0f4e298c0bb87470f3a03ee0d98ab281cf0be417e81950332065c17d814d029e046403f832503661e843ce879b0f3e1e9c0bb8ab4816f0da450f40a38f4a1ea417f879e813f10b4217822e80ff05340a78295084e08b404f807f020203ec07380a3053a12fc13384cd09a21a2430483d1048e29aa051c0e7029e027c03f810102a6053407d861715ee1a1419e84eb028603d405183830bbe02dc28840a3813e01fc08080fb01ea039c0a78153029a185c57b8685067a13ac081822d02860a5421380a309b2133434483d1048e0faa051c14f029a10b414d849f0d0e10d433c811f014602de1e883cd0d1211dc33f40a381ea053c0a9814d0c2e0cf40e484eb02a219040a185790a1e176c051846713d61474090868908f211dc33980b70cfd04860e2844f00c1047e216842f00460b6207ac14f029a0544320838907221a04115868681cf053c04f807f01f604040a680e7048e090434484790ce5039e03f809f020203ec0a6814f07e20a741f7867d08ba19c413181510c820fb4340822b0d0e08740a9861715ee1a1419e81c9020608b40a185dd086a19e415a811f0fc202764ed82ac80ff054c0a6842f053e01fc31080f5013e190c04e86b90722050c0a6814f00fe19dc1e980e702420a741f885110c06182c1168295084e12fc26884cd050a13143264121885e0a7c516814d00fe) (ReplayFast.packedGroup 6 0x2b6a2d0c2290c35143e000850e8b1b0c1c547458186221be22aac39902ee15544fb85268ac3079c272c5050a210c6e022800083870c1c52040a7800e158201ec1c3007a029c18d84e4873b186c0db832b14a90c6e18d88d912aa02bc483804509f2286c1ce84e7139e27bc1af836912b22b6c126895686370c6c2bfc1f10afb156c2b58ada89cb029c272894111b215ec021839d06d20f244ab44e5814e1394021857b92820584447403d814e00f442645758092135a1a2c307008a2a3a0e1c0a70aea0d141ad81c311be02bc48680450ac515d605383450ae915e60ea8a2c8aeb00f442945639426000417e85ad0baa0be2280c4d90366075a272c36b0739131616184c483430c1c54c40a78342029c2284341808a1412053cac5007a141402283410a0220dc43381e7014e0194434434180ea21920d0c03d0ac60be417b83a506222c4427281a1068224a442380e907ae066c2e483570bee110c1af836903d624b4514892a834306844938849060e24ea272c3a5015e0efc07483d70b922c3c27288f48ac70bf42b181a1007a03a422885890b922a644948847088624b40328af3110906860d089268ac702bc2b180af01d211442c485c906362a6447a8443061223e22b1c0e908a2162418d8a6511e515860d98b37032605a40e881a28a030b0c2c985870a01151e1b781f5161514b652d80da84a7094c2e44529877e0bea293c1e702ad126e24d848a8a4b27fc0ab452385862a3a096c1c5000e001420c81b302a2054c216812d0215147617e8afb055d14462a8856b0e1d143e16185950b1214061578afd1531119e0f881e708cd13f62218a4686130efc17d83bf061112d607a843989b208fa1f7c54d0a9e273c4f78ad30c62077a0b0c00704ad0196195861b036e0bec25a8464807b0584057803d07de24a44aa82ab097a1144562806487df058401e8439015e241c15581c5097a019402484e712b20f4c3d7835f06d20fbc4ab44e78886141a21cc31f02c202bc01e82ab097a019421c84e689ef14142794439838a079c22885050092249c3cf8419122a10e423381f31255139e0f3845109ce1414024892d0f3e106422180a70b9224542a9817702ad139e49380a7135d0fbe1f78a28844708ec1114439945a130426c831108c206940da8ad304462a342ad4161807a058446c803d0f1a0c7c0e2841911ce139c0bb81e702ae15344fb89cf0b7e23d4516843909c913ce0bb85510ab613c60aa829915a5139e01e88f289cb110c47c4161863600f40b0845112a9058618d803d0ab6114421980b109ca110c0f8895902c2069452843db83ce001c1ed44e58f5e10644a044518ad615443b0421f843e123a21cc17715a6057c0d281f308c2136447b433d86220cf21ccc177073110660038419036610860b6822102d10c6e1b585930b560c6c15940d3950a159a044c2b3019e02240b0403d88420aac069803d05f20e944fc82c30872237c0578451121912c626c8460887300f417c83a5087111460248449800216b4587443987ae2c3a210c03d05ee0c4419e82f888030ecc2218a0a873307c40af4345858609161ad824484bb07f40b6403d84ba0b0c16282bf05fa0aac0698399068a0d6c01e82a90ffa16240578b63100d0fbe102822287a72d8c19b439d80020cde2ca85ad066d0e6612e82c305fa0aac069834511be02bc486835b0092284a1a2c2fd15610c26528823d1685097617e82a50b0627541578311042d049e1b58a1508f500f6003800503ce0d6c27882a902de162401e853101fb038c05f40d381fa049c06942579632050a093c309065612c2085c16902da08840c540fd969a034e032889100ea22aa068c4330b8616fc2c385b513ee10e4152407586b60f5c58783a505f20bf409382a880e31694503853301fa033a032c07501a2001417c82f700e20d140558a6f0526042c032407580ea034618482fd01a20bec0698257111e22bc0f3825d0a9e27bc0ef8229168909760ac8157033205dc0c981b31139095e0d085c706be0da444c84d9160e11b425b40d381a6068445888b5088603b64fd80ed0b7d068653281278b1203a62a983d281a711441f7889b015e0ecc44140d185ea0e9406980d1042e03a2076c9f713de1d82068c21701a222c445a836b0b8903a626088b306d20f5c1ab40d181a2085c057887a81a7085c44740d1842e22c40f38885116a029e118844313e501d617c83a5000a0fbc053842101a6034445880e9033201d40858257032903a60f385f7145e05640f584430aa222d42d5835706be0da451488b281a7108400280eb073a03b41d180b1077e042c03a8b5f0d2611f2068c42105ee0be42008071000a03440cc80750216019412083c481a30e94003800509ee05bc01e82bf13f102a6224843e814f0be417b8071014e02a2038c00509ce01c4037825d024d029e0a882f705f210040028345014e13cc218807507320ee41f180b101a603a40688b5f08fa127c24884e103420a82054c3a507de10040038005015213cc16780750eca00f40cc843102de0edc27b88b1116a079c27244f782aa2d6c2a843ef911e22541a0c35b07dd02a6003800501520d0401d44f186b6079c52144ef8c8e02fa273c00505f2042c03744e5888628ba26bc0010a5a16b41aa44d38762013430343a78a0a0e9a268c17b058e114c2c5847a898f)) (q (ReplayFast.packedGroup 6 0x6641b1c3630329145e0bc8a950592156c2ac85170b0e27bc0178a810141178e0bb85e284a309444fe45e38bc627f41148195032e06640d2815514462a922f1c5670aca273c4fb85e3154907e61b685370b5607e2087ca01021e1722310c447057918661b681f5143616a429a89ef019e0404554432783ea0db4117421586b60c9c10a8a9a8c1b0c0442f42bd886616ac2dc83b1009a0af21ecc1e707b1182e02385048c1307c42ffc1e703ba17d62b6840c872314f44f783908bdf00042d4859f14bd0af61af855d057908ae1488427052a08fc1154037800e02bc01b457b8b0e0282277c4ef02ad14b6285855309e10fae1ad83ea881703a420641f9881607e2288c0490256144450d451986be14b21d9c3b304620d9e024812b06ce286a1ecc56d0aa6001c1ec45118a6a033a22dc36d08b62aa227ec04b008e20d226bc76f030d10361ad80be87af0b240bc80a10a322cd2087c50b04a103be1af89f481ab07c427e408f81aa043a040c1f30af900de01b8081011e037c20680ee85df111417f804d05dd0b660f889e6825b0cac0db8b010129029e16c812d007a029c05783d71261029e01e82d9014e23f41ebc3d709ae02bc0f3803d05b204b428880750b0e299c49744d787ae079c01e80a705b2144403a858714ce23ea1ebc03d05b204b41eb80af12110f5e01e80a705b2236a096c4d7025a0b6401e807507ae2c3c1d889b8825b0b6409644d789ae01d41ad821705b200f4195857b1121135e2f781e706b611441eb852f09ae2c3a2f8c4d312b517be01e82d907a2256a1bac19915dd023e06f8037011e0202182c35b09490b6618282d906ea17bc057890f07a20dd22f7c0a707a223821bac2d9014e0dd405780070c110dd6003860b11b9035600380d485b30c1416c835b0bea2d9c198837485b3001c16c8413809a17720fdc1fb08250dd65b1889681a30c1c0cd80d0806f081c1bb80370511035619881b713ea035404c42d98b8a0b6201bc16b006e036a16cc3750bea03a44a287b705b10dd62f783750bfd17be2ff80490bde0c144b245ef8bde17c4449460b8f120f2a304c79b0796242a302c1f114e5140e0f88502825b00f44af410f821e04b2301c17b0a4d0dd600383cb064a014c17d432f86ea0cbc15e45dd888a0bfc1094305860a11421edc3e307850c8e09e8090814f17741ad832316ce0f6c05380e90662225a2eec0a7007a257c1a285dc87b70f6c2ee804b0bff00042fac35b0645177e1ba8b2c87b7029c01e85dd0096257c282856b014e00f40f383db0bbe07722f9c3bf05f117c618284f28bdf0d6c1988b6689e305dc27845e3853205522eec5e3014e259c1ad85dd01d20c8a2f1c5c50bb9177e0f889888bbb029c01e89b9014e00f403a895e8bb7011441d45d98332069456745d5860e010c50945c78c6201022dac35b0af5166616683bb076e0c72242c04909ed10460248a8e814f0f4405343918212032e06581e086cf14fc084410f800e186c0db8331021e02621b1c39103250c8e00380be859b0bec19182f885770dc416682ba843b1a9c10e40b1864e1a9c36840a7807a029c058895b060a0d8a05fc5ad0b1202fa1b1c7b705b21212058c0a701610c161ad80070193161c2d580bf8b320a9a058c1e7018602c4078835b007a001c228841107ae14bc2c382bf06a6030405f82a906be0d8c1b380c9060a0aec2fb87db0245029e03a80c30162029c2da85c5864a085a2dac03d12860984221830912c5029e10b8325014d15ee024856287ff0bec1ff82f6881703fc1ab412d800e0cc430d89f5036e026413a840a814f0b64053842f025910ee21d815488db29640f043ff85ea2cf41ff8b38886b09e458e8490843b2a6c1938b3d043a2ce220cc04d076211144f642f1809a0bc2174c1f10a0a15f20b0c23b032d018623683dc807b05840308955007a0ba421a816100c22364057890685d30dac01e844504c2058403084330b2616dc2bd403d82c2018401e895082c31064057845105d201844d58929158a0ba4030803d134a22c4026816109ee25fa20cc2e90832018447a4585833208a42cb44d7818203e426b42e980c2079c20c803d08a203a42e4844513460ba44788177015e149c492854f158a27bc2da88ac883311441b584190b5614141ab82eb01d915fe1148b0c89f713ec1cc451f81a6078220cc061007a268c2aa82e980c200f43e6897b05b31064053414986b62b0a05dc147029202ea135c2c308f501861ad826b00c20b0c15385850b0e28242198b0f05d20b62030c26b00c225b41a2c0e908a21dd4282426b84d60b0c030803d0822259a135c061007a2712052c9db08f501861358435014a09ac01e8061058617541a2885080c30294135803d12ca21bc18380450336079c08e815900c2147c2a8422389260f72052c26b007a0d6c20080a505860a9c2c4858516c628241a9835f06d203a43db896b112625a430d81c5044502961ad803d000e25940f3841108a20afc162852f158a20a405f88c101c60292242c57f128909ae01e85c504d6242c22282ff04fe2432135c0af0b8a00f413582c30b86121446e426b8b8a00f41ad826b12c917162e285d5007a171c49945c58b8a1756161841186b603a420845c5815e00f42e285c7888a03b22e2c8ff07ae0d6c5a545c3888a0bfc13f45b595da186a2d8c50b0ada) (ReplayFast.packedGroup 6 0x8a403f427b8b56167400385d284cb007c59d416d82ce05b4009818a84bb004c01082d2827709ec06e813a845f004406b42218a1216bc1da41078762041a10dc1690411032e06585a8840317844e789d506d207cc53d8a9c837706ec10041fb840e00740b541f9811e00220abc175159a055a0e8cb5d06a901860da8060835b06b404f41b9803e0f2a0d8c36d0c9a033a0d6c3c507c20bda0c7c32d09b5056e1638a4e825304a408a414383e215f42d5858707d5040e00881fa8187030c1de82cc82030e8410d40d382ea0a640f08229032e06540d281991526056a061c2cd07720c72018c031090e040c06180310986034c46080490201034e26180d3042a271a081c03100e2030c261898e818700c415680c30062034c1b5810307a601d444a4103842a040c4b740c380620ab4018836b00e2040c4a340bf836605a2030c1ad054100c605f81430062018401080c3030b06cc51c81690442083413e81d6827b0f6c25c403180c2008428080a7018603c403081f9071208a401880210c42197420988cc8063008419781b1030a06e4004818f027a074458d8031021507e603081f9045e008406181b3147205a426e81d6845f03c42bb822f00920ecc30c89c8845f231419388c683f301840fc821d804214020fcc0610042197403083f301e215da030c45500c103560d282d880c3018406a80490c3208744c940d580c2035445089930b420d6c22d40d580c207e44e380d50452065c0ca81a503322b3c33640d583e213ec318406181aa0ecc10e899500c208a407884d9097e12e41f183c3083a0cb42604061876601844ca421d80920ba206ac0d50452087430d88a10aaa224a10ec98f03e206540cc85f712c9035606a80a7043a08bc45081f105ce078441d85671592273c54a87f4845f03c406180a700360cbc00481b7032e09540c9823b14920c8a10ec98f043a230206ac0d5045208c430d88c681ab03544ca88c7043b07c400d80ef8bea078206ac0ef1142035446140ef81de26441ad840081df07c4077822e82870974132825d043a02fc4dd836d03ea14440a1425d843a02fc12e804d0722186427c898b139e0e644b04391938207e44c3425d930a07e44dd421d843a2d8c1d9859f04ba0e4420c81ab13850e4605f821d076626f412e81ab8366147c26c8461068606ac516425d843a01245b185ad017e09741d88b0e84bb0ba44c2421d843a02fc12e82658afe0e2212ec215116d087610e80bf0be1087605f825d04ca013410e85a107130ec4026838f13d60e4450d42658aaa261212ec0bf136e261c02681f10a0608a40cb81a50c91087644f81771605083e54a8a21014102fe107821d04ba099405884d700420e241ca835b03ea0db405f845b06a62d3c2a982290b4a06542f08199087612021cac0b10efe061a1c4c0b10f06061a12ec5b5043a083c03a80c30c82224210ec20f04ba0874132c0210cb9087603a821d09ad0976107821504ba158c024889084bb083c10a80f104ba0124022883903662cdc18f81c5032e28b42308b1d0871097610784f5143627dc4f781b3032e064c114819903c20fe40aa4215803206c458c825d0c8d083e132838908da083c10a856300922232107c0c3041e029c10a8563009201143b888a3114e20d41b681f5045e22a42cc8ac90fde058c164817b0e220e54389446d871209944c5836d03ea144444f861b065608a417d83a50c790e2613280a703f20e240fc80b108da0ba4024889888db07e40f880a708da0ba41b18049033210d4465446d83e211b402282e888db006c54d800906c601a40cc8875086b05dc55c438985d2012402288bd0ce22582132c26509be0e22132c265128607c413282e9009210d40328890886b03c44b18231045e15a41af81a5032e095421a823e84cb099423684df864a12de26c82f7039f2d4c2328349039d11b6236826500ca16d444f406189b2012450d89ef06ce07841d281eb00c212da236c0a703e2137c174804911720e640bb8559157227bc23644df85d20114338426584ca0e26078832505f60bdc1f08389078a0d2426f8b4084cb09944c683b3113e19ce0db832b0326118c17b81d51545099605381f105d2094c024804504ca19c60f8867303c208a40ca81970332069455c8acf02ea19c2339c1f10ace0a644e783990ce321ac31188268cdb25a40fc89448a3f136409842578032095a244c36b020703a419b410186b61222038c36b03e20404038810301fe147a080c1f106d6286c2d481010a05198e57e82a48cbb2d8c206464d8a661cda318c503009a25a214cc1750ace15944e789f702b60a6454541f983f2156c2b58a870c622aa2324c04d13cd191e0c281b103722c82173c0450a0502c600d80b085c70b8c1ad829705ce000228ec5930a3917c62f8895e8b63040c1ab456f86d20f4a29ac36903e616c419b41018a6a040406740d386d607d430c8071020603fc0698aa880e30dac038835685cf0d6c17342338ade08ca173c2eb05ce2c5a0dcc203037205b22ebc3af1626175a321c5890b5a0faa2a2c545026915de0d882550aed1906529818504f229c231ec1f50e7915de2bb8a5304e208fa31bc291047d0e2617a83890789158e1ad856282871f640a188b683f307e428242e386b616b42c485c9161e0b8c154445586b61152079c3b115bd02f607980bc8c57)))) (q (q (q (ReplayFast.packedGroup 6 0x54c0a6874502b60c4404b81a50c5204520adc01102b61e4a115c6a90ed507a6008800500721d6414d814d029e0a543c4878d03d2079c1158787162a045a115c14f085e109c08e830f0d4100e6008808d0f22013c3c6821104121e3c00286a70ed6035c0088053009200e43c3421182a6053c115420b8016084406d40f782a60534049800308e1023600882db053605340a78295085e109c04683a5075e01fc3cc823d0f0e1e240f4830d03ce1a8407b86e2811b0b6c105808d0531082e00880270f320ebc117820b0516014c27f428b845e0044003803905161e1a14cc4ff045f00442228794845701bc108c06908e1082600887590f1a002c04d874483031a9c3c8411386220c72046c0110ed6012c3c8402980861632013c153029a009c007863a804f044c013842f053e06dc26c8a2d08c1009e0468153029a2c6c008842d083e0e04013855b0ad600a40c081f103ea1f1a0c0c5a103c100a60a9814d163600443cb878b04a2054c0a68b1b0421009e0a9814d163608ac2c98209045e0ac4108829b02a6053414f81510a76009c01481810cb108be108836f03e21f1a108c0110f2e07cc3c542098b26054c0a68b1b05360a4400882110412054c0a886350cc2009c158420980221b82046c22b02a6053458d801105360a4410480110f1e1f040f88299011908ae0088745029a054c58d874b05360a4410481f102261d3c0db8197012e08a4188873b00221d141af836f14521d52105c153029a18ea0c4c51509e900b60ba802d02bd060e1ad8b4e822b27640ae40db82a6053c005806e81af0d6c509409b885a10bc15582d10c890236216829b085e0a7c16b81890c65022e2e5856680ab0c5404e403f83ce0fda01cc14d029e045a01bc35f0b51004601b82ab085a107c0a68151007202bc0458039015e05340a78115047a05340a78039015e00fc08b83a5022a08a40088017000600dc155841f085e109c14f83c1053228b402a808d08c60bdc0c68471061d02360a9814f052a0a7c276845d00de297202ac42f006e2d0418882af0b2227bc0a681510a32285a01cc037055610b420f814d02a200e402a808b86f21c5a02ac037007e000c00e8017002208ac155842f053e28b402a829f085e28b41558299085a0b3c0a9814f052a130426c846106220694157858b0b1e16544fb8a2b0a16035c03782f903462d5c0ca84b3011a022c04d87490ea213c43a5409b81362d8c3ad40d7829e10bc213829f061e13b423a818d00fd0156115841f085e0ccc5a9403f885e10b401b82ab059e00e414d8153029a0a7c0a880d7040e060c01f82990012054c0a8803f00aa013c0064039807a00de14d829f01b608bc105803706ee060c0038005085a054c0a880391691082e117820b01b50c8e57c81de8417029c191829b0522082c2168295084e0d743e987bf03d20e640f98326864710bc14f87d10f5e28b41ec85c9088a1f341928a24845f036c05387ca81b705340a7815106aa0c8c06d80d7045e0d7c00b877707120cbc08b43898e9e1e8402487dd060a1f2a191c35503d60de410387c106461ecc0f3838906b61f2a191c14d029e005c00887770e9e0e44029804906450de6216841f05360534148815106f2082c00e80d88723286c28289ef0ab6077454a81e712b90d560a68151003e035c06c835f03d600241c8839506a90e660f387ae872b07ac11481e1140e15ac2b285ab13ee0d4c1ca800b06b61ebc3a686030f9d0e561d2842f084e0c3c17c835b0f3e0ec43e64391829a053c08a8a4d022d0e260a6815101ae03640f5835f14890d5603f832f874a014c2d4422b883e08aa193c14f02a21c9432d80b50d3502360a9814f0eae1e04317808c806f00840a68151006e0ddc06c4299864e0a643e5432785321f3c163874c8647045c3d0431d857e293a089c153029a0cc408941f782a6053c0fb407d82a60534290807c83b7107c0a6814f084e045c08a823d0781059614d829f02c901a60538068829701242f5406983320bf40a6814f052a0a7c034814b00fe045c0c681db0022002400581a283b708a40a9814d03b6000c005809116ae0b345ab829b052a0a7c148876f0f361e243ae812b023a17b20edc1db00110b360a98151151e13d415f89f714c200fa0a5c20d05ea085a034c20d0332052c02982f500d20c7417e85eb0536054c0a68295053e0a443ae805f0ede2c6c0498017012e1eac06a878880d308340a582f500a6066417e806900120b34010801f06461d2c0a187448647002400f8021064627945318a8b0f850c8e3d581430f1100ae0a9814d02a22a3c27a89f7151605543b8878b005200ac095860e859b0b34029819906462b9421b87b28647014c0cc831d8bd61d22166c00900a60e94166874f0e9600743a282d986d616a2166c053059a0efc5478053058a1f7c27387e0859b014c16c81b305990b6621b87c0859b0a541488197096a1192106c42f084e0c320a5c07f031a066417e82fb06220b9c034814b064a0b320a5c2fd029a053c08b800905f60c9403f829b085e0a7c1488a2d03160b6400e846102ce052c18e841504190c7614a863685cf0a5414f81a285b30a7c14d8181085e10b4168814d029e0a6417382d9147e1b54347871901ee1e6a173c7bb0cbe1f0a16cc17b02f21eaa166c751155e1d3a14cc6130ea20b143ee427d874a) (ReplayFast.packedGroup 6 0x52c539838f03d607cc1af8a2913590536053803d133e001c01c89a30296077c2b5808f15aa22ba0a5c1e712a504361f2810c811b0c940464147803607e206ac04d01a901661dd8058823b09bc08e40ff866203fa0a2c015057504ce12b8132827f07d44c0413b800e00ae51c81b3166605a4210802b032d04d6203840908c904961a18464823b0ff409a411b846615ca088c40504ea044409f4099801e026208ac20303fa0092083c2c304fe14742194105836e064c00c809481ff006c15c40f99282251c161894281ef2a6451b8a7881cf0b0c0c140db82ee1492046c2b7011a0bda06ac147028a041a066c03d001101a6196806880bb111c18a805c819713e429980cc80e70b0c03940c785862a72062c1f50361030e26c81ce81732bbc2ec8a50816b164c2c38663055d02ce1df811a81470b0c16a81a081370b240bd84530705024e14084e2805709c40154091871a0862046c3e7068e009a00cc34b003101fe27581c080fb14a452883bf097501e62fd89fa80e710ac157406d8b82275428382e1055d01a6190802680cf056451982a680c304ec09f405f82fa05fc012405d875e274a02dc04b062a01f202cc31f076e009a008c01100c1015e008833e80a700440dc40518022030a027c011030d010600883fe80770044116403980220f2a015c011163d009e0088430804b0044150401980ce02b2008c019014e004200cc14d029e006408b8053074a112400840198032004401582fd01ad006602b80530032047c5ab40198032014c02b802b002201a4027820b08e2144c073401980a6015c015801100d201140248019041611c4012874305f6026c5ac40258022015c00c802b00d200ea00cc0570d522d5a008c04100ae00943cf814d029e00641d28117000e01fc01c8011085a107c0a980270ec6010c3b986a701222c6c3e5837b031a1efc1b5805106c5009e012879f029a053c00c83a5022e001403f822902a601b40cc87af0732165a012c019074a05340a78295084e012407f80f90ee600943458027099a1f54251868880af0834015404180320e9403f82290a0a15ac1cc81de80770cac07b40198032109c217802b009e0c3a00cc42f084e00ac1868763003200ec0a7814d0d06054432a842d084e0d741fd403b82a2054c00c842d029e109c1ae803b0c2a187405a863e807700e401d8773003201fc1148079143627bc065403b803201fc1148039002210b420f814d02a21a9c3e5837b06d619ac38280c5140d006601582f502a6053401d87730cae1844311809301ee069400c81990cc900ee3e880530a0a00ec3cf83bf0e821f5201dc03900a61ebc020812b06ce08a40ca819913c610b40a6842702a20d7405980b90ca500ae01c803b0056015c2f9879f00b61dcc17c82f7074a0c4402c405b8056015c01c86a705ee0be419e87ca80af016c1738056808300e450d853f0081015e015805b0ec6015c015803b0072009c577877302561e7a02dc02b007600e414d8153029a053c0a881f700e6016c005802703b62d7c1cc874d0ee61e7c072812b0c95016e0a9814f00dd00ae01580d505f101662e38366805700ec015805900ba1d6c3d280270eda084406d87a90146012c00180e7088a084a02cc02b00b2016c18087a500bb029c0ed405980a6011c04687a480af015c02c405b807200042d6842d029a109c0a8835d06b60d4c33380c70df900ae01d802b008a27ac29e802700ba0c0402d405d808a00e43bd811d008304ac082827d0081016e02284f50a36016c3b7877b13c21e0202dc039029a053c095811d0cf5015e0a9814d029e016c33d80570c49016e0a9814d029e017402d8616805700ec0138125007200ac3b3875707620d9a015c03b004e0494108802b00be28c43bf405f8422000c0a9814f00e6036c01c801105360a7c1488367074a01fc02f818d0316086a015c153029e01cc06d8199004e00e40a681510056012409584f513ee04540a587b70e920bfc0728650805700443bd876f0f021d0c02682ff00550496114807f083e109c07883c2822b1d4c3de8a8b0f8901660a9814d029e1b6433780590c3d044e1628a4e808304ac553403b808200ec04680d580a60e94224408d829a053c053811680bf054c0a78073041601bc0c6800302c900ee020803900761f3402f87bf011a0354114850281ab107c21383c100fd02360a6814f00a6011c08b81f70ec5017e0d9805e80fb111c2d3405f80761f340a9814d16361dcc02587d5088e010420f842700be089c0f581db078201fc1d7822904f62b1a02fc153029a2c6c3b9803b0f9a1f5420f842f0666107c21383af078201f201dc2f9074a0bdc1928039062200ea020c291052a08fc20f842700fe0f1c0cb80530366069417b83110d52017c01c877100821e7202fc0d5007100ee58887ca8073004401d875900721e341838794807700ec01c82fd0022054c0a780730f1206642f5403b80720bf4008842d083e054c0a6814f085e014c01d804f00de07dc09282090f0e1e3c024804d03021daa01dc05300720bf40088759008e0be43c84039802202343c880390eb200ec021822a8077004401c875900761dac3c6811300be1d1416680110f11044e0088789002200e43ac819b0f2900ee0a9814d1636004404687910d4e1e3c0f4815302a204540078639022600ea08ac0110f16)) (q (ReplayFast.packedGroup 6 0x2161648175049602840658b4f147a160c1b081bf0b66021422040e586ee007c1328b490746123a070c925126e24640f988050a2e24ca06cc26305862464153801307e1026e04d893481af18ac21a40cb8142288457340a3814e2b02034c0691216028c4008907000a032c421800b056a2b5c46781431209032e034890b019624243398883121a241c1618029121d028e48680691216032c484890f120e035c18380a3073609fc1b483110886244425b891281af241c034890b0196242448682c3121e210c05a855b0866110c18f8913038a28b406b8463032e12c4230831101ea071c1cd40d7834a06cc573890480d3243c48689070196170c4844027802a009c03482cb0571032e065890f120e0bfc22280d71106012c48684330352161c18885bb1002005430040d7921e241c058890b05fe111434b80fe819700bc48540bd83ce13ba046c0f712f5021627481e516d5018603080d880ab012c02a405386ee0382028cb0505f501061e68220806f15b4554402f80a60c9410b8037005e0c9417d81ad083a100c5a0403782a20c94058804105f60bdc1d283bd0772014401b830f068e0adc1af83570b5a28242b6808d02d2021444e408d810a216a01bc051064a0bec1dc82f7061e0c9417d82f700a220fc058887b00860e941a38037056d01460a8832500a20e4c18f802f05f60ef417b80b11682023408c8371056e0e7c18f8b4109c20bdc12c81c5166211f410f80248127089423e408583e207841148084811b00bc192809306920232049c02f064a118c22f81a3012502365a0809309c6118c1478aa2810b06540cb81b5028204a2017c3250072007c17b82fd0a5202c400a8021018602141af82b7057e00bc1b6821710f623cc46888e70092141427988d8805f023401788090ff21044411402f81ca02f401788a70196232c1eb88b2817b247c0e0893d07ae24aa017c411009226b44c08179005d023644088d50ffe240c47b804906090216192803905ee0bec1db83bb003e06e401380c302020e9429480b1081e023400a813f010a22040d888d4810b0bf4294808510121fe402480d71045021607280851116032c05e865281970d6c45940bd86a2168c2d6852b017a0002042c0e5019607041a886530cd216b4042800083830d6c495413f864a085c09f832500720bec1d2852906ae16b400f88d116c62a2209fc47f064a00e417d83bb003e0bdc0dc83a500422d0426785c506ae16942f0813f090506e62148349068e2d4c1be82b6836301242d4408d864a0e4c00f82fb05ee0eec04680c306f9068e192840305f506361b485b681ef0ebc4c1406786b6019a052c3150096293a03fc86700fe1fac0c681e710a901fe1ad807f10da023c42a81e701ee029442f81770aaa07cc395884110ee0afc14440a5814a03de42a807f10da00542ff40a590aa0d6c03f886d002a07ac0b5816f0a4e03242a8407f811e039c052885f06c20da41ad808f10aa05dc161876904c60a9c51e85830492273c2d98ad302be110421f81e304d201fc2868494814b023c42a80a510820b0c07b836910ee07ec0b7835b03ce1caa07bc0e7011d029616180a506d6049c0d180f6831b063442a41a385fa0e9417282f910e10636047818786b611ca08fc35f0e35044e1b48336819f04ac1b580ce811f001404789c5030e2324025818d10e6044c417800b056a2b5c48082e9132d044e4d581871192047c4df808f138a012c18a811283430014564411f831a21cc04789c5030e2324025896d000a2b2441785050aa2156c027811e831b023c4e289ab0602061c464804b01ad062e1a782ec830f061c12b8996830f023c4e2896d000a061c417862310e6011c0c5856b03ce1b6c4f1418b811e271400286230c1621ca0c3c187137e006c4b681751356149c2a9840c830f061c4d582c5011e113c4e241898aa2156c14e408f811e190c4d5408f92da154c047819903ce0562047c96d032a08a404741878a16154c4b68257023f0a744cb409784be072a00cc11f169a0cac30d81b7160a064c00c809680bf017c5594165832609540ea8579063e068a0a5c1f304a1032e095804901ca032a017c189005d0016002814a829b24a405788f4800b04ec053814d128200140b280a7007a25e4003803912f605fe0258560829b029c01e814d129e00140b2855509ee01240bf40c5825603120a6c007007200140b280a7029a012c27b81818a0e11144aa414d800a0594053814d02ee155429388f10aa202bc2828049124903ce22280f282d3010c50d408f83ce275a002c08f014e00f40028257028e25e2047c08f02d206040a5416982d2029c01e8445134106060ad81808307152c2934181814e00f4047894e82ff029c01e88ef015e248a0bec44506061bfa0b4c08f014e00f4339899c82cb029c0b2817d1159059605381690276059444e417d807a029c0a888aa82d300f405388ab000e05a401c88ac82d3029c22288b082cb00f405388ab000e098443d80af057a22120a6c0070299056e29685c882a7111415e4151800e00e2087c1f3021d053e0e880c0827f07c409f414d807225420a5c0a7000a00f44cf8147115e04ec4be80070072268c025814d124e02bc47981f1029629ca0a6c0a7000a00f44cf8147115e04ec4be80070072268c025814d0462053c4d7413d8bbe136409e8120829f) (ReplayFast.packedGroup 6 0x16ac06a405b83ba077c0f7805a81872b5406140d5961e0d4c15482a707da0f3c1c383390441030e2a881e706ea056205ec3150096027c00080a5037a167c151818a80e3001403840b389b2049425840a98a1615b40a540a383ce181204dc12b0a8d004600881610049025e4ce886315922082043c015057901c60438039027e01c402684f9012e141c222809b1191025e0268a1b0a7e0354282855b0aa200042d683b1017a232c3c2817714062b4c1d3815503da07bc0df81e503b2130c2dc857302120d942a24071918205dc2f188c500e221fc27b8097048214b405185d10b92230c26c80e3091a15342498155089610f2051c1eb03fe08141b1819f0049026e0bb80e2810f021c01c813f013602a4564804d014502a602684f71171026e45b88c3118205dc56487f5031214b42c383a90ba222b416480a9167d021e01c809b012e021c4318aeb10cd021e04388ad02fa22c2043c08702fa13dc4d5408795e615444d2808702ee268a058c3b1143600045478a090b3e0afc1ab82ed06220d7c15b409b8072025c50d8a0909ea14ac282856b06b6079c0a74097809a01242ed400f801e006201cc3090071015e2f980b300d62bba01cc039012e241c05880970072241c01c8097005e242404d80a7056a20041628535016a24442be81eb00ad02c60a188ce8137019401c809b0162241c0a188cf002e04b2044c36b03e20cdc2be85390a16164c04440b180ca00e404d88431106010c05885350a0a000407589108163019401c809b005e242200cc019002e041204dc065012f00e403a89270103079c04d407d86b6079c22c406594a22bbc04b807c808b010c2b14039820201140328039016203f403888d9014e188c00c40398202011400b8065007202040618105865604145a6411b858a0912061c623014e046a01cc101002e0194080803909310116061807100ca04a40a0883d11b21fec02280fa8283040400b81290186003406641298202003c09640fd929e00c446d40c38202030c03280b1109e03f44b04101820204a40a0405794520f741cb805905f20c2c02b415b902a0ad4470412980e201940408129111e226444a8879014e0b0c15a80b50fda173c2be817903d6088c220412980e20194024850516c60cdc1af815b0252255a0adc0a70252238c15a80fb102d050603281410202000428280810afa0cdc0f5835f1452255c287896e820301940af806502b6054402485050ab600c40538065020200bc46d896112ba0ad418f81c509b228b44078ae908c1056e032815b02bf00bc4a7415b80ca05042b14151805e22420a0c045009220ca08dc0c312ad046616280b481f70b1421b80db95fa293a032c0fb097a01940408075023222cc45781e701d2046c06d4119958a046209fcac508a104be18f84c081f704bc09f4081810203ea09fc1e700ea219404dc17701350206089836903e602042b681e10b5616c206bc1e701ad030e5a6832b018504be0228560825309342be411989e604044d680490231046e136833682330004075c33704da15f2032c02f00c9028e27b850503121fda030c01506e603ac030406580ca04640518129023605dc27984850a5a161c45d87f30ba22cfc16480a9075104a600282b502361214018887c8233028c08d811909ed046e2da88b88233011402488388203012407d40fd808a03ee28280808147267c24288aa80b7090c08d402d82de07ac01f400b8016008401680a301f624b40278923079223441b5825700b6221207dc0a3005a002c010821d12460f24468836b042a03ea07bc36b00b500b6005802d01ee24ac0108929088a10cc2c9818d04ae221207dc1bd110903de005802101ee24fc2e1893c81ef0da407b83690866164c2d5818d06ae03ec12b888681f70b0c13f82dd15fd03de2228257037a2222048c23700bd00b6048802d124503d61808ad0805b00b401040a186b60282073c3010425037656a84328123013c005c0dd120a039c48a80210016024448b400b922a008448e84450015039e06e891a81c7273c4ea84d902be05740f581a51452160423240e184520a1202ec04b00b903760108069014624a4222815b124d035e0cd89e281a305e42ab40bd86d216a2051c2e3004101b6161806d04fd002e2df89e901a216ec42288030016028a04fc29704ee284c1758b168123170c48e402d87a224c2010c90b124a035c010892f005a027c0f5820711a60dac048409f9216249406b8021125e00b4499809f0026007440288d309a224d204fc90b124a035c4998021125e00b4053816b02de027c1af836b11a602f406e409f81ce24ba010c02d013e008449a81b30886075c26c893881af24dc49280d701c102f6071835b01790386497836901ce24ca06cc1eb0bfd027e4858183005a05bc04f817b1265035e027802c813f03ec402409b87de149a042c1570a9e06944f78322805b24640168085124a242c04d892f03ce0d6c06c893281372494053801503ce0d6c30485ff081a234c0f5853101fa0992048c1e706b62912042c90b126e24640f980d7126500b6492890b123220140ba80e108fe24cc0b182c9010a0fdc1078a95086a155c565802d03ca156c04885870bd20a942af844d025d0216402892512660b240ba847f014e1e8c0f581f103de07b446980e5125e0b4c042809b06be0d3c38c8a29013d))) (q (q (ReplayFast.packedGroup 6 0x2c4141404f80ba239201bc00300ae06cc006800700be00ac00e8013032e016411482c5014a25a446e836f01162aa2006c00300ae001c02f802b026606cc59b801d002609740cb8061047e00dc00688e511be041c22188e0801b06cc030802b00262ccc59b81330276013c02182ad1026214c23781c5001a0d6408a802507d2059c24e8092809f0004037859504d6204a01bc19704520aac1bf803711be238c3fd83690586020c0274037855600dc4b788170ebe01bc16180838df6020c3904061851a0a3c13c816c800f015c02f800312b201744a8800712a500de01b8112800f25640158007003a004c46c880d06d60ecc1638061120e049c02183a5016a213202fcb2f00be000c02b800b017e2d8c2ca81ab013502fe024818112a1026e05e8965018e25a202fc00300ae2cbc015801d0366017c0d5816500d2289402483110136236407d87fa813700c404d8956816304144b5844312cd016640c881101ee1fea01dc05905f20bec194803a8147179411480b0813b22d422188b080cf079c03340918146065a037c43703920b62027c2c5086e2bf404e400985be293a001c09100ae013c00488910006256c05f89628007015c0278009018a24240158003000e253c448813303662ccc1ad8197008a213c18f81c5001a02ac1d2810d092e01ba062c89112c600ac00e83b311b502fe1d7844700962b544e985fd062206cc09880e1032d02d6099800d16650246009802a80af079c02b406b80921392006c00d05f1015e0d98b3303322be42cb400d80d6045a004c13b017e013c004895b0366294404889088013015c48480fd003a002402f80b5001902fe02780bf00ae01d4455813f124502fe05f88ab02fe267205fc4a103ce0d143eb87db116e0d6c2ba80d508a1017e0d9805f032d02d600e81c50366042a058c3690ae102be24e8024812311544a7408786b6250203fc0b50e81019650b81ff023d015e02b806480fb0ad440c4071858a02d42194061858e173201ac033113900b6171803500b601844da844705b600b41d4882280c300d40f980d3006a0b6c016803300b6209422380dd0fe1014e4fa80ff06b62d9201fc04b0bdd00d6171804f0066009e44e804b15d625fa00ac02d002a009c4a880a70a9221441ad89670baa0242013c015081600b4013802100a601844d389a3002a05dc2aa803f11e207ac14480af006a0992030c02d029a014e030802d85c6021c03e805300fe02c4062812512a602fc4d78071075e00b2062c953033a23cc0f381f103ba15b426389aa8163021c02980b100fe068428380bf808e219203fc08700fe014a058c447029501fe00a80050a9201fc22285c9016214b40a040b195d601fe00a80050a9201fc0238507088e13dc4ac408780a601f402d8005002a15244268aef047a06644aa84450606115c26a8ad080fb009c00540538066014c222804f017e252400a840a80a7001400a804f0a92014c27e85dd128200542a4885b008e035a029c015000a152403f80e712fd009e013807d010e014c0588005004e259c00a854910a202441ad85d48163009c03e808712a2014e05880150066014c20640b180b6025e09689a8812300cc4494087804e021c00a843306b60322043c00500460aac2198341012d01f60138061809e25144bd8015000a152442e899103360c1c03e405380b62d8c133402780660b8c0138125010d00b62ae80de804f00b4078801500c2024409e8229028a00542ef80270992105408880a7002a00c4058805303d603ba058c3b1009a181c470409180c200540a7405f8476017a030c0b1014e018402d802d028a03c400a80310bbe009c09e842309921054088809101b2014a048c4c1012223aa058c061005a016c44e83b1028a03c400a85df004e001409e84c904521054088836711ce037c029831112fe07ac2de80f281230c4422282ef06be150a030c02d01e2005409e827300bf06cc048402d80be00b426980a7009a00542a48855060202c202fc05f005a0ec402d80a7002a15240a386be80bf031401680f1020606ec02f8293014e018424f8015099611ac0c78027036608dc0c881a704b60f7c23e402d802a00b40a7c15312a900b600a805b005a0af405fc44512fd00b600a8a39005a02fa062c015018a00c426988e100b6061447540c5802a0af41d88445116223d406289b0829b268c2f18950829726d44d785e312b1051e550860c81cf011c0734141909a011c4a8412d88862692095c8a100b6224a094c8dd00b623a2092c445088e26ca082c445088e25d2047c445011d04062bd843280bf00940d7805e815b1114223899a80c3106c0304053803e014a04ac0a70299018e00282b48067051c19880ff036e006c231809503260d340198063015903ae0268560810b05d40f380850a4d030e0d280c281c7079c0c340c394a2002a05dc23d0015016e02d80b9836e186c0c980a3845206643274071814623ca020c313062e0e2c020405b817600e4038800b00b60b8c05c88ae80b702ec01c807109421de43be805b115902ee01c8071001602ec0bf80b9134502ee05d803900e2030c00540bb807201c400581e715de06640ac854d0aa2153c4e7852f13de02ec0a581e715de06640ac85510b5608f4250805b161e1f941d2812080b7079c1ad80d50aa215ac293815902e605c402d40d58b0e) (ReplayFast.packedGroup 6 0x263a00ac015130900d600085c8803f000400f40318002037200ec89d003a22841e888a480470004076401f81da001a00ec01311390066000843280270d6c00081cc8023000407a400f80020eb2006c0010a0d002601a89788003000c0068009004600640098011001e00241848001005e25e2000c00f0026227448a8049002600440078009000214142b783370ad626041af84d9160e28a40f581e1045211da009c009001a008c00c80548023000c008835b001a003c004802f0006091c02d4011801e00dc4bf400f801a0214004800d0046006400340098022003c0018061002600240058a51036e05fc02f4009802601340018011088a00340308063003a017c0198989058a002421b401d8022018c018805d07620134222800d001e008c05e85a913120d7c016828709b2122c1cf801e8027000c008897b0022000c030800d01c6263a008c011001f000c007800d0162004c0d281e702ad004e05880910325003e056899508862642006c0030072003401d8039002600343f487e7001e001c0f384510a0a014404b400d888e004c221800f000e00e400e8267001a1f8c0f38561009203a4228835b0b5a16242978b0f06a60a9c15480c1075612b41b082c10246165a006c0130072003400a80448027000c01c8013005e016c339847900b2010c00380670092012c0ce848911da110c47540678ce601a2025c92108862472021c003002619cc021885f009601a2021c0390026000c339847908862184021806880b72634221898880b300e440e8443103d004e02c800f000e119c01c800f013a016c2218067000e23d42b080430092004c04a82b480d315840034067801e016c2218007010220ba02dc00f0072001c02c8081135d0166007805580ea001a028c5ab0a5e2c3c1ad84a701a9003e0078039017202c201dc44500b2266a007c0390032003c30d81b70656095401d823f02720142022c045088e11144184045807220b4221882a8073000c02280390ce60c240038075113a04fc48a4045808a004602d8007036e186c1148033095e0164008895b12d201544b2404580d2000c030801500ce002c02280eb1321011622281e700d60114450406795de29440cc81b700be01bc2228985131e018c161806680df05fc4c840698006206c222881c80c725fc222897a80c32524222894480bf229422288a080bb23a422288ea8057016402d800705b606dc528802a80b3016402e805b088a001c019895e80bb016402d8007088a0b6c25781b70c362944114800b0762283c008897280b3111422381050102272a02bc033000d01561008a4a8097010c33988a4808b186c2c284ae80830d6c04f895a807b19cc003403b8656026201bc4431305007e00f8377169100ae1d6800a80530ebc4b8400f801e0e72010c5c90a0e0c6c0238020803b049404b401390d2110c4334011896202cc2bc400d801a111422389c2801b26e422189bc8007095c0014007800e225c0018007111a003401c812b07a2223a006c007113600340088893111e225c02c88948023001c171888e801b001c44d81511126223c1ad85d7112d001e0038003001a250c0178945009625040438947094a0054405400d800e0044006803912b6012c01c895b15d6257a006c9630026256c4a7814311b60d6c4af895d08860034080884f00c6203a009c04b075e00042d68b0f129d00460178011002625944a8801510220d6c18280cb0092030a009c04b005e005400085890a0e1114047895501422052008c011005e25440538015102200ac4b480b112ca03440f581f101ca2372008c02f01620372006c4430385001e0018007001a2504025831503522522006c00d000e000c4a28947128200444a580870631004615580f9128213644a48029109600ec097849b06220d7c0438a74801b001c001894d001a0c5402583af088e0bcc2cd8a09161e2502006c003000e25141558941129203e403f4007800e0034008804b062a004c50c80bd12ad004e16d83b1001629440d280b712ae06a44b94011800e003416d804f062a0152006c0bd05b600da003c003000e00e4006896912a225940f98201018e159c2d28591014627f2006c0390f6a1ee44a8800d09b200e425081c5048201040088129093a07fc2464007800e004c4b5896906d207cc05485ad0bce0d5c24184a9095627c2009c0890a6a238c4bb8957014e007415a881712ae004c038401d8a6a255c0228856800f001c4a88965058602c40a4400d92ca214402180010b121312003c03d0556000c044805d038a0c7c02b804900d2017c030801d000e00341618023023205e40b182d30156156c0ae807b0c5901862198253067607ac1af8491091e2c74057405f846a2c8a02ec05700862134429885910aa0166221810680af00042838589003a001c54c82c301b5015650b835f145207ac56a857c809f0e941d880bb024101060f8857d06d6164c29b85ab056611ec067835300820d5a01bc95900ba2542015c0b1021d00764ac844312a9004e2218972801b056c221807d11c9001e4b6844312e1000e00380570056007443c80130fda015c00680071126000c261800b06d62cbc44d8abd0b4a275453b8894801b001c02b888f0056007443c8003055a2252003c00300ae0034003805f006e0f24015801300b2015402788dc80ab0b141b5805512ca)) (q (ReplayFast.packedGroup 4 0x3411480011022009c428800712ca0124010805115062372000c0030056001c30d822900660034339800f0016000440c83af0c4e00143fd4001800e00cc006802700020c04023852300520042000c00110a50026004801300ae0032009c2c506b60152006c00d0026008c020401380260036011894e80130214001c003005a005401e800d00120aac01680150172093c30d81b70036001411483af11ae0dac31e8043140e252c26781eb0922123409a839706f5001600b8137036e12bc00286bd14920332006c02d002a0034026800a80130024019803100390026004802d002a0f444c44031805a00c400a4005800a2cc2013c0050c45002600489788037260c00d82e30029006e0138983000a006c4c6803f103e0ad447680370b1616444f48a0907d500fe00d811b131900de4c1826b133100be03b8006804f218400c8af3006d006e02b801b003a00bc0bf80148037014c4c14009805e0054004801b004d002600a8009128100f6018801c805b008c01e4009805a0b6c1558009007e013c0464001800201b201fc001007d01560008ac280a30004039404b800201e2024c0011575011600082f0808700042fc403b80020bca01cc00113e100de339801c80430004010401592f600044c784330b0e0d6c0508037002a206a01bc00108d2) (q (ReplayFast.packedGroup 2 0xfd41c28231082e00e40258109084a07c408e40058046000c00380050002241c02b8673049e12bc30d81b7001a25444ac8229046a08e41d7862711b21af438681d3062201940124005803e001400181f3015200cc0db85950bce00341b48a68800b00040118956800300240118003000e00cc30d8673036e) (ReplayFast.packedGroup 1 0x2d004600044a880010006008c3d887ad003216ac2ce80350a8200bc002802b009a0ec4022803b0b722b844ac833507aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17921 : (runProg 6 (evenMask 217) (s17921,get4 s17921 0) p17921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h41 h50 h51 h57 h69 h74 h85 h89 h105 h114 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u122 (R u114 (R u113 Z2550 113) 114) 122)
  have u118 := (R u122 (R u114 (R u113 Z2553 113) 114) 122)
  have u98 := (R u122 (R u114 (R u113 Z2556 113) 114) 122)
  have u82 := (R u122 (R u114 (R u113 Z2557 113) 114) 122)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s17921 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R Z6779 u82 82),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,Z1403,(R u112 Z2429 112),Z3875⟩,⟨⟨Z310,Z7066,Z310,Z310⟩,(R u96 Z1607 96),(R (R Z3023 u51 51) u57 57),Z5067⟩,⟨⟨Z634,(R (R Z7383 u116 116) u118 118),Z634,Z634⟩,Z1931,Z3323,Z5287⟩,⟨⟨(R Z1036 u82 82),(R Z7595 u98 98),(R Z1036 u82 82),(R Z1036 u82 82)⟩,Z2240,Z3632,(R Z6150 u118 118)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6840 u98 98),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1444 96),(R u112 Z2477 112),Z4773⟩,⟨⟨Z378,Z7099,Z378,Z378⟩,(R u96 Z1658 96),Z3105,Z5118⟩,⟨⟨(R u10 Z678 10),Z7422,(R u10 Z678 10),(R u10 Z678 10)⟩,(R u119 Z2009 119),Z3385,Z5545⟩,⟨⟨(R u85 Z1129 85),(R (R Z7736 u98 98) u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u112 Z2286 112),Z3680,Z6314⟩⟩,⟨⟨⟨Z193,(R Z6927 u118 118),Z193,Z193⟩,(R u32 Z1520 32),(R (R Z2652 u50 50) u51 51),Z4904⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R Z7146 u116 116),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,Z1819,Z3158,Z5152⟩,⟨⟨Z775,(R (R Z7491 u82 82) u98 98),Z775,Z775⟩,(R u112 Z2061 112),Z3449,Z5954⟩,⟨⟨(R u32 Z1210 32),(R Z7785 u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2342 u105 105),Z3767,Z6414⟩⟩,⟨⟨⟨(R Z272 u2 2),Z6970,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1573 32),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4996⟩,⟨⟨Z564,(R (R Z7315 u82 82) u118 118),Z564,Z564⟩,Z1875,(R u119 Z3255 119),Z5237⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7537 u82 82),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u41 Z2191 41),Z3536,Z6050⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u112 Z2376 112),Z3852,Z6598⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z6791,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1407 u89 89),(R u112 Z2433 112),Z3882⟩,⟨⟨Z320,(R Z7077 u118 118),Z320,Z320⟩,(R u32 Z1629 32),Z3035,Z5071⟩,⟨⟨(R Z644 u9 9),(R Z7402 u82 82),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1954,Z3327,Z5304⟩,⟨⟨(R Z1040 u116 116),(R Z7600 u118 118),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u48 Z2249 48),Z3641,(R Z6238 u82 82)⟩⟩,⟨⟨⟨Z160,(R Z6857 u116 116),Z160,Z160⟩,Z1466,(R u112 Z2481 112),Z4778⟩,⟨⟨Z392,Z7106,Z392,Z392⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3119,Z5132⟩,⟨⟨(R Z723 u74 74),(R (R Z7448 u98 98) u118 118),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u119 Z2017 119),Z3399,Z5658⟩,⟨⟨(R Z1173 u55 55),(R Z7747 u98 98),(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2305,Z3703,(R Z6330 u118 118)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6940 u116 116),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1530 32),Z2737,Z4916⟩,⟨⟨Z522,(R (R Z7158 u116 116) u118 118),Z522,Z522⟩,Z1834,(R u122 Z3190 122),Z5178⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7496 u82 82) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2070 112),Z3467,(R Z5974 u82 82)⟩,⟨⟨(R u32 Z1221 32),Z7817,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2346 u105 105),Z3774,Z6446⟩⟩,⟨⟨⟨Z292,(R Z7000 u98 98),Z292,Z292⟩,(R u32 Z1577 32),(R Z2865 u55 55),Z5029⟩,⟨⟨Z599,Z7324,Z599,Z599⟩,Z1885,(R u48 (R u32 Z3283 32) 48),Z5258⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z7544 u82 82),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R u41 Z2203 41),Z3559,(R Z6081 u118 118)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u112 Z2388 112),Z3859,Z6627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z6798 u82 82),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1411,(R u48 Z2458 48),Z4741⟩,⟨⟨(R Z347 u69 69),(R Z7086 u82 82),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1646 96),(R (R Z3051 u115 115) u121 121),Z5083⟩,⟨⟨Z660,(R Z7409 u82 82),Z660,Z660⟩,Z1977,Z3337,Z5353⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z7607 u118 118),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R u48 Z2261 48),Z3647,Z6262⟩⟩,⟨⟨⟨Z179,(R Z6877 u118 118),Z179,Z179⟩,(R u25 Z1485 25),(R u112 Z2487 112),Z4821⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R (R Z7132 u98 98) u118 118),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3135,Z5141⟩,⟨⟨Z739,(R Z7456 u118 118),Z739,Z739⟩,(R u119 Z2022 119),Z3420,Z5743⟩,⟨⟨(R u85 Z1186 85),(R (R Z7761 u98 98) u118 118),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u41 Z2313 41),Z3756,(R (R Z6363 u82 82) u98 98)⟩⟩,⟨⟨⟨Z249,(R Z6951 u82 82),Z249,Z249⟩,(R u32 Z1534 32),Z2749,Z4928⟩,⟨⟨Z541,(R Z7297 u98 98),Z541,Z541⟩,(R Z1866 u98 98),(R Z3233 u55 55),Z5186⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7523 u82 82) u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u41 (R (R Z2105 u9 9) u33 33) 41),Z3495,(R Z6006 u116 116)⟩,⟨(R u96 Z1238 96),(R u48 Z2351 48),Z3800,(R (R Z6550 u98 98) u118 118)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7011 u118 118),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1599 96),(R u122 Z2985 122),Z5059⟩,⟨⟨Z618,(R Z7354 u98 98),Z618,Z618⟩,(R Z1896 u33 33),(R u112 (R u96 Z3309 96) 112),Z5263⟩,⟨⟨Z990,(R (R Z7556 u82 82) u116 116),Z990,Z990⟩,Z2223,Z3613,Z6118⟩,⟨(R u25 Z1374 25),(R u48 Z2404 48),Z3863,(R Z6738 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z6805 u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1426 32),(R u112 Z2472 112),Z4757⟩,⟨⟨(R Z352 u69 69),(R Z7093 u82 82),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1652 96),(R Z3078 u58 58),Z5110⟩,⟨⟨(R Z668 u69 69),Z7415,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1998 u55 55),Z3359,Z5377⟩,⟨⟨Z1095,(R Z7622 u116 116),Z1095,Z1095⟩,(R u112 Z2275 112),Z3665,Z6290⟩⟩,⟨⟨⟨Z188,Z6892,Z188,Z188⟩,(R u85 Z1506 85),Z2647,Z4859⟩,⟨⟨(R u10 Z478 10),(R Z7139 u116 116),(R u10 Z478 10),(R u10 Z478 10)⟩,(R (R Z1814 u97 97) u115 115),(R (R Z3153 u117 117) u121 121),Z5145⟩,⟨⟨Z767,Z7467,Z767,Z767⟩,(R u48 Z2041 48),Z3430,Z5757⟩,⟨⟨Z1191,(R Z7771 u118 118),Z1191,Z1191⟩,Z2330,Z3762,(R Z6371 u82 82)⟩⟩,⟨⟨⟨Z262,(R Z6958 u82 82),Z262,Z262⟩,(R u96 Z1549 96),(R u119 Z2821 119),Z4946⟩,⟨⟨Z560,(R (R Z7310 u82 82) u98 98),Z560,Z560⟩,(R (R Z1870 u98 98) u116 116),(R u119 Z3248 119),Z5213⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7530 u82 82) u98 98),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2136,Z3503,Z6038⟩,⟨(R u25 Z1255 25),(R u48 Z2361 48),Z3828,Z6570⟩⟩,⟨⟨⟨Z302,(R Z7054 u82 82),Z302,Z302⟩,(R u96 Z1603 96),(R u122 (R u114 Z2990 114) 122),Z5063⟩,⟨⟨Z627,(R Z7361 u98 98),Z627,Z627⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3319,Z5267⟩,⟨⟨Z999,(R Z7588 u98 98),Z999,Z999⟩,(R Z2236 u105 105),Z3617,Z6137⟩,⟨Z1380,(R u48 Z2408 48),Z3869,Z6746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6780,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1404,(R u112 Z2430 112),Z3878⟩,⟨⟨Z314,(R Z7068 u82 82),Z314,Z314⟩,(R u96 Z1608 96),(R (R Z3025 u51 51) u57 57),Z5068⟩,⟨⟨Z638,(R Z7386 u116 116),Z638,Z638⟩,Z1934,Z3324,Z5293⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z7596 u98 98),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R Z2241 u105 105),Z3633,Z6162⟩⟩,⟨⟨⟨Z141,(R Z6846 u98 98),Z141,Z141⟩,(R u96 Z1446 96),(R u112 Z2478 112),Z4774⟩,⟨⟨Z379,(R Z7101 u116 116),Z379,Z379⟩,Z1723,Z3108,Z5122⟩,⟨⟨Z695,(R Z7444 u98 98),Z695,Z695⟩,Z2014,Z3394,Z5561⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z7742 u98 98) u116 116),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R u112 Z2287 112),Z3697,Z6317⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6932 u82 82),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1521 32),(R u49 Z2686 49),Z4910⟩,⟨⟨Z512,(R Z7147 u118 118),Z512,Z512⟩,Z1821,(R Z3180 u58 58),Z5160⟩,⟨⟨Z777,(R Z7492 u82 82),Z777,Z777⟩,(R u112 Z2064 112),Z3452,Z5958⟩,⟨⟨(R u32 Z1215 32),(R Z7790 u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2343 u105 105),Z3769,(R Z6426 u116 116)⟩⟩,⟨⟨⟨Z285,(R Z6993 u98 98),Z285,Z285⟩,(R u32 Z1574 32),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5007⟩,⟨⟨Z565,(R Z7318 u82 82),Z565,Z565⟩,Z1879,Z3260,Z5238⟩,⟨⟨Z967,(R Z7538 u82 82),Z967,Z967⟩,(R u41 Z2193 41),Z3542,(R Z6062 u98 98)⟩,⟨(R u25 Z1309 25),(R u112 Z2377 112),Z3854,(R Z6611 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6793 u82 82),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1408 u89 89),(R u112 Z2434 112),Z3885⟩,⟨⟨(R Z323 u3 3),Z7080,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u32 Z1642 32),(R (R Z3046 u115 115) u121 121),Z5072⟩,⟨⟨Z651,(R Z7403 u82 82),Z651,Z651⟩,Z1959,Z3328,Z5305⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z7603,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u48 Z2253 48),Z3642,Z6242⟩⟩,⟨⟨⟨Z161,(R Z6858 u118 118),Z161,Z161⟩,(R u25 Z1472 25),(R u112 Z2482 112),Z4779⟩,⟨⟨Z404,(R Z7128 u98 98),Z404,Z404⟩,Z1765,Z3121,Z5133⟩,⟨⟨Z735,(R Z7451 u98 98),Z735,Z735⟩,(R u119 Z2019 119),Z3412,Z5720⟩,⟨⟨(R u85 Z1175 85),(R (R (R Z7754 u98 98) u116 116) u118 118),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u41 Z2307 41),Z3704,(R Z6350 u82 82)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6946 u82 82),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1531 32),Z2738,Z4924⟩,⟨⟨Z531,(R Z7161 u116 116),Z531,Z531⟩,Z1851,(R u122 Z3191 122),Z5183⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7499 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2071 112),Z3488,Z5978⟩,⟨⟨(R u96 Z1229 96),(R (R Z7836 u116 116) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2347 u105 105),Z3793,(R Z6534 u98 98)⟩⟩,⟨⟨⟨Z293,(R Z7003 u116 116),Z293,Z293⟩,(R u32 Z1578 32),(R (R Z2892 u116 116) u118 118),Z5042⟩,⟨⟨Z600,(R Z7327 u118 118),Z600,Z600⟩,Z1891,(R u48 (R u32 Z3284 32) 48),Z5260⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z7545 u82 82),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,(R u41 Z2204 41),Z3560,Z6106⟩,⟨Z1360,(R u112 Z2389 112),Z3860,(R Z6726 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z6800 u82 82) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1412 u89 89),(R u48 Z2461 48),Z4745⟩,⟨⟨(R Z348 u69 69),(R Z7087 u82 82),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1649 96),Z3052,Z5092⟩,⟨⟨Z663,(R Z7410 u82 82),Z663,Z663⟩,Z1984,Z3339,Z5357⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7610,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2269 112),Z3649,(R Z6270 u116 116)⟩⟩,⟨⟨⟨Z180,(R Z6887 u82 82),Z180,Z180⟩,(R Z1490 u21 21),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4839⟩,⟨⟨(R u10 Z471 10),(R Z7135 u98 98),(R u10 Z471 10),(R u10 Z471 10)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3141,Z5142⟩,⟨⟨Z740,(R Z7462 u116 116),Z740,Z740⟩,Z2025,Z3424,Z5744⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R (R Z7762 u98 98) u118 118),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R u41 Z2314 41),Z3758,(R Z6366 u82 82)⟩⟩,⟨⟨⟨Z251,(R (R Z6953 u82 82) u116 116),Z251,Z251⟩,(R u32 Z1535 32),Z2750,Z4930⟩,⟨⟨Z542,Z7299,Z542,Z542⟩,(R (R Z1867 u98 98) u116 116),Z3234,Z5197⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7525 u82 82) u98 98) u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z3496,(R Z6010 u118 118)⟩,⟨(R u96 Z1241 96),(R u48 Z2352 48),Z3810,(R Z6562 u98 98)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7022 u116 116) u118 118),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1600 96),(R u122 (R u114 Z2987 114) 122),Z5060⟩,⟨⟨Z620,(R (R Z7356 u98 98) u116 116),Z620,Z620⟩,(R Z1897 u33 33),(R u112 (R u96 Z3310 96) 112),Z5264⟩,⟨⟨Z991,(R (R Z7559 u82 82) u118 118),Z991,Z991⟩,Z2224,Z3614,(R Z6130 u98 98)⟩,⟨(R u25 Z1375 25),(R u48 Z2405 48),Z3864,Z6739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z6810,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1430 32),(R u112 Z2473 112),Z4758⟩,⟨⟨Z354,(R Z7094 u82 82),Z354,Z354⟩,(R u96 Z1653 96),(R u122 Z3081 122),Z5115⟩,⟨⟨(R Z669 u69 69),(R Z7417 u116 116),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z2002 u55 55),Z3372,Z5464⟩,⟨⟨Z1114,(R Z7626 u118 118),Z1114,Z1114⟩,(R u112 Z2279 112),Z3666,(R Z6294 u82 82)⟩⟩,⟨⟨⟨Z189,Z6893,Z189,Z189⟩,(R u85 Z1507 85),Z2648,Z4861⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R Z7140 u118 118),(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,(R (R Z1815 u97 97) u115 115),(R Z3155 u117 117),Z5146⟩,⟨⟨Z772,(R (R Z7474 u116 116) u118 118),Z772,Z772⟩,(R u48 Z2048 48),Z3434,Z5759⟩,⟨⟨(R u119 Z1192 119),Z7774,(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2335,Z3763,(R (R Z6378 u82 82) u116 116)⟩⟩,⟨⟨⟨Z263,(R Z6961 u98 98),Z263,Z263⟩,(R u96 Z1556 96),(R u119 Z2822 119),Z4979⟩,⟨⟨Z561,(R Z7311 u82 82),Z561,Z561⟩,Z1871,(R u119 Z3251 119),Z5229⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7531 u82 82),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u41 (R u10 Z2145 10) 41),Z3505,Z6042⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u48 Z2363 48),Z3829,Z6571⟩⟩,⟨⟨⟨Z303,(R Z7058 u98 98),Z303,Z303⟩,(R u96 Z1604 96),(R u122 Z2991 122),Z5064⟩,⟨⟨Z628,Z7362,Z628,Z628⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3320,Z5271⟩,⟨⟨Z1005,(R Z7589 u98 98),Z1005,Z1005⟩,(R Z2237 u105 105),Z3618,Z6138⟩,⟨Z1394,(R u48 Z2410 48),Z3870,(R Z6765 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6785,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1405,(R u112 Z2431 112),Z3879⟩,⟨⟨Z315,(R Z7072 u98 98),Z315,Z315⟩,(R u32 Z1627 32),Z3031,Z5069⟩,⟨⟨(R Z639 u9 9),(R Z7398 u82 82),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1936,Z3325,Z5298⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z7597,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u48 Z2243 48),Z3637,Z6163⟩⟩,⟨⟨⟨Z158,(R Z6847 u98 98),Z158,Z158⟩,(R u96 Z1450 96),(R u112 Z2479 112),Z4775⟩,⟨⟨Z380,(R Z7102 u118 118),Z380,Z380⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3109,Z5127⟩,⟨⟨Z706,(R Z7445 u98 98),Z706,Z706⟩,(R u119 Z2015 119),Z3395,Z5591⟩,⟨⟨Z1148,(R (R Z7743 u98 98) u118 118),Z1148,Z1148⟩,Z2295,Z3699,Z6318⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6933,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1522 32),(R u49 Z2687 49),Z4911⟩,⟨⟨Z518,Z7150,Z518,Z518⟩,Z1822,(R Z3181 u58 58),Z5167⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7493 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2065 112),Z3460,Z5966⟩,⟨⟨(R u32 Z1216 32),(R (R Z7803 u116 116) u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2344 u105 105),Z3771,(R Z6430 u118 118)⟩⟩,⟨⟨⟨Z288,(R (R Z6995 u98 98) u116 116),Z288,Z288⟩,(R u32 Z1575 32),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5014⟩,⟨⟨(R u10 Z567 10),(R Z7319 u82 82),(R u10 Z567 10),(R u10 Z567 10)⟩,Z1880,(R u48 (R u32 Z3274 32) 48),Z5242⟩,⟨⟨(R Z983 u81 81),(R (R Z7540 u82 82) u116 116),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u41 Z2200 41),Z3553,Z6066⟩,⟨(R u25 Z1312 25),(R u112 Z2378 112),Z3855,Z6623⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R (R Z6796 u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,(R Z1409 u89 89),(R u112 Z2436 112),Z3886⟩,⟨⟨(R Z326 u3 3),(R Z7082 u82 82),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1644 96),(R (R Z3047 u115 115) u121 121),Z5077⟩,⟨⟨Z654,(R (R Z7405 u82 82) u116 116),Z654,Z654⟩,(R (R Z1971 u98 98) u118 118),Z3333,Z5306⟩,⟨⟨(R u85 Z1070 85),Z7604,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u48 Z2254 48),Z3644,(R Z6254 u98 98)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6862,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1476,(R u112 Z2483 112),Z4789⟩,⟨⟨Z405,(R Z7129 u98 98),Z405,Z405⟩,(R (R Z1787 u3 3) u33 33),Z3125,Z5138⟩,⟨⟨Z736,(R Z7452 u98 98),Z736,Z736⟩,(R u119 Z2020 119),Z3417,Z5733⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R (R Z7757 u98 98) u116 116),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2311,Z3706,(R (R Z6361 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6949 u82 82) u98 98),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1532 32),Z2744,Z4926⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z7166 u118 118),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1853,(R Z3208 u118 118),Z5184⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7500 u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2073 112),Z3489,(R Z5990 u98 98)⟩,⟨(R u96 Z1232 96),(R u48 Z2349 48),Z3794,(R Z6538 u98 98)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7004 u118 118),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u32 Z1580 32),(R u122 (R u114 Z2983 114) 122),Z5057⟩,⟨⟨Z611,Z7331,Z611,Z611⟩,(R Z1893 u33 33),(R u112 (R u96 Z3300 96) 112),Z5261⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R (R Z7552 u82 82) u116 116) u118 118),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,(R u41 Z2205 41),Z3561,Z6110⟩,⟨(R u25 Z1362 25),(R u48 Z2402 48),Z3861,(R Z6734 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z6801 u82 82) u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1419 32),(R u48 Z2466 48),Z4746⟩,⟨⟨(R Z349 u69 69),(R (R Z7089 u82 82) u116 116),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1650 96),(R Z3075 u58 58),Z5104⟩,⟨⟨(R Z665 u69 69),(R Z7413 u98 98),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1990,Z3351,Z5368⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7611,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2273 112),Z3651,(R Z6274 u118 118)⟩⟩,⟨⟨⟨Z182,Z6888,Z182,Z182⟩,(R u85 Z1500 85),Z2645,Z4843⟩,⟨⟨(R u10 Z472 10),(R Z7136 u98 98),(R u10 Z472 10),(R u10 Z472 10)⟩,Z1796,Z3147,Z5143⟩,⟨⟨Z749,(R Z7463 u118 118),Z749,Z749⟩,(R u48 Z2032 48),Z3427,Z5745⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R Z7768 u98 98),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,Z2319,Z3759,(R Z6369 u82 82)⟩⟩,⟨⟨⟨Z256,(R (R Z6954 u82 82) u118 118),Z256,Z256⟩,(R u96 Z1547 96),(R Z2757 u50 50),Z4932⟩,⟨⟨Z551,Z7305,Z551,Z551⟩,(R (R Z1868 u98 98) u116 116),(R Z3235 u55 55),Z5198⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z7526 u82 82) u98 98) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z3498,Z6022⟩,⟨(R u96 Z1242 96),(R u48 Z2359 48),Z3813,(R Z6566 u98 98)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7025 u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1601 96),(R u122 Z2988 122),Z5061⟩,⟨⟨Z621,(R (R Z7357 u98 98) u118 118),Z621,Z621⟩,Z1899,Z3317,Z5265⟩,⟨⟨Z992,(R (R Z7560 u82 82) u118 118),Z992,Z992⟩,Z2232,Z3615,(R Z6132 u98 98)⟩,⟨(R u25 Z1376 25),(R u48 Z2406 48),Z3866,Z6740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z6813 u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1432 32),(R u112 Z2474 112),Z4763⟩,⟨⟨Z374,(R Z7097 u98 98),Z374,Z374⟩,(R u96 Z1654 96),(R u122 Z3082 122),Z5116⟩,⟨⟨(R u10 Z676 10),(R Z7418 u118 118),(R u10 Z676 10),(R u10 Z676 10)⟩,Z2004,Z3375,Z5511⟩,⟨⟨(R Z1119 u21 21),(R Z7733 u98 98),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u112 Z2281 112),Z3668,Z6298⟩⟩,⟨⟨⟨Z191,(R Z6918 u82 82),Z191,Z191⟩,(R u85 Z1512 85),(R (R Z2650 u50 50) u51 51),Z4878⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z7143,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,(R (R Z1817 u97 97) u115 115),(R (R Z3156 u117 117) u121 121),Z5147⟩,⟨⟨Z773,(R Z7477 u116 116),Z773,Z773⟩,(R u48 Z2050 48),Z3445,Z5875⟩,⟨⟨(R u119 Z1193 119),Z7775,(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2336,Z3764,(R (R Z6382 u82 82) u118 118)⟩⟩,⟨⟨⟨Z267,Z6963,Z267,Z267⟩,(R u96 Z1559 96),(R u119 Z2833 119),Z4981⟩,⟨⟨Z562,(R Z7312 u82 82),Z562,Z562⟩,Z1873,(R u119 Z3252 119),Z5230⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7533 u82 82) u116 116),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R (R (R Z2184 u74 74) u98 98) u105 105),Z3506,(R Z6046 u82 82)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u48 Z2364 48),Z3830,(R Z6578 u116 116)⟩⟩,⟨⟨⟨Z308,Z7059,Z308,Z308⟩,(R u96 Z1605 96),(R u122 (R Z2995 u121 121) 122),Z5065⟩,⟨⟨Z632,(R Z7365 u118 118),Z632,Z632⟩,Z1924,Z3321,Z5278⟩,⟨⟨Z1021,(R (R Z7591 u98 98) u116 116),Z1021,Z1021⟩,(R Z2238 u105 105),Z3619,Z6139⟩,⟨Z1395,(R u48 Z2411 48),Z3871,(R Z6773 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z6787 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1406,(R u112 Z2432 112),Z3881⟩,⟨⟨Z316,(R Z7076 u116 116),Z316,Z316⟩,(R u32 Z1628 32),Z3032,Z5070⟩,⟨⟨(R Z640 u9 9),(R (R Z7401 u82 82) u98 98),(R Z640 u9 9),(R Z640 u9 9)⟩,Z1943,Z3326,Z5303⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z7599 u116 116),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u48 Z2247 48),Z3639,Z6234⟩⟩,⟨⟨⟨Z159,(R Z6850 u116 116),Z159,Z159⟩,(R u96 Z1456 96),(R u112 Z2480 112),Z4776⟩,⟨⟨Z391,Z7105,Z391,Z391⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3115,Z5128⟩,⟨⟨(R Z720 u74 74),(R (R Z7447 u98 98) u116 116),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2016,Z3397,Z5603⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R Z7746 u98 98),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,(R u41 Z2302 41),Z3701,(R Z6326 u116 116)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6936 u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1523 32),(R u49 Z2698 49),Z4915⟩,⟨⟨Z519,Z7151,Z519,Z519⟩,Z1828,(R Z3184 u58 58),Z5173⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7495 u82 82) u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2067 112),Z3465,Z5970⟩,⟨⟨(R u32 Z1218 32),(R Z7806 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2345,Z3773,Z6442⟩⟩,⟨⟨⟨Z289,(R (R Z6996 u98 98) u118 118),Z289,Z289⟩,(R u32 Z1576 32),(R Z2864 u55 55),Z5022⟩,⟨⟨Z590,(R Z7322 u98 98),Z590,Z590⟩,Z1881,(R u48 (R u32 Z3280 32) 48),Z5253⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7541 u82 82) u118 118),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u41 Z2202 41),Z3555,Z6070⟩,⟨(R u25 (R u10 Z1315 10) 25),(R u112 Z2385 112),Z3857,Z6625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6797 u82 82),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1410 u89 89),(R u112 Z2437 112),Z4734⟩,⟨⟨Z346,(R (R Z7085 u82 82) u98 98),Z346,Z346⟩,(R u96 Z1645 96),(R (R Z3049 u115 115) u121 121),Z5078⟩,⟨⟨Z656,(R (R Z7406 u82 82) u118 118),Z656,Z656⟩,(R (R Z1976 u98 98) u118 118),Z3335,Z5342⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7606 u116 116),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u48 Z2255 48),Z3645,Z6258⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z6869 u116 116) u118 118),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1482,(R u112 Z2485 112),Z4803⟩,⟨⟨(R u65 Z443 65),(R (R Z7131 u98 98) u116 116),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z3131 u57 57),Z5140⟩,⟨⟨Z738,Z7453,Z738,Z738⟩,Z2021,Z3418,Z5738⟩,⟨⟨(R u119 Z1181 119),(R (R Z7758 u98 98) u116 116),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u41 Z2312 41),Z3735,(R (R Z6362 u82 82) u98 98)⟩⟩,⟨⟨⟨Z247,(R Z6950 u82 82),Z247,Z247⟩,(R u32 Z1533 32),Z2748,Z4927⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7293 u82 82),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1865 u98 98) u116 116),Z3211,Z5185⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7522 u82 82) u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u41 Z2084 41),Z3493,Z5994⟩,⟨(R u96 Z1236 96),(R u48 Z2350 48),Z3799,(R (R Z6546 u98 98) u116 116)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7010 u116 116),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u32 Z1582 32),(R u122 Z2984 122),Z5058⟩,⟨⟨(R Z617 u74 74),(R Z7353 u98 98),(R Z617 u74 74),(R Z617 u74 74)⟩,(R Z1894 u33 33),(R u112 (R u96 Z3306 96) 112),Z5262⟩,⟨⟨Z989,(R (R Z7555 u82 82) u116 116),Z989,Z989⟩,Z2209,Z3589,(R Z6114 u82 82)⟩,⟨(R u25 Z1371 25),(R u48 Z2403 48),Z3862,Z6735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z6804 u82 82),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1425 32),(R u48 Z2471 48),Z4751⟩,⟨⟨(R Z350 u69 69),(R (R Z7090 u82 82) u118 118),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1651 96),Z3077,Z5105⟩,⟨⟨(R Z666 u69 69),Z7414,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1995,Z3357,Z5375⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z7618 u116 116) u118 118),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2274 112),Z3661,Z6286⟩⟩,⟨⟨⟨Z187,(R Z6891 u98 98),Z187,Z187⟩,(R u85 Z1501 85),Z2646,Z4854⟩,⟨⟨(R u10 Z475 10),Z7137,(R u10 Z475 10),(R u10 Z475 10)⟩,(R (R Z1812 u97 97) u115 115),(R (R Z3152 u117 117) u121 121),Z5144⟩,⟨⟨Z761,Z7466,Z761,Z761⟩,(R u48 Z2039 48),Z3428,Z5746⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z7770 u116 116),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,Z2329,Z3761,(R Z6370 u82 82)⟩⟩,⟨⟨⟨Z261,(R Z6957 u82 82),Z261,Z261⟩,(R u96 Z1548 96),(R Z2759 u50 50),Z4942⟩,⟨⟨Z559,(R Z7307 u82 82),Z559,Z559⟩,(R Z1869 u116 116),(R Z3236 u55 55),Z5203⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7529 u82 82) u98 98),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z3500,Z6030⟩,⟨(R u96 Z1245 96),(R u48 Z2360 48),Z3823,Z6569⟩⟩,⟨⟨⟨Z300,(R Z7029 u118 118),Z300,Z300⟩,(R u96 Z1602 96),(R u122 (R u114 Z2989 114) 122),Z5062⟩,⟨⟨Z622,(R Z7360 u98 98),Z622,Z622⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3318,Z5266⟩,⟨⟨Z993,(R Z7566 u82 82),Z993,Z993⟩,Z2235,Z3616,Z6134⟩,⟨Z1377,(R u48 Z2407 48),Z3868,(R Z6742 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z6817,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1440 96),(R u112 Z2476 112),Z4769⟩,⟨⟨Z377,Z7098,Z377,Z377⟩,(R u96 Z1655 96),(R Z3103 u116 116),Z5117⟩,⟨⟨(R u10 Z677 10),Z7421,(R u10 Z677 10),(R u10 Z677 10)⟩,(R u119 Z2006 119),Z3378,Z5537⟩,⟨⟨(R u85 Z1124 85),(R (R Z7735 u98 98) u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2285 112),Z3670,(R Z6310 u98 98)⟩⟩,⟨⟨⟨Z192,(R Z6922 u98 98),Z192,Z192⟩,(R Z1515 u89 89),(R (R Z2651 u50 50) u51 51),Z4884⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z7144,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,Z1818,(R (R Z3157 u117 117) u121 121),Z5148⟩,⟨⟨Z774,(R Z7481 u118 118),Z774,Z774⟩,(R u112 Z2058 112),Z3446,Z5883⟩,⟨⟨(R u32 Z1203 32),(R (R Z7782 u116 116) u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2341,Z3765,(R Z6410 u98 98)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z6966 u118 118),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1560 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4992⟩,⟨⟨Z563,(R (R Z7314 u82 82) u116 116),Z563,Z563⟩,Z1874,(R u119 Z3254 119),Z5236⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7534 u82 82) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2189,Z3528,(R Z6048 u82 82)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u112 Z2375 112),Z3831,(R Z6582 u118 118)⟩⟩,⟨⟨⟨Z309,Z7060,Z309,Z309⟩,(R u96 Z1606 96),Z2999,Z5066⟩,⟨⟨Z633,(R Z7371 u116 116),Z633,Z633⟩,Z1930,Z3322,Z5280⟩,⟨⟨Z1023,(R (R Z7592 u98 98) u118 118),Z1023,Z1023⟩,(R Z2239 u105 105),Z3620,(R Z6146 u116 116)⟩,⟨Z1396,(R u112 Z2428 112),Z3874,Z6777⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17921 ok17921)

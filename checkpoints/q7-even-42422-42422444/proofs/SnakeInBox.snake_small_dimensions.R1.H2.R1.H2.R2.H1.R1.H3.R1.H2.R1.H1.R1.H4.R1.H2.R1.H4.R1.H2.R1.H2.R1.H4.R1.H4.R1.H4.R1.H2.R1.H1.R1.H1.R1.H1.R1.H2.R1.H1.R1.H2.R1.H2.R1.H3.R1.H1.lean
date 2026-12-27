import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s26094 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1135007169977434147) (lf 286731) (lf 286731)) (node (lf 11879702695) (lf 9372026952319524274228) (lf 11879702695) (lf 11879702695)) (node (lf 7583965261) (lf 111061479817290) (lf 7583965261) (lf 7583965261)) (node (lf 3293453) (lf 9002749782979330211866) (lf 3293453) (lf 3293453))) (node (node (lf 96216999387271) (lf 8855220860888101011472) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655833) (lf 141302814277665) (lf 3825655833) (lf 3825655833)) (node (lf 1810641) (lf 1107976775717404680) (lf 1810641) (lf 1810641)) (node (lf 3359035) (lf 9224416963235979001894) (lf 3359035) (lf 3359035))) (node (node (lf 102265185861787) (lf 9297915703657241051164) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325103) (lf 1157536164438687758) (lf 12819325103) (lf 12819325103)) (node (lf 13429788191944845393964) (lf 1098955282677858316) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3457393)) (node (node (lf 1026915284316102788) (lf 9371729708147047514152) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 40136939708425) (lf 1125988427864424474) (lf 40136939708425) (lf 40136939708425)) (node (lf 13946306041455445884986) (lf 909809593067159572) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 1080947480969371672))) (node (node (node (lf 22541666230281) (lf 1135019264605519939) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 927843783860142138) (lf 7583703081) (lf 7583703081)) (node (lf 2007261) (lf 137449758998636) (lf 2007261) (lf 2007261)) (node (lf 3227927) (lf 7453376403172240179226) (lf 3227927) (lf 3227927))) (node (node (lf 44531361882121) (lf 5829873772398985314328) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622825) (lf 141300532297736) (lf 16711622825) (lf 16711622825)) (node (lf 1099005867796758692) (lf 5682236762817187397644) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162439) (lf 9002920943954426413126) (lf 3162439) (lf 3162439))) (node (node (lf 990895282853224602) (lf 7527172387765978988572) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105535) (lf 107762944606228) (lf 2105535) (lf 2105535)) (node (lf 140753663295664) (lf 6051225688587089690638) (lf 140753663295664) (lf 140753663295664)) (lf 3424633)) (node (node (lf 127005875298439) (lf 8855364989270316662824) (lf 127005875298439) (lf 127005875298439)) (node (lf 127557309112516) (lf 1157559255659610148) (lf 127557309112516) (lf 127557309112516)) (node (lf 114852675792886373586534460) (lf 1107993268392067092) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1134992876326379548))) (node (node (node (lf 42333143965709) (lf 1144046255204073507) (lf 42333143965709) (lf 42333143965709)) (node (lf 1523892) (lf 9298239987019668127816) (lf 1523892) (lf 1523892)) (node (lf 12765696389844770185290) (lf 738668406630367240) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3195173) (lf 9224470999834437779482) (lf 3195173) (lf 3195173))) (node (node (lf 152834129723415) (lf 7379481339386699038744) (lf 152834129723415) (lf 152834129723415)) (node (lf 1548349) (lf 1157509776025010188) (lf 1548349) (lf 1548349)) (node (lf 132506789404873) (lf 9002686724887965515788) (lf 132506789404873) (lf 132506789404873)) (lf 3457357)) (node (node (lf 87421577519247) (lf 9371720695450234617886) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459208065542299714) (lf 882794047717539862) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 2023543) (lf 9224110705267177717774) (lf 2023543) (lf 2023543)) (lf 3506559)) (node (node (lf 89464347826477860678565896) (lf 9298077842039919706156) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551661581) (lf 1098969579348983846) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105473) (lf 7231817313704694988822) (lf 2105473) (lf 2105473)) (lf 1144001175226703902))) (node (node (node (lf 918820095555379332) (lf 6420169578360718196752) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 65424633159703) (lf 1135020364117262414) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827023) (lf 738675003700232200) (lf 1827023) (lf 1827023)) (node (lf 3522857) (lf 9224281854147646013476) (lf 3522857) (lf 3522857))) (node (node (lf 101165808427158) (lf 6346391615862070296604) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685058205) (lf 1157562552583929868) (lf 12685058205) (lf 12685058205)) (node (lf 8255283307) (lf 9002758782482003574796) (lf 8255283307) (lf 8255283307)) (lf 3342691)) (node (node (lf 1351717) (lf 8855364983772758523934) (lf 1351717) (lf 1351717)) (node (lf 1468216364308684866) (lf 738675009941438490) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 113643749955258445950812216) (lf 9076689875064563744782) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1080943082922860560)) (node (node (lf 1523884) (lf 9298077843139431333934) (lf 1523884) (lf 1523884)) (node (lf 5302214671) (lf 1157560357318737988) (lf 5302214671) (lf 5302214671)) (node (lf 3293443) (lf 9002920917566147346454) (lf 3293443) (lf 3293443)) (lf 1144008871808360492)))) (node (node (node (node (lf 1097860) (lf 1135009369000796218) (lf 1097860) (lf 1097860)) (node (lf 11745419407) (lf 9150485880549023481910) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 1157562556744679498) (lf 7583965201) (lf 7583965201)) (node (lf 3408145) (lf 7305658335394219212826) (lf 3408145) (lf 3408145))) (node (node (lf 96217938911367) (lf 9371765723749927010320) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639541) (lf 88520215609352) (lf 8120639541) (lf 8120639541)) (node (lf 1712289) (lf 1126007667169984520) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 7453376426261984362564) (lf 3375425) (lf 3375425))) (node (node (lf 15944730714125) (lf 7379481341585722294300) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 141296774512654) (lf 12819292319) (lf 12819292319)) (node (lf 7583948847) (lf 909805195020632078) (lf 7583948847) (lf 7583948847)) (lf 3277173)) (node (node (lf 30239724216359) (lf 9150404808059149271080) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 747687706754334756) (lf 57729259970569) (lf 57729259970569)) (node (lf 17047716091) (lf 1107970178647539732) (lf 17047716091) (lf 17047716091)) (lf 1143997876692082712))) (node (node (node (lf 1188989886728896521) (lf 1080977167783411747) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702673) (lf 1116994970223067194) (lf 11879702673) (lf 11879702673)) (node (lf 2023647) (lf 1157562559563251828) (lf 2023647) (lf 2023647)) (node (lf 3408153) (lf 9076689881661633511450) (lf 3408153) (lf 3408153))) (node (node (lf 82209907429036952849055752) (lf 7526974227183351070744) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1414197357364871227) (lf 141302814277640) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16577781959) (lf 8559928838321111941132) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 1126008766681940038) (lf 3293511) (lf 3293511))) (node (node (lf 17044242358287) (lf 1080949679992815644) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105533) (lf 141300800765972) (lf 2105533) (lf 2105533)) (node (lf 204517485248629) (lf 7453178238191565750286) (lf 204517485248629) (lf 204517485248629)) (lf 3539321)) (node (node (lf 1035927981128999046) (lf 9150666016837537234984) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99740291233317385855918146) (lf 1125990077601628196) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1153060609606779068) (lf 1126008766681628692) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 819741997224189982))) (node (node (node (lf 9887797112474236461066) (lf 1144052852273938467) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11363464596172608667668) (lf 9372081006510169096264) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8389369885) (lf 1044913185854963720) (lf 8389369885) (lf 8389369885)) (node (lf 3326245) (lf 9076545771971115532324) (lf 3326245) (lf 3326245))) (node (node (lf 12282175639) (lf 9371765728147973521432) (lf 12282175639) (lf 12282175639)) (node (lf 8389107771) (lf 882794047046451212) (lf 8389107771) (lf 8389107771)) (node (lf 128108474212521) (lf 7453178237092054122508) (lf 128108474212521) (lf 128108474212521)) (lf 3375457)) (node (node (lf 8191210140627843072142) (lf 9371729702649489375262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758963909) (lf 1157536164975558678) (lf 13758963909) (lf 13758963909)) (node (lf 205616728432694) (lf 8560036925811680657422) (lf 205616728432694) (lf 205616728432694)) (lf 702640709056036880)) (node (node (lf 128104984289447) (lf 9372080991117006307372) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793849541) (lf 1125991177113255974) (lf 121509793849541) (lf 121509793849541)) (node (lf 1056881) (lf 7453223278585886048278) (lf 1056881) (lf 1056881)) (lf 918826688061136936))) (node (node (node (lf 7527046286980976582788) (lf 702640712747024400) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639143) (lf 9372026966613175435342) (lf 12416639143) (lf 12416639143)) (node (lf 14966972575) (lf 909811792090447880) (lf 14966972575) (lf 14966972575)) (node (lf 3506477) (lf 7453367402570055188518) (lf 3506477) (lf 3506477))) (node (node (lf 32437673631771) (lf 6862900449926877265948) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 725164211931660302) (lf 16980091037) (lf 16980091037)) (node (lf 8255266891) (lf 7453367388276404027404) (lf 8255266891) (lf 8255266891)) (lf 3178861)) (node (node (lf 1315079681179164706) (lf 1134993975838195742) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 127007486189767) (lf 891801247240732698) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905775456441) (lf 9002920913168100835342) (lf 136905775456441) (lf 136905775456441)) (lf 1143993478645571600)) (node (node (lf 11068316686594672459788) (lf 9150512897748741242926) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300559) (lf 1157536168196784198) (lf 114912858300559) (lf 114912858300559)) (node (lf 3416479) (lf 9224416954439885979670) (lf 3416479) (lf 3416479)) (lf 95663551791139)))) (node (node (node (node (lf 107763146522757) (lf 1135017065582231619) (lf 107763146522757) (lf 107763146522757)) (node (lf 3288719405) (lf 9150666024534118629430) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 1157559260223012968) (lf 14027448465) (lf 14027448465)) (node (lf 3522833) (lf 9002758790178584969242) (lf 3522833) (lf 3522833))) (node (node (lf 783713206245908614) (lf 9150485859658302554128) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639157) (lf 88520752545800) (lf 12416639157) (lf 12416639157)) (node (lf 1892581) (lf 1098989367538040840) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 9002920942854914785348) (lf 3506497) (lf 3506497))) (node (node (lf 51129237069837) (lf 7379517370382741323804) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 1125988427059118094) (lf 17114325151) (lf 17114325151)) (node (lf 1648379043382935598) (lf 7231799294908138962958) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3211639)) (node (node (lf 1324087980348203042) (lf 8855274917277769089064) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912455614661) (lf 891802896977936420) (lf 114912455614661) (lf 114912455614661)) (node (lf 17047707834) (lf 1125990074983677972) (lf 17047707834) (lf 17047707834)) (lf 783712101566103580))) (node (node (node (lf 5033271307) (lf 131948912263203) (lf 5033271307) (lf 5033271307)) (node (lf 16174686381) (lf 9372026955618059157562) (lf 16174686381) (lf 16174686381)) (node (lf 2023575) (lf 738667307118723080) (lf 2023575) (lf 2023575)) (node (lf 3522841) (lf 9002920919765170602010) (lf 3522841) (lf 3522841))) (node (node (lf 936845490254913678) (lf 6862900447727854010392) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16845873339) (lf 135250735710216) (lf 16845873339) (lf 16845873339)) (node (lf 1908841) (lf 909804095509004300) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 9076843030437243453514) (lf 3490121) (lf 3490121))) (node (node (lf 52228882915343) (lf 9298239962830412316700) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 17247862804) (lf 1450145) (lf 1450145)) (node (lf 16980582645) (lf 9076491716680959082510) (lf 16980582645) (lf 16980582645)) (lf 3277179)) (node (node (lf 57727112241189) (lf 9372062974519473537064) (lf 57727112241189) (lf 57727112241189)) (node (lf 13826097355) (lf 1157532867514368038) (lf 13826097355) (lf 13826097355)) (node (lf 8523833439) (lf 1107996566926999572) (lf 8523833439) (lf 8523833439)) (lf 927828389891694622))) (node (node (node (lf 112709673787525) (lf 6420151563962208682000) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416622757) (lf 1144026463994593356) (lf 12416622757) (lf 12416622757)) (node (lf 16980353229) (lf 84664140333064) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 9076680879959936892964) (lf 3260711) (lf 3260711))) (node (node (lf 13745439023113) (lf 8855337958876459368472) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 1157536164304470028) (lf 4094009373) (lf 4094009373)) (node (lf 136904835670185) (lf 9224065668171392303116) (lf 136904835670185) (lf 136904835670185)) (lf 3490145)) (node (node (lf 270361) (lf 9371765731446508404766) (lf 270361) (lf 270361)) (node (lf 13490495621) (lf 141297311383574) (lf 13490495621) (lf 13490495621)) (node (lf 16712130743) (lf 9224119712466432475150) (lf 16712130743) (lf 16712130743)) (lf 756683906732064784)) (node (node (lf 1044931881915957412) (lf 7600896323561772761134) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8117504253868195217548) (lf 909834887673495620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105585) (lf 9224110709665224228886) (lf 2105585) (lf 2105585)) (lf 1134999473396146216))) (node (node (node (lf 25840603766799) (lf 711647912001781776) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819292327) (lf 1117024657037197402) (lf 12819292327) (lf 12819292327)) (node (lf 761945) (lf 1107970178647539720) (lf 761945) (lf 761945)) (node (lf 3457327) (lf 9224254833649393369126) (lf 3457327) (lf 3457327))) (node (node (lf 50029859659787) (lf 711654509071548444) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341883) (lf 738668412871671822) (lf 8523341883) (lf 8523341883)) (node (lf 59930564993069) (lf 9002902897670079692812) (lf 59930564993069) (lf 59930564993069)) (lf 3162479)) (node (node (lf 125905692598437) (lf 9372026940224896368670) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503843527) (lf 909811795781828634) (lf 15503843527) (lf 15503843527)) (node (lf 1153058410315186360) (lf 9076842997451894620174) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 711652308504789016)) (node (node (lf 12684992677) (lf 9298239972726016966702) (lf 12684992677) (lf 12684992677)) (node (lf 999913480378728646) (lf 141300532609094) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3547567) (lf 9224470997635414523926) (lf 3547567) (lf 3547567)) (lf 1144009971319988270)))) (node (node (node (node (lf 11208417415) (lf 1080976068271767587) (lf 11208417415) (lf 11208417415)) (node (lf 3288703017) (lf 900822186095870010) (lf 3288703017) (lf 3288703017)) (node (lf 16174948553) (lf 134151224066156) (lf 16174948553) (lf 16174948553)) (node (lf 3293461) (lf 7453367395972985421850) (lf 3293461) (lf 3293461))) (node (node (lf 927837191354310790) (lf 9371873810140984098832) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622761) (lf 141298384551944) (lf 12416622761) (lf 12416622761)) (node (lf 15638241445) (lf 1126027458379579400) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 9224416979728653418564) (lf 3195205) (lf 3195205))) (node (node (lf 121506572230797) (lf 8855274910680699322396) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564861) (lf 90170758299668) (lf 1564861) (lf 1564861)) (node (lf 7584194641) (lf 675618016679084046) (lf 7584194641) (lf 7584194641)) (lf 3309943)) (node (node (lf 127005875314855) (lf 9371846801737359360040) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249747652) (lf 1157552658589745188) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727329366077) (lf 1125991174495322132) (lf 68727329366077) (lf 68727329366077)) (lf 918820090991108124))) (node (node (node (lf 1155085) (lf 139646433181731) (lf 1155085) (lf 1155085)) (node (lf 12550856885) (lf 8855365006862502707272) (lf 12550856885) (lf 12550856885)) (node (lf 5973286937) (lf 1098955282677071880) (lf 5973286937) (lf 5973286937)) (node (lf 3440925) (lf 9224416956638909235226) (lf 3440925) (lf 3440925))) (node (node (lf 151736094490645) (lf 6420223625954293252120) (lf 151736094490645) (lf 151736094490645)) (node (lf 12819325083) (lf 88520081440780) (lf 12819325083) (lf 12819325083)) (node (lf 66527500509225) (lf 1125976880844013580) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244363) (lf 9076897073632771997770) (lf 3244363) (lf 3244363))) (node (node (lf 52231030431767) (lf 7379454321087469649950) (lf 52231030431767) (lf 52231030431767)) (node (lf 565315) (lf 738678859641421846) (lf 565315) (lf 565315)) (node (lf 16980549861) (lf 7453223274187839537166) (lf 16980549861) (lf 16980549861)) (lf 3506557)) (node (node (lf 57727112224777) (lf 837764094731173932) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1044926383820439590) (lf 1679437) (lf 1679437)) (node (lf 1153061709118619838) (lf 134148204101652) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 1080950779504255006))) (node (node (node (lf 112710479093893) (lf 684626314237509648) (lf 112710479093893) (lf 112710479093893)) (node (lf 16443154597) (lf 9372062994310682837068) (lf 16443154597) (lf 16443154597)) (node (lf 8523604059) (lf 882787994900283400) (lf 8523604059) (lf 8523604059)) (node (lf 3408169) (lf 8560199067492894195748) (lf 3408169) (lf 3408169))) (node (node (lf 84628054252200188107210760) (lf 9371864807339775852568) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 141296640294924) (lf 12685107373) (lf 12685107373)) (node (lf 9150634525732254580904) (lf 7231871351402665394188) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195235)) (node (node (lf 1319065) (lf 9297996769550045495326) (lf 1319065) (lf 1319065)) (node (lf 15369543813) (lf 1157560354231730198) (lf 15369543813) (lf 15369543813)) (node (lf 16577781943) (lf 9076680867865308987406) (lf 16577781943) (lf 16577781943)) (lf 900799095143686160)) (node (node (lf 12550791341) (lf 7600959373956556062766) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989720716) (lf 107762944933956) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3219847) (lf 9224254824853300346902) (lf 3219847) (lf 3219847)) (lf 1080958476085461027))) (node (node (node (lf 9961448981879765196810) (lf 7379472327789397770256) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16577388695) (lf 9372081028500401651824) (lf 16577388695) (lf 16577388695)) (node (lf 1827037) (lf 1125990074983677960) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 9002920926362240368678) (lf 3359031) (lf 3359031))) (node (node (lf 10404369013426501148682) (lf 9371657643955939688476) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228243487) (lf 1157532865903755278) (lf 4228243487) (lf 4228243487)) (node (lf 68726792233005) (lf 9002920912068589207564) (lf 68726792233005) (lf 68726792233005)) (lf 3309935)) (node (node (lf 99517413499013) (lf 783718700179374120) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 141297579819034) (lf 1646665) (lf 1646665)) (node (lf 69827377979483) (lf 1125977980356362254) (lf 69827377979483) (lf 69827377979483)) (lf 918817891968114712)) (node (node (lf 1433647) (lf 9371765743541136310324) (lf 1433647) (lf 1433647)) (node (lf 999913480378695822) (lf 1157560357452955718) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 3260681) (lf 7305649328194964455450) (lf 3260681) (lf 3260681)) (lf 1080962874132160564))))) (node (node (node (node (node (lf 548875) (lf 1144014369366499382) (lf 548875) (lf 548875)) (node (lf 11879702671) (lf 9372080995515052818484) (lf 11879702671) (lf 11879702671)) (node (lf 5436448785) (lf 141300801044554) (lf 5436448785) (lf 5436448785)) (node (lf 3211535) (lf 9076536759274302636058) (lf 3211535) (lf 3211535))) (node (node (lf 113809185431687) (lf 9371729694952907980816) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639543) (lf 17247862817) (lf 8120639543) (lf 8120639543)) (node (lf 2105565) (lf 909834881834975240) (lf 2105565) (lf 2105565)) (node (lf 3391803) (lf 1125991174495895590) (lf 3391803) (lf 3391803))) (node (node (lf 12483526811) (lf 7379472334386467536924) (lf 12483526811) (lf 12483526811)) (node (lf 12819325087) (lf 1044923633766301710) (lf 12819325087) (lf 12819325087)) (node (lf 8523751531) (lf 1125976880844734476) (lf 8523751531) (lf 8523751531)) (lf 3482023)) (node (node (lf 1026919682362613892) (lf 7379508369780556333096) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120453641) (lf 1157562553523453978) (lf 44535120453641) (lf 44535120453641)) (node (lf 13946297033705294348346) (lf 747682203089190932) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 1116976278525206552))) (node (node (node (lf 40133852274697) (lf 1144026463994478627) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 9298086856935755857978) (lf 7583703057) (lf 7583703057)) (node (lf 2007237) (lf 141304022384748) (lf 2007237) (lf 2007237)) (node (lf 3277079) (lf 8560181047596826542106) (lf 3277079) (lf 3277079))) (node (node (lf 82208726765350394861289480) (lf 6198808653873847435288) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622809) (lf 111061479538696) (lf 16711622809) (lf 16711622809)) (node (lf 16577798375) (lf 7231763265011608305676) (lf 16577798375) (lf 16577798375)) (node (lf 3211591) (lf 9076707920249398837318) (lf 3211591) (lf 3211591))) (node (node (lf 8117414157133615939724) (lf 900805693421453340) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548473) (lf 108862456250388) (lf 1548473) (lf 1548473)) (node (lf 1153054011328954544) (lf 6125012664882062114830) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3449251)) (node (node (lf 819750800968704134) (lf 9150512894450206359592) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1663051) (lf 1107975679092113444) (lf 1663051) (lf 1663051)) (node (lf 1153060609606975708) (lf 909835981346619412) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 774706000279396382))) (node (node (node (lf 42334217707533) (lf 1144046255204073539) (lf 42334217707533) (lf 42334217707533)) (node (lf 1523894) (lf 9372026963314640552008) (lf 1523894) (lf 1523894)) (node (lf 6241869901) (lf 882783596853706760) (lf 6241869901) (lf 6241869901)) (node (lf 3227941) (lf 9224480007033692536858) (lf 3227941) (lf 3227941))) (node (node (lf 152835740336151) (lf 7527055291976643887128) (lf 152835740336151) (lf 152835740336151)) (node (lf 4094124085) (lf 738678858970333196) (lf 4094124085) (lf 4094124085)) (node (lf 128108608430249) (lf 6125012663782550487052) (lf 128108608430249) (lf 128108608430249)) (lf 3490125)) (node (node (lf 7010483411371519295630) (lf 7600842271570151194654) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459208065542299714) (lf 891801246972297238) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 69827109511223) (lf 7231871352502177021966) (lf 69827109511223) (lf 69827109511223)) (lf 3539327)) (node (node (lf 97318121824421) (lf 9371864818334892130348) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344237589254090412032012) (lf 1157559255793827878) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1056895) (lf 7453178242589612261398) (lf 1056895) (lf 1056895)) (lf 1144001175226966046))) (node (node (node (lf 918828891648401540) (lf 6862891436130552741904) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437260579666835849238) (lf 1144027563506221134) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 2089183) (lf 747682203089190920) (lf 2089183) (lf 2089183)) (node (lf 3375405) (lf 1107975676206350372) (lf 3375405) (lf 3375405))) (node (node (lf 12349341849) (lf 6420178592157042720796) (lf 12349341849) (lf 12349341849)) (node (lf 16980091061) (lf 88520215658510) (lf 16980091061) (lf 16980091061)) (node (lf 7315742795) (lf 9076545758776975998988) (lf 7315742795) (lf 7315742795)) (lf 3178857)) (node (node (lf 10773132750418941878306) (lf 9371873817837565493278) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 179225227747394) (lf 747686059164614682) (lf 179225227747394) (lf 179225227747394)) (node (lf 113643749955258445145505848) (lf 9224263827654508593166) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1116971880478695440)) (node (node (lf 1523886) (lf 9371864819434403758126) (lf 1523886) (lf 1523886)) (node (lf 6375989319) (lf 1126007669787672644) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 9076707893861119770646) (lf 3318163) (lf 3318163)) (lf 918829986595848227)))) (node (node (node (node (lf 11074117765) (lf 918844280247222339) (lf 11074117765) (lf 11074117765)) (node (lf 12819226767) (lf 9371846809433940754486) (lf 12819226767) (lf 12819226767)) (node (lf 14027448525) (lf 127554154233960) (lf 14027448525) (lf 14027448525)) (node (lf 3440913) (lf 7453232287984164061210) (lf 3440913) (lf 3440913))) (node (node (lf 113810124955783) (lf 837748701568385040) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825541145) (lf 141296773742600) (lf 3825541145) (lf 3825541145)) (node (lf 1153043565163184288) (lf 909835981346619400) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3408193) (lf 9224263857341322543172) (lf 3408193) (lf 3408193))) (node (node (lf 33537051025429) (lf 7600842270470639566876) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 1098966829294845966) (lf 17114325175) (lf 17114325175)) (node (lf 8523472943) (lf 1107963581577723918) (lf 8523472943) (lf 8523472943)) (lf 3309941)) (node (node (lf 10846928735012546469922) (lf 9371765736944066543656) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 99135754527527676485877828) (lf 1157516374705487908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139654890217658) (lf 1125984577425457172) (lf 139654890217658) (lf 139654890217658)) (lf 711654505380560924))) (node (node (node (lf 1188989886728962057) (lf 1135020364117164099) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686383) (lf 1135009369000984634) (lf 16174686383) (lf 16174686383)) (node (lf 1826967) (lf 1126035157578367094) (lf 1826967) (lf 1826967)) (node (lf 3424537) (lf 9224263834251578359834) (lf 3424537) (lf 3424537))) (node (node (lf 114908697059469) (lf 702645110793535512) (lf 114908697059469) (lf 114908697059469)) (node (lf 11585104751533025091610) (lf 10805411848) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16577781927) (lf 639588120148426764) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 9224471024023693590598) (lf 3342663) (lf 3342663))) (node (node (lf 34636696870935) (lf 1116978477548650524) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515697) (lf 127554154201108) (lf 1515697) (lf 1515697)) (node (lf 1675407239156768820) (lf 8559982882616152113166) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3187075)) (node (node (lf 1035927981531652230) (lf 9298239969427482083368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 1125990075454144548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153060609204125884) (lf 1044946171204288532) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 837756396606275614))) (node (node (node (lf 9887797121270329483274) (lf 1144052852273938499) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11363716799950966136868) (lf 8855365009061525962828) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1810637) (lf 1098956382188716040) (lf 1810637) (lf 1810637)) (node (lf 3162407) (lf 9224119724561060380708) (lf 3162407) (lf 3162407))) (node (node (lf 12282224791) (lf 7527109335172172431384) (lf 12282224791) (lf 12282224791)) (node (lf 4094074925) (lf 1157532865769537548) (lf 4094074925) (lf 4094074925)) (node (lf 136905372803273) (lf 693631315676971020) (lf 136905372803273) (lf 136905372803273)) (lf 3408225)) (node (node (lf 1318945) (lf 7379508364282998194206) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1044923634303172630) (lf 125907840344261) (lf 125907840344261)) (node (lf 205617131085878) (lf 747675610717143054) (lf 205617131085878) (lf 205617131085878)) (lf 702640711203520528)) (node (node (lf 128105521160359) (lf 7379508373079091216430) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 1157562554328760358) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105599) (lf 738672809508896790) (lf 2105599) (lf 2105599)) (lf 92365016858659))) (node (node (node (lf 1171471) (lf 8855139796094808195088) (lf 1171471) (lf 1171471)) (node (lf 12416639127) (lf 9298276019115222040654) (lf 12416639127) (lf 12416639127)) (node (lf 17114587295) (lf 1044919782924828680) (lf 17114587295) (lf 17114587295)) (node (lf 3359023) (lf 8560172046994641551398) (lf 3359023) (lf 3359023))) (node (node (lf 50029859676187) (lf 7379409283991684235292) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 1157509776159227918) (lf 4228341815) (lf 4228341815)) (node (lf 68727060930667) (lf 9076680866765797359628) (lf 68727060930667) (lf 68727060930667)) (lf 3195245)) (node (node (lf 1315079681447600162) (lf 1144001175227154462) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 113812943986823) (lf 1157533966220705818) (lf 113812943986823) (lf 113812943986823)) (node (lf 1153058410315284712) (lf 9076707889463073259534) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 702645107102547992)) (node (node (lf 90673421238059478307602444) (lf 9298086850338686091310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858267791) (lf 1044943976006484038) (lf 114912858267791) (lf 114912858267791)) (node (lf 3449251) (lf 1098960780235997206) (lf 3449251) (lf 3449251)) (lf 1080959575597105187)))) (node (node (node (node (lf 10134610055) (lf 1144024264971190339) (lf 10134610055) (lf 10134610055)) (node (lf 3288719401) (lf 9372026953419035902006) (lf 3288719401) (lf 3288719401)) (node (lf 14027432137) (lf 1157560359734657128) (lf 14027432137) (lf 14027432137)) (node (lf 3178773) (lf 9076545766473557393434) (lf 3178773) (lf 3178773))) (node (node (lf 927828394321764486) (lf 9298059812248247402512) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416639145) (lf 88521021014024) (lf 12416639145) (lf 12416639145)) (node (lf 1884388) (lf 1107996566926999560) (lf 1884388) (lf 1884388)) (node (lf 3522881) (lf 9076707919149887209540) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736280084) (lf 9371765730346996776988) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 1157562552718147598) (lf 516145) (lf 516145)) (node (lf 1648386739964330030) (lf 7305586271203111387150) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3228023)) (node (node (lf 100617059377319) (lf 9150422822457658785832) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 1157533966891794468) (lf 128106595147973) (lf 128106595147973)) (node (lf 2072701) (lf 882796790993436692) (lf 2072701) (lf 2072701)) (lf 810733699330375708))) (node (node (node (lf 1812062219) (lf 136347495645219) (lf 1812062219) (lf 1812062219)) (node (lf 11879653521) (lf 9298077857433082495048) (lf 11879653521) (lf 11879653521)) (node (lf 16577519767) (lf 882782497342062600) (lf 16577519767) (lf 16577519767)) (node (lf 3244315) (lf 9076707896060143026202) (lf 3244315) (lf 3244315))) (node (node (lf 936845490254913676) (lf 7379409281792660979736) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685107355) (lf 137449758998536) (lf 12685107355) (lf 12685107355)) (node (lf 66528037642313) (lf 1044912086343385100) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539273) (lf 9224416983027188301898) (lf 3539273) (lf 3539273))) (node (node (lf 52231030431771) (lf 9372026939125384740892) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 135250735710228) (lf 2105521) (lf 2105521)) (node (lf 139104933028021) (lf 9224065669270903930894) (lf 139104933028021) (lf 139104933028021)) (lf 3391869)) (node (node (lf 26940786663433) (lf 9372080988917983051816) (lf 26940786663433) (lf 26940786663433)) (node (lf 13826097355) (lf 891803996489564198) (lf 13826097355) (lf 13826097355)) (node (lf 8523800671) (lf 1126010965704917012) (lf 8523800671) (lf 8523800671)) (lf 86867458678814))) (node (node (node (lf 95118293082253) (lf 6862873421732043227152) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443187381) (lf 9150666036628746534988) (lf 16443187381) (lf 16443187381)) (node (lf 14832738461) (lf 107756703088648) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 9224254832549881741348) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346069) (lf 918817892907712536) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 1044923633632083980) (lf 8389107757) (lf 8389107757)) (node (lf 9150666052579048063176) (lf 6125057699778824273932) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3514795)) (node (node (lf 270353) (lf 837756398149779486) (lf 270353) (lf 270353)) (node (lf 125907571875973) (lf 1098966829831716886) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114783975) (lf 7305793436785970806798) (lf 17114783975) (lf 17114783975)) (lf 774698305241579536)) (node (node (lf 1044936279962468516) (lf 837765194242801710) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 936861435992506508) (lf 1157536168062566468) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162371) (lf 7453232285785140805654) (lf 3162371) (lf 3162371)) (lf 918828887084204067))) (node (node (node (lf 43432789811215) (lf 8855148803294062952464) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577454263) (lf 1144046255204073562) (lf 16577454263) (lf 16577454263)) (node (lf 1056857) (lf 747687700647411720) (lf 1056857) (lf 1056857)) (node (lf 3506479) (lf 7453376409769309945894) (lf 3506479) (lf 3506479))) (node (node (lf 50031738740763) (lf 8855148809891132719132) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 747686058359308302) (lf 4228309039) (lf 4228309039)) (node (lf 68727060930637) (lf 9224263826554996965388) (lf 68727060930637) (lf 68727060930637)) (lf 3211631)) (node (node (lf 99517145063557) (lf 9372080983420424912926) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893165191) (lf 1044923634571608090) (lf 13893165191) (lf 13893165191)) (node (lf 1153058410180968632) (lf 9224416950041839468558) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 756688304778575896)) (node (node (lf 11611185293) (lf 9372026949020989390894) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 1098987171535028294) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 3383707) (lf 9224480004834669281302) (lf 3383707) (lf 3383707)) (lf 918833285130780707)))) (node (node (node (node (lf 13355901063) (lf 1080976068271767619) (lf 13355901063) (lf 13355901063)) (node (lf 3288702993) (lf 8855337977568157040698) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 141303619682412) (lf 14027399313) (lf 14027399313)) (node (lf 3326229) (lf 8560172040397571784730) (lf 3326229) (lf 3326229))) (node (node (lf 1187857) (lf 9372026932528314974224) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 107762944606216) (lf 12416622745) (lf 12416622745)) (node (lf 16443547845) (lf 135247849947144) (lf 16443547845) (lf 16443547845)) (node (lf 3260741) (lf 1107993268392394820) (lf 3260741) (lf 3260741))) (node (node (lf 121508719730843) (lf 9150422815860589019164) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564857) (lf 141298250317844) (lf 1564857) (lf 1564857)) (node (lf 111225898279994892218925104) (lf 9002686725987477143566) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342711)) (node (node (lf 127004935774343) (lf 8855355982071061905448) (lf 127004935774343) (lf 127004935774343)) (node (lf 114362699792580) (lf 90170758889508) (lf 114362699792580) (lf 114362699792580)) (node (lf 68727329235005) (lf 909834881834975252) (lf 68727329235005) (lf 68727329235005)) (lf 85767947051036))) (node (node (node (lf 42332338626571) (lf 1117024657037197379) (lf 42332338626571) (lf 42332338626571)) (node (lf 12483739828) (lf 9150512912042392404040) (lf 12483739828) (lf 12483739828)) (node (lf 8120901657) (lf 1107962482066030600) (lf 8120901657) (lf 8120901657)) (node (lf 3359007) (lf 1107970178648211482) (lf 3359007) (lf 3359007))) (node (node (lf 151736094523413) (lf 6641584554839210524696) (lf 151736094523413) (lf 151736094523413)) (node (lf 1532059) (lf 141296639574028) (lf 1532059) (lf 1532059)) (node (lf 1621361844068098088) (lf 6051207673089068548108) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293515) (lf 9224471026222716846154) (lf 3293515) (lf 3293515))) (node (node (lf 86441664234464075638292494) (lf 756691604856963102) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 581699) (lf 738672810918182934) (lf 581699) (lf 581699)) (node (lf 139104664461493) (lf 738668411462385678) (lf 139104664461493) (lf 139104664461493)) (lf 3539325)) (node (node (lf 89462576903014139050622984) (lf 7527172396562072010796) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 59928551710789) (lf 1157552658723962918) (lf 59928551710789) (lf 59928551710789)) (node (lf 9445881521099733975230) (lf 135247849947156) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1116979577059827742))) (node (node (node (lf 112711552835717) (lf 9371630615761105649680) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675520925860) (lf 9372081008709192351820) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376087583) (lf 909809593067159560) (lf 6376087583) (lf 6376087583)) (node (lf 3424553) (lf 909817291930681380) (lf 3424553) (lf 3424553))) (node (node (lf 84628054252200188107194376) (lf 9372026936926361485336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 1098966829160628236) (lf 12685107357) (lf 12685107357)) (node (lf 9150666052579047833768) (lf 7453232280287582666764) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3228003)) (node (node (lf 1319057) (lf 9371783745845017919518) (lf 1319057) (lf 1319057)) (node (lf 1026932878649892996) (lf 1125988427595989014) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1144050661371723958) (lf 9224254820455253835790) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 918813493921341456)) (node (node (lf 12483674284) (lf 8855337970971087274030) (lf 12483674284) (lf 12483674284)) (node (lf 1695823) (lf 141300398391364) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 7453376400973216923670) (lf 3227907) (lf 3227907)) (lf 1080958476085649452))) (node (node (node (lf 9961593105863934074890) (lf 774698306785083408) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 9076653869361651826838) (lf 9372081032898448162936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827025) (lf 882796790993436680) (lf 1827025) (lf 1827025)) (node (lf 3408183) (lf 9076707902657212792870) (lf 3408183) (lf 3408183))) (node (node (lf 102815008792731) (lf 6862945485923151052828) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 891801246435426318) (lf 8523341871) (lf 8523341871)) (node (lf 13429788193594314408012) (lf 9076707888363561631756) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342703)) (node (node (lf 125906229502117) (lf 8855220874082240544808) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 1098966830100152346) (lf 44535120453701) (lf 44535120453701)) (node (lf 69827377979451) (lf 9224470993237368012814) (lf 69827377979451) (lf 69827377979451)) (lf 927825091357073432)) (node (node (lf 3154436111) (lf 837768492777685044) (lf 3154436111) (lf 3154436111)) (node (lf 999912930287337614) (lf 1126008769299300422) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 3326217) (lf 7453223280784909303834) (lf 3326217) (lf 3326217)) (lf 1135006070465912884))))) (node (node (node (node (node (lf 141841429446666) (lf 102260621656099) (lf 141841429446666) (lf 141841429446666)) (node (lf 97318524477583) (lf 837769592289312822) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 1157559258209747018) (lf 7583965257) (lf 7583965257)) (node (lf 3244303) (lf 9224110711864247484442) (lf 3244303) (lf 3244303))) (node (node (lf 96217938927759) (lf 7379508356586416799760) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639465) (lf 88520081375240) (lf 3825639465) (lf 3825639465)) (node (lf 1810593) (lf 1044942872669356040) (lf 1810593) (lf 1810593)) (node (lf 3506491) (lf 9076897053841562697766) (lf 3506491) (lf 3506491))) (node (node (lf 12483543195) (lf 774704903854850076) (lf 12483543195) (lf 12483543195)) (node (lf 17114325179) (lf 1157552657113350158) (lf 17114325179) (lf 17114325179)) (node (lf 8523751503) (lf 9224470992137856385036) (lf 8523751503) (lf 8523751503)) (lf 3178869)) (node (node (lf 1026919682631049348) (lf 7379517376979811090472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964745) (lf 747687700647411745) (lf 48933166964745) (lf 48933166964745)) (node (lf 13946306040904549089338) (lf 891797393312530452) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 1134990677302861848))) (node (node (node (lf 40134926016521) (lf 1144026463994478659) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702701) (lf 9371873833230728282170) (lf 11879702701) (lf 11879702701)) (node (lf 16376365252) (lf 1108019659557224564) (lf 16376365252) (lf 16376365252)) (node (lf 3293463) (lf 891797395863027738) (lf 3293463) (lf 3293463))) (node (node (lf 82209907429036952849072140) (lf 6862891440528599253016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 141300800765960) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 7305550241306580729868) (lf 15638257863) (lf 15638257863)) (node (lf 3227975) (lf 9224281872839343685702) (lf 3227975) (lf 3227975))) (node (node (lf 990895282853224588) (lf 9150485866255372320796) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 141300532297748) (lf 1548465) (lf 1548465)) (node (lf 2007157) (lf 7231817309306648477710) (lf 2007157) (lf 2007157)) (lf 3473785)) (node (node (lf 1035927981531660455) (lf 9371873823335123632168) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 50033081294923) (lf 1157560355171254308) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153060609606975676) (lf 108858899480596) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 783713199668355102))) (node (node (node (lf 42334217805837) (lf 1135043453861691427) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 9298276015816687157320) (lf 1482805) (lf 1482805)) (node (lf 8389369947) (lf 891790796242665480) (lf 8389369947) (lf 8389369947)) (node (lf 3260709) (lf 7231871364596804927524) (lf 3260709) (lf 3260709))) (node (node (lf 152835740385303) (lf 7600842268271616311320) (lf 152835740385303) (lf 152835740385303)) (node (lf 4094124077) (lf 1157515273583230988) (lf 4094124077) (lf 4094124077)) (node (lf 136904835899593) (lf 7231817308207136849932) (lf 136904835899593) (lf 136904835899593)) (lf 3490139)) (node (node (lf 8191210140627843104918) (lf 783713202621235230) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178125716103234) (lf 1157533965952270358) (lf 178125716103234) (lf 178125716103234)) (node (lf 205617131094135) (lf 7305658328797149446158) (lf 205617131094135) (lf 205617131094135)) (lf 684626310546522128)) (node (node (lf 101716168335525) (lf 9298239971626505338924) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114897932) (lf 1107976778603741222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1056893) (lf 9076491721079005593622) (lf 1056893) (lf 1056893)) (lf 900812289283219496))) (node (node (node (lf 918828892453732493) (lf 7379400270195359711248) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11437512784544570728486) (lf 9150666037728258162766) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1826975) (lf 882790193923571720) (lf 1826975) (lf 1826975)) (node (lf 3391789) (lf 9076897052742051069988) (lf 3391789) (lf 3391789))) (node (node (lf 1269787) (lf 6641539521041959993372) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 141296773791758) (lf 12684992669) (lf 12684992669)) (node (lf 1007723) (lf 9224119711366920847372) (lf 1007723) (lf 1007723)) (lf 3211625)) (node (node (lf 10773132750418941878306) (lf 1080950779504443422) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 179225630400578) (lf 1157516374034399258) (lf 179225630400578) (lf 179225630400578)) (node (lf 113643749955257345633878072) (lf 8560199055398266290190) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1134986279256612880)) (node (node (lf 1417261) (lf 927837186790375470) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 1157562556342026308) (lf 5302181903) (lf 5302181903)) (node (lf 3326211) (lf 9224281846451064619030) (lf 3326211) (lf 3326211)) (lf 927837185984806947)))) (node (node (node (node (lf 13221601413) (lf 1080973869248479299) (lf 13221601413) (lf 13221601413)) (node (lf 855780697969049742) (lf 9371864823832450269238) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448521) (lf 141302814310504) (lf 14027448521) (lf 14027448521)) (node (lf 3457297) (lf 8560036932408750424090) (lf 3457297) (lf 3457297))) (node (node (lf 113811198697607) (lf 7527172381168909221904) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639529) (lf 10804690952) (lf 8120639529) (lf 8120639529)) (node (lf 876611) (lf 1044946171204288520) (lf 876611) (lf 876611)) (node (lf 3440961) (lf 8560199085085080240196) (lf 3440961) (lf 3440961))) (node (node (lf 51129237069845) (lf 810733700873879580) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 1157559254183215118) (lf 12819226783) (lf 12819226783)) (node (lf 1648386740367212622) (lf 1125977980355641358) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3342709)) (node (node (lf 1324083581899038754) (lf 7379535391378320605224) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 99135754527527676485877768) (lf 882795697723179044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139654890217658) (lf 747687700647411732) (lf 139654890217658) (lf 139654890217658)) (lf 711654507528044572))) (node (node (node (lf 1006739467) (lf 1144027563506122787) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 1144016568389943354) (lf 11879686313) (lf 11879686313)) (node (lf 2023623) (lf 1157562559697469558) (lf 2023623) (lf 2023623)) (node (lf 3473689) (lf 8560199061995336056858) (lf 3473689) (lf 3473689))) (node (node (lf 792721505079378060) (lf 6198817661073102192664) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1548475) (lf 17247862792) (lf 1548475) (lf 1548475)) (node (lf 15503777959) (lf 738667307118788620) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 1044946171472969802) (lf 3424585) (lf 3424585))) (node (node (lf 52228882915351) (lf 1134992876326567964) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515681) (lf 141302814277652) (lf 1515681) (lf 1515681)) (node (lf 204517216788532) (lf 693632415188598798) (lf 204517216788532) (lf 204517216788532)) (lf 3219847)) (node (node (lf 1384489) (lf 9372026945722454507560) (lf 1384489) (lf 1384489)) (node (lf 99740291233316286277107722) (lf 1157562554194542628) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2089087) (lf 111057922768916) (lf 2089087) (lf 2089087)) (lf 918821190502735902))) (node (node (node (lf 86321394720901) (lf 5756068777307456864272) (lf 86321394720901) (lf 86321394720901)) (node (lf 11363716799950966136852) (lf 9298086866831360507980) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 2072797) (lf 1107963581577674760) (lf 2072797) (lf 2072797)) (node (lf 3211559) (lf 7453367401470543560740) (lf 3211559) (lf 3211559))) (node (node (lf 12282159239) (lf 837753099614896152) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 891801246301208588) (lf 4094074909) (lf 4094074909)) (node (lf 136905372803241) (lf 9002704739286475030540) (lf 136905372803241) (lf 136905372803241)) (lf 3440993)) (node (node (lf 270367) (lf 810734800385507358) (lf 270367) (lf 270367)) (node (lf 112713432342661) (lf 1157552657650221078) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114800375) (lf 9002758783581515202574) (lf 17114800375) (lf 17114800375)) (lf 711647908310794256)) (node (node (lf 828759099802173604) (lf 7600869301964008489006) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912724033677) (lf 891820489163980868) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105597) (lf 9002749780780306956310) (lf 2105597) (lf 2105597)) (lf 1080956277062393896))) (node (node (node (lf 17043571204107) (lf 6198817656675055681552) (lf 17043571204107) (lf 17043571204107)) (node (lf 16577405111) (lf 9372062995410194464846) (lf 16577405111) (lf 16577405111)) (node (lf 778333) (lf 84669643309064) (lf 778333) (lf 778333)) (node (lf 3408175) (lf 882796793678037030) (lf 3408175) (lf 3408175))) (node (node (lf 50029725442059) (lf 7526983236581629083676) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228341807) (lf 738668406630522894) (lf 4228341807) (lf 4228341807)) (node (lf 68726792478797) (lf 7453376395475658784780) (lf 68726792478797) (lf 68726792478797)) (lf 3244397)) (node (node (lf 99517413531813) (lf 9150666011339979096094) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 909811792090505242) (lf 15503794375) (lf 15503794375)) (node (lf 9445854497302812360888) (lf 9224281842053018107918) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 702645109250031640)) (node (node (lf 11879686309) (lf 9371873826633658515502) (lf 11879686309) (lf 11879686309)) (node (lf 113813078204559) (lf 1157552660871446598) (lf 113813078204559) (lf 113813078204559)) (node (lf 3482023) (lf 1107967979624955926) (lf 3482023) (lf 3482023)) (lf 1135002771931029550)))) (node (node (node (node (lf 11208351879) (lf 112156226453539) (lf 11208351879) (lf 11208351879)) (node (lf 3288719377) (lf 9372062982216054931510) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 1126027460996972648) (lf 16174948557) (lf 16174948557)) (node (lf 3227925) (lf 9224119719063502241818) (lf 3227925) (lf 3227925))) (node (node (lf 927837190414786694) (lf 9298077826646756917264) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639129) (lf 90170758299656) (lf 12416639129) (lf 12416639129)) (node (lf 16443580645) (lf 1126010965704917000) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 9224281871739832057924) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 7379535384781250838556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 88520752545812) (lf 499761) (lf 499761)) (node (lf 1974385) (lf 7453160223793056235534) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 96218610196615) (lf 7600959370658021179432) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035271) (lf 1157536165915082788) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727732084845) (lf 909818389160312852) (lf 68727732084845) (lf 68727732084845)) (lf 900805692213190684))) (node (node (node (lf 5033287691) (lf 138546787336227) (lf 5033287691) (lf 5033287691)) (node (lf 16174686377) (lf 9371864833728054919240) (lf 16174686377) (lf 16174686377)) (node (lf 135254830006422) (lf 909804095508938760) (lf 135254830006422) (lf 135254830006422)) (node (lf 3277083) (lf 9224281848650087874586) (lf 3277083) (lf 3277083))) (node (node (lf 29139004497941) (lf 7600770210677578252312) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564859) (lf 141304022384648) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 1098955282677137420) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 1107996566927278154) (lf 3162443) (lf 3162443))) (node (node (lf 34636696838159) (lf 9298275991627431346204) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105505) (lf 137449758998548) (lf 2105505) (lf 2105505)) (node (lf 136905641205941) (lf 6125057700878335901710) (lf 136905641205941) (lf 136905641205941)) (lf 3416479)) (node (node (lf 31338833174537) (lf 9371765739143089799212) (lf 31338833174537) (lf 31338833174537)) (node (lf 1671371) (lf 1157533967026012198) (lf 1671371) (lf 1671371)) (node (lf 115457138711704186634616894) (lf 1108013059601661972) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 86867458940958))) (node (node (node (lf 112711552868493) (lf 7379382255796850196496) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058213) (lf 9298239989218691383372) (lf 12685058213) (lf 12685058213)) (node (lf 16980353181) (lf 108856348934152) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 7453376408669798318116) (lf 3326247) (lf 3326247))) (node (node (lf 31337759301641) (lf 8855355973274968883224) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 1157552656979132428) (lf 8389107741) (lf 8389107741)) (node (lf 9150666052579048063144) (lf 7453223273088327909388) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539297)) (node (node (lf 1319071) (lf 8855274911780210950174) (lf 1319071) (lf 1319071)) (node (lf 15369609413) (lf 1157559254720086038) (lf 15369609413) (lf 15369609413)) (node (lf 140204310323383) (lf 7453367389375915655182) (lf 140204310323383) (lf 140204310323383)) (lf 783705503086960656)) (node (node (lf 1044936280432255142) (lf 9297996778346138517550) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 990906280989769868) (lf 1044942876494856260) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3187075) (lf 7453367393773962166294) (lf 3187075) (lf 3187075)) (lf 918828887084392492))) (node (node (node (lf 43433863553039) (lf 6420223621556246741008) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282290327) (lf 9298276037806919712880) (lf 12282290327) (lf 12282290327)) (node (lf 729121) (lf 882795691481792520) (lf 729121) (lf 729121)) (node (lf 3391797) (lf 8560199068592405823526) (lf 3391797) (lf 3391797))) (node (node (lf 10404224882845128286218) (lf 9150296715071022415900) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228309023) (lf 747675612126429198) (lf 4228309023) (lf 4228309023)) (node (lf 68727060930605) (lf 8560199054298754662412) (lf 68727060930605) (lf 68727060930605)) (lf 3244399)) (node (node (lf 125906229469349) (lf 7379481348182792060968) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503777927) (lf 1157552657918656538) (lf 15503777927) (lf 15503777927)) (node (lf 2056315) (lf 1098956382189486094) (lf 2056315) (lf 2056315)) (lf 819738699561877528)) (node (node (lf 12684992653) (lf 9298276001523035996206) (lf 12684992653) (lf 12684992653)) (node (lf 936862535504150670) (lf 1157559257941311558) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 3178761) (lf 6125057707475405668378) (lf 3178761) (lf 3178761)) (lf 918833285130903604)))) (node (node (node (node (lf 13356032135) (lf 1117004865827602467) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 918836584605384762) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 135250735710316) (lf 16174948497) (lf 16174948497)) (node (lf 3162391) (lf 9076680874462378754074) (lf 3162391) (lf 3162391))) (node (node (lf 9346855575561) (lf 9298275985030361579536) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622837) (lf 141300398063624) (lf 16711622837) (lf 16711622837)) (node (lf 16443547813) (lf 137447141638152) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 8560199086184591867974) (lf 3293509) (lf 3293509))) (node (node (lf 846764701413228684) (lf 9297996768450533867548) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564849) (lf 91270269943828) (lf 1564849) (lf 1564849)) (node (lf 140753663492304) (lf 9076473702282449567758) (lf 140753663492304) (lf 140753663492304)) (lf 3375481)) (node (node (lf 100617059360903) (lf 9298077839840896450600) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556839325892) (lf 141298250907684) (lf 127556839325892) (lf 127556839325892)) (node (lf 114852675792889672658288700) (lf 1044942872669356052) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1116978477548462108))) (node (node (node (lf 42333143932939) (lf 1135039055815114787) (lf 42333143932939) (lf 42333143932939)) (node (lf 12483739828) (lf 9371873840927309676616) (lf 12483739828) (lf 12483739828)) (node (lf 67626206978123) (lf 1125976880843948040) (lf 67626206978123) (lf 67626206978123)) (node (lf 3490079) (lf 1125984577426128922) (lf 3490079) (lf 3490079))) (node (node (lf 1237015) (lf 7379454317788934766616) (lf 1237015) (lf 1237015)) (node (lf 2056379) (lf 725162012774154252) (lf 2056379) (lf 2056379)) (node (lf 1621357445551554600) (lf 7453160222693544607756) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342667) (lf 9224480033421971603530) (lf 3342667) (lf 3342667))) (node (node (lf 86441664369572614550798350) (lf 6862963501421172195358) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 614467) (lf 747686058896179222) (lf 614467) (lf 614467)) (node (lf 16980549813) (lf 9002749776382260445198) (lf 16980549813) (lf 16980549813)) (lf 3359103)) (node (node (lf 89464347826477860678582308) (lf 7600977387255553949740) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 42336231399437) (lf 91270270517286) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153061709118423230) (lf 137447141638164) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 1134993975837745182))) (node (node (node (lf 112711552966797) (lf 5829873768000938803216) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 1080977167783510094) (lf 1499191) (lf 1499191)) (node (lf 6375989279) (lf 82470620020744) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 9002920925262728740900) (lf 3457321) (lf 3457321))) (node (node (lf 10738671766) (lf 9372080980121890029592) (lf 10738671766) (lf 10738671766)) (node (lf 16980091067) (lf 1157560353560641548) (lf 16980091067) (lf 16980091067)) (node (lf 9150666052578913616040) (lf 8560036924712169029644) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260771)) (node (node (lf 303139) (lf 900806792933081118) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1157562553255018518) (lf 1630279) (lf 1630279)) (node (lf 2039929) (lf 7453376396575170412558) (lf 2039929) (lf 2039929)) (lf 927820693310300176)) (node (node (lf 12483674284) (lf 9150485876150976970798) (lf 12483674284) (lf 12483674284)) (node (lf 5302214727) (lf 1098986072023400516) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 8560199059796312801302) (lf 3252619) (lf 3252619)) (lf 1135001672419213347))) (node (node (node (lf 9961593105864873598986) (lf 7379481334988652527632) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515577) (lf 17247248392) (lf 1515577) (lf 1515577)) (node (lf 2105567) (lf 909818389160312840) (lf 2105567) (lf 2105567)) (node (lf 3424567) (lf 9224281855247157641254) (lf 3424567) (lf 3424567))) (node (node (lf 102265185861787) (lf 7379454319987958022172) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341855) (lf 1157533965415399438) (lf 8523341855) (lf 8523341855)) (node (lf 13429788193594314407980) (lf 9224281840953506480140) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3408241)) (node (node (lf 810742502202318980) (lf 9150368779262130241576) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 48933166964805) (lf 1157559254988521498) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727731871803) (lf 9224480000436622770190) (lf 68727731871803) (lf 68727731871803)) (lf 83568923795480)) (node (node (lf 4228243471) (lf 8855355988668131672116) (lf 4228243471) (lf 4228243471)) (node (lf 5436465169) (lf 1157562556476244038) (lf 5436465169) (lf 5436465169)) (node (lf 3178765) (lf 8560027925209495666714) (lf 3178765) (lf 3178765)) (lf 927841584031490102))))) (node (node (node (node (node (lf 1106053) (lf 102260621729850) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 8855337975369133785142) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 1157560357721391178) (lf 5436416017) (lf 5436416017)) (node (lf 3293455) (lf 7231871359099246788634) (lf 3293455) (lf 3293455))) (node (node (lf 113811198713999) (lf 7379517363785671557136) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 141296639508488) (lf 3825639449) (lf 3825639449)) (node (lf 2105553) (lf 1107993268392067080) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 9224471006431507546150) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 6862972507520915324956) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 88520216379406) (lf 12819292335) (lf 12819292335)) (node (lf 8523751471) (lf 891790796242714638) (lf 8523751471) (lf 8523751471)) (lf 3195253)) (node (node (lf 1368103) (lf 8855256902879259574312) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 747687708901818404) (lf 57729259986953) (lf 57729259986953)) (node (lf 140204713140411) (lf 909811792090447892) (lf 140204713140411) (lf 140204713140411)) (lf 1134990677303123992))) (node (node (node (lf 40134926082057) (lf 113255738097699) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702697) (lf 1080966172667232314) (lf 11879702697) (lf 11879702697)) (node (lf 1827015) (lf 1157560360539963508) (lf 1827015) (lf 1827015)) (node (lf 3326231) (lf 9002902905366661087258) (lf 3326231) (lf 3326231))) (node (node (lf 82209907429036952849072136) (lf 7379400274593406222360) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1414164371881811994) (lf 127554154201096) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 15638257831) (lf 7453124193896525578252) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 1098987168515063878) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 9371864809538799108124) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 111061479538708) (lf 1548449) (lf 1548449)) (node (lf 68727597867061) (lf 7305604285601620901902) (lf 68727597867061) (lf 68727597867061)) (lf 3506553)) (node (node (lf 1035923583082487942) (lf 1080956277062582312) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 43435877294091) (lf 1125990074983677985) (lf 43435877294091) (lf 43435877294091)) (node (lf 9445872513900345000124) (lf 1098987168514752532) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 810734797835231262))) (node (node (node (lf 9887652997286160605194) (lf 1135043453861691459) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 64324987297813) (lf 9372062992111659581512) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369933) (lf 909805195020582920) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 7453232293481722200100) (lf 3309861) (lf 3309861))) (node (node (lf 100615582834823) (lf 7379517368183718068248) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094124061) (lf 747686058225090572) (lf 4094124061) (lf 4094124061)) (node (lf 136904835899561) (lf 7305604284502109274124) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 8855220868584682405918) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178125984538690) (lf 909815645481811990) (lf 178125984538690) (lf 178125984538690)) (node (lf 1684415537923153974) (lf 7453232281387094294542) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 684626312694005776)) (node (node (lf 128104447402149) (lf 9372026947921477763116) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 1157560355305472038) (lf 114912724082885) (lf 114912724082885)) (node (lf 1056889) (lf 7231862349700968775702) (lf 1056889) (lf 1056889)) (lf 918826688060915747))) (node (node (node (lf 918828892453707908) (lf 7526974222785304559632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407757334) (lf 9298239990318203011150) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17114587343) (lf 891797393312530440) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 9224480012531250675748) (lf 3457325) (lf 3457325))) (node (node (lf 17044376608779) (lf 6715326497336932417564) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091053) (lf 725162012908371982) (lf 16980091053) (lf 16980091053)) (node (lf 876619) (lf 7305793435686459179020) (lf 876619) (lf 876619)) (lf 3342697)) (node (node (lf 1315075283132653602) (lf 1116979577060278302) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 13893181639) (lf 882794047985975322) (lf 13893181639) (lf 13893181639)) (node (lf 136905775554793) (lf 909805197302775822) (lf 136905775554793) (lf 136905775554793)) (lf 1143993478645309456)) (node (node (lf 59926403915789) (lf 8855364992568851546158) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300615) (lf 909835987185123398) (lf 114912858300615) (lf 114912858300615)) (node (lf 3350935) (lf 9076843001849941131286) (lf 3350935) (lf 3350935)) (lf 927837185984978990)))) (node (node (node (node (lf 13221798021) (lf 1117002666804314179) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 9371873831031705026614) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 1099005863232700520) (lf 16174948559) (lf 16174948559)) (node (lf 3490065) (lf 747682207786909722) (lf 3490065) (lf 3490065))) (node (node (lf 113811198828687) (lf 900799096351686672) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639513) (lf 17247141896) (lf 8120639513) (lf 8120639513)) (node (lf 194620672196642) (lf 111057922768904) (lf 194620672196642) (lf 194620672196642)) (node (lf 3473729) (lf 909834884116725828) (lf 3473729) (lf 3473729))) (node (node (lf 33537051025421) (lf 6863008536317934354460) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 1157560353694859278) (lf 17114325167) (lf 17114325167)) (node (lf 1648386740367212590) (lf 6051207674188580175886) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3162487)) (node (node (lf 1324087979945549858) (lf 837761895707918376) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 99135754527527676485861384) (lf 1157532867380150308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16913490106) (lf 909817289648668692) (lf 16913490106) (lf 16913490106)) (lf 756690503801831452))) (node (node (node (lf 1812045835) (lf 1144027563506122819) (lf 1812045835) (lf 1812045835)) (node (lf 11879686289) (lf 9150666026733141884986) (lf 11879686289) (lf 11879686289)) (node (lf 1630359) (lf 639588113840177160) (lf 1630359) (lf 1630359)) (node (lf 3490073) (lf 909811794372542490) (lf 3490073) (lf 3490073))) (node (node (lf 7674638256168252850316) (lf 6420178589958019465240) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107355) (lf 134151224066056) (lf 12685107355) (lf 12685107355)) (node (lf 1108013067185733798) (lf 747674506507747340) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457353) (lf 9003056054142271029322) (lf 3457353) (lf 3457353))) (node (node (lf 34636696870927) (lf 1144000075715526684) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 10805411860) (lf 2105529) (lf 2105529)) (node (lf 204517485223988) (lf 9002704740385986658318) (lf 204517485223988) (lf 204517485223988)) (lf 3244411)) (node (node (lf 22542605918217) (lf 9298275998224501112872) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 882796797234806822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523833463) (lf 1098989367538040852) (lf 8523833463) (lf 8523833463)) (lf 918821190502998046))) (node (node (node (lf 95117487743109) (lf 5829855753602429288464) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 9371873843126332932172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810589) (lf 1125977980355592200) (lf 1810589) (lf 1810589)) (node (lf 3227943) (lf 8560172045895129923620) (lf 3227943) (lf 3227943))) (node (node (lf 819742003801809030) (lf 900803494398197784) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8389107765) (lf 909815644810723340) (lf 8389107765) (lf 8389107765)) (node (lf 132506789159081) (lf 9076491715581447454732) (lf 132506789159081) (lf 132506789159081)) (lf 3473761)) (node (node (lf 270365) (lf 819741999640264734) (lf 270365) (lf 270365)) (node (lf 15369576645) (lf 88520753250326) (lf 15369576645) (lf 15369576645)) (node (lf 140204444672183) (lf 9076545759876487626766) (lf 140204444672183) (lf 140204444672183)) (lf 711647910458277904)) (node (node (lf 8560118009301034123428) (lf 7600878309163263246382) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280989769924) (lf 1157533969039278148) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105593) (lf 9076536757075279380502) (lf 2105593) (lf 2105593)) (lf 1116985074618228776))) (node (node (node (lf 25839664226315) (lf 7379409277394614468624) (lf 25839664226315) (lf 25839664226315)) (node (lf 101717107859607) (lf 9372081009808703979598) (lf 101717107859607) (lf 101717107859607)) (node (lf 778329) (lf 1098962979258581000) (lf 778329) (lf 778329)) (node (lf 3440943) (lf 9076680881059448520742) (lf 3440943) (lf 3440943))) (node (node (lf 50031738724379) (lf 7600770212876601507868) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 738678859104550926) (lf 4228341791) (lf 4228341791)) (node (lf 68726792478765) (lf 891789699281633292) (lf 68726792478765) (lf 68726792478765)) (lf 3309933)) (node (node (lf 95119098552453) (lf 9298239963929923944478) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512007) (lf 909815645750247450) (lf 13490512007) (lf 13490512007)) (node (lf 1153058410315284664) (lf 1044913186124136462) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 711652306357305368)) (node (node (lf 11879686285) (lf 9150666020136072118318) (lf 11879686285) (lf 11879686285)) (node (lf 122609439662223) (lf 108862456561734) (lf 122609439662223) (lf 122609439662223)) (node (lf 3514795) (lf 1125982378402873366) (lf 3514795) (lf 3514795)) (lf 1144009971319816227)))) (node (node (node (node (lf 13355835527) (lf 112156226453571) (lf 13355835527) (lf 13355835527)) (node (lf 7583703087) (lf 9372080996614564446262) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 1157562558757945448) (lf 14027432081) (lf 14027432081)) (node (lf 3277077) (lf 7305793443383040573466) (lf 3277077) (lf 3277077))) (node (node (lf 927837191354318991) (lf 9371864802941729341456) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622839) (lf 91270269943816) (lf 16711622839) (lf 16711622839)) (node (lf 15638241477) (lf 1108013059601661960) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 9076843027138708570180) (lf 3178821) (lf 3178821))) (node (node (lf 85837127663781805736230924) (lf 837755298638151708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 88521021014036) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 7584194665) (lf 8559964868217642598414) (lf 7584194665) (lf 7584194665)) (lf 3277175)) (node (node (lf 127005338443943) (lf 900812290491220008) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 1044925284308811812) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727329366109) (lf 1107976775717404692) (lf 68727329366109) (lf 68727329366109)) (lf 900805692213452828))) (node (node (node (lf 5033385995) (lf 138546787336259) (lf 5033385995) (lf 5033385995)) (node (lf 16174686353) (lf 927851480441536584) (lf 16174686353) (lf 16174686353)) (node (lf 8120901705) (lf 1044912086343319560) (lf 8120901705) (lf 8120901705)) (node (lf 3391773) (lf 9076843004048964386842) (lf 3391773) (lf 3391773))) (node (node (lf 151734483877909) (lf 711652310048292888) (lf 151734483877909) (lf 151734483877909)) (node (lf 16845889723) (lf 725157614727577612) (lf 16845889723) (lf 16845889723)) (node (lf 62129453998121) (lf 1107962482066096140) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195211) (lf 1126010965705195594) (lf 3195211) (lf 3195211))) (node (node (lf 52228882882575) (lf 9372080982320913285148) (lf 52228882882575) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 725164212468531222) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712114357) (lf 7305649321597894688782) (lf 16712114357) (lf 16712114357)) (lf 3473789)) (node (node (lf 57727112241161) (lf 7527109346167288709164) (lf 57727112241161) (lf 57727112241161)) (node (lf 1687755) (lf 1157536166049300518) (lf 1687755) (lf 1687755)) (node (lf 1153061709118619870) (lf 1126027458379579412) (lf 1153061709118619870) (lf 1153061709118619870)) (lf 1080950779503992862))) (node (node (node (lf 95118293049477) (lf 7600743184681767469072) (lf 95118293049477) (lf 95118293049477)) (node (lf 16443220149) (lf 9372026965513663807564) (lf 16443220149) (lf 16443220149)) (node (lf 6376087631) (lf 111055640625160) (lf 6376087631) (lf 6376087631)) (node (lf 3375401) (lf 9224263839749136498724) (lf 3375401) (lf 3375401))) (node (node (lf 84628054252200188107210772) (lf 9298077831044803428376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 88520082161676) (lf 12685107381) (lf 12685107381)) (node (lf 8855486620552901755048) (lf 9076536751577721241612) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162467)) (node (node (lf 1319069) (lf 9150422816960100646942) (lf 1319069) (lf 1319069)) (node (lf 13758931077) (lf 1107974029086474262) (lf 13758931077) (lf 13758931077)) (node (lf 17114783927) (lf 8560172033800502018062) (lf 17114783927) (lf 17114783927)) (lf 819734301515366416)) (node (node (lf 1044936280432255140) (lf 9371783754641110941742) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 990904631520952460) (lf 1157552660737228868) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3195139) (lf 9076680872263355498518) (lf 3195139) (lf 3195139)) (lf 94564040146979))) (node (node (node (lf 43433863667727) (lf 756683908275568656) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577388711) (lf 9372063014101892137072) (lf 16577388711) (lf 16577388711)) (node (lf 106390194915959185433296928) (lf 909817289648668680) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424565) (lf 909818391442309158) (lf 3424565) (lf 3424565))) (node (node (lf 10404369013426366930954) (lf 9297870667660967264284) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341879) (lf 882794047180668942) (lf 8523341879) (lf 8523341879)) (node (lf 62129722466349) (lf 909804097791148044) (lf 62129722466349) (lf 62129722466349)) (lf 3285391)) (node (node (lf 125905424130181) (lf 7600842277067709333544) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035941177416278150) (lf 88521021685786) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69827377979499) (lf 1107963581578444814) (lf 69827377979499) (lf 69827377979499)) (lf 900803493190197272)) (node (node (lf 846773498580074636) (lf 9372080992216517935150) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999913480378728590) (lf 1107994370789785670) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 3211529) (lf 7231862351899992031258) (lf 3211529) (lf 3211529)) (lf 98962086723619)))) (node (node (node (node (lf 891803995751956615) (lf 1135019264605519907) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3288670225) (lf 9371864826031473524794) (lf 3288670225) (lf 3288670225)) (node (lf 1810629) (lf 141303753916524) (lf 1810629) (lf 1810629)) (node (lf 3211543) (lf 9224254827052323602458) (lf 3211543) (lf 3211543))) (node (node (lf 26939175854093) (lf 9372080975723843518480) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416524441) (lf 108862456250376) (lf 12416524441) (lf 12416524441)) (node (lf 15369543845) (lf 5534662810227242549260) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 909835983628353606) (lf 3342661) (lf 3342661))) (node (node (lf 990879889489084556) (lf 9371783744745506291740) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564833) (lf 141298384551956) (lf 1564833) (lf 1564833)) (node (lf 140753663492272) (lf 9224047654872394416142) (lf 140753663492272) (lf 140753663492272)) (lf 3408249)) (node (node (lf 127005875364007) (lf 9371864816135868874792) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557309112518) (lf 1098968479837356068) (lf 127557309112518) (lf 127557309112518)) (node (lf 114852675792889672121417788) (lf 1098986069003108372) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1134992876326117404))) (node (node (node (lf 24740957921293) (lf 1135039055815114819) (lf 24740957921293) (lf 24740957921293)) (node (lf 1491124) (lf 1080973869248626760) (lf 1491124) (lf 1491124)) (node (lf 67626072629275) (lf 693632409685573640) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178789) (lf 9076897047244492931098) (lf 3178789) (lf 3178789))) (node (node (lf 30238650343447) (lf 756688306322079768) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845856923) (lf 725164211797442572) (lf 16845856923) (lf 16845856923)) (node (lf 1621361843598065704) (lf 8559964867118130970636) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391821)) (node (node (lf 86441664369572614550765582) (lf 774706003366477854) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 1157516373765963798) (lf 1613893) (lf 1613893)) (node (lf 1135043461982748852) (lf 9076536752677232869390) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3383707)) (node (node (lf 89464347826477860678582280) (lf 918828888023990316) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 141298385125414) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153061708849987774) (lf 1126034055449444372) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 1134993975838007326))) (node (node (node (lf 774704907479523460) (lf 6198808649475800924176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 34638307581975) (lf 1117005965339344974) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523603999) (lf 1125982378402168840) (lf 8523603999) (lf 8523603999)) (node (lf 3506473) (lf 9076707901557701165092) (lf 3506473) (lf 3506473))) (node (node (lf 101165808427158) (lf 6198817663272125448220) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685058221) (lf 1125988426924900364) (lf 12685058221) (lf 12685058221)) (node (lf 893035) (lf 747674511205515276) (lf 893035) (lf 893035)) (lf 3309923)) (node (node (lf 319523) (lf 9371864810638310735902) (lf 319523) (lf 319523)) (node (lf 1468216364308684866) (lf 738678859909857306) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 66528440393833) (lf 8560181040999756775438) (lf 66528440393833) (lf 66528440393833)) (lf 79170877284368)) (node (node (lf 1425580) (lf 8855355985369596788782) (lf 1425580) (lf 1425580)) (node (lf 43435743043599) (lf 1157559257807093828) (lf 43435743043599) (lf 43435743043599)) (node (lf 3260675) (lf 909809595349286934) (lf 3260675) (lf 3260675)) (lf 1135001672419401772))) (node (node (node (lf 87420906365063) (lf 7600842263873569800208) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825655849) (lf 10805583880) (lf 3825655849) (lf 3825655849)) (node (lf 1826977) (lf 1098969576328445960) (lf 1826977) (lf 1826977)) (node (lf 3473719) (lf 9076843010646034153510) (lf 3473719) (lf 3473719))) (node (node (lf 10604478619) (lf 756690505345335324) (lf 10604478619) (lf 10604478619)) (node (lf 12819325111) (lf 909815644944941070) (lf 12819325111) (lf 12819325111)) (node (lf 13429734148749316948012) (lf 9076842996352382992396) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3441009)) (node (node (lf 1026919682631073957) (lf 9297942731852075089960) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259987013) (lf 1157560354500165658) (lf 57729259987013) (lf 57729259987013)) (node (lf 69827243499579) (lf 882787994900283412) (lf 69827243499579) (lf 69827243499579)) (lf 83568924057624)) (node (node (lf 11142112670088899641358) (lf 9371864822732938641460) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448841) (lf 1157552661139882058) (lf 5436448841) (lf 5436448841)) (node (lf 3244301) (lf 738675008532152346) (lf 3244301) (lf 3244301)) (lf 100061598367779))))))
set_option maxRecDepth 524288 in
private def p26094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173c50a8085141612cc21b85cd142e17047c7895109e6222402a8a0c862b172c2e88a130b9a285c2e78a15010a282c2598c0d09e6283427a89b50a4a10dc18a803900aa017444489131f16254218ac5cb0ba2284c2e78a15010a282c2598b2d0b9a285c60684f5136a120c19a8333065207dc09289131f3e05842e585d11426173c50a8085141612cc21b85c1051e02d42b289f90e4a05b42f6898b0cba088401381c0810b121c042839f09623e5419f85cb0ba2284c7cc8a0d0802173450b84f3088e173c50a85c1065e0ca47cb8039078a1afc36085e90bda1bf439b851b062a087411085a1136a262c29285271f0902167ca8351067e172c2e88a130b9a285c7cc8a0d09e62a0c20084470b9e28542e08333065e0e4c1b78c0d096a262c0eb81d5095a06ac7cb8039078a3e8435f85e90d9611dc0428a0f83e6018a042c5cb090e0cd419980b1010e02145074f978b963e645068487066a0ccc0598f9711113e567ca84870736172c2e88a130b9a285c7cc8a0d09e60cd41978b3101c62324068842f16a13e662e885cf090e120c7cc834907423bec7d2c4d5092a10927ccc48706660cbc7cc84b107420e7c0ea834d003a00227cccf99181a3e8e26484c309253e761a484249f33172c2e88a130b9a285c243848309ea3e744da8f8911120d241ec83a10072017425889131f423e644a84fa18b96173c7d08a1492a317342e58a1705aa11242e88a130812088c0a985cf142a170419a85650e3e1c842f485eb0c6e182c3668115014a11dc072813100d63d844a84f958b96174450985cd142e121c7ca84b1155a0e84279834914193e5e2e585d11426173450b84f315b201047bb8912827302f42e685cb142e170423e83350642112416a8477022a0c5c09c80e5028a25427cac5cb0b9e28542e88a130b9a285c2438483155a13d427989b5141a3e747cb83d90072015402e88891226054c111844905aa3e4c30485e90c6e045408b8f951f4310ec7cfcf7911913e762e585cf142a3e2e19a832f051e3e2a7c9c03900aa22240a98f929f373b8c3504f998a4a10927cbc5cb0ba2284c2e68a17069228342798aac9f2b03942e585cf142a174450985cd142e17042438483066a0ca421281210a4a244c2b28f8f02121c8427a84f30bd626d4506860b07b2015444482231f2710240544f91859e16827c7c2d5089215942d0871f1f1b1cd43994f8b81c623227c4c487066a0ccc02a80b29f0f191c34ec6c70d393e164fc816d04b518c62f886309f07112416a8114941f283c22e89509f030d0c7bfc48f0d2e3df639586d69ef70aec1214f79866a0cbc0714f7789060cd41948124857f0afc1214f75867a00d41d54f7387ba2ff27b8c49d1ddd3dbe0a080fe9edb121c00683a08c97192c2fac72b0be93dae78281909e2f195478b83629ed3091c0b54f67845a05b47aa4f65845a05b40e64f5b88263d6a7b1c47d07f13d86190847d028d3d7e0ab81209ebb11dc2da873d0d9122be03a8073115d3d6e1a4839a8a47174420c852295972b2456583369eb317442914b1b96362c6419b48b5916a01c4462468b8d160c5a7abc5170a213d560e681d7094e06aa7a9c16d03ad007e00f855a9ea30dac0044f4f8be21b527a6c5eb0e413d2e39a86648da3055c229805d024517be2f786d108ed1b0e22384f903d60f1433486d30d851cf639f873c8c3f1cb430f4f498e6a19d27a3c1d5003a0e7a319c7150c653d165c78b8d066d3d0e15b8f4184e2090a79fc4d10ae53cf611682df02da2b165628ac3066d2ea65d48bad066d19de08b824f0c721c8c33b4f3b894e124a79cc2df045a0cda79bc49f079d050e0aa81429e6b2c7458f83369d9b189c766848e9e6705640704f3182aa0c0c0a1401f895612a400f80088c0b1c5430246818e7e1a02797c2bd03c53cb61d283c29e571c543974f2983e6017a793c49d09251ba639586e89e4b3c140c64f238db2123a790c6510c471bdc3114f1f8ba217342e589f713e613cc4f1499386660ca4007800d03ed02be24383350666015405749918ba2173c4c9898d0966264278ec6c70d513c6e77a864a8bcf179c32a4f198caa0d9478bc5e70d55180e39686029e2b1aa436386528bbf177c0024a118ba2173c25b84b914211ae638a86b89e270d1c788c6970baa174e2e980049e1f137c24746498bce192276ec0051dba05aa309c72b0c253c360d681809e1700bc08480f69e07057c7814f09841a078a783c48f0db217640f1864d03f20642782c48f0c9a1cb436c4f0383f60642780c5cd0b96162e15e858a9dff139c26f8c029dfb00340044efb892217442e78487094a0e6c26e4ef98906003c2124ef7821202ea36ec6dd091d3bd6395863e8bbb057c2ee45fd8e5617f2779c33d09c61772778cecb0d713bbe2e785cd04b214fa776cee9075d1aee36386ba9dd7005c00445dd875a1ae42ee85db8bb60012774ced10d713b9e76986b69dcb1ad4771c72b0d2d3b8619e848e9db33b6432645e3891e1b7c2f0c5e30bc2001276fc01300113b7631f872b0ba53b6e1b286a31db317642ebc5d700093b5e24783651dab1b64769c72d0d453b462ee8ecf8db6123a4e6c5cf0b9a27344f4852713d52976531850714b93b362f386e09d971c5436d4ec98e5a1932763c33b067a2fa2762c15f03213b0e13b8ec18956156a75fc3670731) (q (ReplayFast.packedGroup 6 0x1704204851b0e0217b4367868f0dfe17ac3908b091506173c52c85cd14b611f4197832116a23ccc0a488d912be10ec1478137026a159423b859b062d1756026813b0ba2172c52b85cd14b60ca419981f71386175444b86ad1eee249a331c1cd177e06bc4cf404d8276172c2e68a5b0ba2295c1998329009a198c0fb89c309ea2ab2331c04d03fa12c409d85cf0b9629642e68a5b0ba2295c2e08335065e00e44898aad14fa038c27a88d9138610ec147804f0aca225c3948223081202a42f8c5f10c2101360fe84b10276173c2e58a590b9a296c2e88a570b820cd419783290dfa038c46c843b051e198c44b804f009a270c49384f516623e3c05a85251191198e2e58335065e038c46c81fd066604ec331899f039a129c0118a350992124a37ec32f066604ec2e58663133e073400385cd14b6174452b848709060cd419481f70166270c44b84f515b200fc04e89271612048c10481db01f60242331c5cb090e0cd4199832f0cc602cc4c546638b9e172c52c828d035a07f4258813b0b9a296c2e88a570b820cd41978329001a038c77d88d909aa10ec0108495112e096c027804d13fe270c493852709ea3e3a0fec13b0b9e172c52c85d114ae0ccc19481fd03ee198c4cf84b50dfa3db40278a351552009444b46fd8b9e172c52c85d114ae198c4cf84b5165a04ec5cc80091ef2236437e8b4d01a22aa237ec019177606bc554467780422aa2331c13b0cb30ccc19781d683fb04ec2e585cf14b2173452d85d114ae0ccc19789c309ea303425a81d7133d04ee2e585cf14b2173452d85d114ae07f4005813b133e12d432c89c3030213d424c8c0c8cb307cc0fe44c39daa123a236c5e90cea092a0f5c5cf0b9a14fa09dc1fd0016172c2e78a590b9a296c2e88a57090e0cd4199832f0276149c4ff816d138613d455680e316622364068806300122d4400980b0827707f4005803902c2173c2e58a590b9a296c19a832f0986225c09d892700ce112416a816d13fe0a240f580b50df907ae0a786768277121c1998335016201ac0fe803902c2172c2e68a5b0ba2295c2e08483065e0ca402989c3043a13d41698a83155a07ac33186670be617b431d873701c62cc409085a111b20344072846d16a204ec0a0895e8987026c0fe800b141d07f62e785cb14b2174452b8483066a0cbc19481fd096a267c261816d13fe049449380e311b202d428b8b308bb3121c199832f1e8d13ae00e81d48987172c2e88a570baa225c2e68a5b09060cd419489c309ea2b6401f84ea83fb172c2418335065207f426184eb824a249a0fec5cb0b9a296c243833506660cbc4cf81fd0166038c44b88d900422ab47808595156907f650985cf0b9629644cf828d09d605842e585cd14b60ca42418335024a249c16a8449029e0cbc2ea889712a217442e58a57081208842e68a5b0b820ccc19081c10cb2196c2f485eb0e66182c34685a1014e0c5c03581fd041a3c7a2eac487066a0ccc05944c38b96130c4ff85cd14b6174452b8487066a0ccc0b68173138602cc356889689d712642e885cf094e071c26a44c38b9e172c52c85cd14b6149c2618f711835130e7b885cb0ba2295c2e68a5b09d6173c52c8289059e149c1228a130932058441188250b82092c33a85e90e3e159421b8a351df2123c0c184c30db2176435186d70baa1a5c2e785cb14b2173452d85271426126441285d109a60de41a18bdf06c60e4c5fa4a138b96173452d8c0d1ee22836608859514173c0460b49f98dae123a4dac48f1de20eaa4c5c89712a3008437e49138b9e172c52c85cd14b60cbc19485250a4e232612d89fe9113278c03a8a4e8dfb038c46c46c1802a02c2357ca1f0afa2942356c10703ca13d401f806915b1137626e849109b519862568c1f04c22efa304caa1153a0dfc55444058e061aba200c00b00110c561998085865e075202ec5d10b9e17342e585c10906285c5098a15010a282c202843709660c5402e89b5043a13d428d86ff0bd61ab42008139071d100620080390b963de446480851416121c19a8333004602cc44444018b9617445098085141610142e78a150966173450b805d136a13d42e0821d0a361bf42f48665062a306c29389f905a60cbc19481eb078b058412d405d8b960c542e88a130b9e28540428a0b0966173450b832f06520f1429389f900ba28342798c0d04b617442e7817b02da137209cc33f084901762e585cf142a3de4464828f02a2021450584370ba2284c20284010cc200e402e8055122622241118f930c12182c30685e90bd617b431b862b0d1e1b3c09c80d88cc310042e585cf142a173450b83c50a4e27e47bc88c9051e17445098085141612cc21b8405090e120c199832907b207dc19f816102da0e3c4c586b3044207042f88660878b172c2e78a151ef2232414783150ba2284c0428a0b096610dc20285cd142e17042438483183615942798725141a17b43578401071e0f1419f83d88803172c7bc88c9010a282c0118f8911110c562e585d11426173c50a8085141612cc21b84050b9a285c2e08525062a26d410e84f50a361bfc2f587211f16159218ac315092a173c2e685d1010a134c29f84a709ba0cbc7b243c58072172c2e88a130b9e28540428a0b096610dc20285c1051e159439085eb078a0544305891300a6222411180a8878b00e42e585d11426) (ReplayFast.packedGroup 6 0x3ec217814481f7172c2e88f7911b6054401c85cd14f2039407d8f831265048604085cb0b9e174453b8f7911b60a3c0a885cd14f2170411c8193146227cc16482ed062e0854108889b009e271a045c00d1ef217442e7848702763db41cd84a5092a1352044cf7100aa3de42e785cd06660cbc29f849500123db40eb813a81071a3418b408180aa00242e88f790b9e121c2418333065e002c00681cd02763db41cd84a51f4901fe24b84d280ab172c2e880890116005c0098081010629a403f8b4507ba2d240ef8055076501fe2e585d101123de446d808b00fe25c40418a6908ba02044f982f9002e00544f184b1002601ac2e78a77051e10ec0a880390b9a29e42e08483066a0ca44e180bf0a8201742b1871d0e3e17cc2f4863b0c6e04f40728121126611240748117146202d411c8a008117121c19a83330161022614185cb0ba2226c7bc88db0cca0224521802301162a2c55085d10b96121c23e83f907ca29a2045c5d10b9e0ccc1978013002a0c540e689c30932128c26940898506093c2e585d11136173c53b8f7911b60a3c21d81510b9a29e42e08483066a0cbc19485d90962111c0358013002a022c53483fd12be27cc044897108ba17b4189821b138e3d945008527016a1594499871d024217cc07288968bdb172c2e785d114ee3de446d828f0876054401c85c1065e0c84052860b0bda17ac17a860c92bf172c2e785d114ee3de446d828f0876054401c85c1065e0c8410a80a50c1617b42f582f30c1b1c8402e85630a8209ea045c447002a01ac14185d90962172c2e88f7911b6226c33281510072022c046897113e60be410a85ed014a100c7ad804c8bdb172c2e785d114ee0a3c21d81510b9a29e42e0832f0c1618342f585ed0e421a3c2b283170a4e0b4c5008f65138d111e2e585d11ef2236c33284870736257c7b182830b96174444d85cf14ee3de446d843b02a200e42e68a790b8229a450989f300ea085457e80a507c60f743068b010bda0f2c367804d088e11da509c3330642262e0ca820c8ccb17442e5847d066a0c8400d80170292262c4b842838b96174444d80071ef2236c0a88039135a008410f813b050617ac30580a901460ff40358a691ea2257a141c0210b96173c2e88a77051e10ec0a885c1090e18ac39080d9017a0a0c1cf84b10ac615044e14283800e17442e5847d066a0c847a8801714d22a2c0a4807312e1093e2e585d11136093c141840307fa101c0268a691486001c7a8848708fa0e6c1e583f0849f172c2e88f7911b6086c4e3824f151d0a0e2e585d11136001c2e78a771ef2236c147843b0072120c199832f141e008c0108a43135a17642588a15039a093c4e38063050614947ce42838b9a172c2e88a7905a605842e78a771ef2236c147843b007217042b2871f0bd219940f4424f865e0ccc2e585d1004226b450a81cd02c2008c52185d90962173c53b828f0876173453c85c114263d9450085270506093a50ac5d10b9611f419a8321002a00640ca8ae5029227cc0388970942717342e585d114f2120c19a832f06520b5416782c91266280451881211eca03ec00a819512e22b9403889f2941f054406d80a913ff18ac391860a93c7121c199832f03aa0e7c09d49c388fa10d24cfc43f14e5262e2e885cb090e0cd4199837306de29a40588a431136008c0398a8a92bf172c2e8848706660cd4058889b08fa0ff4203840314d2290c02683f307960e6a4a8c73f0cf1249e19a832f01bd18be369862e8ceb12dc33a491397da0f745ff4701802a002208bc2d5022d18262938f9083fb07f43048bcf070e2f5a356c5d10b961ab425987008d5b17442e586ad148519de25a867691b318ac39186cc919317b430648978c7604f2444c73f0c751cde2e885cd0b9625cc27989708e231cb4388459b893a14fa0fec609071207f209ac5d10b9a172c09a859b14f11cce059889a8e0312e44d646ff893a060a09bc9b3096604da37ec38913311b065f083bb180d1ab625a89988ceb009455446638b9a172c2e78a7b0ba229e424383a1149212cc0118aa88b3713dc4e4424d8b9a172c2e88a79090e0cd419980b10102020c4fb850914dd04d62e885cb026907f61c08bec827717442e784dd0b9629dc46d89ad148612e409bc027155104d627984f9138d031e2e885cf090e0ccc19781cd0736129c269404d809a093429285d5007207f4258813b0b9e172c52c85d114ae1704243847d06660cbc09b8f7911b2054421d85650e4217ac30580c70b36225c1118409014a01ac0e6801d032a0fe444440c7826e07f412684950ba2173419985cf065e0c8426a84a7094614fc063827b0472004c78440c7865209342e781fd0b9a17442e58a57133e088452c84b10a4a01342e08f7911b210ec2b287210bd61a340a88a5b026a13d44e18483066a017412181d90576278c09082f3124e0b5418b404d809a031c004424d8276172c2e68a5b065207f425885cf14b217042418335065e3de412d88d913fe090421d828f0576093409080b5124d166e243833506660cbc36081cc849b149c167824d0507159433a87350e3d031e2e785cb14b20cbc147828311b201740638f328a3700640044135826a04de0268008826b04dc00c8015026904de556813b173a172c199832f0cc504d60fe84b10ba2172c52b848706660cd405888970446))) (q (ReplayFast.packedGroup 6 0x17342e5836b02762cb4007800900263de45548b4d01a223721b5c36b0b9a172c2e78a7b00aa121c259839f14910dae00f80170012003c1c741398412078a03fc5d10b9e129402bc39300fd007e02b8139003e0e4c1b5401f803e0e3e2e685cb0b9e29ec02a8333065e04ec25a81d7136504e600f85cd0b96173c53d8055149212cc09c813b826e30445cc85cd0b960cbc19483f28273173c02b85d1094a134c24b836a82270a340e0401f8b9a172c19a84870666007c058889e803f007c20085cb0b9a0cd419780e311ba058402b813700aa120c1948125027224dc05a8a03084a127c089803f0082272452d816d069226cc20185d882270cfc2e685cb0b9e29ec02a832f06422a1c1c78021149226cc1a48f3d0225015e00f800900ae172c2e6848706660cd4058889f065e038c46e836b001e17a409ccabb151e027457240698796018202bc5cd0b96015c01c848706660cd4058889f0b9e29ec02a832f01c6237409c836b067e0e3c524813b004226cc03485ea82772a2c09d8aa0871f10ec204822302a612cc01180a9071e17b630886950d6504e6006836a80af007c2e685cb0012003402c8057027227222f5cae502762c92034c1370b9a172c1978329126e02d4501834904b605b403445e9826e17342e5833509060cbc194812504b624dc05a8a028273172c2e68a5b00aa13dc09c8bda87e72cb412d8247140504ee2e685cb090e11f41f2813a827304dc241813886d704dc063413b87f229ba00fc5cd0b96007c5248335090e11f4199832f064202c444f813b003a006c070814911ba25cc0118a8b00e208344fb413b80aa17342e585cf14f6007c52484b3090e11f409d8b0517da0dac5ff83f307be29ba09dc4870666007c2e885cf08fa0c8426e83f9131617342e58a6f027601521b5c5cb0b9a121c19983350162227c02a85cf14f6007c52484b3000e2c1455485e903fa027424f835b07962b5200fc36b0b96173400f8a6e8bab1b4c307401f800e17342e580550b9e11f419983210a1227dc106819d0032007400f843486d7121c23e836b07f102961118409014904ee28489f6826f04ec2ea84a5026e124a2eac5d5090e108c1cd45d58b9e0cbc09d81370ba20ccc26e84d3094e3bbc0e6445d9eda0022126c4431e5904ee2e585cd02763de446e84230b9a172c19a848706660e843318a49113e07f400b80b08277172c2e6813b1406173c53d8055066a121c199832f0846038c1d088dd149212cc55480271366075c0b98008827704dc2e785cd048a14fa09bc49d092a04ec09b824d001104ee24d85cd0b960cd424183290276117409289c914b6044c0228936826f17342e585cf14f60154199832f1eda3de452488dd03ae04da126c495093a17342e585eb0baa093444f45eb8b9a172c24a849b090e0e640fe8a488243125409045e980aa17342e5848706660cbc0eb839f1366176633a8a488bab17342e585cf14f6015419a8333065e007400d81cf01c226cc33b88dc8227044c026445d890e120c1ec444786723e02201c5d10b9e129426a43c386ae0f62141c517177d093e24d849281030204497891f01e623e2040c08112b603ac51641eb8a2e2dd209dc333065212740fb413587da0eda040c0ef01d225aa02ac5d10b96120c19a832900aa02040928932822704d456c40a18d2e0d1a040c081020e040c15d8081810202f402a85d10b9a172c23e8335064205144b88a7301d6116c560813b11b602fc02e80a1016a28040898b8304721632089c5cd0b96174453c857d047228c2050c5cb0b9e174453b828f0876173453c82d50892053c02a85c1090e0cd419981130c6e17a431486cb01b611dc05087328277020405e89268243128c2494081824201542e885cb090e120c1ec808103d60d2452140818b96174402a8329066602040fb89c7090e0cd401f87328243020402a85d10b960ccc194804d03ee271c09a804515b1045e09a804c810302042f48637022e04842e585d1066a0cbc07188db016a2804243833300aa02cc44d8a43027607ac0b6803f138d045e2e585d1090e0ccc19a80550166226c2e68a790892053c2418117008217541ec83491486172c2e8848706660cd402a80b311360cbc0718a8f0046236a0f5c5cb0ba2121c199833500aa02cc44d832f150e008c07188da8243172c2e8848706660cd402a80b3113602042f486bf0c6e173453c82d50892053c090833f069201340208403022a0f0c780899f15c104862418f71084902062e685cb0ba229e416a814f00aa173c53b85c1090e120c19a83330c521c7c0408a011ef2236c21d828f01b202cc44d8021004626b452181eb02c205b44e3803f049e0e840908424849f086c19f8349009a100c36141eb8b820ccc197832904b6075c090c52509621592040c5cb0b9e174453b862901023de446d40818512053c21d80b501ad01560408055001103ee2e785cb1d85022e381865c81131c8c31540818b96173c2e88a771ef2236c005800d018e1494147843b0b820ccc197808b03ae12c42b287210bd61a3438e85f30cf212540f5808912e202040c3812100ba02fc17a8262818f120c212408980aa00240068483084a02247b885250b96173c2e88a771ef2236c147843b0b8211f419a8333065e0c84006808b03ae12c424a8565018e1c7c39085e90bd618dc34681210486) (q (ReplayFast.packedGroup 6 0xf62326c6d10a82023478086db17762f2c32685af06d21ab236dc1fb01191b462a084ae8d8b1bdc38b416b82ba05aa361c6f70e6119862e885cf12ee27a425a89e68c9b173c2e5866503f62eec5e38bcb0b5e015453684b5134918fe1f28bec8807173c201434d80d60c84199820d08fa121c1fc85d10b9e2eec308834d0d5a18ac28389868c5717442e7889a8c230f945da458b88fa121c046806b07f217342e583b706c227b44f589e5139a15e46144403925e250c4be84b312e90d861f083e517d102362e685cb0b160232047c33b06c1023604684ab094e100c5898b05161e16bc04780548807023425584ad08fa082400a81df0806183e13a843488070cbc11f8f6703450d0619d8339179d07f60b580df891e3df431f408d8b9a172c2c5808c811f145c584408d811a12a4252832f0642023c1b68375085e002413d823f03fa0d045e58c17185a037c5ae4341811a0db421784a9065e0c8413d8371076e129402e8c1316fe301c5ac88dd087e25e428b866080bb16bc02e86ad177609845a641fd86660cbc0b981ce81bf098446e408f86660c8415d81e30d860832046c5cd0b96162c4c0808f011a0aec2ac8242811b260404784a3062a1c7c1a08bfd176a2fb422084a317da1c7c2e88335065e0edc1da85590862225c307808d00122fc41ab80df164a145c20181fd11a1183e2e7861088831ab45b58bfd0b9e121c23e83f117d210fc4bc85050c5628da1a0c981011e128c38f83150a8217041a08c170d5a156446e82f70c1e0e8c493872112f2111422c84410b6a1b1436987408c1f2f2c0af898917050d061a089808b07003c0c0435f89ca165478785831e561b6a1a0c33b011e128c38f8315086219341db83b507b60ee430781f9011a00241ab81fd06be1a84352872b0e2a1a5c37a834109ca2f5c7ab8bda8c1f0ed41db83db064211f419a81450676128c2e7832903be1b44272893117760d9435287150dea257c35685070c1e25e2498c4e5076e0f6c4bd48978d5a225c46e464d811e128c38f83150c9a25fc48986ad0a0a25e42bc87208c9b2eec5b28bb7177e10fc28b89788c77145c5f84611926e250c497460f8ba2173428385790e4225bc49880eb16e90f0e19d8f191d890d362e885cb0c1d058e38a86f481431cac31f8166811f11f421a8013001212bc326808f17fa2fe42d7801f00aa0d345f8408f88fa10d400984af0c9a00240508163011e2f1c2d7801f00aa2efc1a6c34d022f13cc026408f8676004c3268009078607e40ec834d011e0ecc272811707ba0d9435287150dea144c2d78add0c22307a08bcc07180616bc08b408f83f2057c19d801307b6023c1b286a90d8e194c0c8825d11b10d362e885cf090e120c199832f07b20d3400781cd09b90f0e00481df06660ca44c981f702de3bea0b1c0130c9a0024199832903c209040bc81f6814311f421a8013095e1934004848709062f2c0af816305762e0c05081d90c760fc41e183b48c770edc6048f730c7519360048333065e3bf400581cd1df5028619d80130012121c23e864d07b60fc41b283b50d420ee41ab872b01422f92326c0130c9a26266048f73131119360ef83b31f1202520b1c15f067617442e78333065e0ca419081e103c6090c12081e503f20974122817903222ea4329864d0d8e1cb4354864106c6058c1bc81ad09b9262e5ba8bff09d200dc21f83ae931300dc48f4981890e11f4199832116262bf410683f903c60aec4c08aea930f12e453249818ba2172c1db8b0107ba10fc52e89e48e5f1614768872e92ff13944bdc15f06763b5a4bcc5d10b9e28fc53884b9134d24be2e885cf125d25c67878c2292c31ab42e885cf0e4215ec4c88a2f0972286a390c5d10b9e1734390495f926e250c28848978ba217340c48507135615e44d346ad8b9e172c02a86ad112e12dc5234943896a12dc4ee49378b9a172c4c0897f0af225e2499c0d1117924be4f7897b0972276a0a0c1410209249e28b8c22923f0cec76d48dd8ba2173c46e8a11140e12d450448dd8ba2173c4c389890966261246dcf05031d236619a832f113f038c067489b9342268c2598994912f173c2e586ad136122062d785128de71cb437947338dc2123a390ca75135612e4520471f890e0e7a38ec57f0afa007a361c32f0642090c082814104f51ace33c8a630af6298233cc5cd0b9628845128579144519de282888100e6251a332c50b0a120152331c6db1dc119760af8f248c772b84243848307aa308c308c3bf0c2118de2e885cb12c6258428389428c5712cc52f4629891e3b541b04611809a17442e68a4b0a0a26f427a8a4c8c1f276451e8507147114e629c84928c1b0b9409245f3883a08dc05845eb85d216a22f4c53d089a169a2ecc5cd053a14cc2b7412582ae04922cfc2d50b3d0fce064829501bd0dae230840d091504ee0098090826f0a3c21d847711b2035a070c1f703b5007e09b80c7003e04dc2e685cb066a121c2418333065e0ca4006800f024a02cc12d80e3126e227c50188dd016a2a3c01183511491007e00485cb0b9a0cd4197801f0026038446e8015027601fc24b8849109617442e7832106d6097413d84a309aa134c0d6837907e6100c1c78b3f01a22a62201cb4501a22a821f9cb1f164a0e3e78b818e86d7007c009813b00fe173c2e5847d086a128c2ad413b803e) (ReplayFast.packedGroup 6 0x17fe38a85fe8cb71cb437245f78e5a17da32ac72b0e09193639586e2891f1b7c24744778daa11da31fc6cf08ed18ee36684768c6f1b2c23b462b8d9211da18bc691062d17963478316800b1794002413d829a04f2053c153014d063e0af818e8317057c0c5418d82be063209fc14d027d17a62e685e88bd717342f54069801a01a2052c153014918a60ae8f688c230a647b2460f80163ca2059c15b016502b60ad80ac8163056c058411f82ae047a08ec1570239048e0ab8122829305540a4414582aa0512290c5d10a41147e2e8851e8a3b174428e40e382b2038a06ec15901b916ae2e685aa8ae7173c2b945bf8b9616fa2b8c5cf0ae115be2e7856e8adb173c2b6456b8b9e15aa0a3c155028d16f62e585bc8b77172c2dd45b98b9616e22dbc5cb0b6d16a62e685a88b4f17342d345a58b9a16922d1c5cd0b4517ce0ad85f287e705641f941bf837e181e18b868d0b171c8c32d45138b26163a26dc31708ee3d3c34940a1891e028436b44418d120c5a1fdc3170d2a1a4a1fac48f1d961bd20b9c3fb08f60fd2042c17301f602121b2c3bb1de505ee272888082e711f40bd8085810a01742498499092e05ca0fec33b03f90d0639f866a866b16bc60442839da619020fec15f071d05de0f281e0810b05dc0428bb51e0203ec0fe41779e0205da0c8c209002a02620bbc177010a03ec5dd8bcb03220a0a18ac2bb03c50a0e04284e517760cec24786d90e5a1a8c1b18387153106462e885cd02ba2e2c7b88bc3177e165428b883c82ef02140bb889b08fa05ea0bbc19100ba11f4199832f092610d400c8275001206a40bb81d6832302145dd8bc70b5e0a0c02a417b82f6183c121417b80ba0cd423e832f06420aec21a801904ea02bc0a3889e815f082400a81aa810b02140578f0117f902be19d80851e02305c05783630d461cb436c833b02be25c2057c387156902162e7836100ba172c04285130ab609745f68187015e195434386e1062a13945f6815f0ba2123c1a0849f172618ec0d887cc815f057c0c781b7154102162e7805d0b9602142ad825d0676057c27280af09b60d92057c4e50676057c261408d89ca16bc3974085867602341b08187076e0ed41ed83b9010a0d5418a83650d421cac34b834717ae2f842d786ac811b173c1b0805d0b9602bc289855b04ba2fb40af808d048209140f081e303ca05ec0fc8190811b0d840578be917da3b1c2ba818702be0ccc19782a505762dac21f808d0882073c7b88bf506be2fc2289c57503f902be2e785cb00ba02bc2ad825d09ca3b1c0af851305763c1a289c3610b9e172c02e80af08fa156c12e84e51d8e121c1f8815f011a162c26dc6651ed502be1b081870c0e0904057848708fa0fc41b084db1226023428946079d8e121c23e83f106c2061c15d808d0b16244c1ee8c070b5e0c54356458b830e057c1b286a30d521cb436386b70ca6262c1a681ad015e063c12e823e89b719e438e84da8a271ab4282896089b717342e586b286c3017424941fd97f22fb45fe863b0b5e01520c8cb930362064478d816483371b1c303417380ba17442e7848706660cbc0e6839b09b505be0ae81fc815f0ccc1978175039d0236243834f07310216243834b07310176197805d010a066c0048199047e05cc19984a703ad021602e8333065e021425281d4810b11f4243808d00d60fe41908333041a0cd40ef81e305763d840b7808506c20ecc057808d00d60c84199820d0ba2172c28980730cee220a289c5d10b9619dc4a4408582de023403583210666083423e848707f201740d685d10b961f9c4f689e70fca144c04284a3178e140c79240858666021402e451382de3c04046806b06420ccc106851282df0234199805d065e05bc2c584a303a9162e0fd8bc682df1504046806b06420ccc10681df00ba11f419784350b160334004816f0399162e046806b06420ccc10681df00ba0cbc7b2823e8a2711f4243808d00d60fe42e784910b9a1d04398858b0b9a172c4f689eb13a215ec5e583c317f9017602e84ad08fa121c046806b07f212ac25386110a26304c5fc83e50699144e780805d095a0234253862917da18fc60b84e50b5e18ac0fc85130df23c74257462b811a12b4253863f08fa121c03583f90b960cd40f182bb1ec22dd44b18129169a006413a88d88c530174308808d00d60174256847d090e0fe444b834c8c2312b4253871e80bb023403583330642083402e44af86760d921b4c55f0a910d362e8862b069a12e425a8a38869b17442e78a65096e28ea02ec08d00ba0d3425284a9178e304c0fd840306d219841f083b7180d0d3602e808d00d6121c23e834d095e2f1c25183f90c2219845dd44af9e0202340af834d00ba078c2e885cf057612bc25184dd17f230b41bc833b07ca139431444af88fa121c046806b07f20cd47b084af0e3e100c31f8b750c6e04a42188b4c869b017404684870db62f1c251839f06990176326889911a23c0402e48d18a820cbc190842f04f50176252836d085e100c02e8c1691373c045e548999e0219340f184910b9e173444c858b847214fc2c5489988fa121c046806b07f21d0444bc3b706c11d064e787318b9e172c4f6854313d1193632684a508fa121c046806b07f2078c2e5833506663c0415d8f610db618445e586370b5e01c405888988e2f121c24186d183e6)))) (q (q (ReplayFast.packedGroup 6 0x1f0e03f8059090e120c1e787c3022f141408b47c380b2031c5ca8bd31dfe17442e787c31367128426e8379134f0ce44e449a59dc60d123e1c059018e2e545e98339090e120c1e7815d00fe3bfc2e885cf092a2ffc4d284f913361f0c52949a580b22f4c0638b951dfe016424a8bff0672057439986490d7e2a9203fc07f01090fd61fa817a80ff01fc0638b9d02ba10b460f80591dfe300c19e86dd0d8a16bc2a5825d134a10fc7bd8b78934b307c02c8eff18060cf436e86c50b5e152c12e808d054a090a4cfc01d035115164d28544818f127c24e80c692db1a741a2494194a6266c40c87c389723e023dfc04d010a10b460985af14151ef6199832f133d1ee627883468e6f12dc0b34717803e17442e689a713d51be60fc81de8d67079434941eb8576041203fcf01184501661db83db13d23c042e885cf08fa0c84042842d07da05244f6805903d6308c5ae8c2d1706137c01981290d6601fc3db87b912da150c76680c480ff308c26f85070a2e01f460b819b00fe12645f283390df11ace7808085085a0edc1f689ed13d207ac5ae8059170604a4611847d064205242e58055003e1cdc27a8717009907ae1db808507da0164780842d13da27a423e83210292172c27281eb183e2d445bc85af006604a43e087c30bc507ae1db808507da0164780842d13da27a423e83210292172c35985af00aa007c27984f50b2a07ac0268b5516fa04a438bc71712811ace1db808507da0164780842d13da27a423e832102920f6c2e885cd16b22dfc01981290d66309c2ca801f0f7a25bc3df85070a06066c03e46b39e02021421683b707da27b44f48b5900b22dfc094847d064205242e885cd092a1acc609851712dd016602c83b48d6702142168495093a126c2728f01076e0fb44f683db00ba07ac5f08ba518260ce40ae89f91d9e3bd40b18f5703f207ec0ef8bc703ca1aca0f5c42d092a127424d84e51e020edc1f689ed0b5e015428b84f317ae2e64026833902ba016424789b303d527b65848b13161e16bc02a801f0a2e16545828495161901662438483076e0d541ec89e908fa0c840a480ff00b200241b9808492b715e44ad471786660ca438b81f700b60dcc0044717893e1c5a4f4c42f0109198e271866293cf07cc005818093cb121c23e820907ed13ae02e8333065e13aa4f1cc0907762f92275c4eb06ed15162d785448e571cac28049dd82ba0cf405049db836206324ecc24702d1037e06f8629165927461ed83c2939f09744e6c245047d27260ae89b0938f157c2a246f98df2123c0ae8ba502f62eb24e1cf1d011d1b0e1998321002e007410645858d8616124dec4e50bc526d60fd818c936700cc2f049b19efe0d124d6c5e71d89269e28289f0934b1b1436e46b1805a1ac24d1cc170b5e304a281c503091d267e00e81cc932b059c3208ec9031d264e76c818e880717ec355434d880619941a6499186fe1c8e04787230d41262e4c58aa903622a624c5c1af03722eea4c4c00f06b5261e00e81aa93030c340a3497f8a2e1cac27f497d95ee2be424544bb8abe12ea4bdc229016525e61ee83aa92ef119c1f84971969a2d2c19b49638b3a3e34345496184c2063a4afc1450131252616f8225066d250e2c9893691030cf444049378abe14aa44bc00f093e225c11a835b082a3d62498c33d0cb924be1df83bb19b1249e12a82b092273b8c35448dd8462148246cc6c50ca1227e253889e91a309740c748b5870231aa457c40f06ed227e0e381a691370e2434a489984b208fa44bc00f093e148c11a82310301220e25283769103176c38f86b90d450b762c8858905ba16aa3f3c2e30b551d0614b856e8e7f0d0c7c381668e6b0dfc1a14731836e063a351c3790d451cbe150856e8e5b163c2d583190b7d1cae37489f88e473b8c1a1426f894e09ba38fcf11068509be0e5826f0351198e1d586b90cc51c7620785208e2b3c741b147098a2e12f208cc0ff02ae04642454705892a124a381c4a507260dda37bc1af02cd1bd61ee84ae8ddb0984762463d8c7a0c5a342c63d0d09130e26183628dcb0cf41dd89b48dc7125c006835b0896122a370c49709251b7e152825d04851b6e1bf83628db30e1c1b146d7801e127c0f28f0d077213dc1ad837909791b561c48c668da70914367c55f0a591b3606886cb8186188c2ef42b185620902364c4170161070e0e181a68d8f0e041b146a38d460dda35fc1b902cd1ace00e81a7035a059a358c09d0bff176c2ff804a8d5b3b941a146a987760d1a351c3db07551a5e1df83aa8d2b0eec1a14693848a05aa348c3df095d04de0a881368d1f17147c7468d915e22d22cfc5c50b3d18262e386088d130a6479c46878b9e3cfa1a3c339068d15962e385648ac7171c2b14115829e04522dac5c30b69028e0a980a2868b0ce41a2434386720d0a2b0c5c70ac1059e0ae816686c70cec1b1416982ba05a20b2c15d02c902a60a980a881b7054406d40d782a2035a06cc15101b116762e2859c8b4317142d043ab867a0eaa1d6c33d07590ea619e83a8875f0cf41d746838da61ac231ec6d30c79001634380048c4f1a1c313461b8d0e186a2fdc6870bf5189636386248c331b1c30c46018d8e1802338c7030ce1199e38186668cfb1c8c33e46798e6a1afa33bc7350d0519ae37b87088c6b1bdc31a46178dee185a330c7150dd9) (q (ReplayFast.packedGroup 6 0xcda1a6cf1106890cd602a8968866703ac48e432f93aa275c2bc89d286531a7438543218016019a0bac3451f0e05a20b8c3390bc503ee0f281de81bf0f5400683ce818f117c17e8f5c810b02141a340a19e46196c384408791c224fc077893c810b05747bf407f82be236a02ec3bb0d5a0eb200fc01f06c1015651580e91259013615d81e0803f013400f80550992121c24f83a080b309d40674055803e01342648658809b007c0d68059009a300c26f805503ca05c45ca815d00ba2f4c19c80a080bb007c02a817106520ccc04287bd018d015600f8059090e120c199832f00aa0f3c79b849700fe073a02ac08500b2013460184df003e06b402e808715a2037c5ca81e702ce3bd407d87bd00aa0dda07dc05906660cbc5db815f039e125c5e9833913f1037e02c8c03093e127424c817517a630145ff83c10a2e03ea043c085003e016402e848708fa0ccc19781df0d860ddc1fb89e5010e018c00581cc809b037c24c8059003e0174243847d06660cbc04287bd06ee0fdc02681df0412073208bc5ed0719013602c80df0932007c04287bd00ba0ddc08b8eff06660cbc0f281cd0932016424a81ad13ca01344ee8ba0809b126424b804d065e0ca4199832113ba3d12026c48700b2120c24b83cf077601341a6850706690d3624380590906125c1e78499092a0cbc194825b01f50cd61dd833d0fc6244c4fc411781be126402c8eff067a007c0d68b9d02ba045c0f280a0822f007c06f8499090e016477f81ad00ba11f404287bd06ee0fdc0ef81f9041224c45df40df822e127406f411781be120c24f842481f717442e785cd14aa294c29389fc81bf196400f40c79dfa07da03fc01f00b20214275805593ca077a00fc07f069a045c27b8055003e145c06380591dfe0cd419e83bb01f62e645eb815d0936037c60840fb8776125c5c78a9d02ba0eec19e80591dfe1ccc780864917ca1bdc2d78bb101f62f8219ac07f069a045c27b8517018e016477f8b9517fe057424b849517a6301419c87330c9218a4594411780aa0d3403f8517018e016477f85d10b9e17342438483022e2e545ff815d092e13741e78bd306f220847c0411780aa045c04285cd066a0d4c1b38a4c86a70164243848306960f3a19ac055003e0d34283811700b217442e785cd090e11f426e833514d626bc4fa8a4507ee021c33a889c866b17442e784dd00aa01642e6848709060d4c19a8a3286a701fc1a68517018e2e640ae8a81067a015400f85070a32045c042835d00b23bfc2e0843706a610147678f010d72305c1d485b1087a18fa1a9c5cd090e120c23e838b071a0cfc1e78a4d13c226741fb8087004a22521a6c055022e02141ae807f00b217442e785cd14ea299c4d5828d06a615041b384dd14821c8421b8bff0ac61c9420283ff069a29521ffc3ff07760e2a1a9c48700b211f42e685d100aa045c53383f7003e021403f80c709060d4c24d83cf08ba29521a9c0590ba217341998329069a2954223835300720efc0fb8b9503ce2712223c5cf0ba212841b384dc86a70d3c24b80170e423bf456a434d80b2121c241833586aa0f3a02ac117010a01fc06380590ba2173c243848306a60f3c19a8447094213741a68055085a12ec1b38a4a8977016422ec6c10b5e3c044f1434d86f210b4279848700b2120c1e7804d1dfe0d347808be5134e2eb2223c48700b2120c1a983cf00fe1254223851709e61efa223cf0100aa125419a833d090e01642418353079e045c042807f018e3bfc2e885cf085a268c223834d867a016477f85af0af22e94360815d0699111e5f289e312810cd6042842d00fe01646038447092a2ffc28b80551e020cd2223c059018e2e541a98bd31dfe17442e789b286a7021406380590ba2173c24b849b06a6111c5ca8bff180a10b4603855f13d226a2223c35300aa126c042844708ba3c04614445d8b5e10b46134447818e01fc0428117092e126c1a98a0d067a016477f85d1090e11f42ca8f01175a057476789f902c619347ab8447003a005c4c583f71341111e0fc805d034e2f2c0d884bb085a30b21a9c49b092e01fc2e685cb0a2e30442ca8589182d0d3677483a8822f045c1ed808500ba0d3400b837706a600221a6c117092e1f0c1f083db010a2724582411780b217442e6848709060f3c1a6804d022e141452a434d888e121c24187c307c20f6c042807f08fa0ccc197832906420eec1df897d17ae2b2c00b845d0699045e03f848700b2120c1e78117018e111c3e183e1067a19941ed80851dfe01742e88333065e0ca4190899b13be2064361837706f21c5c4d88f811e8926c6243805909060f3c2e8847d036227ac1a189b112f927ae40c8f7e8e2f121c02c8483079e174440c8f8117ad111e243805909060f3c3e1807f018e17442e7849509ba0de438b8117090e016424183cf1dfe1744199832f06520c844f58f450776206422349eb80b23bfc0ae89eb0776111a4f5c5cd0b962f7c2ca858917c918ee7a6863a8e2f0f8433283db0ba21734243848308fa007c38b8505135629541dd8b8f12fa2a740d789b184122ec23e1c66507b60214063805900ba17442e68b950f86007c38b85050d8620fc4d5837706f227a402c80c7172a2f4c0ae8eff136127a602c849717fe06e455247c380b20f6c04287c3092e2ffc4e4c34f069b01741bb86c30699) (ReplayFast.packedGroup 6 0x15042a8806d124a028c2b18f4d0c1526161a28699085e3b4c1b18a9e9307055c0aa88eb02b6252c036896d8b622a224a5c339069b17041a648c782ae05544758159019e244405f8a908ccb0ce407e85c1065a05540ab833102b205d44d288eb11fa07340eb84a70cca064c0678911017e174c03680af15cd19960ab815511d6056c048890900e22a24068866481fb0cb40ad815502ae0cc40ac8a9501a2008459c80cf01fa23ac47e81cd0326024445e890881fb05640aa8a9501a22ce40678021065a056c19880b501fa260c4a581cd032602444e588bd80e22bba07ec15902aa033c19681570662016411c81cd01fa263449c80e916bd062e46388bd03162a12463ca85030e2ae44f0815902ae231c4534175816a05d245ecab9117a231e0ac81551166055c07f88cf01d62afa45eca85158e1a240088993016a034455e88c7004222f2463c15b090a25b4442488782b605644c288c70042221a4c9c689090a097411f896d84b2109245ec42f03fa2b320c5c6891592056c0ab815910ca229c01088fd117a07e44c9825d03262b1c0c5896d0ca5264e0ac8157114e05544758007019e244405f8abc917b055c0aa88eb02b62194003809113262422344c00d150a0c7c198832d064e003c5628689035a06bc4f18ac68d1300345428ab9117a0344344499380e22ada344c00702b205540068abd019e0974007833f0b820cb419880590d12277c0e687c5132522f60068a85001e001c2e0832d02b6055419881590eee215445e88b3039a00ac2fb85d700da16c455b49e3801a0c7c198832d064e003c5628187000e278c0dc8ad313cb129c37049e1800e27824f1cab902b222f44f0c0d10d11277e003832d02aa055c1938331063e05644ef800f001a2b140e68ab9150a2b1c0d788fd127222f407380d1016a2afc55e898301fa08e406749df865a05540ab832706620c7c5658baf1536002c5c681cd035e23f449c80e701fe2d9a4eec38906fe2a7a4ebc299052206a24eac3390bc125e6273897881b30a3c21d80d913fe029a4e4c293044e064c0ea49c5851e15824d9c46b029126c619c833d1d1126be79883030856051a2f4c2e30bd122be1b384bb08962622291c523115e3d624d5c225066d26a630d869e934711547af49a1893e060a4b1c1f303c11f9622885a88ebb0c4423581468e470e0439147558eaa1ec44b1874c8eab1f943aa80770eb91f9603889630fc9227e0f6889e933b07840f181f103da081c19b483d894e071c24c829d052e20f40c1489f83e2129c0e3849903b2227c0d2800705fe060c14883368a3b103c28e48418de61baa414c57b0afe20d23f5c841133a1fac2858828933b141c28287e493370c3c18281e2908320b442085090fdd196618386589317003c24f894092c701d403987a4928307840ef8181030a250416b8962930f07840ef89638602089c19b4949889e04924a0c1850532060249fc3890685146600e8518927b112c1a9493183020b7c0c14903838e129c0c0883d800e06a240cc1f103c10f5e16b81e087a70f5c24083d28fb31f6440c87d309ea207a3ecc7d909ee13cc3ee47d98fb213e441e48db8bf61a7a44ec38106852256256898690f3034401546878332077c16c8687045e0cda3e1c4a70e090b660f182d903bd119e23385bc8f7f0b940f047bd895e132626480c28c0f05740af80210516181c0dd4795883a08dc290407d8252031403e86050c411e2e2d7854a8edf0f841d7476b8b5e20e23a2c4ad003a1d123adc1df05fe1d2614986c28e8b069c14981e305fe1b8e37181e28e430c24065846502911c5e10381da8dc7077c361c22d05b20cda360c1c7094e1362356c491034d1a1e0d1865985fe078a2f6c1ed03bd174600a85b08b83056c0ab815f0b9e174430785ed0b8219643448687152e01645484689958e016455e468782b6055c0af809d0e9219d402c8b1502122cda33acb6302122c7232cc5cf0ba2055c0ad860f0bda17040aa848902b2057c33a8b63163a2b1c57986590212024c3b58749004600243ca800f06ce0e6a33ac5cb0ccb016457345c182ae056c307815902be17045b18b1d158e04243b580d10cb117060ab815b0c1e172c2e0465982be2a5a2f6c15b02ae05640af85ed16c62c7456381090ed61d2432c8b3d01a22a5a32cc01315e6027454b45ed82b6055c00a80190b822b9c58a8b37157a2a44084809d0e9117060ad81590b822c5c5498ae9157e034404e87448b83055c0ac85c1156e2a24571810901a21daa2e0c15502ae04a43c585c1150a042454645c182aa0564094876f0b82034455c45d18b9e05540ac815d02be2e1c58c8b5f0bda005400c85d115dd17b6004815d0b9e2d7c58c815f170e05540ac80070b962bbc02c85d1967204a43b780d1152901660aa815900b1173e0aa81570b9b0aec07e45cb82b605542d845c182b60554094809d0e9916c610480908aaf00fc3ad4519895a0dda275c4190a39132631386aa897711841a944a189d210fc1d7448b867a3bb2243ced306c5120e12c823c88fb15443a0447588e211cc23a857b05e2258a22ec2a10d0d111e14485270ac110f6231830b0aae16ea202c4050082011443c44059206010c43243ff846e02ca1d4c49902fd007e00f89488717007c3714119803e04621b5c01f06d50d8600f868886a7007c2454337803e))) (q (ReplayFast.packedGroup 6 0x23fc01084b50aca1c9412c88c903ee00e40544197865a0cc40b681cf032e078a2cbc15702b621a4111843b051e171c292847f02960c7c1fd87290b2d18f60ab84cd125a121419385bb8b2216a22d0c485064e16a42d585910aef11fc18f81210b7d13360aa815711e20bbc13382c9099a24ac147843b0a2615da2cbc9c50a8216fa2bbc15702aa035423f848906620c7c61085770b7602042cb84b11eb216822cbc15502ae23c422f85c502b621a40a5863b1252088c20483fb09b61ca42cb85648c77122419885208aef17140ab815b10d2052c24485410aee12c42b1872907f6086c111890511ba24a22bbc0d51842055c24483310c7513362c9815704ce03542448331099a163461085770c773d6460a85a18a2e24a22bbc0d502ae056c4348ab30046008449184d111fd13362c9847f063e15342c785ba81ab11fc18f85750b7a0352219c15502ae255c075891a866705540ab833287db05540ab8159114a03ac4584335814a042406b432f81d211244b4426782aa055c0ac88b701d222aa0dfc5c7051e10ec31d8562827f122419884cd1eb1035624283270aea16a40aa815701020cd44fa89171456112416a895308be0bf40ac88cd02b6222c2e1847f029612241988521144e141c11184090a0a0cbc51081bf07e20fdc03582670c7e18ac26d88c91112029c06a813e84cf10e41b38a18837f121419385750b520cd44fa848906621484513850502b6222c11185070b5e05544a98157122e28ac22482d50aee117c17e8159119a170c0a5831f07da1494219820d030e06fc4c78193140a02fc140844112a2099a0dfc22300420a2c1fd81bf0e76145c2d0443382b6222c24483310a42289c1118157122e0b540ac88cd02aa254c40385c1029601ac2d88209086618f428b87330bce3b145dc812117890fb624283270aea16a419a89f51442056c445848906621484513822302aa254c0ab891714560b542bb845f05fa056446688070b86170423f814b07da0fe40358209086618f42ca8733135a2f0231ecbef07862ef2219c0bf050218f409f43ed87da27dc2ca8c1d160e04a42198b4e93ef3094585812908662d4a19ac15502ae15fc2bd833493eb05540ab857906670ccc4ac49f382b6055c193833103ee003403049f196de2afc1df8b7693df0a4413d49ed931a1aac04749eb861e083425585be93d337fc0948d3a93c70ab40f044c386760dfc26149e18412069a065c0cb13bf11940a249cb853a14dc2b949a5845e02ca4c9c033000926360af800492ff139c01a897e89df13bc2974985876a102c1db49838cb619024bfc33d07c23bb2105c46b0b75080e1058203066d25f6120896d8522090a3a4c2a503c11bfe17f81850e921bfa4a5c037124b0f7437a8ee709412446205844b0975242626f89f8810b0ce4042468589461b82155cecf02c63d5a09ec2ef05561a1409e48cf894a0e4c24b84d6916705ac78d8ec49127056c0ab800b00c12246448802d00662afa448cab7005e2ba2447c2590dfd2216242848908fe25f401c83a1151221be1c4806c90ab137c4bf4689841a3cba332c013012518e62e78b668b9b097406745b182b6055400b83ed01250d360c68b6284bf1654123852e831706bc39f417596d20e045494115870201b2069ca91035e2ce2051c5950e5501be196833103ad01b60ad815502ae12140ac86890316002c036886510aa21bc03780b5110a109429b853d0a4a2244449828f08760b5422480ff111e03ac08a8b6715262d7c31c81751e9a06e42b2406f80da01ba044c089010501be0ad815510de055c43280ff111e03ac58b406d800e062c005806f00da028c5468021064e0cb4198831f16361a24590815502ae097c07f895d162e03b4069425f800e062c005806f00da028c54680210d122c84193832d06620c7c58d815502ae03fc06980e7162d028e5468021065a05540ab833102b223ac47e81cd0146064c0678911017e2c52051c15702aa23ac0ad809101462422069c3390b82056c0ab85d30e3e3bd41dc80d302cd028e0388ae280db0c9c0c5832d00160cc418f806f16362a34344800702b205544598b2106721704196832706620c7c1a286991dc617dc2e9802b00da06bc57185cb1e6901be344800708fe056c0aa8489090a056403788b3014601b412f89df0b6225f212fc15902aa01bc4598157114e1a240c580a301ce002c12f85cd16bd097e0ac815500de22cc0ab88a70d12028c073825f0b9e2a4a12fc15502ae03fc0ac815500de22cc0ab88a70d12028c073806d000e056c57483450d3217dc01581af0b622d8a07ec2450481028e05181590eee0d32069c1e500c9028e0ac81551166055c45380ff119e03ac5b3406f8d12001c0aa815900de2a6c06880211682033c12e8059153603445a08baf03fa10bc5e6406f800e062c005815502b2199401083450d323b240518a91019e09744a5806f01a63b1454b40a38316001c00586650042028c54b894b01a7056c0aa896d02aa055c12f40a381a6001c0c5800b01fa02d41a2869f0c9205ac16886991d92199410f8021051605540ab894b00de028c12fc0330b9a2a4a051ca7f0296028c2ea831704be3b12037c15b02aa07e403788c781222a22069c0070316002c332821f00420a2c07e832d02aa055c18f88eb118e2614548898301a62a5c13d894b0362) (q (ReplayFast.packedGroup 6 0x55443980d5128e021e04b808681ab05540ad887312ca16b45bb81f907b6056c0ab84df0a1e1bc437484fb09fa0ee402083a503ca0ec40328cc8811305540ab848906620224063c52111e502260aa815711e223a40808055011223dc2be858f170102260aa8157020201545bb85170b422dca043c07515d1015623f831f018e01542a985be80ab043c29280c70112055c02a808701e6056c0aa80ef10ba18ec4798409044617240ac88a10f1a03542e0814b064e1214040859105e216a461088f70a2e1114164859d182a1ce439d84a7094a17bc1fd8bc917f610e41458281071d043e063808902ae015404380f302b60554077885d0c7623cc20482230b92056445080d5065a0c9c24285ab021e23dc2c78081088a0b2461082f10a2e044460a843b094615bc47a40c78112055c02a808701e6056c0aa80ef10ba18ec4798409044617240ac88a101aa0c9c24280c70b5623dc22282c9021e02042c682f11842145c60a8111087210ec47588f5098a124a088c15502b2055c450814b0c56136c39e8281051e16d447388f50a821d02087c485064e16ac43440d982ae05540ac88a10876035e08988f4818f02240ab8055010e03cc0ad815501de217431d88f30812088c2e48159114203540a585250a7223dc22282c90b3a1ce42f7843b11ea14dc08988e501020a1c23a408980aa055c0aa847f064e121418f845901120202043c4890662148402a815502ae021c47480c7010203b43d585c112aa178428140c788fe0c9c242831f011316fc2de85530112163a043c0c7090a0c9c2dd815b02ae015407588630c762464204822302aa031c04085c3010e116c1f680d502960ccc2c684451842145c60a80d708660a3c21d84db0bde1664393856481af056c0ab88631566008c010891509a223ea063c15700aa03ac2448331018e148448c40c780aa03ac23f831f0b7e16f42a081130866035c2a980c681af01541f6843b051e056c0ab80eb10c610242e4845b02960c9c24285ef0e4e158429285ab0b1d031e0ab8327090a111448e80898a7216aa043c15b02ae0154075886307da055418982fd025e04ac17c82f50102241c487863b0a9e2464219840901b200842aa88fa80ab021c2448331032e056404388cd011228a421d828f0382055c48b815b111605544a9832d02960c9c24283310446102406380550b56044406b82cd05a2042c08789fb1372283c29d8021131e05b43088f3b03ad04460ac88cd02b6222c0aa895302ae0bf4097812b05f20bd404080d913a628142bb80211392263a06bc12d0812088c26d8317021a04442ea862f014a04a406b412d844604b2063c22308760a3c16a80c7025b04cc098812d062e17543178334818f0b542248409044610ec14784db08ee04bc09585f1014a042409b40898382021c0ac88cd02ae245c0ad888b02aa254c06a832d02960c9c242808905160a04143898f140a27ec09f854f144e020420485370b5615bc22e80550a8228642248439018d07060438489066217240cbc521144d022604383c5065e02240ac88cd02ae245c0ad888b02aa254c06a832d02960c9c2428331062e1a2c04185d504ce3e342c58a1905d6263c01081970b5615cc02a84b1099611242cf81c1144e058420484f5015226e401c81f685d7021c1e2832f0112035417543c582aa254c0ab82fd05ea02042a78a04865f055c043891702aa254c1938485059a0b544fd853300a90bae0ac88cd02ae245c0ad888b02aa254c0a583170d163e341338a19032e1172133c62f0baa10e431e41978a4a14c402a84490b3902260ad888b043e088c4c7813f144d021e06a815b02aa052c0ab8267032e03a41638871010e11bc2398471087210ec4ae89670112044c04082eb065e0fec10f8223127618fc4b2432f82aa0a2c143893b129a14dc22e42eb865a05543a1873b0b6a15042b785250a621ca2089c47f063e15342df408982aa055c17582f1129e153c040408782aa065c074815b10e20b1c133832d0296055c193832f1276008410f828b099a020431d89650b92102404482eb129e153c4b384b5010e283c05480b50c1625347a6858b0aca044c29283c4810f0a2c10f802102aa055c1938331007200fc084808701b607dc31681610116044a044c28b043e008418b80890baa165a266c2670516056c0aa80e910e2087c01082c70296122419885c305e2022418b81090baa02a42048806865f05540cb80e904ce0354266868105020a3c143894f12ce253409f89650aa20cba299c5330b550cbe0aa815701d2153c040815b10e21024163814b0bb21d0419789690b1a1494615859d0e7216cc2f7454f88fe0c7c2a785be8d03065c074815502ae1a0417682eb05e225144a780810aab1554434c47f063e21a22aac19308fe0cb4193848506620c7c2d58577039e16fc2aa8f2690d3163c2de4681832e03a40ad815510e2122419886810446201e29089648e5316744b44681832e03a40a584cd058e11043408197058e0354154463f89120cc42678f588c7b008c20380db0b2f042405444cd82aa17242e38965027e259a0cbc157064e1214266892d0b5614c40cb40898042087c04480da832f12141938157099a24b42d5852502aa23c4177815b10d2099c244833112560a3c21d85a11eb224a411184090c7a165c16282c3120a243429d8493032e) (ReplayFast.packedGroup 6 0x144e17082df0a26153a2a8c66b0a5d153e19282e105be02c402f44a1894227e22a6c277034915160f082df04b50f5e16f83d68a7709a4121450182d6140433086428a730c1c121453784b60af44b64533860e007a298c6ab06c5144e033841700bd140e17f833689fb0bfc180889489df120421244ed9a520f7469344d19ac2157c6af44cd87023122265c46107f11316273848e89433bd4771865502d20d1425c852c88ef09dc11f42a1854215ca23ac33902ba00dc2f1447382ba1ccc32481af0dee0fb432e44718b5e151a237c4e709be359a22ec64702d1116e22583b488b306c42244457806e0012224c261031e23641b444478bf61b9a222c6a106c510e615e82408867077c1ffc1f903190ff61a28f9b06c50fee0d786f7031a0fb60f286f8878b0ed41e1c911076d0e96468823e87331af41d6438f857609021c6c4e3077602121a5c38d06960d1c34f869b0c9219ac277816a869713c4276816b069614ba1c6c15d06721b7439980850cd6192429784f902d50d361408732869719ac3224335866613a42708d66866735b42718d788557137c155432f82b61a1a18bc4e50a890c4e19c871e8623054c30340a189be0282178c4e30dc90bae006888485ab127437f428f893e22ba143c15d0bc10a0619d898c84df1d1444a4267840217b2097c4a3025d074e00a89e083a3074c19581d0849b1264481420b806e12820e0c4990d81032e18480ca837f0c441054197862226ca0c8c33b136105de20e83fe82eb127c4c4413f803209ba09ec4550bd504de1c4834482670ab412a823c826311342d44113895a124a087c9d7047d036e1f281fb07850366156820281af0544143868a818f012c0aa815711e2035c0aa8157021e23dc22288ef08ae044c47a8489066204c4063815502b2055c45080d9021e23dc2e2815b10ba23bc1fe814b08ee18c408988f5051e036c2f885ef0e721e342e082230152029c01680750bbe238c30b81d911c213d430480ba826305540ac81571142043c47b85c5088a03640ad885d07fa052c22b86370cf217bc393832d09120cc4010802311be23ac0988541037e111c25888e503ae0e841a4816d067e23b44708043049904c623f831f0b7d043e19384850b0e16a206bc47f063e16fc06b85530925035e0aa8157009611fc18f85bd0b0e23dc2df85410c7623cc06c81591142122406b811311ea04c4605813309e6043c47688eb06963afa098c15502ae18ec47980d7022623d424484b311d60d9c1cc897706960ed206bc47f063e16fc2a0815702b6055442e8409044603640ac88a1096204c4475810f01ae04ce1478562821f055c0ad815510ba056445080230446043c3934131896205540ac81571142056c42e847f09123e8c26288df11ea0a2c01085630e4a23241b380a700d60fe2096c18702aa055c198831f00d607ec10688e2821f055c0ad815510ba101c0ac88a1087211fc24485d50d06029c1c6806b06ba0f941fc88ee8203195429740ef8956124a06ac15b02ae21ec020890481132d9c2448175010f0e6c03640558812029a025c17702aa055c080805516ee03545b784e301e602240ad810f16be183c55f8031025a03bc5c0858f0b26140437586ef1d92180435d83ab00960f6c0aa8073010e2ba40c8834c81df05540ab810100aa03540798b7716de138c19e85c10e5615d4077815502ae040402a80d501e611fc18f85bd026504b602a815502ae040406a8b6f02b6183c55f803101de0cf4079808908fe0c9c242833102b204dc09688cb11a622a422d8131058e2e0409e85910b1e01ac03885ab118627ac79341378b8217fa098c327090a05642ba857d0b52235a096c0211525043e0b080ef02aa055c080805501aa03cc087858f170204b45b389f3137e27042be89b6825b01540aa81570202043c2c78b8101de2ddc06a8b6f09c603cc09681310a0204ce35785790af62872098c10f10d104be24a856709a504b637781118d3a1aa2087c16101de05540ab810100aa2ddc06a8b6f09c603cc2c985010dde1a74087834716cd043e4f981e081df121406a8489079e055c1ea800d02b6017c0f28155020201545bb860f16be2dbc271833d0b8227e477a8693048103560aa8157020201541938485076e07841da81e5077203542d58b7b02aa055c080805516ee0c7c2c78b8108ce16540778837109615fc40440ef8b82028a06acb7709be0ee40f081e503c607e41ed847f091203545b1820907f212b4249849516e6145c7ab884109fd035624483310772078c0f08485063e061c10685b101aa108c36840d583ca056c0ab832706622d7c0fb806916ce2a4c0ba818a81471384051408980aa05540ab8101011203bc06a8485064e16ac5bb85170aee2dca079cb6f16ee056c0ab83b913e20eec032860f13e62d9a06ac58f01a903be2c880d580aa05540ab810108fe0c7c5c080d50b7a03bc2be857b12d503be4ad895281ab05540ab810100aa2e0424283270b5211fc18f896912b215fc2de8972810f07e40ad815507b6021a044c05502aa055c08083270912121419880890b522e04290895512ca15f44b740898b220354044805502aa055c080851316ee137c0aa815b09120cc429088730b5a055c28686f10dd213ec27e83b9008207940328abe81ab022402a815502ae0404289859109120cc429083db02b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1df441987cb017e171c0de828b096a032209fc243013e029402185c105760ab479889810eba0cdc09f847b08d220e47ac8885104d085e04f80a5008608320cbc4550b4d027e05282b50a71014e052804302ba057c029875f044620c40cb809f061a081c3d98d3500e61c74413409f80a61d7c10f87cb014a086c3eb81d9032e085c02185c102ba057c1b0833703ea08ec0c98d35013e334a10bc299052608ea10ac44f1ebd065e05280530ebe087c3e58043032e0c6c0e2820c832f014c3af821b0fae087c3e5816d03e202940ec822310621704434823c80a7010c0cb8831043a08843eb87cb00a607cc0564053814a076402981930485014e021815d02be02b40e6861100a60a7c3fb879b0efa02d46c640a58fd2029410b8215019320c40cb875e814b1fa411580430b8205740af80c90ebe0b1c3d9807103fe19bc2c5867d014a0ab415a833704fa0b243ff8293052a1f2c3be802103750b2613e815f04c6099405f85410efa0a8c41985431072054e231864c814b1fa40af822b01921d7c16387b300e207fc33686770682054c0218f2f0b822014054879b05ca04f441a85c50592110413e80a5066d0b9617281dc814b090c40287e901921d7c16387b300e207ac797815f061609c441c8d231aa203a40528828858f1fa4064875f03c608ac02185c102be0aec15682b51e620cdc0a380bd04fa09ac23487ff104e098c03a867f0ce207fa115c2fb05da0be441c88050f660aec3ae41978086065a064c0431e5e1fa40648831032f107429040c98a0e142441c88271336119a054c0e9058e0a9a052c13d0f35010e021875f046e20c405487e9063a141c2848839104e3cbc233404381521fa4192820f02be03243e5822d046a1f5c439883104561ecc03882f903fe19cc2ea80a5007200fc021879b102a114c09140c9863a03242bd8149032e222441c457b865603242e480a90fd205743d980710af631022e4c0211e661df22bdc0a90fd2057c10787b300e20be40ff834103d6054c19281ed0fae099c57a85c90ffe09fc2bd84408b931f5c05487e902be083c3d9807105f207fc1a0815315ea172411c87f70596195e14284408b9302a40ed40c9835a02a43f48325041e05740af83110b9234d40f687d710e608ac3d98af50191172605487e900e21ecc18a822a8623006413a81a2819315ec064422b81521fa418e875d028e20e4234850b104d032605e815302be01c417c81ff05160d043be844104fe03243ff40a9863a0894054822b1072165c2de42c5823a1e6a115c31d01520894114875f044e1f2c11588310b9201340a387b305fa1f5c33480bd10f61df405f83110ffe0b2c16286570fed21ee1958f328cd31f5c107875f05fa0a2c3be832b01c5195e11c88048af70b4c168883513461e6a145c15d02be0084145831103760b2c16286570fee20144a8823904c61ffa054c4790af611e4114875f045620c420482270f960894100832b064a02a47af875f02ba057c307887b18e502a623c87d70f960cac192820f02ba048c3cd803f05a207a433485d5015221ee01080e30ef915ee15d857b10f5222623488270a161fa411588858a0a20c243dc3250576049408148738576076a438c00704b208fc16ac2d5048121a6183822b066d130e0ae84c290c70a4414b853e8d2b24f41ad45738ae61a5242ec6531e050cbe2ca8100834306841974577867a15da262c33d0989210619d85e088af0cf422b4837867627b2188c21f062120261d186ee85d712c4175405980320162291c2350a451636255858c900f06c44ca47ab88322372248c0150921172e00e85ca8eb71264249474589be396a3a1c4150e751cf626c873b846a1482378c4df0de11ce612280ba8e6f1c642a541679d923bd40b3472b82be05746fa472988c616da392c41b07411abe27286ae8e3f034406146ff838e060237bc4e51cc11bc627384e51d6d1bbe27384e51c691bae71880351a5d1ba627284e71bc91b962df85888d93118c2de46c1806604a436085de81f300cc09480f90bbd1b0631180c48d5f1b74362878a8d47034412280b88d370e240db813711b621e2349c1f303091a1e21f83ac8d070acc0fa81da8d0304a433cc5af0f8119764eb801e8c9b0c142df45cb8b96082413745d982be1762321c1e503b518fe28f81ed0456077a31ec0d111a918ee26f81fb1ead18de1c483128943091c0ae8339094118ae1dd84e30c5518c606880b88c5f0e2443c462d93061c221f7c3ef07d60d4a315c69d0d761a8c1a1417182ba05c20b3c1b102cd0fd627283f48c1700bc65344ff9dc60d0c3748ef509fd182619c8f1281f318d407c4607870e03440db802a8aff15fc04a460188d205122ffc1e70c5117ee16d87be8be3137c2f145eb848e0d2a2ecc0330bc50fb60d8816882cf059c1f689da8b770cec4c945b587ca023a248c5cb0922082405781d30eb604e22d9c1a703560a4c0eb45a18362276222ec28708b9167e1c083448b3b3b4c37a45998702023a2cbc2bd03c1164e12380b913520d1a2c6c277015d13fe39b84fe8b0f0e1c0dc88788aff024c18681448afb0dfc77a8ee30c9a059c39a84f70979017e02f806308a63d7a2bdc1ef03c115de27387328ae7138c7bf4563856a090c18381e28ac3017c36480668aab0a742b9455382ae056c02f44cd86fe13322a7c2d70485) (q (ReplayFast.packedGroup 6 0x11e423084630376109210ec42b085209ea109c5c104220ab415a82128423078c12c82410422170415681d9066e089c0bf4211856a0c1c24141ff8b8207fc0f681f10ac60cda0ffc0a903fe17041338337056a1c5a0ffc5c1042e07fc11083530422105c7af860f07a6003c24f85c1128108460ff82211ebe010c0af8321043a3a0c73e8ce50fb20efc20e82108443010c0af844b089e107c190821d19ca3a0c70a8d991ce20f040848798843b057c110843f1c1e0874661422182be39dc66d821d8b2a08720ffc5c1076a26140f0898b03be0ad419b822903fe116c1ec4217808617040af8e871c2210fc1e28e7884270cdc0f6898702fd053e40f87990fe61f8c41187c7103a1eb42e2814f05fa084c10b421d8f3e207c02287dc843710444d24219852e08fa108c7d30aae1e620ffc00b00bd05fe12c849d02fd036615a85c10532036437141f5853208fa02ac2690032015411f41bd84de0fe20ddc00f093e060411382350fd5065e46e87ea81af0ad415685c104ce0cdc13485c1055a0ad411f825101ad05463e087b10a0a1eda0a6c24313de09020a1c01f0b2d04fe29d8336817f057442488010f0a211405f85431b9d04f60ae8123013e2122099c2e713c504ae0ae81230256165469e8dcd0d023992095c15d1b96398c4f48678824737fc2ca8e00813f16bc701408384a209a411e405584d60a6c067405383da0782021c05303c6010c02a80531032170410182510481014e02a80530086027c04140d784ce0cda04fc2b5055a1704136809e814b0244300809481070ad4156805500861704041809f840617b419b4083857a020c3f480a505f60be404f40a580a60a4c3e580830fd2084c14a877d02a20a5c41985c704fa08e43fb82bd008601ac0af81ff042e0d0441a8441027a0b343cd408380a60a5c41982950efa10ec14987cb04fa08e43fb82bd055a0aec02a81d90fae0ea40be817f0016127431f811d0b4a20c43cd8835025612d4293868e80ab014c02185c102ba057c06b8055056a0af404180d9014a09b4724408380a6015411c87f7056a0ab4021806b0b82020c13c826d066e048c0ef412b89ea13dc41a87e51029048e10785c102ba057c361822f04621f2c3af8831050a172420481bb014e175432f408380aa0af415a80d702ba057c0528e4880ab035c029815d02be0154183830b04e63cbc04140558482015402985c10522007c0f04055900a010c0ae815f01ae2e245c2805300d617043f48f2f03b60bb40528e4904f209b409187cb042607fc33983410baa04ac3fb82df066e08bc118875f1062172402a412b8586195a091c05301ae057c0ae8f2f014a392413681db0b820d84116838f066e1cac6c682e503ea1e6c0848cd281af010c10481e300a609c413485c1055a0cdc15d80430b1a082479785b910721fa413a850b0a0e209c41882370c021742052c54102be057472585b90ed5014e029823e810739243b58e4a80a702943ff804302ba057c06b8209170a2e2412180430b820ab415e808301b2076413e825305321f5c3e580530432254422082d305a220d40cb879a81af029402180d7053217040f182b50dc5035e3ff87e905e601ac0ae815f0f96084c13f81ff0cde162c33e81bb04c60324091829b01ad048e05e815d02be3ccc06bcd8d01a21df2064c015034502963ff804300d617040ae815f047e0954128825904061fa479782f3019207fc337858b0cfa035c3e5827f037a098c13284b1017a1504799856d0efa20cc05f80a4813f027c3d940d78086170412a8251040605b40ef40c9842608443e5816d0fad02963d98543013f06fc41c4083857a0ad417b82f510721ecc23585bc80a70ad415d815f0592098c3d980bd13bd010e04180530266014c12180430b820ad419b808300a6022e128823e80a7020c05280430b82057c18380a9066e09a41288297052a0a4c3fb88330efa1f2c0298805057a07640bf817d093a002c2d280ad106a1d7c293802118fd014e02180a5060e170404180a9066e0a5c41985c704d6022c3d98251052a1df43fb805305860bbc06b809f0cee0a9a054c2ad1031027e3d9814d014a0c1c04180530086170419b827d04a20a5c14987f71066085c41a809f057a07640bf849d0b49027e3d981eb100a258c074879b08aa048a045c3070292050c23c82bb020607844b1860c810705740af80a91a6a020c390813e810705740af80a91a6a027c02185c10106343c13a80190486033c1568337053608fa041c0a902ba07ac69087b315e2057c69a8aed013e014c05280430b8204ac064833704fa09a43ff80bf0efa0a8c14d829f10661fdc3e5808305860b2c40281d90fad020e0ae815f0bca1a2c041808b1e9219f40de824b0abe099210bc15d059e149c236868a819302a40ae81eb1a421ecc156880501d217ec3cd40a9813e010c2e08217019209a419b83d70086027c2e08217019209a419b82ad014a064c3e5827704ea014c3fb82850152050c3df810281530ab440282c102ba07ac3d9814d05de086c345867701520aa43cd857505d216e4414883884372d840948b3a8193085c04f8053014a010c2e0815d0ffe04fc0f587b3029a0bd412182ad03b20cdc3eb827d059219fc33d89510116199c7a480c90fee0b2c22081e904922d8401c81090589032613e82f502ba057c14d829d0532) (ReplayFast.packedGroup 6 0xbb41d543139546034459342f985f207a45e6430f838e129c0d2430d835a05b41d242fb865a056c0ab8489066205640ea839f153e2194453802111f90be60f48bd5070e2a6a17bc36905eb1b1412a42f383f22742178c027004a2142177c08f000a1aaa176c6b904d5010e19d833d17cd0006000804285d300041b242e7800215ca172c0010d5d0b56000834c85a7000431b42d1800215da167c0010d810b3600085f08597000426242c98002264a163c0011db90b1600085ba8587000478942c180022102155c00108ad028e00080a2855300042f142a7800225fa151c00112110a6e00082aa852f000424542958002198a050c00101410a2e00083f48513000418b428580022152046c001011909fe000888084fb0004178427980021b2a139c0010d9909be00085d684db00042e9426b8002176a132c0010bbd098e000873284ab000436e424b800227e2124c0011d9d08f6000848e8477000479140058002001211bc001123d08ae000835e844700044de421d82b605543324219800227520c5c18b043103e600080f884330cfc109c489090a0f3a0c5c33f0912121436881e5043a016c1dc815502ae03fc004818b076e0dcc23f848907f1062e1db83db00960cfc196815b02aa1224198831f0b621744009839b039a084c10c822b0446048413d818b07022e445a18bf7035e09844ca418b8316221c59c8261174508ae3918bb28447088c3918b908447000419c818b07022fbc5f980a3057a2fea109c00109120cc4290833f07360ce45558213044204bc55780a3057a2aca110c47f0869087619f8489090a1b44193833103ed0866198832d039a122419f839b02aa055c0f48219042e1cfc49c88fd132e03ac5af4219972e062c5dc4217837206dc5c34213954e264454f421180021ac2107c0010625081600085e083ff000430441e993ba2a9c1c08bea83bb0a940254137826e0ca436741c38b5e14320dfc29f1e65065e07181968333066411f41bd875a1ae430a41bb81a21ef20d4c2770a9e11da0d0c4ab0a99057e230843482bb11342d541518ae2272c23b414f8352089c0d5414788c616fa0a1c2330165045e2268352814f10dc01284b9022e029a09fc49f030104f615d8138825707cc0ed40c984b20b5205fc2e10249027e1488502810708140e140818522165c2998f2e80fb1cc40db864b0c5d014e252849280871b342ef825d0c2e1a8c11f40018b82000402980431e5e01f4101404380a6000415e85910b82010c040823d061607844d581e281030004797804300020af42c885c1061e050a021c04300020c6c195868880fb000415e896d0871010e0298001057a17040218207040204fa029c001057a04cc2c740439e5e00062e0814f000208fc12182b500fa06ec03e80430002014c04181dd04860ad4156823f0bd2051c0a785c104020cdc02a89d705360a74129801d02e61b247608081086a11ec29040819d82020203ec0430002014c04181dd04860ad4156823f0bd2051c0a785c1094e12ac25685b9139605cc03e8201066e015414d82530a3e02060af8151025602fa03ec05301060774021814f095a01f40b9800104860ad425585b9028e1fac3ca875480fb05746908d411a72252c69b40438002090c11f80c9029d000602981dd028e053c2e08269000208242488015013217442308211082206841f8835303a60d9c210823308fa134c2d9400182ba020c0ee8053000237ec6908e0500fa10f40a78277028e170404f83e10f821fbc416807108c206f4208876680030574021805303ba10f40a7827704ea051c000843f1b9234e409481bf0f81000603e815d00a6077421e814f04ee09d4138826904ba051c2e08001174e2eac7338e611ba2350409480c50f821e9431086230c4a0bec31986a70e321a442a48e57095a00740d38081054a0ab411c86c301ea0cdc3d387a305a2083c11982890d161d347a5803f03d102062e0824106c2076a03ec14f04ee09d4138826904ba0574021805303ba051c2e0800103f2080419b85b9055a0904170813d010206fc7308dd11a820f8403e41bf887e16bc72f413d829e09c413485c104020cdc156815d00a6020c12082570bd209dc2dc813d1c09051e041814f037e11940a38145056a090a0dfc14f010616340df81ff08d2051409c80c9047d051613882750289084620785cb07e107fe00a82090fd61e5404a41eb8922124a0eec3b50b820f0a0afc15d1cce38146e88d410252057a06cc2b51e81032610480d9019106ee0d2836103bd065e00c80ce82bf1ea43dd85430f81053e0418053008617040ae815f0e56392c21f83c51c8d020e2e081eb071e053c0dd8309062a007c026405380a6020c0a7c2bb12f9020e0298251032e020c10c859a8107014c128808301ae0a4c11f408380a6020c0a7842481af003c4d0408381ae020a0a7c19700a6094413e83230086057c10b81dd03e6090411f844b08fa10f408e841f03b20a4c06583b5029e07b44978e0f087e3a0a0f6ce771cd20f0466d41dd832e116c110419780a60c8c098405380a6065c1568130832f014c10888190b49014e2e08197057607ac40c81bb0612014c19b41bb83d60aec2e0823b062a0784186801e832f06ec0cb85c11339065e0dd821303fe11ec121846108c60874183819703b906ee10981ff056a1704156833703da))) (q (ReplayFast.packedGroup 6 0x2d3a0c7c3c1169d0636030818b0aa506260138b41022a2a42023c0470a4a05e62428424808f009c0ad8157162a011c55e8069001a042c5a380610aa62ce41dc81e5048e2d3c09684e316b616542804047804e011c0b2c02f0297173c59b40478b9e009c0a58b15008e2b9c086816187862cda0a5c027008e2b9c58a8247167208fc06b8027065a056c0aa8331063e174413d868503a90436013833b067a2d0c074c5b1168d011e0138b1502b6055c03580e9021a091c59c849f001e061408581e5157a173c59b8109008e039c3a540478212009c13685fd01ce011a086c06b01d2009c58a8157021a2af42e78b371dee042430b879304c90436013810b1672009c0ab815b00d22d1c19e800d00d603a416381e50aa5042e0ab815b0c1d03a60138ae702b6055c01680cf00d22af2073c09d1521033e0138ae7006a2d1a066c02716ce2bdc07c8b40816f009c196832706620c7c548897107122d0205ac3bb04fd01b601884e30d2d01661ed823680530af41214027886201b405a802700b23cbc198831f0012004c10640278052009c03680b5057a090c12e8241048a165c79781e502f207e44598a9480db0cec013806c816b009c2e7815b02ae02d4003801b0026033454f8a8915262acc11f8243006609141528a8d016e2a143078553152a079416340b7951200cc1cc8237087e0f6c1db8aa2816b009c558815502b2033c12e8027016a1944362878b156502d60aa8159019e0974014802702b63c0c76281f9118d012601782048053009c02c8a96804f00a402c85cf02b605540ab815901ce2d8c0248025004e213442780eb10b10126014833100b20cb402481cd01d2173c0738b63170e056c58e80b7004602d43a8818908b902de01480e900b2173c5b1815502b222b407588be809301642e780e716c600a41bc815b02ae183c5638b1d0cea00bc2178bb306760e041368baf0bfa184c0ba83b90092008c05b40e781ce00a402c85cf08fe056c2448331063e05642178b6905e62ba41fc820d07ca07ec462802310fd039e21780e681d3056c0ab815910be008c45140e7805211fc0ad815502ae05640b080e7004a06d401381b3109a213c0748853057a10c4326885b08be0bf40858b910c1e0fd2085c5c30052052c1c28383021610c459a85af1665042e086810b09b5039e02c832d02b6055c19880e7039a183c0c6802902ca008c1988059065a039c0e6815b02ae183c2e781590eda063c179889102b2055c0aa88a10eda10dc13680710c2602dc571418f82ca0cc402c832d01ce07340ad81570c1e0554566802f013a081457d865300260ffc04841658662016419680e7039a056c0ab860f043a1d2c0b28b23159a00bc102826d0ca6184c0c7825d0e7208fa0b2c32d00b20cc40738165039908761988059065a039c0e6815b02ae183c0c6c3f502cb056c0ab860f0b9e0bcc448833b07560c3421940e782c2039c0ad815510da055c42f80eb10ed039e014815b02aa055c0ac8023114622b407381650c1e0fd4073843705e601c455b810915c505965c8843705e622f20b0c02900b20cb40ab833102b205840d781cd02ca062401188a301da22fa0c4c15b02ae217c076887682cb00a40d7833100b20cb40b081cd02b60624011875102c906260ac877302cb081432386530277063c0c6825d03f2077c0f289cd02c9010e0ad815706760ce40218069179900a62178028825b0af40254029843a00a45668b2300b2062401485cf16d2042417d8bb3005e056c0aa815702b204b457d80130276033c0fc825d1d8a194c10287970eda1d2c7d180210f1d04b602c802900d604b210ec0290b9e10bc5b480870012004c57d80330439021e01c8489001a021a10ec15b02ae183c5c8800900c2154c06681e5031608fc5e6824500d2010c1634189805201b62178a9e805300a410e815502b201b412e80cf0026001c544805915e60d8c3508ef5047e09140ad815707f6183c2a983a515dd01b602c8189005201b4579821d858a1102036c02906ba004c10e842900120f6c11b802f076a3d6c03644418d5616d20c4c44103fa06bc1b186ab05e60cec2e7815b02ae0624577860f11222632220c18900b22a241798a9687f7173c1798891067d06261b186ab058a00a62e78a930052173c02c8b6305e6036c57440298b9e01645b182f315d20d8c1fd86a50c0a1a8477a85f502aa056412e823f019e09140038441157e0274014818900f70f9403d42f382aa056417943fb80b2173c5b1815502b20fec57482f38026173417943fb8d56179c3508ef500b2173c5b1815b02ae01ac448860f07f62d7a226c1af02d111062e7815b02ae183c2a98b5f074b07941d2443b9d8a3c541b1443786760eac0c6442988fe12241f8821c883b2da41facb2302122b3210bc3f5042e2ee2204c97510ea008c45c44058d4e1b141b4435f97660d7c54b43f5835e06dc5cb43c39dee184c13643ab840a194a1d2c1af02c90bce009815b02aa04ec1798092822b12241ae811487333c2c319826a822b0e6c08a403f82b6055c2028921111a00fc4dd437389321bfa19fc33b067d0d961f2823686bf0e1c5dc434d835e1172096cbb308fe056c0ab848906620c7c57d83f9041a07ec096886100e6242a1a0c20510b90cfe002853086530ce419e8bd0864300141cc4317877a07fa176c33d077e) (q (ReplayFast.packedGroup 6 0x7941dc83d5076e0f6c021833b083a2a7c59180d10ed9010e0218adf15b6028c56b4043808600bc13282370c2e107405d8b2280872e045bb80a316f500fe01c849f092e012c037800709360cb40ad8157064e096c1aa834f085a08fc23b806113e6097402c8065007e0d7c19384850072126c2d5849f065a055c198831f00862e6c5af8ba9173e2c6c270802f0b2a04243d082a880cb00e424b832d093e0cc40e78327090a126c2d58157181e302c60a8b73154e2cac2ca821702122402021c039093e0cb424d832704b6011c0ac88070362079c0218b2f1832034412388ba80b300e424b832d093e0cc40e7849b064e096c023815915722b4c5638ac315b62a1412381b101a222ea025c039008b0d640044043950a079c55540398b9e00e40218339008a0ee41614039808a122424283d900960164022804303160ee402384890072154c0858b17152602245af80d10b262dec0ef8069095a1c141d0886f16e5012e02c80450086062c1dc8047005e00cc02580650aa6042c05b806b15120bac06881151606164c57d84a50e0a2c2a035c04300b20194022818b0aa6042c013832d02b6055424483310b620e6c04381e90a4217440e684dd02f2159c1104065890a12241ec8044809700cc0178059008a010c0c58ab915c6154c2d88a8d022a2c8a021c0430c72012c0aa8157064e121407880ed018e23e409685a917c615e447b405984260112021c485091201141ec805917a2019402385cf16ce010c59080d1153501961028bd900b7137c11e4059808a122424283a3079d012e0228213025a012c152805b15ee16c403d805915922f64013832d02b605540ab848906622f8c30785d1076e2e345d7852102be08ac54d839b039a2f740d7812f05f2265a02dc0591592011c2e78b670252056c0aa81570c1e2e343da80591592016c2a981e50b9e2d9c019806b019a0b1c15280fc80b701942e78b67008e0164564804500d6016c5908a9b01a2010c3a480cc80cb0a9c5e8405980b22f3402384850912011401c83d10b9e2d9c2d88af7025205540ab806501261e32032c4850912011401c83d10b9e2d9c2d8806515ed01662428489008a00e41e885cf16ce00bc02c83b6812f138411e406580660194049c1091641019602382650c6a04a40ee80f4808b04b40ad815502ae07740228097019e0ed4025809300ca039c0ec80070122011c19c80d301aa00cc094826f0c3e03041618313077610fc61040d595fe10fc58840d38672011c07c8aff160e0cd401b83bb0641024e19c804702b6055456f8acf087e03e455b82ab0d7a082c1ed8093002e0f7456640cf876a025c02280cf0b9e2afc5b78b8101ce13a4079800715260224169827f094a2dca067c15502ae03fc025815b02aa055c55f8b6f00ca039c01a81d9000e02445744097876a173c04b8031005e2dba04bc3b5008a07fc1de83c1180101160ee804702b605540ab8be30b9e2d9c0678ac9008a025c03d85b115ee04a43d7878d00821d3a04bc5cf16ce00bc111404596ce00bc5f1815b02aa0ca45e8843f09d2012c066800504d61af431983af075a03dc1ed8045012e076406a40cf8b9e2d9c5f181dd02b605540ab806500c2001c1da832917a210fc02580cd03b20242021c04702aa056402187710b6204a457b40b795de2a542d88115172101ee19d8339179901a6198831f0b620832023c047004e01a45a3807b03662d02034c069008f009c023842316a501a60138069157a01ec0c78b4080d302dc03d83b9004e011c5a9815b02ae00e4030889300ca01a459c8a9103ca2d040c4833916860a1c32386bf00a62d2a05bc07b0772009c23f815b02aa055c24480b700720184006811903122cdc5a18033006e03a457340b780f60ee40138abd00620ed45a3407b804e02dc55e8165004e033c03d8ae6819f056c0aa85d1004e033c5a385b1168604340138b3d008e2d4c0ad8155046e0f6c04b81f9086e06b444780d2821b009c0678b47008e2d4c0ad8155000e0434573812d0ba202442d8809316b62cf40fc8b4307b60a0421b883709ca1bec0bd851116ae12dc0b0410d804e01ee5488027016e2af404e806b065a056c1938331063e043403d8b43095a129459e897103aa08340fd81b710e901ee01380b7157a027419d821104de079430181df03f201ea086c027162a009c05b8abd013a009c05b8abd008e2d4c0ad8157091212142e78b370926042424d83d910cd02de01380cf168e011c5a9815b02ae00e40348b4101ce06245a185b115ce043410780b700a71254029410d804e00cc0a540e782b6055c0c640cf89ce009c0868ae701ce2d0c1ef8f750d7a0e8c067833d0009039e01381b501ce012c15e8b5a836b0e8c08680cf004e2b9c5a784e7065a0c9c198831f075a1adc35a86f3036a124c08983e1094a2cf431d8970836b009c5a784e70746011c5a9832d02b6055c1938489090a0cc418f8495093a126c4b88b3916820f3c27f81e503ce019455e416182422d2a086c027025a2d6c073815b02aa174459e84e7067a009c2e78b37006e1772073c027087e052a023c027065a056c0ab83270a4a011c0738abd0c1e096a073c02701ce2b9c0868047048a173c0138b37005e0582073c04701ce09142e7802d004e2c540ad8157166e0584084874a81cf009c0734161804e058458a41b38776) (ReplayFast.packedGroup 6 0xcf419c837906de0db41c18e9306be37521c1c36f1df90dae19d833d06723a24089c42306760cf474e8ea31d3e0604752856b1d4216542af8113108d072e2af884680d3060419e83390676072c7528e891d3e107c1b580690856368c0df84231bb603442d18ea10b2a1e1a1b5c33906760cf47448e9f03023a941cb80590856376c21180dd0b463a846d1859506c303443c341cb835a0cf419c842f084e12941a98e931baa072c1bc836f06bf03246cd818f8e3e063c43c41cb884e0d4c0e543598e32189438f41cb867a0ce40c08e95085e37547498427035a1ca42d78813063239a428c81cb07ee3ccc208878900461da21a9c39300d1070e246851703850cde2d78318865306fc1944331866220ec40784b70f9d0cc619887c509661f32198c4b9096a20320a9c58f02a61622196c29d0add0c9e19381e71d6a39dc22c8dde864f32f467d845919b50b7616e81530e5904ce09985aa857b0af42c842958afe02cc4bd831d12bd07661e481d8843f1ca419340eb81a2366a064c339067a097413080c91cd1029e2d7876880e31c643c5404181360cf403880a70082205c40587af0ef203ac0118c68814f30d46538cdb03f60a52038c33b0f1e1e5c3ce878d0f22087c03880a6865303443a3418d8f0e15e43c440c3818606342a443278b5e1e22179c2bd0486164412e82f28643338419e8329093e32bc19083268653334c19e8caf048e0c9e0a584e319bd0c861228247047e0904669800f03050406080824a861b14dc01482e302f50b9e4bc8ee70de9094e12983e51385088e25582e683c7088c0f1830d037239aa18fc4cf0a450b5e12182d7047d0c66130896111b2152a189cd931afe314c6ce8da11b3e06dc224430d835e078a185c1b709790c1e01b80351941038618c831d056a0382182c1b102750c0e10082ad00950bf620286da82770ce412582631dea179c09d42fb89d2098a17cc28d05070a0c36c42f5853a096a179c5ad029d0ace19e82b284df00d41ef826e85e306c417886ab0db50ac60ae82e305610bc62f3864902750bbe34f86a885d709144a1817a83eb0a4c0fa42d1863a0b42115c22b047d0b9e13b810e829f157c17a8546821f0074064c14f021e032216dc26900950b5601b82be85a7186431842d184660292165cd23006e351a163c4e905510b1619e82cc808b011416842c389c603ce01b80f2857f0cf410282ca8573099430b8630856f0cf401b8204856700d4102429b89b21d0c26942978e7a134a14ac40905e221f401088c084530e1c243405f844a08a402f42918482060c11f428f80620ef4169428d837205a213fc5350aa909be19d82ee84db0cf4173405d89c601720acc03502b1029e20380a684d700dc34342538676016a0a8c08b02a108ae14c822a81070054041423986760b52015c387036e00ac36c4235822a1b9200fc301003d08ae1168f5280ef1a3442b884f00ee2142111c1e3190a06c463d42218e2a06d2035c3b5078e0f2403583b681f311dc13b84ab01f1045e15d8315022e078210ec25304ae012a10bc387138606d2109c2bb01d9084634f86490d323b2409d420f939e05a2101c37f0e1107fe068838709920d8a0f7c01d095a069a0f4c33b0551078e63a8e4f036e39120eec01904ea0732034c00d00d107661e3805883ab08d42d941cf83f60a6a0e6c23f01f303e412141b5867608f20d5c55b060a1b2207cc14f0356275c07c41b3884e107c02c414b82961b3a0cfcf6f02820b6c092419d80263bf20c7c5f50c390636313871a82b30eec0ac40e984c203a2045c2690115062e01a84e70edd0626272823c813f0b5c04f40cf88c2033a0c2c4991e75060e17f818503060a4c0374181857a03b612082430522078c07681e082f708e42c740d3833a067c0694179846602b2049c5190816024a015c403005505961c08c6c81ff03fc1bf88b481ff1b5471140fd81fe03f40814161871206e40b48983097d055e0f081df05720acc0ab415f87ba270c165415b8b2a24da0acc3df0529055e100804a82ab14b40a5c655049504fe0978de3085e3a8a097c42d0862376a096c389037215f4222411984ea225208bc24112fa007a040c2bf01020e3a058c41b0161045615b85910616090a089c1330b49043601b802f1961042e01b843f09d20a5a013c027113103f6181814881f30b5c180804a81ef003c00e84ad034e267c06b813f01a70c1c06940f58b0a0952079c33d055103be14681b10ac903b6183801e81d33b1479080c481cf07bc10081da80d3125c1ad83cd00d10326121823f09fa0b5c0254027804e032206ac02710e1034e013865c819f009c34a40cd804e045a040c0270101027e013809e818f009c1f740b7804e0f12051c0270405024e013828e8113009c44f4087804e1b8a03dc027130d01be01386c280d7009c25d401f804e007a034c02707150196013836a80c3009c1b04059804e0d4a025c027066d011601a8004807f0ce41a38ee3049500e624f8582804f173c013847f007e10d401c8045001e127c24983750011011601c832d064e0114211825a808b00e401f8027065a0c7c11f827b003a01140894047894a1b8201fc12d007d010e1ee820a807f00fc01c832d064e108c21680ef0926128c2ac823f048a096c01c800f02b6055c3078047065a1224242833102b207541cf818102ea)))) (q (q (ReplayFast.packedGroup 6 0xa6427c825b05be01da064c7f50ff213cc09987fa818b010419e833b1d3d0256020833d067601cc74f8181067a010419d80510046108c0398ea1083e05d40128ea50b46165441f85090a0e20ac425840d12ed01de01187df03221f52020c051004a01bc46781f903de008c19e804100ee05d4216841f084615ac1988e751d5a323472c81af02661f343e484f30fa101de0288391036501d619e8e751b5639646468ddd035e04ba020c05100460322012c06f00a201dc1a88023076a033c0288077001a05dc007800700ea07e4011833d018a1c0c1bb80950952060428f8423083e109c217831d064a0cac118856b0b56049407180fd02920dbc02080e1004a0c9c3a940c5818a1c72067c05100ee00340bb800700ea07e419e833b016e39cc0fd8d5d012a0244207846907e101de028802300ee0d6c24b851f018b08c437c407780ee1304275407780a20d3c249407583f2008c03781ef00ee106427584c1034e005403a84cb076101de06781f900de07bc028802306b6031403b40cf83f201bc0f780510046001c0d384a7095614741d98112818b0d6c24b851d076501de3568075867a0cec6d18015003235740b98c8b0be6376c06e80d10ef601d43a3405180a201ce01183b480a307e419e833906761234744818100de109c216842f1d1e3a542db81ef1d2637542d78e6904c207ec401854b1aaa1c6438980170c4a058c062812701320f6c1b3837103861434746851509ba135c24a847c804b35946ee818d00ed008e03981930046033c0398051016e0cf4037842d033e0f3420a8417119e108c6b48cf90ad63abc648809d037d008e05b80230a4a033c03980b7067a0604216819f004a104c20a88cf0ad60cc41b040258a4a033c03980b7085a067c2408413082a105c2d18811119e1d9401281ca833f067c03940cf80e602dc19e833b053e033c24084170846087a14fc34900e5064e209819e831b32340688daa81d7378c6ee855f1bc1037e2ca819280f7145c7474073816e0cf419c833b1d1210bc6ea842d1d2601446aa8d9b01be102c20984170a3239a403d872107e6320c06880730e8d01ee13087fd0eae01d403d40df816e112c1e74051816e0cf419c833b01be102c0288e89030210b421783cf1d2a1ca46ea845119060374075818c83b30cc414f412f81a21dca06fc33d067202dc028833b1d1210b474980170896060421783cf07a63a546ea8413080204bc28c888303c5014602883571dd5014619e80df016e0cec645841300a2112c211833b067a0604752806f1d3e3a842d1859503b10a7e1b0835e843f3a8474f818100de3a942d18595191607663b28811004b00943e84051882e112c02880df81be002476f8017084602dc0c080c280a3105c05b833d06720cec1e88e8900a23baa06fc44b016e037a039c77100e61dea0eacda51b5216546d3418d831a1dfa0dfc7610eb212cc3b14193832620fa0cfc349019f06cc22580590302033c1e584230856030a067c44b06aa0d5c06783b707a9038619e8e611b9231dc72e8d8f01a21e1c2ca8e5a810f0384043419390961414415419189e61f6a074c42703b203261d883e7036501be03780ec80f701cc074406f83ea0ab415a806f00f501a606c804a804701a40c88339067a10b4749842f1baa008c00b819f06da032418f836703023a540d687290b5e0c644178803108639a428481930fe1067e0348339067a06442168e93085e3754011842703023a5474781ad025e1ca41f580c70b5e033439d844b1086212c279882480d3107c03440a7867a067a034c0a700d2008c0d68181067a108c2d180c3085a06cc06383910a32005c38181d1054205d444b841706be0d8408f8179033f0dac19e8eb90302087c75d417982f2165475e84491cf905e675a84491ced047e1ba8de081870cf419d80c31bb5029e0118181067a0cec21780131d4a3a7c211841f1d42168c6d185951dfa33b40cf8e21023e0752034c29f01c5008e0118339067a0644216806919d235546418179013a0ce419e8e9303023a5439480a6825f064419e83390a320cdc734402386a606cc1c8842f037e0604211841f0b4604bc034833d02f20dbc1948383070a008c1ba80d1008e15ac1b087830abe3af42ca8eb480471e1c0118810870b011c0e5c33d030232546478595192615ac0e58c8c87070cf43b2874706ea034464a8595191d0dd66ef85951bc90dbe19e8d69192233e41b5809d0e8d0ca619e8dad1b6632c462b8d090b2a0ca21b5cde1192203446d743619d663ab42ca8eae86bf0cf43c388470eca204441f8023096632321a9c33d067601a46768d5d1d3e06047528423083e3a842d18595191605e4194c09d0ec9075608487a0825f0cf419d8069085a33b46ae812f0862322c0bc809d0652368a034c181067a0ce419d8069085a10c40978e890846030e19d833d19163a7c7528ea10b2a0ce4744841f01ba168c1b08da280d301a419e83390676322c64184270706107c0618059079a05d2061c42706a60752034c06906d6109c1af80c3083e01641e6817503ab074400e8efc81870d7c034836b085e0cf419c8e931baa3a341b78007001607446cd81bf095a0344064877701861dd4259819303aa1e021b7c33d00d20ce4746836b085e375474981ad001200741ba81d11cd211247938e9086bf01a41b5842f035a) (q (ReplayFast.packedGroup 6 0x1c13a80631b86361c0ff8e2c803f00ac0268e211bf60204716801f010a091423b401f810238b400f8e3100df000c0328e3306d21c3c32a82f700ea001a00fc06f1bf602047168c69009a007c7104081805631a404089e51c3102060268e2107020ff2032c25d000d007e0968e2e800f00ac0268e21047e090c1228007011622647188d87003e38b463486d90d42184c32a86310d9e020200fc30f003e0932003c23f048a00ac0268e211bf6025470c8423011a08fc2538c69039a001c03240959bf608fc1228c690006013471083810d8e1a847698ef51dc608ec0b5834309e238ba046ce2d010b0be463440638f8600ae04280631c5a01347108e0b011a38cc2188dc30056361a046c04d1c4202346fd8095004e38c417e83691c321c3c24f86550da60a4204ac00f18d238641c481b703f902360268e21036207f41c38c68810b018c716804d1c42382c6c380851c6610c46e1802b98d2034401540858006018c716825d010a2264718823f048a0b5c367814b0e0e1c444e385ad1c5e057427085891c69021670580631c5a09746fd81b1047e09140268e2102d20a0c63440638006382c03c8e19010a125c03186e1094638cc046800f0522107c3f382e502a638d2046c0031c660b9471a830d08710216342800304ba08fc12280631c6238cc1308dc30856107c71782dd05460cbc71a40819c6610c46e14079809a38841fe838118d101de001815480c7018c037c4231c31018e38284a300c637ec0268e2101aa009c44c800b04ba032c63480db070234a40fe843b035a07e40bf809104360262031c0031c66018c1728e35022a051c15e4063800601347108e3307fa0df41bd852516da2dc412e8261047e090c6e1853d054a10ac11a8e350dde06d404682890276021478e844301de12bc39383e30bdd0136037804d1c32018c716842d084638c40018e33095a00740e6825d00ed01be0268e1900c6382c716842f085a370c71984231c6211240db8c68809b01340378063000610b4719801d095a38b40e6825d00f212b4793407b80060d02026c06f085e0132039c0c706ed01be6fd80631c5a01bc2568e0b036204ec0c086ee80df37ec031807300dd01e6718807785ee0da4387865500eb38cc37782eb087101ce716801d039a10bc6e18dfb18d2097403985f900cf188c0334073837218bc6c3406f80c638b4705842f1b8601bc2168e3280df06c413089610276201c329869d0f7238ba031c063008e3862031c06300a237ea031c063094a1c1471840678e3e361a032c0031c62361c1228dfb0a36370c31882b90c2e19140048629002a0794694802d1992144c12d821506561582031cd87048e0d2c717404d9c16370c6c3804d1c5a0146252875a809b1a6c634404180060b1a01cc03507c209f2012c00309c60952011ce0f01023a0a010c04b039209ea00dccdd19b60c846714013898e09fa006c2a900070cf419c8073067600347448025091a000c2568e6900263b1432781630036143c19c800d00e60cf419d8e8909520ce40068073067a3a4c2d781811d29006e19c8073067a003419d8e89094a01ec74640038072079419e833900e60cec0068e89004a000c0108017003600746aa8dd51cd2004c76286530336008c03c8129009a3862011c339067a01cc006833b1d12320c00b8d55000e00e40f28023013602740318ce880430cf419c8073001a01040108e68808300e419e833900e60cec0068e89004603e4087818100de3a4c21e826904e23a3c74a81ef06060804120804b0b5e0b8c41284f9109500e619e833900e60cec0068e89004239a400e84ad01f2043c0c0806f1d2610f413482711d2a07bc18182410b5e034c3f04021804a0ce4039800d067a004c76286510d8a0cec7448181085a3a543c58e9280270cf419c807306760034744842d085e3a4c1308dd4801b0cf4028833b00e63a7c009833d00a20cec039800d03023a92009c33d00a20cec03984231d42368c12282471caa08fc120800f093e060a006c41f084615d42d18025067a014419d80731d4216543f68da3004614bc3fd870b0e1a186432480b90176041c0068e55001e05d464580c300721f7c0b682250fa20024010801301621d9201cc02300a201cc19e833b08463a842ca852f0e1a19246d1870b0c3202ec083800d1caa05d4383865b083e15d42d1882103ca1b5c0208039099e3a72006c33d00a20cec03984231d42368c011816b0bfe07940068cec80a310b40d9818100ca008c039806f085e037419e8481072205d428c80670936125c028406780ca0e4428c802302ea12040c0807300de10bc06e833d06b6001c211870300a3029c2d1856b00ea072c0708051037205e43e84065883e01cc037842f01ba0cf42118181084e0d9c2d180590822103c467856b03b10146039833d01d6047c42340418046208427b883e801b0034033402580460ed404a8041004a014419e833b1caa031420f84231b463a8412380c90fce01940068ced03ce01dc16f825b065607da064c0230191019619e8041067601442118ea1083e031401280230fce033c1ad80e300b20604032846301be3a92071c3790082025419e833b1caa01446d184231d42091c062839719163a740dc862d0519033e028841f018a108c3f3809500820094011833d0676125c1a78e9d1396145c198881b107e) (ReplayFast.packedGroup 6 0x2540d880d51c3e00ac00140d5830202c404a81b1000e202409d40b582da37e204ac1811c0a380c05880951bee108c700855f022502c603f80290162383400384ad1c4606040b28e38816301fc00381811c7213a40588dfc81330e1c0af407f8052129425184a7000e060404c807f1c26382470a83dd000604cc08a86491e3a07e405a8e070846360c70880fb0c5102d62cc8c6280ff02640148181000e129405a8007101201fa05ac809003e319a04cc181005212940038e0502ca37e2042c0311989018e1ee823680530214014818100c605fc13b8477084615540ae406382fe06040038063010a026405a88090176001c0bc81731a5630fc2768216816b31846fc8d21016a37f204cc015015e05bc232814480c705fc0428029030204640038423021e0974404815900c6060c04c80d4830704bc0a38e38823300740e982090b660464168417f8dc200a20bdc56f0e820a7411f41799c56349c0b4c2b3026505667028dff1a4200d40498096816b0e1c13740638dd602d200cc01900c503fe00a8efc81ab00740ee81cd1b8a362412e80df18e102d607180ba80f3138c05a402980f202140148df701aa386c23b842d048a385c17c8c64805300a403c80d5010a001c13b8477085a03e41218245002a03fc0bc815d0aba0a7418181a1035a05640b486411da6196c1b184bf1c4505666ff8df902b234820bcc31b063a0c040eb81a081ab00a403c808504ee06a4121815d056a15a4025830303920682055c56704b500a6042807904ee00a203cc079010a001c0558e1d1c6e03547148e3b0776056439a8d310d32074c32d81ad0405035604280070b96011469840ab8302001c40480ab01763c7406a81778dea385a06ac177010902ae003818100f203540bc8007101202ac1c684c31c4905e603c8181010a00740e6825d019605bc09780071c7a00e4699416f8ba208240e982330b6503564048dff1bfa02ec34e889b18c102ae71180ff07f90276055857e80f305bc06a8007013a01e20b2c4e900fd02760b780d502ca02720b9c03501c50596003880902e60e340b289a682e70e34712416f810a035404e81731c3a38ec0038e43003a05bc315870b00a638fc12f8d8882df043c13882690196077400e803500620024698816f199d05ce04280d502e605de70f801d011e07320b9c08501aa0274029810f04ba04bc7208e3d0bd6362a0b7c20903a617440108167809e0ab40ed40d58e0a0316158843902f600a204ecdf7012b001c6ff83bb02463b8c1a3408f84ba04ba039c059072a01ca042c09d000e02140c08e1509d237d404a86851c1a031470881671c1202e405d80d501ae033c769866b0c92198470785951b06091c4ec852b097212d404784fb074e0b020b3c42d01290316127809d810a381c04a8e0f085a3824003809d18c502160b38085012a05bc1278007030220240b3804d816201340698ef5018905be6fe842d1bf2001c0b6c15f070e31820b3c0950d0a02120aec1ab0485021604281811bee387c00384e9003e3192042c181012a02140038809071a007c636415b9dc6034a042c007101210b400380d31dc60212002c00505dd0556049865282a702e40b380d28007000c17d4101800604020a5c0030295053e001814e8293000c0e74045800601120a3c00305ed04ce001818880b7000c02d40f5800603d204bc003012d012600180488003000c000412f80060b92096c003059d04a600185d8824f000c166412580060b22091c0030545028600180a0822b000c145411380060a22083c003050903be001827881c7000c14340e18006263206fc00304e5036e001826481af000c13140d580060952069c0030495033e00182488177000c11e40b9800608ea002c0030009026e001816e812b02ec05c8df5012a001c04d80031c1a384c0038e1509d2095433584231c22360c123815b1c1d030e00180071c1a385417d8649037227646c1409b9c26383470784e3049e026c70840bb830202ec7218e03000e13a400f8c70817702ec04a81810dc2030c00180071012098c00f8649018903266c289d91c4d03166358c6f0b423142061c24f0129015e467872f00ad02ee0c080950172000c6fe8e05000e13a42118e010abe095433581230a5102e637080948163007c63540a780060d3204dc00305e5025604a8e1d1c0e06040038df7013601e603c8e16805700ac324820e80f3000c70f84e900f1026e2178dc104c2387c00384e900de319204cc0351a61025604a8df51c1e0e340034095813206040038809000e060404a825d00de001c1c68c6c812b381400180948133060404d80070132202400182630c9208fc12283ed089a31aa04dc181000e202404d8098813b0e04136409b8006098c324823f048a11343828c6d18de17ac62840998006001c70280959bfe13a4489824a8127000c102408d835e04ea042cdf91bfe0eec44e8c6080e7005c039408189ce01fe00180798b3a08ea03ac1b1005501be0d7802a80cf024c0ba406586b21e2a031c2770399013600181af04c600ac324825d139a0a32015c00300fd007e0018472800f31a40408e2d009a388400384311b86019436c80670d4d001e0318e31000e01bc7164007803e01e470c800f093e018c01584a7038e0dcc06b8931065a1354118802b000e09c416d406398d20194015804d1c42))) (q (q (ReplayFast.packedGroup 6 0x391c02b8e4a829b01f409a81810196084c0af81d10e52053473a80f918fa06e437e415f86ce057a0a6c07d030204d406582130052044423a4135826a06040c381e3042600a40b78e4d029a371a0cdcdc70556098438d878a82df05bc6ea8dd90dd210fc2d7812f0dbe03d20b7c261009a00dc1558113000606c474c4135803a04d40c080cb1cd239c4001812f055609747bd8e068197007400b84ad0412043c0e9816f0b66032c116887283230984032418f84c2063a0c6c12f1929046e157811b0205031e65f81471981027600e8017084e031c04e805882bf007400b815e831730e40a38c36831309840974183805e044a0a6c037022500ae01b802a827f002c349412d89ce1bda088c4e709ca39f2011c0231c1d03e62d78e7c818b03cc014407d826a0072028c3d31d263a6c6758da1190e145c1df863c804700dc10c401d816e007401180f900a2003c217849f085a108c1488d151a1235ac0238d69048a3594367870b05a6311a028c01d00a203e4011807d085e345203ec02301f210b46b580c51a12351c6b28d5504c201f462340f98046060410980070de20442071ccfd09c233da062c10b003901fe04580e280f7108c062401d816e0072037ceb3028e3aea00ec42f04260072026c12f1d2900760118029003a34e4026842d1cbd01366e4806f009a391a037c4ad031500760148023003a01bc03d842d1ad501ee0148033085a39ec03f8c9280df0074011807b1a2a06046a38d6d04c213940378c4680f700740118181029a00cc6f2807b1cf90076011835d095a007407c812d1ad6062c09f412d803a12b40e6825d004604b409781811ad904b600e84ad039a0974011812d025e06046f2414d89ca044609280d68073321c06f8da0804710b42178039004601140c18d1d09ce062468d81111a22011c24f800f1a2e0534148418984b210e2088c0450046139c05d869d0d52346201cc42f008a00e40c180231a3a0444688849f001e009c1488d1b008e09140a58d168223347c68c81110265008e0c080bd0306008c0c3842d032601141d18183085a062401b8039031a127c00781910522091410986eb1a56052c698418d806e02ec34e8213031a34b20c9c89904b2127412082ff04f60c8c0988862831b1aa46924189808a00e4006415b82b60d120c1c181008a00e41d1817f81ae0aac08c4179874602e406b8ec90c920aac376817f03f20e3c359887282ef25f412d40f79bae00146f64039874600e203dc26100f500e62748332804703dc25680231e4e06041d180390233084c014403981ee12b40118423044600740e6825d085e04640c481771bae00e46f64177806e05dc09780051bb105de0978dee823300dc07b84ad044600740e6825d031605dc09781788217007425681cd04e209a40714023830203dc256801d039a09c4134802301c7099c054804a80470e8c37880f7003a12b40e6825d085e088c0c18023042600a40c680e30232064c0858df28327051c0978df081c7008c01b80f7003a12b40e6825d0446062c0c98d7d1a7e038c04b4193828e04bc6bd418d803a12b40e6825d085e088c0c6818b1bda051c6f5418d9aee051c6ba414d848a052a07bc213057e0e8c0c640a185763dec32c814c80cf03dc03381ad06f202820a7c5af029d064624c84a5072605d4211817b0535060e0288182831b00d4165418b803a073412e812c830712c40c0802281fb11e407e4021852600820b4c22705a1017e192805e819b11e40664117840e0c0a087c4ad021d02c60188306811f13a413540198956006202bc03702d9008e1d1802300ae35247408213021602c202bc4ad003a073412e822303ba0e8c10980b10306015c096812f1ae1015e0978de680471294370842d00ae0e8c01180b1011e3544738812505de3a0a047c037087e023c08582e91a95042e21f818b024a1af2047c2a71a85008e0118d5100ba353a011c0e5006a05a47388005004501760478f7a80af0e8c11180570746045c058803700ba042c6ad80051af1042e252801d039a0974111810b025e00146bb410b825e356202ec4a5003a073412e842f025a017428c83db0216376401c8dee80bb129400e81cd04ba04b401b8223085e0de402e8dd9000a37ba02ec037087e063402e812f1bd906360978dd6822f129400e81cd04e2045a0c4cd1f025e34720c1cde9025a35ca0bccc4f01be34320bbcc4d01be342a0b9c173025e37a464c80df1b6d05ce6f38db501be325a02bc01d095a015a07ec44f01f905b6049813280af1c0c21383f7081e108c02b4165803e31620afc725084e15fa0acc031057d01ce252842700e505560188316829300b4676413b806a00b467441199a2e34740a38d1a822705544b040d59936001464340c98d7606d2061c0370066182a05ac387061502561f2814880ff06bc0aa89b4809b0984096402b8062333a014c02b0302001c0148809095212ac058804d02a6382404c8c62809b00ac0038029095202d4058402b800e0604404802b0162025400380d301723bd4769804d02ee108c03f80c90132034c77a8c5113b231ba03fc0950162001c0dc86f518cd0136261804d18cd00ae01580950162060403f8029000e12b440480d51c0e108c70880c318c503562568c63009b0e244d3402b812a060403f8007101200ac211804c8057060400388090162) (ReplayFast.packedGroup 6 0x21ca027c3e50b31013604982b30291011e01881e8802b082400a813d00c207ac253813903be0b6415a80a5045e012c134822b034500ce0c08001002e395c27282131bf203cc00080b71ca9005e0c080330746005c0238213129600a2023c3dd0746394c10980290556011c63c4033802e02dc726812d00f9005e0c08017009a00cc01a8037009e3482019c0b71a7200cc014804f88460aec1c7897d0a89013600b80b700a1008613a82431ef626bc0104017802e0e8c0268037023101360318017809e0d7400b804d00d61a1472f404d809e013403280b71cc201c463b404d833a015402c80e5016e0132032c0b71b91015605b80550051016609380b71cb5013e2c6804f01fe04b402c807f04ba020c1ee808500e6018c0188c3119ae0194656408587ba32ec6e5803105d9020e7308c771cbe363c0328dc880ff00541048f7b034607d40b48f54809b0134014407d808231da039cc7903763642027c0d900c200543808209076e077c18a80a507d208bc02780b280c30364104827503be0c44030823e80e3391c0c88d8e80b309d410480af0622066414c808680ab0aec0a0405380660d92028c365046e0f7469c404d805e3352023c6ab0b3101061c082208057087411f402388ee06a4255827708460bd40ae402180aa065a00bc0b70e8a005a00dc02f01b5005e1098017016e395472c801b1a72025472d401b9caa396400d8e4d06fe07441ce8c77036e060473080231b9210c472f87290041008e63b81b706fe02f463b80231b1d006e0038e5918ee006c66a819d1b9231dc05c802b1b1d006e017801a805717dc303402381ba24ca010c5af13310076017833e803706dc1c38281106e10dc37385090615005e05b8e46802308a405c4001885e0002002c4e51929000e16a8028800310b400e8017000203a477e804703020024211800f0196084c0148003000a397c75e8c931cf6139400f4005800a044409684e502bd0016006802f0036335400f8c3480070074273800101d2005c004800f02fd000600e8017002212942138073090206040008401021612640384001803a0604008807d0de201cc24084270006014c01080011d26324c73d808d1cbd0006008801d00e612042138053004201f40148003006e008c07b8037000a03540008dba804739447378c870046273c05340118006007400b801100fa109c06e8041030e01fc05084ef052a147402880590056013407b40519bae014474b407f803a010400b800900fa000c0058213005201fc16a805880ff0b54749404180fa0044001801d002e01fc200810b008101fe0c080cb1c9204446cb8e6f1cfe1284742406f805e05b202ccc931d62378c34d8db0809b055467f8c3b0d3632da008c01d002e002402680110426108404e404d830200e40c940419cde39fc73d8c81051e338a01cc2590482226417f807e804700e46eb4003803a005c01184010082061c21380a1009a007400b80230152100402081870142047403e84270302000c0c9856b09de016406686f100de0244042811f000e36040758109126901be0c0807d004601040c381930de20984041812f00dd020e0208261003a060403e8017004610040c380a103261bc40418037006204bc66840838006007400b80230802010413081550316037c041409182aa021665f8cc1018e273c0a540839966051c65a40418006007400b8023080201f4213810b01420104026c4a5093201cc2408421009a0a52020c181022202840c984ef052a0f6c05d869d008239d463e81ed127d0106067816301761aec02085af0416143470685171c1d01060aa8ce48007007400b8023080201040c38003094a1264213807309020604038c0a1052a064c026c36702f60a5a001c0410006060403e804c800701040c380a10046007400b8401030201040c38193062601e40388dd901c2000a038c26101be01c203cc037010901c66448c3318ca01240384041804601e4020808300fa39a2041c01d002e12b403e81cd1d2a37546cd8c8304ba0192020c01d00fa010473440798046042c00e8017004610040ac8cd88083249c0458f43009612b40414023803a060403e804100e61bc402980290122008c03c816f003e316c130818c80f3060401b8079018210fc1748dcb0b5e08641308736818303046e84079803a0604252807d0de200dc00b817900f2007c62e40c1806e098400280ef193a03446de4023812201f4020801d00e6014c01481810de212042138023004231f47238e7d1ba603e406b812f02e2189c12e8243054a365407a80d101e20302011c07d0052060425280370042031401b801d002e01e40118132818b0014741409180fa010400e807300a600a40c086f101220134062819b1ca503160b2803704c20aac089871b035e1e2c644409180fa109c020801d00e612040298021012239a2029c2bb071e014c08d8176812301f400e804100e61204213802900420b0c7364021894a007400b80090412043c0e98145012209c40108167028501366ea82610099010603e8135030205341098029008205bc0c0807d025a0312020c07d030201040b981890dd2007c62d41739d6632546f281b10712063c6d94041806e01040b986e9003e317a0b9c03704c2044c0d8817282df39840c48dc882bf3acc6f28cfd0362060a0a6c07d0302032c1098029029a)) (q (ReplayFast.packedGroup 6 0x6040018009192a315c123806b191d000e003800300323242001c0070302006464a8007003619240128019191a12540038181000a084c01480270006004415682b5001a001c24a8005042600a4013800300220ab4005802b0e2206040988013047e14fc12e855d08e1004e0038005042600a4013800300220ab4051824501f6015a008c24112fa091412b80a30c86015a005c00b0022001c00c8c92802310c42118001000e04840088c8d005e3a32008c2f11baa320c74785170025000600080b7000e001472a80191915003e00e8006801b04c419580108017002c006800118a9003600580b70102315a005c007000a00cc004c019000f00340078045001e02dc01080090922001c0114009801e099c01680150016279c09f87010012144c0ca804b056a04aa00ac00f004202dc00a8022805b022c0074021801e099c01084a7038e00b40f880890062012c10381a506120412018c499007220f43d581c0805b003c01081c704ce0ea4126809f03c10086007808b001e055c007813d001e07cc133851f03e2079405b80ad004200c40168cf719ea30d4083805b07723c7401a813b009e0004026403582ea019c1bc825319d900c66b28ca71ace145c083803d007625244354021806200d40108cab185e02640838ca50776019c651400f816e003c0008037016e02040074039838a129c01c40138026161a01bc00d006e084c7044039907a1352012c0470049009e0238128801f003c0138e68801f003c73b4027800239cc023804118f9006e02380d6801f060473e8039001e127c013801b1cf100e67238039084639e201ccd95048e06040358e7c8037003c00d82908057011c05c401f808e02ea00cc047003d004602588630055000e001801100a9000e02480028023011c0028033003e033c35c80b70302313c0008c45188e010c08c40038006015402380050066007c069803f1891000e0c0800302a20044255827702b900460018019001e127c14882450072014c0008011008e0162008c04700060064007849f0522091401c80530302017403580d31ade011c32a86cf0022313200cc01900be1334023815a80bf011c00c8d570022310a00cc04700be015401c8053030200046a98d631abe006412e8277029e358200cc03900a6000411f8245188a341c1c48345026e1a7c6b0861b003218c468940398072000a02fc04700020014019805f1aa60c146af405f808e017c6ab800500c1017e0028033005e0bc4624405380a6017a030c1530065014e00280531a99017e02380031a9a00cc00f8c4a80af011c04d4055816e351c00080811a890036023800c80a7099c054808b00d1011e05b804680930614001404783021bc2022c015000500fe77a8024805f06bc1c08211068900960d8820f00e900760028032803709140354013888e02d2003c00b03e602a4109856303be011402f8054800b084c0c08007000a003c24f8291048a009c0308001016e004c00d8e271d56369c6788ea11d4e3bdc017843f077e06f200dc001003638ac0358e248037000405b8013004a034c30986551dee14bc679859519dd001e0c0801b000a127c00780b7000e0a44122802700c2007440480471999007600e80070062018a00eccd100d6332a00dc181016e0014007849f052209140138061003a00fc02984e9003632d46dc83bf0192023a00dc03700360b14680401d800a003c24f8291048a018400e8049006e015c65c8dbd077e0b9a02bc49f001e0a441228049006e006c1628d02803b01ac02b8065003901ae2ca84e102010196086892480af006c02b8cf701c60192029cdaf003633e2024cdb3003633f201fcdbf0036341200eccf71b5a006e029801a800b0604002801d009200040028e2b09d2385c0308cc7077a00fa02ac251009501260028081003b02dc003400583020014030801d0002012405b802f062e05b47524049800233cc272800d006e02dc676401d8002339c0378e8a800b01840c0804900aa0604030806b005e007405b8381000a0032035c18100d630f42cf8ee30246340a035c4e5008202dc61a4055806e01ac19f831700a901260c0806d00c201c402480b71d2a025c7474071816e33a2036c06100f2018a035c4e904710186109806080cb0cbc06940618016061c02280ed03e6077c1eb8251056a028c02f820c80bb35f40a58d7280b3134403b40259b4e368c6d281d50aa2009202ac3811879014e30b8ef6808b04fc0f9849902fa077c4e4823e8047030c0588006804300d40188ca88027004c27184e91d51004e74f84e11d49000e0198003095609dc1218181035611dc14e81170342004c2494003842602dc0148003004600840c0833501ae0aac6aa8041188d00860008d5d0302015c6b14003800602dc022802308de0004010807b1a26347c68e8d1907ba033c08a86b903f2082c0368029193e108c15d838f0d0605da022c02300423452001c0bd008a014c1d1800280a7008c05b846f1ad6359c03d8d6d0b5e04bc067825d1e56090c15284230b0216546b44023804602dc0298118808b0aec7bd838f01fa25f4138810305c2012c07380be804701140c080230002015405b8ea308ee06a4255827702ba0914645855d053a05840558e9c804700040c08055016e3a240118ea280ab060400080b71d4a139406b812500ba00a2028c1f903ca) (ReplayFast.packedGroup 1 0xe003c000838f1ef6091412e801b0c92179c0014001803e0004003800507460adc014400382d601447624001816e00040038005002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26094 : (runProg 6 (evenMask 217) (s26094,get4 s26094 0) p26094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h69 h74 h85 h89 h105 h109 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u89 (R u65 Z452 65) 89) 105)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u113 (R u105 (R u89 Z2939 89) 105) 113)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u106 := (R (R (R u105 (R (R Z2134 u73 73) u97 97) 105) u109 109) u121 121)
  have u107 := (R (R (R u105 (R (R Z2135 u73 73) u97 97) 105) u109 109) u121 121)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u112 (R u107 (R u106 Z2269 106) 107) 112)
  have good : Claims4 f s26094 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4505,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1175 85),Z5649,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2044 48),(R Z6610 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3378,Z7408,Z3378,Z3378⟩⟩,⟨⟨Z332,Z4822,Z332,Z332⟩,⟨(R u32 Z1419 32),Z5930,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2478 112),(R Z6816 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3589,Z7622,Z3589,Z3589⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5086,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u96 Z1600 96),Z6140,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2759 u50 50),(R Z7028 u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3829⟩,⟨⟨(R Z932 u81 81),Z5339,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1822,Z6346,Z1822,Z1822⟩,⟨(R Z3127 u57 57),(R Z7180 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4107⟩⟩,⟨⟨⟨Z158,Z4615,Z158,Z158⟩,⟨(R u32 Z1219 32),(R Z5727 u109 109),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u106 (R u105 Z2168 105) 106),(R Z6686 u118 118),(R u106 (R u105 Z2168 105) 106),(R u106 (R u105 Z2168 105) 106)⟩,⟨Z3425,Z7453,Z3425,Z3425⟩⟩,⟨⟨Z366,Z4904,Z366,Z366⟩,⟨(R u96 Z1457 96),(R Z5996 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2574 u118 118),Z6886,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3642,Z7773,Z3642,Z3642⟩⟩,⟨⟨(R Z720 u74 74),Z5148,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1647 96),(R Z6194 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7068,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3860⟩,⟨⟨Z982,Z5393,Z982,Z982⟩,⟨(R (R Z1870 u68 68) u108 108),Z6392,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z3184,(R Z7255 u74 74),Z3184,Z3184⟩,Z4183⟩⟩,⟨⟨⟨Z262,Z4717,Z262,Z262⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5784,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2316 u41 41),(R Z6734 u68 68),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3489,Z7487,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),Z4969,(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,⟨Z1519,Z6044,Z1519,Z1519⟩,⟨Z2660,Z6929,Z2660,Z2660⟩,Z3675⟩,⟨⟨Z761,Z5221,Z761,Z761⟩,⟨(R (R Z1734 u2 2) u42 42),Z6254,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2999,Z7094,Z2999,Z2999⟩,Z3885⟩,⟨⟨Z1015,Z5479,Z1015,Z1015⟩,⟨Z1943,Z6438,Z1943,Z1943⟩,⟨Z3264,Z7297,Z3264,Z3264⟩,Z4249⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4754,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1380,(R Z5830 u109 109),Z1380,Z1380⟩,⟨(R u112 (R u107 Z2432 107) 112),(R Z6779 u68 68),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3515,Z7545,Z3515,Z3515⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z5058,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u96 Z1557 96),Z6100,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u49 Z2686 49),Z6968,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3774⟩,⟨⟨Z883,Z5288,Z883,Z883⟩,⟨(R (R Z1788 u3 3) u51 51),Z6295,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z3075,Z7143,Z3075,Z3075⟩,Z4035⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5557,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1993 55),Z6564,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3325,Z7374,Z3325,Z3325⟩,Z4367⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z4547,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1186 85),Z5669,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2050 48),Z6628,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3393,Z7414,Z3393,Z3393⟩⟩,⟨⟨Z343,Z4848,Z343,Z343⟩,⟨(R u32 Z1426 32),(R Z5958 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2485 112),(R Z6847 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,Z7733,Z3614,Z3614⟩⟩,⟨⟨Z676,Z5105,Z676,Z676⟩,⟨(R u96 Z1604 96),(R Z6152 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u55 Z2797 55),(R Z7045 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3847⟩,⟨⟨Z941,Z5360,Z941,Z941⟩,⟨Z1834,Z6351,Z1834,Z1834⟩,⟨(R (R (R Z3152 u109 109) u117 117) u121 121),(R Z7200 u74 74),(R (R (R Z3152 u109 109) u117 117) u121 121),(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,Z4119⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4633,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),(R Z5744 u109 109),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u107 (R u105 Z2227 105) 107),Z6708,(R u107 (R u105 Z2227 105) 107),(R u107 (R u105 Z2227 105) 107)⟩,⟨Z3433,Z7459,Z3433,Z3433⟩⟩,⟨⟨Z379,Z4912,Z379,Z379⟩,⟨(R (R Z1488 u21 21) u25 25),(R Z6008 u68 68),(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u113 Z2615 113),Z6895,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3649,(R Z7790 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z735,(R Z5183 u109 109),Z735,Z735⟩,⟨(R u96 Z1651 96),(R Z6204 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2967 u42 42) u50 50) u57 57),Z7074,(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R (R Z2967 u42 42) u50 50) u57 57)⟩,Z3864⟩,⟨⟨(R Z986 u81 81),Z5412,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1892,Z6398,Z1892,Z1892⟩,⟨(R Z3208 u118 118),(R Z7264 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z4205⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4729,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1328 u25 25),Z5788,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2364 48),(R Z6742 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3496,Z7499,Z3496,Z3496⟩⟩,⟨⟨(R u107 Z548 107),Z5001,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u32 Z1523 32),Z6062,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2670,Z6938,Z2670,Z2670⟩,Z3758⟩,⟨⟨Z775,Z5234,Z775,Z775⟩,⟨(R u106 Z1749 106),Z6264,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R Z3023 u43 43) u51 51) u57 57),Z7101,(R (R (R Z3023 u43 43) u51 51) u57 57),(R (R (R Z3023 u43 43) u51 51) u57 57)⟩,Z3977⟩,⟨⟨Z1022,Z5508,Z1022,Z1022⟩,⟨Z1955,Z6446,Z1955,Z1955⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7312,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4279⟩⟩,⟨⟨⟨Z299,(R Z4763 u109 109),Z299,Z299⟩,⟨(R u89 Z1388 89),Z5834,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2436 112),(R Z6785 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3533,Z7589,Z3533,Z3533⟩⟩,⟨⟨Z621,Z5062,Z621,Z621⟩,⟨(R u96 Z1561 96),Z6110,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u49 Z2698 49),Z6993,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3810⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z5305 u109 109),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1797,Z6314,Z1797,Z1797⟩,⟨Z3087,Z7149,Z3087,Z3087⟩,Z4047⟩,⟨⟨(R Z1116 u21 21),Z5563,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2007,Z6572,Z2007,Z2007⟩,⟨Z3331,Z7387,Z3331,Z3331⟩,(R Z4401 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4583,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u32 Z1203 32),Z5702,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2065 112),Z6664,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3399,Z7420,Z3399,Z3399⟩⟩,⟨⟨(R Z347 u69 69),Z4865,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1440 96),(R Z5966 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2506 113),(R Z6860 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,Z7745,Z3618,Z3618⟩⟩,⟨⟨Z680,Z5128,Z680,Z680⟩,⟨(R u96 Z1608 96),Z6166,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7058,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3852⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5369,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1845,Z6366,Z1845,Z1845⟩,⟨(R (R (R Z3157 u109 109) u117 117) u121 121),(R Z7214 u74 74),(R (R (R Z3157 u109 109) u117 117) u121 121),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,Z4135⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4693 u109 109),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1242 96),Z5749,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u107 (R u105 Z2231 105) 107),(R Z6717 u68 68),(R u107 (R u105 Z2231 105) 107),(R u107 (R u105 Z2231 105) 107)⟩,⟨Z3439,Z7465,Z3439,Z3439⟩⟩,⟨⟨(R Z404 u68 68),Z4926,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u89 Z1499 89),(R Z6022 u68 68),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2628,(R Z6909 u74 74),Z2628,Z2628⟩,⟨Z3658,Z7806,Z3658,Z3658⟩⟩,⟨⟨Z739,Z5188,Z739,Z739⟩,⟨(R u96 Z1655 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u106 Z2984 106),Z7080,(R u106 Z2984 106),(R u106 Z2984 106)⟩,Z3870⟩,⟨⟨Z993,Z5416,Z993,Z993⟩,⟨(R (R (R Z1919 u69 69) u97 97) u109 109),Z6412,(R (R (R Z1919 u69 69) u97 97) u109 109),(R (R (R Z1919 u69 69) u97 97) u109 109)⟩,⟨(R u55 Z3225 55),(R Z7270 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩,Z4221⟩⟩,⟨⟨⟨Z286,Z4737,Z286,Z286⟩,⟨(R u89 Z1335 89),(R Z5810 u109 109),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2388 112),(R (R Z6749 u68 68) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3503,Z7529,Z3503,Z3503⟩⟩,⟨⟨Z567,Z5017,Z567,Z567⟩,⟨(R u32 Z1533 32),Z6072,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2674,Z6945,Z2674,Z2674⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5257,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u106 Z1753 106),(R Z6276 u118 118),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u107 Z3035 107),Z7106,(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z3987⟩,⟨⟨(R Z1038 u68 68),Z5534,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1972,Z6538,Z1972,Z1972⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7319,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4307⟩⟩,⟨⟨⟨Z308,(R Z4779 u109 109),Z308,Z308⟩,⟨(R u89 Z1397 89),(R Z5863 u109 109),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2461 48),(R Z6791 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3540,Z7596,Z3540,Z3540⟩⟩,⟨⟨Z633,(R Z5068 u109 109),Z633,Z633⟩,⟨(R u32 Z1576 32),Z6115,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2744,Z7006,Z2744,Z2744⟩,Z3818⟩,⟨⟨Z922,Z5309,Z922,Z922⟩,⟨(R u107 Z1808 107),Z6319,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z3103 u108 108),Z7161,(R Z3103 u108 108),(R Z3103 u108 108)⟩,Z4055⟩,⟨⟨(R u85 Z1126 85),Z5582,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2024 u119 119),(R Z6584 u118 118),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3339,Z7396,Z3339,Z3339⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4605,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1212 32),(R Z5712 u109 109),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2073 112),(R Z6678 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3418,Z7445,Z3418,Z3418⟩⟩,⟨⟨(R Z352 u69 69),Z4882,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1450 96),(R Z5980 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2552 113),(R Z6873 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,Z7758,Z3633,Z3633⟩⟩,⟨⟨Z706,Z5144,Z706,Z706⟩,⟨(R u96 Z1643 96),(R Z6178 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u55 Z2843 55),(R Z7063 u118 118),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3856⟩,⟨⟨Z971,Z5381,Z971,Z971⟩,⟨(R Z1865 u108 108),Z6380,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3176,(R Z7226 u74 74),Z3176,Z3176⟩,Z4153⟩⟩,⟨⟨⟨Z247,(R Z4705 u109 109),Z247,Z247⟩,⟨(R u89 Z1281 89),Z5764,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2260 48),(R Z6728 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3454,Z7478,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),Z4938,(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨(R u85 Z1506 85),(R Z6034 u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2648,(R Z6916 u74 74),Z2648,Z2648⟩,⟨Z3665,Z7815,Z3665,Z3665⟩⟩,⟨⟨Z743,Z5198,Z743,Z743⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6238,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u106 Z2989 106),Z7087,(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z3878⟩,⟨⟨Z1005,(R Z5459 u109 109),Z1005,Z1005⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,⟨(R Z3259 u119 119),(R (R Z7284 u74 74) u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩,Z4239⟩⟩,⟨⟨⟨Z291,(R Z4746 u109 109),Z291,Z291⟩,⟨(R u89 Z1342 89),Z5815,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2404 48),(R Z6769 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3509,Z7540,Z3509,Z3509⟩⟩,⟨⟨Z590,Z5028,Z590,Z590⟩,⟨(R u96 Z1547 96),(R Z6084 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2678,Z6961,Z2678,Z2678⟩,Z3767⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5266,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u106 Z1758 106),Z6288,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u107 Z3045 107),Z7135,(R u107 Z3045 107),(R u107 Z3045 107)⟩,Z4011⟩,⟨⟨(R u85 Z1070 85),Z5543,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1976 u118 118),(R Z6550 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3320,Z7361,Z3320,Z3320⟩,Z4353⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4803,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u89 Z1402 89),Z5871,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2472 112),(R Z6805 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3572,Z7609,Z3572,Z3572⟩⟩,⟨⟨(R Z644 u9 9),Z5072,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1580 32),Z6132,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2754,Z7013,Z2754,Z2754⟩,Z3824⟩,⟨⟨Z926,(R Z5335 u109 109),Z926,Z926⟩,⟨Z1818,(R Z6332 u118 118),Z1818,Z1818⟩,⟨Z3108,(R Z7166 u118 118),Z3108,Z3108⟩,Z4087⟩,⟨⟨Z1148,Z5597,Z1148,Z1148⟩,⟨(R Z2028 u119 119),Z6596,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3355,Z7402,Z3355,Z3355⟩,Z4455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4511,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1177 85),Z5652,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2045 48),(R Z6612 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3384,Z7409,Z3384,Z3384⟩⟩,⟨⟨Z333,Z4825,Z333,Z333⟩,⟨(R u32 Z1420 32),(R Z5934 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2479 112),(R Z6840 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3591,(R Z7626 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z5092,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,⟨(R u96 Z1601 96),Z6146,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u55 Z2789 55),(R Z7030 u118 118),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3830⟩,⟨⟨(R Z933 u81 81),Z5342,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1825,Z6348,Z1825,Z1825⟩,⟨(R Z3130 u57 57),(R Z7189 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4111⟩⟩,⟨⟨⟨Z159,Z4617,Z159,Z159⟩,⟨(R u32 Z1221 32),Z5730,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u106 (R u105 Z2170 105) 106),(R Z6688 u118 118),(R u106 (R u105 Z2170 105) 106),(R u106 (R u105 Z2170 105) 106)⟩,⟨Z3427,Z7455,Z3427,Z3427⟩⟩,⟨⟨Z374,Z4905,Z374,Z374⟩,⟨(R u96 Z1458 96),(R Z5998 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2603 113),Z6891,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3644,Z7774,Z3644,Z3644⟩⟩,⟨⟨Z721,(R Z5152 u109 109),Z721,Z721⟩,⟨(R u96 Z1648 96),(R Z6198 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2892 u118 118),Z7069,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3861⟩,⟨⟨(R Z983 u81 81),Z5394,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1871,Z6394,Z1871,Z1871⟩,⟨(R Z3205 u118 118),(R Z7257 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩,Z4193⟩⟩,⟨⟨⟨Z263,Z4719,Z263,Z263⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5785,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2350 48),(R Z6738 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3491,Z7488,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),Z4970,(R (R (R Z536 u3 3) u9 9) u43 43),(R (R (R Z536 u3 3) u9 9) u43 43)⟩,⟨(R u32 Z1520 32),Z6046,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2664,Z6933,Z2664,Z2664⟩,Z3677⟩,⟨⟨Z771,Z5227,Z771,Z771⟩,⟨(R (R Z1735 u2 2) u50 50),Z6258,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z3006,Z7097,Z3006,Z3006⟩,Z3886⟩,⟨⟨Z1016,Z5480,Z1016,Z1016⟩,⟨Z1946,Z6440,Z1946,Z1946⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7299,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4251⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4757,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1381 u25 25),(R Z5831 u109 109),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R Z6780 u68 68),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3527,(R Z7559 u118 118),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),Z5059,(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R u96 Z1558 96),(R Z6102 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u49 Z2687 49),Z6969,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3793⟩,⟨⟨(R Z904 u2 2),Z5291,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R (R Z1789 u3 3) u43 43) u51 51),Z6298,(R (R (R Z1789 u3 3) u43 43) u51 51),(R (R (R Z1789 u3 3) u43 43) u51 51)⟩,⟨Z3077,Z7144,Z3077,Z3077⟩,Z4039⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5558,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1994 55),Z6566,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z3326,Z7375,Z3326,Z3326⟩,Z4385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4555,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1188 85),Z5671,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2058 112),(R Z6654 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3394,Z7415,Z3394,Z3394⟩⟩,⟨⟨Z344,(R Z4854 u109 109),Z344,Z344⟩,⟨(R u32 Z1430 32),(R Z5960 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R Z2487 u108 108) 112),(R Z6848 u68 68),(R u112 (R Z2487 u108 108) 112),(R u112 (R Z2487 u108 108) 112)⟩,⟨Z3615,Z7740,Z3615,Z3615⟩⟩,⟨⟨Z677,Z5107,Z677,Z677⟩,⟨(R u96 Z1605 96),Z6158,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u55 Z2807 55),(R Z7051 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3848⟩,⟨⟨(R Z958 u51 51),Z5362,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1839,Z6352,Z1839,Z1839⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7201 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z4121⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4643,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),(R Z5745 u109 109),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u107 (R u105 Z2228 105) 107),Z6710,(R u107 (R u105 Z2228 105) 107),(R u107 (R u105 Z2228 105) 107)⟩,⟨Z3434,Z7460,Z3434,Z3434⟩⟩,⟨⟨Z383,(R Z4916 u109 109),Z383,Z383⟩,⟨(R Z1490 u21 21),(R (R Z6010 u68 68) u118 118),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u113 Z2616 113),(R Z6896 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3651,Z7795,Z3651,Z3651⟩⟩,⟨⟨Z736,(R Z5184 u109 109),Z736,Z736⟩,⟨(R u96 Z1652 96),(R Z6210 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7076,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3866⟩,⟨⟨(R Z988 u81 81),Z5413,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1894,Z6399,Z1894,Z1894⟩,⟨(R Z3210 u118 118),(R Z7266 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z4211⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4731,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1329 u25 25),Z5792,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z6745 u68 68),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3498,Z7500,Z3498,Z3498⟩⟩,⟨⟨(R u107 Z557 107),Z5003,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 Z1530 32),Z6064,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2671,(R Z6941 u118 118),Z2671,Z2671⟩,Z3759⟩,⟨⟨Z777,Z5237,Z777,Z777⟩,⟨Z1750,Z6270,Z1750,Z1750⟩,⟨(R (R (R Z3025 u43 43) u51 51) u57 57),(R Z7102 u118 118),(R (R (R Z3025 u43 43) u51 51) u57 57),(R (R (R Z3025 u43 43) u51 51) u57 57)⟩,Z3979⟩,⟨⟨Z1024,Z5511,Z1024,Z1024⟩,⟨Z1957,Z6448,Z1957,Z1957⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7315 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,(R Z4293 u109 109)⟩⟩,⟨⟨⟨Z300,Z4764,Z300,Z300⟩,⟨(R u89 Z1389 89),Z5835,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2437 112),(R Z6787 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3536,Z7591,Z3536,Z3536⟩⟩,⟨⟨Z622,Z5063,Z622,Z622⟩,⟨(R u32 Z1573 32),Z6112,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2736,Z6999,Z2736,Z2736⟩,Z3811⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z5306 u109 109),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1798,Z6316,Z1798,Z1798⟩,⟨(R Z3099 u108 108),Z7150,(R Z3099 u108 108),(R Z3099 u108 108)⟩,Z4049⟩,⟨⟨Z1121,Z5564,Z1121,Z1121⟩,⟨Z2010,Z6578,Z2010,Z2010⟩,⟨Z3333,(R Z7389 u118 118),Z3333,Z3333⟩,Z4405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4587,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1206 32),Z5704,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2067 112),Z6668,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3412,Z7421,Z3412,Z3412⟩⟩,⟨⟨(R Z348 u69 69),Z4866,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1444 96),(R Z5970 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z6861 u68 68),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨Z3619,Z7746,Z3619,Z3619⟩⟩,⟨⟨Z694,Z5137,Z694,Z694⟩,⟨(R u32 Z1629 32),Z6168,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7059,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3853⟩,⟨⟨Z967,Z5370,Z967,Z967⟩,⟨Z1847,Z6368,Z1847,Z1847⟩,⟨Z3158,(R Z7217 u74 74),Z3158,Z3158⟩,Z4139⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4697 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1244 96),Z5759,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u107 Z2235 107),(R Z6721 u68 68),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3445,Z7466,Z3445,Z3445⟩⟩,⟨⟨(R Z405 u68 68),Z4927,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u85 Z1500 85),(R Z6026 u68 68),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2645,(R Z6911 u74 74),Z2645,Z2645⟩,⟨Z3660,Z7807,Z3660,Z3660⟩⟩,⟨⟨Z740,Z5189,Z740,Z740⟩,⟨(R u96 Z1656 96),(R Z6226 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2985,Z7081,Z2985,Z2985⟩,Z3874⟩,⟨⟨Z995,Z5417,Z995,Z995⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6414,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u55 Z3228 55),(R Z7271 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩,(R Z4233 u109 109)⟩⟩,⟨⟨⟨Z287,Z4740,Z287,Z287⟩,⟨(R u89 Z1337 89),Z5811,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2389 112),(R (R Z6754 u68 68) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3505,Z7530,Z3505,Z3505⟩⟩,⟨⟨Z569,(R Z5024 u109 109),Z569,Z569⟩,⟨(R u32 Z1534 32),Z6078,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2675,Z6946,Z2675,Z2675⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5263 u109 109),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1754,Z6282,Z1754,Z1754⟩,⟨(R u107 Z3042 107),Z7128,(R u107 Z3042 107),(R u107 Z3042 107)⟩,Z3991⟩,⟨⟨(R Z1039 u68 68),(R Z5537 u109 109),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1973 u118 118),Z6540,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3317,Z7324,Z3317,Z3317⟩,Z4333⟩⟩,⟨⟨⟨Z309,Z4780,Z309,Z309⟩,⟨(R u89 Z1399 89),(R Z5865 u109 109),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2466 48),(R Z6793 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3542,Z7597,Z3542,Z3542⟩⟩,⟨⟨Z634,Z5069,Z634,Z634⟩,⟨(R u32 Z1577 32),Z6118,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2748,Z7008,Z2748,Z2748⟩,Z3820⟩,⟨⟨Z923,Z5312,Z923,Z923⟩,⟨(R u107 Z1809 107),Z6326,(R u107 Z1809 107),(R u107 Z1809 107)⟩,⟨(R Z3104 u108 108),Z7162,(R Z3104 u108 108),(R Z3104 u108 108)⟩,Z4059⟩,⟨⟨(R u85 Z1127 85),Z5583,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2025,Z6590,Z2025,Z2025⟩,⟨Z3341,Z7397,Z3341,Z3341⟩,Z4433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4607,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1215 32),Z5713,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),(R Z6680 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3420,Z7447,Z3420,Z3420⟩⟩,⟨⟨Z353,Z4900,Z353,Z353⟩,⟨(R u96 Z1451 96),(R Z5990 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2556 113),(R (R Z6876 u68 68) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3637,(R Z7761 u118 118),Z3637,Z3637⟩⟩,⟨⟨Z707,Z5145,Z707,Z707⟩,⟨(R u96 Z1644 96),(R Z6180 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2866,Z7065,Z2866,Z2866⟩,Z3857⟩,⟨⟨Z972,Z5386,Z972,Z972⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6382 u118 118),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z3177,(R Z7249 u74 74),Z3177,Z3177⟩,(R Z4169 u109 109)⟩⟩,⟨⟨⟨Z251,Z4711,Z251,Z251⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5765,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2261 48),(R Z6729 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3460,(R Z7481 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),Z4939,(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨(R u89 (R u85 Z1509 85) 89),(R Z6036 u74 74),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6918,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3668,Z7816,Z3668,Z3668⟩⟩,⟨⟨Z746,(R Z5203 u109 109),Z746,Z746⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6239,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2990,(R Z7090 u118 118),Z2990,Z2990⟩,Z3879⟩,⟨⟨Z1010,Z5464,Z1010,Z1010⟩,⟨Z1930,Z6428,Z1930,Z1930⟩,⟨Z3260,(R (R Z7285 u74 74) u118 118),Z3260,Z3260⟩,Z4241⟩⟩,⟨⟨⟨Z292,Z4750,Z292,Z292⟩,⟨(R Z1359 u74 74),Z5816,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2405 48),(R Z6771 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3510,(R Z7541 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z591,Z5053,Z591,Z591⟩,⟨(R u96 Z1548 96),Z6090,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2679,Z6963,Z2679,Z2679⟩,Z3769⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5267,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1761 u97 97),Z6290,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z3047 u121 121),Z7136,(R Z3047 u121 121),(R Z3047 u121 121)⟩,Z4013⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5547,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1977,(R Z6552 u118 118),Z1977,Z1977⟩,⟨Z3321,Z7362,Z3321,Z3321⟩,Z4355⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z4808 u109 109),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1411,Z5872,Z1411,Z1411⟩,⟨(R u112 Z2474 112),(R Z6808 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3574,Z7610,Z3574,Z3574⟩⟩,⟨⟨Z647,Z5077,Z647,Z647⟩,⟨(R u32 Z1581 32),Z6134,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2755 u50 50),Z7014,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3825⟩,⟨⟨Z927,Z5336,Z927,Z927⟩,⟨Z1819,Z6338,Z1819,Z1819⟩,⟨Z3109,Z7171,Z3109,Z3109⟩,Z4091⟩,⟨⟨(R u55 Z1167 55),(R Z5603 u109 109),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2029 u119 119),Z6598,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3359,Z7403,Z3359,Z3359⟩,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R Z4533 u109 109),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1180,(R Z5658 u109 109),Z1180,Z1180⟩,⟨(R u48 Z2047 48),Z6620,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3385,Z7410,Z3385,Z3385⟩⟩,⟨⟨Z334,Z4828,Z334,Z334⟩,⟨(R u32 Z1424 32),(R Z5954 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2480 112),(R Z6842 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3595,Z7630,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R Z5097 u109 109),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,⟨(R u96 Z1602 96),Z6148,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u55 Z2795 55),Z7035,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3842⟩,⟨⟨(R Z934 u81 81),Z5353,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1827,Z6349,Z1827,Z1827⟩,⟨(R Z3131 u57 57),(R Z7193 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4113⟩⟩,⟨⟨⟨Z160,Z4619,Z160,Z160⟩,⟨(R u96 Z1229 96),Z5731,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z6702,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3428,(R Z7456 u118 118),Z3428,Z3428⟩⟩,⟨⟨Z377,Z4910,Z377,Z377⟩,⟨Z1466,(R Z6000 u68 68),Z1466,Z1466⟩,⟨(R u113 Z2604 113),Z6892,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3645,Z7775,Z3645,Z3645⟩⟩,⟨⟨(R Z723 u74 74),Z5154,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),(R Z6200 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2946,Z7072,Z2946,Z2946⟩,Z3862⟩,⟨⟨(R Z984 u81 81),Z5396,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1873,Z6396,Z1873,Z1873⟩,⟨(R Z3206 u118 118),(R (R Z7260 u74 74) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z4197⟩⟩,⟨⟨⟨Z267,Z4721,Z267,Z267⟩,⟨Z1307,Z5786,Z1307,Z1307⟩,⟨(R u48 Z2351 48),(R Z6739 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3493,Z7491,Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),Z4971,(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,⟨(R u32 Z1521 32),Z6048,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2668,Z6936,Z2668,Z2668⟩,Z3739⟩,⟨⟨Z773,(R Z5230 u109 109),Z773,Z773⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),Z6260,(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩,⟨(R (R (R Z3020 u43 43) u51 51) u57 57),Z7098,(R (R (R Z3020 u43 43) u51 51) u57 57),(R (R (R Z3020 u43 43) u51 51) u57 57)⟩,Z3973⟩,⟨⟨Z1017,Z5504,Z1017,Z1017⟩,⟨Z1950,Z6442,Z1950,Z1950⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7305,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4275⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4758,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1382 u25 25),Z5832,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R Z6783 u68 68),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3528,Z7564,Z3528,Z3528⟩⟩,⟨⟨Z618,Z5060,Z618,Z618⟩,⟨(R u96 Z1559 96),(R Z6104 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6970,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3794⟩,⟨⟨(R Z905 u50 50),(R Z5303 u109 109),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R Z1791 u3 3) u43 43) u51 51),Z6300,(R (R (R Z1791 u3 3) u43 43) u51 51),(R (R (R Z1791 u3 3) u43 43) u51 51)⟩,⟨Z3078,Z7146,Z3078,Z3078⟩,Z4043⟩,⟨⟨Z1095,(R Z5561 u109 109),Z1095,Z1095⟩,⟨(R u55 Z1996 55),Z6568,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3327,Z7376,Z3327,Z3327⟩,Z4389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u119 119),Z5679,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2061 112),(R Z6656 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3395,Z7417,Z3395,Z3395⟩⟩,⟨⟨Z345,Z4859,Z345,Z345⟩,⟨(R u32 Z1431 32),(R (R Z5962 u68 68) u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u49 Z2500 49),(R Z6857 u68 68),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3616,Z7742,Z3616,Z3616⟩⟩,⟨⟨Z678,(R Z5122 u109 109),Z678,Z678⟩,⟨(R u96 Z1606 96),Z6160,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7052 u74 74),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3849⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5363,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1843,Z6362,Z1843,Z1843⟩,⟨(R (R Z3155 u109 109) u117 117),(R Z7202 u74 74),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩,Z4123⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4645,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1238 96),(R Z5746 u109 109),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u107 (R u105 Z2229 105) 107),Z6712,(R u107 (R u105 Z2229 105) 107),(R u107 (R u105 Z2229 105) 107)⟩,⟨Z3436,Z7462,Z3436,Z3436⟩⟩,⟨⟨(R Z400 u68 68),Z4921,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u89 (R u85 Z1497 85) 89),(R (R Z6012 u68 68) u118 118),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u113 Z2617 113),(R Z6903 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3654,(R Z7803 u118 118),Z3654,Z3654⟩⟩,⟨⟨Z737,(R Z5185 u109 109),Z737,Z737⟩,⟨(R u96 Z1653 96),(R Z6212 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),(R Z7077 u118 118),(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,Z3868⟩,⟨⟨Z989,Z5414,Z989,Z989⟩,⟨Z1896,Z6400,Z1896,Z1896⟩,⟨Z3211,(R (R Z7267 u74 74) u118 118),Z3211,Z3211⟩,Z4217⟩⟩,⟨⟨⟨Z284,Z4733,Z284,Z284⟩,⟨(R Z1330 u25 25),Z5794,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6746 u68 68),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3500,Z7523,Z3500,Z3500⟩⟩,⟨⟨(R u107 Z558 107),(R Z5007 u109 109),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u32 Z1531 32),Z6066,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2672,Z6943,Z2672,Z2672⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5242 u109 109),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1751,Z6272,Z1751,Z1751⟩,⟨(R u107 Z3031 107),Z7104,(R u107 Z3031 107),(R u107 Z3031 107)⟩,Z3981⟩,⟨⟨(R Z1036 u68 68),Z5513,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1963,Z6534,Z1963,Z1963⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7317,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4299⟩⟩,⟨⟨⟨Z302,Z4768,Z302,Z302⟩,⟨(R u89 Z1390 89),Z5836,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2456 48),(R (R Z6788 u68 68) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3538,(R Z7592 u118 118),Z3538,Z3538⟩⟩,⟨⟨Z627,Z5064,Z627,Z627⟩,⟨(R u32 Z1574 32),Z6113,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2742,Z7001,Z2742,Z2742⟩,Z3813⟩,⟨⟨Z920,Z5307,Z920,Z920⟩,⟨(R u107 Z1799 107),Z6317,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z3100,Z7151,Z3100,Z3100⟩,Z4051⟩,⟨⟨(R u85 Z1122 85),Z5565,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2016,Z6580,Z2016,Z2016⟩,⟨Z3335,(R Z7390 u118 118),Z3335,Z3335⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4601 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1209 32),Z5706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),Z6670,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3415,Z7422,Z3415,Z3415⟩⟩,⟨⟨(R Z349 u69 69),Z4874,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1445 96),(R Z5974 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2550 113),(R Z6862 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7747,Z3620,Z3620⟩⟩,⟨⟨Z695,Z5138,Z695,Z695⟩,⟨(R u32 Z1633 32),(R Z6170 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2840,Z7060,Z2840,Z2840⟩,Z3854⟩,⟨⟨Z968,Z5374,Z968,Z968⟩,⟨Z1850,Z6372,Z1850,Z1850⟩,⟨Z3163,(R Z7219 u74 74),Z3163,Z3163⟩,Z4149⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4701 u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1245 96),Z5760,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6723 u68 68),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3446,Z7467,Z3446,Z3446⟩⟩,⟨⟨Z471,Z4929,Z471,Z471⟩,⟨(R u89 (R u85 Z1503 85) 89),(R Z6028 u68 68),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2646,(R Z6914 u74 74),Z2646,Z2646⟩,⟨Z3661,(R Z7810 u118 118),Z3661,Z3661⟩⟩,⟨⟨Z741,Z5190,Z741,Z741⟩,⟨(R u96 Z1657 96),(R Z6230 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2987,Z7082,Z2987,Z2987⟩,Z3875⟩,⟨⟨Z997,Z5453,Z997,Z997⟩,⟨(R (R (R (R Z1922 u69 69) u97 97) u109 109) u117 117),Z6416,(R (R (R (R Z1922 u69 69) u97 97) u109 109) u117 117),(R (R (R (R Z1922 u69 69) u97 97) u109 109) u117 117)⟩,⟨Z3234,(R Z7281 u74 74),Z3234,Z3234⟩,(R Z4235 u109 109)⟩⟩,⟨⟨⟨Z289,Z4741,Z289,Z289⟩,⟨(R u89 Z1338 89),Z5812,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2390 112),(R (R Z6755 u68 68) u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3506,Z7531,Z3506,Z3506⟩⟩,⟨⟨Z573,Z5025,Z573,Z573⟩,⟨(R u32 Z1535 32),Z6080,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2676,Z6951,Z2676,Z2676⟩,Z3764⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5264,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u106 Z1755 106),Z6284,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z3043,Z7129,Z3043,Z3043⟩,Z3993⟩,⟨⟨(R Z1040 u68 68),Z5540,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1974 u118 118),Z6546,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3318,Z7354,Z3318,Z3318⟩,Z4335⟩⟩,⟨⟨⟨Z310,Z4785,Z310,Z310⟩,⟨(R u89 Z1400 89),Z5869,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2467 48),(R Z6796 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3564,Z7606,Z3564,Z3564⟩⟩,⟨⟨(R Z639 u9 9),Z5070,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1578 32),Z6119,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2749,Z7010,Z2749,Z2749⟩,Z3821⟩,⟨⟨Z924,Z5330,Z924,Z924⟩,⟨(R u107 Z1811 107),Z6328,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z3105,(R Z7164 u118 118),Z3105,Z3105⟩,Z4075⟩,⟨⟨(R u85 Z1129 85),Z5584,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2026 u119 119),Z6592,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3351,Z7398,Z3351,Z3351⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4609,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1216 32),(R Z5720 u109 109),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),(R Z6682 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3422,Z7451,Z3422,Z3422⟩⟩,⟨⟨Z354,Z4901,Z354,Z354⟩,⟨(R u96 Z1452 96),(R Z5992 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2557 113),(R (R Z6877 u68 68) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,Z7770,Z3639,Z3639⟩⟩,⟨⟨(R Z718 u74 74),Z5146,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1645 96),(R Z6182 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2887 u118 118) u119 119),Z7066,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3858⟩,⟨⟨Z979,Z5388,Z979,Z979⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6384 u118 118),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z3181,(R Z7251 u74 74),Z3181,Z3181⟩,Z4179⟩⟩,⟨⟨⟨Z256,Z4713,Z256,Z256⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5767,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2303,(R Z6730 u68 68),Z2303,Z2303⟩,⟨Z3465,(R Z7482 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z512,Z4942,Z512,Z512⟩,⟨(R u89 (R u85 Z1510 85) 89),Z6038,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6924,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3670,Z7817,Z3670,Z3670⟩⟩,⟨⟨Z748,Z5211,Z748,Z748⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6242,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u106 Z2991 106),Z7092,(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z3880⟩,⟨⟨Z1011,Z5473,Z1011,Z1011⟩,⟨Z1931,(R Z6430 u118 118),Z1931,Z1931⟩,⟨(R Z3261 u119 119),(R (R Z7286 u74 74) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩,Z4245⟩⟩,⟨⟨⟨Z293,Z4751,Z293,Z293⟩,⟨Z1360,(R Z5828 u109 109),Z1360,Z1360⟩,⟨(R u48 Z2410 48),(R (R Z6774 u68 68) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3512,Z7543,Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z5056,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u96 Z1549 96),Z6096,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2680,Z6965,Z2680,Z2680⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5272 u109 109),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z6292,Z1765,Z1765⟩,⟨Z3052,Z7137,Z3052,Z3052⟩,Z4017⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5548,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u55 Z1989 55),Z6558,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3322,Z7371,Z3322,Z3322⟩,Z4361⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4816,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1413,(R Z5874 u68 68),Z1413,Z1413⟩,⟨(R u112 Z2475 112),(R Z6810 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3575,Z7611,Z3575,Z3575⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5078,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z6136,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2756 u50 50),Z7015,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3827⟩,⟨⟨(R Z930 u81 81),Z5337,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1820,Z6340,Z1820,Z1820⟩,⟨Z3115,Z7172,Z3115,Z3115⟩,(R Z4101 u109 109)⟩,⟨⟨(R u55 Z1168 55),Z5621,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u48 Z2039 48),Z6600,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3372,Z7405,Z3372,Z3372⟩,Z4483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4535 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1185 85),Z5668,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),Z6624,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3388,Z7413,Z3388,Z3388⟩⟩,⟨⟨Z336,Z4839,Z336,Z336⟩,⟨(R u32 Z1425 32),(R Z5956 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2484 112),(R Z6846 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3613,Z7631,Z3613,Z3613⟩⟩,⟨⟨Z671,Z5104,Z671,Z671⟩,⟨(R u96 Z1603 96),(R Z6150 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u55 Z2796 55),(R Z7044 u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3843⟩,⟨⟨Z936,Z5359,Z936,Z936⟩,⟨Z1828,Z6350,Z1828,Z1828⟩,⟨Z3135,(R Z7194 u74 74),Z3135,Z3135⟩,Z4115⟩⟩,⟨⟨⟨Z161,(R Z4629 u109 109),Z161,Z161⟩,⟨(R u96 Z1232 96),(R Z5743 u109 109),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u107 (R u105 Z2226 105) 107),Z6704,(R u107 (R u105 Z2226 105) 107),(R u107 (R u105 Z2226 105) 107)⟩,⟨Z3430,Z7458,Z3430,Z3430⟩⟩,⟨⟨Z378,Z4911,Z378,Z378⟩,⟨(R (R Z1487 u21 21) u25 25),(R Z6006 u68 68),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u113 Z2605 113),Z6893,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,(R Z7788 u118 118),Z3647,Z3647⟩⟩,⟨⟨Z724,Z5164,Z724,Z724⟩,⟨(R u96 Z1650 96),(R Z6202 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2959,Z7073,Z2959,Z2959⟩,Z3863⟩,⟨⟨(R Z985 u81 81),(R Z5408 u109 109),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1875,Z6397,Z1875,Z1875⟩,⟨Z3207,(R Z7262 u74 74),Z3207,Z3207⟩,Z4201⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4723,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1327,Z5787,Z1327,Z1327⟩,⟨(R u48 Z2362 48),(R Z6740 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3495,Z7493,Z3495,Z3495⟩⟩,⟨⟨Z546,Z4992,Z546,Z546⟩,⟨(R u32 Z1522 32),Z6050,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2669,Z6937,Z2669,Z2669⟩,Z3756⟩,⟨⟨Z774,Z5231,Z774,Z774⟩,⟨(R (R (R Z1737 u2 2) u42 42) u50 50),Z6262,(R (R (R Z1737 u2 2) u42 42) u50 50),(R (R (R Z1737 u2 2) u42 42) u50 50)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7099,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3975⟩,⟨⟨Z1019,Z5505,Z1019,Z1019⟩,⟨Z1951,Z6444,Z1951,Z1951⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7310,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4277⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4759,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1385,Z5833,Z1385,Z1385⟩,⟨(R u112 Z2435 112),(R Z6784 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3531,Z7566,Z3531,Z3531⟩⟩,⟨⟨Z620,Z5061,Z620,Z620⟩,⟨(R u96 Z1560 96),Z6106,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6992,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3800⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z5304 u109 109),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u107 Z1796 107),Z6310,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z3080,(R Z7147 u118 118),Z3080,Z3080⟩,Z4045⟩,⟨⟨Z1114,Z5562,Z1114,Z1114⟩,⟨Z2004,Z6570,Z2004,Z2004⟩,⟨Z3328,Z7386,Z3328,Z3328⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,Z5686,Z1201,Z1201⟩,⟨(R u112 Z2064 112),Z6662,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3397,(R Z7418 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z346,(R Z4863 u109 109),Z346,Z346⟩,⟨(R u32 Z1432 32),(R (R Z5964 u68 68) u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6858 u68 68) u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3617,(R Z7743 u118 118),Z3617,Z3617⟩⟩,⟨⟨Z679,Z5127,Z679,Z679⟩,⟨(R u96 Z1607 96),Z6164,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7054,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3850⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z5368 u109 109),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1844,Z6364,Z1844,Z1844⟩,⟨(R (R (R Z3156 u109 109) u117 117) u121 121),(R Z7207 u74 74),(R (R (R Z3156 u109 109) u117 117) u121 121),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,Z4127⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4647,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1241 96),Z5747,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u107 (R u105 Z2230 105) 107),(R Z6713 u68 68),(R u107 (R u105 Z2230 105) 107),(R u107 (R u105 Z2230 105) 107)⟩,⟨Z3437,(R Z7463 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z403,Z4923,Z403,Z403⟩,⟨(R u89 Z1498 89),(R Z6018 u68 68),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2626 u119 119),(R Z6904 u74 74),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3656,Z7805,Z3656,Z3656⟩⟩,⟨⟨Z738,(R Z5186 u109 109),Z738,Z738⟩,⟨(R u96 Z1654 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),Z7079,(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,Z3869⟩,⟨⟨Z992,Z5415,Z992,Z992⟩,⟨Z1897,Z6410,Z1897,Z1897⟩,⟨(R u55 Z3222 55),(R Z7269 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩,Z4219⟩⟩,⟨⟨⟨Z285,Z4734,Z285,Z285⟩,⟨Z1333,Z5795,Z1333,Z1333⟩,⟨(R u112 (R u106 Z2387 106) 112),(R Z6747 u68 68),(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,⟨Z3501,Z7525,Z3501,Z3501⟩⟩,⟨⟨(R Z559 u73 73),(R Z5016 u109 109),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1532 32),Z6070,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2673,Z6944,Z2673,Z2673⟩,Z3761⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5253 u109 109),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u106 Z1752 106),(R Z6274 u118 118),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z3032,Z7105,Z3032,Z3032⟩,Z3983⟩,⟨⟨Z1037,Z5524,Z1037,Z1037⟩,⟨(R Z1971 u118 118),Z6536,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7318,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4303⟩⟩,⟨⟨⟨Z303,Z4774,Z303,Z303⟩,⟨Z1394,Z5837,Z1394,Z1394⟩,⟨(R u48 Z2457 48),(R Z6790 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3539,Z7595,Z3539,Z3539⟩⟩,⟨⟨Z628,Z5065,Z628,Z628⟩,⟨(R u32 Z1575 32),Z6114,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2743,(R Z7004 u118 118),Z2743,Z2743⟩,Z3816⟩,⟨⟨Z921,Z5308,Z921,Z921⟩,⟨(R u107 Z1800 107),Z6318,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R Z3101 u108 108),(R Z7158 u118 118),(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4053⟩,⟨⟨(R u85 Z1124 85),Z5581,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2021,(R Z6582 u118 118),Z2021,Z2021⟩,⟨Z3337,(R Z7391 u118 118),Z3337,Z3337⟩,Z4417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z4603 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1210 32),Z5707,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),Z6672,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3417,Z7444,Z3417,Z3417⟩⟩,⟨⟨(R Z350 u69 69),Z4875,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1446 96),(R Z5978 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2551 113),(R Z6872 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,Z7757,Z3632,Z3632⟩⟩,⟨⟨Z697,(R Z5143 u109 109),Z697,Z697⟩,⟨(R u32 Z1642 32),(R Z6174 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u55 Z2841 55),Z7062,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3855⟩,⟨⟨Z969,(R Z5377 u109 109),Z969,Z969⟩,⟨Z1856,Z6378,Z1856,Z1856⟩,⟨Z3175,(R Z7225 u74 74),Z3175,Z3175⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4703 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1247 96),(R Z5763 u109 109),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2259 48),(R Z6725 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3452,Z7477,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),(R Z4932 u109 109),(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨(R u89 Z1505 89),Z6030,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2647,(R Z6915 u74 74),Z2647,Z2647⟩,⟨Z3663,(R Z7811 u118 118),Z3663,Z3663⟩⟩,⟨⟨Z742,Z5192,Z742,Z742⟩,⟨(R u96 Z1658 96),Z6234,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u106 Z2988 106),Z7086,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z3877⟩,⟨⟨Z999,Z5455,Z999,Z999⟩,⟨(R (R (R (R Z1923 u69 69) u97 97) u109 109) u117 117),Z6420,(R (R (R (R Z1923 u69 69) u97 97) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u97 97) u109 109) u117 117)⟩,⟨(R Z3258 u119 119),(R Z7282 u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩,Z4237⟩⟩,⟨⟨⟨Z290,Z4743,Z290,Z290⟩,⟨(R u89 Z1340 89),Z5813,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2403 48),(R (R Z6756 u68 68) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3508,Z7538,Z3508,Z3508⟩⟩,⟨⟨Z588,Z5027,Z588,Z588⟩,⟨(R u96 Z1546 96),(R Z6082 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2677,Z6957,Z2677,Z2677⟩,Z3765⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5265,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u106 Z1756 106),Z6286,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u107 Z3044 107),Z7131,(R u107 Z3044 107),(R u107 Z3044 107)⟩,Z4003⟩,⟨⟨(R Z1041 u68 68),Z5541,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1975 u118 118),Z6548,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3319,Z7360,Z3319,Z3319⟩,(R Z4349 u109 109)⟩⟩,⟨⟨⟨Z320,(R Z4794 u109 109),Z320,Z320⟩,⟨(R u89 Z1401 89),Z5870,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2471 48),(R Z6798 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3566,(R Z7607 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R Z643 u9 9),Z5071,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1579 32),Z6130,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2750,(R Z7011 u118 118),Z2750,Z2750⟩,Z3823⟩,⟨⟨Z925,Z5332,Z925,Z925⟩,⟨(R Z1814 u97 97),(R Z6330 u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z3107,(R Z7165 u118 118),Z3107,Z3107⟩,Z4083⟩,⟨⟨(R Z1147 u118 118),Z5586,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2027 u119 119),Z6594,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3352,Z7401,Z3352,Z3352⟩,(R Z4449 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R Z139 u68 68),Z4613,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u32 Z1218 32),Z5724,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u106 (R u105 Z2167 105) 106),(R Z6684 u118 118),(R u106 (R u105 Z2167 105) 106),(R u106 (R u105 Z2167 105) 106)⟩,⟨Z3424,Z7452,Z3424,Z3424⟩⟩,⟨⟨Z356,Z4903,Z356,Z356⟩,⟨(R u96 Z1456 96),(R Z5994 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2558 113),Z6885,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3641,(R Z7771 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R Z719 u74 74),Z5147,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6184 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7067,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3859⟩,⟨⟨Z980,Z5389,Z980,Z980⟩,⟨(R (R Z1869 u68 68) u108 108),Z6390,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z3182,(R Z7254 u74 74),Z3182,Z3182⟩,Z4181⟩⟩,⟨⟨⟨Z261,Z4715,Z261,Z261⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z5779 u109 109),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2315,(R Z6733 u68 68),Z2315,Z2315⟩,⟨Z3488,Z7486,Z3488,Z3488⟩⟩,⟨⟨Z518,(R Z4947 u109 109),Z518,Z518⟩,⟨(R u89 Z1511 89),Z6042,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6926,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3672⟩,⟨⟨Z749,(R Z5217 u109 109),Z749,Z749⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨(R Z2994 u121 121),Z7093,(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z3881⟩,⟨⟨Z1014,(R Z5476 u109 109),Z1014,Z1014⟩,⟨Z1934,(R Z6432 u118 118),Z1934,Z1934⟩,⟨(R Z3262 u119 119),(R Z7291 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩,Z4247⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4752,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1377,(R Z5829 u109 109),Z1377,Z1377⟩,⟨(R u48 Z2411 48),(R Z6778 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3514,Z7544,Z3514,Z3514⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5057,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u96 Z1556 96),Z6098,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z6966 u118 118),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5284,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1786 u43 43) u51 51),Z6294,(R (R Z1786 u43 43) u51 51),(R (R Z1786 u43 43) u51 51)⟩,⟨Z3054,Z7139,Z3054,Z3054⟩,(R Z4029 u109 109)⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5555,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1990,Z6560,Z1990,Z1990⟩,⟨Z3323,(R Z7372 u118 118),Z3323,Z3323⟩,Z4363⟩⟩,⟨⟨⟨Z331,Z4818,Z331,Z331⟩,⟨(R u32 Z1418 32),(R Z5875 u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2476 112),(R Z6815 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3577,Z7621,Z3577,Z3577⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),(R Z5083 u109 109),(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,⟨(R u96 Z1599 96),Z6138,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2757 u50 50),Z7025,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3828⟩,⟨⟨(R Z931 u81 81),Z5338,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1821,Z6344,Z1821,Z1821⟩,⟨Z3121,(R Z7178 u74 74),Z3121,Z3121⟩,(R Z4103 u109 109)⟩,⟨⟨(R Z1169 u21 21),Z5624,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2041 48),Z6608,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3375,(R Z7406 u118 118),Z3375,Z3375⟩,(R Z4493 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26094 ok26094)

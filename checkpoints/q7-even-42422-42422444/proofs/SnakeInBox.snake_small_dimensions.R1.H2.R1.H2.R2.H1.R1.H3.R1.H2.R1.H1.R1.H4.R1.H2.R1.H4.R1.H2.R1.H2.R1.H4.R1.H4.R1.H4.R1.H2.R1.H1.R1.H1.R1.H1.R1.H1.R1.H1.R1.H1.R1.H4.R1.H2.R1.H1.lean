import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s25201 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 8855337958876459368472) (lf 286731) (lf 286731)) (node (lf 3288719405) (lf 7453160220494521352200) (lf 3288719405) (lf 3288719405)) (node (lf 9150562459341049888920) (lf 135255500439656) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3326211)) (node (node (lf 7526974222789667537028) (lf 9371900848231422787630) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515681) (lf 134149814779916) (lf 1515681) (lf 1515681)) (lf 1827037) (lf 3408193)) (node (node (lf 101715094462601) (lf 10805673996) (lf 101715094462601) (lf 101715094462601)) (node (lf 8634004080183119200394) (lf 1098969576328445972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1080992568731861164) (lf 3424633)) (node (node (lf 11611185285) (lf 1044926383820439590) (lf 11611185285) (lf 11611185285)) (node (lf 185823505596499) (lf 9224443978236673507354) (lf 185823505596499) (lf 185823505596499)) (lf 66528306077753) (lf 131954482479158))) (node (node (node (lf 1188989886728962057) (lf 1144000075715231772) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686377) (lf 115457848393736) (lf 16174686377) (lf 16174686377)) (lf 138003676356811) (lf 3211535)) (node (node (lf 96217938911371) (lf 1144034160575987766) (lf 96217938911371) (lf 96217938911371)) (node (lf 179226167279687) (lf 82472901722126) (lf 179226167279687) (lf 179226167279687)) (lf 23757406242) (lf 3342667)) (node (node (lf 10671595675) (lf 1044923633766301710) (lf 10671595675) (lf 10671595675)) (node (lf 61028197556295) (lf 7305658333195195957270) (lf 61028197556295) (lf 61028197556295)) (lf 13503584176538449985582) (lf 900827137522073616)) (node (node (lf 57727112224777) (lf 16375881844) (lf 57727112224777) (lf 57727112224777)) (node (lf 120960776315090) (lf 7453376408669798318116) (lf 120960776315090) (lf 120960776315090)) (lf 68727732002907) (lf 1135020368882270286))) (node (node (node (lf 1006739467) (lf 7600842277067709333544) (lf 1006739467) (lf 1006739467)) (node (lf 1515689) (lf 675616911396077580) (lf 1515689) (lf 1515689)) (lf 6241820701) (lf 3490073)) (node (node (lf 97316511015053) (lf 9371900864724097204300) (lf 97316511015053) (lf 97316511015053)) (node (lf 128107668906183) (lf 108861181181966) (lf 128107668906183) (lf 128107668906183)) (lf 1621361844068098120) (lf 3228003)) (node (node (lf 34636696870927) (lf 10067386390) (lf 34636696870927) (lf 34636696870927)) (node (lf 131406606491847) (lf 8560181045397803286550) (lf 131406606491847) (lf 131406606491847)) (lf 16175194321) (lf 963853888912646168)) (node (node (lf 8560118009301034123428) (lf 1071967772794011722) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 135804250415303) (lf 130853024677926) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606975708) (lf 7379409277394614468624))) (node (node (node (lf 42333143965709) (lf 1144008871808253996) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309023) (lf 6051225687487578062860) (lf 4228309023) (lf 4228309023)) (lf 6376054815) (lf 3326245)) (node (node (lf 47832447000599) (lf 111061479989322) (lf 47832447000599) (lf 47832447000599)) (node (lf 58829040082955) (lf 9224317870850037137422) (lf 58829040082955) (lf 58829040082955)) (lf 1630370142700265546) (lf 3457393)) (node (node (lf 1318945) (lf 945844442769276954) (lf 1318945) (lf 1318945)) (node (lf 7583965201) (lf 9224110711864247484442) (lf 7583965201) (lf 7583965201)) (lf 1135043461982748884) (lf 900827139132686376)) (node (node (lf 91277957943850287122137102) (lf 5534653800828964536328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 130855172161606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056889) (lf 5829873772398985314328)))) (node (node (node (node (lf 1597579) (lf 9372026936926361485336) (lf 1597579) (lf 1597579)) (node (lf 7583703085) (lf 7305604282303086018568) (lf 7583703085) (lf 7583703085)) (node (lf 50033349713947) (lf 137454926381166) (lf 50033349713947) (lf 50033349713947)) (lf 3482023)) (node (node (lf 1171471) (lf 9150666020136072118318) (lf 1171471) (lf 1171471)) (node (lf 2105505) (lf 9002920912068589207564) (lf 2105505) (lf 2105505)) (lf 1826977) (lf 3260741)) (node (node (lf 972865490711134344) (lf 88520215658510) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5167996941) (lf 15570108436) (lf 5167996941) (lf 5167996941)) (lf 1957999) (lf 3244411)) (node (node (lf 30239724216359) (lf 17248600134) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860996235458) (lf 7453232293481722200100) (lf 119860996235458) (lf 119860996235458)) (lf 136905775554777) (lf 927851487487967304))) (node (node (node (lf 92919001325701) (lf 7822176178857304195102) (lf 92919001325701) (lf 92919001325701)) (node (lf 2007205) (lf 135249057988616) (lf 2007205) (lf 2007205)) (lf 138003407855771) (lf 3457297)) (node (node (lf 927828394321764490) (lf 7896134315027861192776) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 113263121064130) (lf 6125012664882062114830) (lf 113263121064130) (lf 113263121064130)) (lf 15705342146) (lf 3293523)) (node (node (lf 14698143899) (lf 90170758299668) (lf 14698143899) (lf 14698143899)) (node (lf 114912858300615) (lf 9002758787979561713686) (lf 114912858300615) (lf 114912858300615)) (lf 131407411798191) (lf 702645107102547992)) (node (node (lf 97318121824421) (lf 16778215457) (lf 97318121824421) (lf 97318121824421)) (node (lf 134155184308437) (lf 8781559996377811468324) (lf 134155184308437) (lf 134155184308437)) (lf 140204713140443) (lf 1117009268907638868))) (node (node (node (lf 5033287691) (lf 9371729708147047514152) (lf 5033287691) (lf 5033287691)) (node (lf 16711622825) (lf 1044912086343385100) (lf 16711622825) (lf 16711622825)) (lf 16980353243) (lf 3375389)) (node (node (lf 97316510998665) (lf 9150548944137946316878) (lf 97316510998665) (lf 97316510998665)) (node (lf 128107668906121) (lf 130851414065166) (lf 128107668906121) (lf 128107668906121)) (lf 136904835899593) (lf 3211625)) (node (node (lf 86441664369572614550765582) (lf 1044923634303172630) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8781650092566125297862) (lf 9076707893861119770646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175145137) (lf 1116976278524944408)) (node (node (lf 8560118009301034107016) (lf 1157560357721391178) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 135804653068499) (lf 7453376409769309945894) (lf 135804653068499) (lf 135804653068499)) (lf 140204578889967) (lf 7600842263873569800208))) (node (node (node (lf 9887797112474236461066) (lf 1144009971319881774) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1564831) (lf 8560027917512914272268) (lf 1564831) (lf 1564831)) (lf 17114587355) (lf 3260711)) (node (node (lf 1252047979033116695) (lf 88519813005320) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12175328519692063703115) (lf 10066509844) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 16846282987) (lf 3195253)) (node (node (lf 270353) (lf 1157559254988521498) (lf 270353) (lf 270353)) (node (lf 14027448465) (lf 108861986488346) (lf 14027448465) (lf 14027448465)) (lf 66528440148023) (lf 1080971124227833896)) (node (node (lf 131403519221903) (lf 8559919828922833928200) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120901717) (lf 127556905664586) (lf 8120901717) (lf 8120901717)) (lf 2105593) (lf 6198817661073102192664)))) (node (node (node (node (lf 11074117765) (lf 7526983236581629083676) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 8560027915313891016712) (lf 11879702701) (lf 11879702701)) (node (lf 121510733439179) (lf 9076707920249398837318) (lf 121510733439179) (lf 121510733439179)) (lf 3211529)) (node (node (lf 43432789811215) (lf 963880277192015926) (lf 43432789811215) (lf 43432789811215)) (node (lf 1728707) (lf 9076870017950147264524) (lf 1728707) (lf 1728707)) (lf 1810593) (lf 3211591)) (node (node (lf 1269787) (lf 738678859104550926) (lf 1269787) (lf 1269787)) (node (lf 114912724082829) (lf 16778215444) (lf 114912724082829) (lf 114912724082829)) (lf 69826572574799) (lf 3441021)) (node (node (lf 11678318759) (lf 14093533217) (lf 11678318759) (lf 11678318759)) (node (lf 5704933397) (lf 108862657576996) (lf 5704933397) (lf 5704933397)) (lf 136905641238745) (lf 1080973874818842696))) (node (node (node (lf 110511187435657) (lf 7822203200455068467230) (lf 110511187435657) (lf 110511187435657)) (node (lf 11437260579666835849238) (lf 9076707886164538376200) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 9224371956933029675162) (lf 3227925)) (node (node (lf 1187857) (lf 7896161336625625464904) (lf 1187857) (lf 1187857)) (node (lf 5436416071) (lf 8560027918612425900046) (lf 5436416071) (lf 5436416071)) (lf 2007269) (lf 3391835)) (node (node (lf 85837127663781805736280076) (lf 108862456250388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912858267791) (lf 115458787917846) (lf 114912858267791) (lf 114912858267791)) (lf 1144046262788145326) (lf 774702701744513048)) (node (node (lf 128104447402121) (lf 945864784204152902) (lf 128104447402121) (lf 128104447402121)) (node (lf 65426781003847) (lf 9224317882944665042980) (lf 65426781003847) (lf 65426781003847)) (lf 16846250203) (lf 1135039060579942512))) (node (node (node (lf 13624254603) (lf 9371846801737359360040) (lf 13624254603) (lf 13624254603)) (node (lf 16845889691) (lf 82472767504396) (lf 16845889691) (lf 16845889691)) (lf 14832803997) (lf 3490077)) (node (node (lf 46731190542357) (lf 9372062995410194464846) (lf 46731190542357) (lf 46731190542357)) (node (lf 1044953874296258696) (lf 7748542316153569624078) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1117024664621449384) (lf 3457387)) (node (node (lf 122606218076303) (lf 738678859909857306) (lf 122606218076303) (lf 122606218076303)) (node (lf 8781650092566125265038) (lf 6125057707475405668378) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1675407239156768852) (lf 756691601501478942)) (node (node (lf 97318390243469) (lf 1157555960211685458) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804116164759) (lf 8781559997477323096102) (lf 135804116164759) (lf 135804116164759)) (lf 140204310388927) (lf 7896107262643771342864))) (node (node (node (lf 112711552835723) (lf 9371846805035894243374) (lf 112711552835723) (lf 112711552835723)) (node (lf 17114325151) (lf 8781397853597086302220) (lf 17114325151) (lf 17114325151)) (lf 14967038111) (lf 3506473)) (node (node (lf 14362542231) (lf 9127075848) (lf 14362542231) (lf 14362542231)) (node (lf 12175328519692063694858) (lf 1125984577425457172) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 16980467885) (lf 3162487)) (node (node (lf 1319057) (lf 17248321572) (lf 1319057) (lf 1319057)) (node (lf 16174948553) (lf 130852219371546) (lf 16174948553) (lf 16174948553)) (lf 1684415537855774774) (lf 954870335063883822)) (node (node (lf 131404458745999) (lf 78074452492296) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711885015) (lf 137452510462026) (lf 16711885015) (lf 16711885015)) (lf 3195139) (lf 7822176175558769311768)))) (node (node (node (node (lf 40133852274697) (lf 7822194192156302082076) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 8560036922513145774088) (lf 11879686313) (lf 11879686313)) (node (lf 121510733373595) (lf 9224480053213180903534) (lf 121510733373595) (lf 121510733373595)) (lf 3244301)) (node (node (lf 9961593097067841052682) (lf 1117005965339246646) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 21743960140) (lf 9529622542) (lf 21743960140) (lf 21743960140)) (lf 2105553) (lf 3162443)) (node (node (lf 10404368998033204142090) (lf 17248141326) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 14027432077) (lf 90170020102166) (lf 14027432077) (lf 14027432077)) (lf 69826438324271) (lf 3441023)) (node (node (lf 26940786663461) (lf 17248878696) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400632852) (lf 130852890460196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854496202495295672) (lf 954876383787122766))) (node (node (node (lf 900812294115631236) (lf 7600977379558972555294) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825655849) (lf 6124958620587021942796) (lf 3825655849) (lf 3825655849)) (lf 1810525) (lf 3162391)) (node (node (lf 82209907429036952849072140) (lf 9372026963314640552008) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 57729259986953) (lf 9224110705267177717774) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642313) (lf 3473761)) (node (node (lf 990879889489084556) (lf 130852689133588) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113813078204559) (lf 135249997512726) (lf 113813078204559) (lf 113813078204559)) (lf 13577380161132323012656) (lf 900827138058944536)) (node (node (lf 128105521160357) (lf 1157560357452955718) (lf 128105521160357) (lf 128105521160357)) (node (lf 103367511432038939215052822) (lf 108862791794726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672658288700) (lf 5829873768000938803216))) (node (node (node (lf 1155085) (lf 9371900844932887904296) (lf 1155085) (lf 1155085)) (node (lf 8389107757) (lf 8781325796003048243212) (lf 8389107757) (lf 8389107757)) (lf 6376087631) (lf 3178789)) (node (node (lf 151738242007061) (lf 9372026971011221946454) (lf 151738242007061) (lf 151738242007061)) (node (lf 58829174317131) (lf 9076707889463073259534) (lf 58829174317131) (lf 58829174317131)) (lf 1925227) (lf 3342703)) (node (node (lf 8191075032088930599054) (lf 891801247240732698) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7583965261) (lf 7748371185964799000602) (lf 7583965261) (lf 7583965261)) (lf 16712114405) (lf 963857187447529502)) (node (node (lf 96768634421388) (lf 1157560359734657128) (lf 96768634421388) (lf 96768634421388)) (node (lf 8191327264458147414166) (lf 8781695105466144456742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445881518900173848766) (lf 7600977371862391160848))) (node (node (node (lf 112711552868493) (lf 9150512897748741242926) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564849) (lf 111060070252556) (lf 1564849) (lf 1564849)) (lf 778321) (lf 3506479)) (node (node (lf 31337759301653) (lf 1157552656710696968) (lf 31337759301653) (lf 31337759301653)) (node (lf 120410282221707) (lf 11140382740) (lf 120410282221707) (lf 120410282221707)) (lf 16980418765) (lf 3309943)) (node (node (lf 1315075283132653602) (lf 1107975679092113444) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 50033618231379) (lf 7748524308352129875994) (lf 50033618231379) (lf 50033618231379)) (lf 16645021910) (lf 1135014320159031342)) (node (node (lf 1071961176731410574) (lf 1107960283042840584) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14564368537) (lf 135254024044626) (lf 14564368537) (lf 14564368537)) (lf 3260675) (lf 7822203197156533583896))))) (node (node (node (node (node (lf 17314365450) (lf 9298059816646293913624) (lf 17314365450) (lf 17314365450)) (node (lf 3288719401) (lf 7748308125674411048968) (lf 3288719401) (lf 3288719401)) (node (lf 1794139) (lf 137454523727976) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 9150548926545760272430) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2105529) (lf 135249326424076) (lf 2105529) (lf 2105529)) (lf 1827033) (lf 3178821)) (node (node (lf 119307280507017) (lf 17248124940) (lf 119307280507017) (lf 119307280507017)) (node (lf 8634058123378647646346) (lf 13288128532) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1135039063197843628) (lf 3449251)) (node (node (lf 15369347237) (lf 1157552658723962918) (lf 15369347237) (lf 15369347237)) (node (lf 120410953392339) (lf 9224470999834437779482) (lf 120410953392339) (lf 120410953392339)) (lf 113643749955258445145505848) (lf 136347495350307))) (node (node (node (lf 84122371432581) (lf 9371864809538799108124) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686353) (lf 127552476479496) (lf 16174686353) (lf 16174686353)) (lf 122610245001371) (lf 3244303)) (node (node (lf 113811198697611) (lf 1144046255204073526) (lf 113811198697611) (lf 113811198697611)) (node (lf 179226167328839) (lf 7453160223793056235534) (lf 179226167328839) (lf 179226167328839)) (lf 1925349) (lf 3162451)) (node (node (lf 14698127515) (lf 1157559254183215118) (lf 14698127515) (lf 14698127515)) (node (lf 43435743043599) (lf 7453232285785140805654) (lf 43435743043599) (lf 43435743043599)) (lf 140203907735759) (lf 963877532305375248)) (node (node (lf 89462576903014139050622984) (lf 17248977012) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1098999269854716114) (lf 8560181053094384680996) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 13946306041455445885018) (lf 963886874261880867))) (node (node (node (lf 1812045835) (lf 7822203205952626606120) (lf 1812045835) (lf 1812045835)) (node (lf 1515673) (lf 747674506507747340) (lf 1515673) (lf 1515673)) (lf 8389369885) (lf 3162395)) (node (node (lf 114908697059469) (lf 9372026965513663807564) (lf 114908697059469) (lf 114908697059469)) (node (lf 119310502125705) (lf 111060204470286) (lf 119310502125705) (lf 119310502125705)) (lf 1621361844068098088) (lf 3260771)) (node (node (lf 86440483642843358226989070) (lf 17248206870) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 122609439662223) (lf 8560199059796312801302) (lf 122609439662223) (lf 122609439662223)) (lf 16175194289) (lf 963877532842246168)) (node (node (lf 8560081976655523119240) (lf 1157555959674814538) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119311441649815) (lf 134151559610406) (lf 119311441649815) (lf 119311441649815)) (lf 2089087) (lf 7526983229984559317008))) (node (node (node (lf 42334217707533) (lf 9372026947921477763116) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341879) (lf 6125012663782550487052) (lf 8523341879) (lf 8523341879)) (lf 8523603999) (lf 3162407)) (node (node (lf 47832447049751) (lf 725156514947497992) (lf 47832447049751) (lf 47832447049751)) (node (lf 50033081278475) (lf 9224416950041839468558) (lf 50033081278475) (lf 50033081278475)) (lf 1958123) (lf 3482023)) (node (node (lf 270367) (lf 1044923634571608090) (lf 270367) (lf 270367)) (node (lf 14027448525) (lf 91269800181786) (lf 14027448525) (lf 14027448525)) (lf 2023543) (lf 954855485616750627)) (node (node (lf 11142328850567594819598) (lf 6124949611188743929864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973401685) (lf 134153707094086) (lf 5973401685) (lf 5973401685)) (lf 1056881) (lf 702645108377616408)))) (node (node (node (node (lf 13020250244) (lf 6346391615862070296604) (lf 13020250244) (lf 13020250244)) (node (lf 3288670225) (lf 8559982879317617229832) (lf 3288670225) (lf 3288670225)) (node (lf 67626072694811) (lf 135256305746036) (lf 67626072694811) (lf 67626072694811)) (lf 3514795)) (node (node (lf 17043571204107) (lf 9372026949020989390894) (lf 17043571204107) (lf 17043571204107)) (node (lf 1153025970560958624) (lf 9002956940865608237068) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 1810649) (lf 3293509)) (node (node (lf 972878685320454294) (lf 1157507577135939598) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 5436448781) (lf 15972810772) (lf 5436448781) (lf 5436448781)) (lf 69826572574827) (lf 3375485)) (node (node (lf 1324083581899038754) (lf 13556596769) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 119861130453186) (lf 7748380198661611896868) (lf 119861130453186) (lf 119861130453186)) (lf 136905775456473) (lf 954873085252239432))) (node (node (node (lf 110511187370117) (lf 7895963155152276619294) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443187365) (lf 137448081276936) (lf 16443187365) (lf 16443187365)) (lf 138003407790235) (lf 3490065)) (node (node (lf 927837190414786698) (lf 8855365006862502707272) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 117661167575234) (lf 84671925010446) (lf 117661167575234) (lf 117661167575234)) (lf 1908965) (lf 3342675)) (node (node (lf 981871590655615114) (lf 270356) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 131405666967755) (lf 9076545764274534137878) (lf 131405666967755) (lf 131405666967755)) (lf 1144046262788374734) (lf 711652306357305368)) (node (node (lf 101716168335525) (lf 16778535034) (lf 101716168335525) (lf 101716168335525)) (node (lf 1761367) (lf 9076707901557701165092) (lf 1761367) (lf 1761367)) (lf 16980599003) (lf 1144030862041055267))) (node (node (node (lf 5033385995) (lf 963862685005824040) (lf 5033385995) (lf 5033385995)) (node (lf 16711622809) (lf 1098955282677137420) (lf 16711622809) (lf 16711622809)) (lf 14832853149) (lf 3391773)) (node (node (lf 7674638256168252850316) (lf 9371909873022863589454) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1044953874766045382) (lf 134149948997646) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 136905372803241) (lf 3309929)) (node (node (lf 87421577519247) (lf 1157552657650221078) (lf 87421577519247) (lf 87421577519247)) (node (lf 8191291231262545068174) (lf 9224281846451064619030) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445818464106941382832) (lf 1143997876691820568)) (node (node (lf 1417261) (lf 1126010968322555978) (lf 1417261) (lf 1417261)) (node (lf 122609976631447) (lf 7748524314949199642662) (lf 122609976631447) (lf 122609976631447)) (lf 140204578889951) (lf 7822203192758487072784))) (node (node (node (lf 9887797121270329483274) (lf 7600959373956556062766) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 2089151) (lf 91268860657676) (lf 2089151) (lf 2089151)) (lf 14967070879) (lf 3309863)) (node (node (lf 118208171548823) (lf 725162012505718792) (lf 118208171548823) (lf 118208171548823)) (node (lf 12175256455500821782538) (lf 909809593067159572) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16040943819) (lf 3277173)) (node (node (lf 1319071) (lf 747687708901818404) (lf 1319071) (lf 1319071)) (node (lf 14027432137) (lf 111061009776666) (lf 14027432137) (lf 14027432137)) (lf 69826975031351) (lf 1135014319756378152)) (node (node (lf 105015105872015) (lf 9002641686692668473352) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120901657) (lf 130855440597066) (lf 8120901657) (lf 8120901657)) (lf 2105585) (lf 7379409281792660979736)))) (node (node (node (node (lf 90169349832837) (lf 7600770212876601507868) (lf 90169349832837) (lf 90169349832837)) (node (lf 11879702697) (lf 9224110701968642834440) (lf 11879702697) (lf 11879702697)) (node (lf 138003542139091) (lf 9003056054142271029322) (lf 138003542139091) (lf 138003542139091)) (lf 3293449)) (node (node (lf 43433863553039) (lf 1144024264971190326) (lf 43433863553039) (lf 43433863553039)) (node (lf 5704884297) (lf 9224470992137856385036) (lf 5704884297) (lf 5704884297)) (lf 1777873) (lf 3227975)) (node (node (lf 17044376608779) (lf 1157516373229092878) (lf 17044376608779) (lf 17044376608779)) (node (lf 14832738507) (lf 1044946171204288532) (lf 14832738507) (lf 14832738507)) (lf 69826572574767) (lf 3473789)) (node (node (lf 1376423) (lf 14094180434) (lf 1376423) (lf 1376423)) (node (lf 64327135158293) (lf 111061680865316) (lf 64327135158293) (lf 64327135158293)) (lf 9445854497302812360888) (lf 1117002666804314147))) (node (node (node (lf 110512261243017) (lf 9371729702649489375262) (lf 110512261243017) (lf 110512261243017)) (node (lf 11437512784544570728486) (lf 8560235080896750436360) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 9224371956933029609626) (lf 3277077)) (node (node (lf 9346855575561) (lf 8855392028460266979400) (lf 9346855575561) (lf 9346855575561)) (node (lf 5973286983) (lf 8781388847497343172622) (lf 5973286983) (lf 5973286983)) (lf 1876133) (lf 3318163)) (node (node (lf 121506572230797) (lf 111061479538708) (lf 121506572230797) (lf 121506572230797)) (node (lf 131405666967695) (lf 127553416003606) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696787118) (lf 783709901133471768)) (node (node (lf 97318121808009) (lf 1157540566243360838) (lf 97318121808009) (lf 97318121808009)) (node (lf 47834326425623) (lf 8781695104366632828964) (lf 47834326425623) (lf 47834326425623)) (lf 1144052860663447770) (lf 1144046259834699888))) (node (node (node (lf 10403045515) (lf 9371864816135868874792) (lf 10403045515) (lf 10403045515)) (node (lf 2056347) (lf 7453160222693544607756) (lf 2056347) (lf 2056347)) (lf 16980353229) (lf 3359007)) (node (node (lf 151734483877909) (lf 9150548947436481200212) (lf 151734483877909) (lf 151734483877909)) (node (lf 1044953874766045320) (lf 8560199055398266290190) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1080992018976014504) (lf 3211631)) (node (node (lf 105014031999119) (lf 10335035418) (lf 105014031999119) (lf 105014031999119)) (node (lf 8781650092016033906830) (lf 90170288537626) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 204517216788564) (lf 783713199668355102)) (node (node (lf 11879686309) (lf 1157560358258262098) (lf 11879686309) (lf 11879686309)) (node (lf 122609976533143) (lf 9076707902657212792870) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099734106334) (lf 8043681215233716191248))) (node (node (node (lf 95117487743109) (lf 7600977388355065577518) (lf 95117487743109) (lf 95117487743109)) (node (lf 499761) (lf 9002758782482003574796) (lf 499761) (lf 499761)) (lf 17114587343) (lf 3391789)) (node (node (lf 14362591383) (lf 10805641224) (lf 14362591383) (lf 14362591383)) (node (lf 120410416455883) (lf 11006148628) (lf 120410416455883) (lf 120410416455883)) (lf 15772262573) (lf 3211639)) (node (node (lf 303139) (lf 1157533966891794468) (lf 303139) (lf 303139)) (node (lf 14027399313) (lf 134150754304026) (lf 14027399313) (lf 14027399313)) (lf 140204444672215) (lf 963877534318641198)) (node (node (lf 855780697969049742) (lf 7453124191697502322696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564384921) (lf 127557442535506) (lf 14564384921) (lf 14564384921)) (lf 3219847) (lf 7895963151853741735960)))) (node (node (node (node (lf 40134926082057) (lf 7600842270470639566876) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686289) (lf 8781397851398063046664) (lf 11879686289) (lf 11879686289)) (lf 122610245066955) (lf 3293453)) (node (node (lf 9961593105864873598986) (lf 1144027563506122806) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1630279) (lf 945833992576466958) (lf 1630279) (lf 1630279)) (lf 1712289) (lf 3195211)) (node (node (lf 1270064574955225115) (lf 891801246435426318) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 14832738445) (lf 7453223278585886048278) (lf 14832738445) (lf 14832738445)) (lf 69826438094895) (lf 107212584542232)) (node (node (lf 22542605918217) (lf 15972810785) (lf 22542605918217) (lf 22542605918217)) (node (lf 134704738771155) (lf 134151425392676) (lf 134704738771155) (lf 134704738771155)) (lf 2056315) (lf 963883583041880142))) (node (node (node (lf 900812294652502148) (lf 9371873817837565493278) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8120639543) (lf 78074720927756) (lf 8120639543) (lf 8120639543)) (lf 6241869901) (lf 3277079)) (node (node (lf 82209907429036952849072136) (lf 9298276015816687157320) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7047028745) (lf 91268994875406) (lf 7047028745) (lf 7047028745)) (lf 66528037642281) (lf 3514795)) (node (node (lf 120957017759884) (lf 738678859641421846) (lf 120957017759884) (lf 120957017759884)) (node (lf 131406606491851) (lf 137449020801046) (lf 131406606491851) (lf 131406606491851)) (lf 111225898279995991730552880) (lf 918817891967852568)) (node (node (lf 128104447385737) (lf 1157562556476244038) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311441748167) (lf 111061815083046) (lf 119311441748167) (lf 119311441748167)) (lf 14020102025498824769596) (lf 7379400270195359711248))) (node (node (node (lf 42333143932939) (lf 9150666016837537234984) (lf 42333143932939) (lf 42333143932939)) (node (lf 8389107741) (lf 9002686724887965515788) (lf 8389107741) (lf 8389107741)) (lf 6376087583) (lf 3195173)) (node (node (lf 1237015) (lf 9372026973210245202010) (lf 1237015) (lf 1237015)) (node (lf 43435877294091) (lf 9224281842053018107918) (lf 43435877294091) (lf 43435877294091)) (lf 8255299691) (lf 3375473)) (node (node (lf 8191210140627843104918) (lf 1157533966220705818) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436448785) (lf 8560027925209495666714) (lf 5436448785) (lf 5436448785)) (lf 16712114389) (lf 963877533244899358)) (node (node (lf 1433647) (lf 1157562558757945448) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 111063962566726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105473) (lf 9371864802941729341456))) (node (node (node (lf 112711552835717) (lf 9371873826633658515502) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564833) (lf 115458116829196) (lf 1564833) (lf 1564833)) (lf 761937) (lf 3359031)) (node (node (lf 84628054252200188107210772) (lf 1071945231127920648) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 129207314800843) (lf 891803990382395412) (lf 129207314800843) (lf 129207314800843)) (lf 15369609389) (lf 3342711)) (node (node (lf 160531382312994) (lf 11141390374) (lf 160531382312994) (lf 160531382312994)) (node (lf 1522266157846528083) (lf 8560181047596826542106) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 17047675094) (lf 116553870131235)) (node (node (lf 8781505959783715618958) (lf 6051207670890045292552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711885001) (lf 137453047332946) (lf 16711885001) (lf 16711885001)) (lf 3285391) (lf 900803493190090776))))) (node (node (node (node (node (lf 1138821) (lf 9371846792941266337816) (lf 1138821) (lf 1138821)) (node (lf 3288719377) (lf 6051225685288554807304) (lf 3288719377) (lf 3288719377)) (node (lf 52232909905947) (lf 134156391448686) (lf 52232909905947) (lf 52232909905947)) (lf 3416479)) (node (node (lf 7527046286980976582794) (lf 9371909855430677545006) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450145) (lf 137448349712396) (lf 1450145) (lf 1450145)) (lf 1827025) (lf 3195205)) (node (node (lf 119309428007049) (lf 1044923633632083980) (lf 119309428007049) (lf 119309428007049)) (node (lf 8634058124478159274122) (lf 13556596756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1135035764260307116) (lf 3187075)) (node (node (lf 1026915284316102788) (lf 13288128545) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 981902380739748034) (lf 91270471270436) (lf 981902380739748034) (lf 981902380739748034)) (lf 113643749955257345633878072) (lf 139646432886819))) (node (node (node (lf 92918464454789) (lf 9372026939125384740892) (lf 92918464454789) (lf 92918464454789)) (node (lf 1515685) (lf 130851011411976) (lf 1515685) (lf 1515685)) (lf 138003407855819) (lf 3375377)) (node (node (lf 113811198828687) (lf 1144050653250650166) (lf 113811198828687) (lf 113811198828687)) (node (lf 118211393167559) (lf 8559964868217642598414) (lf 118211393167559) (lf 118211393167559)) (lf 1876163) (lf 3195219)) (node (node (lf 10671579275) (lf 1157560353694859278) (lf 10671579275) (lf 10671579275)) (node (lf 61028197556239) (lf 7748380190965030502422) (lf 61028197556239) (lf 61028197556239)) (lf 132507191861423) (lf 1116971880478433296)) (node (node (lf 89464347826477860678582308) (lf 16510099574) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 134154915848402) (lf 9224263839749136498724) (lf 134154915848402) (lf 134154915848402)) (lf 1702429936701104234) (lf 963886881576763476))) (node (node (node (lf 5033271307) (lf 8855220874082240544808) (lf 5033271307) (lf 5033271307)) (node (lf 2039993) (lf 9395404812) (lf 2039993) (lf 2039993)) (lf 14832853205) (lf 3244315)) (node (node (lf 97316511015049) (lf 9372062994310682837068) (lf 97316511015049) (lf 97316511015049)) (node (lf 128106595147913) (lf 115458251046926) (lf 128106595147913) (lf 128106595147913)) (lf 1621357445551554600) (lf 3309923)) (node (node (lf 86441664369572614550798358) (lf 1157533965952270358) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 131405532684431) (lf 8781559988681230073878) (lf 131405532684431) (lf 131405532684431)) (lf 132507192074417) (lf 981891931351760920)) (node (node (lf 8560118005452542083208) (lf 1098989370558283850) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 135804250415255) (lf 135251071254566) (lf 135804250415255) (lf 135804250415255)) (lf 69827243729007) (lf 7822176171160722800656))) (node (node (node (lf 42334217805837) (lf 963865983540707374) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341855) (lf 84671790792716) (lf 8523341855) (lf 8523341855)) (lf 14967070935) (lf 3211559)) (node (node (lf 1252047977422454807) (lf 1157502079175065608) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 58829174300683) (lf 9224443971639603740686) (lf 58829174300683) (lf 58829174300683)) (lf 2056427) (lf 3506545)) (node (node (lf 270365) (lf 1071945232335880218) (lf 270365) (lf 270365)) (node (lf 14027448521) (lf 7305658335394219212826) (lf 14027448521) (lf 14027448521)) (lf 69827109511255) (lf 954870334661230632)) (node (node (lf 97318524477583) (lf 76974940848136) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973401673) (lf 137452242026566) (lf 5973401673) (lf 5973401673)) (lf 2105599) (lf 7379400274593406222360)))) (node (node (node (node (lf 9463472261) (lf 711654506655629340) (lf 9463472261) (lf 9463472261)) (node (lf 7583703081) (lf 90169080578056) (lf 7583703081) (lf 7583703081)) (node (lf 67626072629275) (lf 137455329034356) (lf 67626072629275) (lf 67626072629275)) (lf 3383707)) (node (node (lf 25839664226315) (lf 9372062977818008420398) (lf 25839664226315) (lf 25839664226315)) (node (lf 1630403) (lf 9076743917160580661260) (lf 1630403) (lf 1630403)) (lf 1810641) (lf 3342661)) (node (node (lf 7969822190145161576584) (lf 725164211931660302) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6241755149) (lf 16375513108) (lf 6241755149) (lf 6241755149)) (lf 62129856929871) (lf 3391869)) (node (node (lf 1324087979945549858) (lf 13557309514) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1744981) (lf 8781397866791225835556) (lf 1744981) (lf 1744981)) (lf 136905775456441) (lf 963880284506996808))) (node (node (node (lf 110512261111941) (lf 7527046288075924013086) (lf 110512261111941) (lf 110512261111941)) (node (lf 16376070308) (lf 8560199052099731406856) (lf 16376070308) (lf 16376070308)) (lf 9224371956933029675210) (lf 3178773)) (node (node (lf 927837191354318991) (lf 9150512912042392404040) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 117661570228418) (lf 90169483231246) (lf 117661570228418) (lf 117661570228418)) (lf 16443580645) (lf 3424597)) (node (node (lf 15944730714125) (lf 1318932) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912858300559) (lf 9224119716864478986262) (lf 114912858300559) (lf 114912858300559)) (lf 1144046262788374702) (lf 878288798956634136)) (node (node (lf 92919941079177) (lf 17249026170) (lf 92919941079177) (lf 92919941079177)) (node (lf 48934106587159) (lf 9224281854147646013476) (lf 48934106587159) (lf 48934106587159)) (lf 17114816747) (lf 1117010363385823267))) (node (node (node (lf 9597722763) (lf 1144006672784998440) (lf 9597722763) (lf 9597722763)) (node (lf 1564827) (lf 1107962482066096140) (lf 1564827) (lf 1564827)) (lf 14832804045) (lf 3440925)) (node (node (lf 7674638256168252850312) (lf 9150666037728258162766) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 972891882211819656) (lf 135249460641806) (lf 972891882211819656) (lf 972891882211819656)) (lf 136904835670185) (lf 3342697)) (node (node (lf 122606218076311) (lf 1157559254720086038) (lf 122606218076311) (lf 122606218076311)) (node (lf 8781587041621250719886) (lf 9224443976037650251798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2007157) (lf 711654505380560924)) (node (node (lf 1351112876781576204) (lf 1044950573076250706) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 135804116164807) (lf 8781541983078813581350) (lf 135804116164807) (lf 135804116164807)) (lf 140204578824415) (lf 9371729694952907980816))) (node (node (node (lf 95117487743115) (lf 8855337970971087274030) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819226783) (lf 7453232280287582666764) (lf 12819226783) (lf 12819226783)) (lf 14967038159) (lf 3326247)) (node (node (lf 10604445847) (lf 725164211529007112) (lf 10604445847) (lf 10604445847)) (node (lf 12175328513094859710474) (lf 738675003700232212) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16846250187) (lf 3309941)) (node (node (lf 1319069) (lf 1157516374705487908) (lf 1319069) (lf 1319069)) (node (lf 16174948557) (lf 115459056353306) (lf 16174948557) (lf 16174948557)) (lf 1684415537923154006) (lf 900827139535339566)) (node (node (lf 131404458746023) (lf 9076428662987640897544) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564384981) (lf 134153975529546) (lf 14564384981) (lf 14564384981)) (lf 3162371) (lf 756688303906160664)))) (node (node (node (node (lf 1122313) (lf 7895918118056491204636) (lf 1122313) (lf 1122313)) (node (lf 11879702673) (lf 91268592222216) (lf 11879702673) (lf 11879702673)) (node (lf 121510733439131) (lf 9076843030437243453514) (lf 121510733439131) (lf 121510733439131)) (lf 3326217)) (node (node (lf 43433863667727) (lf 1144026463994478646) (lf 43433863667727) (lf 43433863667727)) (node (lf 21743894600) (lf 738668406630416398) (lf 21743894600) (lf 21743894600)) (lf 2105561) (lf 3293511)) (node (node (lf 50029859676187) (lf 9529729038) (lf 50029859676187) (lf 50029859676187)) (node (lf 121509793849485) (lf 6125012669280108625942) (lf 121509793849485) (lf 121509793849485)) (lf 62129856700463) (lf 3506557)) (node (node (lf 1425575) (lf 17248698450) (lf 1425575) (lf 1425575)) (node (lf 7852466261) (lf 115459727441956) (lf 7852466261) (lf 7852466261)) (lf 9445854497302812229816) (lf 1135017070347386952))) (node (node (node (lf 756688309946753156) (lf 900806791724974110) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 93696104730989123407757334) (lf 8781695088973470040072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9224362949183415074970) (lf 3293461)) (node (node (lf 44531361882121) (lf 9150539933640156676168) (lf 44531361882121) (lf 44531361882121)) (node (lf 7047028807) (lf 9002749776382260445198) (lf 7047028807) (lf 7047028807)) (lf 16443547813) (lf 3375457)) (node (node (lf 87971467575436) (lf 127554154201108) (lf 87971467575436) (lf 87971467575436)) (node (lf 122609439695047) (lf 130851950936086) (lf 122609439695047) (lf 122609439695047)) (lf 1974385) (lf 83566507876376)) (node (node (lf 128104984289445) (lf 1157552660871446598) (lf 128104984289445) (lf 128104984289445)) (node (lf 65426781003799) (lf 9076870031144286797860) (lf 65426781003799) (lf 65426781003799)) (lf 2072701) (lf 1144050653250650147))) (node (node (node (lf 13624270987) (lf 8855364989270316662824) (lf 13624270987) (lf 13624270987)) (node (lf 16778772634) (lf 7748308127873434304524) (lf 16778772634) (lf 16778772634)) (lf 14832738461) (lf 3408159)) (node (node (lf 1243039678521868309) (lf 9372026969911710318676) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1663051) (lf 8781559984283183562766) (lf 1663051) (lf 1663051)) (lf 1117020815994978472) (lf 3244399)) (node (node (lf 122606218043535) (lf 10805788698) (lf 122606218043535) (lf 122606218043535)) (node (lf 7583965263) (lf 7305649328194964455450) (lf 7583965263) (lf 7583965263)) (lf 204517485224020) (lf 86865042759710)) (node (node (lf 11879686285) (lf 1157555961688080488) (lf 11879686285) (lf 11879686285)) (node (lf 135804116066455) (lf 9002956955159259398182) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099733975230) (lf 9150485859658302554128))) (node (node (node (lf 112709673787525) (lf 9371864819434403758126) (lf 112709673787525) (lf 112709673787525)) (node (lf 96718788214909369626001440) (lf 9224119711366920847372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14966972575) (lf 3457325)) (node (node (lf 1253401) (lf 17248092168) (lf 1253401) (lf 1253401)) (node (lf 129206509478091) (lf 945846087204503572) (lf 129206509478091) (lf 129206509478091)) (lf 16175112397) (lf 3252619)) (node (node (lf 319523) (lf 1044925284308811812) (lf 319523) (lf 319523)) (node (lf 16174948497) (lf 135250265948186) (lf 16174948497) (lf 16174948497)) (lf 139654621749462) (lf 1080971124630487086)) (node (node (lf 1071961176731410598) (lf 8559928836122088685576) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14564368585) (lf 130855977467986) (lf 14564368585) (lf 14564368585)) (lf 3227907) (lf 7379472332187444281368)))) (node (node (node (node (lf 1188989885655154697) (lf 900805692213346332) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16174686381) (lf 108860778528776) (lf 16174686381) (lf 16174686381)) (lf 138003676356819) (lf 3326221)) (node (node (lf 87420906365067) (lf 1117009263874179126) (lf 87420906365067) (lf 87420906365067)) (node (lf 47834058006599) (lf 1098956382188765198) (lf 47834058006599) (lf 47834058006599)) (lf 9445732885817342951584) (lf 3244363)) (node (node (lf 1270064574820999178) (lf 1157536164438687758) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 990906280989769868) (lf 7748371183765775745046) (lf 990906280989769868) (lf 990906280989769868)) (lf 13503584177088541573198) (lf 107212852977692)) (node (node (lf 57727112241189) (lf 15973228654) (lf 57727112241189) (lf 57727112241189)) (node (lf 134705007206611) (lf 135250937036836) (lf 134705007206611) (lf 134705007206611)) (lf 69827377979499) (lf 981897981551394894))) (node (node (node (lf 900812294652559497) (lf 9372026940224896368670) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639529) (lf 7453124193896525578252) (lf 8120639529) (lf 8120639529)) (lf 8389369947) (lf 3293463)) (node (node (lf 82209907429036952849055752) (lf 9372062992111659581512) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 128107132035271) (lf 7453232281387094294542) (lf 128107132035271) (lf 128107132035271)) (lf 62129453998121) (lf 3162467)) (node (node (lf 1302559) (lf 10066599958) (lf 1302559) (lf 1302559)) (node (lf 122609439694991) (lf 7453376400973216923670) (lf 122609439694991) (lf 122609439694991)) (lf 13577380161131920359472) (lf 954846689523687448)) (node (node (lf 128104984289417) (lf 945866983227408458) (lf 128104984289417) (lf 128104984289417)) (node (lf 135804250415315) (lf 115459861659686) (lf 135804250415315) (lf 135804250415315)) (lf 16980599029) (lf 7822122127965194256400))) (node (node (node (lf 42334217674763) (lf 9372026945722454507560) (lf 42334217674763) (lf 42334217674763)) (node (lf 1564735) (lf 9076473701182937939980) (lf 1564735) (lf 1564735)) (lf 6376054863) (lf 3260709)) (node (node (lf 30238650343447) (lf 9372063014101892137072) (lf 30238650343447) (lf 30238650343447)) (node (lf 58829979623499) (lf 8560235084195285319694) (lf 58829979623499) (lf 58829979623499)) (lf 7449960523) (lf 3408241)) (node (node (lf 8191210140627843104910) (lf 909815645750247450) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7583965257) (lf 8781388854094412939290) (lf 7583965257) (lf 7583965257)) (lf 16980549845) (lf 1116979577059827742)) (node (node (lf 61026049777679) (lf 1157560360137310318) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076770979996205891734) (lf 115462009143366) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1056895) (lf 9371873810140984098832))) (node (node (node (lf 112711552966797) (lf 8855392014166615818286) (lf 112711552966797) (lf 112711552966797)) (node (lf 2105535) (lf 127552744914956) (lf 2105535) (lf 2105535)) (lf 729169) (lf 3424567)) (node (node (lf 84628054252200188107210760) (lf 141296639574028) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8634058124478226456770) (lf 945847186716147732) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1135039063198040268) (lf 3375481)) (node (node (lf 160531650748450) (lf 11141128230) (lf 160531650748450) (lf 160531650748450)) (node (lf 185823237144659) (lf 9224281848650087874586) (lf 185823237144659) (lf 185823237144659)) (lf 2039929) (lf 117653515976739)) (node (node (lf 1071961176664227982) (lf 82472499068936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564270233) (lf 130857453863016) (lf 14564270233) (lf 14564270233)) (lf 3293443) (lf 1143997876691976216))))) (node (node (node (node (node (lf 1597573) (lf 9371864807339775852568) (lf 1597573) (lf 1597573)) (node (lf 3288702993) (lf 84671522357256) (lf 3288702993) (lf 3288702993)) (node (lf 67626072694859) (lf 135255903092846) (lf 67626072694859) (lf 67626072694859)) (lf 3449251)) (node (node (lf 7527046286980976582788) (lf 9371927869829187059758) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 2105521) (lf 8560181039900245147660) (lf 2105521) (lf 2105521)) (lf 2105567) (lf 3227973)) (node (node (lf 828750302635278472) (lf 1157552656979132428) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1679437) (lf 14093533204) (lf 1679437) (lf 1679437)) (lf 1135039062795190444) (lf 3219847)) (node (node (lf 1368103) (lf 13288874054) (lf 1368103) (lf 1368103)) (node (lf 117661972979906) (lf 7305658340891777351716) (lf 117661972979906) (lf 117661972979906)) (lf 136905775554793) (lf 139651063988278))) (node (node (node (lf 110510650499205) (lf 756691602441043998) (lf 110510650499205) (lf 110510650499205)) (node (lf 2007225) (lf 134149546344456) (lf 2007225) (lf 2007225)) (lf 120410684874907) (lf 3408145)) (node (node (lf 783713206245908618) (lf 1144052852273938486) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 963883583378350274) (lf 6051225688587089690638) (lf 963883583378350274) (lf 963883583378350274)) (lf 1925315) (lf 3277139)) (node (node (lf 120407194820747) (lf 88521021014036) (lf 120407194820747) (lf 120407194820747)) (node (lf 61028197523471) (lf 8560036930209727168534) (lf 61028197523471) (lf 61028197523471)) (lf 140203773485263) (lf 1135014318145765392)) (node (node (lf 89464347790445215167578120) (lf 17248993398) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 134155184283858) (lf 7748542328248197529636) (lf 134155184283858) (lf 134155184283858)) (lf 1702429936633856090) (lf 1117009263874179107))) (node (node (node (lf 1812062219) (lf 9150368779262130241576) (lf 1812062219) (lf 1812062219)) (node (lf 12416524441) (lf 945832893064839180) (lf 12416524441) (lf 12416524441)) (lf 14832853197) (lf 3277083)) (node (node (lf 114908697059465) (lf 9372081008709192351820) (lf 114908697059465) (lf 114908697059465)) (node (lf 128107132035209) (lf 127552879132686) (lf 128107132035209) (lf 128107132035209)) (lf 1621361843598065704) (lf 3342691)) (node (node (lf 86441664369572614550798350) (lf 1157540563022135318) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 131406606491791) (lf 9002920917566147346454) (lf 131406606491791) (lf 131406606491791)) (lf 16175145169) (lf 1080947480969109528)) (node (node (lf 8560118009301034123400) (lf 1107996569813041226) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609976631495) (lf 137450094542886) (lf 122609976631495) (lf 122609976631495)) (lf 115457138711704186634747998) (lf 7527055287578597376016))) (node (node (node (lf 9887652997286160605194) (lf 1116988373153005614) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1564847) (lf 90169349013516) (lf 1564847) (lf 1564847)) (lf 14967070927) (lf 3227943)) (node (node (lf 1252047979033067543) (lf 725157614459142152) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 58829979607051) (lf 747680004065902612) (lf 58829979607051) (lf 58829979607051)) (lf 1925323) (lf 3178869)) (node (node (lf 270361) (lf 1098966830100152346) (lf 270361) (lf 270361)) (node (lf 16174948559) (lf 8560036932408750424090) (lf 16174948559) (lf 16174948559)) (lf 69827109511223) (lf 963877533915988008)) (node (node (lf 131403519221927) (lf 7748263089678137262088) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120901719) (lf 115462277578826) (lf 8120901719) (lf 8120901719)) (lf 2105597) (lf 7895909108658213191704)))) (node (node (node (node (lf 11074084997) (lf 7379409283991684235292) (lf 11074084997) (lf 11074084997)) (node (lf 7583703057) (lf 7305649318299359805448) (lf 7583703057) (lf 7583703057)) (node (lf 104576584825608357357895706) (lf 137455463252086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178761)) (node (node (lf 25840603766799) (lf 954873077803057206) (lf 25840603766799) (lf 25840603766799)) (node (lf 1663171) (lf 8781695091172493295628) (lf 1663171) (lf 1663171)) (lf 2105565) (lf 3162439)) (node (node (lf 972878685320454280) (lf 1157509776159227918) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14027432139) (lf 16509747220) (lf 14027432139) (lf 14027432139)) (lf 62129856929839) (lf 3416479)) (node (node (lf 1324087980348203042) (lf 17248632906) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7852433491) (lf 9224119724561060380708) (lf 7852433491) (lf 7852433491)) (lf 136905775325369) (lf 981894683016511560))) (node (node (node (lf 92919001391241) (lf 7600842271570151194654) (lf 92919001391241) (lf 92919001391241)) (node (lf 65424633159703) (lf 9002920909869565952008) (lf 65424633159703) (lf 65424633159703)) (lf 8191345281055680184474) (lf 3195157)) (node (node (lf 927837191354310794) (lf 9371873840927309676616) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1646665) (lf 7453223274187839537166) (lf 1646665) (lf 1646665)) (lf 15638241445) (lf 3359063)) (node (node (lf 85837127663781805736280084) (lf 2105364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 131405666967751) (lf 111060741341206) (lf 131405666967751) (lf 131405666967751)) (lf 1080995317913600174) (lf 756688302966595608)) (node (node (lf 128104447402149) (lf 1157536168196784198) (lf 128104447402149) (lf 128104447402149)) (node (lf 52232641470535) (lf 9002956954059747770404) (lf 52232641470535) (lf 52232641470535)) (lf 17114816731) (lf 1144031961552699427))) (node (node (node (lf 10403029131) (lf 7600959370658021179432) (lf 10403029131) (lf 10403029131)) (node (lf 2056383) (lf 6124994649384040972300) (lf 2056383) (lf 2056383)) (lf 16980353237) (lf 3473693)) (node (node (lf 7674638256168252833928) (lf 9372026966613175435342) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1044949476249747592) (lf 137448483930126) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1117024664621449416) (lf 3391851)) (node (node (lf 105014032031887) (lf 1157560354231730198) (lf 105014032031887) (lf 105014032031887)) (node (lf 8781650092566125297806) (lf 9224470997635414523926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727597867093) (lf 85765531131932)) (node (node (lf 11068316686594672459788) (lf 1157552661676752978) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 118211661586583) (lf 9076689888258703278118) (lf 118211661586583) (lf 118211661586583)) (lf 140204578693311) (lf 7822320286348798918672))) (node (node (node (lf 112709673787531) (lf 9150485876150976970798) (lf 112709673787531) (lf 112709673787531)) (node (lf 17114325167) (lf 7748380185467472363532) (lf 17114325167) (lf 17114325167)) (lf 17114587351) (lf 3375401)) (node (node (lf 117658348617879) (lf 738678858701897736) (lf 117658348617879) (lf 117658348617879)) (node (lf 12175328519691929477130) (lf 10334978068) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 16175161517) (lf 3342709)) (node (node (lf 1319065) (lf 11007172644) (lf 1319065) (lf 1319065)) (node (lf 14027432081) (lf 127553684439066) (lf 14027432081) (lf 14027432081)) (lf 1684412239320891446) (lf 927848737299611694)) (node (node (lf 131403384938639) (lf 6051171642093026263048) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384969) (lf 135253487173706) (lf 14564384969) (lf 14564384969)) (lf 3187075) (lf 7379454317788934766616)))) (node (node (node (node (lf 22541666230281) (lf 7822176177757792567324) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686383) (lf 7305658325498614562824) (lf 16174686383) (lf 16174686383)) (node (lf 138003542139083) (lf 9076870052035007725642) (lf 138003542139083) (lf 138003542139083)) (lf 3178765)) (node (node (lf 9961448981879765196810) (lf 963883575726948406) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 21743960136) (lf 747675606019375118) (lf 21743960136) (lf 21743960136)) (lf 1777825) (lf 3342663)) (node (node (lf 1270031589472165898) (lf 10805690382) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 13758980237) (lf 84672461881366) (lf 13758980237) (lf 13758980237)) (lf 69826438324303) (lf 3383707)) (node (node (lf 1384489) (lf 15570575464) (lf 1384489) (lf 1384489)) (node (lf 7852433429) (lf 127554355527716) (lf 7852433429) (lf 7852433429)) (lf 9445854497302006923448) (lf 963882483530252364))) (node (node (node (lf 900803498022609028) (lf 7896107270340352737310) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1515577) (lf 6051171644292049518604) (lf 1515577) (lf 1515577)) (lf 9224371956382669815962) (lf 3326229)) (node (node (lf 82208726765350394861289480) (lf 9371900862525073948744) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4899528713) (lf 9076536752677232869390) (lf 4899528713) (lf 4899528713)) (lf 1908841) (lf 3408225)) (node (node (lf 120957017759898) (lf 141302814277652) (lf 120957017759898) (lf 120957017759898)) (node (lf 131405532717255) (lf 134150485868566) (lf 131405532717255) (lf 131405532717255)) (lf 13577380161132323209264) (lf 900803493189935128)) (node (node (lf 101716168319113) (lf 1157555959406379078) (lf 101716168319113) (lf 101716168319113)) (node (lf 65426780905495) (lf 9224443983734231646244) (lf 65426780905495) (lf 65426780905495)) (lf 14020102025499227619420) (lf 7379382255796850196496))) (node (node (node (lf 13624369291) (lf 9150512894450206359592) (lf 13624369291) (lf 13624369291)) (node (lf 4094009373) (lf 8559964867118130970636) (lf 4094009373) (lf 4094009373)) (lf 6376087639) (lf 3490079)) (node (node (lf 151738241974293) (lf 9372062998708729348180) (lf 151738241974293) (lf 151738241974293)) (node (lf 50033081294923) (lf 9002920913168100835342) (lf 50033081294923) (lf 50033081294923)) (lf 1117024664621220008) (lf 3285391)) (node (node (lf 7010483411371519295630) (lf 17248239642) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5436448841) (lf 7453223280784909303834) (lf 5436448841) (lf 5436448841)) (lf 136905641205973) (lf 900827138461597726)) (node (node (lf 11611185293) (lf 1157559260223012968) (lf 11611185293) (lf 11611185293)) (node (lf 9076798002144061571270) (lf 9076743931454231822374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099197104318) (lf 9298059812248247402512))) (node (node (node (lf 95118293082253) (lf 7822347324439237607470) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564857) (lf 108861046964236) (lf 1564857) (lf 1564857)) (lf 17114587295) (lf 3359023)) (node (node (lf 13745439023113) (lf 945844441561317384) (lf 13745439023113) (lf 13745439023113)) (node (lf 113813212455051) (lf 1098968476816801812) (lf 113813212455051) (lf 113813212455051)) (lf 16174915757) (lf 3277175)) (node (node (lf 1351717) (lf 1071946882073083940) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 137449289236506) (lf 1728595) (lf 1728595)) (lf 17047683319) (lf 1116988373152940067)) (node (node (lf 1071953480082833550) (lf 9126969352) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711885013) (lf 134154512400466) (lf 16711885013) (lf 16711885013)) (lf 3252619) (lf 7600842268271616311320)))) (node (node (node (node (lf 1188989886728896521) (lf 963856087936057372) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879653521) (lf 111059801817096) (lf 11879653521) (lf 11879653521)) (lf 122610245066907) (lf 3162383)) (node (node (lf 113810124972175) (lf 1144030862041055286) (lf 113810124972175) (lf 113810124972175)) (node (lf 179225630408775) (lf 6051207674188580175886) (lf 179225630408775) (lf 179225630408775)) (lf 876579) (lf 3293515)) (node (node (lf 1270064574955216906) (lf 945844441963970574) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1695823) (lf 91269531746326) (lf 1695823) (lf 1695823)) (lf 13503521126143666798638) (lf 684626310546522128)) (node (node (lf 57727112241161) (lf 17248927854) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269854716114) (lf 137449960325156) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827377979483) (lf 1117005965339246627))) (node (node (node (lf 1138699) (lf 7379481348182792060968) (lf 1138699) (lf 1138699)) (node (lf 8120639513) (lf 8559928838321111941132) (lf 8120639513) (lf 8120639513)) (lf 8389369941) (lf 3408153)) (node (node (lf 79724190736521) (lf 9371873843126332932172) (lf 79724190736521) (lf 79724190736521)) (node (lf 114912455614601) (lf 9002758783581515202574) (lf 114912455614601) (lf 114912455614601)) (lf 66527500509225) (lf 3195235)) (node (node (lf 17044242358287) (lf 10805755926) (lf 17044242358287) (lf 17044242358287)) (node (lf 131405532717199) (lf 7748524306153106620438) (lf 131405532717199) (lf 131405532717199)) (lf 16175194345) (lf 954870333587488792)) (node (node (lf 6789194545579406164104) (lf 1157552661139882058) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119311441748119) (lf 127554489745446) (lf 119311441748119) (lf 119311441748119)) (lf 16980549853) (lf 6346391609265000529936))) (node (node (node (lf 24740957921293) (lf 9372062974519473537064) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228309039) (lf 9224047653772882788364) (lf 4228309039) (lf 4228309039)) (lf 8523604055) (lf 3309861)) (node (node (lf 47830836387863) (lf 9372081028500401651824) (lf 47830836387863) (lf 47830836387863)) (node (lf 50032947060747) (lf 9002956941965119864846) (lf 50032947060747) (lf 50032947060747)) (lf 8255266891) (lf 3441009)) (node (node (lf 8191210140627843072142) (lf 1157536165243994138) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436416017) (lf 9002749782979330211866) (lf 5436416017) (lf 5436416017)) (lf 16443547861) (lf 1144001175226703902)) (node (node (lf 11142112670088899641358) (lf 1126030759531855982) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 9076798002144061472918) (lf 127556637229126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056893) (lf 9372026932528314974224))) (node (node (node (lf 6346382602072256233604) (lf 9150539919346505515054) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515697) (lf 130851279847436) (lf 1515697) (lf 1515697)) (lf 106390194915959185433296928) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 9395511308) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8043708269824413548682) (lf 1044926379994693652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1135039063198040236) (lf 3408249)) (node (node (lf 11611218085) (lf 17248337958) (lf 11611218085) (lf 11611218085)) (node (lf 185823505580115) (lf 8560235090792355086362) (lf 185823505580115) (lf 185823505580115)) (lf 66528440393833) (lf 117660831105078)) (node (node (lf 1450033) (lf 7305586267904576503816) (lf 1450033) (lf 1450033)) (node (lf 16711884953) (lf 134155988795496) (lf 16711884953) (lf 16711884953)) (lf 3318163) (lf 7527172385566955733016))))))
set_option maxRecDepth 524288 in
private def p25201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8362f385eb0a0617a42f288c5118e230c2ed823d041a12ec36f80771046110c12d868b0b7611f4389853d0dc3182437046df8bd2179446285eb118612ec106823d0bb6125414482830fb60d8429e86df0c0e1c042c283eb021e201a44ac5e7050617ac28181d70a0f153411645038a0e128c2814893850e0762434c5e90bca15da430c1d709fd213625584ce9043003400547fd8bd617a425684ce8f0f0f3c07846dd80ae002a33ac2a1052e073e621868e805b17942f488a50bce229c24a848f005a073c25584b10cea275a345c25b088616142dd86ff0e1e1c3233ac54f0752227a23dc65f06b31acc34541cf839e17943c384a8805b073c2f2878706aa17942f588a30bd2229425c88930976213425b81cf0f0e0a0c01684b3045900b62f585e7050e0a0c27f84fd02fe0724016800b00e232521aac4b10951073e2f285e9114a17ac4518287050609f427181cf06b20d5425b84bb109a07240e08195186e07e21aac359039e128c2f485e709ca33142b084e709c617ac24a848f08f6134426783a100b215342f2878704fa09540278355005a002a1aac1110bca17a445285e7114e176c24c849505120a0c08782cd0ffa059c11f83eb0b0a1bfc38086050c0e192c38686df06aa048c41086738886096c09843558bca17ac45185e7114e1e1c2ed88a1071610f415285bb113609cc1aa853c88f70a0c2f28499092a0a2414389d510d230dc08781c905a623e466387fc86b3128c2f381cf09ce17ac24c848f050e076418e8506839f17942f488a50bce229c0e7854d0a9e316c44f420989ce128c2f585e90bce1264268817f1952141a0e7c35902ee139c25185e50bd6228c2f388a70bb6126424a805903ae2184664820904b2073c33986750c0a182436e87130b7611ec29c853d10d212dc61b82d286b3139c25185e50bd222942f588a30bce229c2ed8499091e0a2409d88210886096c2dd870d0c0a1b744d185611952141c44a817f06b2213410684bb0a7933262f285e9114a17ac4518893099e12e44cc4cc79126006c4264cc5850608b2661c2950d0712843418cc18e0a1af2434c5e50bd6228c24c8487050e09f428481f9069e21a428a889a997f012417646a78bd6179c27184fc8bf3000c35386d70bf132f624c8495001a0b4a2f6c0030042183c2f64cbb8cc6183e382860e98ef179c2f285b3085217ea336c66d18ee0a8265cc3cf055932de029800a996b1794239849c824b09a4092815c996717841f3845708fd0ab614682ac99630dac1664caf84fa121c0ae4cad82da04da655c29107b132a6226831c994f06540df4ca5851a002a651c04f00fd3286303870080fb05b422a807d0271327e241834a993b19d4371871299370bcc2174bb1976210245d646458dea191264cc4e50a09325e2728500992b08640bf81d8991305bc64484950515324e25584a899230864145410782de041a647c3f506d60b4a646c4e50951322e4bd897f051524be496892f051504360b783fd021932260b7810c82af05ac13481568d271a4c643c6f50c4532162e4857a990713a425442a7851a0a9a640c6f50e1131fe00482ac8d5f1c5c3574c6f8cca062a35fc6bf094118ee36b863a983b077448c45fb830e17ac2f385e5091e121c143827d0bf613a42d9852b0a5a0c7c0ed81f3068a0cfc2178291095205d44c484b30956266460e82b518dd31b6636829e8d2b1acc34a4c7d98aa198a63dc5e9092a123c2a683a9072e22d263cc5f50c89180e301866c98ef180c34b45f38be61a4415146218e0e188263ac499090e10941a58c73879e03ca638c1750bd617a426784d1055e065c637c29f031631b634a86b30cd531ae2fc800298d317ac2f2852a98cf0a8c61fc38110b71a4438386a48d3b1bd434e45fb8bce179461f85fb0b65216614c85ef8d0617bc361c5ed000517ee42d8c670bf6267a330c6030cc117ee4ca848f092a12c41cf84b3030e09f414381f50806179414184ab0382268c60e838f0bf6216428c88428bf705d425086c30bf61a9c1bf838f1345319e247848710b610bc1478c3f0951319662186a29873000c61c817c823b010c096811d01b2190c316c7050c59318e021812d0239063e0ba818e8d531acc3544c6189420dfc3618c5f8dae1a9a332c4a10cca1c1c35f418f83ba063a42dcc3f084a216a62ec19d0319316e24a848f0751316609680d898af1b0c2504c558e0a196230bc7050c2d314e611869c8beb1bd42fa4c51817e01340554c4f89ba263a4dfc4bb137d31362b5888c989715a44684c47988e0bc242dc2910952216c4cf469f8d661a7a42dc18704fa0a1c0fa8499092a121c14184b1096612ac0e0885b18820d24165898f183a26644c48321056a213a42dcc1d05060a1c0c381c1134e216c4d1857f1331216e2f585e90bca217c42d8513108d17de177869d0bee31262fa8002988f30a434e4c4598561a6a621c7050d0531062f485e5079a15d2617cc2f0cc930fe276898f187e255a2ffc4a10d8a17f62ff85fd000530fe02584d9187b05d425086c50bfe17f40ba8002987705ec0018c398cb21c142f64c37801a129c61ac04d001530ce1518c318d2230be2f985f18be2000a616c6bf18571c1c3484c298bee1b0636084a0984f129c612c3cf0715308e37a86c098431c1c3324c1f82ea25fa60ec999033a25c260dc175031d) (q (ReplayFast.packedGroup 6 0x1b42f585e50bce12542478289050e0a0c08580b51012034446a84e70752157c11481d909fd02d601480db00da17ac2f2849505120a0c08588fd016a202207dc02901b617ac2f28487051209f40ad883d01f604dc40440b58bca17a42f588dd047e0fac2f388df04b6110c0b2806d0bb612641448287025e192c302863f0d6e03fc23f8015016a225207dc02901b62292050c10b101101be1c183a0805317ac2f285e711be17a446e825b0052181438684430bb616ec2a788d50a9a316a019cc5b11a900ae2f285eb0e1a179c46f825b088617a446e85db0a9e16ea014c5e50bd6059403685e911ba176c24c8495091e0a24143863f0dfe00a440483eb047e03f407d801501a2033c46a87df003222e416983a90a9a12dc2c24029892a0a24141810b0dfe01b42f285e90bd623742ed849905120a1c0a188d907ce00a43ef80cf028200bc42e823d00de160a014c5e50bd217ac46e814311b2082c015823d00522172015c5e50bd6050c46c868102ca179c2f285eb11be096c2ed86ff0bd223741f3820b04ea1adc24a82890506043c019800f005608b42a68584806717942f587b3001617942f485eb11ba0f9c2f388df0886059403685db006620f4230814508fd00ce2f585e5090e0a24016825f11160284092402985120a0c24a810f002a17942f485eb11ba0f9c35b86270bce237c22181650f66176c019802911720d7c23f8cb30176118446d8089107a32bc093800a828717942f586810bce237c12d81650bd223742ed80eb107a00b411d826104ea17942f5865502ca01b42f488dd0932125414482870506043c1d1820b0fbe00bc065814109ae022449b8907025a050a105c06d0bd61794105820710ba325443143a38bd6179401880330fbe082c42e414586b6228c03b4141805e00c4314406f8bca17ac2f488dd0ad200b2015c02b005218a2036c5e50bd601bc41e83a3101201b409bc0dd005901b62f285eb091e0a2403687b30282002c0278137104a01442a6806f107a01640a2414180da17942f587b30a0e002c2f285eb00de20f42478289009a013c0288923026e25a409f882502822532283c5e50bd6179c46f85e911ba1254247854f07522352036c5e50bd217ac46e83a310120044662854d047e0fac2ed8287001a0a0c28381c9096e161437e860d0cf601bc41e806d030e00b406e8261046101be03785e50bd61ecc0058011050608b4114854d0bca17a42f588dd0746202411f83eb0bce176c24a848f090e0a24143828304fa003428381c9096e12b42c2856110461bfc1d086050c9617ec3c3815a8bf717942f583a31012059c02c85e711be044409086731049141e00683a30bd617a44298cbd095a1342037c289009a226a036c5eb0bca1ecc2fd800b0bd6179c2f28289050e09f4026804f0a0e07cc657888b107a023c3ef806f00da140a2fdc5eb074617a41438283002200340df8853197a1344256822c8a0f09f4026804f122617ec12a43a3914e229406d80590bd617943d982890016013402780510a0e32bc412883d0746051601685e70bca17ac46f825b088605942ed848f090e098446081310c921944306860b0ca61c540a285b908b6166c21988da918309842f285e90bd6237411d85e711be096c22185db091e121c08a88db0866166c2fd85b904621c2c45fc7170cf505062f385e50bd6237c12d8443051232bc41e80db0bd223742ed848f090e25a449181150282236c219859b0bf616e4385860d005a19ec11d8230874717942f58289195e179c46f85e911ba1254247854d0a9e23541d180f30bca17ac1448caf107a12642438383079e236c1a58115119e243c4af832312b5229e24a8289050600340874507891e0a2428348a585120a0c24a810a914717ac2f28499091e0a24143831d05f2015402b82f711b6032c09c8caf119e1f7c412883d0122045448746418d761902450c989056a2662449c055001521d62f585e503de14b2314c5eb0bca18a425c88928c5317ac2f28875117118263048628913f1c5c32946f38e0e1bca44dc04f195d225606787de912712fc42e487589762142429c5eb0bd2135c2f288dd1012217445c84bf003623e2411c5eb0bd2126424a82cd099d1f6e14c847b02f51c062f585e90362134236fcc2d09411a2e027800a8a0f013c09b447d8bd217ac268420d895e17ac2f481af09a1082635e84a08307128462982ec80ef17a42f288c50bd6230c2f3850300ee060c2588c9509a2214c25d8998830701dc2f385eb0a060a1c10681d90bca17a446285e7118e153c46080770bd6140c461817f0306214c27e84bb04122662106c0770bce17ac28185e50bd2231446180bd02fe060c42984bb09a2275a05ec5e70bd6224c281407780b2179c2f5850303ae083400a85070bca230c2ed8499090e0a1c13e868b096213f435384e509ce11f441180770fb605a41078361017a30dc31581f9069e182c43a88bf0dca145429c468b8bce17ac28181d71989141e14185068a7b192c387863e841b22542f385eb0a06075c2f28287050614f40e4820d10a514f62f385eb0a0601642f288c30bb61264243828704fa12dc25584fd0d4e1394273847d104601dc3ed8169041e0d8429e86e50c1618ac05c808903f20d3c43a8093117d11f62f285e7118e176c13e81650886096c2dd87150c161944098811104a9) (ReplayFast.packedGroup 6 0x173429541e783ce1c5e0d4819080d702cc0354715864630ca388c2b705411bd637a82a88e1f0e4457b470d832e05e2384c31f05591c1e354865e8d7b076c35e47058166312430c806a8e070e3c1be46d7851a1b5a37ac31f05d91bae354837c8dcf0df4371cc6505311b5e008868a8da3170c2b646cf88120e02363c32305451ace29c86e108fd09ce0b282728c471424311467f80ae1b1a2eec241192116162f085848263059409845c78bba171a05bc169016d05e60b9817882f705cc0bd40b982d202e229bc5e30a6d03f60b380fc8b77177c2dd45b78bbe16da29cc5e30a71000e33f80028c6f19fc31b461d8cfe187230ac67f0c2918f6359863c8c6b1acc31a461b8d66186a309c6b30c25138637184e08cfb1c0c33e46b78e1e1ada358c70f0d611b2636b86ea8c8f1b5c32346338dae18ca30cc6f50c311b1638386c88c231c1c30846b98e0a1b9a270c6d109c11ade36784e089431b14250447f8d7211fa35ac6b708fd180635a847e80071804001414782c6051a05dc169017506360ba818c831705d40c5414982c6052222cc5e508b109d62f3827486bf05c41af420b82de082a0a2c00f028904960b48124819f05c406740cd82e20332065c171019504d60b68134827305b409c4301851e0c020afc16b02bd056e0b5815a8a9717ac2a5438785220e1a1c2c29107090aae14682aa85530a34154438985220e221c5c29107150bf614782fc860b0a3c182410f82de043a084c16f0211042e0b7810a85ff0a3c17f4303851e0c0a2ccc5e90b3117662f285d88b2f17a42cb45958bd216522c9c5e90b2505660b5815882bb05ac0ae45d78bca175a2eac5e50ba9174e2f285d28b83179c2e046bd8a6a0c7c29746558942195435e4701829602a237fc34505591bf602680bf01051b560ba8c5c8bb7014c2ed43538942308c36a434d83ba2ee20fec353090a0d320fbc1f704f207f2369c1dd064e116a325c701104517d626d85f487cf192c28d83e68cef1c5c33b45179856196a286c5170a1a00a2325c6d30bd2179432546238c460c8448e462b89b61714315466d8cda276237bc00d0d1519660b986588dcb20ec04787dc88b7011c22d46d38bd217943698c4b00591b4e2b2856b1131181663b897e85130a2424c8287019a003406544bd8afe15ba25dc5eb0c0a12f425f84bb115512f62f585e9119a12f445646c7884e0c1235dc5e70bca10942d946ad8dae1bda0bec17302f91a463e680911065192e32588ca8d031a044ee44b98bd212e2302c5eb0bd2181233dc6ad134d189e4da89d90762273a311c6910cf626da25cc6230c4e211c25c883e8d5b26541d889888d230c9419389ae8d0326dc1d889d08cf70c8c4e146798e0e1a4414f465982fa128466086588ce705cc3ed466d8b8a00b42fd8983045e252a283c5eb0bca141a32bc6f50da91956382865902f118fe61086848c57169c61487088c17229c1448499050e182a311c5eb0bd2188a314c6290c7e26e2314c62b0c51194e32b86bb0cf1194646888790a262332325c8970ace232231fc9b3076a2512315c3b1076e251a314c9d30766253a2fdc5e90bca00a431485fb097a22f2313c4bb097a21ba311c889108a12fc436460d829603ca305c023019d181e332818c8c0b215442b84b9109d17ee2f485e50c52217a2fac5c50a410f9e2f485e507ce17d42b3856510c917d62f285e907ce00b42b488848bb7052c05745b98e0e1b4a2c1c6c70941146e28d85150051153e3e387d9012a1f0a29ec17518dd14ee2508c2d053d141e43588af0a2622aa22dc13f0136000c2fa862288b311a42ec43e988de0f5a1f3c867189a220a168c26901d90b3e167849305a109ce0a386530e2e189432480b904e604c21d1c36b088e12721ccc5e30a750d7e1b980ca84eb157422785c0827705b409d423d87de11b41b2849c8477000c63c811684170fcc0854145818a06cc01c41438cda06320a0c1d9063a140a09bc5eb0bd212ac268412f8932125416541278dca1aec3154125841e0d8405c40ff892a126416640fb895a12a2015c02b0bd6179c2818499091e0c74273806c817b0a3405ac4e506a902861468c2480db17ac2f38033896213fa015c28704520762014c5eb0bca123c144806d005204ec412402980da17942f5849905120a1c141827d0052036c01980cf19121f7c404802b00ee018447280f711f900ae24c806d0056123c18e4033805601b424c848f00660c7403b403380da0c1c0198229017900ce2f285eb002a00cc015802901b6179c2f285eb11be096c22185e911ba176c24a848f090e0a24141827d0a9e0fa405a811102b620f408a88db086610bc2cd83770b721c4430386ad0732034405040b58bca17a42f588dd0bce237c01480db04b6110c24a8289050603fa015c02901b6179c2f285eb11be096c22185e911ba1254144828301f604440158015016a235407fc0a107d2059411f80d101fe14f4097402b8bd6179401580b511a900ae2f285e90bd62374143827d050600a406d8c89101208fc1f58499051201b406787df0bce237c0b285db092a153c068802b0c0a18fc37f80ff0b0a006425b82d3117102d62f285eb01f602d446d8427092a123c1d040b58052036c2f285eb0bd21254243828904fa02d422c845b08ae233c41e88d902be0ce42bb83de816b03ec088802901b6))) (q (ReplayFast.packedGroup 6 0x9c60d828703b221b418f89891142141a03bc57f0ad9009e2fd84ab00da00a42738519051e126424a8487050e09f40fc805506720aa41568301060a0abc16983ab060e100c14a868918be01dc4ca8cb90cfe056c0058027015117ee2f585e709ce13fc27e8317050e076428dc4e7051e01ca28cc5eb0bca0cdc29544b98d2a0a7a1f3c173198501b64d184e70bce17ac25884fd062e01b4147828700e6076207fc307052900a61f380290962268a014c02910d2269a014c9dd133e15341f384ab0052139c2f485e70bca125424780ff09b626b44cc85b3084a15fc1cf8995071e235c28c887e81ff00a407f84b90a3615fc3288339032a240a28dc3e70956266225cc3e7095626642b185e90bca15fc328888d0cf2179c25c802909ce17ac2f285b305e6140c0e58658897303fc146802909ce11f6039897087cf00a427380ff05af0a342544289871e1baa09bc1dd031501de1c7837a805b1a0c14b402981fe0a344ee8499092a123c2438287050621c403b802909ca065414482d7037e04dc16984a909620e7c016834f120612e44408876805b01dc07f85e50bce00a427285b3091e121c144842f02520504027828d014e00b434542d78bca179c01484e50b66123c2438289085e01dc0a080ff051a1bda144c195005213943024029805226b203bc02901fe0a3425988c280e712cc254402993ba267c4348623005100b624c828700e500a62cd80ff13ba1264143827d04aa00a4016890700ee01ce0398141001e033a039c5eb0bce01ca03bc59b04fa095407f89dd005200b40298c41014e02ac0a5812907160e2415280ff092a123c0ca83a9096208a43fe8a0b0bf619b2016cc410b3609f412a8499090e0d3c65c815f032a00b4144807712262494117890a85130a3424c828701960a2434540778bca01dc348887a80ef179428d86e48053123c2cd8487085a09f412a802901fe0a344ee85e90bca126424a81950aee0f9c1ed860b069e240c43c82a9110e21ec23e831d184a01dc09b884905ae26fa305c14b00a632dc076860b014d0f9e2cd827d04aa17a42f2857701fe065414689dd0bd6179c24c848f07ce0aac23e805300160c740a081810a0511f614682870506013c0058cbd0022003425581bf08f90f9e247859b090e10b42f28499069e240c1f388871392101c4e9407380e601d42814c258bd6179c24c848f063a325428148c3895213944d648899186131a328c8890bd617a42f2865090f322242f48499090e0d3c4818878983b101c1c049d78d5a315a440c9cf071e275a43ec38f132921de2f585e5110221f4288887680d70104035470580821c12505c1950bd617a414382830382329c16284ce92070a1c141827d183a322a33cc9ad0c4717144d344bb8cb630840c640ff93ba267c25d84ab0bd617a426782af185a03fc106898906421374283453b8cf21a6a283c97102e614ea07fc4bb095617ac2f484cf01fe30b41578c1f184a262414f89030d2e011400140ff8bd217ac25d84ab09a2133c283849913ba121c1a480ff037631445058c1d0c462622505ca0b097612ac3254c2d8a0e263a614c6150d2d188e2f485eb09a20a1c141818718e206fc6288622984b0c844c448898a3617ac2f485e51112144444644bb90e2125424c82cb13ba121c28383490975276625984fc937726ec15a89da90e327744cf41418bd6179c24c848f050e0502436c4e700a20c5c18045079836276424a8499059627744cf84bb9142141a25cc4b90a3612ea283c5eb0bca141c28d886d0a2221c2611c4a106b2228414a4c1b89ce17ac2f485e70932125414384ab099e13fc27e84d1059a0c5c0dd81d896030ad44334af7839e0a7a4ecc9d9063e22844c48867853e219c3474a0b850e0a0c13e8c8a94130ad466149dd8bd61794271852c93b317ac2f3830709ce13f425984b119892756271852a8273114409c49c3888a10ca4dbc26d02b926be2148388898715fc2614983855e134a4bfc0af015225a610a80ce92bf076c0ca495b86420bb24a5c3b1054525264a589490515187630e86a0929f0e342018388929b08bc0c64947875625161c68386926f0eac491c38d07092476214838a921f0a443454907852232da47ec15b015d23e6108828a91cb15fc26348df871e155246ec38f1601236e1fc810a8cd31ab433448d9856e282a46ac3b1054123461b382a8919f06bc0c848cd8d3a0bba465c241038d23260088c34918f12bc0dd82c509a523161be88c3855e0eac15548c187560a8a45cc69f0df11bd61e78cb905560d94155838b0582222a043cc490bde1a7437a4085810e001404248af87120e1c1dd888a915b19840bc48ab801a00ea453c2bd0551229614a88a388f605e244dc2b5052922661178897833e063237ac2af0de9225620183ab0715222e209841d0939221611786d49107315442a486f8d561c0a435c0c100fd219e621829490cb0abc15445ef8bde0a52431c6950541217e095816d0266127242ec39306f9215e30e868c90ab066c0bc46df8dbe214e19082a2909f08bc60d4847988a0bc2422c6df054120fe26984cf049220f61f885949077100c1c04833856a0a82412c0bf0071208e15c82a090130aec50447df8afe154a375c6eb09411f7615087db90b60df23ecc0f70f9b039c31d8c6a8f8f014c3d9c14b014d0946128828a8f0f) (q (ReplayFast.packedGroup 6 0x2554029804f122e02cc480487f825a04fc480804d122d21f609f812d0e991cee0ba897a8e3b04fc395471b85020a1413d816f02e605d4645892f12de06b4479871d1202004443c800b127e03dc38d471d82da05ac38e812b00b20a140ba827b0502322c0b9896f035a23cc4978171093612440b78879127e03dc38f87290166018448b873b01520bcc18e41ad82e205bc0d6471d82e625bc140827b050a24bc0b6816f12aa04b443c87290e3a24fc07b800b001e23ca0d6c00f035921ee09688e890f305ac0b780ec835b06b401a487790e20a6243ac307053121c6632837e90d30ecc63348658336062c441866290c313fc28084530b81217e34a86ca909b0fb4424c46d093920562e48574901b30ac30882a100420eac07a80f08ffb109418147e784d211ac094815a8fc7137c20682f08f27308461582a10ad2063238cc04d017e003465680808e03015427683028dfb0fc42cb46f587a20e1a372c3ff0496043a288c19f098e14440c646bb87fe042a353c3ff0b311a4625284d08d1714fc341826f0a551a0e29f852e8d03111c22683888cfb14fc280467b89ca324a013c02711f119e601386f48cdb009c42f4665804e22ba32ac0271115094601382508747009c1d1423d804e08f22eec0270bb91276013849c8517009c14546518ad61482325c3070c530c7c1804627808217f2311c2990c170d6437646078aaa0dfc35486ec8c0b1c1c1bf45fb852e17ae23d817a8bd306b40c945e786720c122c0c5810531179640a80dd0fcd171e40680df0fc510a6214812a8b3f02fc01b459d82e617fa2c0c1730d0515b60ba86068a77067c0c5414382ea0edc11781428a0f014c3804499801a1bf224ac1b103e9123e204837e890f012c178435386a617d222fc2af052d0f9e1c782968053275c014439f91460a5a143c055015d073664e81cc850705d4332818e84fb015c213830284c70c8c29d8cbe841b0e3414b40a3851a320a014c5c50ad9009e013898f005226b426f820d04fa028c1a289190092138c18f828d0bd6179c039897102e6160c0c18661060e01b6281802b839605f2014c20d00560abc01482ab04fa028c1a2891900da138c18f828d004e076c2f385e5091e121c1418263050e25c400681730b661a2c4ab842f08b60f3c4a1406d80da26620a0c19d0315028e014820d005609f424c8027090e0d3c051828d00da002c1cf8141001a0a1c4cc439f80da003c4cc802b050f0aec47a427d90ca00aa106c06d114200aa036c02b055e17ac2f4884c805700ac4cc802903b617ac2f485e709321254143827d09561344267819700da192c16681f50376138c22f86a709fe0c7c18381cb114a25b4638897280db0e7c183806d041a12ac2f585e909a2065c2f383e709b213fc0e5850687cf0e7c183806d041a0f9c4b84507914a25c21cfc5e90bd612ac268806d041a065c2f3850309fa072c26c897102e61952141c39f04c500ae43480270bce1794247848705060ddc01584e50a0d144630186cc805700ac4d6428380560a0c4d6445f8bd617944ea4283932a139422f850d134e268c2bf84e5052217942f3827d0b6610a4131840300e631dc01481db0bd6121c143828312e2255c6458173009614444cf852b10ea0c7c48c815d08b631d44a14511896e009c01485e90bca0a1c13e8509189e07e436086bf009a1a74362800b05e2130465e85111179143614883548a0f16cc129842e88bf009c4c7412f89c612a2036c0290bd61794143827d03ea07cc27183450a5500ae03684b700520a1c13e89a708be268c28381f9025e0a340158cbd1869141e25b8499092a0b2c25cc4b108fb138c16b445f804e263c26f80290bd6179424c84870afe117c2e2899f09c614ac18f84b903de0d2c48c828d054a0124283817308f9141e013898f09be1b0462b869d0d920bc4201859f080e1544491899489730c7c143827d03e6307c1a284a10972262222fc57f005217ac2f485e5050e09f43da84a10d7e1a5436284c7032e117c271852b063e064c0f98345053e262222fc28704fa064c0fa439f8bd6179c259886084c7009c2f585e70932123c18e89d9028101b6013806d131e268c26f84b10bd2179c114856112e20e3411ac173005901b64d3857f050e0a0c13e8c7b125d009e2f485e70bca126424a806d004e306c1658869046a141c4508999134e15fc45d859d117908d643484950932009c60d82cb00da1534273848f090e143411a89db0d760e7c1eb8627110222c211ac4e7046a1aec4d642358a1a141c434802909ce009c2fd8187092a126460d82cb00da15342f585e90bca123c243839f07ae181445888b7116a22cc314845f0afe160428580db0b8e1c6433e888f04c608d2302c87d00d9143643484e7004e306c036854d0bd2179424a848f090e26ec35d839f07ae14344da89b313720e3c2bf88d711a615ac44e450d89ce01b40138c1b10d2141c28689bb0d76153418f82b50c4e273c44085198fb60a8a286c49509320b2c4508c690a9a12542478487135a1aec1cf83d70a1a274434085188a1b121c24a83d70a1a19ec45445fb8bd61794143827d03ea07cc19f852a8a330e3c458450780da125424c802718360b2c27385eb0bd2179c28384b309fa0c1c450899918461e4c434857f134d141e0138c1b0bd6179c2838503060e25c445083e68a0f) (ReplayFast.packedGroup 6 0x138c64947e5867e09ca29cc20f0a711ace10783610d651f8e14884a88faf17142b847d589ce014418b83028fa706ec0c247d1895a161c26747cf895a161c26847cb8c121a5c14f47c5931212723e0c2af075625c2387c38f0e1d1eee2258cac8bf317e41bf47b788ca0f62327c2b51089193612183f9021d033606588ab0199192602380028c1305d400145f385560d9415645ab86060d8c182458584f204a412a455f8d8a196a2aec391052e1a2462f82fa8a4b11dc2ea4479871e1f7a221c42707151106025832110a631143f1439f86c61a041c5884d07110d6e14a82d9053d0bee1c8837e84e713ac18241fb8c66197200cc00d18690006248848900020ddc00c81c9885e094c216408b8be61a9200cc40300020d6c00c831f10f2319c1d9893e80330064139803f0115006601f8019011708fc4c3401986b600640458337130d022e1ad82f3007e05b40b88081001a004417d828f05020a14045819119260722045c28504f607e200cc281050a09ec4c38c8b06b60bcc17d88d1066e0004139828504f607ec1bb8497050205c40b68491007e021404081cb002200340df83a1073e0064484892911d2066c42a8c7d026d00660b8816f0032244447781dd0722210c3fc80170f9500660b8801907221f143e5819b03ba239a00cc39102da05bc045819b102e1fc400c89c8811705ac01f88e713a6022c418401982de00fc3f888430032274a1cfc377092e12441d0817102de25dc49c88fb03360e443e287f100320e7a1adc03f04ae0d6a214c5c90a55070601b800f03810d6e436827285d302b448b42739202010448b425782e205ac054423f82e205ac19c80a8840f0abc01b414783362292000c147122e000424b817102da126c01f8993084e25540218901062e139c04088d1001a095a0a3c001008e25542138992800300044c68049122d0006103817102d605b401f81250102029c05481db063e09cc1a28131022212240b5816d04f6000401f8993131a26740a384291356175c1a9823e84e70494006826180b2096e24b849b04af0b34068806e840f125c0b8816b093600fc2018307015204c40928059040e0d144c98987121e003416688f3056e01ba11fc8831349081e0b8803f02d602a4244849b069209ec098816d0002081c4de89c10852175c4e5862b1106271a103c171007e05ac08880a9063e05b40008993133a051c21482e913561a6462182990c560e344d283cd070d051e0b5816d09be13744ef842912c904c64c6804b12a904964808113808a2632068c987056e23ca037c49702e205ac0b6849102de00144808011001a044c3dd87b70f8224b406887cf0752156c2ae855f0a9a1f543eb823f07d6096c221812500de04ac3e98115026223b44a8864d139232840d08584824b05c40b587c102de1edc0b687bb05020a1413d80ef0fa2037c49d88eb1392065c0d084d51291044e4968901002225bc480800d11e605bc0b5880f0fd605b43f2890112d6044c0458005024a04ac48984410ff609841398257040e04c4324864f113e18240a38479017109ce0b7816b101e1fac48080110ff609840b687e512d6044c045827b0fea05f403d865b0ffe18441ad802104e6065c0d0819b08c620140c988d313a22602092c80f122605c4002816b02de203c3f5816d0fca24044b581130116243405380a904f60e34220839112c20e243fd8261024a04c412d88030b560952092c16f02d61fac13d86490c9e227c3048147024a118c40088050a4a16bc443496b8022003443c893f02de1fec0d686c30c1e31544eb819713b223bc0c9896b033e08bc4ba89d112f127660d686c318aa05c40b685ef02fa0c1c0e5808493af00840bd88ee93a705c40b581db011a029c47349d1850208b440ec4ad0b0e1352407c90100220034407801711e5203e4e8816b02da05bc4e4880f01da207406e893e93a305ac0b788ef01ee03b449d49cf98aa05ea4e4c0d10bf501be24b849100dd26fe2d685d6937709040c949b9872e255e15d857f052e255c26349b588160e024d9c44b027526b616282a892b713744ad4523841e0d841cc43e1851a0a3c291836706910f761f0848307b9269e146848b091a0b2a4d1c28d051e0d941a5499f851a121424182ca933311dc0af415782ae09a40ae83cb08d60e2a4cac40b06fd263e0ca819304ce084c120828a93130fd41f682aa92f70f1c156497383a60a2a0e8c1d1051525c61be896d98ca0a5a4abc3590d95234602a83390601228645088d10a95250e27684a8924b13ac19f83009247183c00f491987660df2489c29701ae242e31b868c920f119c1a84903917e19ba47cc27108ee057247ac369019d219e15b886691af0e3c43b48d388d216bc2ea48c385520ab41d1c465074522f622a813a917718443428296916f09040c248b5801e06dc0c2461f8c2e187a459c2bb052922c61f683de915f0aa415683ef05a522a6059801e91470dcc16948a186e2152a44ec1ef0329223e1ea80f0911b06bc0c9488b8aee15ec1f88598910f11cc2eb46158c2a1a32441c3cd0af51e0e15b82948ad71e0c3d6856b0f69220607b802090ff15fc42f84c68e770ad414b471f884a0e2a1d1c3ef0745048e0918cac8e370e5c14b41ad850205c40b5816d050a09ec0b781730e361cec43c892f12de24fc0d688f301ee1c7c394872b10fe)))) (q (q (ReplayFast.packedGroup 6 0x30ba693c3d50af1349636284c49a4705d442c409b83ba026a690cc790af1347e15d85ee9a3b0abc106493b863224ea68dc39712152a2e2588a8a92170c244854d19872e213268bc39718b1345626e85829a2703dc06b45ed82e60aec07b81a10bd9344615d88809a1f127432a839d0709327615d8c9c985f30bc09b434386860cc424e4d0d88561f52343c6870531342e26e84a09a1310ac181435389b60d4a51ec0431479341e47782fa9a0b02fc0404c5d82e62bca08fc647023d0f061e08c5c874708fc1d14d038d561a344624d01853223bc1bf4cff97c612b45ef43a391a20ce415483a3055933f615c80f7033e008267dc39306fd3246134815a908f0c8c42386c685c70ecc25086950d5232441c082e30bfd078633b81e099f305940b380d299ef0ad45694cf5896612c45cd4cf3895612c45ff4c3198622b4a678cb97095a2e6a247c38f091d33be15a8be89217242c62c4ced871e0e5c58344b5895e12d45ff4abf872e2afa675c47502b5230618f88c099d30e5c3fd4ce7895629f2672c4b11501338e0208aa699c30e3c48c47fb808605cc3fd4cdf8086000a1afc03506be00ea66ec39116111cee1c7873a99b7010c2fe46218c42026266cc4690861335e2558b6e99ab12ac5f94cd388560c12668c19b097712ec0bd4ccf808e17fa314c3070c520a7a666c2b50d2e1a3414f864b113530fe0ce817a80ff02fc03f483b8d2e1aac41d4af7876630fc569478395ee1e0a665c2b5142133260d0817a90e30e3c4384cc7806e00d41578197114907ee1c981fa998b167c4ee4cc38e0e05ea0fdc0d703f605ea660c2b70e3532fe330817a93af0ecc4eb4cbd856e0e4456b4cb3856e0a7a422c845007132be240848d0691242e485829893a3274401a4c3982e630e2654c2b71329329e1c88ca1834203dc15d884d0c2a008264ec1a1110132461d982a281170ecc045891898fb0e3c1c88b0c98770c7c4ca48cd84da056a343c8cd0d0d2b7e20489d30d560dea56ec391056a2b5e14b81cf15a70ecc15049d1820e042c1fe803892d7120424583d88ce701fc0418455195910de21b867292770c6c24e493988ce270a489c04b155523a61ac86a9118b231414b467392d619cc474838d070e0eac1e683cf127624e44e8819d159a2a844898aca91d312ac5568173157623a44c0803f158e067461d49f5879e0aaa474c4ab13ea17ec64889d08ce723a44b58c7d09562ab455d8673009e2b5c5558ac7158a2b2c2048ade8ce705cc255898113ea17ec339817b0cbe3154354820915a60b7456e8c91857627c256ec4ab06fe2b72569cad3057627ca56bcad715a22b4c0ce8abf0bf61a8c4624c89833a2b1a63ec8e909562ab455d8c7d13ea17ec0bd82af0cbe1aa415587d508060eac1bd8ac493eb06740cd89f498fb01444c04c7b8c16154a4b5c43712d531e6122859898ef08b413b82548dbf137436f4c75857631d24bac975158531d60d085fa98e305b40b8807e98df0fb41d44c698602119c2184c67832e05ea56fcadf06fd25b648c82b712d925ae4b58c67158100b615a802c98cf2ab42558961157516a6251832f0a8214ac2d4850298cb1a5c150431584de15da188c311062925ee19a897a836306c40c94c5d85860aaa62dc1a112ad314e5618c4f89ba2b22424c3050b562122626c2670329312e2408483075131062468493075130b62e485b2984b09b40af4c23870e0e2c22283a885830eec16082aa983f07541454c1b8d92154a438c871052d2b7e3518abf98aa310c35c817b052e12fc2a949c9860e2722264c4c90af12a760b98a9b809617fa49dc93b15692a5e15b8296952b0ec43754a0b8942160c1ac8c6105320b7c00149df85820f0c15549dd8cbe05ea4edc445089a0c0a4ecc19d1225275e4e986ab0d9d1f161c384450f89274e025800293a312ac5634913845e063433484bc91d3244c4748ade92270e3c48949cb866e0ab24e4c4030ff1230e19b830511860c024e3c05106560c4418049c18c1e1a3c150499981ea008241dc2a3063e20ec182499595ee0a5a4c4c2b70ce92606252882092f30c7c4d6439f884a1ff41cf8304927324e455f497786b2117a4b5ca99072e2b2a1d3c2c505550e961d3848b074915564b5855492eb137c56745f985ba0b842fc496b8d9219724b2c40709be31824b0cac71293067415a85fa92770e5c54a4939872e2a5a494c2b7033617ea18ac31509390e8e1d1830492270e5c54d4911866e21b2486c301060a0c1c201887691ab0c0446a830492131aac4ca48fb884a1f52477c40311d70c1c18148e9871e0e4454e48d588060c1c46b402989b600a2359c1690d651c5602487148cdb013c336459f82e617f205cc20f01710716006859e8387071413f81c2885313a4214468389c61a0a345c4e30d151ff627687fc8cff0a4433f480f8966203a402c26b100908fe02a823e87c311cc1f0452584e21492469c27113311a9e12586a68d77092c35d48ab84d6234a44fc793098d220e1c787db91aa0ec43ed484d85760a5a422c2470215210e1b480ca8a7314fc2684437937608b205cc3610172049c29c4435886e120421a48318892170240bc21103e5203e00881d7030920162d784690bad200e1ea82aa900304bc2eb47ff89c60d523fdcc590c5a1b0a3fcc05106051fd6271853f0a591fc61e6838a8fd7) (q (ReplayFast.packedGroup 6 0x36c25784b7035206b441e820b034a069c07b8a15046606ec145825d049a09a41338b630ebe077a119c17502e62e14100c00f0fa606d46ec41a78e6a1d242b3874a834b0a44135845908de320c2ea40f982ea17640d48291178a03e41c5857b028b1fac40240f982ea05cc2ec8b85035212bc1488bc50952089406d84b704160f2410080f9191605142bb84d10b5a15142eb41458bb205d40d48173170a2f1411284b701b6082c10080f919160f345dc83c915f208a45e1857d0ae606940af87e707120e342a986e90dda30ac31a82a11a260abc0a28a14834b17640ba8173170a089464581ff15f212dc0d38a1501ee1cbc3a5872b0e6a08e40d282650465069e2ec817502e62e140d6800f12e61f4a07cc1750bb205cc57c825d049a09a41338b6303be04fc39587550ea61d4407b80f90406069c119c9030465077e0ba85d916c606a457c82911576077c07b8a15003229ac09a812d0e9e03743a641df82e605d439787330e6a080c11c81a503be19dc337420182ea17640b98b8515f2089425b81ad036a06ec0bf828b142a0974135824d04d2099c07b857716c61cc4399874b0e5613342658201027e1cdc3a381df06ba144c33b86db07311ebe14887ea8f5b109c1c4477d88d20e2a3aec7ad0efa159c3d746fd8b2e1bf41fb83868bb331344dd81ad032b0a2c0c982130329164e2bf875c88b3176422c846f071506be1f983f9070d06a60b98175177a2e542f48173172a2c1c114822502ea2ef40d68a211bc22cc408380f71bc606a40d7828b0b26379c13781949bcf15dc2bd8de587e231e26f1c17503262ef26f0c175177a064c0ba8bbd02e62e5411281ad03520a2c168810f04d20fcc079459397e62fdc5fc85930afe1d223e9c4af0fa5377e1f6844f0939056607881588dbb03c40ad46b1851e1b72207c6b50d62103a6eec0510015376e14784a7094a13fc282845506da0c721bac21b03b1032e1ba80ca9bb3086c01a4dd78722035230ec2ef0c3a01a26eac043008e374e47f8019122926ce31680d4827704ec4d98451071137461ce83888a2315fc15d85109b8f067415a8d11853e32ee4e7868e8287067c15c81428e2f138c2a1886083cb079438b41ed83da0652463c28d095e231c2544bb1912e067c65d8d109373067c4dc4ba798d618cc6894b598252055a5abcba716c22d642038b56974f2ec4206840b174d1d7e09f87550eba159c3af4bd5871631bc1c449db93b6371a3c2c44705e610ca2b5c3d101e515962b585650ad21e1257ec5b90be923765ea88dd15f92f561cb839117a9373e12180ec87b70f741ed83ef055133ae0538ceb015537361ba854a9b97114465640cb8446032a3c3c19b139d0d061a08786918f12bc00788c7037613bc0c24801895e0a34237826b0cf620026e4c10f01d937165b18daf0dae37145dd4d938956364a016c1730059371e1f68848985b13a46164dc5861229aa6e1c04506120bba6e0c37109f9168e20384df0b4536fe233849c9b7b2f0c1cb8af89b7717ac14a4db9895e12a26dbc339172136d619c8cd29b6700fc4864db1867e243257bc2b715ed211e02b8b528833015c20c46d38092211a359c1750da5178e2f186b296fb0b545be4943851e250a1cfc4ed073d35e62568d78922701244894539895614e2684c0571a11334e02b8cd2938f13ac4e34825801a20926d7c05716c536b60208aca9b57010454c48eb807e23aa61ac28d186936a6241842e9b4f16f42d94da5912e368e31f884c91530aec0d088a89b43011c5604d9f808e2aea6cec1bb058a13526cdc1db063e1a0a680c6ab0d1a34026cccc7f04e533fe1c78cfe9b2f0a3c4494d9586720ab21d1c055074535666ac8d5e993316f464c4d91876236443714d938a7e133a314c6950c51364618f85189abf30ac610829f1abe062a6c7c38f0fb9362e2da8d8a9b1b1aac346838f1a01362e0e585049a1313b46844cd389da334a6c4c57d09a903560b2816701a9361e29f81bb09a536161f685789b07139c5c94d8189ce2f6a6bfc3b106f92b9657284dd15b535f6149829d05d535ee19f86e29af3161c2b04d778376203a6bacbe51ae7137c5ed4d7197ca136c5f04b81975a136c5d44b7d96fa137c5c044878812121a6b7c18f155535b60228a649ad711bc2e9441989ce10626b4c5870af1359e0ba8b1e9acb137459a4d6389be2cea6b0c53f09a5357e0cb89829abb0e5c3ef4d5b89ba2fd269fc4db1a7d356629a851e9aaf16f469946e387221b8c1804d5587220ce446886e3860a0c1c20186e29aa70b0c1534d5187222c12371c6e305f5039e07b80e69a9f2f1c26d8bc09a9b136c5154d4b97f6136c5fa4ad18096011c5684d4997ce137c5fd4d47889213f26a2cbf109b62faa5bec4dd09b62df2462c38f1a0510661948335093a0c4c20c83028d5f0e3c46243b98d5e0ee26a1c38f18c121c620588709a83136c59d4b4d86b221325a2cb4d09be136c5a24b4d969613745a6463b88de175a074c047027e03a4635411f808e04fc08f8c6a81d318ec0744d3f98ae1ab43eb4d3d89da0c1269dc0491575220627584a88c2b0aec0cf884d0c2a220269cc5870ae934de1a289ac9a6b26ec0134d338b6634c613585d89a5f01245624d2d8ac2091437e4ccf82ea333a695c4d90951230e27588c281ff0abc07f4d2989562f7a617c173033a) (ReplayFast.packedGroup 6 0x31aa12ec0950b05091e04a8c5684130254104423b812a1b02100c095094107e604a86be8007025400141e3812a116a0efc0951865073e04a823a823f025408f41b9856e05d20d6c0950e0906a6142807103b2124424d831d051e13cc03941a791e60aec4cb4195860e05d604a85ee80f7125c244816b093609ec03d4173812a17f20a3c09510b10346140828504f6261c479893f197a24ba03dc66d04a901c60388317131901c60e583070936124416a831d03ae13cc27d84f700f601c40a3896f194a01640b8816b095205cc0ba80d103de029a068c5090936125c16682d5091205c40b5834b01a21d5c39087910f12024405c417585aa122424d828504f60d2412b81f90322065c06888a4828f124424d82d5063a01ec27b84fb03ae0c1c4b781cb05020a1413d8175037e322c479814705760abc269899682eb072c0b9c17102de331a04ec60b0fbd02560ca8095072205d40b985d9170a08a40d4809d0afa17640ca809506ee0e943bd87a3034e1bb431a80d701ea03840788d66835302742be809507560df435186b9034f05d40b985d9170a08a42a98bc2813b05d40b985d9170a065404a8377013a06e45e18393035215e42bb83ab06fa1a8c621826b074a200414b87a7177e0aec25f8225142a069c3b141a98bb205d45dc8095032a17640ba81b917860e4c04e8173170a15e41d5837d0d4a1a8c6158c4305420abc39d8cc1177e285425781bb09a906962bb85ad027709ac12a409d82ea05cc2ec8b85045202740ca809502ea17641c88bc502e62e141bb83a503521dec3d38bbf0ace15a43d587a307e620041f4409d82ea17645e2809d035a073c50a81a50275073e0ba85d902e62e140dc81a9177e12bc6ce41b982ea05cc2ec8229170906a60ca809502ea17641c8837703522f0a0d6c195012a05d42ec8391178a05cc5c28bb907620df43528c2b0e220a8450a82af056a003c5df81bb007502760ca809502ea17641c88bc502e62e140d6809d17720ec41be86a518561c441508a15056a003c5df87d3044a25ca04ec09502ea17640ca8391178a05cc5c2809d1ace0ed41be86a318860a5c15781a5142a003c01d81b7034f06cc64541a582ea17640ca809507222f141da837d0d46310c14b82af02e62e140d280f7177e069c3a0409d812a05d42ec8195072203c407683ab07a61b9c1be86a318860a5c157809d037228520d3c801034d0276146817502e617645c2800f001600dc6e2809d022205720dcc195012a0e4414b82af02ea05cc2ec8b85109a2efc25784cf09aa08840dc8c8a8357091c10541a98afe0e943d3419582ea2be46268c5d02ea2be40d68225032905260d58192823b131c42f82a0812b05d40b985d9170a08940ba85d902e62e1404a80eb84522f0a04ac1750bb205cc5c28af903be0e340758bbf029204745e287df0dda18d406b80f506b202546458297109a0abc0e7411d83520f4408e41df829205d42ec80eb177e05cc5c281a9070e0eac1e78bb9056a0a843478c43052e08a46de4149812a05d40b985d9170a06a46b382291786322c57c80f9072e078c1c483870ef61cf43f3814901ba077a0f1c5d902ea2f0c57c839701d62efc0d481e3055e0fd414b8c230d12052436487df1789078e2ec8d6702ea03ac5df8173170a06940e7ca15001e06cc01d41a581ee0aec39b414982ea17640758bbf03520eac1e68bb9028b0ad433a413586121a1a04ac1a9026a06bc134827904ba05d42ec80eb177e05cc5c28291045231e4127826b04ce2f0c07c810f178e036c2b580f3001e002c5e281df079e0f2c2bf87770f6a118c2e280950112052432981e2812b05d455d808f012a1c943cf8369108601441a541358bb204d409dc2d11acd04d60ba85d903520a44132824d15f206940e78a15003229ac09d8145026a0802132c1a904d205d42ec8291049a2be40d281cf142a00645358135028a1d32100c0dd0e9d073e0e7824d02ea17645358abb03522d8c0ab813510f9073e2ec8175157605cc5c281a5142a003c0d48291039e243c0058b6302ae01445dd813f02ea05cc2ec8b850352127c3aa8229049e03845e18bc70eb2077c20683cd0da62ee20efc1750bb203ac5df81a9178a1bf42c941cf8352243c2ec8175157606a45b181570e39069613c85d901d6005407b81c702ea17640b98b85101e04ee2ec81a902ea29ac0a2813b0e5105162ec8175025a09345b140f9835e042a075c17502e617645c281a901f2359c0d283ab079e2ee4112822917862be40a2826901d6322c10081cf142905160ba85d902e62e140d48af9044a06940a28229107a2f0c07c8d67079e2ee41d584af03be06ec076839701ea035c3178c2b054208ce15784d483bf05d42ec8173170a06a411280f91ace06941df8dc8839f1c440e78cc0834b176407c8d67023b06a41c3838d0716100c0ba85d905222be4079846b16b204a45b1811d14d60064134864d0db905162ec80f91ace05d40b98b85095e06a414882250ad60f442548269071616c42c28c8a81f306a414880f907560e2c0d281df028a15d20efc1a50b0e162c0d480f90756308a0d2c1a901f20eac1c3838b02ea05cc2ec8b85178a22ac112822903be159207cc17502e617645c281a901f2158c1128229034a0e2c1c388ab0eba077e1fb8594834b05d42ec8173170a2be411482250ac6))) (q (q (ReplayFast.packedGroup 6 0x1c602f806300e2034627386be80e3005c18380030d1a226c4cb4065856a05d2031c955008e245c02f803f00c61c7400b81a918e208fc13040638086240202fc0630002017c098406380c6005c18384f080c7018c129898d00c6017c0008403002e0c1c03282ef09be26aa032c06300be000410340638922126c00b831d0ca6268424d8491002e13940d4831d0e620d52030c307028d017e00b8497091205ac24d84910cda0c72014c07b04ca191c0314017802e0184014807b00ca04fc02f80d1050a01640ec806f8966250a032c0d1002e34244aa406181a2005c6848955002e018402a891680c300a402180d1002e13b40b8816b050a09ec0b787fd06020c7c030891f047e1d3c4d880030d2e0a7c15782b7056a23dc4e6803d092a029a030c0170e6e01ec03083b3130d018600b80d109da0c0c2018029008619da014c901002e014403886df00de034436080178a5200a408980d10b3601ec24b816109220194184830b061a23844ae8933002e017c09280030752271435589af072e26f41be82fb08c20eb4207405f80be0182032c92d01a2189c00b81251341018e09f811680bf05c40b5816d00c6204402f87c280c705c40b5816d00ca018c3dc402981a2005c09280170a52010c0148309134213c6313892c8053125c24883a9008605c40b68933138a00a409683970e521ef2092c4b119310346068811109e10346092887902d605b439e89550e2a015c480899302561c74068800112221d4a39ec1250a5305c40b685291201049602c87410e7a263418481250eaa100c3a0898d061226ac26f8059024a12823aac389071a051a39ec98d024a26ac4c984070e791d0603d816b02da13c438a8057132604ac20180010ea613ac18083370e82261a3a9c9ab133a1d4626d85448e9f0154492406182e205ac0b6882d101601843df474d93621c544ac474b8956135239ec9ab0e7a24023a4c4e706a91d1e18f84ca8e830ecc33b473d931a0c2426f84a08e6f08fc48b473589ce141238ec00d0e3a1b7a399c2af02e91cc6004800718e11cbe15785fa8e57321c1ae471582d605b438a472980c62062392c0030d191c760d48c708e2b109c02b812a85030eac1c341c1850205c4142816f0382071a382c04502e51bf630783988dd70e444b846e9833605ea373c69b03151b7e0b8816d001a020236dc3250da7137424346c38722051a360c4ed0d7f0a3c649469b82e619aa34ccc5f048d1a1e61581f880e305c40b68c7100e2020233bc26307011616631864506b9153e0f985328a53005c04242e983363312131c0030d5507260018c64834f0c243134029938a189c4994017802e00a40bf8192811f023c44880df1069023e07080dd106d01ee43c893e802f005c014808f00f5060625e86ad048d005e03d801710f200fc0c0828504f607d4244849b069205ac0b7898d133a261c49f8323034e1fdc41780df03bd06060b8816b0912126c1a4828504f607d4174408f80120bc203dc16b02de03b400b8987011e263403d817102d605b405380a90a52060409581c9052224fc4aa892d13260ecc1c885848303060414881c884af0a7c0018696840f1a741ae408f802e122424d834b04f6205c03d8029131a261c48b808f03ae05c40b58901040e0c242a7420789c6081a047c257064605ac0b6808f1026075c48084e300c2081c41c42578646075c0b887c902da206c48084e300c221cc103c4f70a5d01ee00b802909120a040b8816d09360a1413d816f069207d412b81d7131a26746458987122e240426e807b03ba206c3e480b300c223cc131800f040d19be146825a89e309ec12a44ef851a0bc200bc029002e0a344ce82f189c601ca00bc28d005209ec178801700a601cc2728254802f005c48b42f1802e0a1413d850903ea05c40b580a7122d096e2728072839301cc0144181891212440e44017805205c40b7818102fe00d400b41a785020a1413d81a6802f122424d850901120d3c142827b03ea0a044c688f319160c940ee8016834f0774645401782e205bc3fb87c9002e2102014c1a9050a07640b8816d0cde00a40408009009e3234329407b86420c9448d4029800e069c03d8001131a19bc003828503b2003400281a700f6100c0e587eb00b2122424d84910cee096c254867b09b213c4277868705e20d3c156842d07560e0c1e685610afa26744d2802913550bc60b8816b0152029c18f82a503b60bc46b4869b133a269457e89aa8d0f0aa4269831f032e0bc434c8c5502f225ba33bc281045919d600384a880f70a140ec867b00f5069e14281d9001a0164037c49709360b4c0d3806e8cdf0a04258822c8ca71224248843300f5189e1cb8146812b0254313464f812a2e9a326c0951529192604a86de85130254144462b812a282a305c09519bd17fe04a8d3e8bfb025466d45f9812a25922fbc095153517c604a8d1e8bdf025468a45d9812a350a074c09501d1175e04a8d0a85c7025417145b1812a28222d6c0950c91164e04a8c308b0b025456f4583812a274a2bac09513ad159e04a864e8acb02542fc4545812a17fa27dc0950e2913ce04a8c608997025462344bf812a1baa1a9c09506a500a604a8028894302542fb449f812a18aa043c095010d060e04a818288c702543e6445b812a1f6222cc0950be10e6604a86c286bb02546244265812a) (ReplayFast.packedGroup 6 0x264403488f10196059c0b482b7003a184434287a680d3046c18f8069007e1a244c8812312a6059409c898b05fe0c1c1c4838d05321a3431b80d5125504e63448991052204e20b2c68913220a44213898b027301140248dd282471a244c882911ba9046e344899102ce05940b1892b01a618bc3188c2b0c8a0a8c1d583870716100c22281230236254c09480f30f8a1f8204cc62d19f224aa034c09900d2179c48a4069827223c4034838311fd026609c88f10132262c03488ff064624541c1c68913220a4400c413982ce05a415b8834813301a447f809911e20adc40d831f10d90266344899100d223fc04bc05105222082034c16502d2058c04b891502720eac04c895304ca0e640ef86470c2e0c7c08c806908060c1c184898b00aa0bfa065c3ab0d45026604c8689132226bc4d483890d1226440b281690806109c065898a82731a244c88099070d032e18484df0c3902661c6882b1255025e04b85e7063e1a4c2c2838d0132262c344899102ca05a41c1861f05f9025e0b48163011202644c58585081e179c18f872b012e076c193899b00b21a244c881650e3e055c09d81390a62032c3dc45e782d2058c2f346938132139c4c5440f8b0a02644c58689132205a40b1842700ae0e2c1d5840f09d6266c19386928c3f0c1c03488570531161604c898b0d1226443d686891322254c1c484030b0902660b2816902c60c2419180690c3e026241ac6fd003920be1f783868b0b1614495482d8c2e01a2415c9b307311a4e04c86930545125e26f8496904f137c1918496903f22ec00e46a382ce05a415b89c100391a2649583911bae18cc344829904ca00fc1838dd70c5a1a8c31b839104ba0dfc26c82dd08060c0c4c5481b82ce05a400e8c29196520661ea89ca8e6b0c5c39a46bf856a1afa409c04d10d5204630680ed078a043a405c5db118218320dac1b5030920261488c8290030ad40e447fd8926327a3f9c46b0fe610c421a8055014a111c18047f7842221b40ec47f388d626da310c0410166179e31084588a4f01542f34473855a15ec239826b0a4e26fa3f6c4db04011fa61e68c228fcb124c245831c8fb3119c1b1817087ef0fdc6c247d387ee20523e6c26306f91f26204837f0096098a3e2c24301f11f0e1c4838708220ef40b847bf917a04aa049c09303151ef661480208f6b1ed415a88d88f6b20245bd415f82be04aa2afc2bb034205ec2af84c68f570eac3d3c945052d1e8e26f8c0c8f3f0adc0cd8dba8ef71a541ac829f0c960a5232ac4270caa0e2a3bbc3cf02c11ae635c82088ec71d8c5a483cf18211d8e1e683d116791d7e26f85668cab128c21380570ca9024e049801e82c305841c5475d884a0e223acc38b0cab103c1c446538a52055c2b5415b84e2056a2eec5c909d214b2086c4ed0ca900c6018810c8b7f09bc2ea4523809613d60218a788683138c2df8652824f0cdc18282fd0bba0c4c18784f5055a0aa41a083ef02e102ee2918127017516ee1e982ac82bf09a40af415b88ee056a226c44d06c30dac0b8424b87fe092c2ca40df86c2037c3f980e30fd9037e06e80df10950d8641587e901c2209a05dc36101750f261e4838a887b10f42dd475783ba2b3a3aac26702dd1d4e29f89d48e9b128c41f47418086338a39ec4ab1ac11cde1fd836502e11cc65ec81a117191ca60a580ec8e3b067415a8a168e2b332c507470f96820aec4ff46df96422cac1d88b248d7f1a1c14f42db83f230ac61e82db053d19e62d68acc88f705f423d82968cdb1c3c5d7839715e919966768c7d17ed195620b83028ca714fc27e45f3825a2c42107c4fd043a076205dc20f0175041e12181068bcb119c15645dd8012320a294c56b07a204a41c54251997202841e7825113be119c24e85f3082a05c2278c46b08e20e2a141c4db050512761c389390715126e148867a892f101c265449589da0e8a214c36506e210a2248c19f12ad12262558b9688c3011c2a24001800234d220cc0011bbd103e00089da875b000442443a1800224ea1cfc00108310d0e0008d0e862300041a142f380020e7a177c00106210a2e00088c2850b000460f41d18002074213dc00112e50986000898e804f00040134251800219e211fc0010cc908f60008654840f000412841c1800208f20d4c0011969065600085dc82e3000424e416f80020a2a0b6c3cd07160f340b0416b8092000a0b0c001055a119c2f987c48263182c533407180aa1f92031c29900bf310c1044029800211141d083cd0be636fc15640178bca207a000c05f0052094c031828f002e06a4248807101f612ac2e084ff0a7e00a40b5816d00be015c129812b00021d4a038c05f002e05ac0b6802900ae04ac1798001060e01c403dc733055101c602f80290e2a044400b830702ea051c0388391139a0ad43a64071926a0ad4498406389ce017a014c05f051e139c649813100be005c18b8071047e018c03d8905124200a4096893480f704c400b830700c617c402f831700e208fc03d88e311ce21ec014407b82c20abc03d813100e205c40b7803d03820aa418f819512be078a0cac05f0e6e01c20b0c01700c60652098c06302e205bc0b9865f02c223b4098803d006e065c007817b12a105864938017060e018c2f8896300be139c147862701f6259a038c071130d04c60318017060e1cca089c00f0fa5)) (q (ReplayFast.packedGroup 6 0x10be0208264881f330c67d43ff8b72147a134c269014d0fc602481728353101c0d443e9833e04da1f0c41102e10ee61c680170cc90ed62bf888909790e0615c819f0d8a227a10ac211042a19ca1bac54109f90db602283090be10d062ac8de4824f13b4093433389560d0218ec4b519e10c6e14786468633129400542cd851e2202138c4670f0908e61a282a88463111c3ec422387ea113200ec01d11e108762bc846f0aed086e15c819f0f7a208a10bc3b30acd07fe2bd857712d6187423883f102e106fe236846f0a6506a634c838082ff11b4237852a82bb1724445411586ce134a071c3ef06e605c203ec0a9068e01f2070c3910c9903361118dcc813f027c06640df8dbe037c5e783b317ad037e1da83b7179502ee0cf8b96811f0ee4300407d866605c2013c46b04d204a40ae401b88de34c200bc0b5011e12c42de8561048a13941478009000e0a3414882530176038401383ab01c609e410e81d503a6084410c821b09fa064401c830700fa06a4372838301e2056c67580170fca165c61681fd003609c440d80df06d9038e122816f04d60e0c2bd8597091636a2070c21706d63702013c5bd09621584122808f04a60a441468007051e1394013826904f60654142816f06ea087401c84fd0dca171c23b86dd07e20f82013c0bb0b7a12c42b08245011e094c272802701c213f2013c24502fe32541488007051e01f40d48383004e09ac0c8827b06ea00e437280ed01c6045400b41a9888e10bc242831c82ff093c14240bb8b7a12c42b08245011e02ec070c21d049e05ba05dc5bd09621584122808f051e139427e80bb02fe09ec40784d306d60c74223826b070502ee2de84e5096213f42b085911af2094c147808f048a02ec0d481bf09a60b1c0708285063a12042238d5681c312c42de856109ca13f4148828d048a023c2c881a9037e134c16383e9000e09e40ec831b00f20e840708034837f023c2de84e5096213f42b0859105220a340038245099a086464a831b063201e41d083e9006e03861ff80e08353139427e81a909a6065410c8c4d037d06a61468cb0817716f427284b109fa0a340d48375192a02ec16641a9850a07541d0868b08ce038205dc0150a1216f427284b1096e00242a6859b03b2325413c81ff0422134c296868306ca17344d181a9011233ac21c80bb01b616dc3858713117e1b8429b87810ed21dd411c818904be08c205dc7b101761c9a1f1c26b0329009e137802686db1e343c587890eda1c843c8845d07c610fc28a85e284e306443ca87b10f421de43b585150c3d023e0478125016a0a3c14885c704e2139425885bd09fe15cc2b0836d051a0fa4003824502de15241108223042e00e420745c78706111c2358129085d15ce04785730fce0e0a2b9c08f04a6056a047c4b10b7a158409284e509fe0db405a828d05220fa4079808e87d30fc4165838307c315cc1f442cb888e11940b8408f896216f42b08245024a139427f80b50596038c04742cb85220a34147836d05960f8423387b90692150c10343e1801202bc05482150ea90b2e004838307c209ac05780a9042a05ba071c291051a0f741f887b70ae60e0a047c0b5051a0a3c09284e5096216f427f836d01c60d2c047421787f60b2a047c0b505220a340038009051e049427284b10b7a13fc1b683070ac208a4129824f04c21aec38a85490442085c1118673006a376c18e82cf088e005c00d881b011e045406fc5cb01be1e7208ac7730efe06243b340df851a172c1bc8798811f1e343c583790f1d006e1468007006a0b3c06f801b011e1ce200dc28d0c5a18ba00bc28d000e00d41678b1f01be005c00d87390e5a1d1408a87b480370a34167808f003618bc38e8a1881c7049427284b10b7a13fc1b68561048a038c2a4854b849e1c52071c4830a9615ec2cb40e18706173c0b74017802e171c07180e10fc1152e241854a90372c745928b3f0f3e280a3dcc44708ce326a1ffc3ff0d7603cc235817085471a1c15147ad879a0a9a3d3c86304011d361e888050af51cc62e4813a8e5711941ef848b086511ce146847309511c56113816e8e1f003461a46b989da109417e46a3879a0cd439b82aa8d270154145460586b21aa4357411b8236362c302817c8d13090c46d4629856a16c431482008c8f0144008800a83070114184818288a317ac660415f884e015c17f833506520e241c5815f07da11440b842cd8e7a14e41b583fb059900ce2de80328c7302a446680aa8c630a4409745cb853a1c3a2a5c5cb0b9a165c13f854a8c3f0a3430f862f8e2a0aec15b8ba28c5b066c0ce8a228c3f187c3988a1a8c3f066c0ce8a348b831ffc2e0461d890a124c1ec44a1808a128230bc7df033a32fc37745e7808a15122f2c4ed05f9175e15a871a8b0b0ad43754445833a12ea207c6e501e10e0e2728da68587171451441698d2a175a0b3cd4d144905962bc857704d618ea0b1c27f107a128c3a6822109a904e602a82f282471ae43ef411b8726181a040c7bb010103961b28373015103562ac857881970ad43d5883281330cb4180406980d21a244c8838701320abc00e88f102ce05a41c6881e814b11d40528c24803b00744c280690d12264404c82bf05860e2c1c384450bca05c204cc01d130a0aac034c01d130a1a244c883cf127a0eac0b3816301ca026431c401d8d12) (ReplayFast.packedGroup 6 0x1e1c104456b80be3302234c38b070e15ec23488050b92270a278c38b070e1d342b58c8509e1142e28588e48d2734b41c480170d25086e07b821a834b0a440d284a88d4f1c4428bc5170dd115be123809d0d5a065c6c4856e8d471a6c0c7463f909a18fc29d463d8c7a0aa234ccc4b13851a4e22484328d17364c3a9857d0da1159e15a85670fba363c26f838d16be005c5b0467d87361172267c38d02890fe62098dd0806f0fe41fa80368593162c16484ce8cd3211401b415182a202a231ec3bb06210ff61fe81708c5f0d9c296454f855e08d214ec29d052d05660ac80ee8a8f0ae4636853a8a5f099c0fa42bf857e05c227ecb95163202845c84109835e0422278c4f1138511763e1841b071102060288080865b0cb422e4465958607745dd415f80ae109c13e82ff184e057a1f7c3f5105d0cae3308cc8819f13ac180830306560f8203aca2d01ee2c4a012c21f06de01d401280ce87b71a8c2bc43ad87760bba1b5c05507c205c434082fe82bf0ce40af422384460aa2071c0550c72038c15440e78df218f4073432f865e13a42d7852b06e20aa219bc3510d710bf631c80cf12d209e447e42cb80ae0b2c17cc4e700ae0e7c18042cb89ce0c4c18782cb07590a2e2558547107d08f6232846d05f9026602a809883b305c411e83cb071505fe4ad8c4510a5049e3718af880f70cdc03d812709660b32093c1d906d60a2c02b89cb08ca157c4e58127066e13ac34982f9103205fc2a182610a9e09dc11642f985520fbc1ed873118f215da0ecc1270516015c1b589cb08ca10c422482f900a213ac25884fd0a0a150c0ec417f824e0cdc275852f0a5605fc2df436b8c5e0dac145454f8baa153a1b5c33718fe0aa41dd836b07c118be19b807b89d609cc17e803f060e01ea1b5c485024e0cdc275836b06e20c04297852b18fe0f342df43e188360f822efc313061e05c22bfc22f176115c6117884f0cd215c2260c05f0529049e147825b024d01de37986c50afe01dc26085c30a6a14aa2d4c39700c5049e4a183370552272c1f7828b09d6049c21082f9082e05c41b885a90fee14ba000c001102d0f4e0cf84c4836b06d40b7436185520ab41e983608abf12ac166417f866e13ac0bf84691b31143e007818482ab01543a78071067e111c2ed80af02aa10c21fbc3b10d8d082e2788c90837b011c51c418d833a027206dc2410379035e23680a88173178c2bc409f8bbe01b667284c719ce12dc258806d0b9e063404f816d14a9027e2638ce700da0634258862f033a02e41fb817b02da0f04317855f033a036c25b81770cb6197c61086350daa31e42bc8a47074a08b41cb871b01ae09fc1218241055e037410582a9007a027c41440b98aa61b340ce82bb098a332412e865b18aa1844610801f0282143c1cc808d01710fde0c684b1096e279c1e6838707ee3482317c26102da29ba2afc68d0aa7198461f418d84c2181432f8c3f14d501b62588ce7031a067433e8ce700da131c541838f0c0a15fc3768552831b01b42638ce50c0a2772036c06d19ce0634545450b997e1b32261cc7b0e350636546818d04c229ba0c6c19d02f619743648d5d148d01b6673806d033a0632105c2bf05520da401e8243041506361308a6a80db0984673868b00da2a0c1c484c30826104420a855f075612c4285862f031a2a4c54486030c8d157e263877704c2142c1178a5f14a6145626f809c8a1729d4536851514c5130e67384c70d162a0c1e383bb07561ddc258817104c21a64353857f0d7605ec2af865b18aa278c36286f304120afc26180770552142c1978a708d77339c2bf84c70eee08bc0bd855f013a196c4f08c210d8a0afc0a084c30552143c1978a588d4f296c1178a728d330984263868b19ce2a0c1d58777096218bc52d85cb14e518be25e89cf0de102764e7820880db2a0c263862f0d16339c34c838d00da0aa4157809d052d01b63bb838d09620a946378681089e1f143538239096212dc0bb87df045a1bbc13f8661114201b2353c4b102ee08b413f8241108600f234ccce7098e1ddc2588a5b0b9619f61308a728c8f137c12e462f871a1a2c1d584c70eee12c4673862f033a191c33e8a5b13d6368c4a6467d99ce276424889e08c5f0e34263877719ce18bc52e89ed19422932317c4c70eee0e342588ce70c5e339c130867c8d170584263467d98b6278a323cc7513d918be52d89eb1942292a30fc94d07e219aa30eccc90a2e208a300c69506b21eac15044c784c2131c67345f18b1a08b22f1c2450459131e2638a6a8a2b012c26f859c898f06740bd865b14ee30840c581db0d8a30ac25182b510660a7c26384c507560c7c2be87930a6a14542bc852f15211786024832304ad177e25284a300e6299a2e7c88f0d4e349a2e6c5830d19172e0ce822f0975171e26f8a788b6f0ec410086a91369165e32a82cc8ae70ec41c987cc8ac3015c1794559876220ea1cac39505660a5a2a8c5df0bc215421bcc37905d511be006846e8a830e446804537851a32aa28fc2410ea9133601780ec821f090c08744b58b5e04ea1ecc3ef07b112061c6887488ef138c255867c88e30c5c3a7446f851e37721a0c5c9190a320c1a0857688d70ad412b44678b560c0c189817088bb0cf40b841bd837a05ba226c65f0c6a344a21fcaa900962af221cc17b0e0e21720b5c16b0bdd))))) (q (q (q (ReplayFast.packedGroup 6 0x15062cf84ed0ab219e402884ed0a81167e27680510b3e1de23c0c051051e1e2c41089f88ab301442ac87810b3f16b454c44c78b3e105c14d84ed051e131c2544781872236422cfc59f02721e043c2478b89da1e2615b877b0cbe1ba23c2cb0707721fea3c0c59f0f02010c033873916111e0602186090f02019e02182650c660e4462c403d81ea019c058803c8f0301542768779851e36343bac0fb16191db638f875d07560e344c44093833632cc15b80928ed70c1c18f8147126e077a366c3b701d1167e3b5859f0eaa105c36686af158a2fcc0ce875508b21c9c2398bf48d9b105c3578bf917e6067415a860908b21b3444f476b8b3e105c14784ed09521d5435784b719a91abe2128389071a0e2c1d581df0d5e051a3b4c71f0eba0eac1c681df0e421abe18f83070d71167e36084170eaa33140ce829b0b3e250c26387fb1611167e1c6838f002e2ffa09bc047026d105e2cf84170d5e11bc24a805100f60a3c3b480b50ed51da6276828f008e02d43b4476b886e250a3b4c0031b1a1daa357c59f082e12543aa876904ca317c001807b051e1abc05a876b944e2b2c3968c048d5f1a3435747698b3e105c3b484950eaa1ce23b4c4950eaa0a3c3b480030d1a099462f86af016a2ffa3b4c3a7051e13b407d84950eaa099462f83ab18fa0df23b3ca23158e1cb45fe47558086011c51d474d96122c2c3938a988a630e440018d00882f1d34360859f051e02d429887d5062e105c088871917c62f7c50e838f18e914c63a685310b3d1d36360874c8e27000c6c6437f84c60dfa298c71300aa000c2768d8d1a020e34298474d9b421d165ef8739833a3312298c01717c512d625a85308e63004c0054727808e30ba351c0470d451c8602381468e27010c53b43378d020cda2cfc94309561c4c3908bdd12861254562804703ba1c9c02889810e6205042cf866a8e63011c519872d833604de34d81368e4f07745f981410cd6025453d47218a121c8427cc9430e3e0f1c21287f10eba13b4699841909f20ca435c472185e600fc09c8ac1185e2f7a389c7130e3b2f7403d8bf48e27126c389807b17ea125403d84250eee1c7c3f883ab1592301c59a80e9845e03a2389c71317ba23ec53b8c3f0bfa197a389cbdf00f62ff2385c69305ca0b8458046fb89ba1bea106c20d002d1c1e0ee85f48a2f145c65946878d0e32ca37dc3210d211bc626f85a28dcb09142ca44ff8a7e13fa349c0030d2e0e6462182b506b61512043c309010d181630282008d23077c33ac895099518f615a859d04ae0b640ba45ef89620e1c1e586928b4701242a2454f84c2153a2b3c171057a0a122abc8e90401153e0158b6289930e1c2ab881488e7308461585c909d2062c0ed8c85118214ca1eac03f0a8900ee26c8544805700ec01585ef16d6159c31e42e7875615e201dc5ef005600ec5b583d505ce2dac20384df0d210f5633a84df040208ec3548c810bf230741c683ab1af234e42da85c30b450b9e23c8b8285b70b6c14a42ab8092209a0d2c19d0dc906261ea8803099211ca015c5ef16a600ac2b38b6a805700ec2f78b530a9e12ac5b582e7034a062429f84e304123154015886083132db45b582e7052212a40fc84a1013a30846158b6916e20aac19081890b71069601d8b6d0b0e12ac0d246e18e4a0a5a2a7cb6b05ce2db41e68387093a0e342a787ac81ab0f5406a84728bdf17bc5b586c90495089e12782268d930e341c7801716e517be5b6803b0bde2d4c36486e1190a0eac5b7819d16d232ec41946e196d61b845b744f187a213c2370c19d16d22dc415a83211a211b260b6803a8b7316e46ac46c789be1ab2353c3b10ced06a626f81a88ceb2bc409dc391049500ee01d813b16d619d45bb46918bb22dca33ac40709be091c62f82fb15dd18f61bb8b6b16ae18f20d4c3b1035118f65b084df048e317c17d8aec827704ec5ba462b856a15be16d85b081ff072c39e80ff08ed04ee01d8b6b02762d8c5a9856796de2ddc2a98646827700ec5b18c7716d6159c173813a85572dc45b482ab14ca0c8461b8cb3140d159e5b58b530ace12b417386c7074e0b141d5856e85cf137c5bb413b96a62db409d82910fd60a4425081f918421b1c17382aa8277095409d82670fea2df412e866102f606245bb8b7116d20c841a94567845e1b845b644a1861212844a78580876b1b3437d83b48a170c24022806488f30e3c12542e780322992155cd6f16e10a1631e82aa807700ec5ba424b8c5615940a382e710ed00ee23c8b6316d61b2401d824b16d2142c00b838d12922dba125cb5b16aa0ec42b3403b8d922d4c25584e50cf619d4127822716d20ec435383b116e6281c441886f055e19840bd819709aa092c01d422789ca005c11387150ab615240198691050a3252364c5ef0d922d4a372c5eb11351b26364850b96de2da45b9819d056a142a364c0b5002e0a441c68b7912922dfa32ec2af104917be24d8b6c88f31b743728b7516c62dac5a9828d16de30fc32e86610d9217bc23c8b710ddb1ffc5b946e596ea1b745a98b6316de2db42e586e18eee2c5a36fc309028d1b76146867a8da3066c2b646c7940e2d4c6688b628d8b0e3400b46bb81e2065c4cc40e781ce1f5a10dc3b3043517c62c385f08ad300fc30444bb87620ae443f882288730e4c0bd8439097619742b48c1a8d5b) (q (ReplayFast.packedGroup 6 0x287c3468197052e019c157882514f113261c884c9008629e400c8a1f03361b745ed8a97056e1082264ccc50336287c00c806714f1123e2558b05044f012c2648c830c121aac24782271619132602580030d422c2c26486dd160519460208a788bdf0ecc27d45e1843a2c122e1c309028e0e344d783b886f30c8c024824b0006178427d86a105260de20bfc17f161514de1dc824a8707006c1c14029843a00a427ec2530a9d132619086d286eb16e434a837488e70adc00181c90d1a0eac4a28a9687f3012c17443c198a615121bac949128e20ca0ecc4e907f212c42f785bd071a0e6c0a381d9060e0dd2074c04b0e71028e34d894c8053028c01484730e41028e10e8ac30053011c239802905d2011c39c8a228067028c1e684c9079a1fa43e983868053044401981570052011c23980e906461a4439c84fb09ba0eac5fe8c8518021b340798b3281d311cc023821d041900a623984fd006600a402387390eee03a2014c7f1079a0f04014838681d32ccc60080e90a430eac0b044fd88e6011c3a24473893600ca1b3c46d0a6d0bae1b3834a80670bac56284fd006608741758be715a21ce45f985e1055e2b4422c86090db2148423981970e79148627d83ab0646356c5fa81dd0a42170c2bd44fd843a0bac56884fd0e1916e60ce89dc89fb00cc10e82eb17ce2b4430484590db22fe425584fb07560c8c08886cd09fa14fc6af81db0fea2cc447c80f289fb356c5fa81dd0ca21a8a07fc19701fd0bae01982eb043a13f4561804b0c121aac3678c3d0756321462744fd9586012c20486a715990fde26e8c3c85d700cc10e80470e7216b434b82eb09fa2fa45fe84fb07ee0eac6428c00890f0c9c0ee85b885d716b4350804705d616b435581110db62fb43a6870319c20eac59780f311f215ea175c3230bc2102424382eb052615923b3cbed19d22c123a6cbed008e2fbc2b98b048db7089c05a4033843a00cc36d8ad10e1b1ce45f946db8dba2f72019c0330db61c34390c11112261ce4563470d843a00cc56146db8dba2b02364c6ad14451ae614688208067087401986b907721f22360c48f17fd1ae6023820d8e722fa2019c6dd008e000c350826518be0e6462181730cbe2f6c36d84e517c20834247853f032e2f8c0bc81cb006508365f0848f0e7a2f8c157820c89fb000c35086db09f9192e0518a7e89fb30bc5f4420f802e120427284b10b7a083c092431d8096011c51e421d8c9623ec3258139063a192c10e884705e50c7618e821d07d2192c3b48aac863b08745c8864b084a087418e838b0fe22ab427e86af875603a45ce464b843a0c745ca45af92460e6210ec2530b5e04e410e831d16d916be2d788fb063a08741298b6c8b5f094c10e831d0b5e2db45328aab00821aba2d7c21d063a2db433c8b690a1213e2200c71f0d720efc1e585de863b094c18e43d3852a0a64157838d08010c7618e8b53063a0f4c360864b063a0f4c2d786c180a21e2c2378a068cf32da403d8b708b5f2da4555807b0d922dc423781dd140e18fc66b894287a70f4c2d786791a120c1c669831f16021b045cb43d38b5e0f4c33c8db719a519e618e85af16a50f4e2d7831d108e0ddc5568a6700820f4a2d7c2530b5e0c743608aef16de0e444a445af8b5e192e02a831d09da2da419c86e315dd16be129831d14ca094c2d7831d15560104001868d09da0a3c3648297056a335c25445af863a16bc02b8b6900ae01ec5b88aab007e0a3c617867b16dd16be18e825306ee13b41dc8aab14ca34042acc041000514ee42d82fa8a27243415b8c3a863b0ddc18e44b58c96095a24acb9100f62e621f4c043008e28da1e9c00309da167c680431d863a15621e2c2b70ef50c761f483c5043a044418e849505360a3c00c82cf030e070c02a84ed172e283415a819f0ef619ac365853b07a6076c29a851317320cfc25a80708a270ad428988510b5e1f5224ac31d0cf20fa218ec3e9078a015410e828f092a006425b84ed051e283415b84a901f60c743368c3b11a915061d887dd098f0e445794495878a015410e84b709da0a3c533860b0952363418e43e9878a12542a043c5843a2ab41f484c7043a13b40238051078a11bc50643e9843a2ab426386c1008e08740b9866b17222e5c03d846f17320fa45064679843a299c5cb860b056a1a3414b859f871a005c3364559843a2e522a0c21d1721131e3aa821d04ca18cc263866d14ce316457944c78a9a087467a8942806f02fc01b441780a20a3c005800d14410f1615b81b90c961f2a10ec4c7043a105c028878b08de23ec51042ef855e072c386882481031f5418b8080843b131c20b821d0d820bbc1c8828f003201441e24421901a1a121e2c78b0683252451142ef843a131c0288417051e00643c589f6843b08742768417098e1564177805109da0e441a0842112c213b41e283ab190910864b08051053613b408880470b5a1c843468307052e1fe418082b508420d441b48081001a1d9a1a0c6791a010bbe10e84ed082e131c2ac828f0f020d043a6421d89da105c263828f043a0ecc17784a901f601441c88437078b011c390864b03bd0bbe27684c7051e12a407d828f05de1dd210ec4c7082e1504276828f095203ec263821d166e0bbe0288d8d0b5a10da10ec4ed051e03ec26384ed045a091410e85770af216bc1e282ef0ff1) (ReplayFast.packedGroup 6 0x9c08f86170b662adc55a8ab9153e2ac426f822f0a4206022d9c027023e185c16a847d12ea16cc0c68ae28b67191c25084370aa628fa24ec6ad13e1009e01384b905bb1a442d1402b893a15d2013c02b004e168c036c4dd09be3062013c11f0d1600ac34882dd0b6608bc013806c85bb2e6416e8b9e804f02840138c728d23137426f8c088b6707e42b68c21033a063c5fe402b8b6600ac348869b89be303a348c11f0d1600ac30fc18d180100ae3bb868b023e187c0158d630eee01b60c68b32805700ac26f8c030a422762015c22f0a12061c16a828d053609742b685ad033a00ac31684a10dee01b230fc77708fa33cc0ce861f0a2a2d3a30fc19d0c3d1a2e14685a30cbb1364649428b874e26b41e3828b069d185e14687ea8bc3000c323432f85aa0cba2e7c4dd09be2eda2e1cb4d040116ce2d1839b89be2e7a197c4df15c90b7619281dd06a5047e130811e857b28942ff8a2a847f01140248a3a82d7079c0b7411f823e05ac55d411f8736047c1c4832f047d047e1cd828d0eee0e3412982bd05aa16cc58f8abb023e051c16e85448b670bc42a74575870e347415342bd85aa0af22b2c011121d152e26f8c0282d705ac5e04123872e048a21fc4df178d0af6024843e834f01140d3428b857a0a2a27cc07b09f1119e27384668a53012c6b644f18a5213c228fc2910ffd123e148800a88bf084c28f402982ee00a21fcc1d902c20bbe1dd82ee87ef2f0424f8bc487372aec3788bc6841b0e5c32741d9882a3742061c21d172502f610e8029172501de26e8b98806f2e54014c21d00ee030c129854f052200dc0148375017a06ac1fc8be8817b087403b80c304a6153c1ba8037008608340ec8b0880ef01dc10e80bd04a6153c148802907361ce4247804317b629e400c8b05143e05b42bf8bee817b0e6c10e80bd091e2f9a1cdc07707360874129854f005200dc5f4804b17be2c240b9866b03b20a440d5819b02da253460041d9809633a41848bff0d8a348a074c30900c901de01b821d04a6153c03b8b3301d22cba03bc07701860dd410e82530a9e00a401b8be900960a440ec8473035507665f4804b09e20fdc5fe8be900962c2467481d917fd030e22f80c289fb1ab4510439b817a00dc5f940c3817a08745f3407781860e6c27e80370052094c2a5856500ed159e11c86ff068a13a61f788a3078e18e203bcb35166608e437f8345055e0fbc1d583cd078e2ce403b8a51009a1c3c451863880ef13a418482950d0a01dc25c8b368acb1ddc2a5441d8806107227ec0c308bf087427e804b017a00dc386439b843a13f41cd80e901850e6e06184dd017a00dc1cd441d98460fbc3a382a68737012c5f98b3317be0f3c0508403070e0e341cc84cb18860c7c22f82a686872f9c5ed83118eee2cba061c567017a087401b802909fa04440618be717de13c459740c397ce2f6c5978291079e02841c38413083a0e3430b820d17da00fc021839b068629e418880c3003202ac50f81db0c7d11360228a7c841f13745ef86ff17f906ae53e8019144502f60d5820f091e02f2107c1ab041e02f42dc869519ed083e0d580bd0052087439c84fd00862f6c53c870f160a329c50f40bd817a159c10e857509f902f62b380370052087405e854f17be083c53e870f161218b45118391089a05ea05ec5830d5602f2036ca8700da11f454740bd97be02f43604519801a02fc4e841d5901a11620d5c5190aca08742d984fd009607540d586768acb14642b3821d1aa2252228cc519006e08742b2854b01aa123c599454b806e152a2b2cb2f01aa2f6a28cc5650a31159e01b821d17d115961c885650496159a2d9c40909f9159e1468037043a2fbc5f48617016a2fb22b2c037043a2f6c2a5c48f17bd14662f080371612123e10e825301d2153a06ac0d50b9d0d6e02584ca866320b41cc42ef878e159a14ec04505390b9669b89ad058a0cc2170c2e505c2219a107c0450b8500de129821d0a9e0d6c025803705220bbc37d8473041e123a264c017024a0e34030448f8fd62892107c03706b60bbc10e854f052200a400c804b0df61fac1078a7f180a346c585435b806e0bbc10e854f00520d6c148804314f200641bdca1f033617ac54b8787071a1a3c1c383ab0e210d6e10e82e9143e00dc10e854f052200a400c821d041e1d9c53c420f80061a341074037843a153c01b8be7009603fc02581731ab6080207fc0030d1a30e407f8cc485df1b74177433186620a141e6823f0826113c272801b803616ca177c03709362f7214ec0030d420c246e1894f028d098e53c82278c1609720d5c04b0c121a343508697081230f46be835a832b000c681411b85de1262033c9fd0032294201bc037043a153c0338c7d0f91019e2568263044d00de08d821d160a08742a7821d00522cbc1c886dd17b60ecc56b806712520abc0218a1f14f2003405f8019104a071433481ab006e1e9208dc21d0a9e123c08d819484c71024025826305f5046e10e854f0812012c1c88877060e0c240ea84ab0dba046a0eac8770c12159426586ab0d1a0a741bd411b94ee139408d8be3024a07542a54195843a153c2478029043a153c1c884c90012001c1468bdb00ce010c53c8929032a287a23dc7db1afe0ec415786a50a321bcc18f868a832b02fc12786730396065432e847a80cf0e441748609198a))) (q (q (ReplayFast.packedGroup 6 0xa3436a866b0cc60ea426f8d45160a2afc3ff82fc87531c145f8439d8b8e2a121afc25d0c060d7c2508b2f110a2fa2142c285004d0d7e528888503550d4e0138353050b0154273828486a709845dd826106a62be41af843f05390d7e129854f1a362f0c00b838d12150d4e01382610e1e29aa0ecc5cf1701073e0ec81ce850b009c19c867f05090ca634185bf0ea50c765e18a6b034e2be2188c54b17d10c3e1cd8b9285fb1e8c5f642858602149c436830f08360f8417e83bb1aa507660ec8027084e057c07c8285191e0e2216ec1b30a1d0afe4f285651419073e013805506720e8c6ca84a3078e038c208839d05fe114c696418f8582009c19c8d9506520f1c1b5413f97de04de6058a83034e2c3a08bc3f9004d04561d5870906a503e607c81608223139c1d140f9878e0eec01382bf050900ee6e1860b0d4100ae5f78a2918020db454140278eee00ec01580270536045433c403b805604545558261022a00ac58b82dd02da00ac5bb8b63031e2dd2015c77702da009c03d80f9159205b407c802700f62cd401580470076009c03d816d01f20984088804702e619ac5e08c0717fa2264512411182da03e4013807b166a009c03d816d01f211bc09f804714fe2c2c09681ce81f303e4550826101f2009c08883cf15762b3456389f10afe2a62088c2dd01f2009c23787550ea22b3a07cc047005603e401dc4af007503e607c804705ba1d4459d40f984c203e408886a3045e04dc600819f1451044616e831d004d03e6013826105ba00ac237800f0452045c26d8111044a095407c827906be065c1978bbf178a2f0c0918af8822f011c1ae8645027e011c08b85f315090a0e0208a6484a325dc10041158446009a04dc14700bf0104535402787520944015828d05e2009c141805f022a0c4202fc283004e026c5978beb04a6017a04dc09b0055017e02f8b6a85bb19bc0154283804e047e1308bba822b2fac1418bf0807700ec16b402b822a2ab4015811505ba047c1ed822300550f6e03d8ac909b61ab455589f108de1d542a2411f822a047c56742dd822a078e1308aba822b00ac0f182dd022a109c3f88b9c822b00ac0f182dd02290f3658c8653173904565ce87f108222e745a983cd07b616b408a42dd853600ac0f182dd07ea104c3bb8b18882712540c7c4db031d0fd60f1802b05ba08745cf418f845e07742e2818f0ae2199c1d58c810716100c2d342dd8056078c13084f9171e01ec5c687ed06b20b745a8842702be12041c442dd83c600ac27c8261171e01ec16e8b8c83c700ac0f183cf89ce12ac16b43298652229a0f1c02b03c60f3c1fa842700ae1fc43ac84d90c3d0fd603d816d180e30043938b74879f078c130802b079e109c3f88bc4879f2f145b183cd0fe216b4208868d07b615d20f1c02b023e09840f183cf084e057c02b8389060e1d641c684d90b010f3e08f826107ea0f3c0ab841318e62cca209c02b00f6067404e84db0eee2cd21fac777163d0f3e3bb8b3a878335ac3be85d283c701ec0f1831d050608bc2228bfc876b109c02b8758863b01ec6a7825d0b5a2d8c213815f07120c1c1c6806283c7300c2e58bc6823f13e4015c0271726009c0f1802b051a1fac130802700562fa43bb8027051a2eec0ce8b2f0ffe154c11783b517d900ae3bb80270056047c5d48aaf163609845c4831d02da2eaa18ec25305062eb208fc11f04a3009c0f1c16d17dd047e13080270056094c08f8ad515462af456d822f09b617fc12886ad07560e9c4f9411f804e2fac013811f1646104c5a5411f804e2fc41418bba8057009c2a7802b17522abc08f8bab079a11a208fcb1b04c22e2402fc22f0d4500ae2a7802704c20c740f18ad515b2047c1e68adb0056136c02f41e38a9e0a6c0f18b490ec611a20f1c0470b5a1a341e0802b079a305c5e9872d03ba1c9c51881e312f2305218ec261004e0f3c56a8aa3023e2af456d822f09b61b442ce89f3007e1ae418e43cf84c2009c1e783f488272d140ee809d0d5a0d4c0ce8a01063e26b45a143f5808e35142a243cf804e0f060148bba8753009c561434f871a287c6d28be8865f077426d853c85eb136c56742238caa057c213816105ae0e241e382f504450a0e117828285bb136c230428b808e2b0a08fcabd00522aba050c38b0d320e1a04dc3cf123a0282013c027013608a4145409b85ba2a8416e811f0136012c1298aaa81370b5416e809b0781047e013809b02da0d3c08f82dd065e08fc566880f045e065c2b6434f81360b74197854485bb0b7433780268143055c1e780a101de0e1c2098229035e0ea216ec09b05b90a2e1e7838718460fd44fa409b851a0bc4013403380be0a5a013c11f004e00a45568033004e094c0ab811f005231cc58c4033823e0b5401382530a9e04fc024835d190e026c01980291731026e0248325013500ce013811f006600a45564033804e047c019877700522c6416a82530a9e00a43578160804f05b401341158d1a15d2013c027155a009c5668115004e16cc1458777065e047c0c68aa48517045401385b3065e047c128c22f191215b208ac0270b66047c16a8251022a2adc5598ab9153e08bc29085fe822b16cc1458027023e0cbc16a84ad0d5a02740cb89f1074e26b416283c7022a0d3a145c027155a047c01385b3065e1ab416a828b13e116ce14687ff0eee) (ReplayFast.packedGroup 6 0x58c0838653022e050a083c3c1020e27bc19386be82872a7c08489fa822f1acc4f78143022d058e5028aa7033e0cba09bc13716b6058415b8a1108de089c53441618f4e251c019415f89ce0154196813f8bbe0c0209bc05509ce18a2094ca670247010c0734117879a2d4c3598aac820f0ae40cf8851020e2ed41c081f8820f041c084c32703ba151a083cab90b8a2ada07cc77b0401039e1cc81c918861eaa072c4df1455038e37f823907221f02056c3090d85028e2038dc2810f0e442fc4075871e0652036c04d088e112c68240278eee009a015c4dd1781009e0b6802b00da009c03a818f051a2324114813e80db00ac0c7807517de01d45ce8075010e028c0368c0f0d8e28a2051c49b0055021e03a8261178901b6013802b02c2063c1608075118e0b14172808700da2fba043c6e518ee093406d874a80db0a34015802702c219740c788c705de26b418f81171ba2153c201835a805701b403a8027051a021c46480a3005604e40f280ad020d028e013828d010e23240368075001e365c09f4087810e01b403a8c01161e28a459c8c0b173a0e5c650408780da009c043813918ee057c34080f8810f01d45f7806d00ea009c387813680db08a403a8b3900ea073c036802b00ea073c5f78027009a01d40368261178a070c084808700962e746008b0f145218b40518b75057603dc1c687ef07120fbc169812901c9028e6008b0f0c2a28a2043c07500da0e643078b0f173a300464e8a2880db08a4013870f039e01d41308bc5173a2fbc0148075010e0a343ff806c810f0a745414075804e0a340518075058212bc0b084a905de136411486e5010e10541c4838d049a09440b184d5048205ba043c027095e0a3425484d9031e23240f5826316d501d61428087014601d412981e50246038c105825d041207e43018c430de6039c5008b4315d634645a340e7845e083c15284bd17d1038e03a80a3004e0a34464825301ce038c14e8a5081c7028c013828d119201d4129828501ce048c04381770302038c1d5841d071506061178045057a0afc5d88a7c81c7009c14680a31192021c11780e2824708a40514075850a021c013828d014623241148075020e02b40918b6b041613d461e4123804e0a344648529030101d614280a3010e08a4013828d119213e40918b6b00ea28045a18aeb13722d1a03ac4f5045e05cc335820f00ea0a961d5834f070d01d60b986f908c612f403a420f9826225c5174123814608a4013828d1192083c09182f11ac9083e013828d014623242948285010e08a414d822f054a0eac37f838b070e308c201838d07de0a9c18f84cb09ba083c15e861514490a96117852901c6137415282bd034e116c51342bd93ee2c342888b08854b027c32540e3853a0bb422d80e2850b009c051800f0cde123c6cb803f03021514105c4ef1a890606073854482470a7452b8a410246296a073c4ef0d21038e52481811495021e013828d01462324071818f118e058417780e71776021c20a8389071a08341058b1e841b0114535420b95f2193c50a4087804e0a34464818f118e12bc25480e704522eec26c849b0a52021c5968b15149e2b9c1068b28810f021c105420d881a0e5c09a420b93c6290c1068a7281c7038c130828503ca2eea071c0a30416038c14282610452041c5dd80ad804e015419c80ad05510a160518027051a232410582610509038e1058027051a028c46484f901c60d4a142ca15177e0db4535420b804e028c2f4800f0cde365c5dd8027051a23241ce829d14d507ae25484d90a5215120f2c443078e0eec0138339039e0dac21381d998820e22083c2850141039e0a488cf03ca07ac0b740e38292093c0f2816e815b0a941a140a3815a028c0c780e303b20a343f5816107560af45cf8af3141a2c645cc822f01cd02b624d80a3804e041c37f83c703b208e41f782d306e201ec1a280e3015a18b4014820b014609342ea89d4841700a43168a2b0a2a287a083c1d901c6041c10580ad057b14841d486910d5a27f411782bc8417009c4bd8d97039e004c63b8443075a057a083c1d901c600a4056caf3141a2e5c2bf8b1881470fbc169848d078e0dcc01384330686082c1c4803f015a0e3405181db0c7e2cca071c1d904c2038c24d802702c20bbc340818f051a1fac50a8b1f17762f1c1e08bc10b8a1fb457c80f702e6041c1fb82df100d0d0e274802685db27ac0c089e881c7038c111c2611709038e0ec82ed004e25ec19c8161044622bc24680e285db0bb41308b1e85db07641768343004e047c1ce825d0cc209846648bbe873b10fc44e86908687098450a42ed83b2094c2a7802705da0d0c44e8353942a2efc535836d17750d0e1a18a2514fe2ff41b68bea86870d0c26e811e868708042fb85fd14f10bb6013804d0ace047c02582ed144a2ff42f68b0a85db047c26e82010c262a745f48a1f193a2c120ecc0270e1e0d4c1a1818f1a6e0e9c4d683ab05ca0c7c1ce81d914ce2e4c58c8b99173e0c24022822f05da22e43eb439d874e009c17283ab1a6e1c3c0c7828d073a0ea432e84a087532fc4597835f17d50e765428a5114fe0d7e11785fe86870d4c013870f050a0d0c5338b93008a0c24013829d09ba2e643998238868700a414280270e1e00541bb828d05360d7c188839d1ac60d0a1cec22f004e1c3c1428029073a)) (q (ReplayFast.packedGroup 6 0x113e584813b17e5112e5428041159d08c66d68a80826f0cfc3a78071046204da1c0c38105a50e7e02a8d5486c3109415e42f993be0be2051cb1101462c1217cc2f9073e0c4c1b04445960601ec58544439622137c582443388060c1c2f2441d867e0ca21ffc2b507fd10565838a210ad62fda16cc4eb0fc502ee01f8a0716d60b6405d4413871e05a2206c4eb1b610ffe15b8a2287f3183411f43f783ae138c29f886087eb2fb414e8a8087df00fc65243e9871e0ad439d89950d1a0c7c6d9860887b73494342411d856a17246428577075615f408e43d183e2054c05341b584f606d21e7c04b17250e6e0ed880a8707148c2948b6a847f08fc3288ac2826b011409a428385060e0a118c493046103e601380f886b70134682420d841a2eea141c047050501b6006806c8517012c14541178c16032a061caad022e2e541308b8501862e4416284b906b608745c981170cda092a1adc35b061e0f3c2a2435b81860d6a0c1c4eb01f5030e08b82610736060c061822286f31a3439d40c386f2030c1cd43cf80922e4a1cdc29b022e09845ca839b05aa0344094439b97260c8c0248497173d0ab619d853f095613ac29c873d07f61cdc2ef8d4708cd045e0138b9104c20e6c156802305222e4c02487eb022e2e5a1cdc26100460f44013829107360f3a1e8c2610046009c14881b1079f1fac09443cd89be06c211ec4e70769006e212875d09da006c38f406180c208f21e3cd2f02e50cae1958ccc87830a3c3ff8b0c877702ac5b843b79ac62cba1d6c69b17dd03960728a1e81971a3434b80ca87530ecc4da43a794f2137453f42f585ea2b221cec04716d90e0e3aa8aaa87031ffc5f641b1864606c206bc04101ad0df607d8bf286e72a1426d8a7e86e3015c147873086df0adc33f827d063e0c1c3c1436d80820bb216cc4d902d9095e16c825681670aec0d08041016616ba1b5c04700e90d7e020807486b7045424a4353808229ea1a7c85305420adc5124343864217d205ac29101690cf66a08b34865f303426d8c04865b04545d442ff82960302177c04305db0adc25a81b885cb04545db4025804a365a16fc8b317bd0b4e3488d44858b04545cc42bf810e2c0a154cb03010e2f9201ac0bf001a00d20f7c28f0e9106461ff81f8804b015419f81ef004a1d3a055c4db16ed0096055802503210a9e259827b0a0109462188055090a0cf44bf41dd9b960e2208ac115004e14240ef4115972a0aa42848115043a088a0c4c25316a505a62d68908822b2e540b4826103d6077c5798b9f155a2e140ee839100660abc08a84bf173a0eac2bd82a704d6221a08ac391022a12fa06ac18901a905a60b481df04a22e4a156c21d17090aa6579813b1725094619c82ad05520eac1578af30dd62e520efc023172104de09b85da83ab0a4444941b1809219d427d4195876e0d7a0c1c0371715008e0118b98820f0ad40b040238046041c0c18b9309ba0c8414886bf0cf62e5a0c1c1390e3e0bcc55683ab007e035a083c1eb020e2ab419386bf172e07e41308489090e2e12083c02303d6041c5c983210522065400c818314cd06560f581950045041e0f5829b05aa09840688106832b28340b6c2b702c1006e1c1801b089e31ba07cc38911620e2a05dc2b701f1008e5cc8b95004602ec58c83b30c922c641d9829b172605b45c28129043a07ac5cf8289173606541428b9c832b0ecc1af416d95e62b740d88b9680472e54011816982762bca011cb930536008c1308b85025208741314023817611bc5338169170a08740f58af30722008c1284169973a0ec405d846f14ce06c45cb816916a6010c400416984a607ac0b640d7864e077a011c6b100ae0a6c5ce83b106fa1a946158195155a052c07680f30206008c06b83d68183015c684842b0f7d02ee5cc8b9501762c6450684c712d902ee50680bb064205a465940bb941a2e545c980c116a602ec15f8a6681772e4c1478a0d056e010c30582c50d1a2e141f381d51736360c07d80ba857f2bcc3ea886d08060c7c15f42c588b2072430882c187560b02060cb93141a094c0f582610d0e0a3c18f8327155a32dc060801285831aec0c9428799a6342418f830710cd03060a582870a0e030429742bf8a7632ca118c36f0462141a15ec3d107150a962f38a668547011453342858b0e0592131c5f102c909461138b5284730c9c3834195864e252a094c19502522e845c3821d174a136c24a412982522e4a0cfc19f097504a60948194841713641c88995052e0c7c34685690dc504a6105828f0ffe04a2117c541173904a61058129172a2e5c33682b50fba0eac1d880b91739083e021826482532e5c15a84d9076a2d4c0738129008e11c4556420b970a08740f5cb9f09b62e620cac107032a2e842848494832b041c0ca8b9283cb01546bd41cf89d601444e387590cfa0f820cacb97170a0654556874f060e16c20cac4eb199e211c3144181864e011c12b4107820e06045cb418f8296373c4084181972205b657982b502c70e44019413792d2141a083cb93020e2e5409b8b9082870bfc18f82a2826f2e5c213810987160eac2678388820f2e4c5c88b95170a04dc0838ab316ba011c08b8bb2820f2e5c0848106822f0ad4073410988de0ad40848aa714c20c9c3a0846a82130fa40734107843a070c1678107157204245094107843a) (ReplayFast.packedGroup 6 0x31c03e40af868a02ba0a2c1d105ba07d2091c62b17e5045e15b869305c215ba089c04f017e0d1c0a840f98ab6135a03fc04d00fd034e37e8cfc80df13941488072807b08a401e405b94ee010c5b4403d80b601bc01e822501a6016a01ec05b096603e4008822502aa00f433280f903ae203c00884b300b6061c4658221043e325c18381130ce600fc0a340f980b603e427284b3022e36e207cc0f9007a1994089838300061a342a283a70dbe0a5c50f82bb17d1044e129805a81f3016c2598113002208940aa8113101e08940eb801100b612cc23e803d0cca13940c388cb04f2150c10f8213054e1774183812301f2094c339803f0d85044e02d84b30226099408bc24f000e08940da411380b60514259847d007a1994091811704a60e0c36f811282ab093c0da4145896604bc003824f044a06d40ae40d3849e034a0a1c66501b1048e5fc8bf317ee1244510411793ca29dc5408a7d033e2a0a07cc0f913ed044e5828bed17de15cc5ed40f9961a2c0c587819f1611039e12e85450c1601145b5405b8a36016a06cc4f300c6151420188ea8177018c4e484f2814313ac09b80710e9e055422387f304a1016e114803d01ce2f9c582839117e2016c00880a101762f6c1468c350dee2b0c0b48b6a8177028402d80e717da2c145f8803d17ce02ec26c82d30966203c0eb83f7032e21845f485350bae0ad41ed40bb8a8a176401f840b16d62604126822508c5028602d801101ce00f45f38b0507222fc450f80a117b630d456181690dae2daa050c0e717da00f45f38b0517e20adc2b5887105a62dac12684b3044a02840b7405b81ce2fb401e8be701f2003c02d8bdb07de01d202dc0f9001e039c53c803d17ce12cc5f68b0500b60b4c06c8383047e044c05d8be882270e440a28add02130eac3068b2e81b30e441cc8c430e36116c1578d8680b70e442a2825d0b5218dc02d80d881f300f40738be717e212cc5f68b05143e03e4169810908fa2f6a084c391056e25b46608d8f10e22cbc34683ab16d60fe400140f9943e2fb401e8be7160a15ac3028bda81cf08a4073803d0cca092a073c03d1a922fdc0738a7b160e2fdc0eb801101f216a4100830707e2126456240f9882a2f7461a8d2f0a89039e01e8109160d02ae2058b6a807b00f4129803d047a009c0558d7517b603e414e8a7681a712cc06940ab807a08f407c80ab04520bf41fa40ab807a153407380ab01f2045c1698112822f0a44178411382c20ad45848a7d17d2042618485a88157153401e80ab01cf0ed4213805709b20e2c5ea83ab0d02050a055c0f905221fac16980e7001e02ac100869506b205b412d8309143d039e01e80bb895e089412681b4815729142b589e48143074c38b403d81f2009c05d800f045200f45328b6915de2dcc1cb80a116de0ad40558b6b1b2e039a055c5290dbd028605d803d01f2003c14884af01422dac6cb888105062dc409180ab0a8902861148b7315de069c532403d81f202ec114800f004e00f453b8b0317c60e5c68b890b0c662f6c2178d97158100f607c80bb045202845868a810366010c01e82b517fd028605080f90176044c08b810903022c241a78b04822f048c1c18b05007a29e2089c0a101f202ec007811302fe045c0c0c1c7041d05fe53c8a7d1b2e0ad4073c28301cd044e05080f90176003c14884af0226010c01e8b11160a22043a88b0a822729e46cb888105060dcc61e40a181f202ec114852901422c345408309007a01945ff40a181f214a405d80a1022604241848627022f045c584410994fa0ad4084411385220994089803d0df62c2a089c6fb14fd028607c852905aa02ec11480a10756044c0bf83090c4e2c443af8b0882ff2a143af8a7c822703e429487af02260c2401e817e82272a142208a7e807b06ec01e811282470a442768db881a705bc13d82dc807b072c096820f03660d7431982af0c3200f406940bb81f2009c05d812316d22bbc503818104522dca0c0c2b719821a14615871107561c7c1c180e68247009c0ee80f90246060415b8281036608a458641b38086083c0d981c8850308a454041818452289a091c0bb01f206041ff8123021329f408480e7084a0e0a0d9c63307560a020c0c0bb01f20a4413281b3056e048c53f818101ce28ec09c8382836727944fb804303650d3e2128108850304b41c3838d01b109962578c828177009c14880bb16d2281c15b816105e20eea05dc027017607760ee822917c5077601380f914ee010c5818265038f18cc68b40bb81f2071c28481dd0a52114c05d41dd838e1d442398a2a838f03e414881c700860bc453f41c788e60a4451280e70fd60ffa0d9c00304ca1a343198d171982279205dc0bb02da010c4f240f98022243c18d81c7045206cc27884b3101e075c0db846303ba093c07c41b3838e203c0db81b302de06ec114824f0779096e14c8295071a0a0415b834f143d071e148825b079608940c3825504f2071c40743cb852200446dc84d907aa123a0abc26708c503e6148801902ae028407c83cb077e13341d0808483bb1eec0ee40f981f2009c39580a081f30e2462580f8877b0284013827708d61cac23083bd08d111ae13b838918960fb407c846108d316640b2446382de074416e44618ba2222a22dc6df19de0a5a113ca77044e2da2229c3bb00860dca1a9c3531589)))) (q (q (ReplayFast.packedGroup 6 0x7ac061808b15e50076072828f00ca007407f828f024e015c02a815f07820e440b387ff181a05a45654167851e1bb2093c28f09b2049c1c88d0102be022c06b846f046218220afc4d906aa0cba093cb0d01ae04b207fc1670ffe289a00ec0e5003a0194093816700f62874032838f09b2252451180ff007e3634486866118ce0ab2093c1270302057c237818f0896136401f8d8d0cc20e3c0be81cb033e21dc303830700ba16d404f8504833f0e3c26c84030b420c0c46f83070c45063e0c08509071e0b54304837f028e1aac34686ef08761c0c1f383950aa20ebc15886b511be168435b418189b20fa406880b0824f13640938d7108de0e8c1b9835f05e904b658584db1621049e03d811b0a120e3c26c815f158205a433c80571b1a000c020846f14ed039603280e5024e35d422182d3051a1ffc17e803d01c623144ba836b0006153c37b823e824f00f4187811917e2049c1d68b05072204b44a48310825b0e44169853f025a065c08182fd0e5e1f42096c2d30a7e12ac29c84d30f9e15f415784c305f9049e22183b105a60e442c2847b0621046609d84428207103c0bd85a10aa9035e14787fe818f12ac16c40b197fa136c601406584c20192045c4d903c90196045801d142a035c0328bbd00f62ee40588abb05aa0a3c4be8509018e00fc0288daf14d616b4346810302d2051c14b837f09c20c3418582b3080a11fa081c38f0ffe2f0a077c3a91232060c5e340c789b211bc02f853115f1019603d8bb901622aec14784d900ca0c1c13e8b630b5a1fac0658bbe80cb11bc03d8bb901622aec147805f00ca1fac5df40b180aa1d3c038833f060e049c5de842708362be45b1847114d604b40638b63008618e40588330818f01c42138b6308e229ac0218af9025a106c063842508061d3c183807b17720efc08180ef027a04643218c4311360f4c5df858b0839049e02a84d9024d035e5dd80d7177a10fc074c1830495035e5dd843f01160a440138bb90fd62efc06b8d3b00de18f406140d78522285400c8bbb041a009c5dc808b05221fac5df80e914d5022e50a8bc109ba2eec6a7808b177a009c2b0842517722d8c3ea8a6b0086060406b8aba83032ef40138bb9084a060206bc0d707561c7a0c1c38d071e005e00b8bc281170ddc5e084dd17760a3c6a783b90116365c55d818317720c9c4ca82b5031319ec5df418389ba2eec1bb83b91a061ac45b18d970b5a2aea045cd4f06ee2f041dc84dd17761364002800d1a0229ac04585591575022e5e084dd1776136457c80050dc60c7c0068a6b1a9e0ddc1dc8d01073e2ee4045860b163e0bfc5b1418180aa1c043b58d3c82ff167c1254171888610e417e4155807a2bca0a1c33b00ae108c1394037807a00da08ec03d00522e5a08dc03d172200a45f241178606241c180410998d20c0a080c27704da09bc18a80a9111615ec2c4836681cf086428c40b984fe084c28c4095812a2aa40208a62812b010c0de404d8202013408b809501722f6c16684eb04ba03642a98cfe8173028c14784eb00a2039c0c1812308de1b22051c18d17d2028c2c38d5105ce12fa051c03d17da0a241d580b8812b028c5ed8a7704021aa404a8ac100e2100c17d8b028147028c14784eb01ce060c0c68cdd01b1039e1bb8142814700a453c8201187a039c0c6869f0d5208fc5f4810917da161c08d83910145046e01982af1b2504261448ce10211045e080804d005200f408d811717b62f742cb81cf18ed045e08b828f09d6014408e81cf06fa048e0ce8cbf19990476166805109d6047416689c7007a165c22e838d06ea335c0318ccf060e1d3c21b411b8202046c5ed8bdd0b2e089a08dc101009a045c166811b040217f404f411b859a13ac08d8b6d00ae04763148cd482370b342cb837519ad045e5f3829106ea1fac5f44101809a040408b853f00520aa408d87cf0fa2065c15785eb05b5046e63e824a822f04040268117007a0b5408e84ab0a7e18c41648bdd023605543e787d1009634bc0cb82af058e153c2f5829502260c1c199817082372fdc2a28d2f19da046a08ec4ab0c6213f208bc101095618c42f38a7a820301340808377031a113a080c04d0202045c08e812317b904761488019023a2f7c560819d0092331208ec37503622b1a08bc62d01390406026811702022fcc2858a7a820304040ce829d14f9045e53b829d17b9040666283750899013601e8187009a04a45c9828f031d01360c0804d007a05fc5c881010b9204742ec8116823b10240c44101807a030c2fb8b5302020b8c58c41179736161c2bb404d8302067c01e8b971722013401e81171419013601e8b97018601340068319034e320c08e8197104a00d44d38429133e0ff20d3cb970186085c2fb8b1902022d4a0cfc03d172e2e4453382a301d1060601e8187030204a40c0803d172a00f4148818f896e2e4c2448880830300f40c08b95007a05b45c84181807a05fc5ca803d01860a4400c8a0c82ff00f4152411b84ba19842c08235060e046a0afc38f00aa10320aec03d030e070c1678760820304040c7415580061a5c29f87d10f9e0abc0cb829f1b361b9a0a8c0f30c1a054c12a406d886a01b4089842c8203013405f815d02a204040aa415d83e209a20aac25502de07a43d9415185a21ca412a40ab880e02aa063c05502be1044233407d82e2) (q (ReplayFast.packedGroup 6 0x5c00e8021004e35c426c83010606026418f83e119520efc4a24021802e001400e84d900420c1c18982611a9e00f40f5819b00d635c4293801f086101ae00e82b708420a52010c0171a96001400e84d906020c0c4688109063e35c422483c51952197c1c7832f096214140e5802100af09846a74021803a00f442a81ea803f0cd42dd401784c2007c05e8017007e015c18f82f7024a2f0c0358bbd004e1d741c6802080d70e3c03a802080af02f400b803f003e10045de80bd09922f0c1c7837f0866051a00bc0bd09b20bcc5de805706020c141838403121a235c1c6801680af02f41798bbd063e015c2de8bc300d60ce41c7802080d702f402b85bd178600145b182f3177a13646cf871280af001405e805716c60bcc5de801f09b201ac5358043010a0cd406a8d330f72182c0928d8d1785021600e84d905da2ee2035c01f000a0c5c39a810d0a0612ac0668cad0109015e05e800500f601ac3a7808d00d61d3c02b406b80d6015402bc51b00ad01ae00e80bd062e01ec147800509b2320c04f8b6305de2ee2010c01d19522ee200fc2610042007c02a80578186007405e805100aa0a3c5358abb0166062200fc01f00ae01aa046c01d09b20232035c2f304c21f54201800500d502365b18bb91b3e0bb2035c0bd177a2d8c1dc8d9f06fd015e05e82f304c221b419c8bbd17720ee4037401f803e0086127822504f5007e147801d002a1cc2002c01d002a007c0108d0d000a0dc2010c08d003e015c00e82610042050c03581970342066c5df84d9095614fc39e84d1055a0fec09f406b8182072c00e808d02f2197c00f802100f6026c02b84d900d60f14560406b8182072c00e808d02f2197c00f802100f6015c13084d900d60f145dc406b8182072c04681790042007c26c806b062e02bc3ea406b803e008406081cb011a00740bc865b1842197c30d8611185601ec074830700d6024c53b40e9803e008406081cb011a05e402b84d9060602be13e840300f6142432f86a90cb630843088c2b003a024c5ee82fb0889008604d808d003a098406081cb05ea353c42a865b185618446108021012635c2010c01d04c2353c046819b0182072c42a865b0c22007c17c80b1004203d407883c30595008600e82bb0041026e00f82610246353c394860d01360fcc1658d708137007404680c10396215432d8c2b07362192046c01f000a0984061812303d602f46da809a803f00140748127005200740cd80c10396215432d8c210316184461586610cbe13640b9803f015e25d4046801f01260aec6ba8311051a009c07d8d49118a0bf2057c127003a066c06081cb10aa196c610818b03b630ac01482d30296202c0578d74824f09840a040c1800a0304129812703d600741308d4f09b20ed46a5812f01620be46b882b7041604b2097c01d03360aec2fd83910259049e00280c100ae0a3c00e84d90246030c13083b5024e1fac097832b177d04be00e84d90f11049e14787ff00f600745dc8bdd17c6049c0cd838f057617ea093c4d91a5212a2091c01d002a11c409b40c18182094c169402b80562eea060c005018203a6129830e8183094c00e82610262066c060828d004e03543ff8d4902e20eb2060c01d04c204c40cd8d75018235240748477060e0adc6dd40e9803a35d418882b9033600540ae87ff05fa32fc1bc40c184c204c43d7812280a72efc36e8bb8809f34ec5dd400584a6013c029800505a607b40b5404f81d2013c029831b000a12cc26c842b19a603042d5814b029a049c16b8350824f079c10340e980a6013c18d84d901d204bc013807b07460bd41b9812d024e352a097c31b09b235c453b8b030a120094560804101960ed438e40e980a6013c18d801d09b20dbc0748a7b1a9600941b68ac481d3007418d84d905da01bc1c8812d148a00946d5406f803a13642894053809e00f400e801509b2014c18d806f00f604dc5dc8abb00be0bb204dc01d050e2ee2037c0530636007401e8d4f0ac234241838bbd050e060c5dc8db501362aea029c03d026201bc5de80e91775013e00484d900e500160a4812f009e001425988b70396014c02b803d15762eec535801d061206b2097c241007a203c0b38193003a005413f827715f229ac0b48d4f03ea334c060812f063e04f43108aba82d3007400a84d900f604dc5dc8abb06de017c0658bbc82cf00f40c9814184a604c621f8bba825f176c47a87b282530adc12b81b8824f0104065c4d90a6102f601e821c80cb07641c4838b1896106200ec065007a007401480cb095602f426e8b99101205fc5ca40bd80ca00f405e801c8197019400e803d043a00a45c980cb00ca007401e80291722009c0bf80368197019400e811d0052061c14d803d0e1604a200ec065007a007401380cb061e03fe6ba80ff02470dd418840ff8f5e0b4a065c01d0196136425587e2819700740138065007a13641da80e501fe030c5c88b9716a611c409880ca81ff007407f8a2309b21f8c67983b516de11bc53e8ce9161103fe26c801d00ca03943f18509076a009c148803d01fe19e43ff85b90bfa05cc53b804708e210da07fc19d09b20ad406586010c061b2c0a084c50d7a371a072c0b1004e35c401e837503d5022e26c8122803b019400e8d4917f6352c26d871d051e00f45ca81ef0cca252466a812e803b019401e80e5003a) (ReplayFast.packedGroup 6 0xa3c0068253024205bc1ad807f06c60d241d084f70a5a041429281c50b1e0f642bc4039894e0a441308009051e0034126803904fe07cc0fa8253022601b4038806b06b604ac1d084f702960294082852b07c600d2035c24d04c209fc0f981f502260024099806a80e30934130827f03e607d408980bf001200340418ca308aa01ae090807d020a117c01a4039849a05bc004800d04260324108803901060abc183806a80df00142ab406b800a1302032c00503f1017e002864c80af00141ea4053800a0802023c0050b0223bc279403780a60b5401b8047004e0a4456087eb15921bec11f86f71225014e0238053012e2b0a029cac309ce0ed41418012808f098455d8005007a1274061403783c6009c560803d01860dd4563402b800a1962010c0050bed007e01384250eba1c7c1e48065188231bc6168336803b00140834017807a00a406140138a8a00161308017000a0b54009802b1772009c25c8bbd178611e400240178042001601b801704c2004c00f8053000a00fc0c1806e800b00dc00e82b7002e0a3c00f804700a6320c2588261002600143f580030b261a34594873b164d014e00b804704c201ec0098bb904c2004c5de801d002e1db400fc01704c2004c00e801f006e014c2398bbc806f005c023826100f600da029c053003a005c130801f056e164a029c26100bd011e009805704c2004c00b8253003a011c5de8027027223ec04a84731771011e0098047003a005c1298b6300be01ac01f805500a2000c22c80c3157629ac3558611115203bc029406b8026094c5b1805f003a005c00984d9030625b4680890d1772000c19c8d9e80bf004c0028b1e808f005c259828f1a55005e1308016806f004c5dc401f8026353c03d800509b22c7c5dc803716c6011c02f8abb067e01c433f8403003e2ef2023c01309b221b418b87d5063e09f42018869177900de00980431b3e11c4535401f8026001400e8b1f15ee2ee200bcbbb0027005c00f80290886004c01b801f0052005c54c8b03025a007c02a80170abe022c5844013802e00145748047003a007c00b84d9076a004c5774047802e00dc581801f003a2c1c1d980d10c3a2c2201bc01f0052005c03d812c803f055400bc03d002e045400f807703d602f45d4401f802e007c01e801d006e0c3c2cd8047004e1ebc129811b023a153c1e780d2808f00f400b801f006e2e4c09d8b94806f030c08a801d08e201c43a7849514ce0c1c0dc8cbd00862e542138b52803f00f40028b18802f005c002804700520cf400f828f003a066c5988b3b006e1ffc59b4047803e0a3c00b801d033600a40238d4b00f61ffc5ee845117ed011e00e80f7033607ec00f828f0052057c00e80f7033607ec00f828f00f61ffc5f1821b01a22ffa01bc3930205007e00b80291a92007c09d8bf0803f00a400f8d75051a005c6a4801d0336001426f83b701ee07ec1c0401f8052005c6a4801d000a32f41db40178052009c07f80d10052039426c83b5052200a401e87ff18ed004e02382e8800b007c009811f000a004c00f8b6b160a007400b803d172600a45f880371ae6009c5f380ab0722038c145837e806f00f45c980290f0e1a3c1cc871105160eac0a8401f89be007c0138261004a008601082e10039009608d8bb8804304a400e401f8026007c08c8537003f004c6a48261006e2ef200bc013002e098401540178026061c01e80170042004c002803d09be153c00f82e4804300f4009832d00520b4a00fc04b05d2007200bc02b00520b12009c01300aa00fc00b828f000a007400f802700f6352c1dd82f5004209840618d4f0e5a3024209815e8043007c26c84b305ad007e1308013007e007400f803d17722be415b86e103920e341c883ab070e2ef200fc01300aa030c00f80171a9e004c028800516c629ac57c8ce901ae2f0a00fc01300aa030c00e803f05d1004e00f801300421364181800504c2100c180831f0e9e01ec284801d00ea0c6c0618025010a011c1ce867900d62bba042c01d158a2b0454c806b856e1572012c08d004a01ac00e4075803e004c01084d9000a098403d874f06020c7c00e85090506023401e80c3004a01ae065851717b9009600e84d905da1112010c01f00261d3c06783bf09b20c0419d8005035e0562009c01d003e005c0028015060e0c5c03580a1004a075401082b7052a1a34009803d16c6182c535402180d6007c00b801d002a0c5c05080c7060e01ec00280210d1a016c001406b862e0c1c00f807b002e001426c828300d601d45ee800302ea051c34682af071a00846c9873d0dea09242868595107a120c1c28271065101d618b800505060c1c0dc801c80d7005c00f8313060e001400e84d906ee01ac03a8867063e0c1466c875280eb12ac00e831700f60c4c183828f09b22b0453b81ad0396170427f406b803e0c5c0028283060e00740dc807b0e4a008616f801c803f005c002801d00420bd40358d71003e0eec02380030d1a01d418385df1166277c0584075802e01ac6b880271a9600141dd84d9003a008417a8047002a007c18181090806122c33b83ab021e0562035c01d002e001426c806b06020c7c659869700ea09840f587891a9d01d618d807480d7007415b8017000a0212010c017000a007401080271ae20adc0358085860e0c5c14a868d00eb0eec305837280d7))) (q (q (ReplayFast.packedGroup 6 0x11400a8a250b8a127c0258259039a10f2022c01f009e195c01b8239013228945f5800d0087009c2738051062e21b411e811706d2020201dc03b14fa011401e803b172e29f45b7804300ed011601e8b97047a021c5f4403b8076034405c403b807a007c3d780230036011401d822d048602c404c8087006e2a1453f8a830e520654528403b808a09343d7823d0076036c00d82850e2a152401e801f0f5e008c00d8093009e026404382af0cae00dc5428a7f1506135c06283430166076c3e34045849a1ebc11e803b01b6007c00d8bf117d60114142871517de152424f809308060abc07c8388808b08f412687af0076036c01e801f095608b41228233012500ee01e818700ea00f400f80230076279453f83210a2d00ee01e801f00460114184879f144900e600f84ab1306024a00fc039007a009c5c8803b14ee021c5ed823d003d00ee0138039007a2e440428a1d002a00dc03e8b69047a01b45ed403984c200e200fc05b0025006e272829100e602ec052805904c2094c014801b0152007c01d8087177500ee27280270e3e1d741f6838d00c20f7a00fc0a500520984129803b027207bc00f403b8a9e2eec184803b08060e241c685cd053100ee01d8bba803700a4052826100361bd415e8361071a100c0458bba8037098405280890052021c00d8bba811300a41308253004e0a443f5808916ca153c5b3802d071a1d72044c02904c202d45e182910fd602940138053010e18d45dd8d170eba0e340448afb056a2bfa052c0a50177094c06181390176153a052c2610052094c052854f11f6298a05dc3cf0025015e02b800a81730e0c00940b7811a02640438a15006e005453540b3804e16442ad83870712107c1ef4075804e2eec5ed837b17250126024802908de2fc2024c0150052012401b8ae08093012403a40b18b1a0592022c0450df502be402826b0c760e2a00bc0170ead02b629a8096800700c41a98002815709d4418838881532d8c0218a6a814f0ecc03840a58062160c0098bbb007e0bca051cbb900a60d642eb8af88033028c088801881472be402c820d015a2eea002c0050319028600285e6813f0014070409d800a02ea04dc00501b1026600281b0812f00140c84095800a170a049c00502c102460028486811b00140b64033800a00ca045c005026900ee002803a8113001411a4087800a1282042c0050d59020e002809c80ff00146e14063800a018a016c005005901f60028cce80f700142c04079800a13ca038c005097d01ae0028246809f001411d404b800a1692020c0050a3900e60138bb8806b00140b1400180021bda018c00504b900be002856a80332aec0208012802b000400c4009801a002c000c015051e1294146829104c200e40bb803d001209dc11b81b7048622d41158035074a2374122800115761dc439f87650f52080c1f581a30ce2190403580fc801300e401e829104c20a34253828f009e01fc00483dd01be012c55d802f11a609b401881fd08ea01f2018c28d094e0a3c3cd853300f500be01c803d052209840258abb051a013c00480df07ba2c7c252800d0eb601c43cd80910e461dfc06e8743006200bc3c681850d1201e43d282930f2d01c6146828f00961ff4148804f00120f741308039007a037c3ad8b1f0efe03740858742809701fc13380bf01120a34027829104c200e401e800901be0f7402c801518a21dcc04385090109002603f804f001201c405f8083014e053c025408380e202fc03f804f00720a34004828f03e209bc08080830af606ec65781c1104901f6317834a80e300e401e829104c22aec147828d009e2c7c035cbbd177217bc5dd404f894a00e42318039007a0984038806b051e013c009406b817e054c079806b07e603b2038c00900e202fc03e83d100ff00e4252846280fb01c4041808504ce129401c8261028901c601c803d04c20a341478abb011a022c0fe81f700f601c43b7807d00fe0aac5e3408b807212940458463051a129c14785d10af614cc29681bf05d5023601c84a5049e118a045c4a502ae00e2043c291051a0f7406f87230efe081405b825f03c21892042c28d051e07f405f8caf0012003405384750692124c1b183650e321ecc334408384c2002400680bf18a202a413681f5042a141c05c407f869a2f3203ec46517a101ee03d8bc9064a2f3203dc32706462f4203ac005187901ae148828d001202a4079846d07ad012e148828d001202fc053815b03fd00e6035828f0072153c1488075172a00a4147829117ce2fec02585e080eb00e4147854f004201d203bc0050b3901d601c806b051e153c5c9828f051a2f6c0148075000a2fc42db8bee80eb001414780a280d70a3c01c854f00420a3c08f4039800a01ac14782610072013c2a2407185222ef201cc00500d6030c01c828d051e01c418f807500ee2f6c193818d17d61a0c5f44077863e0a34192832317c20014146818d0d062f7a03ac005063e0a341478ac315820c840c68ac90d062b1a038c06b002e0a44147807115862b145678087153101c6002806b01860a4414684a5051e01b45f38bdb1b8e08245f481f918aa30ac0bd829f1296065c1578bef09aa20742f1406d800a168a035c0390012003405f87b3014e01ac13f812101ce204a026c005009901ae01c8009017e029c0a78c5108ea1ecc2538291051a) (ReplayFast.packedGroup 5 0x88a002c007003e001400180010012088c06181df002a365c5c9801d009a2e72004c261007a0014009803f00160024147820c800f0a3402b8005801a000408a8b99000a001c3f5400d800a0044007888d007a000c57c8a1514d6006400f802f01d500160018001000a00f45cb8af3072200d403782b5003d00160008223001e09840018bbf15f228541c88094800700340008b95007a09845de4001802609840108001000600140688b08800700040018391007e006a000c0010007003400b8003001a005c53d8023001a01541308021002e29ec0688bf3033a331427383a3003e0694666805d1159008e0508be6802f005c01380250046158c02c8261004201a41c88001051e00a44a0803500ca021403d807900e202741f2806706ae10ec22b84a309d62a840478b35000a02445994029804a000400b8391004605dc130802100520354237801f009a098c4948340804f009c00bc261004200940008085002d009e0128391014e01bc00f4025801a009c0068025082d008e00682610042008c0188661005611bc3748a2080570034011802780a62f9c0128a21002a0f1a011c00100460004130802108de021451440238046005c012c261010a0082011c0530722027c474801e8003008c1c8806f072205dc13080210052000400f805f005a2fbc5f4804d04c5000609d800080470004582402182ee008c5dd80250042153a012c02317760094129802715f1008e273802515f2004c01f8022804f0e442fc8bc6804b00345de401f801a007c1308bdd057e0092011c06b18be0e446838062803f2f6c581800d17ba0e446c0809a803b00f400e82a30025007601481a90045006e27380468003007c01e801b003a2bcc01480851622013c4fb84070d3a01fc0008a4480470284542401f84c22be200ecb0500422bba00dc00d160d005e23789f6801b098400680170f5e2efc01380a30a3e2f0a00bc261003e005c006801d177d005e00b800d003e09840688bbb0036008c1148d770639006e00f800d01a202dc5dd4017801a098450a808d003d0036006801d003d003601d8059003e00f4148800d172e020c042862d035600dc04c846f17d100360068017003e013c32b803d0f5e008c042801b015602bc25580830056065c0e580390e6a14d40218015144a287c3248321075601042bd82c28087007c0c3803701322fac2328327012d005e00f803d0f5e008c042801b181228ac0418015032e00dc00b8039064e02b2006c03d003e1ebc011801b06ee003404280491455003600d87af050a00f400f8023010600ac0428199008a28a400a800d006e010c1e68bee808b013c640854d00b2)) (q (ReplayFast.packedGroup 1 0x1c00f8005144e0adc000803d1786000c02986950c262b4c15082c1166d00261c780328003001c00f80050002283415b8003045e000400381df009a) (ReplayFast.packedGroup 0 0x8229000200f40028007003e000c005800907fe0adc4468a148017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25201 : (runProg 6 (evenMask 217) (s25201,get4 s25201 0) p25201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h73 h74 h85 h89 h91 h98 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u90 := (R (R (R u89 (R (R Z1304 u73 73) u81 81) 89) u91 91) u121 121)
  have u93 := (R (R (R u89 (R (R Z1306 u73 73) u81 81) 89) u91 91) u121 121)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u96 (R u93 (R u90 Z1546 90) 93) 96)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s25201 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5017,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1203 32),Z6771,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2292,(R (R Z7676 u21 21) u85 85),Z2292,Z2292⟩,Z3327⟩,⟨⟨Z295,Z5571,Z295,Z295⟩,⟨(R u96 Z1653 96),(R (R Z6979 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2472 112),Z3615⟩,⟨⟨Z599,(R (R Z6054 u21 21) u85 85),Z599,Z599⟩,⟨Z1920,(R Z7224 u74 74),Z1920,Z1920⟩,(R u118 Z2783 118),Z3860⟩,⟨⟨(R u90 Z926 90),Z6426,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7485,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3067,(R Z4500 u91 91)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z5137 u91 91),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),(R (R Z6822 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2335,Z3384⟩,⟨⟨Z340,(R Z5701 u91 91),Z340,Z340⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7056 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3670⟩,⟨⟨(R u93 Z647 93),Z6146,(R u93 Z647 93),(R u93 Z647 93)⟩,⟨Z1989,Z7323,Z1989,Z1989⟩,(R Z2813 u51 51),Z4012⟩,⟨⟨Z1005,(R (R Z6482 u21 21) u85 85),Z1005,Z1005⟩,⟨(R (R Z2184 u74 74) u98 98),Z7531,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3113,Z4644⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5332,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 (R u90 Z1450 90) 96),(R Z6901 u74 74),(R u96 (R u90 Z1450 90) 96),(R u96 (R u90 Z1450 90) 96)⟩,(R u48 Z2361 48),Z3437⟩,⟨⟨Z382,Z5801,Z382,Z382⟩,⟨Z1852,(R (R Z7109 u21 21) u85 85),Z1852,Z1852⟩,(R (R Z2649 u50 50) u51 51),Z3769⟩,⟨⟨Z738,(R (R Z6247 u21 21) u85 85),Z738,Z738⟩,⟨Z2020,Z7364,Z2020,Z2020⟩,(R u118 Z2869 118),Z4097⟩,⟨⟨Z1037,Z6614,Z1037,Z1037⟩,⟨Z2223,(R (R Z7574 u21 21) u85 85),Z2223,Z2223⟩,(R Z3207 u94 94),Z4774⟩⟩,⟨⟨⟨Z262,(R Z5453 u91 91),Z262,Z262⟩,⟨(R u32 Z1578 32),Z6932,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2408 48),Z3496⟩,⟨⟨Z522,Z5923,Z522,Z522⟩,⟨Z1881,Z7157,Z1881,Z1881⟩,(R (R Z2705 u21 21) u54 54),Z3829⟩,⟨⟨Z777,Z6322,Z777,Z777⟩,⟨(R u48 Z2050 48),Z7410,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2993 u121 121),Z4276⟩,⟨⟨Z1173,Z6715,Z1173,Z1173⟩,⟨Z2241,(R (R Z7656 u21 21) u85 85),Z2241,Z2241⟩,(R u48 (R u32 Z3283 32) 48),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5053,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1216 32),Z6784,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2313,(R (R Z7684 u21 21) u85 85),Z2313,Z2313⟩,Z3335⟩,⟨⟨Z300,Z5581,Z300,Z300⟩,⟨(R u96 Z1657 96),Z7013,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2476 112),Z3637⟩,⟨⟨(R Z613 u74 74),(R Z6102 u74 74),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u34 Z1931 34),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z2787,Z3869⟩,⟨⟨Z941,(R (R Z6460 u21 21) u85 85),Z941,Z941⟩,⟨(R (R Z2134 u73 73) u121 121),Z7493,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3081,Z4560⟩⟩,⟨⟨⟨Z181,Z5201,Z181,Z181⟩,⟨(R u90 (R u89 Z1342 89) 90),(R (R Z6827 u21 21) u85 85),(R u90 (R u89 Z1342 89) 90),(R u90 (R u89 Z1342 89) 90)⟩,Z2340,Z3395⟩,⟨⟨(R Z348 u67 67),Z5762,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7069,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z3704⟩,⟨⟨(R u93 Z660 93),(R Z6178 u74 74),(R u93 Z660 93),(R u93 Z660 93)⟩,⟨Z2004,Z7329,Z2004,Z2004⟩,Z2829,Z4049⟩,⟨⟨Z1016,(R (R Z6489 u21 21) u85 85),Z1016,Z1016⟩,⟨(R (R Z2188 u74 74) u98 98),Z7542,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3134,Z4664⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5339,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1457 96),(R Z6911 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2377 112),Z3451⟩,⟨⟨Z391,Z5825,Z391,Z391⟩,⟨Z1864,(R (R Z7114 u21 21) u85 85),Z1864,Z1864⟩,Z2668,Z3794⟩,⟨⟨Z749,Z6270,Z749,Z749⟩,⟨Z2024,Z7375,Z2024,Z2024⟩,(R u118 Z2879 118),Z4109⟩,⟨⟨Z1041,Z6624,Z1041,Z1041⟩,⟨Z2227,Z7597,Z2227,Z2227⟩,Z3248,Z4818⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z5531 u91 91),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 (R u93 Z1601 93) 96),Z6953,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,(R u112 Z2430 112),Z3503⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z5962 u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1892 u33 33),(R (R (R Z7176 u21 21) u74 74) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u113 Z2718 113),Z3843⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6340,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2065 112),(R (R Z7425 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3009,Z4300⟩,⟨⟨Z1184,Z6725,Z1184,Z1184⟩,⟨(R u48 Z2254 48),(R (R Z7661 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3309 96) 112),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5064,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1229 96),Z6800,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2326,Z7774,Z2326,Z2326⟩,Z3352⟩,⟨⟨Z309,(R Z5666 u91 91),Z309,Z309⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7032,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2480 112),Z3644⟩,⟨⟨Z618,Z6114,Z618,Z618⟩,⟨Z1954,(R (R (R Z7237 u21 21) u74 74) u85 85),Z1954,Z1954⟩,Z2795,Z3876⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6465 u21 21) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z2145 34),(R (R Z7503 u21 21) u85 85),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3092,Z4576⟩⟩,⟨⟨⟨Z185,Z5228,Z185,Z185⟩,⟨(R Z1381 u25 25),Z6861,(R Z1381 u25 25),(R Z1381 u25 25)⟩,Z2344,Z3415⟩,⟨⟨Z353,Z5768,Z353,Z353⟩,⟨(R u34 Z1819 34),Z7089,(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u118 (R u113 Z2553 113) 118),Z3735⟩,⟨⟨Z695,(R Z6198 u74 74),Z695,Z695⟩,⟨Z2010,(R (R Z7336 u21 21) u85 85),Z2010,Z2010⟩,(R Z2838 u115 115),Z4061⟩,⟨⟨Z1025,Z6574,Z1025,Z1025⟩,⟨Z2203,Z7551,Z2203,Z2203⟩,(R u93 Z3151 93),Z4716⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5381,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1508 93),(R (R Z6920 u21 21) u85 85),(R u93 Z1508 93),(R u93 Z1508 93)⟩,(R u112 Z2387 112),Z3456⟩,⟨⟨Z472,Z5836,Z472,Z472⟩,⟨(R Z1868 u98 98),Z7145,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R Z2676 u115 115),Z3806⟩,⟨⟨Z765,Z6294,Z765,Z765⟩,⟨Z2028,Z7398,Z2028,Z2028⟩,(R (R Z2967 u50 50) u57 57),Z4189⟩,⟨⟨Z1133,Z6640,Z1133,Z1133⟩,⟨Z2231,Z7608,Z2231,Z2231⟩,Z3255,Z4862⟩⟩,⟨⟨⟨Z283,Z5550,Z283,Z283⟩,⟨(R u96 Z1608 96),Z6967,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2434 112),Z3514⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u91 91),(R (R Z5981 u21 21) u85 85),(R (R (R Z562 u67 67) u73 73) u91 91),(R (R (R Z562 u67 67) u73 73) u91 91)⟩,⟨(R Z1897 u33 33),(R Z7201 u74 74),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u118 Z2769 118),Z3850⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6356 u21 21) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2073 112),(R (R Z7430 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3025 u51 51) u57 57),Z4396⟩,⟨⟨Z1194,(R (R Z6736 u21 21) u85 85),Z1194,Z1194⟩,⟨(R u112 Z2274 112),(R (R Z7666 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3319,Z4945⟩⟩⟩,⟨⟨⟨⟨Z159,Z5095,Z159,Z159⟩,⟨(R u96 Z1238 96),Z6812,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2330,Z7851,Z2330,Z2330⟩,Z3375⟩,⟨⟨(R Z322 u3 3),(R Z5684 u91 91),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,(R u112 Z2484 112),Z3661⟩,⟨⟨(R Z640 u9 9),(R (R Z6124 u21 21) u85 85),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u118 Z1966 118),(R (R Z7308 u21 21) u85 85),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2802,Z3883⟩,⟨⟨Z990,(R (R Z6472 u21 21) u85 85),Z990,Z990⟩,⟨Z2159,(R (R Z7508 u21 21) u85 85),Z2159,Z2159⟩,Z3104,Z4624⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5277,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1418 32),Z6888,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2348,Z3422⟩,⟨⟨Z377,Z5785,Z377,Z377⟩,⟨Z1828,Z7094,Z1828,Z1828⟩,Z2645,Z3761⟩,⟨⟨(R Z721 u94 94),(R Z6218 u74 74),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2016,(R (R Z7341 u21 21) u85 85),Z2016,Z2016⟩,(R Z2864 u54 54),Z4084⟩,⟨⟨Z1030,Z6596,Z1030,Z1030⟩,⟨Z2214,(R (R Z7569 u21 21) u85 85),Z2214,Z2214⟩,Z3181,Z4751⟩⟩,⟨⟨⟨Z247,Z5402,Z247,Z247⟩,⟨(R u32 Z1534 32),Z6928,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2403 48),Z3488⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u26 26),Z5859,(R (R (R Z484 u2 2) u9 9) u26 26),(R (R (R Z484 u2 2) u9 9) u26 26)⟩,⟨Z1874,Z7150,Z1874,Z1874⟩,Z2681,Z3825⟩,⟨⟨Z772,Z6314,Z772,Z772⟩,⟨(R u48 Z2044 48),Z7404,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u90 Z2987 90),Z4229⟩,⟨⟨(R (R Z1142 u85 85) u94 94),Z6668,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2237,Z7619,Z2237,Z2237⟩,Z3262,Z4868⟩⟩,⟨⟨⟨Z289,Z5563,Z289,Z289⟩,⟨(R u96 Z1645 96),(R (R Z6974 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2458 48),Z3542⟩,⟨⟨Z568,Z6008,Z568,Z568⟩,⟨Z1906,(R (R (R Z7215 u21 21) u74 74) u85 85),Z1906,Z1906⟩,(R u118 Z2777 118),Z3856⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z6394,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z2084,Z7454,Z2084,Z2084⟩,(R (R (R Z3049 u91 91) u115 115) u121 121),Z4416⟩,⟨⟨(R Z1198 u85 85),(R Z6762 u74 74),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2281 112),(R (R Z7671 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3323,Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z5019,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u32 Z1206 32),Z6772,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2295,(R (R Z7677 u21 21) u85 85),Z2295,Z2295⟩,Z3328⟩,⟨⟨Z296,Z5574,Z296,Z296⟩,⟨(R u96 Z1654 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2473 112),Z3632⟩,⟨⟨Z600,(R (R Z6056 u21 21) u85 85),Z600,Z600⟩,⟨Z1922,(R (R (R Z7229 u21 21) u74 74) u85 85),Z1922,Z1922⟩,(R u118 Z2784 118),Z3861⟩,⟨⟨(R u90 Z927 90),Z6428,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2110,Z7487,Z2110,Z2110⟩,Z3077,(R Z4501 u91 91)⟩⟩,⟨⟨⟨Z178,Z5164,Z178,Z178⟩,⟨(R u96 Z1247 96),(R (R Z6823 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2336,Z3385⟩,⟨⟨Z342,(R Z5704 u91 91),Z342,Z342⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7060,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2507 113),Z3697⟩,⟨⟨(R u93 Z654 93),Z6160,(R u93 Z654 93),(R u93 Z654 93)⟩,⟨Z1990,Z7324,Z1990,Z1990⟩,Z2821,Z4028⟩,⟨⟨Z1010,(R (R Z6484 u21 21) u85 85),Z1010,Z1010⟩,⟨(R Z2185 u74 74),Z7533,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3126 u57 57),Z4649⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5333,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 (R u90 Z1451 90) 96),(R Z6904 u74 74),(R u96 (R u90 Z1451 90) 96),(R u96 (R u90 Z1451 90) 96)⟩,(R u48 Z2364 48),Z3441⟩,⟨⟨Z383,Z5813,Z383,Z383⟩,⟨Z1853,(R (R Z7110 u21 21) u85 85),Z1853,Z1853⟩,(R (R Z2650 u50 50) u51 51),Z3771⟩,⟨⟨Z745,(R (R Z6248 u21 21) u85 85),Z745,Z745⟩,⟨Z2021,Z7371,Z2021,Z2021⟩,(R u118 Z2870 118),Z4100⟩,⟨⟨Z1038,Z6616,Z1038,Z1038⟩,⟨Z2224,(R (R Z7575 u21 21) u85 85),Z2224,Z2224⟩,Z3211,Z4775⟩⟩,⟨⟨⟨Z263,Z5505,Z263,Z263⟩,⟨(R u32 Z1579 32),Z6933,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2411 48),Z3498⟩,⟨⟨Z531,Z5954,Z531,Z531⟩,⟨Z1886,Z7162,Z1886,Z1886⟩,(R u118 (R u113 Z2708 113) 118),Z3830⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6326,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u112 Z2058 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2999,Z4285⟩,⟨⟨(R Z1174 u21 21),Z6718,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2243 48),(R (R Z7657 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3284 32) 48),(R Z4909 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z5058,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1218 32),Z6787,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2314,(R (R Z7685 u21 21) u85 85),Z2314,Z2314⟩,Z3337⟩,⟨⟨Z302,Z5583,Z302,Z302⟩,⟨(R u96 (R Z1658 u94 94) 96),Z7019,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,(R u112 Z2477 112),Z3639⟩,⟨⟨(R Z614 u74 74),Z6108,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u34 Z1937 34),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2789,Z3873⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z6461 u21 21) u85 85),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7494,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3086,Z4564⟩⟩,⟨⟨⟨Z182,Z5202,Z182,Z182⟩,⟨(R u90 Z1348 90),(R (R Z6828 u21 21) u85 85),(R u90 Z1348 90),(R u90 Z1348 90)⟩,Z2341,Z3397⟩,⟨⟨(R Z349 u67 67),Z5764,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7070 u21 21) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u118 (R u113 Z2549 113) 118),Z3706⟩,⟨⟨(R Z666 u73 73),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z2006,Z7330,Z2006,Z2006⟩,(R Z2834 u115 115),Z4053⟩,⟨⟨Z1017,(R (R Z6490 u21 21) u85 85),Z1017,Z1017⟩,⟨Z2189,Z7544,Z2189,Z2189⟩,(R u93 Z3141 93),Z4669⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5357 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1458 96),(R Z6914 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2378 112),Z3452⟩,⟨⟨Z403,Z5827,Z403,Z403⟩,⟨(R Z1865 u98 98),(R (R Z7115 u21 21) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2672,Z3799⟩,⟨⟨Z761,Z6272,Z761,Z761⟩,⟨Z2025,Z7376,Z2025,Z2025⟩,Z2891,Z4117⟩,⟨⟨Z1095,Z6626,Z1095,Z1095⟩,⟨Z2228,Z7598,Z2228,Z2228⟩,Z3249,Z4819⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5543,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (R Z6959 u21 21) u85 85),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,(R u112 Z2431 112),Z3505⟩,⟨⟨Z545,Z5966,Z545,Z545⟩,⟨(R Z1893 u33 33),(R Z7180 u74 74),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u113 Z2719 113),Z3847⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6350,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2067 112),(R (R Z7426 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3018,Z4308⟩,⟨⟨Z1191,Z6728,Z1191,Z1191⟩,⟨(R u48 Z2261 48),(R (R Z7663 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3310 96) 112),Z4927⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5065,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u96 Z1232 96),Z6805,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2327,Z7805,Z2327,Z2327⟩,Z3357⟩,⟨⟨Z310,(R Z5671 u91 91),Z310,Z310⟩,⟨(R u34 Z1723 34),Z7035,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u112 Z2481 112),Z3645⟩,⟨⟨Z620,Z6120,Z620,Z620⟩,⟨(R u118 Z1958 118),(R Z7266 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2796,Z3877⟩,⟨⟨(R (R (R (R Z986 u67 67) u81 81) u91 91) u115 115),(R (R Z6466 u21 21) u85 85),(R (R (R (R Z986 u67 67) u81 81) u91 91) u115 115),(R (R (R (R Z986 u67 67) u81 81) u91 91) u115 115)⟩,⟨Z2146,(R (R Z7504 u21 21) u85 85),Z2146,Z2146⟩,Z3100,Z4577⟩⟩,⟨⟨⟨Z187,Z5234,Z187,Z187⟩,⟨(R Z1382 u25 25),Z6863,(R Z1382 u25 25),(R Z1382 u25 25)⟩,Z2345,Z3417⟩,⟨⟨Z354,Z5770,Z354,Z354⟩,⟨(R u34 Z1820 34),Z7091,(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R u118 (R u113 Z2555 113) 118),Z3756⟩,⟨⟨Z706,(R Z6202 u74 74),Z706,Z706⟩,⟨Z2013,(R (R Z7337 u21 21) u85 85),Z2013,Z2013⟩,(R Z2839 u115 115),Z4065⟩,⟨⟨Z1027,Z6576,Z1027,Z1027⟩,⟨Z2204,Z7553,Z2204,Z2204⟩,(R Z3152 u121 121),Z4720⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5389,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 (R u89 Z1511 89) 93),Z6924,(R u93 (R u89 Z1511 89) 93),(R u93 (R u89 Z1511 89) 93)⟩,(R u112 Z2388 112),Z3460⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u26 26),Z5840,(R (R (R Z480 u2 2) u9 9) u26 26),(R (R (R Z480 u2 2) u9 9) u26 26)⟩,⟨(R Z1870 u98 98),Z7146,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R Z2677 u115 115),Z3820⟩,⟨⟨Z767,(R (R Z6301 u21 21) u85 85),Z767,Z767⟩,⟨Z2029,(R (R Z7399 u21 21) u85 85),Z2029,Z2029⟩,(R (R (R Z2970 u26 26) u50 50) u57 57),Z4197⟩,⟨⟨(R u118 Z1134 118),Z6648,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2233,Z7610,Z2233,Z2233⟩,Z3258,Z4863⟩⟩,⟨⟨⟨Z285,Z5551,Z285,Z285⟩,⟨(R u32 Z1633 32),Z6968,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2435 112),Z3528⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u91 91),(R (R Z5982 u21 21) u85 85),(R (R (R Z564 u67 67) u73 73) u91 91),(R (R (R Z564 u67 67) u73 73) u91 91)⟩,⟨Z1899,(R (R (R Z7203 u21 21) u74 74) u85 85),Z1899,Z1899⟩,(R u118 Z2770 118),Z3852⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6368,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u112 Z2074 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3031,Z4400⟩,⟨⟨(R Z1195 u85 85),Z6740,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2275 112),(R (R Z7667 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3320,Z4946⟩⟩⟩,⟨⟨⟨⟨Z161,Z5107,Z161,Z161⟩,⟨(R u96 Z1241 96),Z6814,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2332,Z3378⟩,⟨⟨(R Z326 u3 3),(R Z5686 u91 91),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1765,(R Z7046 u74 74),Z1765,Z1765⟩,(R u112 Z2485 112),Z3663⟩,⟨⟨(R (R Z641 u9 9) u29 29),Z6134,(R (R Z641 u9 9) u29 29),(R (R Z641 u9 9) u29 29)⟩,⟨(R u118 Z1970 118),Z7312,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2807,Z3898⟩,⟨⟨Z992,(R (R Z6477 u21 21) u85 85),Z992,Z992⟩,⟨Z2165,(R (R Z7509 u21 21) u85 85),Z2165,Z2165⟩,Z3105,Z4628⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5291,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1420 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2350 48),Z3427⟩,⟨⟨Z378,Z5786,Z378,Z378⟩,⟨(R u34 Z1834 34),(R (R Z7095 u21 21) u85 85),(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z2646,Z3763⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z6238,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z2017,(R (R Z7342 u21 21) u85 85),Z2017,Z2017⟩,Z2865,Z4085⟩,⟨⟨Z1031,Z6600,Z1031,Z1031⟩,⟨Z2217,(R (R Z7570 u21 21) u85 85),Z2217,Z2217⟩,(R Z3184 u54 54),Z4758⟩⟩,⟨⟨⟨Z256,Z5412,Z256,Z256⟩,⟨(R u32 Z1535 32),Z6929,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2405 48),Z3489⟩,⟨⟨Z512,Z5865,Z512,Z512⟩,⟨Z1875,Z7151,Z1875,Z1875⟩,(R u49 Z2692 49),Z3826⟩,⟨⟨Z773,Z6316,Z773,Z773⟩,⟨(R u48 Z2045 48),Z7405,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u90 Z2988 90),Z4232⟩,⟨⟨Z1148,Z6672,Z1148,Z1148⟩,⟨Z2238,(R (R Z7652 u21 21) u85 85),Z2238,Z2238⟩,Z3264,Z4875⟩⟩,⟨⟨⟨Z292,Z5565,Z292,Z292⟩,⟨(R u96 Z1646 96),(R (R Z6975 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2462 48),Z3572⟩,⟨⟨Z588,Z6014,Z588,Z588⟩,⟨Z1911,(R Z7218 u74 74),Z1911,Z1911⟩,(R u118 Z2779 118),Z3857⟩,⟨⟨(R (R (R Z907 u2 2) u26 26) u50 50),(R (R Z6402 u21 21) u85 85),(R (R (R Z907 u2 2) u26 26) u50 50),(R (R (R Z907 u2 2) u26 26) u50 50)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7455,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R (R Z3051 u91 91) u115 115) u121 121),(R Z4485 u91 91)⟩,⟨⟨Z1199,Z6765,Z1199,Z1199⟩,⟨(R u112 Z2285 112),(R (R Z7672 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3324,(R Z4992 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5020,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1209 32),Z6779,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2308,(R (R Z7682 u21 21) u85 85),Z2308,Z2308⟩,Z3331⟩,⟨⟨Z297,Z5576,Z297,Z297⟩,⟨(R u96 Z1655 96),(R (R Z6981 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2474 112),Z3633⟩,⟨⟨Z611,Z6078,Z611,Z611⟩,⟨Z1923,(R (R (R Z7230 u21 21) u74 74) u85 85),Z1923,Z1923⟩,(R u118 Z2785 118),Z3866⟩,⟨⟨(R Z932 u81 81),(R (R Z6457 u21 21) u85 85),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z2130 u121 121),(R (R Z7489 u21 21) u85 85),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3078,(R Z4509 u91 91)⟩⟩,⟨⟨⟨Z179,Z5189,Z179,Z179⟩,⟨(R u90 (R u89 Z1335 89) 90),(R (R Z6825 u21 21) u85 85),(R u90 (R u89 Z1335 89) 90),(R u90 (R u89 Z1335 89) 90)⟩,Z2338,Z3392⟩,⟨⟨Z346,(R Z5706 u91 91),Z346,Z346⟩,⟨Z1796,Z7062,Z1796,Z1796⟩,(R u113 Z2509 113),Z3699⟩,⟨⟨(R u93 Z658 93),Z6164,(R u93 Z658 93),(R u93 Z658 93)⟩,⟨Z1993,Z7325,Z1993,Z1993⟩,Z2823,Z4037⟩,⟨⟨Z1011,(R (R Z6486 u21 21) u85 85),Z1011,Z1011⟩,⟨(R (R Z2186 u74 74) u98 98),Z7538,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,(R (R Z3127 u29 29) u57 57),Z4652⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5336,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u90 Z1452 90) 96),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,(R u112 Z2375 112),Z3445⟩,⟨⟨Z385,Z5815,Z385,Z385⟩,⟨Z1854,(R (R Z7111 u21 21) u85 85),Z1854,Z1854⟩,(R (R Z2651 u50 50) u51 51),Z3773⟩,⟨⟨Z747,Z6260,Z747,Z747⟩,⟨Z2022,Z7373,Z2022,Z2022⟩,Z2873,Z4104⟩,⟨⟨Z1039,Z6618,Z1039,Z1039⟩,⟨Z2225,(R (R Z7576 u21 21) u85 85),Z2225,Z2225⟩,Z3222,Z4792⟩⟩,⟨⟨⟨Z267,(R Z5526 u91 91),Z267,Z267⟩,⟨(R u32 Z1582 32),(R (R Z6934 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2428 112),Z3500⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5956,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1887,Z7169,Z1887,Z1887⟩,(R u118 (R u113 Z2712 113) 118),Z3831⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6334,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u112 Z2061 112),Z7414,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3005,Z4288⟩,⟨⟨Z1180,(R (R Z6719 u21 21) u85 85),Z1180,Z1180⟩,⟨(R u48 Z2247 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3300 96) 112),Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5061 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1219 32),(R (R Z6794 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2315,(R (R Z7686 u21 21) u85 85),Z2315,Z2315⟩,Z3341⟩,⟨⟨Z303,Z5585,Z303,Z303⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7020,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2478 112),Z3641⟩,⟨⟨Z616,Z6110,Z616,Z616⟩,⟨(R u34 Z1942 34),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z2790,Z3874⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6462 u21 21) u85 85),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z2136,Z7497,Z2136,Z2136⟩,Z3087,Z4568⟩⟩,⟨⟨⟨Z183,Z5213,Z183,Z183⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z6857,(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,Z2342,Z3412⟩,⟨⟨(R Z351 u67 67),Z5765,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7083 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨Z676,(R (R (R Z6186 u21 21) u74 74) u85 85),Z676,Z676⟩,⟨Z2007,Z7331,Z2007,Z2007⟩,(R Z2835 u115 115),Z4056⟩,⟨⟨Z1018,(R (R Z6492 u21 21) u85 85),Z1018,Z1018⟩,⟨Z2193,Z7545,Z2193,Z2193⟩,(R u93 Z3146 93),Z4681⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5362 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 (R u89 Z1504 89) 93),(R Z6915 u74 74),(R u93 (R u89 Z1504 89) 93),(R u93 (R u89 Z1504 89) 93)⟩,(R u112 Z2385 112),Z3454⟩,⟨⟨Z404,Z5832,Z404,Z404⟩,⟨(R Z1866 u98 98),(R (R Z7116 u21 21) u85 85),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2674,Z3800⟩,⟨⟨Z763,Z6284,Z763,Z763⟩,⟨Z2026,Z7394,Z2026,Z2026⟩,Z2946,Z4121⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z6630,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2229,Z7601,Z2229,Z2229⟩,Z3251,Z4825⟩⟩,⟨⟨⟨Z276,Z5547,Z276,Z276⟩,⟨(R u96 Z1606 96),Z6963,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2432 112),Z3506⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u91 91),Z5970,(R (R (R Z559 u67 67) u73 73) u91 91),(R (R (R Z559 u67 67) u73 73) u91 91)⟩,⟨(R Z1894 u33 33),(R Z7188 u74 74),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u113 Z2724 113),Z3848⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6352,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2070 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3020 u51 51) u57 57),Z4384⟩,⟨⟨Z1192,Z6729,Z1192,Z1192⟩,⟨(R u112 Z2269 112),(R (R Z7664 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3317,(R Z4940 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z141,Z5067,Z141,Z141⟩,⟨(R u96 Z1235 96),(R (R Z6806 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2328,Z7806,Z2328,Z2328⟩,Z3359⟩,⟨⟨Z320,(R Z5679 u91 91),Z320,Z320⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R Z7039 u74 74),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,(R u112 Z2482 112),Z3649⟩,⟨⟨Z622,(R (R Z6121 u21 21) u85 85),Z622,Z622⟩,⟨Z1959,Z7294,Z1959,Z1959⟩,Z2797,Z3878⟩,⟨⟨(R (R (R (R Z988 u67 67) u81 81) u91 91) u115 115),(R (R Z6468 u21 21) u85 85),(R (R (R (R Z988 u67 67) u81 81) u91 91) u115 115),(R (R (R (R Z988 u67 67) u81 81) u91 91) u115 115)⟩,⟨(R u34 Z2150 34),(R (R Z7505 u21 21) u85 85),(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3101,Z4584⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z5248 u91 91),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1385,Z6870,Z1385,Z1385⟩,Z2346,Z3418⟩,⟨⟨Z366,Z5771,Z366,Z366⟩,⟨(R u34 Z1821 34),Z7092,(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R u113 Z2557 113),Z3758⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z6210 u74 74),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z2014,(R (R Z7339 u21 21) u85 85),Z2014,Z2014⟩,Z2840,(R Z4073 u91 91)⟩,⟨⟨Z1028,Z6580,Z1028,Z1028⟩,⟨Z2205,Z7562,Z2205,Z2205⟩,Z3158,Z4725⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5393,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u93 (R Z1516 u85 85) 93) u94 94),Z6925,(R (R u93 (R Z1516 u85 85) 93) u94 94),(R (R u93 (R Z1516 u85 85) 93) u94 94)⟩,(R u112 Z2389 112),Z3462⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5849,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1871,Z7148,Z1871,Z1871⟩,(R Z2678 u115 115),Z3821⟩,⟨⟨Z768,(R (R Z6302 u21 21) u85 85),Z768,Z768⟩,⟨(R u48 Z2038 48),Z7402,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R (R Z2971 u26 26) u50 50) u57 57),(R Z4205 u91 91)⟩,⟨⟨(R u118 Z1137 118),Z6660,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2235,Z7615,Z2235,Z2235⟩,Z3260,Z4865⟩⟩,⟨⟨⟨Z286,Z5558,Z286,Z286⟩,⟨(R u32 Z1642 32),Z6970,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2436 112),Z3531⟩,⟨⟨Z565,(R (R Z5984 u21 21) u85 85),Z565,Z565⟩,⟨Z1900,(R Z7208 u74 74),Z1900,Z1900⟩,(R u118 Z2772 118),Z3854⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6378,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u112 Z2076 112),(R (R Z7432 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3046 u115 115) u121 121),Z4408⟩,⟨⟨(R Z1196 u85 85),Z6742,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2279 112),(R (R Z7669 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3321,Z4956⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z5128 u91 91),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2333,Z3380⟩,⟨⟨Z328,(R Z5690 u91 91),Z328,Z328⟩,⟨Z1770,(R Z7050 u74 74),Z1770,Z1770⟩,(R u112 Z2487 112),Z3665⟩,⟨⟨(R (R Z643 u9 9) u29 29),Z6140,(R (R Z643 u9 9) u29 29),(R (R Z643 u9 9) u29 29)⟩,⟨(R Z1972 u98 98),Z7313,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R Z2808 u51 51),Z3902⟩,⟨⟨Z993,(R (R Z6478 u21 21) u85 85),Z993,Z993⟩,⟨Z2168,(R (R Z7510 u21 21) u85 85),Z2168,Z2168⟩,Z3107,Z4632⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5309,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1431 32),Z6893,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2351 48),Z3428⟩,⟨⟨Z379,Z5787,Z379,Z379⟩,⟨Z1850,Z7099,Z1850,Z1850⟩,Z2647,Z3765⟩,⟨⟨Z724,(R (R Z6245 u21 21) u85 85),Z724,Z724⟩,⟨Z2018,Z7362,Z2018,Z2018⟩,(R Z2866 u54 54),Z4093⟩,⟨⟨Z1034,Z6602,Z1034,Z1034⟩,⟨Z2218,(R (R Z7571 u21 21) u85 85),Z2218,Z2218⟩,(R u118 Z3189 118),Z4761⟩⟩,⟨⟨⟨Z257,Z5414,Z257,Z257⟩,⟨Z1572,Z6930,Z1572,Z1572⟩,(R u48 Z2406 48),Z3493⟩,⟨⟨Z518,Z5870,Z518,Z518⟩,⟨Z1879,Z7152,Z1879,Z1879⟩,(R u49 Z2693 49),Z3827⟩,⟨⟨Z774,Z6318,Z774,Z774⟩,⟨(R u48 Z2047 48),Z7407,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u90 Z2991 90),Z4241⟩,⟨⟨Z1167,Z6696,Z1167,Z1167⟩,⟨Z2239,(R (R Z7653 u21 21) u85 85),Z2239,Z2239⟩,(R u48 (R u32 Z3274 32) 48),Z4882⟩⟩,⟨⟨⟨Z293,Z5568,Z293,Z293⟩,⟨(R u96 Z1647 96),(R (R Z6976 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2465 48),Z3575⟩,⟨⟨Z590,(R Z6036 u74 74),Z590,Z590⟩,⟨Z1918,(R Z7220 u74 74),Z1918,Z1918⟩,(R u118 Z2781 118),Z3858⟩,⟨⟨(R (R (R Z908 u2 2) u26 26) u50 50),(R (R Z6403 u21 21) u85 85),(R (R (R Z908 u2 2) u26 26) u50 50),(R (R (R Z908 u2 2) u26 26) u50 50)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7467,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3052,(R Z4489 u91 91)⟩,⟨⟨(R Z1200 u85 85),(R (R Z6767 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2286 112),(R (R Z7674 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3325,(R Z5001 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5028,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1215 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2312,(R (R Z7683 u21 21) u85 85),Z2312,Z2312⟩,Z3333⟩,⟨⟨Z299,Z5580,Z299,Z299⟩,⟨(R u96 Z1656 96),Z7003,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2475 112),Z3635⟩,⟨⟨(R Z612 u74 74),Z6080,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1924,(R (R (R Z7231 u21 21) u74 74) u85 85),Z1924,Z1924⟩,(R u118 Z2786 118),Z3868⟩,⟨⟨Z936,(R (R Z6458 u21 21) u85 85),Z936,Z936⟩,⟨(R (R Z2133 u73 73) u121 121),Z7492,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3080,(R Z4512 u91 91)⟩⟩,⟨⟨⟨Z180,(R Z5196 u91 91),Z180,Z180⟩,⟨(R u90 (R u89 Z1337 89) 90),(R (R Z6826 u21 21) u85 85),(R u90 (R u89 Z1337 89) 90),(R u90 (R u89 Z1337 89) 90)⟩,Z2339,Z3393⟩,⟨⟨(R Z347 u67 67),(R Z5707 u91 91),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1812 u115 115),Z7068,(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u113 Z2516 113),Z3703⟩,⟨⟨Z659,(R Z6174 u74 74),Z659,Z659⟩,⟨Z1996,Z7326,Z1996,Z1996⟩,Z2827,Z4044⟩,⟨⟨Z1012,(R (R Z6488 u21 21) u85 85),Z1012,Z1012⟩,⟨(R (R Z2187 u74 74) u98 98),Z7539,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,(R (R Z3131 u29 29) u57 57),Z4661⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5337,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1456 96),(R Z6910 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2376 112),Z3446⟩,⟨⟨Z386,Z5816,Z386,Z386⟩,⟨Z1863,(R (R Z7112 u21 21) u85 85),Z1863,Z1863⟩,(R (R Z2652 u50 50) u51 51),Z3774⟩,⟨⟨Z748,Z6268,Z748,Z748⟩,⟨Z2023,Z7374,Z2023,Z2023⟩,(R u118 Z2878 118),Z4105⟩,⟨⟨Z1040,Z6622,Z1040,Z1040⟩,⟨Z2226,(R (R Z7577 u21 21) u85 85),Z2226,Z2226⟩,Z3232,Z4817⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5529 u91 91),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 (R u93 Z1600 93) 96),(R (R Z6947 u21 21) u85 85),(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,(R u112 Z2429 112),Z3501⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5958,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1891,(R Z7175 u74 74),Z1891,Z1891⟩,(R u118 (R u113 Z2713 113) 118),Z3842⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6338,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u112 Z2064 112),Z7417,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3006,Z4292⟩,⟨⟨Z1181,Z6724,Z1181,Z1181⟩,⟨(R u48 Z2248 48),(R (R Z7660 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3306 96) 112),Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5063,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1221 32),Z6797,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2319,(R (R Z7687 u21 21) u85 85),Z2319,Z2319⟩,Z3351⟩,⟨⟨Z308,(R Z5665 u91 91),Z308,Z308⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7023,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2479 112),Z3642⟩,⟨⟨(R Z617 u74 74),Z6112,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u118 Z1953 118),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2791,Z3875⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6464 u21 21) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u34 Z2144 34),Z7500,(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3088,Z4572⟩⟩,⟨⟨⟨Z184,Z5227,Z184,Z184⟩,⟨Z1380,Z6860,Z1380,Z1380⟩,Z2343,Z3413⟩,⟨⟨(R Z352 u67 67),Z5767,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1818,Z7087,Z1818,Z1818⟩,(R u113 Z2552 113),Z3716⟩,⟨⟨Z694,(R (R (R Z6188 u21 21) u74 74) u85 85),Z694,Z694⟩,⟨Z2009,(R (R Z7335 u21 21) u85 85),Z2009,Z2009⟩,(R Z2836 u115 115),Z4057⟩,⟨⟨Z1019,Z6572,Z1019,Z1019⟩,⟨Z2200,Z7549,Z2200,Z2200⟩,(R u93 Z3147 93),Z4689⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5374,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 (R u89 Z1505 89) 93),Z6919,(R u93 (R u89 Z1505 89) 93),(R u93 (R u89 Z1505 89) 93)⟩,(R u112 Z2386 112),Z3455⟩,⟨⟨Z405,Z5834,Z405,Z405⟩,⟨(R Z1867 u98 98),(R (R Z7117 u21 21) u85 85),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R Z2675 u115 115),Z3803⟩,⟨⟨Z764,Z6288,Z764,Z764⟩,⟨Z2027,Z7396,Z2027,Z2027⟩,Z2958,(R Z4141 u91 91)⟩,⟨⟨(R Z1121 u54 54),Z6632,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2230,Z7603,Z2230,Z2230⟩,Z3253,Z4861⟩⟩,⟨⟨⟨Z277,Z5548,Z277,Z277⟩,⟨(R u96 Z1607 96),Z6964,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2433 112),Z3508⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5974,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1896 u33 33),(R (R (R Z7190 u21 21) u74 74) u85 85),(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R u118 Z2764 118),Z3849⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6354 u21 21) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2071 112),(R (R Z7428 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3023 u51 51) u57 57),Z4392⟩,⟨⟨Z1193,Z6734,Z1193,Z1193⟩,⟨(R u112 Z2273 112),(R (R Z7665 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3318,Z4942⟩⟩⟩,⟨⟨⟨⟨Z158,Z5081,Z158,Z158⟩,⟨(R u96 Z1236 96),Z6809,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2329,Z7813,Z2329,Z2329⟩,Z3372⟩,⟨⟨(R Z321 u3 3),(R Z5681 u91 91),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R Z7040 u74 74),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,(R u112 Z2483 112),Z3651⟩,⟨⟨(R (R Z639 u9 9) u29 29),(R (R Z6122 u21 21) u85 85),(R (R Z639 u9 9) u29 29),(R (R Z639 u9 9) u29 29)⟩,⟨(R u118 Z1960 118),(R (R Z7295 u21 21) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2801,Z3881⟩,⟨⟨Z989,(R (R Z6470 u21 21) u85 85),Z989,Z989⟩,⟨(R u34 Z2156 34),(R (R Z7506 u21 21) u85 85),(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z3103,Z4600⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5271,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1413,Z6887,Z1413,Z1413⟩,Z2347,Z3420⟩,⟨⟨Z374,Z5773,Z374,Z374⟩,⟨(R u34 Z1822 34),Z7093,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2628,Z3759⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z6212 u74 74),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z2015,(R (R Z7340 u21 21) u85 85),Z2015,Z2015⟩,(R Z2862 u54 54),Z4081⟩,⟨⟨Z1029,Z6588,Z1029,Z1029⟩,⟨Z2209,Z7563,Z2209,Z2209⟩,(R Z3179 u54 54),Z4741⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5394,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1533 32),Z6926,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2402 48),Z3465⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u26 26),Z5851,(R (R (R Z483 u2 2) u9 9) u26 26),(R (R (R Z483 u2 2) u9 9) u26 26)⟩,⟨Z1873,Z7149,Z1873,Z1873⟩,(R Z2679 u115 115),Z3823⟩,⟨⟨Z771,(R (R Z6304 u21 21) u85 85),Z771,Z771⟩,⟨(R u48 Z2041 48),Z7403,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2986,Z4216⟩,⟨⟨(R u118 Z1140 118),Z6664,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2236,Z7616,Z2236,Z2236⟩,Z3261,Z4866⟩⟩,⟨⟨⟨Z287,Z5559,Z287,Z287⟩,⟨(R u96 Z1644 96),(R (R Z6973 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2437 112),Z3536⟩,⟨⟨Z567,Z6002,Z567,Z567⟩,⟨Z1901,(R Z7212 u74 74),Z1901,Z1901⟩,(R u118 Z2776 118),Z3855⟩,⟨⟨Z883,Z6386,Z883,Z883⟩,⟨Z2083,(R (R Z7433 u21 21) u85 85),Z2083,Z2083⟩,(R (R (R Z3047 u91 91) u115 115) u121 121),Z4409⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2280 112),(R (R Z7670 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3322,Z4971⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z5132 u91 91),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),(R (R Z6821 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2334,Z3382⟩,⟨⟨Z335,(R Z5692 u91 91),Z335,Z335⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7054,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u49 Z2501 49),Z3668⟩,⟨⟨(R (R Z644 u9 9) u29 29),Z6142,(R (R Z644 u9 9) u29 29),(R (R Z644 u9 9) u29 29)⟩,⟨Z1977,(R (R Z7320 u21 21) u85 85),Z1977,Z1977⟩,(R Z2810 u51 51),Z3973⟩,⟨⟨Z999,(R (R Z6480 u21 21) u85 85),Z999,Z999⟩,⟨(R Z2183 u98 98),(R (R Z7511 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3108,Z4637⟩⟩,⟨⟨⟨Z194,Z5330,Z194,Z194⟩,⟨(R u32 Z1432 32),Z6895,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2360 48),Z3433⟩,⟨⟨Z380,Z5795,Z380,Z380⟩,⟨Z1851,Z7104,Z1851,Z1851⟩,Z2648,Z3767⟩,⟨⟨Z735,(R (R Z6246 u21 21) u85 85),Z735,Z735⟩,⟨Z2019,Z7363,Z2019,Z2019⟩,(R u118 Z2867 118),Z4096⟩,⟨⟨Z1036,Z6608,Z1036,Z1036⟩,⟨Z2219,(R (R Z7572 u21 21) u85 85),Z2219,Z2219⟩,(R u118 Z3201 118),Z4769⟩⟩,⟨⟨⟨Z261,Z5416,Z261,Z261⟩,⟨(R u32 Z1577 32),Z6931,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2407 48),Z3495⟩,⟨⟨Z519,Z5871,Z519,Z519⟩,⟨Z1880,Z7155,Z1880,Z1880⟩,(R u49 Z2698 49),Z3828⟩,⟨⟨Z775,Z6320,Z775,Z775⟩,⟨(R u48 Z2048 48),Z7408,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u90 Z2992 90),Z4249⟩,⟨⟨(R Z1169 u21 21),Z6698,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2240,(R (R Z7654 u21 21) u85 85),Z2240,Z2240⟩,(R u48 (R u32 Z3280 32) 48),Z4900⟩⟩,⟨⟨⟨Z294,Z5569,Z294,Z294⟩,⟨(R u96 Z1652 96),(R (R Z6978 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2471 48),Z3613⟩,⟨⟨Z591,(R (R Z6053 u21 21) u85 85),Z591,Z591⟩,⟨Z1919,(R Z7221 u74 74),Z1919,Z1919⟩,(R u118 Z2782 118),Z3859⟩,⟨⟨(R u90 Z920 90),(R (R Z6404 u21 21) u85 85),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7468,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3054,(R Z4492 u91 91)⟩,⟨⟨Z1201,Z6770,Z1201,Z1201⟩,⟨(R u112 Z2287 112),(R (R Z7675 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3326,Z5012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25201 ok25201)

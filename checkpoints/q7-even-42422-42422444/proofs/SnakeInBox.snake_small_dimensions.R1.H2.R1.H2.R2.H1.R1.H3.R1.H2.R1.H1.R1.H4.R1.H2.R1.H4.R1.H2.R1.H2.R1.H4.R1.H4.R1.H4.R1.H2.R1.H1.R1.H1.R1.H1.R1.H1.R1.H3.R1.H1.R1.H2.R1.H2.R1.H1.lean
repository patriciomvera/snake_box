import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s30221 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3440975) (lf 134154512400466) (lf 548875)) (node (lf 92919941079177) (lf 8043537106642709839900) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762355195970) (lf 88520215658510) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 69826572574767) (lf 1071934784021889038) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046286980976582794) (lf 3195259) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 7527109338470707314718) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 11007172644) (lf 14027399313) (lf 14027399313)) (node (lf 8121131065) (lf 97863783038996) (lf 8121131065) (lf 8121131065))) (node (node (lf 118208171548823) (lf 819754092724666420) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 7379535393577343860780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 630578721870413832) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 10335338522) (lf 1056893) (lf 1056893))) (node (node (lf 34636696870927) (lf 9371765723749927010320) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091037) (lf 9372026955618059157562) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 882782497342128140) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 137450094542886) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188972293469110281) (lf 3318163) (lf 1126034055449444460) (lf 1188972293469110281)) (node (lf 7181017099) (lf 7379508363183486566428) (lf 7181017099) (lf 7181017099)) (node (lf 114362699776136) (lf 1071945231530573838) (lf 114362699776136) (lf 114362699776136)) (node (lf 140203773255855) (lf 801718803695550478) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 96217938927759) (lf 684626312694005776) (lf 96217938927759) (lf 96217938927759)) (node (lf 102266796671155) (lf 8043735266125826129950) (lf 102266796671155) (lf 102266796671155)) (node (lf 64327135158293) (lf 882803394304573490) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243499579) (lf 14093533204) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107194376) (lf 1135020364117164099) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 7527109347266800336942) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 82472499068936) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 9076545771971115532324) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843104918) (lf 7379400274593406222360) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325175) (lf 9150666042126304673878) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 9224065668171392303116) (lf 1827037) (lf 1827037)) (node (lf 3162411) (lf 115460666966066) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3260777) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 7822320292945868685340) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 135250735710228) (lf 1695823) (lf 1695823)) (node (lf 1675407238955171892) (lf 130851414065166) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 44533509398537) (lf 1134990677303123992) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573477) (lf 8855256902879259574312) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854716100) (lf 1318982) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732084845) (lf 9224110709665224228886) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50031738707979) (lf 7895891089861657165840) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 9372080992216517935150) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 107761266884616) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 115459727441956) (lf 3211535) (lf 3211535))) (node (node (lf 160532187643941) (lf 7600878297068635340824) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564833) (lf 738678858701897736) (lf 1564833) (lf 1564833)) (node (lf 23757406274) (lf 107761535320076) (lf 23757406274) (lf 23757406274)) (node (lf 3391797) (lf 13154222148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9887652997286160605194) (lf 3228021) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 131403519221903) (lf 6641602572536254922782) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965263) (lf 1157516374034399258) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537923153974) (lf 90164651393044) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46731190542357) (lf 1116979577060089886) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 7527055302971760164908) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 16778535034) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243729007) (lf 130851950936086) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 51129237069837) (lf 7379454313390888255504) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124061) (lf 9372062982216054931510) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 135249057988616) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 882796791127900198) (lf 3408153) (lf 3408153))) (node (node (lf 100617059377319) (lf 6420178592157042720796) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 1157515273583230988) (lf 1613893) (lf 1613893)) (node (lf 909419) (lf 135249326424076) (lf 909419) (lf 909419)) (node (lf 3260741) (lf 884806) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 9463472261) (lf 3277139) (lf 16375513196) (lf 9463472261)) (node (lf 101716168319113) (lf 7527046286976412385308) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 738678859104550926) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584177088541573198) (lf 82472901722126) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 17043571204107) (lf 3342715) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879686289) (lf 8043618172535514284062) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157712302146) (lf 801732003941990438) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302812229816) (lf 13153894420) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117658348617879) (lf 981883680853614644) (lf 117658348617879) (lf 117658348617879)) (node (lf 1515577) (lf 7527172396562072010796) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 7231763262812585050120) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 130852219371546) (lf 2105597) (lf 2105597))) (node (node (lf 52231030431767) (lf 7822320286348798918672) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341883) (lf 8855365006862502707272) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 1098955282677137420) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 1071947978162143270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 7181131787) (lf 8043600157037493141532) (lf 7181131787) (lf 7181131787)) (node (lf 1679437) (lf 1157562552718147598) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991998988336) (lf 882783599538503694) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113810124955787) (lf 810727102260609040) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 9298140884738121613342) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 11946434610) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13946297033705294348346) (lf 16509747220) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 972878685320454294) (lf 1135024762163740739) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622825) (lf 7600959373956556062766) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195803) (lf 84671522357256) (lf 67626341195803) (lf 67626341195803)) (node (lf 3449251) (lf 882795691616272420) (lf 3449251) (lf 3449251))) (node (node (lf 270367) (lf 7379409281792660979736) (lf 270367) (lf 270367)) (node (lf 516157) (lf 9372081016405773746266) (lf 516157) (lf 516157)) (node (lf 1826977) (lf 7748371178268217606156) (lf 1826977) (lf 1826977)) (node (lf 3309867) (lf 135251876560946) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1812062219) (lf 3244397) (lf 1812062219) (lf 1812062219)) (node (lf 96768634421388) (lf 9371864809538799108124) (lf 96768634421388) (lf 96768634421388)) (node (lf 12322848423588720590862) (lf 801729254424723478) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104664330421) (lf 945833994321805326) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849055752) (lf 783712101566103580) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9002857885867424759972) (lf 8043618178033072422952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 141303216980038) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792889672658419772) (lf 9076545764274534137878) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120407194820747) (lf 6862891436130552741904) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015911276699) (lf 9150548929844295155764) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 9076680864566774104072) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 135250937036836) (lf 3440913) (lf 3440913))) (node (node (lf 99517413499013) (lf 7527172385566955733016) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548449) (lf 88519813414920) (lf 1548449) (lf 1548449)) (node (lf 8121098313) (lf 9002893890470824935436) (lf 8121098313) (lf 8121098313)) (node (lf 3359035) (lf 137452107808836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112709673787531) (lf 3162487) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176731410598) (lf 7379481342685233922078) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448785) (lf 10335035418) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 1107975676205760532) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243039678521868309) (lf 900812289283219496) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 101717107957927) (lf 6715425585324827770924) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 1108000967859552338) (lf 122609976631447) (lf 122609976631447)) (node (lf 115457138711704186634616894) (lf 9224443976037650251798) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736230924) (lf 7379472327789397770256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 9298077849736501100602) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 9002956938666584981512) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 9002893904764476096550) (lf 3522841) (lf 3522841))) (node (node (lf 100067236446375) (lf 7379409283991684235292) (lf 100067236446375) (lf 100067236446375)) (node (lf 1459212463857246274) (lf 882782501436162060) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 68726792478765) (lf 9076743917160580661260) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211591) (lf 16778215494) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 13221601413) (lf 3424597) (lf 135255903092846) (lf 13221601413)) (node (lf 828755251310133384) (lf 9371720694350722990108) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899512329) (lf 882794047180668942) (lf 4899512329) (lf 4899512329)) (node (lf 17114734831) (lf 693632412638461966) (lf 17114734831) (lf 17114734831))) (node (node (lf 25840603750411) (lf 3473789) (lf 25840603750411) (lf 25840603750411)) (node (lf 16174686353) (lf 9371783745845017919518) (lf 16174686353) (lf 16174686353)) (node (lf 119861130461395) (lf 11141390374) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827377979499) (lf 1098986069003108372) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1253401) (lf 1135009369000796218) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 9371864818334892130348) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 9076437670186895654920) (lf 16711885015) (lf 16711885015)) (node (lf 3187075) (lf 945840591391571994) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614550798350) (lf 7600977371862391160848) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 9372062992111659581512) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 7231799293808627335180) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 107764085456946) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187435657) (lf 3162467) (lf 110511187435657) (lf 110511187435657)) (node (lf 1342130966965354506) (lf 7822257242551085383708) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 12249052440094493409292) (lf 141297579147284) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1153054011731607728) (lf 9530032142) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 927837190414786698) (lf 1116971880478695440) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 64324987412501) (lf 8043555127638289121320) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206611) (lf 107762944622660) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204578660539) (lf 130849266565140) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 32437673631771) (lf 1144046255204073539) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624059232283) (lf 7896134300734210031662) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139091) (lf 7748371176069194350600) (lf 138003542139091) (lf 138003542139091)) (node (lf 3383707) (lf 9076680879959936892964) (lf 3383707) (lf 3383707))) (node (node (lf 1319071) (lf 7379454317788934766616) (lf 1319071) (lf 1319071)) (node (lf 499769) (lf 10805583892) (lf 499769) (lf 499769)) (node (lf 1810593) (lf 9076545758776975998988) (lf 1810593) (lf 1810593)) (node (lf 3457325) (lf 1098976173398786098) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10403029131) (lf 3342703) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 9150566931048665137180) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 88520753250326) (lf 131406606491791) (lf 131406606491791)) (node (lf 138554908508340) (lf 1125977980356362254) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 97316511015049) (lf 927827290380328988) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675520925860) (lf 9371864816135868874792) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 2105452) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245789) (lf 882787997585014806) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 981886983952629915) (lf 8043483056850111528976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855787295844221082) (lf 8855337975369133785142) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241755165) (lf 74774039019528) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 9076743930354720194596) (lf 3178773) (lf 3178773))) (node (node (lf 98967322140804) (lf 8855337958876459368472) (lf 98967322140804) (lf 98967322140804)) (node (lf 2105529) (lf 141296371859464) (lf 2105529) (lf 2105529)) (node (lf 197920146980936) (lf 76973062275084) (lf 197920146980936) (lf 197920146980936)) (node (lf 3408193) (lf 1107993268392394820) (lf 3408193) (lf 3408193)))) (node (node (node (lf 86321394720901) (lf 3309943) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719401) (lf 7379508364282998194206) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 945844442769276954) (lf 14027448525) (lf 14027448525)) (node (lf 17114783927) (lf 945847186716147732) (lf 17114783927) (lf 17114783927))) (node (node (lf 30238650343447) (lf 1080956277062393896) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 7600869300864496861228) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917878962176150) (lf 1126030759531855982) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204578824415) (lf 801725400765317146) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 990879889489084556) (lf 8855211853688846254096) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12685107373) (lf 9371873833230728282170) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 9224443968341068857352) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 945847186716409894) (lf 3375389) (lf 3375389))) (node (node (lf 3288670247) (lf 8043492070646436053020) (lf 3288670247) (lf 3288670247)) (node (lf 116561924391109) (lf 17248124940) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129722466349) (lf 1125976880844734476) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342663) (lf 135247849947206) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 22541666230281) (lf 3473751) (lf 137455463252086) (lf 22541666230281)) (node (lf 3154485259) (lf 7600842270470639566876) (lf 3154485259) (lf 3154485259)) (node (lf 114912455598217) (lf 10805690382) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507191861423) (lf 7231871352502177021966) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9961593105863934074890) (lf 3383707) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 168228903354419) (lf 8043699237328807100446) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 1157555957258895398) (lf 1744981) (lf 1744981)) (node (lf 68727732002875) (lf 115454224416788) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 48932092846101) (lf 1117004865827602499) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416639157) (lf 9372026947921477763116) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 9126969352) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 7231871364596804927524) (lf 3252619) (lf 3252619))) (node (node (lf 105014031999119) (lf 9372026932528314974224) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 9372081008709192351820) (lf 12819325087) (lf 12819325087)) (node (lf 1056863) (lf 9002686724887965515788) (lf 1056863) (lf 1056863)) (node (lf 3227943) (lf 97863783202866) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900803498022609028) (lf 3309923) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7315234853) (lf 9150422815860589019164) (lf 7315234853) (lf 7315234853)) (node (lf 120960239378628) (lf 107762944606228) (lf 120960239378628) (lf 120960239378628)) (node (lf 68727597867061) (lf 1107963581578133518) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 783709902542848024) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 8855220874082240544808) (lf 101716973740197) (lf 101716973740197)) (node (lf 990910679573217476) (lf 107762944933956) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144052860663316666) (lf 84672461881366) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50031738724379) (lf 6346364587667236257808) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840795) (lf 9371927869829187059758) (lf 3959840795) (lf 3959840795)) (node (lf 138003407855771) (lf 7231925392399170682888) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326217) (lf 1071946878650204196) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 88519813005320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 801717706734059532) (lf 2105553) (lf 2105553)) (node (lf 3195187) (lf 1098986069003124804) (lf 3195187) (lf 3195187)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468943) (lf 9372080982320913285148) (lf 7449468943) (lf 7449468943)) (node (lf 1071978771065200782) (lf 1157560354231730198) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 69827109511223) (lf 10066509844) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850316) (lf 1134992876326379548) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65425170161715) (lf 9371909852132142661672) (lf 65425170161715) (lf 65425170161715)) (node (lf 103366625961301253300994070) (lf 17248977012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609606975676) (lf 10066903062) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15944730714125) (lf 7379409277394614468624) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078618) (lf 7896134305132256542774) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353243) (lf 115457848393736) (lf 16980353243) (lf 16980353243)) (node (lf 3211543) (lf 7231925408891845099558) (lf 3211543) (lf 3211543))) (node (node (lf 1324087980348211239) (lf 9371864807339775852568) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 9445588753034933305504) (lf 88520081440780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 7449976939) (lf 115458116829196) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 9076897070334237114436) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 7896026205547059920926) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 1157562553523453978) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 882803388063301652) (lf 2039929) (lf 2039929))) (node (node (lf 1252047977422454807) (lf 1080958476085649452) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 135801968418983) (lf 8855247897879028072492) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 7231754255613330292744) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099197104318) (lf 107762474844186) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302559) (lf 7600842263873569800208) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 9150566947541339553850) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 78074720927756) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 115459861659686) (lf 3490077) (lf 3490077))) (node (node (lf 2751766537) (lf 9371657643955939688476) (lf 2751766537) (lf 2751766537)) (node (lf 116561924366468) (lf 1098966829160628236) (lf 116561924366468) (lf 116561924366468)) (node (lf 13429788191944845393964) (lf 675618010907705358) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3440973) (lf 1126034055449444422) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 17314627594) (lf 3457359) (lf 135254024044626) (lf 17314627594)) (node (lf 97318121824393) (lf 6641602571436743295004) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762757849154) (lf 141296773791758) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856700463) (lf 1107963581577723918) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702697) (lf 7600896314765679738910) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 17248321572) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950812216) (lf 1107983372787269652) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782161559) (lf 900818886352986164) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 8043618180232095678508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 9002641686692668473352) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 1125984577425817626) (lf 1056889) (lf 1056889))) (node (node (lf 52228882915343) (lf 8043618164838932889616) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341815) (lf 9298276008120105762874) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 76970511728652) (lf 17114587355) (lf 17114587355)) (node (lf 3473695) (lf 945847188461338662) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188989885655154697) (lf 3375457) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3959808011) (lf 8043591149838238384156) (lf 3959808011) (lf 3959808011)) (node (lf 118760746287240) (lf 1098966829294845966) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144046262788145326) (lf 97866064740366) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113810124972175) (lf 702640711203520528) (lf 113810124972175) (lf 113810124972175)) (node (lf 12215287987) (lf 8043744273325080887326) (lf 12215287987) (lf 12215287987)) (node (lf 64327672045589) (lf 97867339972658) (lf 64327672045589) (lf 64327672045589)) (node (lf 67627146502203) (lf 884756) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 119307280507017) (lf 1144027563506122819) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 8043618181331607306286) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978131) (lf 9224047651573859532808) (lf 67626206978131) (lf 67626206978131)) (node (lf 3326211) (lf 7231925407792333471780) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104910) (lf 7526974227183351070744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 9372026971011221946454) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 7231862344203410636812) (lf 1827033) (lf 1827033)) (node (lf 3195179) (lf 11946262578) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 8043681221830785957916) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806791) (lf 1157509776696098838) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104933028053) (lf 134149948997646) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907356971112272592904) (lf 1143997876692082712) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 134702591025317) (lf 9150404808059149271080) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1056838) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 747680006213517334) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10404224882845128286218) (lf 5829873768000938803216) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 103916399648923) (lf 9371765743541136310324) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869909) (lf 882780301003620360) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 11006738468) (lf 3244303) (lf 3244303))) (node (node (lf 160532187676709) (lf 9371765728147973521432) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105535) (lf 747686057956655112) (lf 2105535) (lf 2105535)) (node (lf 2023663) (lf 7748515293456293724172) (lf 2023663) (lf 2023663)) (node (lf 3424565) (lf 130855037943876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9887797121270329483274) (lf 3277173) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015105872015) (lf 6862963501421172195358) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 801729254693158938) (lf 5436465169) (lf 5436465169)) (node (lf 1684412239320891446) (lf 11006148628) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46732801155093) (lf 1134993975838007326) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 7600842279266732589100) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 16778272890) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243663423) (lf 134150485868566) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 85835946946058649289785356) (lf 6420241635954756255760) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 9372080996614564446262) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 137448081276936) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 107763280150566) (lf 3424537) (lf 3424537))) (node (node (lf 11745435815) (lf 6641539521041959993372) (lf 11745435815) (lf 11745435815)) (node (lf 46734412161093) (lf 747686058225090572) (lf 46734412161093) (lf 46734412161093)) (node (lf 1007723) (lf 137448349712396) (lf 1007723) (lf 1007723)) (node (lf 3293509) (lf 15972810822) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 11074084997) (lf 3293523) (lf 16509747308) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 7600833263271384809500) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4899528773) (lf 747686058359308302) (lf 4899528773) (lf 4899528773)) (node (lf 13503584177088541573166) (lf 9076473702282449567758) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 25840603766799) (lf 3375485) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686381) (lf 8855274911780210950174) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846519874) (lf 1157522971909570598) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1153058410315055288) (lf 945863679390810132) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117659959230615) (lf 1080962874132160564) (lf 117659959230615) (lf 117659959230615)) (node (lf 3825655833) (lf 8043681230626878980140) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 639585918575034376) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 134150754304026) (lf 2105593) (lf 2105593))) (node (node (lf 86440483642843358226989070) (lf 7896107262643771342864) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228309023) (lf 9150512912042392404040) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1107962482066096140) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 9076897053841562697766) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 1342104577880981514) (lf 9371765730346996776988) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 44535388872717) (lf 88520752545812) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 8781532962685419290638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113811198828687) (lf 900799095143686160) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661834789) (lf 9371927861033094037534) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311307530437) (lf 17248436274) (lf 119311307530437) (lf 119311307530437)) (node (lf 13946306040904549089338) (lf 16778215444) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 972878685320454280) (lf 1135026961187029059) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622809) (lf 8855337970971087274030) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 7748326140072920563720) (lf 67626072694811) (lf 67626072694811)) (node (lf 3482023) (lf 107763145932836) (lf 3482023) (lf 3482023))) (node (node (lf 270365) (lf 7600770210677578252312) (lf 270365) (lf 270365)) (node (lf 516153) (lf 9372063014101892137072) (lf 516153) (lf 516153)) (node (lf 1810649) (lf 738667311950757900) (lf 1810649) (lf 1810649)) (node (lf 3326251) (lf 137450899849266) (lf 3326251) (lf 3326251)))) (node (node (node (lf 122891) (lf 3211631) (lf 122891) (lf 122891)) (node (lf 103365905588364) (lf 8043708243428550230044) (lf 103365905588364) (lf 103365905588364)) (node (lf 12322920481182758518798) (lf 1157522970835828758) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 138555110105300) (lf 8781596013080202592270) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 79724190736521) (lf 837755297094647836) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520925874) (lf 7600959370658021179432) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52232641470535) (lf 14094180434) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672658288700) (lf 97866601611286) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120409073901723) (lf 7379400270195359711248) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610995) (lf 9372026952319524274228) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369941) (lf 9224254817156718952456) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 137449960325156) (lf 3457297) (lf 3457297))) (node (node (lf 810742502202318980) (lf 7822320290746845429784) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105533) (lf 141296371548168) (lf 2105533) (lf 2105533)) (node (lf 8121098281) (lf 9076680866765797359628) (lf 8121098281) (lf 8121098281)) (node (lf 3522875) (lf 9076743947946906239044) (lf 3522875) (lf 3522875)))) (node (node (node (lf 95118293049483) (lf 3211639) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176731410574) (lf 7600842271570151194654) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965257) (lf 10805788698) (lf 7583965257) (lf 7583965257)) (node (lf 16712130775) (lf 882796790993436692) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243039680132481045) (lf 918826688061136936) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 101717107957911) (lf 6862999537914772619308) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 137449758998636) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186097745982) (lf 90170288537626) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103914386186381) (lf 7600833256674315042832) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107757) (lf 9371864826031473524794) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 9076743914961557405704) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 9076680881059448520742) (lf 3244315) (lf 3244315))) (node (node (lf 1384489) (lf 7526983236581629083676) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 1157532865769537548) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930564993069) (lf 9224317869750525509644) (lf 59930564993069) (lf 59930564993069)) (node (lf 3227975) (lf 1108000964973576262) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 13221798021) (lf 3539285) (lf 137454926381166) (lf 13221798021)) (node (lf 828759099802173576) (lf 6862972507520915324956) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416009) (lf 1157532865903755278) (lf 5436416009) (lf 5436416009)) (node (lf 16175194319) (lf 84671925010446) (lf 16175194319) (lf 16175194319))) (node (node (lf 43432789794827) (lf 3506557) (lf 43432789794827) (lf 43432789794827)) (node (lf 8855234388183685070992) (lf 7600959365160463040542) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14363033811) (lf 17248337958) (lf 14363033811) (lf 14363033811)) (node (lf 69827377979483) (lf 1107993268392067092) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 13745439023113) (lf 1080973869248479299) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 8043708252224643252268) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 9224011622776840503304) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 1071941381092376602) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550765582) (lf 7896125277042280857616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 9371927886321861476428) (lf 8523341855) (lf 8523341855)) (node (lf 778333) (lf 82472767504396) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 7748515314347014651954) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261177481) (lf 3195235) (lf 110512261177481) (lf 110512261177481)) (node (lf 1342130966965370890) (lf 7896044218846057807900) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 12249124504285802504204) (lf 90170758299668) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140753663295664) (lf 78072573902862) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 927837191354318991) (lf 1134986279256612880) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64325524299797) (lf 8855211866882985787432) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470319301) (lf 141300398080068) (lf 134704470319301) (lf 134704470319301)) (node (lf 139654890217690) (lf 134148204101652) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 50029859676187) (lf 1135043453861691459) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341811) (lf 8855364992568851546158) (lf 4228341811) (lf 4228341811)) (node (lf 121510733439131) (lf 9224110701968642834440) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178761) (lf 11006427172) (lf 3178761) (lf 3178761))) (node (node (lf 1319069) (lf 6641602569237720039448) (lf 1319069) (lf 1319069)) (node (lf 466993) (lf 17247862817) (lf 466993) (lf 466993)) (node (lf 1777873) (lf 801717704183922700) (lf 1777873) (lf 1777873)) (node (lf 3359023) (lf 13153910852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403045515) (lf 3375473) (lf 10403045515) (lf 10403045515)) (node (lf 3288719399) (lf 9298140883638609985564) (lf 3288719399) (lf 3288719399)) (node (lf 130856783577295) (lf 141297311383574) (lf 130856783577295) (lf 130856783577295)) (node (lf 1135043461982617780) (lf 9076870019049658892302) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 114908697059465) (lf 963856087936163868) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 8855364989270316662824) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 15973228654) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245757) (lf 9002893895968383074326) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 981886983818403978) (lf 9371648630159615164432) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1126004373065261234) (lf 9150485880549023481910) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389369885) (lf 1071931485487415304) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 9003083054849314373668) (lf 3277077) (lf 3277077))) (node (node (lf 98967590576260) (lf 9150485864056349065240) (lf 98967590576260) (lf 98967590576260)) (node (lf 1450145) (lf 1157559253780561928) (lf 1450145) (lf 1450145)) (node (lf 197920146980904) (lf 1071933684510670860) (lf 197920146980904) (lf 197920146980904)) (node (lf 3440961) (lf 1126007667170312260) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112709673787525) (lf 3342711) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719377) (lf 8043591150937750011934) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 1157559254988521498) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 1071947978161569812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836387863) (lf 1116985074618228776) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841239) (lf 7822230229749414133804) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 1108019659557224564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578824383) (lf 97866870046746) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 990895282853224602) (lf 9371720687753653223440) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685107357) (lf 8043735281518988918842) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 9076897037348888281096) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 91266713436198) (lf 3391773) (lf 3391773))) (node (node (lf 3825541159) (lf 8855148809891132719132) (lf 3825541159) (lf 3825541159)) (node (lf 954875284611965060) (lf 88520082161676) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 68726792233005) (lf 9003083041655174840332) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424585) (lf 137447141638214) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 40133852274697) (lf 3539287) (lf 1071972167417954386) (lf 40133852274697)) (node (lf 7181033517) (lf 8043564128240474112028) (lf 7181033517) (lf 7181033517)) (node (lf 119310502109321) (lf 9530515470) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718415) (lf 91268994875406) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105864873598986) (lf 3408255) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 168229171789875) (lf 9371864810638310735902) (lf 168229171789875) (lf 168229171789875)) (node (lf 51132995625029) (lf 1098969579348983846) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727731871803) (lf 134148203790356) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054144109948558278664) (lf 1135019264605519939) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12416639145) (lf 9372080991117006307372) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 945830694041583624) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 747687702794911780) (lf 3260675) (lf 3260675))) (node (node (lf 122606218043535) (lf 5829873772398985314328) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 9150548944137946316878) (lf 17114325179) (lf 17114325179)) (node (lf 761945) (lf 7231817308207136849932) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 1071954575231598642) (lf 3260711) (lf 3260711)))) (node (node (node (lf 900812294115631236) (lf 3342691) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7315234829) (lf 9297996768450533867548) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989720716) (lf 1318932) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675407239156768852) (lf 1125977980356050958) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 26939175854093) (lf 810731500307120152) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025331) (lf 9150368779262130241576) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269854716114) (lf 1071964470836232225) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138555311210682) (lf 7231862349700968775702) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 32437673615371) (lf 7379382255796850196496) (lf 32437673615371) (lf 32437673615371)) (node (lf 8254873651) (lf 9150666020136072118318) (lf 8254873651) (lf 8254873651)) (node (lf 1126021967399051474) (lf 801715505160667144) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178765) (lf 1098968476817080356) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 7600842268271616311320) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 74775447896072) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 9002812825677532119052) (lf 1712289) (lf 1712289)) (node (lf 3277107) (lf 1107993268392083524) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 6346436652957855711262) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1125988427595989014) (lf 1712209) (lf 1712209)) (node (lf 66528440148023) (lf 1125982378402168852) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850312) (lf 810734798842003486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 30239992635415) (lf 9372026945722454507560) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 16510099574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606779068) (lf 1125982378402562070) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 33537051025429) (lf 7526983229984559317008) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 9371900852629469298742) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 9127690248) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 801731997835083814) (lf 3277079) (lf 3277079))) (node (node (lf 161631296618535) (lf 7896134288639582126104) (lf 161631296618535) (lf 161631296618535)) (node (lf 565315) (lf 725162012774154252) (lf 565315) (lf 565315)) (node (lf 8255283307) (lf 9396125708) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 9224471022924181962820) (lf 3547567) (lf 3547567)))) (node (node (node (lf 6346382602072256233604) (lf 3506553) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670225) (lf 8043600158137004769310) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 747687708901818404) (lf 16174948557) (lf 16174948557)) (node (lf 8121147509) (lf 97861232902164) (lf 8121147509) (lf 8121147509))) (node (node (lf 1252047979033067543) (lf 1116987273641484332) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 135801968418967) (lf 9150395803058917769260) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 630578719320277000) (lf 5973401673) (lf 5973401673)) (node (lf 9445881518900173848766) (lf 882790196608270362) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 17044242358287) (lf 7379517363785671557136) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091061) (lf 9298140900131284402234) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 9224011624975863758860) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 11140956198) (lf 3522845) (lf 3522845))) (node (node (lf 3288670217) (lf 6346436651858344083484) (lf 3288670217) (lf 3288670217)) (node (lf 47834058006599) (lf 1157559254048997388) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 882783596853755918) (lf 1957999) (lf 1957999)) (node (lf 3457357) (lf 1126035154961088582) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 1138821) (lf 3162451) (lf 137453047332946) (lf 1138821)) (node (lf 101716168335497) (lf 6862963500321660567580) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 725162012908371982) (lf 1646665) (lf 1646665)) (node (lf 61030076637231) (lf 1125977980355641358) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7527046286980976582788) (lf 3244411) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 7822257243650597011486) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1157559255659610148) (lf 1728595) (lf 1728595)) (node (lf 136905775554777) (lf 1125997771565187092) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118209782210711) (lf 918833285130903604) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 8855274919476792344620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 9224002615577585745928) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 115459056353306) (lf 1056881) (lf 1056881))) (node (node (lf 52231030431771) (lf 7527172381168909221904) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 9372080998813587701818) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 9395404812) (lf 14967070879) (lf 14967070879)) (node (lf 3490079) (lf 9002956955159259398182) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989886728896521) (lf 3408225) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7181131823) (lf 6863008536317934354460) (lf 7181131823) (lf 7181131823)) (node (lf 118761216090248) (lf 1157559254183215118) (lf 118761216090248) (lf 118761216090248)) (node (lf 1974385) (lf 882783596988366862) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 756683906732064784) (lf 113811198713999) (lf 113811198713999)) (node (lf 12483723443) (lf 8855419026968287068190) (lf 12483723443) (lf 12483723443)) (node (lf 64327135043605) (lf 11945787425) (lf 64327135043605) (lf 64327135043605)) (node (lf 13946306041455445885018) (lf 15972810772) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 828750302635278472) (lf 1135023662652096579) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 9297996778346138517550) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278171) (lf 7231817306008113594376) (lf 51133398278171) (lf 51133398278171)) (node (lf 3350935) (lf 801730898323456036) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843072142) (lf 8043483061248158040088) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 9372062999808240975958) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 738667309400621068) (lf 1827025) (lf 1827025)) (node (lf 3244331) (lf 130853829984306) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1812045835) (lf 3342697) (lf 1812045835) (lf 1812045835)) (node (lf 846773498580074636) (lf 7600977378459460927516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61029271330887) (lf 738678859641421846) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104933028021) (lf 135249460641806) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849072140) (lf 711654507528044572) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702859460773) (lf 9371765736944066543656) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 2105414) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732019261) (lf 91269531746326) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10404368998033204142090) (lf 6346382602065745772560) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 138001394393267) (lf 8043618184630142189620) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869901) (lf 8781532959386884407304) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 130852890460196) (lf 3293455) (lf 3293455))) (node (node (lf 99517413531813) (lf 7379535382582227583000) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 882794046778015752) (lf 1548473) (lf 1548473)) (node (lf 1958055) (lf 882782500026875916) (lf 1958055) (lf 1958055)) (node (lf 3359031) (lf 134153572876356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9887797121271134789642) (lf 3309941) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 131403384938639) (lf 7527046288075924013086) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 882794047985975322) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537855774774) (lf 945846087204503572) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801187861) (lf 774711499381112872) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 8855220876281263800364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 17249026170) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457138711704186634747998) (lf 135249997512726) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85837127663781805736280084) (lf 6641602564839673528336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 9298059835337991585850) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 945830695786921992) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 7748515307749944885286) (lf 3473689) (lf 3473689))) (node (node (lf 12282306727) (lf 6715326497336932417564) (lf 12282306727) (lf 12282306727)) (node (lf 1459208065542299714) (lf 801729253753634828) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 68727060930667) (lf 945832894810177548) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 16375513158) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 13221568645) (lf 3342675) (lf 16778215532) (lf 13221568645)) (node (lf 828759099802173604) (lf 8043555121041219354652) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 40136939708425) (lf 1157516373229092878) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666798638) (lf 6567734522651896659982) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 43432789811215) (lf 3391869) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653521) (lf 9150422816960100646942) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 882796797234806822) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410180837560) (lf 107759387836436) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 963870386419859607) (lf 1116991671687995444) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639543) (lf 8855337969871575646252) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 78074452492296) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 135250265948186) (lf 2105585) (lf 2105585))) (node (node (lf 86441664234464075638292494) (lf 8043681215233716191248) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341879) (lf 9150548940839411433544) (lf 8523341879) (lf 8523341879)) (node (lf 17114587343) (lf 1125976880844013580) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 9224480013630762303526) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (node (lf 1342130966965370924) (lf 7379535384781250838556) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 51132458639373) (lf 88521021014036) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663541456) (lf 9076680867865308987406) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 783713206245908618) (lf 954842291477438480) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 29140480991253) (lf 9372026940224896368670) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771155) (lf 1157559256599134258) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204713140443) (lf 1098993765584617492) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1269787) (lf 1117024657037197379) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9150485876150976970798) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 9224065665972369047560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 7748515306650433257508) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 7895918115857467949080) (lf 270361) (lf 270361)) (node (lf 516145) (lf 9372081028500401651824) (lf 516145) (lf 516145)) (node (lf 1810641) (lf 9002749775282748817420) (lf 1810641) (lf 1810641)) (node (lf 3375405) (lf 9002956961756329164850) (lf 3375405) (lf 3375405)))) (node (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 103365704188044) (lf 8043735265026314502172) (lf 103365704188044) (lf 103365704188044)) (node (lf 12322920488879407095822) (lf 882794047717539862) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 138555110105268) (lf 1071934784022609934) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 97316511015053) (lf 900805692213452828) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098979476296319140) (lf 7822320299542938452008) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65427317907539) (lf 17248698450) (lf 65427317907539) (lf 65427317907539)) (node (lf 114852675792889672121417788) (lf 882787995034877974) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 837756402579759242) (lf 7600761199080276983824) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 138001528610971) (lf 9372062981116543303732) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241820701) (lf 9127378952) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 945846088949710884) (lf 3490065) (lf 3490065))) (node (node (lf 98967590600869) (lf 7896107267041817853976) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515697) (lf 10805641224) (lf 1515697) (lf 1515697)) (node (lf 7583899689) (lf 9224254819355742208012) (lf 7583899689) (lf 7583899689)) (node (lf 3350935) (lf 9224317900536851087428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112710479093899) (lf 3252619) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715618958) (lf 8043564129339985739806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436416017) (lf 10335821850) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 91264163037204) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1243039680132513813) (lf 927833887450095656) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 135802102669491) (lf 7379508371979579588652) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068439) (lf 141304022384748) (lf 135804653068439) (lf 135804653068439)) (node (lf 115457138711701987074490430) (lf 91269800181786) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121506572230797) (lf 7895981161854204739600) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 8043708259921224646714) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 1098953083654602760) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 9224254833649393369126) (lf 3277083) (lf 3277083))) (node (node (lf 22542605918217) (lf 7600770212876601507868) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 88520081850380) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930637) (lf 1071933684510982156) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260743) (lf 1126015363751493702) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 882795696314450053) (lf 3359063) (lf 135256305746036) (lf 882795696314450053)) (node (lf 828759099802157192) (lf 7379481341585722294300) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5973286921) (lf 88520216068110) (lf 5973286921) (lf 5973286921)) (node (lf 140203907735759) (lf 9224065669270903930894) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43433863536651) (lf 3539325) (lf 43433863536651) (lf 43433863536651)) (node (lf 1466419) (lf 8043681222930297585694) (lf 1466419) (lf 1466419)) (node (lf 14631469267) (lf 141298385125414) (lf 14631469267) (lf 14631469267)) (node (lf 69827377979451) (lf 1126007667169984532) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 48929945346069) (lf 1117002666804314179) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120639529) (lf 8855419034664868462636) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 882780298318872584) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 1098962979259252762) (lf 3219847) (lf 3219847))) (node (node (lf 87421577519247) (lf 9371864802941729341456) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 9372026965513663807564) (lf 12819325111) (lf 12819325111)) (node (lf 778329) (lf 7748308127873434304524) (lf 778329) (lf 778329)) (node (lf 3162407) (lf 8781532982476628590642) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 8043618171436002656284) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 141298250317844) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 1071934784022298638) (lf 2007157) (lf 2007157))) (node (node (lf 927837191354310794) (lf 756688304778575896) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 64324987297813) (lf 7379481348182792060968) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 13154656324) (lf 134704738771141) (lf 134704738771141)) (node (lf 139654890217658) (lf 1108019656671526932) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 32437539397643) (lf 1144052852273938499) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228341787) (lf 9150512897748741242926) (lf 4228341787) (lf 4228341787)) (node (lf 138003676356819) (lf 7231871349203642138632) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211529) (lf 945846087204782116) (lf 3211529) (lf 3211529))) (node (node (lf 1319065) (lf 7379472332187444281368) (lf 1319065) (lf 1319065)) (node (lf 1056825) (lf 725156514947497992) (lf 1056825) (lf 1056825)) (node (lf 2105561) (lf 97865930522636) (lf 2105561) (lf 2105561)) (node (lf 3506479) (lf 107759387852868) (lf 3506479) (lf 3506479)))) (node (node (node (lf 84671925944459) (lf 3457393) (lf 84671925944459) (lf 84671925944459)) (node (lf 3154436111) (lf 9371927859933582409756) (lf 3154436111) (lf 3154436111)) (node (lf 122059751022734) (lf 1071945232067444758) (lf 122059751022734) (lf 122059751022734)) (node (lf 2023543) (lf 9224480000436622770190) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559503) (lf 981870486714081308) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508531) (lf 9150512894450206359592) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 17248927854) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664395965) (lf 9076680872263355498518) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 981886983952621706) (lf 6346391609265000529936) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1126004373065261210) (lf 9371846809433940754486) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853205) (lf 1098953083654291464) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 9076897052742051069988) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 9298059816646293913624) (lf 1368103) (lf 1368103)) (node (lf 2105521) (lf 1107974028146950152) (lf 2105521) (lf 2105521)) (node (lf 197919609782312) (lf 1098955282677547020) (lf 197919609782312) (lf 197919609782312)) (node (lf 3473729) (lf 9076870048736472842308) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703087) (lf 6863008537417445982238) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 1107974029354909722) (lf 16174948559) (lf 16174948559)) (node (lf 16577650871) (lf 1098969576328445972) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 1134999473396146216) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322675) (lf 7896017206044386557996) (lf 135802505322675) (lf 135802505322675)) (node (lf 1108007568621101206) (lf 630578715964833800) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445881521099734106334) (lf 801725403315453978) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117414157133615939724) (lf 7379481334988652527632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 8043744288718243676218) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 9224479997138087886856) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 1098969576328708134) (lf 3440925) (lf 3440925))) (node (node (lf 2751782921) (lf 9150296715071022415900) (lf 2751782921) (lf 2751782921)) (node (lf 112163609419908) (lf 141296640294924) (lf 112163609419908) (lf 112163609419908)) (node (lf 13429788193594314407980) (lf 9224443970540092112908) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3457353) (lf 1126030756914511942) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 40134926016521) (lf 3359067) (lf 9076897078030818508882) (lf 40134926016521)) (node (lf 3959791627) (lf 9371729701549977747484) (lf 3959791627) (lf 3959791627)) (node (lf 118761216090308) (lf 17248141326) (lf 118761216090308) (lf 118761216090308)) (node (lf 17114718383) (lf 9076545759876487626766) (lf 17114718383) (lf 17114718383))) (node (node (lf 87420906365067) (lf 3506559) (lf 87420906365067) (lf 87420906365067)) (node (lf 168229171806259) (lf 7896134291938117009438) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158341) (lf 1157559255793827878) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243630683) (lf 135247849635860) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 84628054252200188107210772) (lf 1080977167783411779) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 7379508373079091216430) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 74774038609928) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 91270471270436) (lf 3285391) (lf 3285391))) (node (node (lf 7010483411371519295630) (lf 6346382606463792283672) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819292335) (lf 9150666037728258162766) (lf 12819292335) (lf 12819292335)) (node (lf 1056857) (lf 84671790792716) (lf 1056857) (lf 1056857)) (node (lf 3309863) (lf 1098976173398474802) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900812294652502148) (lf 3178857) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926403915789) (lf 9371783744745506291740) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960239378572) (lf 17247862804) (lf 120960239378572) (lf 120960239378572)) (node (lf 1675407239156768820) (lf 115458251046926) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 26939175837705) (lf 900803493190197272) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915996995749) (lf 7379508369780556333096) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098997070630109380) (lf 1126007669787672644) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139654822838458) (lf 738672806958759958) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 50029859659787) (lf 7526956208386795044880) (lf 50029859659787) (lf 50029859659787)) (node (lf 67623924949019) (lf 9298239972726016966702) (lf 67623924949019) (lf 67623924949019)) (node (lf 999920078253867162) (lf 97865662087176) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 1107975676206039076) (lf 3244301) (lf 3244301))) (node (node (lf 1315079681447624741) (lf 7379508360984463310872) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564857) (lf 725162012505718792) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 9076599801972504543244) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309875) (lf 1126007667170000964) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 7379454321087469649950) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465229) (lf 738678859909857306) (lf 5436465229) (lf 5436465229)) (node (lf 69826975031351) (lf 10334978068) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252833928) (lf 837756396606275614) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424633258023) (lf 9372062974519473537064) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 17248993398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609204125884) (lf 115458787917846) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 51129237069845) (lf 7895918111459421437968) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124085) (lf 9150666024534118629430) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 130851011411976) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 97867675353126) (lf 3326231) (lf 3326231))) (node (node (lf 161631833489447) (lf 9372026936926361485336) (lf 161631833489447) (lf 161631833489447)) (node (lf 581699) (lf 725164211797442572) (lf 581699) (lf 581699)) (node (lf 893035) (lf 130851279847436) (lf 893035) (lf 893035)) (node (lf 3178821) (lf 9224480030123436720196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7526974222789667537028) (lf 3539321) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703081) (lf 9371765731446508404766) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 882795697723179044) (lf 14027432081) (lf 14027432081)) (node (lf 66528440393817) (lf 11945787412) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1252047979033116695) (lf 1135001672419401772) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 135802505322647) (lf 9371756731943835041836) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 76974940848136) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 8781532969282489057306) (lf 2105473) (lf 2105473))) (node (node (lf 34636696870935) (lf 7600878292670588829712) (lf 34636696870935) (lf 34636696870935)) (node (lf 12684992669) (lf 9371927876426256826426) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 675616911396077580) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 134151559610406) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824421) (lf 6862945485923151052828) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027664488512367419458) (lf 1107974028415385612) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 69826572574827) (lf 78070023356430) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539277) (lf 14093746258) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 1130628) (lf 3195219) (lf 15972810860) (lf 1130628)) (node (lf 97318121808009) (lf 7379472334386467536924) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453701) (lf 725164211931660302) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438094895) (lf 7231799294908138962958) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1171471) (lf 3277179) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 7896044219945569435678) (lf 11879686313) (lf 11879686313)) (node (lf 1522263958689046594) (lf 1107975679092113444) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1153058410315284696) (lf 107756837699604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 100066162573463) (lf 963869282075697204) (lf 100066162573463) (lf 100066162573463)) (node (lf 9076653869361651826838) (lf 9297996777246626889772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 639585915219591176) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 10335649818) (lf 2105599) (lf 2105599))) (node (node (lf 34636696838159) (lf 7600959357463881646096) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 9371864833728054919240) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 1071933684510261260) (lf 14967038159) (lf 14967038159)) (node (lf 3522847) (lf 9076743931454231822374) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188989886728962057) (lf 3440993) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7181033483) (lf 7379517370382741323804) (lf 7181033483) (lf 7181033483)) (node (lf 972891882211803272) (lf 1107974028549603342) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584211053) (lf 107761669537806) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938911371) (lf 774698305241579536) (lf 96217938911371) (lf 96217938911371)) (node (lf 12483739827) (lf 9150566932148176764958) (lf 12483739827) (lf 12483739827)) (node (lf 102762089264516544363790356) (lf 11946696754) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13946306041455445884986) (lf 16375513108) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 972865490711134344) (lf 1080981565829988419) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12416524441) (lf 9371783754641110941742) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978075) (lf 693629114103578632) (lf 67626206978075) (lf 67626206978075)) (node (lf 3416479) (lf 97867541135396) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 6862900447727854010392) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 9372026973210245202010) (lf 17114325151) (lf 17114325151)) (node (lf 2105567) (lf 90169349013516) (lf 2105567) (lf 2105567)) (node (lf 3260715) (lf 134152364916786) (lf 3260715) (lf 3260715)))) (node (node (node (lf 106507) (lf 3178861) (lf 106507) (lf 106507)) (node (lf 103365905588388) (lf 8043699236229295472668) (lf 103365905588388) (lf 103365905588388)) (node (lf 61028197523471) (lf 1157516373765963798) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641074869) (lf 137448483930126) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849072136) (lf 774704902311346204) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 846777897163571364) (lf 7379535391378320605224) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 65426915254355) (lf 130852689133638) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329366109) (lf 7748380190965030502422) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404369013426366930954) (lf 6420169578360718196752) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 138001394393243) (lf 9371864822732938641460) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369947) (lf 9002893888271801679880) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 134151425392676) (lf 3408145) (lf 3408145))) (node (node (lf 99517145063557) (lf 8043618169236979400728) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548465) (lf 1157532865501102088) (lf 1548465) (lf 1548465)) (node (lf 2023591) (lf 8781532961585907662860) (lf 2023591) (lf 2023591)) (node (lf 3506487) (lf 135253084520516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 95117487743115) (lf 3342709) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780697969049742) (lf 8043555122140730982430) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 882790198017556506) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 1098968476816801812) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243022086335823893) (lf 810740296400142376) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 93696104730989123407757334) (lf 9297942734051098345516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068499) (lf 1157555960211685458) (lf 135804653068499) (lf 135804653068499)) (node (lf 115457138711704186634747966) (lf 137449020801046) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85837127663781805736280076) (lf 6862963493724590800912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 8043699252721969889338) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 8781596009781667708936) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 8781532975879558823974) (lf 3490073) (lf 3490073))) (node (node (lf 12282355879) (lf 6862900449926877265948) (lf 12282355879) (lf 12282355879)) (node (lf 1459212463588810818) (lf 882794047046451212) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 68726792478797) (lf 9002956940865608237068) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162439) (lf 16509747270) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 11074117765) (lf 3391829) (lf 134156391448686) (lf 11074117765)) (node (lf 792726454291169416) (lf 9297933718055750565916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4899528713) (lf 801729253887852558) (lf 4899528713) (lf 4899528713)) (node (lf 13503584176538449985582) (lf 7231817309306648477710) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 43433863553039) (lf 3416479) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 9297996769550045495326) (lf 16174686377) (lf 16174686377)) (node (lf 119861130461395) (lf 91270270205990) (lf 119861130461395) (lf 119861130461395)) (node (lf 2056315) (lf 1071964470836232212) (lf 2056315) (lf 2056315))) (node (node (lf 117659959279767) (lf 1135006070465912884) (lf 117659959279767) (lf 117659959279767)) (node (lf 3825639449) (lf 7600977387255553949740) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 8781289765007005958152) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 137449289236506) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550798358) (lf 9371846788543219826704) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 9372026963314640552008) (lf 4228243487) (lf 4228243487)) (node (lf 14966972575) (lf 5682272791614206427148) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 882803388197666866) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130966160048138) (lf 7600896313666168111132) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 59928551661581) (lf 84671052595220) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663541424) (lf 9224254820455253835790) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 927828394321764490) (lf 1080943082922860560) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987412517) (lf 6641602578033813061672) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785989) (lf 1157560356110778418) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067032763) (lf 1108000964973576212) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 17044376608779) (lf 1135039055815114819) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094124059) (lf 9371864819434403758126) (lf 4094124059) (lf 4094124059)) (node (lf 12765696389844770185242) (lf 90169080578056) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3547567) (lf 9002893903664964468772) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 8043492068447412797464) (lf 270353) (lf 270353)) (node (lf 1056831) (lf 88520216551438) (lf 1056831) (lf 1056831)) (node (lf 2105565) (lf 91268860657676) (lf 2105565) (lf 2105565)) (node (lf 3391789) (lf 1071954575231909938) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 846773498580074636) (lf 8855419025868775440412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967695) (lf 10805755926) (lf 131405666967695) (lf 131405666967695)) (node (lf 136355885252788) (lf 1107963581578444814) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 114908697059469) (lf 918820090991370268) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098981675319574692) (lf 9371846801737359360040) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003847) (lf 1319020) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792886373586534460) (lf 107762206408726) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 981871590655615114) (lf 7895909104260166680592) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 138001260109979) (lf 8043618185729653817398) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369933) (lf 945830694041993224) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 9002956954059747770404) (lf 3522833) (lf 3522833))) (node (node (lf 94569275629700) (lf 8043681219631762702360) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515681) (lf 17248092168) (lf 1515681) (lf 1515681)) (node (lf 8120770601) (lf 9395814412) (lf 8120770601) (lf 8120770601)) (node (lf 3375425) (lf 1071964470836559940) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552835723) (lf 3277175) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 6862999530218191224862) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 17248239642) (lf 7583965201) (lf 7583965201)) (node (lf 17114783959) (lf 11140382740) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 963862685005930536) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7527082324569524437036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621101266) (lf 1157560360137310318) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204578889967) (lf 9076545766473557393434) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 846764701413228684) (lf 8043555114444149587984) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107381) (lf 9298086856935755857978) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 1125974681821478920) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 11140644902) (lf 3293467) (lf 3293467))) (node (node (lf 2751782949) (lf 7895918118056491204636) (lf 2751782949) (lf 2751782949)) (node (lf 117111747289221) (lf 10805673996) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727060930605) (lf 1098955282677858316) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293511) (lf 130849266565190) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1122313) (lf 3424599) (lf 137455329034356) (lf 1122313)) (node (lf 3959808045) (lf 7527055294175667142684) (lf 3959808045) (lf 3959808045)) (node (lf 99135164195684672269221896) (lf 9529729038) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203907735727) (lf 90169483231246) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439284441139) (lf 7600977379558972555294) (lf 32439284441139) (lf 32439284441139)) (node (lf 14631485651) (lf 1071947981584711718) (lf 14631485651) (lf 14631485651)) (node (lf 68727732002907) (lf 573460) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 48929945329673) (lf 1135017065582231619) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639513) (lf 9298140892434703007788) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 74771488473096) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 1107970178648211482) (lf 3227907) (lf 3227907))) (node (node (lf 122606218076303) (lf 7896134284241535614992) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 9372062994310682837068) (lf 12819325103) (lf 12819325103)) (node (lf 778321) (lf 675616917167456268) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 11945951282) (lf 3211559) (lf 3211559)))) (node (node (node (lf 756688309946753156) (lf 3260771) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3020201997) (lf 8855274910680699322396) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 91270269943828) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867093) (lf 1098956382189174798) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 774702703288090648) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 7600842277067709333544) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 17248583748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144052860663316666) (lf 1126034055449444372) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50029725442059) (lf 5756068777307456864272) (lf 50029725442059) (lf 50029725442059)) (node (lf 67624193450011) (lf 9371873826633658515502) (lf 67624193450011) (lf 67624193450011)) (node (lf 122610245066907) (lf 91268592222216) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 90167201808420) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 7527046284777389129752) (lf 1319057) (lf 1319057)) (node (lf 1056817) (lf 725157614459142152) (lf 1056817) (lf 1056817)) (node (lf 1777825) (lf 7748434228663000907788) (lf 1777825) (lf 1777825)) (node (lf 3162419) (lf 1071964470836248644) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 9372026939125384740892) (lf 7449468967) (lf 7449468967)) (node (lf 1071978771065200782) (lf 1157559254720086038) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 69827109511255) (lf 747680004065902612) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6493974569610265067656) (lf 1116978477548462108) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638307680295) (lf 9150548923247225389096) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151174) (lf 16375881844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609606975708) (lf 9224254824853300346902) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1286173) (lf 6862900443329807499280) (lf 1286173) (lf 1286173)) (node (lf 1126003273486450842) (lf 9371864823832450269238) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832853197) (lf 1107960283043250184) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 9224480012531250675748) (lf 3326229) (lf 3326229))) (node (node (lf 30239724216359) (lf 9371846792941266337816) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105505) (lf 725157614727577612) (lf 2105505) (lf 2105505)) (node (lf 197920146653224) (lf 1125976880844423180) (lf 197920146653224) (lf 197920146653224)) (node (lf 3506497) (lf 9224444001326417690692) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288702993) (lf 7600878300367170224158) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 1157560354500165658) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371592886) (lf 1107976775717404692) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 47832447049751) (lf 918828887084392492) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 8043591158634331406380) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 6567671468958578475016) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 882790194058133530) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282853224588) (lf 7527055287578597376016) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058221) (lf 8855419042361449857082) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 7231763265011608305676) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 1107976775717666854) (lf 3473693) (lf 3473693))) (node (node (lf 26940786647049) (lf 9297870667660967264284) (lf 26940786647049) (lf 26940786647049)) (node (lf 116561655931012) (lf 1071945231396356108) (lf 116561655931012) (lf 116561655931012)) (node (lf 13429734148749316948012) (lf 9224470992137856385036) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391821) (lf 1108019656671526982) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 40134926082057) (lf 3391835) (lf 9224471030620763357266) (lf 40134926082057)) (node (lf 7181131821) (lf 6862999529118679597084) (lf 7181131821) (lf 7181131821)) (node (lf 972891882211803272) (lf 945844441963970574) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040714415) (lf 7231925395697705566222) (lf 16040714415) (lf 16040714415))) (node (node (lf 96216999387275) (lf 3539327) (lf 96216999387275) (lf 96216999387275)) (node (lf 102816619602099) (lf 8043708244528061857822) (lf 102816619602099) (lf 102816619602099)) (node (lf 46734814781461) (lf 1157560355305472038) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243630651) (lf 137447141326868) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 84628054252200188107210760) (lf 1117005965339246659) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 7600878309163263246382) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1125974681820758024) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 7748380198661611896868) (lf 3293443) (lf 3293443))) (node (node (lf 8191075032088930599054) (lf 6862891440528599253016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292319) (lf 9372026969911710318676) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 7748326142271943819276) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326247) (lf 1125997771565350962) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900812294652559497) (lf 3211625) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 90673421238059478307602444) (lf 7527172387765978988572) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989720716) (lf 141303619682324) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675405039931916340) (lf 9530343438) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 44531361882121) (lf 1080947480969371672) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460787) (lf 7379517376979811090472) (lf 134702859460787) (lf 134702859460787)) (node (lf 1098999269653364932) (lf 573473) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072701) (lf 90170020102166) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 7600743184681767469072) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254873627) (lf 9372026949020989390894) (lf 8254873627) (lf 8254873627)) (node (lf 1126021967399051418) (lf 882780298453483528) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3293453) (lf 1125990074983956516) (lf 3293453) (lf 3293453))) (node (node (lf 160531650773029) (lf 7379517368183718068248) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564849) (lf 725164211529007112) (lf 1564849) (lf 1564849)) (node (lf 876611) (lf 882782497476739084) (lf 876611) (lf 876611)) (node (lf 3326259) (lf 115461874925636) (lf 3326259) (lf 3326259)))) (node (node (node (lf 42334217805837) (lf 3195253) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 8043537107742221467678) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465225) (lf 747686059164614682) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537923154006) (lf 882795691481792532) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 29139004497941) (lf 981871586225709086) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258007) (lf 6641611587432091074604) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038389123694614) (lf 16778215457) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 10067214358) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025421) (lf 8043492064049366286352) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124077) (lf 9372026953419035902006) (lf 4094124077) (lf 4094124077)) (node (lf 16980353237) (lf 134149546344456) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 9076599816266155704358) (lf 3375385) (lf 3375385))) (node (node (lf 161631833538599) (lf 6346391615862070296604) (lf 161631833538599) (lf 161631833538599)) (node (lf 680003) (lf 738678858970333196) (lf 680003) (lf 680003)) (node (lf 8255299691) (lf 134149814779916) (lf 8255299691) (lf 8255299691)) (node (lf 3195205) (lf 14093533254) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 7379535385880762466334) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 90170758578212) (lf 16174948553) (lf 16174948553)) (node (lf 8121131097) (lf 945853783786012692) (lf 8121131097) (lf 8121131097))) (node (node (lf 100615985504407) (lf 1135002771931029550) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 9371765739143089799212) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 7748263089678137262088) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 9076680874462378754074) (lf 1056895) (lf 1056895))) (node (node (lf 52228882915351) (lf 7896026197850478526480) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091053) (lf 9298239979323086733370) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 738667307118788620) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 135251071254566) (lf 3408159) (lf 3408159))) (node (node (lf 101716168335525) (lf 7379454319987958022172) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468216364308684866) (lf 1157562552583929868) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 69826572574799) (lf 9529622542) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359055) (lf 130855977467986) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p30221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6262dc8189002e16d421241898e0e1c2c5b0870d16be1c245b185b90b6a0f541e885cb158a06245e88427042a17bc2f68aff16ae07141f58b430ca618e45e941898e0e1c345af870b16c2172c562870916c609f401a8033138626040d6846f03122d5c2a785ed0e52015c06487470e4e1fdc21947298e0e1c345af870916c617b45fa805b14550626383870d16be1c2c5b085cb158a00cc4c08035138600b4894827d0b7216bc0c4843f07d61ca453e8aff00b228ae88e8a2a94fb1c1c3868b5f0e162d842e58ac50e120f541e5824f224a071432947298e121c1c5b1870b16c22d6c31b870d16be0f541e58bf517f617bc32990df15fd0626383870d16be11bc3858b610a1606b402b80c90e8e1d243a587270e521cac3b987630faa20a408f8189145601b4003418981de1c243838b630dfa169c1eb83c30aa60db42cf81670772062409681a114f901be0378006a257418c3f35129862a0c5c5628035138509f613e827f158a00cc4c05127911e2232656c7e50f26070a642c7910fc720843f14c3f995a30fc64251258e121c1c5b1870b16c22d6c31b8cd88ed31cbc3b45123827231e634d8c78a2430f943eec5c10fba447e43f8830a23b16bc1eb83cb02ed30fe1568c3ea2370d3c153511980a60552404c48b0e37000c404884f0e35445e1a7814ca22b06540a751138b7216d40088009084d44460ed8025221f1e54399c87f0e65443684d81dea17701c40bb479f8f3e42ec200510b85b642e2884c053000d441e15a81c2a20b1c1c2c685bc941f15242b590da940b28141b1835f141d2816502836b147521de43b87d2a1b7436c0b451038786169c0d15101836605ca87fc59f219e43a44114897912e226444550fd83660dcc1ca83d8a1f7124c29e50f98a2a12ea319c70d08fe18ca5f5cbe717d60f6261ac70d0c6530ce61a8c3307b143de3e883b8a06b1784594c5c1206a08ba549c6270c1929a6549808f011a29a2549ca9301162ca2875d0eb077143d6028807aa1e713f486d50f18e5e20ba43bc72910ed436e2cf8773111e20920b1d0db02c543be357853e901f223c407482b8e5a20ac2cf50ed8772433c875c7cf21d3226444b475991061d62873c51b0d151dae436876aa1cb0efc1dd824aa1c70d2c870c2f1054d2f865f08bdf07b1437e0e28244a1bb05a415b87750f8721e43e142c9838a0ddc1644125836a04920cec1b10339436e3bc83b90e5a1f5a86cc84f0f4d435e2ee8f42a1ab06c41cc819ca1a7026c3f590d190da1d0a3e4c8990f911bb637f85790dd9433e37f86eca19b1c042a983b902d21f44857c88f0ee540c643688849753167c40e88991045205644c88148fff22643ff484790fe211a5c2d09b03b52cbe41985c08eb71e6c351c84f0eb51a7e38687090e0e2d0459f85ed165d1a7629590ae8d331c24383869d0d321a7c3518ba88d3b1c24383869d16fa1a5c5c2469d8d3a1a445bd5027a16e0ffa3f7c8210fdd320e02690c120a11e9602080068e2f1c5c63747258f3e122c392880c8e33012c12a82328e2f409c3848707198a1ad4196870d1906188c12890310f4a1c6438b5031a0624142865d0790f294326836876aa18f013c8494c838b4e16e422a87090e0e1ad41968cc5009a1c5c38c87a5206208c46418cd104762fc4862c00f20a540c62ee8cd0990708c4641823919a11c5e1ee8717206142c6386870b2161430e39287aaa1831c7c3d450bf8e4a1e7a85ec79f080642ee39287f08e2b1c541ee87e908051d064418740a17342440ef508b85ba422c83f50b78fde20843ce471d8f761c7485ac71b000542ce006800696bb1c3438585cd0b9e2d72857c3df215d42c62e685cf174142be2678403091642b63f48883100d42ae1f487118fba1c44387c70f000542a61ef849d213d1e4e3928792a14f1784821448987be1222852c1c30f4341e43d050398bc240e2851d063100941560229054a0af000c82b81c28ea321fc3a850a1808a05640a3480b9042202a41bc8370b81427e2e08489106f20dc84ec84f1011426e2e08797110620ca84cc80b10421ef2813c7090e0e409c35a509783de077284ac2dd20e31704838829ca127004400350918f2e1c543dc829ca11f038c61f508d82b203b2845c1df211340ac3dc50878f72421638a879703b9420e16d8c58a10312cc325507f85ba0a7283ec8370b8141ee3db907990fe1e2283bd07520e2170283ac2af05351cee43f873aa0e70ac42e0829b20e320dc837c84f0f7541b64368716a04f409c66a505da06e08c2813c32d20ba20d438c87a5204d41762f0905c967b1c2c38482c10c992b9e3868709167a2b9a835c1ef1905409e2f0902718dd076638a879703b141a638b8002a0cf032c212506585a6077a831c87f0fb941861f58438967b1c3438485f10be62cf282fc1df2097412c3cb505da04a1702573cae70bda2b92390c5c110721c7e390871f0005416e0e090598006415e3c4887f0e1d41560ac8064a0a7013c0035051809a08ca827c403209b1fa4825c7150e271c4c00150498b82100c823c833208b220c3f450438b8240d4119504190da1e9281fc04d205e08ca81ec719207720d42e05039a04e40de2e090358f4a40ce4368834a0630134001502f83be40b63d1902b91061e5a814c04d04ae17841195027809a095c119502587ba3312811c29f0c99) (ReplayFast.packedGroup 6 0x8fc36480070e0e1c340418aad0b5e0f5c1e5804f00a230940b98c7302f6295c5628c568d9301a413c85c7047e1c1c3868083155a040c4ee8709175a1c2c5d585b50b5e0f5c1e58637173e130425d8007218e01440b98a5715361ebc098813317022e9c14f848d03121b245d147af8cf631da3d6c70d0e0e16e41eb83d507a2005c10a80db15b600644cc427984f216e43d685b5084a09e411f810307a20f2c01b82c704f208fc0e78067000d109e0d6899484f31c1c386806907a20f2c16382cb0402071458c84270f5e09e23e9c70b0e12420213cc7070e1a020c556810313ba062407880690e162eac38485b50b4e171c32584b309de2e8c08682788f5f1c1c386823f00d20f2c1e181e1167e085c5c0876106a1109e383870d0b7216d421387af171d1d8e1dc811f0fa61d2643c8762847f003c43b40838e921c1c38680070022003c08189dd0e122eb43858bab0b6a16bc1e883cb047e020c59e887787aa0f4400482151385020e3a4870d0e0e1c245d6870b17560f441e58007001e0b1c5a58639010630fa3e0ca570aa6037c3e0877302391f463e983b88e930f5c02787d080d32924003870d0e0e0f5c1ea83c3009e014443b826722062cfc556808b133201a4033802d0e4e1d2464a4ad182e6295a524c3d507a2003c004820b1387444c3d6423f89820b445cf823f169521de38487070e1a2eb42d785a707960f0c0278051181a1c5c1aa853f18522e0434d8ba68e931c3438383d50786021c3a4477d90ee0ee23a4c26704aa2cfa398c1ad0242032437ec76310f21d22081ca7d138603bc02b870d0e0e1c2c38483d707960f0c003804f00a229248818a57155a2a6c562888b0312040c5d185770dfa04c45c0902306a11cb612c8c988dfb1c24383870d175a0db42a981ab0dfa0f2c1e181670ee21de4398872d0efa224c0c786cb070e1a3c1aa8b8091171c24383870d175a0db42a981ab0dfa16bc2d3838b1116059c3b887790e621cb43be8893031e1b2c2b8868f0a7e2e9a445c38b0e0e1c2c3868bab061a1c245d6836d0aa61bf42d785a707960f0c0998131174e2e0429f83510d1e1c5c14a86cb05c6222c3e2c8990f892b1638487070e1a2eb41b6855307ae440c55680ef0e162eac37e85af0b4e0f2c1e18c73184a04cc0988181174e2e0429f83510d1e1c5c14a86cb193a222c17b873103121f1418682e295371c1c38683d722062ab43848bad0e162eac2da85af0b4e0f441e586350c6e18e45cf8b4b09760b2c54d810f092e0bdc14f853f17021c5c0988c6095371c1c38683d722062ab42468ba7026631ba53ec5b507ae0f44004812a949316bc1eb83cb16bd270e1eb83d10b6a04a23b3c82d0ecd1f061b681688f5f1ebc4e1840f19651ec638687070f6217243e047b18e1a1c1c3d88b8e94572764411474b8ec621e4413472b8e561d2a4ecc8990ef92656090877302d122463dc886b910621aa446c20103a11f4602891028f5f10444e147278e1a1c2438387270f5e2eb23e0c5cf15b51ec62e58ace8f5f17c458d47278e1a1c1c39347ad8e1a1c2c3838bab15b6173c5c7474f995e420c64f47278bda17cc58c46c981e209e632d8c58847f18e4847418d990a070203ac72f0e9d00b603a8a7d00ea1c1c3858b970e122e643868b9507aa0f4458885c90b962e1c5688215002e00cc01689951456292488e870d0e0e2e544ca846f0e122e6458885ef17660dac13c80750dfa015c03f8b43019201443a38ac50e4e22343644187a08e170203ac70b0e0e2e5c3868b9500ea172c56840758e0e1c2c5cb870d172a01d42e48b8681071c2c384864c80eb2d6c02b81b90e0e1c245cc870d172a01d400b8033132a06bc13f846f01921d1c39387af01062d1c0e28b110bde0dac11f40838e0e01d401a89d9006626543858b970e122e6431c818680eb2d6c00787070e162e5c3848b990b5e0f5c1e580750c722d1c0e287c10b720f5c1ea80850106013c06d407596b6003c02b81b90e161c1c5cb8709173216e42da83d707aa0f443e8899501b6013c03a8a490106154c1b681c5168e0c440c680df15fd06360d590dc80eb16e41ea83d701b6021c5ad805703721c1c3848b990e1a2e5437e85b50b5e0f441e58075162209e42f7836b17662f4411f87ad0f621cc4395877d112204ac61e81730d9e2764089812d0b26314c0c6819515351f465ad800f0b5e0f5c1e580b70fa20714042807f16bf01440b947d18e0e16d41eb83d1168e2bfc0c3c70716b6003c2d783d70796061c06f8a490f8305cc3b0c051000d061e3858707172e142c188870917320d9c3868b9508de09fc0d78b5b00ae06e437e85a707ae0f0c15b87c10e4e1d1c3b087d1018a04741dc808701de061c0d28a9a96b70f541e5824b0e0e1c2c5cb870d172a17245c385cb15a22d7c4ca8709173216bc1eb83cb162217bc5fa805916b52d7e2dc83d707aa00cc06e4b5b82ee29225abc7dd07d12d5641885c096871c2c3838b970e122e641e883cb0c6a18e41688b468ee71dcc447876090ab1cac42a4aff82562762562c68f0e0e1c245cc85af0b4e0f2c1e183550a7e2dac34d8b9294fb0f541e582469457055c11a85ef00b202145fa49c39796102c5e347f590ae1fd24c0c009000d1fde1ea83d1041a084c394c00b000d0626386870b0e0e2d7c5b081890b922d5213ec1c5048d)) (q (ReplayFast.packedGroup 6 0x189c66840a780fe3354035870d0e160f541e182691926095c3fb806d014e2ad455c85c915751ca619d910a8d932b4c56a85c915951a7e38587070f622b7234ec6e10c1d1a6626a82df16b116be0ca80b4842f220c4254175a17a077a03fc5c5204a01fc1288ce51926178c0538b84820720ec2e0407fa04a2c642e185c50e1a1c1c311844119ca337466285e300fe412426184cf092e333203fcce519ba178c649852100fe029c2e08833106a220c43687e90f2e221420181dd0cba1aaa053c06b20d607d43948bce80ff01ac1eb85af07a20f2c1e1832d067632ac1538307032a02b400390bb029901b603585b90b6a10748598424805b00b42d785a70a7e0f2c1e18355204a33946378699067e320a016c3cb07860d5401685af0b4e14fc6728c6f19aa0cfc12b8b3d19262d04384870716da2dc43498b6e805b01b4128870d0e0e188c2208b190b860f2c1e183550e161c242dc85af020600b421c8ce518de33746628cd1067e1a7466687d319b21b0433d8b82805b16bc2d3853f0e1216e42da807f083a029c672802d198a334465b840b160217cc5b2402d8e1200b45b4869316cd01fe03585b90b6a00441fa906700fd040e1e58235204a16bc2d3853f07860d540538ce50d3231bc026905c80db094438687070c462c642d783cb07ae05d42d3853f07860d5438687090b720f54125843d00da1a7c10b86c902061a4c5bf8b690be23342081c70d146a2ddc5b385f102051b265ff823b19d91a7e2d785a70a7e1c240538b03160e1a4c67240a798de0cfc672406d8b7216bc21e83cb07ae05d42d3853f07860d5438386c9005a1e1c05187c118dd01ae03587070e121ad419683d5014e021c1e18b1704d60104386870b15a2335412c85e10466409466287a3088e220c5998b350fd217241ff406b87aa029c04383c3162e09ac38685b90b5e01ac0288bf115a2335412c87ad087a334434f823b00d91eb658b8cd50bc2029c12c8041046a08bc3d188830fd2029c58b8cd504b2021c56883d5078609ac386870b204a331422383ff1666172459a406d95ca17fc571406b80d60f2c1e1835507aa029c0438b1704d631bc5688cd519ca015466882590f5a0cfc573806d164101ae053808715a20f2c1e1835507aa029c0438b1704d6335402a806b0f592c5e05380a9810e2c62053c7090e0e0f5c2d785a707960f0c0538c1d009e014c054817517e231bc5a08c930e2e0d5429f8ce5167221dc19f8cd104762c5a5a0c5b90b4e17142294b39983a16bc1e5823500a631bc02085a707860d5429f8ce50d320cfc59c4b17962e1a4c5834ad18b72169c58c8456814f01043848707183a013c0298bf119a2177411d8ad1014e1ad41968b398462409481b40a799aa014c63785af07960f5c02781750e0e169c1ea83c306aa14fc67287ad04d2029c59c47ad98de339419f85af0b4e14fc38487ad0dc233742e38c9304ae2c8c3498b248f5b1c1c03487ad0c062dc2568cc6f0e1a1c1c2d785a707960f0c2e285c30c46324c66e82510e2e0d5429f8ce50d320cfc8288ad10f4632ac59fc883054e1e5c8324b1796061a5458b4b3d8c0e180c034497792ee264404b895a967321dc2e386e119b92c6e046808f14d92c662dc85a708aa2c624c3ca69130d1d0e0bd809b000641b43a14b198e1a1c1c1ea83c30c4617141334b1183560384189812095ff0a2406c4adb8b061bea568c2dd0676077c816822c88470bcc1538399020d108621085b308452b161c086da955b11c422a4aab88f2155c2de4a9b836a04040d24a91890203620bbc1b302ed2966144824a94af0db43664a558b42169421e4a498a1e161c23985bc9457167c5158192947b06ac1b0813902c9287627f80f3023928460d7805b0aa205a24fcc2af056a39ea4eec0032192050a3a5c3170a16167c3a5811c9387144c094499981a2081c01d46c98b7216bc1ea83cb049610f4364479f8f3e07724cac013000d260621e83f292e703842a684268e9b20b43a6495384fe11bc062488b80a226023bcc82d0ef121de3e08a55147a04fc4fc47c18f822a440998b7c8f0f01a4384870714b2295451e869b0bda33b2397c3eb087d1c9e39787868d9300b439386c88f8304e40988aaa8f5b1c1c3d68a1c8f5f0cfc11847ad8e121c1c5a08b3922462c9a364c70707aa0f2c5fa824b0107020c4a9805f12e5020e02d805d142101a638687070b5e0f5c1e58069010605dc52b408380d216e42d78083087a2d6a279c1ab09e51ade28181ab062e0384279c1210ee6059213cc3d1078608fe18081898b8e0c120b9c48d0971040e02f8bf4810701a41ea83cb0106040c5fa408380d21c3438383d50796017c041410384961c9a041c24b163101a638487070e1a2eb43858bab00ae040c4ee81ad0a160c5c0348b4b01061f042d783d7079605cc11f876081071c34383810313ba020c5568069169608fc2d783d70796001c027805115a2037c618817b180501a611f87070e1a020c55680690e162eac08189dd062e142c02b8709175a16d42d785a707ae0f2c13c85c70d922cf4003804f00a21eb40b98a570aa60db421380e1173e1ebc07780f301e22e8c0c484f3091a0a7c5d386b7170204cc63c47af8e0e1c341e585af07ae08fc13c80690d92001c028817314ae18d40418aad00ae222c0c482f7053e310c0988b808d93) (ReplayFast.packedGroup 6 0x2b962b3838102ed2b8e196823095bb20a43db4437886e0fe256dc23915892b66202840095af0a6424c8ad58552193a569c40d08012b4624e84a11cbd2b2e797849f1ccd2b160fc81be958741a4387904120f208c4560c1c310c70cb44314abf90161e4255dc37f0db92ae614c8ab7a0f6070a55ac32d155b0bdc1534a9b85ee446a548c051212529e619c8a57853608c4154823503a528f633d8a1d965e21ac3314a0f86e2092a4e1c82b11392666160888e92ff004c1fc49738cf6128431f489987be000a447c34f0549220e405848690ff004c0e948798e264114200486d801e1d82431c2a9054921761ef872090af199424586df0a421af2392c3df0e49213e0d590da82c706ac0b148498356283a3a5c1ad0e9520fe0d590cc905b14144b946b78a9a1ada410c50516211f6e0d68a1c8f9b1c0452b43e987b60fa20b3c1ab02cd05960d5816482d306ac0b446e98dfe1ba2375c6ff0dd51b9637f86e48dcf1bfc37340c3835e030a1f3c3db07cd0f961ed83e48d071c0c34143fd87ba0ff2200c3dd080103260d780c8818b06bc0624121835a048208dc1ad023504760d6811c823f06b408f46cb8e021b2a367c7010d9d1b3638086cc8c531c1431447cb8fb61f2a3bdc7db0ef51e16416878480071f3400147bf8f9a1efa3aec7cd0eb91d5e3e687568e731f3439c476f90421dba3aac8210ea91cfe410873e8e6f208439b480390ae200a3fdc8570ff5205e43c8816902321e440847f390f21fca40fc88f103d207644c881c907b213c431476d909e1db23a9c84f0ea520e643688488e7b21b439e482f910620fa39ac8830e6920a643f885c904f21fc41e45c1907217022cfc82f0b3d2096414859e9047209c2cf47d7904a167a3eac8230b3d0ee63eb83b88e471f541dc40038e46000a243c3df090d122e1ef848a831f06a40c74191835206420c5c1a90315031e0d780c688070f7420141938352064a4a9c58b153522362c08aac8e0f1c1c56d470b8e16439a384c7091589221e0db8afe909b06dc548483b836a270a418c01307ed1f6600589988f9f06bc4a947bb8a9228f2386c00b11190b2619082c881bb06dc06e40d7836e035a06dc1b701b503660db80d882e306cc0b8416f836605ba0d2c1b1034906860d881a08c631c34318462f8e1a18ba316c70d0c5904ae0da812a824f06d40934129836a04a236ec7090db91a36385868c8df71c1c37d468b8e161a2a344c70b0d111a1e3858686833f06c40cf41a38362068a37cc7070df11bde38386f68deb1c1c37a46db8e121b6a36cc7090db11b5e38486d68f670ee42cf90f10fb11eb62e083d110611e7e3e783b88e8b0ee43ed87d88e870a74119872da1b21eea364c195015d1a7e0ca91188b5f014c2d7469d8b8240cc42645b98bbe1a722d3c3dd0f3d116644c87b287ff41143c543d587ba061a13cc5df0dc209e20dec1ef03790f0e82683fe837b0abc0de41e3809205ec86940a990421d12035c4d5080501a653c808d12fd00ae034802b010e16e42d380a900d6171c0f181e508b21eb466a8259110e3372036c0490e8501a603485a70b7200ac04385c508b201b43d686c880d30f541e1802b010e099c2dc85a700d2116439687ad107501a634f83d5078600ac04382670b86327c12a806d00d11a7e32a869e94fb19ec33146c98e1a1b2453e85cf0b962e2253ec70d0e162e742e68b8a910f2c7c3858707166e196459a48858f7241fa437c84f10dd212e427888680d700ac34f85c30e5a021c1e183d504da01b403580698e1601a2364c70d0e161b22054c0a9005520ee386870b16662cd42e58ab68f5b1eb466a4835a06e1c62034c06910962aec2e48ab48e5b095439647f7846a0732035c06b0fed1ec61ee8403208a1e8a3d6c44719891e261ee83fe8f0f070c2e0911f0f111c5e1ee84030c1a16d61eb87ea82eb0f740ba44f187ba409c0ef43d790da21321e8c87f0f1206fa1e5d02b0fbd09e635581c7a07a2212034c70d0e1620ea016c33d221500ae016802b00d2171c38b406987aa0f0c01585c70b8609a43838709005a1ad4359806b0e1616e42da85a707960d4429c8453183a16bc13c84f10ced00ae016869f00d200ac60e40a785ee043a015c7070e121ad41a785c5065a16e42d3902508a6029c2f0802b04a2320c637402b80d6001c1eb85a707aa0f441e180b50162068417b82a303d2071c0158214814f171466a40698d3e17143838709005a1acc35a806b0e1a1c2c2dc85b50b4e0f2c1e18351029614e422984ef183a01b43d680b504f2078c41a8cdd014e01a432e8659174217fc5cd474f89a21fa234fc02d0d3e1c5e38387090d6a0d3c38b8c928d3f1c1c38486b30d6a01ac2da85a707a20f2c1e1830306a2052c29c806d0fee13bc053810f0f0e311c3a782df191501a6385870700d21ec434f85cd172120d63858cc919de339c05384cf106a196456b90b11719212e2e585cd165920ee59d8ab90b9e2caa41bc195021d20d6385870700d22e942e58ad8906713543f447ab8f561aac3e688888fd30f7482747d387ba133c3e0c83709151eb603583d70b720f540848007015e29f401480dc814f1c3438580a716ba2d442e58b528f2f178c19f903e8f0f1d3c16e82e11895029e386870b15822b0c2e48abe80ff426c0ee402d805a01fc6728cd5014e171c66e86e100d2))) (q (q (ReplayFast.packedGroup 6 0xbc09551a98a221a322c6c58d0df118862c68620a34f08140f451a58226009a01ac51d0069468e20583e6a3431d7407d519f8a1e29228cec31b232d466e1cf81052333162c0d25197850e0dc41ab5195894a0f9a8c9c7571019317e0db81b5232530de62f8159186d464e0059192a27f06c40da913ea327080401b51918096000a5d2c3530299276e0f681db174a1e524d6c1b7036206d44ed8941011a26b28c7c7ef1085463623f862ca31703f4201875d8eba1fc28c4c50d0b0e0d62892c5e32249461e82287352056100401381dd0986461608882d30215460e81590450802196c0ee518185b641aa8bfc5110d1545f6275849286530ca4346517b81fe04a28bcc3110c721a0a8bbc589074219cc37b47ad8bba1eb28bac37f0db5281e28f832b025525a6503805b00be25a2503ca0700ba252a8b9c29101b943760fa85d721ba07728b8c51f0a2619da87ec51f02511dce3b9811c992b147c3464bab8aae157424a402b805632525afc02b16bd05b6015816c95cf00ac5d54aab80562b9a524c02b155516f60158a4887b300ac87e4359805616f21abc02b07b10b3e1ab83bb06b10b3616783c5059945be38883e6a2db450c5544b27826628ea592cb25164e1a4c591516b8fc621928b4c80b10c906360c683e6a2cf07ac0e8516587b61c828b1c43d002210e28b0c3930dd52d9e158913695332cbc4178b96948f291c54c813116cd457e29c814e94c7277c533813914c54576246853ca2b7032c01c515982ce455e3e791558e561dda8a9c1f503b5454600981cea29f0d8c3d9514d847206fa8a5c2db053145268618230a28f41645c1514580a61b228a1cb7b0262294a869c04921a51d0e19d8742a2834404040513f85ee041a89ed07903811a7634e85b8a27710141f35139893a0f9a89bd07d226b41bc14c51338b9a06fa5f8cbf107cd026602580988f83134c3e0513187ba1c82897cb93013544b65438a7501ea269a894d06307d11c5638a878aa24b0cec83851238be608ba50ec2df14394486027824a86d70dac3d951038016440a88fc18f0e4e167a88ec7610495197e370865e974f2e9c2fc511390522d52885c1ef03b5440e10081cea1e343043d650eb856a07020bac44102e9439e246853aa1bf07bc0df90cba196076a86ed0bf1089436e16982a90545314e0f58c52a1b319ec32f50d382f6026a866c5e10f5932b665683e4a1931fbc3c447ab8f5608ca85ec21b0f2206fa85dc0490e3d42c63ee83e6a15b095c0ed41c983920a92849d1270fad423e12b81dea1071984437907ca10317f42e0507b837e41b6842878aa0d7412c0ee50678e721fc2594c25716511eb6023822e8dc708dc3d646cfa2561e22366c40b22411a0613f846f06da154c0d5889310b21b3436786290d021b8c1dc46218c421bea832c31f0d150ece0d7882510461cac3a480c707660482827c5ab0b46146428990faa093155429f504780260fd281fc3a3034500d601a8327025540f600883f69827189c5d385f69823304460985bca06f14e424a50338cf6174a813c2a505460cb41699025a05e40a2811c0b5015e33e614280dc99df133c2014ced8b1a114a673c10719cb144c0954cdd84ae2e1266cc4d3090d335624c8cd18a421252666c2dd03b9332617081dc998b130c65bc499092532ce1fc84990c8132be2618cab8a72125a5e3ccf91b7e07d42078bc703b92ce611a8b38993f0f1c1e682ca993b0a1c125476d85be0a720a2d0b50eda051264cc3230632068c0834c9586ee0a041ec4c938d7a1ad42ac8bf4991719ec2eb4c838c921aea5e7c235179e073a63cc49d0c8131de16e82988c7b19ec31e4c73845e08d40e781eb03b518ce0098633051e0fd4637c47b186907660ec87a298c313bc0844c59893a39d262bc2bd0689314e15481d098970b740ee81eb1735311e437879a97372e6c0e84c43820e144c2774ba9975214b261fc47d007530f616981dc95b30fd48228ad89863133c2004c29a1d61baa612c3210425307616082a28c67004c319828f0516073a161c2c303a1303611d8062810b130c2014081810a00140404c03a0b206fa5ffc6bb0d6a0e843834bfb801200f25fac37b0db92fc664281be97a708c4396c72d05352f4619c907e979f07ac5c24bcb88160f925e3c4010cb6175a5d9c1f503b92eb625983f8975714c429a85bc974f211c5aa4ba5a0f22e0a5d1c4b309252e86066807a973f1c441f24b9d8fde100a0b5c16b02992e6e154829897331fbc2004b978c4e17520b6c14f036605b42de4b958942121a571d04115c52e4e05487a8971b003401d4b8b85be2d725c4c28504d12e1e18b87b2970707b40df4b8184b208ba5bfc499213a121a5bec25916512dc612a8b6f85c2077a5b6c75901f92dae3c283b896d321bc42b4b6584aa077a5b1c80310492d860c3840096bf00441fb83f50a1a15742de4b5d855e0a625adc40509320fda5a9c1ed17092d4633185cf03b92d2e19682d3054d2d1e12a822e968708e40e14b418816100259ec9c30dd52cee2078400967307ac0e741cb8402072a59bc2a9166b19ec31f488391061702599c3f507f21014596c49916571004590d0ad090d2c7e08980fb0d4642d258cc71f0f7a0a6258bc19501590d161a282a495cf0d1c5734b11858607fc0e84b078532038c2434aff85620a62573c34d07b1) (ReplayFast.packedGroup 6 0x6ec0c580570b6e16ec6608761218e002465a841f179a103404442778b5216ec22941bb809a31aa0c5c04717dd05ce3608ba6825f06dc0d880ac811306dc0d881b3036a00145ed8bef001e0024044894b1276256409780e1131206ec0b9814f131a04cc6328bbf031631720ddc1b7036225640da893b0366252c084898b01e631145de8c4d031707e45f0412f836e06c40448959036a24ec0d9894b17de00240078bdb000a0f3c1e483d307822ee45d88c39186606ec171817304ee2624615854d0a0a041c2c683b1025e063c616857d029a18644c7412f836e22ac0d88959036a24ec0d9894b034e04bc0c58a21062607dc1b2811d0e671d243e843b18efe1e04857874902d20ec408e46198ce647122c6c3a907561dcc0b442e3836e06c44ac81b31296053c4c68133185909de1e78bef07920f041e9800f186600245dc800501122f6c61c81f9036e06c44ac81b5127603c44bd83c9079e0f4c1e08c3312c2062c10581e1015a25d40488c00837706dc0d88959036a24ec084898b01e630aa0c5c3db036e06cc3878b9f20f210a450a81be8113022461d40c586da1b2a044cbdb196a2fbc0078c8117de00245e681b50362062c4d481b313422f6c5f782e3025e02240078005079e0f242c6814d0376153407289bd058e0a7c4df838b0c320da413b81670ee21ddc4ec872b0322165c06246198316070c3c587350f8d06ee1f387df0fca1cd43ab802701d609ec1b281bb136a01e44e4855108d2059c8aa80c48b1b06d40d8818b135206cc4d08bdb17de0b8c0978089001e0f241e987330b1a0f9c3ef87e50e6a1d5c01380eb0376091c4da458d836e00140d881b5031626a40d989a117b62fbc171812f0112301c05680af001e0f3c1e483c109321534072849f137a31c41638495053e26fc1c5858d02ce0db44ea86af06a916360da81b113520f043b8877713b21cac0c887cf0afa27444eb86190d621632399c1b5036226a40d989a117de003c1e783c9138a0e1c1b0873309321534072849f02ce26f46388771058e124c4ec87c9052a0a9c0c883410afa1a3c8bb89d68e670f9c3f2875701d60aa415682a518c50b8e0da81b1135206cc4d088bd0012003c00289cb05c605344e281310e650b8e002800f0012272c0da81b1135206cc4d088bd05c6053c4e781330e671ccc62e49cd853e041a399c9cd14410b8e4e581b50366268445e82e30e662736072916e8e670f3c1e483d3036a26f4163829f0e6631145de8215036a07e44d84733836a26fc0d889a9117a03dc4e6870f0e6641e44ff8a21178227a40fa8c7a94431c3c83c81b703662e7c0e18429142b08d404049ff804e07045e049e98b6e16a42e384f4939706d445e8bc518fa1c3c39987c783f2009a171c1b5036626841e781b1079204240838173139603945f589bc83172fbc004800f17b600140d881b514ba062c5e2811300323134084810705a60b8c4f4913f0f8e0ab465049e9898632342d38cb08f8f06d40d8810705a60f3c1e4913f19420b1c4818b1885c706d40d8818b17b62fbc0048bc5022631340838019000a003c52e85b70b520f3c0db83c90b7616c4566913f19420b1c1568a71157a02240f080ad1821062e0028bef001e00240c580191799062e1ed8a5d079e06c40d983c907a606d45f091f113d227fc10581d5142a07840838a2701e20c2c1c58a21058e0a54171870f0f8e1e14044804d031528860d98a21055a0a8c6244a15836606c44f48a5d079e06dc1e480ad142a022c5db8113180a44fc60782c7055a288252ec3cf036e06c40d983d3036a2f040898019188a041c52e89e913fe082c0f080ad158e285252ec1b503622f040898c45020e00641e781b707a6037c52e8abd14e2082c0f080ad163a2b1e0458c0894bb06d40d88107079e06cc1e483d3058e44fc14f820b029a2b1c52e813118b947d61c283b8a3e71c7414e51f1a0c641e41f380e303812f8607080df031905ce2db85b102e52f6e0088bee959b01041e781b103660f241e983c1036a2b34009801117c2082c5ec8bb517c607b44ff8a5d136204bc08980df17ba2f6c55e814d020e2fae14f82c6959b01042db83cf036206cc1e485b107a60f040da8beb191a2f140078c7d041630e40f689ff14ba26c4097811301c231946268acd029e05cc0844bc98822102c5e451c788ee471a8f7c4a523d547b61ed871ea3d7104433d83e71086175a8aec5550afe45728f4c053032a1a7c2adc14d0ab605da4aec037007a1204443494192ba03c44a0424d99220b84627424984920f1c12651e7807a00dc287848106b14796223840b0f111bf618b850b023e1bf406351e381160e3c0c951e186360a0c0f08212a3bf0c5c34151dd87b63eca86ad1df054e43541cc81a309d247728efc39f2336068c8eec585092d0906120824306ad476e85183e690871f8c42151d98a221a1a8ebc733004947562688486a3a71d5c3f251d188ea18b28e7c5590db5473623b80dca39707fc19181cca3931b6c32851c7850a029406c51c58b061ac437b51c38a36145c41851c18afe0d64287850d1061467e2bf919ea127424c36551bf8ac205da8dec1d30642073a8ddc00b0412073a8b4d169166946e6005820903a146de20883e4a36b143427a51b388fe18c28d8c00b040246b28d7c55d06b146b60e7837703a1072e00581caa357)) (q (ReplayFast.packedGroup 6 0x293c13f87d10e921f0c09082b7002e06e410a42e5803209ec3998120827716c41e481b30592294c36e81b113e204ec1c389af0b760f4c5288c35149e0b94197835f06ba283451183ad0b9628021d6c3c907a609f2197c1b3036e2544237827f0a160c5c38186350b52069c1e087450f3e0ee443e885b13b211643a691df0b92172c32a8a430df617ec314832f036606dc4a881b113e216dc2dd8183018e0cc600b8424865f17740d988d5020617742d483c10caa1bec2fd81b3036e254413f81b113e242fc861832f143608bc310823b149602343e7432fa3c6022c664825c85cb06cc0db895107a616ec4d78a51062e30d4527827f0e0606c44f883870182069c43b857d065e1d1444f86eb0c4e333a164c1b1036627c41c389af06c60b9452883170a160b2435f86ba85931c040d981b712a206c44f880c10b52069c2dd83d3078233ac16486f710ee15f461a8a4f04fe189c61442c98caa03046758701036606dc4a885b70362069c2dd85b107a630d4527862704fe17242e585ed0bde1d145218a01148e283444f887d0dce1a0c55e917910ee18d45268a2305920fac25b82a70ce6125a172c3630e021afc0d881b313e20e1c0db8951135e03042db83cf034e16ec1e982e50d7221dc6758c350d161a3452786550c6a189c13f86e71136227c89387450d960c3c2a58a230c8e2932172c6bf0b520f0417286bb0ded0b961b18701036206cc4f88387036e25444d780c1034e16ec1e981b50caa19a43338a29021a03c41858c5b0dde18c4527827f06721e7c3e282e4818316a41e0868f0d261bdc19886690cce030419f81b1036a16c41e4868f0db606dc0d381b30b760f4c544898316f628d44e38b75169e1c042a9836d09fe15dc185838b186a2ddc13f846f0f65030634785a907821bdc32a86f90b620f2436d81b1034e06d4293852b0a520eb41d789a50e0203040998859225a2a1c27f869b9046205c26d40c18e0206c40da810d036e069c0d989e71292289451980f106160e2c27f84db18a2206c40a86c50ed21e7c3ea80c1023d0eb60d881b30d350cc634985b107921a3c36d81b103660cc41d6869b827e04e434d89f6875b1a3c2d483c10dee195437c81b70366269c1d686c310b204cc4a4846f08c628dc30a8a2e8d870ebc28583170b620f2434786db134a1c042948527036e069c0d985bb07a620ac43d8c350d061b0c3d9899f0266252413f8a36933f06dc0d8895704fe2a2a1d6c5b107921a3c36d89a5075e16a41e086f90bf61bdc32a899f0759269e0d881b3151a04cc51c49a5836206cc593499f836e06cc42c8133071e2524509846f0c2e28da42cc1b70362255c23784631516185454143af836206cc0da899f0266269a1d6c3ad07560ebc29485270362069c0d985bb07a6142c415887b10b230d434186c10c522a2c0998a3686631a3c2d483c10d261be42fd86f70caa16c41e486db036e06c40d385bb07a606d461a89a506622a244c18b7b138e2de45bb870106da0c5c285827f08de2d5c03a87690e8a06040be83378f9e056408e4331836e06c40d38331066e26bc0988aa71552257c5b58aa4934b06dc0d381b3036a28d45298a5112a226945278331066e2dae38083170a1609fc237874516af21f442d86830d8218a2592c1310aa62aa24d7c1b1036606d44d7813113491a4e2d883c90d1e1b6c0db81b1036616ec1e9887716ae1a4c4c18b2516d609fc5dc4b6b836628d42d883c90d1e1b6c5bd855306da06c4544857d07261bfc0d385bb07a62dac3a2889f219e19545d38bb9986a2dda5d3c1a7036a271c0db89830b6e0f3c23787b30a161a2c5bc4b6b83622a242be8393036a271c0db89830dfe16dc1e781a706160c5c1878b4f16f22d145b08b7708de1a2c53886550cda2dcc8678b7509f2270a5b0c5bb07a630d2592c5b107921a3c36d81b1036621dc5ab8693146a2dec1b68a890afa0e4c0db89830dfe16ec1e985fb0c622ddc300827f08de2c940da89c7036e260c0d88a89034e0f4c1e0826904d6021c5b08b4f03c22b2400c83130e47031c395872296c303c41858b6b03252d5e0d881b30d421a548b64693836206cc3498b27964e2a3a123c3c907a6091a568c319060d0e962678b9484db0e9430e826d0b8e1bea565cad115950d0e1a182a4968f08dc0df4b1d80962d1a566c3dd08162d820d7c1ab035e011c0304ac786462b1628c812a8c1b09642f0860c957b140c31b8682820b04142c581a0952713ec2b9859e94e30c94323868c94bb01240014a2784720ec2510c04d00052856852823093ff441c15a85c10bd317a432049e9a25e08ca4ebc00d07e527564a9851302020ef409449d1882207e456285d5139f20bc3c546138c2611d431849cb800a44524e4c5910ded27162f085c0937f155c4188479238110de0088436937b0a9418c82a6936b0e540e9919d03a126ae2388bab092e462424a49a98bb22d524d0c7530f1d263e0049052931b0f6c5ab498b8ac61b5a4c4d03b07ae2a4a4bdc3df213d252e0db81b3079216ec2d883d3087202044a5824692c308f40df494b836e06cc007807c927724ec021804917b924ee5eb8045180d22f616081d09157176460947c9836206d44d580f515391f1e85b87888ee716dc0db85bb036a00dc01f800d08391866202803885c70b8c2c6c04b18310ec655b829a85c7) (ReplayFast.packedGroup 6 0x6040c180c50ad615bc54382c910ed04de0d8813b0b760f4c3828136830706c409d81b313ce04d41d785b7079e141427f8509150a2a1c53f82c910ee2d844cf81830d161a34538866d0c8629bc53a89a506ce037c187838d107d060e0d881b712ae06cc4f385bb0b62015c02d872f150106060d881b712ae16ec1e9813d88de04da062c135036206cc09d89e70a92069c2dd83d310561f5c2cf8893215e203c03a8769018a04de61a8a8a818b04d40d881b30276279c09b8549036e255c1d780c10b6e0f3c13f80c50c6a1a32062c1b1036e255c0d989e711ba0f242d880c5151e1b743218645150a29bc187836506be12da09dc5b1079204ec36d813d0d7904ee09d81b3026a04cc5b08a37027a030435c817f99d605f63138cf0827706dc0d98135026625245b08a3708de06c409e88770dfe04ec2b883af018216dc1e781a7079216c42fd86eb113a1af436d89a50a8e20ac28589a70d1a18d444d9127113a069c0d985470d9620ac1b38505143e191c518413d836604d409985bb07a604f410a8a36827b04ec0d9813502660ebc06085b7079e06c40da818102fa04f44d383350592289408680f118b61bbc345413d8bf606dc0d981331292284c045846f04fe1c14465813d0ae20ebc0d3850b02fe20ac3ea87b513b209748f185cb01e241aa0bfc1b30b6e06dc0d883c90b7616c42a385430a4a28ec51886dd0c3602cc60f85c909661074516417d826a04cc0d98181142606dc4a48571075e16a41e485b107821bec0be8655134e142c0bf854714761b7431a91df0cde19c443a8a33144a276407b91e2830304ec09a857102660ebc2d481b3079216c41e983c10c3a1bec32a817d134e142c0bf854714761b7431a91df0cde09b433888751466021c51289d901ee064a0bfc135075e142c18b81b7036604cc4a4846f04fe1c1409d8571034e0f242d883d30f6620ac2e5887b13fa1a0c31a86dd134a28141b3827d143d05f60d98133075e06c40da83350592289408680f102c331443138c54827706cc09a813303620e4c1c7838b10ee284c2938a24826b04d42dd83d302762ee20afc57d22c104ee0da8135138e04ec5bc850b062e0adc0d98a35036e260c0d88a89034e0f241e9827f08de05f40b0836506d2056c0af8b4516061cc400c827d159105f60da89c7036e260c0d88a89030205f41c7838b0dfa2c8c5a7801700324784564416182fe11bc13f87b3077205740b0874d0ece1f3c0bd811c82ff09fc0c2818302fe0ee43a68767066d04ee15b8135036a271c0d981b7130606c454480c10b6e0b9409d831306160c3c5648b4f168a2d8419a8b7710ee11bc2be8329036a271c0d98a3503622a240d386350c8e19145b991430a9a141484942b7826a06c40d985bb07a61c1437f8b7710ee08563088630827704d419782e5027606d44e381b3146a06dc4c181b1151203042db83cf034e0ee487b8767224e0adc564801910422dcc10a868c856f04d419782e5027606dc4c180c116c20adc2378b76865f06c454481b307260e2c43b8335169d0b960d98135146a06c454483c90b620d941b68b450a96450a15bc1b5138e06cc51a81b1151216dc0d383b921ee1d9c8938329042a2dcc2a6850501c21ecc0bf811c842b18d432191430aa61b2a09dc1b7130609fc5b08b76826b03040db81b1034e06cc4d7813b02620d844af81350b2a16742cd850509fe142c5508aa3154e0adc164887705ca0cbc10a8744865f16dc0d88313061e297c539864706510b962db83cf0362227c44a86e90caa1a2431a864307590b262db83cf0cce1a2a15bc1b103660e0c1c48a7b066a21da09ac1b1027604c40db895f06c226bc06081a7036604d452f801904f60c4c1648877056e2a94382846f05ca0e0c53d83350b962a9a172c31304f600641dc82e50e9a0cba15bc1b70362257c0d385bb07a618c430a82b7153e02cc536846316360e145d78722859326bc18981b7036204c44af827b00320d840d385bb07a61bfc1c482e50e8a0ee40ac889f0e9a03242cb846f0dd62a942fd8630826b06c409d8131036e257c4d780c1034e06cc1e485b1059204d41d5830b062e0c3c53d8aa714e62d84552846f066a21dc29486550cda2a8c2ba86e9113a20ac592854b8c8a1b72294c5b7079e1a2a19ac5b7079e19a43454135866a04d2293c5a90782187433886fa856f16ec1e986170c6104d609d8131036e06c44af8135042b09fc15b4135827604c416481b106c203042db81a70e8a225410a8a73026a2a9c19486350c8a2c941d6c6cb155104d609d81310362085453989af036e257c0d382c906c21f443a483b90e9a0d7c5b08aa50ef21d14409889511be04d41e485b1075a1b7431a86491542153425b4215834e04ec09882c906c21f443a489af01be085409044b781c228445cf84a8875b04ec1b08131018206c40d983c907a62c9455487cd0d9618e42f78a7304fa298a1afc01b08da0d76090832f82b20322164c1b10e0a0ade5b08aa4842b06c409d81310b760f4c10a8705186a2a9210ac13b036204c44d781b712be006c54a80df06c2069c0d985bb0b620ee43bc8a11148e08548308aa0842b16ec2d8854d02d2015c21e413b935e0f3c0db81b1034e06cc1e485b107a627c44a883870592294c36e8635027619143218a23149a0d7418780e30a0a2ec41728a0116c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe2545c49d0b3927de02689f69513102c46a46cd87ba1b324d7c42f135e4232543c23b04612a160f5918095070ac414d4a3582f628d2540c4a521551c8e252872294ff011c11b9056810b11040424a7b93ea07bc3ca9079145929e637786bc94eb0ad47d84a73846e441a1f2c237085e0f920d3c045056a069a538c047226129be3a887b6838f176c0e3887a94db127c24e8d8894bf0ab46c44a53894247524f1c40b13c529462178bca949f12748d14a4d808a1c7a525c7bd05351eb615887ac948f08740014a438562452a51dc5dd046128e61ee804b0e3d28de8368a2c946b135407e4a338bb21c82518c793145928be223825902f6152a036c25900d928b615681c0945307b4513d06d0381289602487208b2f102c2cb4a2380961c8238bc259088e1c5a50fc6790bad28761ee90ba943707bc0e047c58bba08e43e24a138bba17847e74a0d8472441a502c2ad168527d60f789f494032db43dc49fd8d8231e24fbc339046127d616d81dc93e717742f08fae8bef177459743e58b8240ec5aa87e3107241e42fb83e49343268407549f1856203aa4f7c1f920b527a655f90ea93cf10348ca49e58f2643aa4f1c49f07cd27860c388d493a310343c44983830e260a4e4c11309420ad48ea919301d5271e24e849f1d4d26be8e983e89197232c01b49a79e222b6c69549a5850a0d5a4bdc5dd12f5267e313823913a117de89985f6933701346924989881e07e48d2498389a2100a4bdc5e11fdd1c46388833492bf0e8c0d04957894216724a8c49f1bfd252624f88df88160f9c89588d491bb102c83c9063104e06fc5e585f10ba92356268840091970494094851d007522568b5863e912710440fc818c80f706cc0db807a91231434260488383d6070243ed1d5081a476a43dc6c10d5121de2f18b5490eb0e74153485b881621661ed90b0907f0bec88d481ba132121a409ca21101f178408147d197161f364488a7c8f8b013419c905c8f871d9c0b641858cf6287209fc7c3027e278c09c8a72827f04fc0c247c3943e2d140998a6e8f6b219c59a47ad86720a6a3d5c5a10b4613023b3c5ad0b6613023b1c7e507cd1d7e33d8e388e9b0c74094474589261d1424b474b8bb217023a2c55509811cce89a878e8e63156436b472f907a18fa391d07920c620a40e083e70b9e18fa384cadd0c811c0617c82a28dfb0bdc15146e784ae442a362c5e10d891b9620683e68d9f133c2ce46c58bba3932361c1ef0d85187630e8b348d870b840ee8c4714f91a4e3f384008d03138c249467388160f9c8958c308ce31b3c1f3466d8bba38fa334c3e70c8f44ac200464588160d7231ccc3d054512fe10c81be897b12fc2d584bc8be70f2c1f345e9855e2d0a2f3c5f30bce0fa43f287e10f2620f42f481c28bcf17ac2f381c30c3a19022f9c3db20fa040c4c6883d0f2619042f981c28c431344566461d907a1e3a30dc33b144d18560f7840b0319184e2f185dd1ca1184612b90268c17013453c4173835a05ca2f7c5d9131116761ef88828b2f0f6c5cf426d835a09b22a5c04b13d1150e2ec8a988a53178c3d5416d80a205b2293c45f152514960238c0c896f1c0c3a543fd87ba000a108c00922b501ae1ee806a841f08441e6820e875f0c748bd43ad84761eb213bc39b04ed04161cf81048757145c53843a9874e27221c7c3dd23b90e3628d832887170cac64a436d890645ca1b4c32b21f90d9e1cd91c486cb158c8ba43618ace1c221afd1830bad0d7624e83379862133c590433588220f9a198c55f0db50cbe250897a85cf1354200428185f60a8a133c28104cd0b9619182ca85930a3c30942b785060e740f0826684fb047c17387c50ebd09de35885830df10856350821484db142c18b8762842b0e2437441a7a11a1d4438741858262288a0c1c8290c8106060d881b5021105fe2f08b2882fb40ec8208b1c82e7142c5c341618dc2199209ec01b160104ee10b860a826b176c0b940c1836206cc0a880c118d5031612880ac818316dc1e781b70362069c0d983c90b6206d40608135018a04fc09c899b12862d844f9870508de04ec09e85fb02c221dc35e83890db61bac4fb889b21d2151c1b191270faa1b2c28586350d1a27d20b0c13d036604d4062813f036204e45b089f3028206cc0db81b1128623142db83cf0b8a170c30e861b0d16278405989ed13ea023c6138c15181617242e591830e2504f60d881b3026a031409f813916c227cc0da899b0b520f0409e86fb0cde19c408689ef13ca03d40b0413d836604d4062813f036204e45b089f301821af40bf413b826a031409f81b3036204e42b689ed04ee06cc09a80c5027204fc0d8856d13da15bc30d8876826f41341fe40c5836e06c42dd83d30276255c09e8b61026a0ebc06289a70a16069c0d881b30276279c2a48137030221dc2b7882b1126227406083c90b6205f42fd86bd0dd61b9436d83a90cf61b2c4d2417d836206dc09d8957026a0ebc0d989e7018a269c28581370a92069c0c088770ade2a2c41580c1079216c40be86bd0db505f60d881b310ee269435c817d0d0106062dd83d3186a06c409d8137026a0ebc06289a70a1606cc4f38549034e06042cf876900ea0c5c0db89570b6e16ec4cf835f03060cc453f41838ed201d41ae4181826a06c409d856d1506186c13b40c5826e06c409d81350366) (ReplayFast.packedGroup 6 0x40b45b24b29836e06c42d485bb08a60f4c1e08269016601e460586c516523082308cc2118161844603417584a205d2062d0c1036e06c40628079240a1ea4171871ea40b08d41718a18a18301e411a858d1832324412a90c1143325d466749ed836206cc50c808b13d9480e2d483c90b620f049014c5b8b520f242d883c106a614ec0604c058b520f242d883c118b52e960d881b307920f048af8ba4972f302c6078c07172e3012901c355240314fc06051ff849616a42d8805123fd29de0bd87c983621f2453b4b818bc22e028ffc53d02d947f612a90dea27744ec01c4c5b86a2316a03cc3dd198101be03c806e95030f6c5404773888e100a106c3cf07a608343b94959836e06c44ac4a698b6e16a432584930cd613d24c3c25503b525d62ee822e92b329a44c38975012e25624c3c1b70362261a132c5a9036e06c42dd80ad015e099422951fb8a420cb4060416d8b6e16a40d883c90b760f04060816d06a145ae19a916b16690e6e1cd8354a3f30c9c41d51f78a32049a8f9c2b9054547c68e1868aa31f103c2eb918f080147be160864ea3c7004c1039181007d477e2058668a1770e6485d51dda35e04a23aec75d0801476e2c18496a3ab125c24a850d0b0e13d28e9c57f09291b6636c86dd0a62157c24a51a9a3a61c041d582c12352124a8e9c68b22fe145c24951c58db2473c25886da8e0f1bec3838589092d470619182a2a35f144c28c8492a33b0a3406e51938a1a157c1ac439d80a214fa163c39d072e0ef41dd82a7058d067e1cf810b033d43b62bc86ff04fe17fc87651898216068244bc6f90b861bda365c5750d2a1ba444b86ca99d73c046758fdea30715144d2c7d7103e14ba2b2c39d134901de23e80770aca10f2148c483052126d616089b4a3030a240e7517b82a2054c029919aa2f30de40bb517386f246fa258c4b1092945b602387128e5b0ce439689f6a2cf0f7c38f4b5190d640ac82284cf05ba2d446184b1b976607d48878b1aa2c3003c1254c65885e31928adc1f523dd455658f90b505a61d4c60482a2a29715542c18358a19707b486581c0a2873be47df852b1f9144d600981d0a2670bc40f4512f85720bb4151512d8aae14fa895c2c10399449e275911585f6043a886c2e922020a8a568c2a715a20a9210bc2170b71316662c8f651ed212847354c59a21a3164738510d894a127c7c2510185d643f61918106a1ef30d431150bb873e0a9a858c561220142ae17b81e885230a4406c49b5936a0a9284fc2990f724114173509b8a361a1a84cc6510c96146c192868aa1271554286857f06b1423e1fb83f9233e1252836c3f707ea14348d74fb18472437a112c2db044a32347d84e4d801e3932517c5e1145d41ae1ee871e90130f7c40443c387ba0f0a4dfc9bf12fd1ebe2f187ae93ff21944ff4b8784ae178488642258e422d841128b868edb0b7c3b65061850e0dfc125505d8bba3dea829cbb307960cd2826c5e1101e430c4fb502985ba2d92813c5e1046e1e1a812c6731f152f46026871d17a1404e3f687f120de42fc625481b899e206a5cfd07905a62e7c0df481387b6204a7d8c2db165e1c84838902b0447088c0ef4faf8b8e3dba441c2a9110528062e290108edb28043b6481b9036121c403880d20561efc5e58c769e23102c0f785a694af41048378a5697970aa414b8bca9ca3170c784481b899e206c83f4e4d83a2074c0ff8240989317746244d2b899e121a692c2a901d921ee2ed887a8d5341bc42586a905352e7e0f581e88d532e7c35447af809a1eba3b1c3fd0ec533c62f18fe899d714ac7f44cb18bc2178c8094ca1851a036a64ac5890de914a63708528991b08a411390b898f7129459a4c7987b62932639c3a70df52f3e2f08bce82c3177c0b04c71a0de178483e4c65808e42aa631c5e12021317608980fa98b714f40604c558bc6358a628c0471af131362f190049893178c8064c4584b208ca50fc2a9143e193a523c7930f7e070c523829a906b178c41a4bc58bc22f1241ac33b106930ce3df833b053530b63f183348efb178477046838efa1a0a4d0c9a1038130ae2c486f88e671ccc5164c298f262812609c04902f6304c85a4c1f855e186a60ac8470be92b5633c8ad498271a8c07e4161a0fa21bc0b0460b8f52182a608c727113d303677085c31dc9302608982a901d5300e1698c1c97d7095c639460b8f7a182a5f0c71d0ed92f3e59782e12056423a5e5d16703b92ee684d8bb8978b013412b8bcf02fd2f061cd86fa977f0b140e94bb985b644dc62981dc976319443258baf864a45fa5d3d03b020641043df860a973f1afc1548650972f0ce416d825720492e1e16d905e96f70ac479d4b798f6e2dde4148b34941b1e4c5064b7587b627121f2c3db07c92dce196829c96db0b6c58c4b6b86de0b2a5b0c2db23e52d5e2ee8fe0969f17848034b4382f60ce45a14b458bc245925a1c2590bc2152a593cffd0bba4592592c239045d2a962ee8aa4964712948464b21822603aa58dc41123492c064e78b9695bb07e45164a998bba2a62564c58b015d1a762ef869c957b011c6ce4aa9808e36d2553c3db23212a9611c8b7c954714bc40f8c6918da1f5a550c33920512a7e269859c953308e44fb415f9386057a54ac3db14452a4e207811303ea009a547c4a109112a360f78c02946328c408147f98fe6)) (q (ReplayFast.packedGroup 6 0x6060f681c082db0f74099d04b03b502260448181026607640b68be483b30604060832d036206d489f81d90082041c169820d009e324460c8b650f3a1e6438f90410b7e1c62106c13317dd0766003813317de00444a541338876060406083c9078218640ec8351227e083409941d9836206cc34c4133979a32440998251087606c40da810705a6015c0c5818101820cb4640823703da07641154133836206d430c81090986015c0c5843b00ca06040db80ad00a606dc0d880b308820f4c1e7820b02661fa463f4133846e04cc5e681b7036606d40f68c37128a00644ce4133836206cc5588a5b13f604cc6354619887602246538c19190244fc11b91fd192110ee044843b227e329a21dc065030203040db81b1036a10ec083800b006e256430c443b836206cc0c0843b029e253a21dc065030203040d881b5000a10ec0838959853e074a4a7c065079e0f4c4a782130399253e1e4818101820f041a881b1036a273230cc089079e0f4c64482130c32328a4a6c7ed10de29f249fcc8f081e2f0a392c94f12da017c4c94265836e06c40d9893f12ee09945708059142d0996045808f152d060621d913f0a4216a40d881b30b6206d40c0853d0a76445c88d805305a604242618ccb192230643928b64830310ec89f82e3036216ec2d881b5198232440c08109020e130c24682d312b20014027894d179a265c202840d130232d20c0c1b1087644fc6608c91036e06d460c82550302130c246810705a62d943ce87950f321fbc83c9041080210144b18265001600fc0048c8103d62d1c5f7496399822f345698cb5199e0fdc1d68bda92b306dc0d880ad02ea02ba38ed0a10ed641a221dc089194d10762618405132d02260448cc0818b014c5d240898b7616dc38e841d0112099453582e3018909960db81b5007103160d881b513760422044c00512fa09940d881b5020e0b4c171871d07ba0224535800b1632102c4ac408992c616ec0c084eb0b6e1c7420e82950b62022402b843b018a06dc0d98969147e261402c8b0893db0194040471d92c61c7400681b50362041c16981b7006e07ac0848295079e0f04275830318be320461d8733855a1cca4ddc4c3132f0f7443c496b97de30ec66b8a73190124ee2d485b10a7d1c762db85bb084a258c49d81b1036a041c16983dd008225ac2598c3b19ae1c7457f496b800a0fda49dc963036206d449d84eb021124ee4b5893b052a0f3c0d883c1036a0c0c083497d92c60a541e781b1078206d40c0810709d60c0a49dc1b1036a041c00382d30026004449d497987de125249dc3dd04ca24ec38f87bd053230ec1568c8092d7258c14a8ba48c3306dc0d881b50016041c084803705a6130c30c480990121c7c29087bd16e603024b1c963036206d408386750211258e2db85a9036206d4630495998720ab463e494d836e06d401b803903d610142d3494787b632d249fc1b7036224fc4a6894700be255404b8962928f06dc0d881b3128e025c4a1494d836206cc02e808d00b6277a49fc26700b627b2133c1b7036625ac02f894c80cb01942e3826700ca0f241e9912104c91a66029814e8c73096434e426780ca031489f82668b1b134426a8ce8848f16a42dd8455036e06c41e983c104d6481412343678b5216ec22a81b1240a26b45ac80f11539091e54e899701162cc2062c24707920f4c0629161000d099e03c8cc1189e1634123806519b613541b38712818b091c03280c518be30645e682671981031666080c5189e06c40da8109098609442c6824700ca08d41b387a314310d9e822830598be10042078bcc84cf16dc2d485bb081e11542128958818b0f3c1e080ef060a329c123806518be163466080ef0b6e16a40db81b10b76115427a80c504ce336c16f84d500d1099e2db80ef0b5213d40db81b50f9229dc34c8bd518ea01445fe80b9127e03c44be40c587ba2edc61382df09aa2c7c600406580ca099c648406580ca03141e781b107920f4c1e081b5020e042418184eb23fd099e62780c5000a091c03c804100ca329c13382a916d9099e54281d080cb324412380c500ca01040028079198230ec6658003101a1c4c815826719ae18e445e4267836206d41d28a5319b6313c17d810680cb091c0628041000a01e411a85b7036e16ec0da89790b86099c1b389bb1922306461d8c6b19b6013c5f781590e3e41a43ce88650e7a0194214863903a200dc45e82a9084a335c8238c7b196918e60f581c50c712b4633d90dc8c330f3c0db83d3036a07ac10986190b4d0d9e062800507920f4c88e920284cf031411a81b1036a021c1b3810705a6099c02a89bb192233842f18b1c93770d3c29c80c084cf06c406281b5010e0d9c08485a90b7611541e08267048e00142db81b700de26ec06082a5091a07144bf8037083e2564535cbc9196926ee0628247010e0f4c0da81b106ce0424261810705a60f3c00281b7053e07440f582130072101464885a719810d9e2d485bb08aa0f0413389790b8616dc1e984f515a2125c1b390f692f3031411a89790bc2334a4bcc041165225e48608c9092f316a42dd845307a60f0413480411652481403c8b7d12f2095412c8c9692f3010400281b7036206d411789bb12f229ac3d190450f12100c202801b01e600e45de4b7d96fa331a902ccc1088e334a860c1b1036a041c1698b1d963a) (ReplayFast.packedGroup 6 0x2240a58496887708dc0e143d3808e36ba1e7c5850b16125a1e4c1df0eb603f21e0c7b9100e2c1a09dc62702762cba102c203040a03021cec58707ea11c4180436789660c720d8c43503610d6628684ee86af1484248431d863a124a0edc1db216e100a1a8c1f523d5019603289b4863b0194847430580ca1592180c06520d90b8e032919284cf01948a5426580ca424a123c0651c990906032824083b301948f341bb80ca467a0dbc065137d06d603289aa836701948cb402b80ca00aa0d8c06516bd069e0328ae6832f0194555418b80ca29220a2c0650b79050e0329104818b01941ac40c180ca0d5a044c2fb054d01ee0298197204501e60ca883700d70424034c31d0255019603480c5036606dc03585b100ca16ec21e406580f230645f78079011216dc2d485bb00ca11543cc807b240a023406085c309e9030630c8799018203cc0db81b30e4903060db81b5028a09940c5407b836610ec133805d00b6282a03cc06900a616a40db81b10b7602bc056861f08a501ae00881d880d30314034801100d630640608cdb00f231ac02487130eb229743f885a90b76115406085b7011213d46608619036e06c40da8a3509aa0b9c4a089ad080a006c01c8bcc80d70314008804f00f501a66358079018a06ec1238cc1216a1d4c389871f0f22030403484b3093201940358143034d093621e9046834f2ff40d38cf28287411430c84d5060a25aa035c24700f203140dd861919821c4c822871f0f3a01a425980c1049a050c6798c9b00d62dc4611424d818218645f18bfd16e201ac5eb4143818233040328079048e42d43a98713208a41a43b5871f0f3a01a424c81a700d6050a0d3c0c51882069c8468c87055221fa035c619018a06dc0d881b505ce01ac2028441016609445b78301127d06ee1238069093206ec6604247809a0e720ddc0c10c32163403c90b5213a121c6654069818216dc04485a909ea0b8c2478cc10376186403c80c10b1a1c4c822806919b6186406281b703621004035840508820fdc00280ae80d3030430c858d183206ec06085b7011216a427a83cf036e06c41e082470b8a1fa41838069049a336a171c0c10b6e02242d484f50b6243ea097c5dd169d030690180c1018a0f242d8812f092a125c259866f0dba1aca097c0c501820b8c097807906ce171c38f879d0b6e0f3c5d1868d0a4a0b4c1a885c3036e06c41e983c104d202cc64881df04aa30621b3c2e3025e480c06080c5079e0f24261848d06ce115c1688831080a0b8c4cb8cc088af12340448a690cea1abc1534367825e0d442e180790c3206dc0d883d307820a8c38082d304d21c7c059879d0c22304c4a28c9086a316a42dd85c308a503060608c6a8603003401c40c18c3216a40db81b10b7616c41e983c10a7a030419685c30b8e09a422980b31832334c5178cc0825f30142e380c5025e0d441fb8405037601e400187f10602130c2008cc0860302241e783c1060216a40db81b10b760f4c2e1826908a602cc1b38b9718410d461e483c106a203042e385a9036e06c42dd83d30b8609a422980b308ad04be1e085c7018a0f4c00280110b8609a409781bb00f21a64834876b028631aa22bc089018a0b8c03c871f0f7a0f3c1e083010c3212cc8ae8367181630046078a4318450d9e90285a90b76115c30c81b50f920d9c07b80f3138114962d483c1054e19dc3588896873b011c5ee40c58b7616c421c80c484cb017c49c418b836e06cc0da8145133a017449b40c5818a32d2078d03904ae1c4c1968b3e818b0e7407880c5085e333a078c0570315031613280c50c32149403281450f3203cc0788c6b07b606c40d9805322be445c6658809194d1e6649d8798828b06cc0da81451345149660c806507b641a4820870f0e76333c11d89750a4a022c3cc4145836e06d44db80591279050e0228619187630640ac817b028647ec0a2493b836e06c40d9893b13d601644ad493b836e06c40d9805f00ba250a132c39d00ca06cc61d8ccf02b210bc11d8a08818b06dc0d98265018a27b45f340c5928e03123ccc1b7036206cc53289df00b62552062c265018a32f42f1804720d24104118823b1971099606281b703620e7402392030f32099460c8053015a094411987a9008e47b221dc1b7036626445878059148909963cc8065073a03142d485bb010e099421d47998bc6338221dc04707b6410a1cec1b7036601940408bee818b031430c85b70b5206dc2d881b5065a03041718799054a0a9c169893b000a0e744a5843b128e253c65a895917be2f5c1608bd90e8a2fe426184a523222c7c3f2913b17692566062832d129610ec4a78cb500ca251c1968799054a0aa415382e30b6e06dc0d98ce1183232041608c3b0e8a335c8bb8a81094a464404188670d2a19024a7c0c5065a030449d8947054a16a42d8839d05c6253c154905704722fca4a7c2e3046e33842f18ac292970cb42d485b1240105160bd814492770cb406081b10366053449d494596ca301a3ccc0c10b5216c429d40c598b60f241e08353018216a40d881b30b62480c0a680c5073a2fbc653806519c2251c60c85e306760b8c2d485bb0e3e1ea4119826584a2115413246998c322f945ee8bf717ae2fb419c8a2e8c330224627407b80ca01ea21dc1b10366014c0a6420d880a20c20ecc06521e9056e0ae815b0f65))) (q (q (ReplayFast.packedGroup 6 0x67457a80ef09fe047a164c56906fe0dd41bd8aeb070e063c07982e315e90a461e380db218e107a09fc56915d6162c2bf8a61027e09ee1c38190824b0f1428e812483170e041bf837b14060dd457583c506b60f1c2d585630abe15645778af7027205cc3ba87770e921cac0c5827b024a2bac5018af702722bcc4d9829101ba036c02781531cb90a4600b803310422aba13dca0315de062c040896500b636120c5c0df025600d400b8031155e259402d846904f603220b9c16702ca016c06f8965024b00c409540f78a2a147406f40a586fe0dec05d80f715e20dd457583870702280c098870303560d6c1e385410b3615342a48af315ee160413280c515ea146428a89b315da03cc18b818f0f0227643a4879f127a005c00d801f12ca2abc06d80a515be09d41648af881770dfc1bd8381140616942d980bb0aa215245778af7031611ec21f40bb88b60dfc1ba837b15d60e0450181310e0606ac1e28125017627643ea850709fa142c5768af5136611e441d829115dd02ee22d85ad15d60e1c09887030356064405d90af0fae141c27e8aed15ea05142408af1011a259205dcaeb070e04c40c8845b0e060d6c0b3808b136605cc05d89650906120421fcaf9062b1724576412595d604c438181ab06b62bcc28187d70b3e42bc39381650116037a07bc37f06ea0dec57583870702280c098870303560d6c1e3831515ea03dc0928771215e276440e8191010e02344b280db002e0b8c57985030d6e1f5c4d9845f00622bb2171c37f06ea0dec5758381140604c413282e315ee16241b4cafd0d4214ba07bc37b06fe0c5457a83811406153407b850d15e504961bd837f062a2bd41ba8aeb070e0e0450181310e0606ac1e2835b02ca0da457980df0a0620ec04580ef024a25644b2436986f60dfc18a8af506ea2bac1c38381140604c438183c506b6157c132850d05c62bdc2c48afd087e142c4d9883b01de13a41b4443f86fe0dd41bd8aeb0d420e1c1c08a0302620d6c1e38689087e1baa18ac37f06ea0dec57583870702280c098870303560f1c27e86ed13b213743ea846108ba0c523bfcc6f15dd13761e3837b06fe0e04501837515d604c41c386ed0f02205c27e83bb0a9a15245798af701ee168c28c851513662bb407983fb09ba195432b8afd0d5a1bda07bc37f06f60e04501854915ee150407b80c48ddb06440c78087011a03cc4b289b301b600bc0188aaf0b9e2bb2344c1ab1136227485787851056059c0c8846300ae021c4b140f786fe0dd41bd8aeb070e0e0450181310afe160c57a8afd0cae1a24376889d0f0a063c07780f701e62ba43a689b28d130dfc1bd83c7087f17ec2ff863115f10da60c7877f215e276438181ab02ce12e41b487d50a0e142c57689b307d604ac577803100b625921b4c45f08ba2bb41f58aee8657190c344429181de0dfc1ba837b15d60e1c0c7877f215e1c9c4ec85b308b616b41c08a0303560d6c2a8816700b62594241848108ee2be45768af10e0a149c3ea8af50a0e142457d89b30c860cac27584ba834704c409c8a6115ee16140d1412586b61dfc857816700ae1c9c4ec837f06f6039424c80df078a0f1c092812b006200a4576850106d2167c3828af909060a44884895b0ac6250421f436986fe0dec1e3846508d60c5657782b798de2be2092c5b30a3e147428980dd15f62bb457a802f0e062abc293831515e21e7c8e3827115bd022e575838702620f140c7819101de04a40928369107613dc28e8afb15ea2bb407b8ae90116259401785cf155d022e381808715d60e1c09881a906b6022c2368adf0fae42bc0b380bb0f660c5415b8aae92cf11943eb90af02ce015c02d896381b225924adc0df01ca2bbc3bf89d9215e059c02b80dd0062275c576846507c6140463387d481bf037c4d980e115e5037e07280df13710c0e152830292b306a4231808d0af628aa4aac5910341253e4e59108929711e4062432b8a3e0cac34449478cba1ba24a2c4670c5106b60d6850b1055199e333917e8b5311bc2d4494392863cdc11d8da4928708e411b8dd092831264202800d130124fe238843c927b03cc08f493b89ce125a49cc36f072e030249bc4ab018921260fc8b0115b520262398424830f0f740c38c3081f70b8426a80fa8f9311dc8ce4799832a041a3b7cee31d7e0abc765476988f210f2392cd39081634ea380c40f08223e3a358cec31d92133c7634333866615f419c833b031e3044374469983da05b233ac23721e1187e0e18c8507cd067e0cf81a28c331ea43b781468c2318441568a748c233a041578eb28b7b3a141578eb68b7731c414d45b78472369a2d8c5fb0dd516362b6845d230515de13a91f4827b04f406f80e115e62bb457c83b58a2e0c3e2e48afa827b13dc2d9830f002e04f458a858d0e0a036c06e8057109e15dc2b98a6701462c4a09ec01709ee16cc0d6856b076a21242cf80570ef603743dd813d12cd0ed600b85b30e0a2c145868139003e006c5598971185e46740288152861f13dc0d685b10ad60c3c2cf8705076a2c1409c84f2861f1dec3b487bb02420c3c57545b189ee168c0d68b0315ee2c2c58a830f0e0a13cc090812d02621d943b48a630e56149c0d18b13010e028c4b785a984fe031a2c6cb0b003625ba2b2c109021e01a628c80688a4b0654084448f853e043a22bd12709d6) (ReplayFast.packedGroup 6 0x16cc2d68497097502961bf837506f62bac1c08a0301462bdc09c8549014216cc2d683c507121a842b780a515f6190c19586550dd2226c40f852d090a12ea052c56f06fe0dd41bd8aeb0d420e241c08a030a921c14050845b03560f1405d8a61014a227441581ad09fa26cc07b8af4814b1ba437586570cb217fc3008af515d22bc456f80ab2335028e05085b30b5a0e041bf837b1406028c57d80d90da61ab457e80db15de15440528af5091a12ea06dc479062903661bf837b0142036423c80a3062a2bea06cc37f06f6028c05085a50b5a0e045018aef0aa2439c1bf837b15f602842d283bb15ea029444b8afc814b13f438280a108b60e041bf837b140606ac1ba8aeb0712195c2ba90ff0b9217fc576847315e1028e1e280a10b6603ca050c37b06fe0e0450183c50142153457980a315f6145c07940a386fe0dec1c08a030142152457b854d15e6154457785930a820f1c0528a610b0a031428a8315056d02861bf837b078a028457680d901b62be405180c50daa1a3418740a386fe0dec0518afd01422bb406d8af908d603641c08a0306ea0d6c1e383bb0b560374288851f15ea26cc09e86ad0dee1a1436b40dd86fe0dec0508aed01b60c3c57c40a386fe0dec06d8af901b2028457680a3018a0ed406c80a3018a0dfc1bd80a115da036c57c846b023a0e04501837515d60d6c1e383bb061e13dc0d585110a3e2bd44d980df0aea208c2cf884f0e921dec02b8165025a04c453081a101de046c00b801b01ba2592051c11d06fe0dec0508aed0702280c1ba8aeb06b60f1c2b1855f0ab22bbc5798af70a02028a07bc1011075036e1e38c34814711940d581390d4216342b7896715e2167c043877b0e4e09ec0b38a6100b6028c4b240d986fe0dec0508aed0702280c1ba8aeb06b60f1c14880d915de03dc06d86ff15fa16442c1815118d903de2d1837f06f60f14280850715e62bec079c6430d19036e23282910ad206ac4b3859f010e1c9c13d8a610b0a164457b8afd0d42460a06cc37b06fe0dd4575838114060a442d185690b42028457681ab06b60f1c21480db12ca03cc530838701b2227c07b811d0b3e117c2358af115f2050c2c08afd15ee18c435085b0823b0dec1bf83c70e0a047207bc5a30ad20dfc1ba837b15d60f14280850709f62bcc57d8af5065615fc2c4865515ee2bf435086e881b30d6c1e3877b0e4e059c13d8057010e0362079c2910ad206ac2c285910b1e162c57b8afd15e22bd435086ff0712117c29384fb10561f2c3bd889d0682059c4a380470532018c39d87b681b70dec1bf837515d60e0450182910ad2028457681ab078a11b406d80f7136614240798a610b0a164457b8afd0d421bfc4d240f38b4615a42d08387023e023457881430b0e2bf457a86ff01e6447a08fc1910f06276439587d5076e031a07bc38106fe0dec501837515d6028457683c501b611b42b481ab078e0484530808b01ee047c3c141218b4615a42c285910b160ebc57b8afd15ea2ba435086ff071213ec4e1894681ef11b42d185690b4206ac046808b15e227640a1858715fa2bd437f84fb0fa9036e2d180bd802e006c09589b281430d6c1bd837f06ea2bac1c08a03031602844b280bd018a0a4406d816700b62bbc02b8a5481b72bac50180c5052215a43b890e913b2207406d80f714c20e1c046818f15e205140a1858115ea2bf457b86a10dd2134c29640f78ad216142c8836915ed036e3b8881d13b243a43bd8aeb14060a442b481ab027e2bd413d8a610b0a16442c78af715fa2bc437f83890d421ba4231852d098e167a05ec37b06fe02844b2838114060dd4575835b078e0eec2d184f70a36143c28e80f715f62bd44d9831701b6021c05e81210eca047e39585a9023b30d457c40db817e05943ba8749023a1f6c07781a514c102fe09681a2817b0dec1bf851d1366146c57d83170e06143c57a8381140603dc27b85a303560dd457583c506b60f1c1dd808701b6016c05e80bf15de047c0b287bb025a04c457b8a61034203bc25b857515fa1ab4896411f8eea1de4857874907721f5c3ed83850ae6298456f80ab15e1036e28e89b300322abc00b851b15f60c5c2878af501ee13dc0b487710eea1ddc22c87490e5604743e780f515f22ba48f0821323662b7c0ea85fb070a09cc12e40a187020dfc1bd8a0303560dd4575835b078e0eec09289b3023e168c27b851b0a1e03dc57d8af50e060c5c0ce801701ba036c02b81690eea1de43bd87490fb6298405080a315be2bc42bb857315f2167c22e877e833b0c5c38184f3084e04b409880570346298406e80a1034200cc56f80ef155e0e14138826c823f0dec1bf81251366062c1c08a0306ea0d6c1e380c5023e213406e8087002e00cc55783130592067406f42c995d6280c14884f302ca13fc3b88af513b204fa148c131027229842c28af6833b0dfc1bd83c7023e03740198aaf0316031409289b3078a0a440ce84c107d62bbc3468afb0e06142c242856907020dfc1bd8a0303560dd457583c70dae30d4347853515f22bdc2338139175106761bd837f078e0672148c18b06fe0dec1e390f9033b190c61a8afb0b962be208fc18b018a0dec1bf81251366015c14880170066032c557831311160dfc1bd835b0702280c4168af306ea2bac1dd81a302ce1dc43ba89d9103a1d241648a610b16)) (q (ReplayFast.packedGroup 6 0xe1e1ef8982870b12cc24a438187ba17021b4cc1d20ca47ba1adc56509250d0625780c48657444c59a431782e60a8a18ac0450e390c4e4bf876910610c3e81b84990a7232ac447834f22360aa4076815722f50c362398481015d0b8e3a5844717390b2620580f716810ade25983f112f20fda14fc4e30246042a0bbc94f0d3e0dcc0bb429183d644d213dc5dd1ab509ce2bf853e84db0b7c84f425d881630c210ac04f1741083641b810709ca04aa042c5af010a20da0d6c5b5080506ae1ee840b10f106960268abc83470ba48f9416b857200aa066c04f032a0334060819702d503360278261019a02b20cec7d5102a13620c8c58108e203120c5c3df0e2505ce1ca81d303a20c6c0d941698e36121a0b2c2b116f231da0b1c29914de2c820a1c25f03d104fe8ee85190e9a470209ec04b188904e624c820c826f095c8664131853e2ffa06bc28d01ad049616e8bb28243419c013411f815a1f2405a411d939e175a08dc2dd15a1046602885dd1bb503fe6578f4a81ef130c65b83e681e710bc11e8cac80fb033c03e40e7a22618fa06fcfe701bb13ac76c40db8816191c52840d9882207e446e869281930a944de802a81870e9c4aa40bf81fe069205ec72b019102ee287880881570ac414d8a6f01cd028e257849481430f7409b408b83da01d616e8a3680cb019460e402f86fe0dec1c083c5140602842d980a300ea2594241848115f22bb404580df025600bc2e68aae81170dfc1bd80a100ea25942408aed01462bcc23e8aef07c6120c57c870506b60f141ba8aeb0702280c055854d0b4a116c2d681ab0116167c411877b102205943dd84a7025a2bdc242853c81170dfc1bd80a100ea259423b8af109022bb424180c315f101d605180a106f60dfc1c08a0306ea2bac1e2835b077601d4045859901762bb423c847308fe2bbc5788af900b628442bc85730ada09fc3bb8afd15ea2bdc39586ad0cce1f3c8bb8afb010e2ba418680bf0706058a05dc3bb06b60f141c0837b06fe0dd457580a1014601d40458a0315e6153422d80bb017e05943bb87fb017a2be406c8af108e22bbc02d83e3086103661bd837f01870f142bc857315fa2bd4333830e817b0d6c1c0837f06f6280c0518af30a9a0dd4050807507762bac05d80bf02ca1dd440883c5011602ac23a847b15e22bbc2bc856d07c62bf457b84a90d5a18d439840bb87760d6c1e2838106f60dfc1ba8aeb0142028c03a808b0b3216942d68a03010e02ec57885790ae615b457e8af515ee1ab433391770df22bec574830d0706172457c847b0c2e2bbc56f805b0a7e09cc0968162817711c423a8aef15f2016c8ab8a10814b0fec224408b940602ac579854d0b66022c09589b3014a1c145dd8af9003611fc57640a58b66116c0d5884f0b3e016c3bd8aef02ca11e405f8aed010e02f41d9408b94062bcc2a6845b0356005c0458af90e0a20942cf872b0ef616a40528164811702dc5798a0308fe11ec57689d715de02041f1805b1b0101d605b83bb06b60f145758a0301562bcc2a685b308b606ac06f81290256005c0458af908fe11d423d8aed13ae2bc4577808107c6030c02d8be900ea167a045c0df078a16cc0958017025203bc1ad8aeb01562bcc2a6845b03561c1405d805b15de11e42388aed15e2030c3ea882513b220543fa808b14c2040457a83fb082e127c26c40c38ae615ec57a810114c102ee13f8af30a9a169422d85ad01921d1c8578167025a04c409c8a6115ee040487d40ab95e615342d985950a02140c28284f915da2bec4d98af508f211cc23f866715de2bc457c8afd071217fc0558173026203dc53040ab8ee243a486786550d15028e050837f06f6028c57c847f15da02ac283850915f626cc321838a81570e041bf837b140602840518af908f62bbc2a8848312ca016c23f8aed0b66116c1ba8aeb078a0d6c1dd80bd00ea1ff405583e1086102ae1dd835b06f60dfc1ba8aeb0702280c050845b01462be4241896508f62bbc02d8551078a16cc23f8aed017a01d423a8af10b5a06ac3b384b90c862bec381859f0a4e15b457a848d15ed01d63bd807502ce030c052c087017d028e05085b308b60e041bf837b140606ac1e2870501462bdc2a480a508fa11e4238896515da2bc42b680ab15ea13ec1fd88230fe602f420b83e10b921d9c3218afa81570dfc1bd80a1014a11e4576830f06fe0dd41bd8aeb0702280c0518af701561eec05080a508e22bc42b6847d12ca152438285b308b616b40d583c506b6190c19586670976195457e84eb071217fc8ee90ed21fe04644d940ab86fe0dec0518af7014202942388af10ada11e457683811406152438285b308b606ac1ba8aeb078a1dc485790e90fae141c57d832b0cce195410a8afc814b0dfc1ba837b15d60e0450180a315ee04e42a480a108b60d6c1dd8aef014a15ac2b6857115ea2bc4530847708e62594576805b04fe059c8ac8777010e1cac4a980c9003626ca052c37f06f62bbc1ba8aeb0702280c0518af70272152438280a108b606ac1ad80ab15f602ec53080a512ca016c06c816721e62bd2052c3bb06f60dfc1ba8aeb0702280c05085a50e0a028c57b80a515fa04e40d5848108ee2bb457885070b1a1a3c44b40d98e0a06ac02d816722b242bc04387d713aa142c4d940ab86fe0dec0528afd014602841e286430cce) (q (ReplayFast.packedGroup 6 0x158c1f847778d821dc633d89328cfb1b5c7f28e970d8218de08988c0886f12bc21b45cb8492229a02dd1f900b5172612a8fb086d70dac49689150b9a23ca1b5c36b11d21724478436b8b9e172c4894317862e0234458863711650c5e470863711c50c3e18783090a620f6c1ee80a31f650c3e184830f0cfa0f6c00083dd0b7e0dac7d98fe51d2e1dc479980130eee08d455d86b9065a08c43d487a70eaa41bc18b8a831f2d0c5e1ed83dd1f66004c74b834b092a0d3c24c8f01062e0f7415482b9211a09046e7477783a62fd4359477187ba3f947f082b50ee208e401747718d720cb43b8436b86120f741ed8fb3091a14e40db831d07ba3ccc7808fe107b63ecc0088dcf06d63a5a3b3c3f903760fda337c41901890c3e1ef83dd1fbe0f743378fe70cfa3f9436f84c31d2e1d9c81b849907ba19ec86c887110d21d54414830f0c7e0ac47cb476787ba0f6c7d98e970cde3f9c33e8fe51fc2162436f84c31e021ddc24c850d095e03143b383dd1fce3f941ed8fb3002210d41fa847f0d0e19ec86c8919125a21a42f688290c751d9e6e7817102b21a1c3b3477787ba3c041ed8fb31d2e3f8424a831d0a6206dc0088f331b9e0dae0b8823d06d51dd61ee8f011d2e373c0b88159118900be01786dc8ee300042df823914291db65028e888e4f095c393467d8cfa0e3a0fbc17b03ed19f633e83090e9b12cc008831c8cfb0c241c784b30cfa19ae32586510cd62eba33ec4b3206e0f745728385036e092433e8dcf07ba1d340ac8f008e9b0f7474b467d87ba250c463436b84920564463430987be0f747ef407583de01d202ec74d238204a202dc1131141016602e805900b623da02ec8cf00ba231a0fbc3390ed904061ee8d4d022232fc66183db1f66126424684b323ee2b1c5628fe51d2e281c077810105460c2419380df1f2e44d44f882b11e661d4c3aa89091202239c46d890d120a1e3c43282d903ee15c433e8545220e0dac320411d8cf604723b4c7cd15fd1d9e33d88d68ecb16745ad81868e9710641fa4749818a069c274849687a342fc86186e8845f178c1174219970a2d5410c83d08e8f0a9c1b782a28e77177411d89f68e4f0b845b78c470cc917560fa85d4858b0ab453f413784ae40bc09b41fd83fa07fc060424783fa07fc12382c501811c9600581ce80930124898471d89aa2b3238dc6e102751c5e51c83808e23161c0574709929a2d02382c59907ff0ffc59d470183f2463a37bc1df08821bda37fc2a920b51be62618b408def09442d7428589ca1a4a04fc005007a00dc04f828510991bb636c837b06891bae26188368dd31c645a58b648407080c0a146d5892a0a948b98152827b111c3d8813c81fb134407e46d187b6291a365c29f0e891ade11b914687e7004421a83f28d630c9c8d543c9864604aa0cec57307f613ec0ce41e180a602d2099c31b06420a8a04bc31b03c1025602582550265024e023872081230f7404883c901fa462c3518095216902461ee80910fe2100c04b809320bd024685f83fd0122077a350c67b21051a4e1a282a305d20302344c1f521591a162d585130422260223ac4751726434a33ad0eb157e2e5209dc5d90275199e0008103076308a411083b08b6f0b742db461983de186232cc5dd1f81195e2ee8fb48c870b4c58c46398bc63f22318c0432169186682c8a2c8c2f178489b45df93d22a3a2dbd08716b916d685a8753164116c602590a68a3b16c428e8e188b63095412c8f668a2f1934328851720c90d7e20781f5105e0d7a2d4c51504cd082e238820a88ab155c52a853e8417161c22a41e185060784105459b85fe043a282c33b0d8214122ccc1f903810c2e023867484fb0c2c13e436386c61b2a0afc6ff02bd0b8e1ee82e2898f01342634595894205922c9c7010e4902962b980a480f7169403d459187b61c422c7c3dd20f911d62ee84748b1b068c8d4457b8bc21c5a05fc39f017d04f62f0813c8af3012c5c045778aae24fa20fc375083d06462ab81908aeb1644639456f8bc22faa2b6c79113fd00ce24080331941048620781f502422cea21cc2f7021506a61ed8c6482d30f7c0b4407388fa10f421c807307ed057e0d4857d02bd153619c90428a3b095c7154451815e114428e4549893e1b3a293c5271f3a27e47924541878e09a229ec2391b5114be358852f09a613547b8452fa00613447bb452d89321672293c527055a0abc74d452796f6398228fc1a7092d147622780c48a3716245e04519872e00aa285c5570afe0312284c3df0f81141e1ee84470c711416384829a8a072adc83a450197320e0227bc2fb09d609de151849709260eac13b44f38afe13d42d5853e89cb0aec15f80c089bb14e481b888f069e320a26cc9970fca03da21fc295087e0ac41578d7e842f177c09e8259042e1e8a263c7af067e186225dc40f21920e0225cc7e50f261f7c81581dd096f436c0e044a989aa044c20791a105cd129e0b590aa88ef1b4421e41ad835a16e223ac04b164911b6057895f016111ae002836688bb0e8c8cc43d587aa0b9a22cce651d5a0abc73f443f9b5a297c6dd44278b6e376a20fc6af239d06c60dd857f03610f8e15a8b3503de279443343b9a11a19043ab8866876f102c8ca43b583de289a1d9c517075641941514277854e19dc2e18276875f281c08543a787be2d521cac25b0bdd) (ReplayFast.packedGroup 6 0x155c2ae8490819303142558492815700ec1c7806907ba2e8c7f28f97000216fc2d085a303361d24084810f1fd2044416980ab016a09443a140ab87ba3e5c029804f1e02373c29e8e9702b202aa052c3eb092501a61c7803b07ba0c3c052806909c613a47f08fe90192099428580c507da0e142b191091fca3c04360833d059e2442064c06909d20e3c010830f07ba16b423c847d171a353400e838508d61b2429f406987ba01a476c40a580760f747cb4069871e029403480c9014a00841ee85ad0b6610d41898f331d2e161c6a6812703f2038608988b481930e3c0728264814b008418783ef07d612cc20b8c3f04c901a618780e504ca0fcc22a849480770f6c1ee8fb30076161c0528493174632ac0348525012d029601d80a5086a0f746e78fe10b0e353423c85b300a617fc5d5801d070a12cc0db8e97016202bc79983a3032a052c11e8ed900ba0324070401d87ba0c3c7f480211fc23f9436b86c10039029602985ca80770c5c2e5808708b610d423c803b061e2e8c052403b8bfe11e421a85a508b62eac043853f056e25e401d43178bfe021c002846b009e0c5c22d847900772eac1ee8fe51fc2029418780211fd21b5c01d86c11a9a00764598917003a23d2052c3dd1fc2373c7f28f01198632fc5d5849708aa1bb40b88e9702b2234446988cd11b215cc27d80a50d8e2d8a18bc04f062d17fe5d5847d0bfe013c21e45ff88fa172e2e580068bf3125c2498537126d172e5d591628b0f003488445678c0e180c498406989262b1c03482a289af0f7c1ee857309ad14f629e8339067e3e7a29ecef106763c0a263c37b0db510c664f837704950d860ac84c6868322fc461860111710c8643f91bd16d5047e08f892e80b7099428783df07ba3f7c02d84e71756031202dc3dd07d606ec1ef8fdf061e016c1c2898b08610996190850d04ca157406283df07ba3f7c15b84e70ef10c8681e83dd07be3f7c18bcbab0879082e2868340823f24d42ff8920822b17b447c40e381c6379411b8f4c81c708ec29e40e1822622da05dc287141d016605c823d0b9500ce8f48ef680430e3c01085ab0b66143c286803322c60fc2019c30900421384287878080430c2401084af0b5a168402c811503d60f747f08d4d1db21e7c6e780331e6625843c58735095e0f7474b91a5080a2eac1f8403380260c72010c02100b20f74184811501763b646a68fe1061e3fa4190867d00221d9c1c2402180b20f741848033022a02ec76c8d4d1fc20c840f5830f0986373c1898f3312c21e2c39a875923a60314070846b1d2e044c8d2802101f2101405b817907e211c405740e187ba3f8433e8fe88177016408a8309061e12cc04bc3dd082e3b6202cc03306120c3c1ee8fe91fc20164259848d095e3f9436b8e970d82431c6e781771e0205c405d4059806601642d690c707ba3f841878fe90642025c7f286d70d8223044928e9701c2038c46c9179121d025e019830909d20454190830f08d60c741c280130a7e06540838097023d01661ee8115061235341878fe909d613a43cf80c5063a004c74b805901ae3f9202cc3dd1fc207ac6e78f3312c21e3441c878b0e6a08f42df86c1056a17e421483f1080a009402c8287049e0dfc18b405980b2159c47e4115864200cc18483dd022a00e42c3836101de13a427580df1fc2373c062820b01ae016c11d83291fca1de433d843120c223ea2c3c00d0a1e1434342436180660c8401c830908ba12bc06284e706c100e6006841901a600e222ec38d06110d860068776822b00cc19083090422013c08a80cb0a1e0d8427a858715910d8627487b30efd0c86193851302560c248fc84eb071e0034105831c806700cc1c740e58376125206bcbb10ab20e12019c30908ba0e34019405b87ba3f841878fe90d7e0c82019c45d07ba00cc6e78e311fc20c3c7f4805b1a9a035c05c80e511660c863608bb11fc90396456830f07ba0d844518e9701ca038445488a10642339222ec05b04170f747f0830f1fd20c242598fe50d8212bc36b820b08630f747f28fe721361dc2105c7b70611016e184830f07ba139c27584e101ba3fa47f08e3100b612cc25784171fca031436b800d0d8210641fa820b08fa2484459808d011e10c4471405b8612016c1c6c00d06390c5e1bb890e8177056446c405b87ba00cc1848dcf1c6203742758d4d01ae02e402d8e9680670c2418783db07ba1e1427384eb09c203747f48fb31fc238c43d98fe50d82045420b879f0b5a1b5c49283f3017600cc1c6892111660c5c047843188ba23fa20bc3dd1a9a3f847f48fe50d820f6c7d984af23ee1b5c31b8e96822b0f741848fe1061e3fa427384e107b63ecc3d98fe50d8203742758057002e1eec24684af018a1b5c74b91f908b610d420c892b1182246c48b81150a8a105c3fc84308f770f741ed8fb3002210dc33783f68f6700442598bad086e252c1fb478586121e143d98009071e1ddc27484e306ce1dfe3cf84190ef11dde1ee8fe71fc20c3c7f483090efe143c27a85a10afe0e1484d87768f6f12cc3bc47b387ba35323d8c3c7050e45023cfc43701891e1600b8309061e0f6c1ee8fe91f663f847f380110f02143c21285ad086a2eb48ec87779fca1b5c3bb478187ba0f6c7d9877f86120d9c3bcc3dd1fce3f841ed8fb3061e3fa48ec8fe50d8219ec49986d70abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x469476c810b05a60bec57f8f9680370f7424c85b3003a0c2474b8ba31fca00648238f33056a007c00d81eb21d61e2c815910b1f5d006e1ee801d208e3ccc1b584830036044407587530f1e166408f401b87ba00fc6a681f9114a23a400d88b4803f0f7424c8fe50caa19e4194868d07160eac18f863f054622ec483890311ce24044338f9709fe007c0f780f50f7e0a6c1c1827c80b721d40b5402f86ea0cc200cc08f0612016c1c783dd1e66038408084af09663a5c7f282b5005e2fd400c80111b9e08f4046837705a20f34127402f803a00ba00cc3dd06120e3c08084b31fca12ac25780e100b6006400e8bf507ea052406180c5061e05142c480e51fd10526202808f07ba3ccc1c7830902023a5c2598fe5056a038400c84191a9a07e4580859882030e3c00e810102b60fe2080c3dd1d2e0c240a48495011e3ccc1528101083e0ad43288fe482b7023c1ee8f3301c20e3c0088dcf047a0c24249830f1fd21254290805b003216fc15481c30f1a40c40ad8fe50e621b0449786010d49056e04783dd1e6603841c780111b9e08f415481c30f1621ac0a4830909260c3c7f48e970986094422e8d4d00b600642fd801d057e0fc48e280690c9602341e48679049e197c1df80df1856044c1a0414981c2023c1ee8f3306120e3c128801d1f2e052408082cd17462eb401080111b9e08f455c82d303d23dbc16d82dd01bd052604783dd1e6604561568e968203038402d80190c4e242a017c905121617b42f8802f121d03861ee8fe081870e3c184805b0032030c24b8493095e12ac06282670b02159c48e40c3871e0c2400c86030c02030c4918497092612ac13340c3861200642fd84530b02125a047c3dd1fc20e3c00e90470612016c00c85fb04a20f7c1ee80e1061e32ac080845b08e612043138927123a22bc2b38573011e38c422480b31002030c2ba881701de195426f410181c20c3c184838f003a411c4bf85150a3d03861ee8309071e00740098bad1fca25fc257904700b600642fd8fe90dae1b0449786030c02248449a847319d9023600e88fd022a23da035c1ed01c1016e00c805b07ba095c7b7405b80b60e3c00c85fb003a171c8c6862d07e216943db835880b701ac1c7801d07be0f747ef8ba31fca0234823805b1e660fd4128838f07ba00340f48d4d0b8e41947f381f90cf623ca046c47f003217ec316406b803217ec147862e80330f6c1ee80191f6501a628a806a803300741ef83dd1fbe3f8c00c800d175a117424c84ab095e01a47999047080a10640628569011a07ac89a83ab055209c41ee8e971fca330c65f83df1fbe00742e185c51fce3dbc33d8b3503e6075c48c885f10ca20bc43587550ba229f433080eb01da119c261839109fe056c2fc8f00811b0074823840507ba0f7c7ef800d175a3f942e185c51fce3dbc33d85d7108a210485f883d199a077459a90db1f2d01a61ee83df1fbe117474b8499003a00345d68fe5056a01a41ee81ef00ef17147b7401987ba3f8c00e8d4d0032411c79983f103f20f7c1ee8fdf093212cc74b8fe5056a01a6875878f107a2cd4034401987ba3f8c6a6807704a2007421285ad08b611cc240847f0c460234187802122ee3f8400c897f1e6607e447888eb0bda17c447a917511c900661ee830f1fd23f840108d4d07be3f7c00e84b302023f9436b86c1116623d400c88c0811b0f7403b842507be3f7c5d183dd1fca3f8c23f825108e6188c240845b07be3f7c00e85c31fce426c33d8919125a22c448f8275011e112c71887ff0166214c1d48497128a1ab42f6893280ef0f7c1ee8fdf0956016c035c50f092501a62e18fe680b70f7c1ee8fdf095600741f84059846e0d8201dc06b021d00761ef83dd1fbe0e3c1ee801d070a3f9401d830f00423f847f486c1092a2eac1f586d700b6099201dc497003b00ec1ee8e31003a0e3c2ab888d0a723fa402c8fe500d217e4249847d07de3f8439886c1124222cc04688e30292001a034c3dd00b23f9400e85391fd20e3c01081bb1fc21cc413286c100b711ec48b892f0b9a23d202cc3dd0aae00ec718838f174612cc0d8831d037606dc6e7800d1fc201cc79980591a9900761c7805b07d60074249405b803a125c1c7801d1746016c03485850a6a0f747f4803b111a3f947808e31198632fc1ef8e971fc21cc4360891712522484471845f011a05ec0ce88b302ba01dc46c40698aae01a487d405b87ba0e3c21a8dcf08fa11c42d285ad1e0200ec7188e9702e2056446888a3011a023c3ba903f119100761ee838f061e008402d82650b5a169423e853f070a007408fcb8d1a99016e1c7847900b50396360811e80770f6c1ee803b1f6502960898ed880d3157449b403b807611c402d830900d212ac0c8849680d300ec184847100b6124a01dc30907ba00ec1c78069014a3e5c0728499095612cc74b8fe50562058c21a8fe10a3e14147f4416387ba3e5c2598fe51d2e0ac424c8ed91b9e0b3c1ee816305b63eba0b1c2b107ba058a167c3dd1db23e5c7f382df02c7058c14c8d4d0f7a161c3aa908d1e0103960348492819302ac34583c5064a4722055c64f098e192a052c0a50b4a02aa052c03b071e01a405283dd17463f947cb8cc3197e039407783df0192116c21a847d1fc2373c8a28f010926126474b817102b20ac446888d3119a0ee4363819c81cb) (ReplayFast.packedGroup 6 0x9442e28f09000e010481a41718072130c7808d2902e23c2c59d840f0fce1fb43f7882710de0814000867b21b2174484085c51e1105c60bf8f0502e209ae77c823380260d9a0bfc0390b8e05fc77c8f0109863bac169805d1de608cc78582af0e0a34a400680391e0a3c3433d85c5063a3c2424c80e70bb23c1a119c17f1df23bac169805d1de6130c7808f05096639741568705071a34a2102c5c71e1905fe0bf8eea833b322c4e781c082ff0b4c02e8ef301e705fc78084c301b234a420580390b8a3c247838f0101e60b8c10240d981b23c1a02ec03909863c0478282a3054e0aa402e81a3183a3c2c72e819d1df2004c18e8499049e34a459d87e70ea220a45908b350465093e10091030a3207a20cecf010986102c32383b680bb3c1415182a90e8e00e42618f011dd605c477c805d0e0a34a42e2809f85a20ef41e691a7013e09aa02ec2a70966171c02e41718072130c78085c51e1202762f08acc812317ac783405d892a2ec42bf855921dd00e62618f011e0a3bb404e80391de6017478581bb1e1a13ac75c8e5d033a2bfc3dc90452056170c20181df0c0a3c2202ec05d1df2130c776809d00723bcc0488eeb1e02093c1b38f04812307bc0b8405d80723bcc04e8f011dda130c2058b411e22169c3f68eeb03d641bc1278b9a807302747808eed09863c1411e8f0d09d613842738eb904e23bac12782751df20c7472e805d0416099c69480390122384a13acf01049e0194785840b16821f9c83191951cb909c678284c31dda027478081ef1e22425c2d38ef90f2a103c83c8d29001a0d9c7858265a1d6397211ecf051e0208f4775824f00ca3c2c3848a7d1df221a4414831d02ba126459b424f8016004c6948ef9082207d42d3423d9e0a3c040f78f11212e169c77c879b081e21bc6948a7d001a0d9c785409d9e023bb42618f0505a608f477982a3054e0cb41278ef9013a004c18e8e5d0956099478684eb09ce3ae402e820b0b863c241338d29007204f4709426782260482132c0011e0a3bb411e8ef305a6027460e8f0b1e02130c151824f1df2004c18e915d09320aa43a38b350656217c43590d90dbe3c1c36c85db0d663c3a04ecf0109863bb41698f05047a3bcc151824f1df23bac0f782651e16027478685c31e123974875878b20561b9a04ec4c305a63c14776823d1de63c04151824f1df23bac0f782651e161d1c361867b1d721c04694800d000e0b440998323220200dc04e90d484cb3c1415182a91e0212cc18e800d03820ffc694424f85522d043f3907920c6286c7758c1d1e160edc72e423d85ba0b6c119cf0d09d63ae2117c001170d039e00080e682b7056c78540fb822603ea102ce13131e36720f9c00100263c24249815d09320aa42f0832a83b3000489241bb8ed239720bdc1ef02f506de19a83cb22a506c61f18e5c833f1784784419d80020b6c5b38e5c82ff0ab472e417b85ba05c651b8e5c82d70b6c5d941639d723bb43ce875502d6058c58d416b8fde130c5698f0082c70b4c16d8ef309260a8c24c8c0882bb0a8c0b982a482b7397425282b50bce3c1a0a4c00102fd051600084cf147904a682090bf0dd1049e29884b0823f106c33741098e96082a04fd0c7040608140068007018207a4191809e8203096400085b081eb077420585f281cb0ab44d040e1a122077206ec0011709030e2d981288147156c0aa40978e060abc1558682811f00042dd408d847208dc6dc406b833e042201fc40f0f8e454a016c00104b2429a010c5e1003b0004390401b8b5e2e248a2400187ba0f6c0008fb2803346bc093400187ba3f840168309004212cc7f284ab095e126400d8fe70032007400085bf0d0e19ec59a8919121a21845fa9041224624ca016c3dd061200842598fe51d2e0aa415882b51f2e3ccc15182a5002605ca010c01d07ba25fc799802d1fd23f840108019000208e4852822e8043008400c80010b7e0aa4152832d04660c24010849509260a9420f832d05460b4c1ee8fe10a42130c0168fe900363f9c3d187a710d6212c331887b0cf2194c7f24021804200b6184830f092500861ee8fe11f2e00744bf8f3300420f747f282af0c363fa2010c3dd003a25fc799801b061216fc1c28ba3175a148418783f100223f847f48e970a1e373c156823d03861e3c354833d1e0214cc064401b861200641ee801b061e03747f485c71ede00843948f9680430f742e38f6f0612006c27080dd09d6008400e802d09662eb44bf800d1d2e0174799806b1a9900b61ee85c71ede006c1878fe91fc20084184801d1fca1b0400f88f5007e25fc0168f33001a07b46a6403f8612006c27384eb00420c3c2578097027e00340ec402d803a0fe200fc6d70e62028a00dc01b06122e8c1ee8497092612bc25580c50a3e099c29b85851fd23c042e38f6f005a09dc33b8f970716007c0868ed8805b0f7418484930956125c00d85c71ede12bc06285371e02147c7f4801905a61e5a00fc0190059006e1848493093216cc22d830917460f7400d84730832353400f803f0d1a0eac18f913505463ccc29381f911cd00fe1ee801d06123a5c5d18fe50caa330c65f80190b8e3dbc0fa915311d623cc47788ed0f3a1e5433f857309ae1d5483c881521d61f5479985511a4a44d200fc40507ba3a5c7f2801903d600d42e38f6f22a61e743cd873720de)) (q (ReplayFast.packedGroup 6 0x34a47768f0101ca414c46f82d31d7207d42088039066a2cac3ef84c30e6a056c013407f800201fa048c09107d1039601c8063893e397202ec5dd1e0d00f600081ed165e2d54815907903ba436c0c0403980c6045c01e80631cba043478580391d720b6c57f87b92056170c0ef82571e1100e6000803d01ca39740868f0b0562017400580070082190c000806300720434085838b0cee170c36f8f091e0e095c09d410d831a018c08b8001007a043475c80e500ba002c0318bb9026f170c0cf410d9e023be420580e500ba002c782806322fa1264079c00700821d8a02ec0630b8e34a401e8f011dda397402e8eb905b62a4c8878bb280bb018c0728d2901e63c1472e8eed007a00e45d18f0b00ba0b4c57f9089176501768be84ab1746125c02e913510fe0a1c19482130cee0ef419385832312043202ec05d22f903ce72e8eed01e63ae477c803d1e0a058c0b540f39df20004782806322fa1264780840d0ce20f9c3f185c1036e18147284063807a0a5407280391e023c147868063026e03cc10091b1226a05fc75c82df09aa05c20bfcba305960b9418c810a82e306ec5d18f0a826f000477c80e500c6002c01c8f011e0a001c0208493081612648b740f380020394031800b000e010401e8f0d1dda036616e87130e3e2c6481587bd179641fa031cf0d00c6000407280131e0234a401e80391e0a31a46368ba3000e3c2c20780410cf6397415883c3000642d44cb8b190ae62114433906f09920b5416c8c8b0ba22cd431e829b03f61184251914e80c700046948ef91e0a039401c849309320cd43f280030082001c00781a4807b039401c8f051de60364005803d225e09dc2e382d305ea3bb4031815d057a03041039151046a09042e18d9d026e3c22031ce5d1de600f4782803904ee0bd4072912f01b2002c0328f0b0926125c2aa8f011df21eac26083b7209201a43ef8c570b8641140608f0923ca1f64709403d81ca3c1477980d90016019478580391e1a018c776803d0b8a07ca01ecf0d1e0200f475c84d51e0a00e4249849923be3be2031cf01007a3ae426a8ef305c208f201ec0d91de6039401e8eed00b7068c17b86fd049e0a9a01ec0e51e0a3bcc06c800b00ca3c2c33d80390926126401e81f302ba0aa415e82b9166a217c432902b105e1cfc02d81eb040e077406082d32176043a02dc0e501b2002c7828ef302ba00e424984970aaa1c9403184050832047c2d485d10b021614312848f00b6188a031c0e501b21c9411a800b000e01048238b8d085201bc05b80631b3900f6782803901ca3bcc06c800b00ca124c24b855509323c0477c817f098201a407a81eb0079036678280391de63c0469480d909ee09dc2e38eb905a63bb45d9879d0e6e2a4c72e40d99a5200e47828ef3092e124c0728f011e1a0ecc20780f31e1619ec06c8eed034617140f98e5d158a108421c89d302263ae206ccf011a52103c06c8ad081e70b0460e82a5083e145a075c0010fba279a072c00101ca03cc78280eb1dd600e4780849309323974156811d1df22e8c0068f0b000e0104783906b0ad9056e088810a823b185408bc5c71dd903967808d29081e3bac0fc80f31e0a03ac32a803918d231b424984991cba0ab451680e50e0a224c3c587910f1e044c08b8ef9208a1cd43aa883d17461e2401280ed1e1615cc231869b0aa61902079c0eb1dd600e47828ef30b8e3bb40798f0b04ee0b4c0f790970f2a41e413240f39e0a03ac77980390926171c776849901e63baa075ceeb1e023c340ad80eb1df20634785811d1d720b7c26a87d0823b00047758f0d02b603ac77c818d1e1605c408e867b001a0abc14a80391e0a001c02082cd16320b4c14f810f0d0e2d2432e8b4d0b8a15d208eceeb02b63c340758ef9031a3c2c1578f011a5207e42cc840f0239063601c8ba31e0903ae786815b1dd63c0420580391e023c1472e82ad04da3ae4249849907ce1f943ab87bf01d6461414c415b82e23c3477580391e023c142498499031a3c2c0d88d2902b63be400680071cba010415a8b3520d621920adcf0d031a056a0d8c18d1e163c1401c84930932397415a861d0b31063678280391de6124c24c8f0117463be40c682f71d7213548ef418d9e0a00e45d18ef91de6124c24c8f0105460a9c15482bb0b8a102c0c68f0907ce07ac3ef81e9208a24e48f281431c2505c67868eeb1dda05ec7758f0d1dda00e47828493093205c40d88f0a807b00f4827874482ff00e478282d305c21b2c75c41719e0a00e47798493093203ce7808ba31df207bc20584b907cd036601c8f0505a60b8416e8eb91de6124c151805d958e042a01cc0390b8e03cc06c8f0504d6000406c817100720174005870d00ca17141548ef30c2e3c2202ecf011e1a05c42618d2915a61f9c3f6906320de21bc02e86630cf22b5c19a405d9a523c340b880391e023bcc02e82f71d7212a472e40d98072171c06c80f39e16000426181711e1a29f443585f71e0d036606c8ef91dd6130c7808f05096611ac06d90b31a51036e3808ad50e09036606c8ef301e63baa06cc03909863bac06c8d291e02102c782805d05ee2d04334817f0fce126424a857f09ea144c78380db11ba36740f58bfa81b303647804205800244da0bfc4c3080a01a433484f50932474a0b8c00100720b4c0bf81710016080488181e9046a) (ReplayFast.packedGroup 6 0x109a2b4c17109c1159e3778a790abb1ad42ac86dc8ab70c5c2f083d08aaf013428c455385c638fa2a8ce3f0cda08622a7c49f1cf914660b8879d0a311536336801c879707bc71f866d0795151e0e187a1147514660f785188a870b54720453199260a92296c1ef187914660ee8395a1b60e5228ac5e1012502e605c840f03ea475c13345138bba040a285c5dd037513f62238b9d09f9141620785d487df08ec1f7412983f604a4081436b84ae08bc5a5836a89ff05e488a44fd8bc213863ce87a90dd1137e2f082d883b7110412881da86c30b741b044cd84ae133226bc7ef1016135a1c7c447071d135e6958b5b186113362f0830a89931e7466644c784ae178406e44c18bba0072167c237059d0f962ec83e4897317741e544a98bba0862251c27d062d03c602680f0871b178412b838c892307bc04a448f87b60772241c5e108ff013400e447ba1b6070a1ffc3ff054d11ce1968471a13a2da2233c2510dfa220c85543b585520b4c1da4463801a0d9a230c25b0b71117e0b887a888bb10444e8445b846e09b222ac4d506ed112e24c832a889341ac1474443a13a0892214c40d07a9105e020801c882b440416844138f26040a208d04503bd0ffe169807e87e708e41f7c10307db430c51d43eb82e2292a1efce1507be34b200cc113003226c21efc98f1b410f76831821287b705c43ce43cb842641e48a64219847209b2000c00104310cae000832a858b000416243c980021b8a049c00101250ee600091468767000438d43ab800221da1d4c0010c310e8e0008630812b000404a43958002416a1c8c0010d410e3e0008394871b00045a9438b800227ba1c4c0010b690e0e00086b6830b00040c24377800228f21bac0010a990c560008314838f00040e3436b8002429a1b1c00117c10c2e000830a86c3000458c43418002410a078c00101e10cd60009026866300048b6432980022932192c00122a90c7e0008bd08637000482643178002203a0b0c00102c10c4e0008b60861f00045d3430980022f3a0bec00102f90b960008bc485c700043e242e1800220d216cc001144901b6000806c85ab000451942cf80022a32166c00115490ade00090568557000453f429980022882147c00113890a1e00089a8850b00042f7427d8002464213cc0010a8509d6000869c84e700044554271800209e2136c001158509ae000871284cf00043874265800241a211ec0012169040e0008102844b000483e421380022d520fdc001207507ce00085c083bf000459740038002000a0ddc0010f0d06c600089dc834b0004839419f800241c20c6c0012129060625982b717460fc42bf912c82ff07d403f417b89662e8c1c280d704e505c6000871e82d7000483b415b8e8e0d541de82d080bb07bc03f402780ba009a09dc40f030d00e684e8d2a804f009c2e3803880c7133c3b2403980023c347808039099e018c390876500220692031c0631df104de8718284826b00040818b5510b21e4c4138499143e070208dc0011445045e2678ad280c700e4780806310b5009e09b8001022e009c77685c319ba3c22013c001004e046c00981eb226a4544154823502b63c3c09d8f0b20fa20f409a8f0682b70004013811b03d644d41548039022e3c0472e868f0b863c2409d8f0b09420cbc83e85c10b3a039c2b5883d0fde13f42e786410f12151c2218aa2827700040138117023607ac8a885c31e1208d489a82a91dda00e478080130caa18d445e8ef31e0e189c4d488ab0b1e44dc423842920de075c16b85f516660a6c09d854f06c504d600081350d8210a4659411b8002046c7798eed1dd607bc72e82ad146228b43c883b10e3d046e000803902b63ae47808137023610144f0411b826e056c75c8039004e046c78084d1001a14b41fb4137826e045a0adc001022e3bb477581ef004e046c00680070502010437f411b8236056c75c4163800208920adcd291dda00e472e8f0109a2099a08dc00102363bcc7758e5d055a34a477681ed1462416c11390ca82373bac6948eed03da045c14082a91e02166420791870f15045e01381171e1a3c0401c84cf001a001c020899716b605a208bc0391e1a3bb40138c6918da34a408b815b1e16058c77982dd024a07d408d867b0f3a1e543cd807f080a104c20a880b104e20a4837886f03b220c4819907f14fa198424c85fd07121334244863b0a8e2cf209cc013202604e20b1c15b1e16009c00980070082058c89a887f050e084c18d82a282c7000401c82a91cba128400187b482b7009c7768d290072056c77981250f3a1fbc78081398026206c09c8c3082b7009c08ec01300c9045e7768d291e1a00e477581ed1cba045c78580391e02133c2078b2d01b5045e25082b521d619d4513878f0cb61cba079c4d305c23174048c75b1991009e7768ef9004e024408b8e5d1e0200e424f800b081603ca08bcef91dd63c0401c81171de63974156849f0239045e01c8e5d022e0bec4a48eb8822f00e472e849f05460aa430a40919dda009c04881171de6002c00380411e1a036600080d8822f3bac7868eed012205ec77940919e1a3be401c80911e161914780410da272210c6454091804e024477580e580160192048c0e51df2024477640e58072018c77c409183de03940ee807f20f61e743f1809081cb0b4c15182a90c2a3c02013c0391df2))) (q (q (ReplayFast.packedGroup 6 0x12c1e1445f88be1eba230d06b04761ea451d43d187a2214422384608dd3111c67746dd808e41aa306c4470c191b2e12881eb215500fe86b803e8d1312ac28f45d58816127c19b44d78ce639a220bc045047900fe799803f1e4e105c7a084d71e56102c0c384fe89af3d0426b84ff8b863d2226bc1f31e3a1754697800d09ad105e20b825b1e55105e78e84ff1e92398c27b8ebf03e61cdc5498d2f082e42ca27fcf1d03e6040c2ea8d2f07a2385c4c785871b4e0ca401342ed85da1b2a12dc40b045f1c8456640a98e3240b44c3403f9e3a00fc7998f271e8a03c412d8f2b0152385c5668621045e130c3748ebe84b7096c69787170b0e385a12dc40f0d12096c3ce8e170fde30c459d88d51e92130c0b68ebe89fb011c8b2420d85020bec0ca910104191386205838f893e21620dbccf9228902a612b8447009613f41e884e10986133c26887f10152479404d8f3109fe3aea0b6c2fb106d00fe78e816d1e823ccc7938f450252385c01f8f2b036e34bc4c786dd1b4d06de12b81b70d1212643ce84930fde1be201fc053216634bc0fa840f04ae1a2401f879d08821cdc73191a522221c6c75f416d9e3a3ccc7938f451e8205b470b838f1e8505b6799816d1e561c8e20580f78c6e03da0b6c0271e8a1c8c697816d0e4f431c6d347239e8a42cc020836a82db01140b64721998a21622eac35f03bd096e223825b007d05b60fa840f07fa0f0c0b688450c061752133c40f132d03de133899720c603da38fcae50aea1ae238dc0b722891c4e626801c86130c2476e46ef8126361232ac65505ba0764377470f846e08c2377c0190dde4062139c42f04e51c3600c8c488e132a847a24701893e398a37fc5dd1ff9197e156865e8deb07bc09a46ef80ea3aaa376c0751a6515960ca85648dd30b4c41b46e79e923c9c0928d2e8dcb00f467e46d19d7e1b44762447f804e312423f46e3800e01042c946dd808e0daa36bc3d300391b4601e8d208d970aec15146c98dc21c9a363c5e307911b0e0fd810320821e4c5608a3a8d7f058486d83348d6f0cb435ad1490205052611d81488d5332c4352c63700391a862f18faa8d3b17747d146938bc64062346c2070e491a2e0238d928d0f011c6f042859f4636d41f28f2684eb1a1c13a82851fa11a1e1428fd28d0b0de41654683894a06a22c8c4a50b2103c6078802686c70b7c1b1827d202e21cc53e42c59bc60b14755467f992a476c37a467d8bc6007233bc0931b6919d63998ea88ce3128c7d2466f825e046a32fc29b20de08921b1c33b00960d8a32dc5e30235190e19d81008c3b3afc00c8ec48bcf0a9c8cd815082b7056c15145cf85ba076203fc1eb00fd16f60b8856f8f3a1ea42b7429186c2333415482908b5305f459c80948b27312400e4585985a07ca2c1c2e905e20ed4060837b02610d5e24c83568a3312941954109801e0192068c00d021102e614a80d08087010c05c44b1851a1ec206bc4b301ad0f2e15a8722803f1bb400f43b5a1c61a4a00cc1b900310b3602582cc86eb01341ba421b8d5208f20edcbb105a1037e1a484e481a30ab42de408d8a6612c200cc0df01a2023400c81ef0796076c0f7804d053244c40b682cf0fe2086c2d485e681bf00641da8e5881a3006474b408d80321612042c0d1015900661da83cb0a3200640f78075145a1e2c2c98583011a40ac8228a370752442c169804d04a2009c04280df1955160e8158ee50b86160a2c9c793062d161628c8ea0876b058c00c408d8c3a3ffa00cc3b507960b3c2e782cf0cbe0ed432d808d079607541f081ef081636d44c7820f084234f407780191cf9155e0348424811b155c765865f0cb60f2c0f781db0cb6197c2ab82cf0796161402681ef07960234863898f0b26190c69c408d809a099c83c808d037d16160268db5131e16b42c2466786be34f22d4c1ef081616a45f841db804e14e465590370986076a330c5390ac240da2abc65f09ba155c013465f876a14647d0465d9b66263c69d465b876a3e5a329cea90b863a92323c2ad07d5146611381ef0c6221740b681712179089e0f782218002088411390de859f011c16743b58a3201341da40cb8012032c4654643a30e09aa1dac027111e0ed488d463f931e370231bc04d004d18c60f784b91fc118b625c8fc0879307bc1e445ff8bfe34f2312c12f003918762e190028a1708e42854617a18e15820edc053032a44244a7856100e202b40ed80ae8ac3253c2b081768773185c1dc4383808e0e0a30cc22f1ab9185e0f68001044e08844ed46078552223a302c60122ca05c415b821f1495180636886668bff263c6da45fd869e223c029819523d20de488b45f789823e8a2fac49309862b4a1dcc3b90039146e359851b0d7517ce22f89f68be312a47e045ef8952401a2f6c4a91fc10ee61dc821b0d31140e15785028bd7133c2688ed48bcf3a248638d848bb3177475145cf9f22431c6da45cd8b8635822e5cd570b86354a248c47304490f2e24883ca899305c426443db80960f6c81445c1896640da2dfc88b1a190fa63f1880b07d20f9c24384890ad6151427d85bb88ca269226ec53909ba0d3c37686ba837738fc3368239037516e609781028b6b359c2e18d6a8b6319ec38045ad881a000c4cb87e5098632dc37245a9998a2d022d3c7ef1675161628c8d3c8b0727d4770456d846e) (ReplayFast.packedGroup 6 0x431c04e87d3042607cc16f852120f21fbc041811306ea356a041c32d052e1a7c041412387b2006c0978179096a0b4c16f87d30b36048a0bcc1790cea07e46b04179899e12440cf4153865a014c0a9871f223102763e9819f044a148419686a30d3e44640bc809c896b402c1ac8ea8895b133c42b445b8676044a214c5c71f8d100e2e280fe87db08e41f68512822708e428990c3045a094408943599852144a19fc33b0bc6037a185c04d0be509c62f18356829f002479a411384262e7c0cf407b8b0201ea06fc04706b1021686386768107166469040238b32356a00dc5c700463f7c2e28023010a006c0138ceb067e3f8c1388fe68037021400d80231e66020c74b8cf11fc63f9c76c84d3153e127c7d990c70d7e373a042c0231fd1006e0118e970036008c6788f3302263e5a00dc02319e23ccc7fa8e9f1ff63e7c1568103040a0cd43df82df1bae0a6c76d898f003614f203cc63710b9008e2e286a90b8a32c403c80850046171c06f41138676197a06fc05321663b74047cfbf0e3a400a011c08500f232c41ec8ea11ab23b7401185c72005008e0118dd9218e10a47df40238226014c02383310616008c419408580f20f642e380831ffe40147508fa1055a0cec04740798b8e32c41ec805300f2021485980df003a011c310863e810b32c40a7809d09a2021431083d505df103c6a0414f9962431c09184d1029e011c67e81e7881e14020a7c18b0e6a112475289891ab9048e77085151b25037e72c8ee50baa3b3a042cacd1f8d01e603c808380a61d1417b8123221101e60ca8053003601e4884812305de079c0a780ad0106037a03cc25f0109006e0ca803b00f205dc863801a813b3b9472c8d211d9e133c04e43d98b8a00221e8c2ad06690ebe1ba8d4309c234721bac4cf16750dce023870e86b308dc35a4357808e116a18dc40b109105e60bc80fc86271d7462e42eb83f212e214fc2030181091625a83f0845f103c42440b9840a067c19d80b882170d64562810a83c345fc1d7414f82aa0f640a74079810614ec2d18078807716842d584ef007506de2fd80fe835b0c4c75e4147836e16ba07fc0091e6503c61de80f081f3263c275856522f902ae28880aa81e30f3417584e481bf00a4292409d881a127c59540838afe14ec2d584ee801300247a24071881a08ba036c4ad0d01006e88480710029002600484f100363afc0418e17088e09640368027013a3c9c2ad84dd1e3a3d2c2e38f4909aa06b204ec44701fd020e0418d2f131e369c023906b16e9020e20685e10e42027202fc495236a125a00dc00900be385c02580831e4e006c7a584dd21aa0dcc0f0401b89ee3d242f0801b07a20cb45568f1c8107017c70b8259088e1784004837501f1017e07884f10bc200244c78da7008e017c79380df03c2002427b8f49131e369c17b86fd054e0a7c3a38203055209140a38f4b0cfe0d54370816f072e108c89986cd0d62020a0a3c1371e8e146473140df89ee3d244c78da7008e065402986611e96037c78e825701ee1484294832d23d20a941bc814c81ef158424a40df832a0bdc88686fd054e1d1c10180df05a1017e00480f1131e369c27880f7004e0ce402385e1081607ec366831b10b21dac02f849919a2051a07bc00901e2263c2f086611e9603dc78e825706ad03de19d84f10bc200242e38f49081603da1b9c2f7014e0a9c261875a81ef09c466a885881e313c4697840d01e21be470b40f189e2002407b8f1d06e63c9c07884f71e9234bc2f084dd032a3d2c3708e6301d63d1c20184c306b50dce12b8d2f081a17841ba802706ae19a47a5435786ea009c19d90b921160b4c7a484eb106d03de2788d2f081a00241ab874501ed0d5e2788d2f081a00247938357009e171c0038f4906e61c44334ccab206e130c24c866886e73c9c2f08f4b06761b8438880710a421aac4408889208a1efc56986eb053901c60ca804f0d3e253c1b9807106a60e5c056435786ae1c46409802686af34bc2e38f4906ae19847a54357881a178419d850110b209c42618356842f029c886810709c604aa00dc447042d00267a2801b0042011c0258da70c6e385c004910889cb13941514123832a048a384c4470fd11c062618b2a8247041c087812300521c44277459b8ece14842d0817689e31c9c795401b9e8a006c3938f2b1e8234bc0138637081a459c4cb87a9099e3d242e38f1d0e120dac793401b8e4e3cac7a08d2f081a1be470b801b1d7e1c0443e401b8e4e3cac697840d1e82006c697840d0ed1006e0ca84c3099e166c41b8f491e3a0b4c17e825709e2110400d476988021fb484e8701090d166e26184cf0b363d22011c7350eb209440114767832a310c41b46eb85a61baa3b2c47d03224512393c7271e8917e627385f8813f118c37e82f70e8e027a3adc32d02791d5627584968e9705e426180a68e8b0bdc0ca8837221a339a393c72700411d0e26889568e4f012c02387271c2d07861b58f1c81ff2d0c07cc0270096190c07f87e8804711040f080b102f202dc07c83fb00451cfe3d680268e6f44243524733808e05c2398c0471b4d1cbe0498da687df17741f74729808e2a1a38dc3ab0d8230521f7c04707dd1c66619810282b7056c15346c989aa1b22201c71905a6199443888730fde42fc37b84028e3306541518837020e0aec67246f9888e)) (q (ReplayFast.packedGroup 6 0x111c12c84752015078e658871682bf054c013815f011e012c2f7415f888e09640f1877282a7023c02585ec82031254080851a805b023c86a802c8203157c37e8649112100b604f82f7042d008e01680231c7903f662691648047008c016804b164d00b60168153020200b407e80230c26254436740fd805a023c07e8e09155a2a6c2e2832d004e3904026837481fb00b407e81538b8e391207ec10109a2023c011868f005a0b342fd854d0c6e446c169866d030e1b3c0ef81530812101c24d875902be03f2166cc1718361b1472081870d9e0e1c28484830812101c24d844513490406718802d8b8e00b4080808f00460ec477282cd14010ec613e87f11511040601685c71fcd00b601684cf0046012c0d5402d8b8a008c047802d009612a408043758bc20c5c1a0879308cd040613e880d19b2128c24f8eb0804704047df81011c4e171c011810106e90ebe32d8fc886eb1714047804b06ea1c247e14375899e17ac1668fd4827717846ae41018b8a040409d42cd8bc209642238aad065a152c3a5813c82770b3471e41018b8a04042e2813a85b308e42a3413b8b8e008c09d8e4518c61c5a142ccb115361df209dc66f025e04ec68640239c62008c0258592804717140118284805b3b6455a802c859b3ffc1668ffc8047023c09782d9004e2a44011408f86ea023c70b4375811e053a164c7e50fe20b221abc6731e910cce2f08ddc858b178c2ee8df0850b284c08d421f8cb200720ddc6ff0039023e0dd808f1c4506ee047804b0bed04563099130820342cc0208624811f0454080808f0b8a222c7208d7907a237fa08ac1010aa6009a080c5c50cdd023e0478e23011e1714338408f811e37fc15681ba811f087c0808285022a012c162808f00960d5c199408f809641ac3c8827d0fca0b1481b84992346023a162c4b30e9a0e1481b8521058a0d662f1833b04350d5e00e85db1ab616b47e043339f9216b46b1431b865a0a5e11a86b48203040408a428780961122080c101009641ac2e2828f1ffd0406080804b09820a1a10fc21f1c860abc0dd421f8096045483587bd052e0abc10f9074856f37842e18ddc852f012c260900883870abc15b81c30762104a0f0c5e303c10a1614282971c1a012c00185131de90a5e1428e23050a045469e8fa3143a1e4456d4285850a009a146c2af0a150a16142863704ca410454c8e3e850f17148034285822a009c50e833909be1ef414d82ad0b8a3a9210fc2b7043e0072080c04b04d61d0413e88510fe2111c2f0825902021ba43a7860f0666026a101c5e30e31078619d83f2822b04547cb41c182e227cc0f941159e660454718402d809600b47f1411580963f8411c8115056d05e66e78b570125053e86b811a826f0ac44b941238b8e020a089c2370472365a06bc637226103261ac8d8c813b002479c4085832a0532041c5c5013a020c07f80c91f463e941439079010a3e8a064c5b9003618d43c987bf0bd2402c5c58edf0156009c3d68ea2815732ac81b8539032a198427484e30c2e1f0a04ec5c5010603fc04e8cb11f46040c3c980858472021204eccb102061efc04e900d067641d204eccb106b2116c7554083810640247d38f4706b23a9a041c403013a020c7d1801b1f2e02ac7c885dd00e2171469e8fa5131e0a12055c01b0966431c81b8db5004e0114260409d8b8a04bc04180ab013a006c03881fb2082032401382e3067227dc6ad8373131e109a064d0370932216a055c5c5025e02ac7f181131f6502ae0f981030f26023c00d84b3206e05e2047c76d1f81020e2e2801b01fe023c6588083093202ac42d8f968157216c0554083892a124c04185591761020e041849281573fa422d8fe0811f03fc00d8cb1011e3f047e4845b1f21023e25984930966035c041c0ab019101e61ee91b6804704bc09183571bb5006e2e2801b01063f7a00dc08300f2171c0a78137025e023c097801b03e6008c2c381798c6e41aa011c1790f2604bc091802302f21e4c14c89a6826f020c76e812f0106053c03c8137003505e618b85132035020e2e2808282a7199443581de8107006c0418079080625ec0918fe0821718dc31240838b8a020a065c5dd2015020e03c84030036032c09780830b8e042a041c1f3099e020c112886f22360d3c16986650dbe14c209bc1030f262ab454d86fd065a18dc15483410d960702065c0790b8e006c201812f0196042e091900a8197006c085813702460f340f981030fde1e4c0bc80cb111e054a065c2a90382070c1d781eb046e032c6ed41798f26008c0a9c299004d008e44785870552008a091c5130f2608e436181c30c0e18da085c5c7003604dc12f83cd155a2a6c17b86fd21560cb431b820303c20aa40f5828d07da05e40918441016202cc002819b0216054c325417988220eba0a9d0c707f20fdc23c84768247133c38a81c080f3171403c8fa100f2053c7fe83591d4101e62e28078810718dc8b34079810601e400d4085a20e39f203cc12f00f204bc0f9812d1952329434780851f22153c1f44113a18e373c1e88e968107020c799809d9fc20d6474b40838b8a171c09786a507b2020c4c7812f0036161c04e9011201637841f28fc6813b133c3e9822502061484861809d200e376c19a8373052e11ca04ec1530225020e09783d90246431c04190112016358418d8fc68107) (ReplayFast.packedGroup 6 0x21fc14e823505ae08ac1298653062a056482a81b100c211a4063872b0ae21e0c0c94139808600cc237809502c604e409d815f0a7209fc2f08c0d0eaa032a0afc033025e170c10b413b92f6170c2c3815e827300cc04a846f04fe104a04ac4730065012604a8c53038100ce01980490cb100ce0198049010b0f7489840338092195c02481390086002c019830f1ded00ce00585a91c4a058c7668085046a04ec8f48033069a0aa40e891b9036504ee029834702750216029800b23761c940e98207032e47a41bc8084806736fc02381631d9a16a45e9872d1c4a0cb40194049808605e40d581af001607c4233804883e3058c0f88c8d05a6095423b86370296364c205849f0e0220da0f8cdd91b0a102c1f641c186720faa0d7c0430016119c00e41ab82f2010c538812f14e2011c11e906f001605c43ce8c4b0b86032a0afcfe707b638c209dc37d010904e609c8043001604ec0af80030a2637c20afc04b009a35ec8848da08277010c005846702bd04e609c80430276011c00581ab047a05c4837879d0ade312c7eb85c31fb906ae023800b02bd04ee021800b008e058c242831306220a1411e826502e21f94422851320de1cf43ce8c4b0816165c0d583c307ce10ac21684f90ae6136c40c880310aa113404a81eb03e21c9431482350ba206bc381869a8273010c0058139027637341ee815e827704e40218dcf0276378c2f1825502fb13846c2413b8016057c1fe8deb1b1a1f944f141398272011c021800b02be3f2209cc139008e010c005813b06221f940af840b07ce127c755415f8bc60f4209dc67d1fd104e602387128087010c69e8043058a04e46a08cfd008e004c1b38d191abe0ac40b8836102f904e602182c51a8233f4023813b0026057c09c817102fb15bc2e68d5c82bf004c0af8d2705ca0c7c2e5415f802604b40be815f1aa105f669391091a1504ee0238013066205c4815856f052216d2021c043155209ac0be85c30381010e021814b058a111400981710f3a15bc148813b03ea391209dc0130b86390409d8fe280870b140218445002611d423b81710f3a15bc148865288ef011c6c24475802611d431b81710f3a1ef42b782910e7e403c2e1901488eb004c884445b809a011c6cd41db89d60d6a021c04301b31a7433b404388b6004c1b3801308de05c406c856f056e004c0b8856f0982004c02181db0b86032c3058f1683b704bc3058f128087004c80385c31fe2010c88481da88e70074237c01308cf052c884863688b70b14222c3dd043d109e31c83dd0039104e65885c30d251046023841122620ff42ee87e51a3a0edc6b644119a2e35543418d50881329b46ec42c588120b146a64409858a10246d980470006144c7cc4409858a373c162804702e21e74049897b0b8604947f344038bc63aaa189ccf101250b161628cfd0806102c20442c5858a100c2088db5081a16b431b814b1b0a32ac33084c30626364a208c403081a1026023831109b10b161628cfd18aa29c2203c3ab094a44a2162c403080e0b140384407808e29c42f186a11962058c2e18ee70d260c7c1ed82dd04d6009c1f9861286270b6c1894403880609ec2018a7119f9100e20186ff080d100e20185dd081a176424f83e70fca0c446ed440794e237620a3c14708fa4512201c40d071e13f46c243f3a08a40ac37b89d087d701341f543ed893e1d8a1f4c75321190f960e791ad14b200da1eec0471b810f660a5801c81c30b6c07043d1847a099419d8a56876338c44c78d4c859b1bcc1664393a21238c21c3c5a91c790dd612081ce83eb40a404a81f51ac10cce18f900a864317741874311808e0ff2166c55d0d790a1602385bc83c7078c711427f84d640ac148407d809e10d403e4255808e3762122c0471bbd085e37f81390195078e34e85a883b7393c09c8e48827716a409d8332836f052c71f8e41029235e209dc0430275063e8848026827b0cec09e417d9f2e199c7d4415f84aa17740be8b3901b9054e0098320829f16cc3b2414b8096314209ec5dd0e51048e00d8f1e822b048c01140838106008a00dc01b0045025e188809681df053c70b409f852a00fa04dc34f0a61023e0db8f528093000c164402d870213542d340238046385c0a780238b8e023c0118049005a026c26e8e271c62184c723807104e234344458d78805b1714016409b813e04f40248637022900b60478049013600b47048e410dfa2a4415483351af100b604d8049004600b4704409b809203bc011809f027a052c04d86c51c7e39047238e430472189c38d414b8d8a035a09ec0491c61027e04780230092137431b8550813702343a68385174614dc04cc4f500d316cc034843d048901262e28153011e008c0af8049025a026c08084c3050a026437e82a90e0a14046ae840b013e3f0a04dc023011e012426e815f02a6171c04d8ee0817b3b8c2598ece81373b942838ee681330964223804b0af604f43b9832d0fd60a94868904107ae0aa404c809b0af2183c237827f0afa0e4c0c782370f061c1405e410185ee0a9c24b814b014d01262e38153004e040465880488203054c013808f004643540af82171dc20bdc37e8aad014e443408384e30e8e078c080848d0d5e076a080c101014d085e2f0804883c7027c095415f8b8e054c047802302be13740f1415f82a6009c0af84d52022)))) (q (q (q (ReplayFast.packedGroup 6 0xaf40ea85c301361bcc07380c1060e1a342fe8235163a38f2037c06f00fe033409785c301d32d5c31b813f04d50336352806f814a446c169806f001e0ae40ea80e9025e026c2e186f304820c1c0e780cd03d619b4025848e81d3029488d82d302fe01fe03f827b0d4901fe052911b05a6186413d806f014a446c169800f0572026c379824100fe073a037c06f01d218dc13586a5025e170c0b3cb57027f0d7c06540e984f61a94037c0a500de03a415c82bd22360b4c09f812f02fd04fe88d82d3069e07542b3809b0de60c1c2fe814b10ba22645ab80cb101a21cc25640e984f6024c67e40d1804e0b947ff406f827e0124052911b05a601bc6ac90011d421294829406f80923efc54880490552029403780e9004e40047fe8ea101a23762074c6ff22360b4c0bf8d691a9e33fc0748d1a80df01bc09fc637009206ea037c06f00923ffc12a836a80df02941a7911b00920ae415e81d50ace026c37983070bfa3efc02486ff00dd044616082a5183a145c01786db0b560da207ec5db00c503ae33d8ff881d3129407581a91ac9039602680471b3d029605280e5080603a489581eb183a0b4c032800f08ee123a074c065001e11dc160831b054903960528109027e029407480e5093e019460e82d3022244ac0f580fd210a0cc2088c0a505820a9419682350222011c62486b48223029409f80e9183a0b4c03280fd8016414c67e40e58092095407e912b03d6039207ec04905820a941968c4d052d03a607481091b8103a616082a5065a0fbc7e040bd90da009a052c0bd02fa029474b8ea7080607cc3f18a4e814b02f407e817d138e01240b68cf11fca32fc6618fe900ae2a2c8548407044a040c42c84c30ad613ec295852319d61d4c41e827d080a119471888250b3e1fec3bd843313fa0acc0b380e90222084429280a51a9905b60be80bd138e31240c1801d0d9e16740258637202a130c2688e4302da3b8a0c1c18319c6337c8b28a8b215221644c6804d099613142a285ba8307178c42d417d809204fc05e86391f663a247e284a1065e040c367859d228609f47e384c309a2389c0b68ece81fb02f407e89c702fa378c0d4900c82fb178c00e804702fa373a07ec13f084d02f602480bd001e03f40258637221238f207ec13f0306012407e418380923efa0bcc2b9237104fe00986e28273095400e411f9abe1d0c69040e580923764198902b1806077205ec04904aa1c4a037c013070d018643f80bb2269012603080e502f201241a790370a7232ac36a91bf035d01260248cf100dd02560238dce80df01840f987331b9d012662480490306004c03280e5221204e2024c0e50306004c18e8457027e01242e18cb100dd01260bc801302ba0ae402480c1063a12bc8f184190bf2047a037c0e500260574030831d00ca0f8422b82a9093206ac169806f048a357c05e83891d4d01be0c9804700de02540bf8d5a835f014c2f341ab88ae12641538277065a130c0d58245035e099c2308d6c835f36246cc83251a0506ae53881939bb602546f141839892096c030844482f30af41a140e5804e039431b8013063a12640ae82a900c200742ee815f9bb63a8c1f4841681cb009c0bc80e502be3f940af81791d2e3ecc0c9800b0305064e0308dce82bf057c0c983290cb20e020c9c0611b81060e20b875316460aa40ae4045808a105c4cb87530986060a0bcc02702f2064c6a6804d02e21e747f28c1d05a62eca0c9c1791f66064c74b804d0b21064e7d9863500c2104467d417982be01346a08179032611247474193809a09ac1af85c31d2505e66a0804d00c20a641b58171047a1fc4422879d0ea605e40c184c31675060e0ac8493092e126429080ed10c60c520bccdc7178e170c6e5413b82e21e7460e82c105a60a940ee832d03d61fdc35a40d1894a26ba030c06111160342024c2f500910346030847f18ae034409d800f02b904ee15c80e681a3034423f4061827613740308637001e01940bc818316ae431474b85691a1638dc8ad8e3882f318dc2e1817903071c8c030c63700c2087a068c00f00ca03420bcc36b1fc5057e14c82c88277003c3b0847e81533f1c7e186c91f9101f6200840b16763502030c061001e057415c82bd063a12ac03286d909ba42c4054807d034e1aec1a580c104820852054c061001e019405480d186960a9c1d085308153018400784dd00ca057415e86d905720aa418e84ab093210dc060824122a207ac3198283096210d40d3851f0f3e06d42c486bb1276188c196812f0152390c09784c70656394a030c00f02ba0af415c806101ce263c18e80d100ca312409cc1390b52390a09ccc4902ba0aa418e8499042616a4414864102721b041958e4e82730cac72a40619892003c0ae82b9057a0184120915103d61d841aa83fe80df3aac77383891ac501860ea80611892003c18e84ab02ba0efc85d8c2522a208d43b0863700de0bcc153810f065a130c27482310f3e1e8c21a8ad880df1d8431b8235063a12ac03783f5080a10942d29049092e017c26182f508020a9c57187ea81a30bd413b84e701a210d410540e78182090434640c78ebe039a04ac6c103060eaa030cc49001e16a400e83930c6d01261a482a6808729644654033812a058c2f080330086002c00b846f0272009c19c804903820c7c11e826505520adc837873d2082) (ReplayFast.packedGroup 6 0x127406680d189ae3982066c49d0b8607bc0668e9d0c2a03d4067c2a9055e0b4c1518e82819b07bc00c85b7021a102c6c18e9f04e239ea065c09f0b86032c72f8d811d263a4400c81ef1d2a16dc1388e788197027c0658f2f059e3722065c09f0b86032c6e18f2d1f96006403a8fcd04e23e4a065c5c30b8a032c7988595007d032e2e180a9856a006425081ef07c643ac2ef8fdd0f1e41e441e83a70d2e190204fc5c30b8a31647b7809f1e323da47b58e6b1eca0ad48b483a4813f17142e18f6f015217142e18f6f18b2027c7c585d51f09027e2e185c5013e3e1c091867b056a22541db409f8b861714065809f1e41032e15a85c30b8a102c1ae861f046e36c2054ce751ce2191473b40a198f62c8c777409f949e428c1d2408f8ce639da035c53500d5021673785491ec500f6019808e800300040218f96800300040428043013e00f409483b0813f02548b24099872a123a049c04b1c61010e000807b0086021403d8093077217fa048c1ed081a2e0c5f8878b093241142fa408983da10348c3408580663c9c03dc07b00b3084c83c805880f700cc0ea809e8003046c000803b1c4501660f784b700b900ee000803b023638c201dc0012262012c0a58637006603bc01e85be806300cc7a04001800200c47c88f9702060ff402090b302cd00c60198f27000300040188fb3010a263c6a081ed0c5900c606c8001812200040a790c7003200c42c380d719d63a5c00c8dcf004e01647f440318dde04e400c801d0d0e18dc0238cfd006207b40798d928063065401d817700f614ea000c0910132053c863801905da00cc000828105f6022405482a9057e0cb41cd83550c6e0b1c211839922e2043c09584c309da003401880b308820e7420280a105b23f82018c00d01a600c41804001800202542f640018002161c06b4001819603340238cfd03da0002066c0cd022609b2066c4d1031612a48228b3b0231032e12a803301c609b2054c5870419026604890c70d4a00cc2c38099028a00cc0548943012a09b2054c0cd00660754122847704aa047c4e486d081330a04044819506de1052048c13b019602447c88ba309861d3404c80d1003206042028f971552265a048c0cb0276052406c817d131e057c0be80d9012218dc4c780e6812305f406c80190122033c0548ece819f02344c7804f01e206541ad84c309d2138c09580c50f32033c169914502ea02b2048c17d131e036407b8fc71a823a2476781ed012203ea0bec16d01b101b6046805300d905b61ee85f081ef263c027808d032a0d6c27484e3018a033c228406d81ee065429b806d018a034c2284149829200645d183850afe12cc04c853f030213cc2ac80f10e16192a0a4c0330e9a2e8c26180ff0e62052404c8181080a265c799414988d612cc3a68463070a2e8c09384dd17621b4c35686af054e0a9408282bb00d2069c228844f06da0c14311409997460e142bf874d011a052404c40cb819603440b6898f079236d20b6c0d11f2e059e1dc8d3c8197059c06c816d131e0f7400c80cb043209c47e9416d81b200f40818d471a2a28346a141678d4a431c0a78587003a011c372414fa18e05120a4c58700a603dc0ca807b0a660d6c24684e3018a053c18683f0828b00cc397413b827604fe00c80330b8603fa09dc5c3027600cc7c8813f028a263c1ee836b1fae09c46e341458066170c09d8f91027e35040f68001006604fc0af81490289057e01e8d3e8293095c34c8d40828b00f46a2413f80123ca209dc5c30e6e0044006803301fe00740238cfd071a377208cc2cf1a01042e290897881d300cc79940e7807a44c469f40d980663caa068c0331e4d033610c803d03e641ac6a840cb8066368c10c8dc4817f098431580d5052502ee01982270e610296007809b04822efc07340a3a08a0fcc3758ad281370824161406f864e0732032c4a510b5010e54a8e228067010c0378065008600cc007830f017901be0218033001e01bc09785dd0b860ccc0c7406f861e063a032c12f0cda17742e183db2015010e019800f00861a7439b81e28067010c01980d88093003c1ba4043808630741698065001601bc05289990c6e123c13581eb0092059c13d406f814a010c4cc86370b8604bc09d4049a25622f411a86b70391010e02480a50086223c0ea8637013601bc312409b814a010c4478049013603a413d406f801605e40e981d100de327405d83bb06060a8204dc0a50086223c352406f8482090c0a44049814a010c44785c30215010e05282bd057201bc02180e706960124166810a80ff0d2c17982a68093029415c806f057a010c07380cd2235010e024812f0d4a0124097806f05720af405281d522360d3c0218129036e17f40298307073e028a021d11b001620fc17a80c1040e010c346404980920aa403f809b0bb21bba04dc0270d4a177480484a102bd01fe05282bd0572170c024806f0016075488d834f01360b4c37986f101820c1c103868d0bfa0f9411a80bf014601fc5ab80cb0cda04642678471074501fe58e8e451c860514718404980fe04fc024806f0016034209fc06f05720af4052813f01ce05261a582cc827f012437f8049027101fe03f80a52236012403782b9057a3ff47ff813f01ce0bd41798309200504fe7ff8dd904aa0522066c3a1013501fe052911b05a6012437f806f0572)) (q (ReplayFast.packedGroup 6 0xb2c2ba837b0d710186872806308621bec03086b880d701ac24b40779c6200ae06285c71c8a00ac71f80c521c6388c0678077019a030c71340cd8b8218da03bc0cd0a8500ae0668e41018a008c01581eb0402343420782791c7d00ae6ff8e45018a008c0158e23019e01dc01f83d8819f00fc6ff8e43056201bc013844b206d01be02680a48057033472080c5004613740d190d5004e00ac0268e0909aa2d147138013063a012424c8055064a42cc686402ba1c6315c0fe81a30dfa2ab417b90ab0056093c03740cd8b8a0312065c03f159903160548e1a818700fc12d40a98066006407740a5807e007201dc74909c600ea037c107021e3394191806e810b014c0428289162d027e04f81148143198407b80aa813f1d14011409b86460c9c0e84099863243f2042c5af239a2c5a03fc4d504cd01de0078b11048e012201fc03f0066312400c90d680b3232c4ae80c3110d010e03f8aad0dfa0dbc0fe403fa0ba1714097403b8d12124a018c0331e95000e2e1800300ee00fc01880750073006404790188063000c01f808505ba00c401d84cf006603bc03b803916a2010c02c83c1100e04842458141004e161c6974085800600cc27f405996a209aa021cb51110900fe00180330b8a00fc001803b00320164350804280b31c3402c4077800600cc2e18e630032100c0508ea88077000c019803b1cc200640478e9e8077000c2e1803b1fce01d400c80f31fd100ee07480038b8a3dbc00185c5006200e42e18f7f00ee3dec006803a8007000c2e28f1c80ef133c69b85b116763df43f68b7f01b5000e2e28039000600c403b85c31efe3e047bd801301f9018e55d8bf510fd000e00180770072004c01885c30b8a3dfc2678063013234ac24583a5093214847be83f707f2426404d841b08323dec2b191f1018a10f404286f1014a3d7435e83bf032e0c8401340998b8a01dc84e8f7b0bba163a031c5c51cdd000e03b8039002600c42e185c51efe34dc2678b3b0fda4274695849907ee0fe423c8425238639bc2678b3b0fda42740428f5d002634ac24c906f0fe20e940018f7d0c9e0aa414d822900c50216695849923de39bc1d28f7c8077177403140318b8a3de42e19003007600c403a8ea0807700cc7a080391f420f8400c8c4d007500e601c80850b86027c04c80190c72028204fc0331e6200640478fdc813300e406c8084807300e40428099013e0064054808f1fd902a60f7840b026a0064626409f813200c40424099813202142e1809f00663d2204fc09f0132021401c85c300321a4c20586f4813f026404280330b863cf400c808f1ff50266042809f01d2006405085e303de089c26480991f3d028611281df000241bc81582dd20fe088c00e409f810a00cc01c85c5099e102c12e8b2b0fce1fb424c9079104e41bc437809f01420aa463b803e814300cc32786790cc60b7401f409f943607bc50f408580ee027c2e185c51efe4174042409f8b8a3de2047c2270cf900e62e185c50072023c04f80a1015200cc0698033093a034400c81ef019a3a740658e9e819b07bc24e840b0c2a03d41ae80ce815300cc06b40a18066170c05080a9203a3d3c03a801901e6407a054c5c301c63f92050c4a50066170c05080ef01523d441a8898f1a6102a601980fa8143129415a83e30c2a3f9a04fc5c50b86023c019809f1e5a3f2c745801900ea03cc7e6409f8b8a170c0478033013e0334794409f8b86171401c808f014200cc04f8acb003202a47488e9503de032e2db80f2815300642508fdb00ea03ca050c0331d263cc40548fd8813f00cc267809f1cbe3a4400c85b11a2a263c1d78dfa813f133c0198d2b100e20148159079013e3cbc0f7910b097e05a204fcd2b100a20a4403886b099e00cc0548b51166a29f486d8f22811f31640478f691ed639ac7b08f6501960e9478c8805056a2dda047c08f1ee23e1c73880e71f09023e7b7808f204a0edc3f0909d1a563dfa01cc5c30b8a027c0198c590196028473a8e711cda39dc52780390fc102862e285c3013e032c0198c5901423e2c7c286731ee902862e285c3013e032c0198c5901423dc47c380e78cf6102c1db88590fbe1f84417883d0ba218ec2f28f82814317142e1809f019600cc62c84bd014200cc7b740a18066170c2e28a4f0fc2418c84e84871a5614bc05083ab1f1902860198a4f0fc242746958db10912148441e87e50eae102c07380ed0142055c4a7827d1c39039e0198db105520ac47af82a318ae0a94447817302de3bbc005815908422902065c03318b23da47b58e6b1ec23d9433d83a5099e201c402859d208a21ac4148b3b14fa436459a81370c7634d416982a91eb21a4400591b905423db40e981d1069606ca04fc09f0195033674380a91f71027e04f80cd01ce03c407d810d003212942e183cb07c6084c2f18ffa821b03ec15a84a50c2903ee25285c306ae3cca078c0e7094a170c2e280f11ea2059401f40f18b8603c2079c5e3000103c615a84a507c618547f540e78b86039c7a7901d1bce006403a901f04e23eb2073c5c3093e039c79d86731ea9039e00c85c301c637547fc8ff700ea09c47ce40e3893e102c19b9014819b170c06680d79d363ad47568e67081600640c385e31d6d03362e180cd01a739947578e9903de19ec20585d7033a21141548459217e14b415140cd8b86) (ReplayFast.packedGroup 6 0x42e00c83a91d6d039e0738ed91a42042c04f80ed07723afa085c15f052a045486280811b25038e077803301c5039e76c80e71dc2042c0088295028e045408c876f04063b9a085c0e70216051c770410b852a0454076816301de02a40ab8ed70216381a0b1c98f01e61a2c1fe40e781ce3b620afc0dd1c11039e07382871c11055e067804b0c020ab46fc40e78bf60a544c780e70016003408a800902ae0ab419a86051b21055e72b84cd1af9039e4c7910908ce364c013833903820aa40a98235046e002401981cb01cd052e78a867b1e2d03de19d8df0802b004488480f700da00520a3c5c5013d04fe1e781a0826f0cb4083402f805e387a096c02f1c4104a663c812c812f0b7404b41138dc2044a093c163000104960548e048233027c30e410b85c2000200fc011003d041600d80ec81d30ce408c40e18c6e010a06fd13d00f5036e1288128817f005c08a40bb85ba0482057c31702c21e4c23d409f806603b203acaa701e501a626a8136802f004c3d280a4802312cc00b868f1746004403a809f00d202bc0008f5c813f118c0088ba3002e1a3c259809f00eb00cc00988310a1e01d204fc74d00222e8c00b868f09660cec04f84e909c60e145d581910a4214fc0a3814b02ad027e05780170676027c05d80df00860f4c6c98cfd03da038205dc01706760044259873106ce042c0ab409f812a027c0d68f1a815f01a408a409f8c8e037c6c1401180d212cc4bf8115174612cc1f88405070a14845d68011098601a400b80af1552000404f40af815e02ec1ac40af87a60d6204fc9971eb502362e380ec80eb01d40764069896601a415f8493002e1a3c8e2866a80e70a54018406989661254328841f054900c600080ec802f12cc018801700e60e14249874d0afe171c27984f5011a01a203ac4791622109488185c706ca47c43254073802e00c423584b322fa42cc119809f02f5005e00b80ec806312cc81b80f0802f11ac25981d50066005c81b80a9003204fc07f803108c6083c03a8367070a124c0938535049218dc20e83f100e6458c2bb80af017e11b40cc810509ca05c43ce86e680eb431c0544031803203a200bc001002e3a7c25980331e7e01d453d8ffb22fa3b6a00bc01708c6358a00bc031000207b400b84b301b645f409282ad146e0b6c0af840f0fe221143c485052196180c2e18ee8824b396c20782db21ba2b5451440db8966005c06d87f11676130c5d140dba17e00cc24984c301b6347c3768d7481b700cc09280db1ead057e019815f1a3e34cc53d8d2282bf42fc3c9803317660b6c72d8add1d81056682280c480cb00047ad403f807e019203cc03f00f1055e01f821a82a700fc35a40df807e037a0a8c03f0b09053e01f8372829300fc38d4145807e0f520a0c03f14e1017601f805c827700fc42c4139807e0caa09bc03f030904d601f858e825f00fc25d412d807e0e02095c03f030d04a601f8340824700fc1874121807e081208fc03f0449046e01f81fa823300fc8284113807e1a9a088c03f0c11043601f822c820f00fc0cf4103807e063207ec03f08b903b607e80ec803b00fc0b58213003a41e410e910681fb00fc07e8f7904b63dba07ec0fd01db03b47b140fd9cde127c7b780fb807e216a07ac03f071d03ce01f810281e318dc052405980b22e52076c0a501ce012c8638e1a81cf00fc36b40e39c36037602580a4817300fc05c40d9807e037206bc3970a820d4a069c041019d00b601f802c81a3068c17891810181033e01f9164819b38e470183b71c59031e205840f1a11031601f81de814f00fc3674081808e029203dc03f042501c601f81f280b300fc221403b807e01c402c80771c8e0cf4096806b007501c602c82e301dd01660178e22800300fc0004055807e08e418580008077390c0d28dfe805f00fc017807b1c3500be2e380230076004c0ae82bd05520c7424c802f1c86068c040807105ee0bc40fe804900b20152040c03f018d01c6011803b0026057415381a3049e015601f80230076004c0ae831d158e1264154802f1c86084c01f88290ea22cd46888e0303ce2c8426184391c1500ee0378e1b0046068c0178e430076020415182a7049e0154205803f00e221642528d0680ab01bc70d8081054e008c0d182a3049e00ec68485c700a9020601f803b00de386c0178e4305a60bdc17c80811c0e11547164081807e01bc70d802f05f2077c822803b0426418c721840b076e02041738e02810301bc70d82f71bf100ee01f806f1c3600bc72180771c4a38ec04082d305f238e410983771052130c01d84970a42071c7194081805e390c01181a305460a9c12782a91a1637f4252916b0b8e38e2037c03f00f500be01f829500ee00bc0008e1a805f008c160858d054a1934017864e80d708cc0378e0f01863842031cc1d05820d0c17c811080c30bdc60e40598346080402c910280ab38b401f840f03ce0f542618e07020243540534043807e44c201dc03f065a0a9415382a905a618f434a8390806b004c119831d000e12bc01d85a500aa21b421a90470902010c1218035038a018487184a6806b004c18e84af007610d482382330b8a018c4369135006a01ac8ae851a80c30b2c1de8c988087004c43f9151237a0204021868480ab004c18e84af0076169411985c500aa14e426e806110fe054c8de917902a2))) (q (q (ReplayFast.packedGroup 6 0x1940088066801b002400f80110c4e3e5c00785c70106004c1908023001a02ac01340238022171c03d8827010626540208013004608d48a8887f03d60aa42e9820301d63fea011c11b208215e40a9833b0a7a442471d401f8012007c012802900ae00ac7cc8f8f1f3600bc7928023133e1972017d0c5005d00ae0048fe300123f8400f8009005600be06e812c805700ac0148009131e431407f899f1a9900ae0128029003e00247da802b025a263c8628d3f05d603fa015c5c71f763edc7da808704b2008c1d980491f7900a600f800900523e647c78db3028e3e6a014c025001200a47db8fef1ba610bc02384a900f2027401b8d52805300247d980091b9e00240a38fe0804b00c400fc0091fc20024012801f00420a542e38083218a025416a402580123dbc0198025003203fa012c033003e0024012805100f90096007829509d61d548be80290aaa14f408382d3021e066c29f401f8012007c010811b208201dc054825901d203b408d904100ee008c7f08259075a02f46e7402180123f8a00fc009003e3edc03a8e34803f002400f86431c61007e7de80751c75003601185c7006900260158009001a0a1c03b400d8042171c0108009004600ac061800d0022046c00f9041005e01ac7148e2f027a21b46bb400d801200ac061800d051e046c3f19031003e00bc72180cd1c52035c717401f84b2111c13a400d8042002400b8022801300ac00490c7003e00342338448803f00840048011003e009401e80450b8e431c0158449005b011c3458687005a33f2022c2f7011a056a01ec5c7218e068c009803722120c740ae8ac5057a055c01e85a5008a412402f4045a156108c0fe403d80260c7425785570499009601080bf0011007e0048021017e008400484dd004a18dc87185c7007a0bdc09f801f000a160c12f80ad016a03548ea853508a5007e010800909ba18dc012803d03ca002401090e309ba18dc012803d05ee0c7417484ab027e431c12485c70e0e007c0988345076a055c35981a701aa02cc8e88292807b004415382a30e8e0cb4168813300950096871801f0b8e068c0098c5702ba03040fe8131028500260108009007a0452004c0210056030c2e3807f0d1e19fc00490c5006e00940278dcb1d263524313823b081e05240228fd900c63bfa027c0c30056008403f85c70d1e19fc0048025218a00dc210858d0dc2189c09a811b10de0f5c088804f07f6103c0b090d91806351a027c3b304a2189c370814504f22e445c781eb0cf618bc145912b21563b4a012d0c5006e10842c685c71fa237146a1805d1d1a1b842078061011a01140a58b90801300842e3807f0d1e19fc01580c30012023c4c7804f084202bc7e88d43062e1b840fc812f081e1ce404b8025159e110405b91e1016102be047898f0b8e02bc1178d48815f08e4047898f015e12a426184d501b20404767408f811e116c06d823904e2117c6cd40db84e23712047c5c7011a0f742548fd11da2371426a86be80ff008401580c3007a002403f898f02d901fe2e3808f01b6137431b807e81b73f4c1178d4a80ff12a47e88d4300fe3b42047c2f70dfa023415382a9065a023c06cc04d133608bc77d408f85b20e2c6a1403d8056030c01e405d9fa2350c6e28ed1008e01fa01ed0c5051e00e61ee8170806f068c005820100b647741f2402181da0084015c02b002200e401b80ed000200f40478227021500de01c80370072017403d90790472441c73981bd000101767c480330002002400e8eb0807301c436e802b007201746ee8fa50026048c3b0802680bb00ac01c801302ba0c7415484990b8e00448078139202100e601580110012045404c807b023641e4820809b1be637b411c91071b0d00ae0618fcf00f641e401c802b1f2a0174004802315b635144c78dc7008e12a202ec0710dba371c86280dd1c5500ae08d90411f9e0a540078115005638ac8628dc70e7604f477e86611fad00e665d8f6700660004004803900b901260d190e318ae07f402440d78d820cec08940cb81e609f471f409b8876218c0a74099a18e008a04bc2a30552037a046c08d0dfa0bdc3a2819501321d1c14f408d8692438203ecf1b1e7e173c79e4069818a03bc00780430e6218dc4c780a31a5d01760f7805d01b203cc03d82d70a3a1e4c413840b01f6032c50d81bf0bae13e4137809680cf149c101404b81b607a201cc04b0066002432a803300720022028c2270149012e025808d004300cc01080088053003c2e384eb052a03e48848053032a20dc29281db05fa00a405680d704d20f1c8f44021844e0082025c08d0066002400c83b90102023c6b8898f1be900de04f8008801f04642e3800e8057012c021400f81ce04640938295022a00dc03390c50056003c00880691c85003e01580e70232049c14a8115006e019c00790c5018e0512015c2950232049c08a8037001e019c07384d500560d8c008815900f900ae0738119024e0a5408a803700ce0b7c26a90c5005607dc0138051206e14e4655850d09ea162c09b815480cf0a5408c8115006e431406e8e44806f00dc0218126806f010400382950232045400983dd0186049a007c201001e001c8818067006e026c8ee4127824e024e0528095218a024a093c1271e65055e12f82630181051e11d8272824f046414a81b902290466076812701cd) (ReplayFast.packedGroup 5 0xf341e2824b239607fc00381cd0632002c3cc80148017003c01680a4800f002c0698006803f002405280c5008e013407290451512363a00ac637019d004600c801d001200442e38fbf1f8e047c038909d1d1200540308fc5074a003a00ac0091d123efc76784d300b23f14084803880233e447e080151f86189c00480c5208a046c1eb8fbf001e1834713801105de30c4214401180164424008401d813e006607f80158012000a009c49f02a1003e00480930036003c07640118246009a007c0330c623cca000c015000203b40078d4d00223e5a007c013001e00444c781411b69003e6b08d3d001e04746af80a709423462007c00f1a81005600080090209004e00480011ab200247d080ed0023002400d800b02f2080402d91b11196055c06881e8801f175468c400d808e033a004c023001e003400480010052004406e801d02490046008800901ba390a008c0dd0022008c0078013001a00a411c8009015200ec7178e15010202446bd888b1a25004e0078009004602a40068013005238ea009c023001a1724007c0090195003600680e30013004c0408dcf0042020400a801f0472008c00c8001001e004c0438009004a00a46e6809100aa341403683de805308e4000833b03c2076428982212186075c08640258102005400f8239004600640008013004a307c12281e0804b070c6fb40218102008c00f8019000200540198013002210fc30d80c8803f020401180150066004c6d285130e620ff200ac0230066004c00a8dab02823cda00ac023002600040128237003e00841578014804b004c6ed401f803e008c000800f0032004c00483830d8e3f4c6b78ff3025201b40134021800200646f7833f2041007e011806f0022184400980330ada402400ac0010032140c15580f68027431400680ed0026007c00a86350002008429380bb1fcd008601080150c6a431c00f8001001e010c004863701423f1c79582dd0171008600a898f000203140078043007e18dc0518d18802b431c01080251f66010c0048637002a3f12012c98f0026008400f800d001200940328029002a009c19c81031fcd00a674d8f3b1fee022c6aa4025803e263c0048025002a0382012c00100d2006406280b901120b746b94023801a03b2010c00f0001007e2e18008802701cc006c5c50013003403780ed0012007c0088fe5003e003401080090026057415485c7063a126409c8fe68043003403780ed0012007c04c800d012a008425480fe804300340378009003e3fbc7b98f370132374408d831720821e4c04d400d80123f84010800d013e002400f8011001a019401180ff051a03b400c8ff88047)) (q (ReplayFast.packedGroup 3 0x171c007840b00f603d4831800519ea294468e4005818a411404081171b15000686282d3000a0aa400582c10b8e003c000800d024200240408db6801b10340908081025636f2000c1210001002e862800b052a171c0048001001e103409d80810811002e00282a905a64314003800d00121024090815119ed001600281e503990016862800506fe002c17f8517010201c43f18015001d002e007800b218a007a005c053000a0dc41be814d032a002c1dd8189000a0dc41524005a18a002c00381570496296464e83bf0b8e003c0e88005016211040788085047e0a5407e8000801743142e3800a802b002420491a28017) (q (ReplayFast.packedGroup 2 0x600c80170032007400880010012000c007800701ba031c0028009001e2dd409d87ef1c7a127c68381170b8e380a002c0091a1e392c0098e008003007400c80110002431400385c7000a002400780c5208a002c0408b3b014a37a426184d501ca20dc6ca400b8012020467f40058022006400e8007218a) (ReplayFast.packedGroup 0 0x14a000411380ed0006002400d40038372)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30221 : (runProg 6 (evenMask 217) (s30221,get4 s30221 0) p30221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h52 h57 h67 h73 h74 h85 h99 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u52 Z2628 52)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s30221 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3683,(R (R Z7800 u37 37) u101 101),(R u1 Z14 1)⟩,⟨Z1018,Z5083,Z1018,Z1018⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6102 u74 74),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2796,(R Z7049 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z297,Z3867,Z297,Z297⟩,⟨(R u96 Z1229 96),Z5259,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),(R (R Z6370 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u52 Z3067 52),(R (R Z7243 u74 74) u118 118),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z545,Z4423,Z545,Z545⟩,⟨Z1407,Z5454,Z1407,Z1407⟩,⟨(R u48 Z2253 48),(R Z6726 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7453 u37 37) u99 99) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z738,Z4848,Z738,Z738⟩,⟨(R u96 Z1561 96),Z5749,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),(R Z6907 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,(R (R Z7611 u37 37) u101 101),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3756,(R Z7847 u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 Z1052 21),Z5117,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R Z1867 u99 99) u116 116),Z6154,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2833,(R Z7119 u99 99),Z2833,Z2833⟩⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,⟨(R (R Z1302 u81 81) u121 121),Z5293,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2146,Z6494,Z2146,Z2146⟩,⟨Z3121,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3121,Z3121⟩⟩,⟨⟨Z591,Z4643,Z591,Z591⟩,⟨(R u96 Z1450 96),Z5533,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,(R (R Z6771 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3326,Z7499,Z3326,Z3326⟩⟩,⟨⟨Z773,Z4911,Z773,Z773⟩,⟨(R u96 Z1605 96),Z5857,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),Z6945,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3517,(R (R Z7705 u37 37) u101 101),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3797,Z194,Z194⟩,⟨Z1133,Z5150,Z1133,Z1133⟩,⟨Z1977,(R Z6226 u74 74),Z1977,Z1977⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7148 u37 37) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z372,Z4115,Z372,Z372⟩,⟨Z1342,Z5359,Z1342,Z1342⟩,⟨(R Z2188 u74 74),(R (R (R Z6570 u37 37) u99 99) u101 101),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3163,Z7319,Z3163,Z3163⟩⟩,⟨⟨Z638,Z4745,Z638,Z638⟩,⟨Z1489,Z5586,Z1489,Z1489⟩,⟨Z2348,(R (R Z6840 u37 37) u101 101),Z2348,Z2348⟩,⟨Z3384,(R (R Z7539 u37 37) u101 101),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4994,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5974,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6993 u37 37) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3564,(R (R (R Z7743 u37 37) u101 101) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3845,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1184,Z5209,Z1184,Z1184⟩,⟨(R u48 Z2038 48),Z6300,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7206 u74 74) u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4243,Z472,Z472⟩,⟨Z1380,Z5422,Z1380,Z1380⟩,⟨Z2218,(R (R Z6626 u37 37) u101 101),Z2218,Z2218⟩,⟨Z3222,(R (R Z7373 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨Z680,Z4789,Z680,Z680⟩,⟨(R u32 Z1522 32),Z5706,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),(R (R Z6861 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,(R Z7588 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z967,Z5059,Z967,Z967⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7014 u37 37) u101 101),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3637,(R (R (R (R Z7771 u37 37) u99 99) u101 101) u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3703,(R (R (R Z7809 u37 37) u101 101) u118 118),(R u65 Z62 65)⟩,⟨Z1029,Z5093,Z1029,Z1029⟩,⟨Z1820,Z6114,Z1820,Z1820⟩,⟨(R Z2808 u51 51),(R (R Z7060 u37 37) u101 101),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z302,Z3872,Z302,Z302⟩,⟨(R u96 Z1241 96),Z5263,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6406,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3101,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3101,Z3101⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4451,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1413,Z5464,Z1413,Z1413⟩,⟨(R u48 Z2260 48),Z6738,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7464 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z743,Z4861,Z743,Z743⟩,⟨(R u32 Z1576 32),Z5764,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),(R Z6914 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3488,(R Z7623 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z178,Z3761,Z178,Z178⟩,⟨(R u21 Z1062 21),Z5133,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1924,Z6168,Z1924,Z1924⟩,⟨Z2864,(R Z7132 u118 118),Z2864,Z2864⟩⟩,⟨⟨Z341,Z3999,Z341,Z341⟩,⟨Z1307,Z5305,Z1307,Z1307⟩,⟨Z2162,(R (R Z6503 u37 37) u101 101),Z2162,Z2162⟩,⟨(R Z3130 u57 57),(R (R (R Z7270 u37 37) u74 74) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4687,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1457 96),Z5543,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2311,(R (R Z6785 u37 37) u101 101),Z2311,Z2311⟩,⟨Z3333,(R Z7522 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4927,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1627 32),Z5868,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2476 112),Z6952,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3524,(R (R Z7710 u37 37) u101 101),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3813,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5164,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1999 u37 37),Z6250,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2991,(R Z7153 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z379,Z4135,Z379,Z379⟩,⟨Z1355,Z5368,Z1355,Z1355⟩,⟨Z2197,(R Z6588 u99 99),Z2197,Z2197⟩,⟨Z3180,Z7330,Z3180,Z3180⟩⟩,⟨⟨Z659,Z4757,Z659,Z659⟩,⟨Z1504,Z5640,Z1504,Z1504⟩,⟨(R u48 Z2352 48),Z6846,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R (R Z7544 u37 37) u101 101),Z3394,Z3394⟩⟩,⟨⟨Z926,Z5012,Z926,Z926⟩,⟨(R u96 Z1650 96),(R Z5994 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u52 Z2645 52),Z6998,(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3589,(R (R Z7747 u37 37) u101 101),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z277,Z3850,Z277,Z277⟩,⟨(R Z1196 u85 85),Z5225,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z6317 u37 37) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,(R Z7213 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4275,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1388,Z5431,Z1388,Z1388⟩,⟨Z2228,Z6646,Z2228,Z2228⟩,⟨Z3234,Z7394,Z3234,Z3234⟩⟩,⟨⟨Z697,Z4803,Z697,Z697⟩,⟨(R u32 Z1533 32),Z5723,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2401,Z6866,Z2401,Z2401⟩,⟨Z3439,Z7594,Z3439,Z3439⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5063,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1737 u2 2) u50 50),Z6063,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2743,Z7020,Z2743,Z2743⟩,⟨Z3644,(R (R (R Z7775 u37 37) u99 99) u101 101),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3710,(R (R Z7813 u37 37) u101 101),(R u65 Z68 65)⟩,⟨(R Z1039 u116 116),Z5101,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1834 52),Z6130,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u115 Z2818 115),(R Z7073 u99 99),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z314,Z3877,Z314,Z314⟩,⟨(R u96 Z1247 96),Z5267,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6418 u37 37) u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3107,(R Z7254 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z565,Z4547,Z565,Z565⟩,⟨(R u32 Z1426 32),Z5480,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),Z6746,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3318,(R Z7469 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z748,Z4868,Z748,Z748⟩,⟨(R u32 Z1581 32),Z5787,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2437 112),Z6922,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R (R Z7689 u37 37) u101 101),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z185,Z3765,Z185,Z185⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5141,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R Z1946 u37 37),(R Z6176 u74 74),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2890 u118 118),(R (R (R Z7137 u37 37) u99 99) u101 101),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z349 u67 67),Z4039,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1317,Z5322,Z1317,Z1317⟩,⟨Z2168,(R Z6534 u99 99),Z2168,Z2168⟩,⟨Z3147,(R (R Z7283 u74 74) u118 118),Z3147,Z3147⟩⟩,⟨⟨Z621,Z4719,Z621,Z621⟩,⟨Z1476,Z5560,Z1476,Z1476⟩,⟨Z2327,Z6799,Z2327,Z2327⟩,⟨Z3341,Z7529,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4942,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1632 32),(R Z5887 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2480 112),Z6969,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3531,(R Z7724 u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3825,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨Z2023,(R Z6274 u118 118),Z2023,Z2023⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7166 u118 118),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z385,Z4159,Z385,Z385⟩,⟨(R Z1359 u74 74),Z5389,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,(R (R (R Z6612 u37 37) u101 101) u118 118),Z2204,Z2204⟩,⟨Z3190,(R Z7357 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R Z667 u73 73),Z4763,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1513 u85 85),Z5668,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2363 48),(R (R Z6851 u99 99) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3412,Z7550,Z3412,Z3412⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5017,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),(R Z6012 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R (R Z7004 u99 99) u118 118),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,⟨Z3615,(R Z7761 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z284,Z3856,Z284,Z284⟩,⟨(R u32 Z1206 32),Z5237,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z6322,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u115 Z3043 115),(R Z7220 u74 74),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z518,Z4299,Z518,Z518⟩,⟨Z1397,Z5435,Z1397,Z1397⟩,⟨(R Z2237 u99 99),Z6698,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3251,(R Z7435 u99 99),Z3251,Z3251⟩⟩,⟨⟨(R Z719 u74 74),Z4809,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1547 96),Z5731,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),Z6880,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,(R Z7598 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u52 Z996 52),Z5068,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6072 u37 37) u101 101),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2750,(R Z7030 u118 118),Z2750,Z2750⟩,⟨Z3651,(R (R Z7789 u99 99) u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3721,(R (R Z7817 u37 37) u101 101),Z158⟩,⟨(R u21 Z1045 21),Z5107,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1857,(R (R Z6138 u37 37) u101 101),Z1857,Z1857⟩,⟨Z2823,Z7097,Z2823,Z2823⟩⟩,⟨⟨(R Z323 u3 3),Z3881,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5280,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z6436,Z2136,Z2136⟩,⟨Z3114,(R (R Z7258 u74 74) u99 99),Z3114,Z3114⟩⟩,⟨⟨Z581,Z4611,Z581,Z581⟩,⟨(R u96 Z1440 96),Z5505,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3322,Z7491,Z3322,Z3322⟩⟩,⟨⟨Z767,Z4900,Z767,Z767⟩,⟨(R u96 Z1601 96),Z5816,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2459 48),Z6929,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3501,(R (R Z7700 u99 99) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3773,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u21 Z1102 21),Z5145,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z6194 u74 74),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2959,(R Z7143 u99 99),Z2959,Z2959⟩⟩,⟨⟨Z354,Z4067,Z354,Z354⟩,⟨Z1335,Z5336,Z1335,Z1335⟩,⟨(R Z2184 u74 74),(R Z6550 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3155 u117 117),(R (R Z7299 u37 37) u101 101),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z628,Z4736,Z628,Z628⟩,⟨(R u21 Z1483 21),Z5580,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2340,Z6829,Z2340,Z2340⟩,⟨Z3359,(R Z7535 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z883,Z4959,Z883,Z883⟩,⟨(R u32 Z1642 32),(R Z5962 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),(R Z6987 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3555,(R Z7738 u99 99),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,⟨(R u21 Z1164 21),Z5192,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2028 u99 99),Z6288,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z3006,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3006,Z3006⟩⟩,⟨⟨Z403,Z4183,Z403,Z403⟩,⟨Z1373,Z5407,Z1373,Z1373⟩,⟨Z2211,(R (R Z6620 u37 37) u101 101),Z2211,Z2211⟩,⟨(R Z3206 u118 118),(R (R (R Z7362 u37 37) u99 99) u101 101),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z676,Z4774,Z676,Z676⟩,⟨(R Z1518 u85 85),Z5681,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2377 112),(R (R Z6856 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3424,Z7578,Z3424,Z3424⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5028,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1658 96),(R Z6034 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2682 49),(R (R Z7009 u37 37) u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,Z7766,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z292,Z3861,Z292,Z292⟩,⟨(R u32 Z1216 32),Z5252,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z6348,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3052,(R Z7238 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4355,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1401,Z5439,Z1401,Z1401⟩,⟨(R u48 Z2243 48),Z6721,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3261,(R (R Z7445 u37 37) u101 101),Z3261,Z3261⟩⟩,⟨⟨Z724,Z4818,Z724,Z724⟩,⟨(R u96 Z1557 96),Z5744,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),(R (R Z6893 u37 37) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R (R Z7605 u37 37) u101 101),Z3456,Z3456⟩⟩,⟨⟨(R u52 Z1005 52),Z5072,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6090,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R Z2759 u50 50),(R Z7037 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3674,(R Z7795 u99 99),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3684,(R (R Z7801 u37 37) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1021,Z5089,Z1021,Z1021⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6104 u74 74),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2797,(R Z7051 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨(R u96 Z1232 96),Z5260,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),(R (R Z6372 u37 37) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3075,(R Z7246 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z548,Z4431,Z548,Z548⟩,⟨Z1408,Z5459,Z1408,Z1408⟩,⟨(R u48 Z2254 48),Z6728,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7460 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z739,Z4854,Z739,Z739⟩,⟨(R u32 Z1573 32),Z5750,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R (R Z6908 u74 74) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3464,(R Z7613 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3758,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1056 21),Z5122,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6158,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2837 u117 117),(R (R Z7120 u37 37) u101 101),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z335,Z3979,Z335,Z335⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5298,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2155,(R Z6498 u99 99),Z2155,Z2155⟩,⟨Z3125,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z3125,Z3125⟩⟩,⟨⟨Z600,Z4647,Z600,Z600⟩,⟨(R u96 Z1451 96),Z5537,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2301,Z6778,Z2301,Z2301⟩,⟨Z3327,Z7512,Z3327,Z3327⟩⟩,⟨⟨Z774,Z4912,Z774,Z774⟩,⟨(R u96 Z1606 96),Z5859,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),Z6949,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3519,(R (R (R Z7707 u37 37) u101 101) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,Z5152,Z1138,Z1138⟩,⟨Z1983,Z6236,Z1983,Z1983⟩,⟨Z2984,(R (R Z7149 u37 37) u101 101),Z2984,Z2984⟩⟩,⟨⟨Z375,Z4119,Z375,Z375⟩,⟨Z1348,Z5360,Z1348,Z1348⟩,⟨Z2189,(R (R (R Z6571 u37 37) u99 99) u101 101),Z2189,Z2189⟩,⟨Z3165,(R Z7323 u99 99),Z3165,Z3165⟩⟩,⟨⟨(R Z639 u9 9),Z4751,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1498,Z5597,Z1498,Z1498⟩,⟨(R u48 Z2349 48),(R Z6843 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,(R (R (R Z7541 u37 37) u101 101) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5001,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5978,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6994,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3566,(R (R Z7744 u37 37) u101 101),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3847,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1191,Z5211,Z1191,Z1191⟩,⟨(R u48 Z2039 48),Z6306,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7207 u37 37) u74 74) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4247,Z475,Z475⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨Z2219,(R (R Z6627 u37 37) u101 101),Z2219,Z2219⟩,⟨Z3226,(R (R Z7374 u37 37) u101 101),Z3226,Z3226⟩⟩,⟨⟨Z692,Z4799,Z692,Z692⟩,⟨(R u32 Z1523 32),Z5707,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),(R (R Z6862 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,(R (R Z7589 u37 37) u101 101),Z3434,Z3434⟩⟩,⟨⟨(R u115 Z969 115),Z5060,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1723,Z6050,Z1723,Z1723⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7015 u37 37) u101 101),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3639,(R (R (R Z7772 u37 37) u99 99) u101 101),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3704,(R (R (R Z7810 u37 37) u101 101) u118 118),(R u65 Z64 65)⟩,⟨Z1036,Z5094,Z1036,Z1036⟩,⟨(R u52 Z1821 52),Z6118,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2809 u51 51),Z7066,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z308,Z3873,Z308,Z308⟩,⟨(R u96 Z1242 96),Z5264,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6408,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3103 u116 116),(R Z7250 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4455,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1419 32),Z5468,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),(R Z6739 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7465 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z745,Z4862,Z745,Z745⟩,⟨(R u32 Z1578 32),Z5765,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),(R Z6915 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3489,Z7630,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z179,Z3762,Z179,Z179⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5137,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1937,(R Z6170 u74 74),Z1937,Z1937⟩,⟨Z2876,Z7133,Z2876,Z2876⟩⟩,⟨⟨Z346,Z4011,Z346,Z346⟩,⟨Z1312,Z5306,Z1312,Z1312⟩,⟨Z2164,(R (R Z6504 u37 37) u101 101),Z2164,Z2164⟩,⟨(R Z3131 u57 57),(R (R (R Z7271 u37 37) u74 74) u101 101),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4703,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1458 96),Z5547,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,Z6786,Z2314,Z2314⟩,⟨Z3335,(R (R Z7523 u37 37) u101 101),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4929,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5870,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2477 112),(R Z6954 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3525,(R (R Z7711 u37 37) u101 101),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3820,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5167,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z2000 u37 37),Z6252,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7154,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z380,Z4147,Z380,Z380⟩,⟨(R Z1356 u74 74),Z5374,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2200,(R (R Z6602 u37 37) u101 101),Z2200,Z2200⟩,⟨Z3181,(R (R Z7345 u37 37) u101 101),Z3181,Z3181⟩⟩,⟨⟨Z660,Z4758,Z660,Z660⟩,⟨Z1505,Z5649,Z1505,Z1505⟩,⟨(R u48 Z2360 48),Z6847,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z7545 u37 37) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R Z930 u81 81),Z5014,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1651 96),(R Z5996 u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u52 Z2646 52),Z6999,(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3596,Z7752,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z281,Z3852,Z281,Z281⟩,⟨(R Z1198 u85 85),Z5227,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2047 48),(R (R Z6318 u37 37) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u115 Z3033 115),(R Z7217 u74 74),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4279,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1389,Z5432,Z1389,Z1389⟩,⟨Z2231,(R Z6686 u118 118),Z2231,Z2231⟩,⟨Z3235,(R (R Z7403 u37 37) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z705,Z4805,Z705,Z705⟩,⟨(R u32 Z1534 32),Z5724,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2402 48),Z6867,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,Z7595,Z3445,Z3445⟩⟩,⟨⟨Z989,Z5064,Z989,Z989⟩,⟨Z1749,Z6064,Z1749,Z1749⟩,⟨Z2744,Z7021,Z2744,Z2744⟩,⟨Z3645,(R Z7780 u99 99),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3715,(R (R Z7814 u37 37) u101 101),(R u65 Z71 65)⟩,⟨(R Z1040 u116 116),Z5104,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1837 52),Z6132,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u115 Z2819 115),(R (R Z7074 u37 37) u101 101),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,⟨Z1250,Z5269,Z1250,Z1250⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6420 u37 37) u101 101),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3108,(R Z7255 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z567,Z4575,Z567,Z567⟩,⟨(R u32 Z1430 32),Z5483,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),Z6747,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3319,(R Z7479 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z749,Z4870,Z749,Z749⟩,⟨(R u32 Z1582 32),Z5810,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2456 48),(R (R Z6924 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,Z7690,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z186,Z3767,Z186,Z186⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5142,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R Z1948 u37 37),(R Z6178 u74 74),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z7140 u99 99) u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z351 u67 67),Z4043,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1326,Z5323,Z1326,Z1326⟩,⟨Z2170,(R Z6536 u99 99),Z2170,Z2170⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7284 u74 74) u118 118),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z622,Z4723,Z622,Z622⟩,⟨(R u21 Z1477 21),Z5562,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2328,Z6805,Z2328,Z2328⟩,⟨Z3351,(R (R (R Z7531 u37 37) u99 99) u101 101),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4953,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),(R Z5934 u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2481 112),(R Z6983 u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3536,(R (R (R Z7733 u37 37) u99 99) u101 101),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3826,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u21 Z1149 21),Z5185,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2024 u99 99) u101 101),(R Z6276 u118 118),(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,⟨(R Z2998 u114 114),Z7168,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z386,Z4167,Z386,Z386⟩,⟨Z1360,Z5393,Z1360,Z1360⟩,⟨Z2205,(R (R Z6614 u37 37) u101 101),Z2205,Z2205⟩,⟨Z3191,Z7359,Z3191,Z3191⟩⟩,⟨⟨(R Z669 u73 73),Z4767,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1514 u85 85),Z5669,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2364 48),(R Z6852 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3417,Z7561,Z3417,Z3417⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5018,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z6020,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R Z7005 u99 99),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,⟨Z3616,(R Z7762 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z286,Z3857,Z286,Z286⟩,⟨(R u32 Z1209 32),Z5242,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),Z6340,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,(R Z7223 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z519,Z4303,Z519,Z519⟩,⟨Z1398,Z5436,Z1398,Z1398⟩,⟨Z2238,Z6702,Z2238,Z2238⟩,⟨Z3252,(R (R Z7436 u37 37) u101 101),Z3252,Z3252⟩⟩,⟨⟨(R Z720 u74 74),Z4812,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1548 96),Z5733,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),Z6881,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R (R Z7600 u99 99) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u52 Z998 52),Z5069,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨(R Z1760 u97 97),(R Z6082 u118 118),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2754,Z7031,Z2754,Z2754⟩,⟨Z3654,(R (R Z7790 u99 99) u118 118),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3724,(R Z7823 u118 118),Z159⟩,⟨(R u21 Z1046 21),Z5110,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1859,(R (R Z6139 u37 37) u101 101),Z1859,Z1859⟩,⟨(R u115 Z2830 115),(R (R Z7099 u37 37) u101 101),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R Z326 u3 3),Z3882,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5284,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2141,Z6438,Z2141,Z2141⟩,⟨Z3115,(R (R Z7262 u74 74) u99 99),Z3115,Z3115⟩⟩,⟨⟨Z587,Z4615,Z587,Z587⟩,⟨(R u96 Z1444 96),Z5508,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),(R Z6757 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3323,(R Z7492 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z768,Z4904,Z768,Z768⟩,⟨(R u96 Z1602 96),Z5825,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2461 48),Z6936,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,(R Z7701 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3774,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u21 Z1105 21),Z5146,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1972 u101 101),(R (R (R Z6202 u37 37) u74 74) u101 101),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7144 u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z4071,Z356,Z356⟩,⟨Z1337,Z5337,Z1337,Z1337⟩,⟨(R Z2185 u74 74),Z6553,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7310,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z632,Z4741,Z632,Z632⟩,⟨(R u21 Z1484 21),Z5581,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2342 u101 101),(R Z6830 u99 99),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3372,(R Z7536 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z894,Z4971,Z894,Z894⟩,⟨(R u96 Z1643 96),(R Z5963 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),Z6989,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3559,(R Z7739 u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z262,Z3832,Z262,Z262⟩,⟨Z1167,Z5193,Z1167,Z1167⟩,⟨Z2030,Z6290,Z2030,Z2030⟩,⟨Z3009,(R Z7187 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z404,Z4203,Z404,Z404⟩,⟨Z1374,Z5414,Z1374,Z1374⟩,⟨Z2212,(R (R Z6622 u37 37) u101 101),Z2212,Z2212⟩,⟨(R Z3208 u118 118),(R Z7369 u99 99),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z677,Z4775,Z677,Z677⟩,⟨Z1519,Z5692,Z1519,Z1519⟩,⟨(R u112 Z2378 112),(R (R (R Z6858 u37 37) u101 101) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3427,(R Z7579 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5030,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6038,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2686 49),(R (R (R Z7011 u37 37) u101 101) u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3620,Z7767,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z294,Z3863,Z294,Z294⟩,⟨(R u32 Z1218 32),Z5253,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6350,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u52 Z3054 52),(R (R Z7239 u74 74) u99 99),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4359,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1402,Z5440,Z1402,Z1402⟩,⟨(R u48 Z2247 48),(R Z6722 u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3262,(R Z7448 u118 118),Z3262,Z3262⟩⟩,⟨⟨Z735,Z4839,Z735,Z735⟩,⟨(R u96 Z1558 96),Z5745,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),Z6900,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3458,(R (R (R Z7607 u37 37) u101 101) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u52 Z1008 52),Z5073,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1770,Z6092,Z1770,Z1770⟩,⟨Z2787,(R Z7043 u74 74),Z2787,Z2787⟩,⟨Z3675,(R Z7796 u99 99),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R (R Z7802 u37 37) u101 101),(R u65 Z20 65)⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨Z1818,Z6106,Z1818,Z1818⟩,⟨Z2803,(R Z7052 u74 74),Z2803,Z2803⟩⟩,⟨⟨Z299,Z3869,Z299,Z299⟩,⟨(R u96 Z1235 96),Z5261,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z6392,Z2083,Z2083⟩,⟨Z3081,(R Z7247 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z557,Z4435,Z557,Z557⟩,⟨Z1409,Z5460,Z1409,Z1409⟩,⟨(R u48 Z2255 48),Z6730,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7461 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z740,Z4859,Z740,Z740⟩,⟨(R u32 Z1574 32),Z5752,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3465,Z7615,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3759,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1057 21),Z5127,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z1869 u99 99) u116 116),Z6160,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2840,(R Z7128 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z336,Z3987,Z336,Z336⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5303,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2156,(R (R Z6501 u37 37) u101 101),Z2156,Z2156⟩,⟨(R Z3126 u57 57),(R (R (R Z7268 u37 37) u74 74) u101 101),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4667,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1452 96),Z5540,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2302,Z6783,Z2302,Z2302⟩,⟨Z3328,(R Z7513 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z775,Z4916,Z775,Z775⟩,⟨(R u96 Z1607 96),Z5861,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),(R Z6950 u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3521,(R (R Z7708 u37 37) u101 101),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3800,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1142 u85 85),Z5157,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1994,Z6238,Z1994,Z1994⟩,⟨Z2985,(R (R Z7150 u37 37) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z377,Z4123,Z377,Z377⟩,⟨Z1351,Z5362,Z1351,Z1351⟩,⟨Z2191,(R (R (R Z6572 u37 37) u99 99) u101 101),Z2191,Z2191⟩,⟨Z3167,(R (R Z7324 u37 37) u101 101),Z3167,Z3167⟩⟩,⟨⟨(R Z640 u9 9),Z4753,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1499,Z5603,Z1499,Z1499⟩,⟨(R u48 Z2350 48),Z6844,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3388,(R (R Z7542 u37 37) u101 101),Z3388,Z3388⟩⟩,⟨⟨Z920,Z5002,Z920,Z920⟩,⟨(R u96 Z1648 96),Z5990,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z6996 u118 118),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3572,(R (R Z7745 u37 37) u101 101),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3848,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1193,Z5213,Z1193,Z1193⟩,⟨(R u48 Z2041 48),Z6310,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7208 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z478,Z4255,Z478,Z478⟩,⟨Z1383,Z5427,Z1383,Z1383⟩,⟨Z2225,(R (R Z6628 u37 37) u101 101),Z2225,Z2225⟩,⟨Z3232,(R (R Z7375 u37 37) u101 101),Z3232,Z3232⟩⟩,⟨⟨Z694,Z4800,Z694,Z694⟩,⟨(R u32 Z1531 32),Z5715,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R Z6864 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,Z7590,Z3436,Z3436⟩⟩,⟨⟨(R u115 Z971 115),Z5061,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R Z1735 u2 2) u50 50),Z6058,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2736,(R Z7017 u118 118),Z2736,Z2736⟩,⟨Z3641,(R (R (R Z7773 u37 37) u99 99) u101 101),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3706,(R (R (R Z7811 u37 37) u101 101) u118 118),(R u65 Z65 65)⟩,⟨(R Z1037 u116 116),Z5097,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1822,Z6120,Z1822,Z1822⟩,⟨(R Z2810 u51 51),Z7071,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z309,Z3874,Z309,Z309⟩,⟨(R u96 Z1244 96),Z5265,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z6410,Z2110,Z2110⟩,⟨(R Z3104 u116 116),(R (R Z7252 u74 74) u118 118),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z563 u67 67),Z4459,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1420 32),Z5469,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),(R (R Z6740 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7466 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z746,Z4863,Z746,Z746⟩,⟨(R u32 Z1579 32),Z5776,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2435 112),(R Z6916 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,Z7632,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z183,Z3763,Z183,Z183⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5138,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1942,(R Z6174 u74 74),Z1942,Z1942⟩,⟨(R (R Z2887 u116 116) u118 118),Z7135,(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨(R Z347 u67 67),Z4023,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1315,Z5309,Z1315,Z1315⟩,⟨Z2165,Z6524,Z2165,Z2165⟩,⟨Z3134,(R Z7275 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z618,Z4711,Z618,Z618⟩,⟨Z1466,Z5548,Z1466,Z1466⟩,⟨Z2318,Z6792,Z2318,Z2318⟩,⟨Z3337,Z7524,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4931,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z5871,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2478 112),Z6956,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3527,Z7715,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3821,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5173,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z2001 u37 37),Z6254,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7163 u118 118),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z382,Z4151,Z382,Z382⟩,⟨(R Z1357 u74 74),Z5375,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2201,(R (R Z6604 u37 37) u101 101),Z2201,Z2201⟩,⟨Z3182,(R Z7353 u99 99),Z3182,Z3182⟩⟩,⟨⟨(R Z665 u73 73),Z4760,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1508,Z5651,Z1508,Z1508⟩,⟨(R u48 Z2361 48),(R (R (R Z6848 u37 37) u99 99) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R Z7547 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5015,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),(R (R Z5998 u37 37) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u52 Z2647 52),Z7000,(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3613,Z7753,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z282,Z3854,Z282,Z282⟩,⟨Z1199,Z5230,Z1199,Z1199⟩,⟨(R u48 Z2048 48),(R (R Z6319 u37 37) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,(R (R Z7218 u74 74) u99 99),Z3035,Z3035⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4283,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1390,Z5433,Z1390,Z1390⟩,⟨Z2234,(R Z6688 u118 118),Z2234,Z2234⟩,⟨Z3236,(R (R Z7415 u37 37) u101 101),Z3236,Z3236⟩⟩,⟨⟨Z706,Z4807,Z706,Z706⟩,⟨(R u32 Z1535 32),Z5727,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),(R Z6875 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,Z7596,Z3446,Z3446⟩⟩,⟨⟨Z992,Z5065,Z992,Z992⟩,⟨Z1751,(R Z6066 u99 99),Z1751,Z1751⟩,⟨Z2748,(R Z7027 u118 118),Z2748,Z2748⟩,⟨Z3647,(R Z7781 u99 99),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3716,(R (R Z7815 u37 37) u101 101),(R Z87 u74 74)⟩,⟨(R Z1041 u116 116),Z5105,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 Z1838 52),(R Z6134 u99 99),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2821,Z7081,Z2821,Z2821⟩⟩,⟨⟨Z316,Z3879,Z316,Z316⟩,⟨Z1254,Z5272,Z1254,Z1254⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6432 u118 118),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3109,(R Z7256 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z569,Z4579,Z569,Z569⟩,⟨(R u32 Z1431 32),Z5499,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),(R Z6754 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3320,(R Z7480 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z761,Z4875,Z761,Z761⟩,⟨(R u96 Z1599 96),Z5813,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2457 48),Z6925,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3498,Z7693,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z187,Z3769,Z187,Z187⟩,⟨Z1095,Z5143,Z1095,Z1095⟩,⟨Z1963,(R Z6180 u74 74),Z1963,Z1963⟩,⟨Z2946,(R Z7141 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R Z352 u67 67),Z4059,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1327,Z5330,Z1327,Z1327⟩,⟨Z2176,(R (R Z6538 u37 37) u101 101),Z2176,Z2176⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7290 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z626,Z4731,Z626,Z626⟩,⟨(R u21 Z1480 21),Z5563,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2333,Z6808,Z2333,Z2333⟩,⟨Z3352,(R Z7532 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4956,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),Z5954,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2482 112),(R (R Z6984 u37 37) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3542,(R (R Z7736 u99 99) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3829,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u21 Z1160 21),Z5186,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2025 u99 99) u101 101),Z6278,(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩,⟨Z2999,Z7172,Z2999,Z2999⟩⟩,⟨⟨Z389,Z4171,Z389,Z389⟩,⟨Z1364,Z5394,Z1364,Z1364⟩,⟨Z2209,(R (R Z6616 u37 37) u101 101),Z2209,Z2209⟩,⟨Z3203,Z7360,Z3203,Z3203⟩⟩,⟨⟨(R Z670 u73 73),Z4769,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R Z1516 u85 85),Z5671,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2375 112),(R Z6853 u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3418,Z7564,Z3418,Z3418⟩⟩,⟨⟨Z936,Z5019,Z936,Z936⟩,⟨(R u96 Z1656 96),Z6022,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R Z7006 u99 99),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,⟨Z3617,Z7764,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z287,Z3858,Z287,Z287⟩,⟨(R u32 Z1210 32),Z5247,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),Z6342,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u115 Z3045 115),(R Z7224 u74 74),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z522,Z4307,Z522,Z522⟩,⟨Z1399,Z5437,Z1399,Z1399⟩,⟨(R Z2240 u99 99),(R Z6714 u74 74),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3258,(R Z7439 u118 118),Z3258,Z3258⟩⟩,⟨⟨Z721,Z4816,Z721,Z721⟩,⟨(R u96 Z1549 96),Z5738,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),Z6883,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,(R Z7602 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u52 Z999 52),Z5070,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6084 u118 118),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R Z2756 u50 50),Z7033,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3656,(R Z7793 u99 99),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3733,Z7830,Z160⟩,⟨(R u21 Z1050 21),Z5114,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z6140 u37 37) u101 101),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u115 Z2831 115),Z7105,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z328,Z3885,Z328,Z328⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5286,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2144,Z6440,Z2144,Z2144⟩,⟨Z3119,(R (R Z7263 u74 74) u99 99),Z3119,Z3119⟩⟩,⟨⟨Z588,Z4635,Z588,Z588⟩,⟨(R u96 Z1445 96),Z5511,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3324,(R (R Z7493 u37 37) u101 101),Z3324,Z3324⟩⟩,⟨⟨Z771,Z4906,Z771,Z771⟩,⟨(R u96 Z1603 96),Z5832,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2466 48),(R (R Z6938 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3505,(R Z7702 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3793,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1114,Z5147,Z1114,Z1114⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z6216 u74 74) u118 118),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7145 u37 37) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z365,Z4083,Z365,Z365⟩,⟨Z1338,Z5342,Z1338,Z1338⟩,⟨(R Z2186 u74 74),Z6566,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7311 u99 99),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z633,Z4742,Z633,Z633⟩,⟨Z1485,Z5582,Z1485,Z1485⟩,⟨(R Z2343 u101 101),(R (R Z6831 u37 37) u101 101),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3375,(R Z7537 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4981,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5966,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),Z6990,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3560,(R Z7740 u99 99),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z263,Z3842,Z263,Z263⟩,⟨Z1173,Z5198,Z1173,Z1173⟩,⟨(R u48 Z2032 48),Z6294,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3018,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z405,Z4211,Z405,Z405⟩,⟨Z1375,Z5416,Z1375,Z1375⟩,⟨Z2214,(R (R Z6624 u37 37) u101 101),Z2214,Z2214⟩,⟨(R Z3210 u118 118),(R (R Z7370 u37 37) u101 101),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z678,Z4778,Z678,Z678⟩,⟨(R u32 Z1520 32),Z5702,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),(R (R Z6859 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3430,(R (R Z7580 u37 37) u101 101),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5053,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6042,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z7012 u37 37) u101 101),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3632,Z7768,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z295,Z3864,Z295,Z295⟩,⟨(R u32 Z1219 32),Z5257,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z6362,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3055,(R (R (R Z7240 u37 37) u74 74) u101 101),Z3055,Z3055⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4363,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1405,Z5442,Z1405,Z1405⟩,⟨(R u48 Z2248 48),(R (R Z6723 u37 37) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,Z7449,Z3264,Z3264⟩⟩,⟨⟨Z736,Z4841,Z736,Z736⟩,⟨(R u96 Z1559 96),Z5746,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R Z6901 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,(R (R Z7609 u37 37) u101 101),Z3460,Z3460⟩⟩,⟨⟨Z1016,Z5077,Z1016,Z1016⟩,⟨(R Z1787 u3 3),Z6094,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2789,(R (R Z7044 u74 74) u99 99),Z2789,Z2789⟩,⟨Z3679,(R (R (R Z7798 u37 37) u101 101) u118 118),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3699,(R (R (R Z7808 u37 37) u101 101) u118 118),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1027,Z5092,Z1027,Z1027⟩,⟨Z1819,Z6110,Z1819,Z1819⟩,⟨Z2807,Z7058,Z2807,Z2807⟩⟩,⟨⟨Z300,Z3870,Z300,Z300⟩,⟨(R u96 Z1238 96),Z5262,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6394,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z3099 u116 116),(R (R Z7248 u74 74) u99 99),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4447,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨(R u48 Z2259 48),(R Z6731 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7463 u37 37) u101 101) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z741,Z4860,Z741,Z741⟩,⟨(R u32 Z1575 32),Z5760,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R Z6913 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3467,Z7616,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3760,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1058 21),Z5128,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R Z1870 u116 116),Z6162,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2841 52),(R (R Z7129 u37 37) u101 101),(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z340,Z3991,Z340,Z340⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5304,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2158,(R (R Z6502 u37 37) u101 101),Z2158,Z2158⟩,⟨(R Z3127 u57 57),(R (R (R Z7269 u37 37) u74 74) u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4679,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1456 96),Z5541,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2305,(R Z6784 u99 99),Z2305,Z2305⟩,⟨Z3331,(R (R Z7514 u37 37) u101 101),Z3331,Z3331⟩⟩,⟨⟨Z777,Z4926,Z777,Z777⟩,⟨(R u96 Z1608 96),Z5865,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2475 112),(R (R Z6951 u37 37) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3522,(R (R Z7709 u37 37) u101 101),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3810,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5160,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1996,Z6244,Z1996,Z1996⟩,⟨Z2988,(R (R Z7151 u37 37) u101 101),Z2988,Z2988⟩⟩,⟨⟨Z378,Z4131,Z378,Z378⟩,⟨(R Z1354 u74 74),Z5363,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2192,(R Z6586 u99 99),Z2192,Z2192⟩,⟨Z3175,Z7325,Z3175,Z3175⟩⟩,⟨⟨(R Z643 u9 9),Z4754,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1502,Z5624,Z1502,Z1502⟩,⟨(R u48 Z2351 48),Z6845,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,(R (R Z7543 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨Z923,Z5007,Z923,Z923⟩,⟨(R u96 Z1649 96),Z5992,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6997,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3578,(R (R Z7746 u37 37) u101 101),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z276,Z3849,Z276,Z276⟩,⟨(R Z1195 u85 85),Z5217,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2044 48),Z6311,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,(R Z7212 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4263,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1385,Z5429,Z1385,Z1385⟩,⟨Z2227,Z6640,Z2227,Z2227⟩,⟨Z3233,(R (R Z7376 u37 37) u101 101),Z3233,Z3233⟩⟩,⟨⟨Z695,Z4802,Z695,Z695⟩,⟨(R u32 Z1532 32),Z5720,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),Z6865,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,Z7593,Z3437,Z3437⟩⟩,⟨⟨(R u115 Z980 115),Z5062,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R Z1736 u2 2) u50 50),Z6062,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2742,Z7019,Z2742,Z2742⟩,⟨Z3642,(R (R (R Z7774 u37 37) u99 99) u101 101),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3708,(R (R Z7812 u37 37) u101 101),(R u65 Z67 65)⟩,⟨(R Z1038 u116 116),Z5100,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u52 Z1828 52),Z6126,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2813 u51 51),Z7072,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z310,Z3875,Z310,Z310⟩,⟨(R u96 Z1245 96),Z5266,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6414 u99 99),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3105,(R Z7253 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4463,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z5473,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),Z6744,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3317,(R (R Z7467 u37 37) u101 101),Z3317,Z3317⟩⟩,⟨⟨Z747,Z4867,Z747,Z747⟩,⟨(R u32 Z1580 32),Z5785,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2436 112),Z6917,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,(R Z7688 u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z184,Z3764,Z184,Z184⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5140,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1943,(R Z6175 u74 74),Z1943,Z1943⟩,⟨(R (R Z2888 u116 116) u118 118),Z7136,(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨(R Z348 u67 67),Z4035,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1316,Z5314,Z1316,Z1316⟩,⟨Z2167,Z6528,Z2167,Z2167⟩,⟨Z3141,(R Z7276 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z620,Z4715,Z620,Z620⟩,⟨(R u21 Z1474 21),Z5558,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2319 u37 37),(R (R Z6798 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3339,Z7528,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4932,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1631 32),Z5883,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2479 112),(R (R Z6963 u37 37) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3528,(R Z7723 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u118 118),Z5183,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2013,(R (R Z6262 u37 37) u101 101),Z2013,Z2013⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7165 u118 118),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z383,Z4155,Z383,Z383⟩,⟨(R Z1358 u74 74),Z5381,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2203,(R (R (R Z6610 u37 37) u101 101) u118 118),Z2203,Z2203⟩,⟨Z3184,(R (R Z7354 u37 37) u101 101),Z3184,Z3184⟩⟩,⟨⟨(R Z666 u73 73),Z4762,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1511,Z5658,Z1511,Z1511⟩,⟨(R u48 Z2362 48),(R Z6849 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,Z7549,Z3399,Z3399⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5016,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),(R (R Z6000 u37 37) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u52 Z2648 52),(R (R (R Z7001 u37 37) u99 99) u101 101),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3614,(R Z7759 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z283,Z3855,Z283,Z283⟩,⟨(R u32 Z1203 32),Z5236,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),(R (R Z6320 u37 37) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u115 Z3042 115),(R (R (R Z7219 u37 37) u74 74) u101 101),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z512,Z4291,Z512,Z512⟩,⟨Z1394,Z5434,Z1394,Z1394⟩,⟨(R Z2236 u99 99),Z6696,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3248,Z7421,Z3248,Z3248⟩⟩,⟨⟨(R Z718 u74 74),Z4808,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1546 96),Z5730,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),(R Z6877 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,(R (R (R Z7597 u37 37) u99 99) u101 101),Z3447,Z3447⟩⟩,⟨⟨(R u52 Z993 52),Z5067,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1756,(R (R Z6070 u37 37) u101 101),Z1756,Z1756⟩,⟨Z2749,(R Z7028 u118 118),Z2749,Z2749⟩,⟨Z3649,(R (R Z7787 u99 99) u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3719,(R (R Z7816 u37 37) u101 101),Z141⟩,⟨(R u21 Z1044 21),Z5106,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1840,(R (R Z6137 u37 37) u101 101),Z1840,Z1840⟩,⟨Z2822,(R (R Z7087 u37 37) u101 101),Z2822,Z2822⟩⟩,⟨⟨Z320,Z3880,Z320,Z320⟩,⟨Z1255,Z5277,Z1255,Z1255⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6434,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3113,(R (R (R (R Z7257 u37 37) u74 74) u99 99) u101 101),Z3113,Z3113⟩⟩,⟨⟨Z580,Z4583,Z580,Z580⟩,⟨(R u32 Z1432 32),Z5501,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),(R (R Z6755 u74 74) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3321,(R Z7481 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z765,Z4877,Z765,Z765⟩,⟨(R u96 Z1600 96),Z5815,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2458 48),(R Z6927 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,(R (R (R Z7697 u37 37) u99 99) u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3771,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u21 Z1101 21),Z5144,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1968,(R Z6182 u74 74),Z1968,Z1968⟩,⟨Z2958,(R Z7142 u99 99),Z2958,Z2958⟩⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,⟨Z1333,Z5332,Z1333,Z1333⟩,⟨Z2183,(R (R Z6540 u37 37) u101 101),Z2183,Z2183⟩,⟨(R Z3154 u121 121),(R Z7291 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z627,Z4733,Z627,Z627⟩,⟨Z1482,Z5565,Z1482,Z1482⟩,⟨Z2334,(R (R Z6810 u37 37) u101 101),Z2334,Z2334⟩,⟨Z3357,(R (R Z7534 u99 99) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4957,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1640 32),Z5958,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2483 112),Z6985,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3553,(R Z7737 u99 99),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u21 Z1161 21),Z5189,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2027 u101 101),Z6284,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z3005,(R Z7175 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z400,Z4179,Z400,Z400⟩,⟨Z1371,Z5405,Z1371,Z1371⟩,⟨Z2210,(R (R Z6618 u37 37) u101 101),Z2210,Z2210⟩,⟨(R Z3205 u118 118),Z7361,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z671,Z4773,Z671,Z671⟩,⟨(R Z1517 u85 85),Z5679,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2376 112),(R Z6854 u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3420,Z7566,Z3420,Z3420⟩⟩,⟨⟨Z941,Z5020,Z941,Z941⟩,⟨(R u96 Z1657 96),Z6030,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),(R Z7008 u99 99),(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,⟨Z3618,Z7765,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z288,Z3860,Z288,Z288⟩,⟨(R u32 Z1215 32),Z5250,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z6344,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3048 u121 121),(R Z7225 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z531,Z4335,Z531,Z531⟩,⟨Z1400,Z5438,Z1400,Z1400⟩,⟨Z2242,Z6720,Z2242,Z2242⟩,⟨Z3260,(R Z7444 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R Z723 u74 74),Z4817,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1556 96),Z5743,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),Z6891,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,(R Z7603 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z1001,Z5071,Z1001,Z1001⟩,⟨(R (R Z1762 u97 97) u114 114),Z6086,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R Z2757 u50 50),Z7035,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3672,(R Z7794 u99 99),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3735,Z7831,Z161⟩,⟨(R u21 Z1051 21),Z5116,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1866 u99 99),Z6142,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u115 Z2832 115),Z7118,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z329,Z3886,Z329,Z329⟩,⟨Z1281,Z5287,Z1281,Z1281⟩,⟨Z2145,Z6444,Z2145,Z2145⟩,⟨Z3120,(R (R Z7264 u74 74) u99 99),Z3120,Z3120⟩⟩,⟨⟨Z590,Z4639,Z590,Z590⟩,⟨(R u96 Z1446 96),Z5524,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),(R Z6763 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3325,Z7494,Z3325,Z3325⟩⟩,⟨⟨Z772,Z4910,Z772,Z772⟩,⟨(R u96 Z1604 96),Z5849,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),Z6939,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3506,(R Z7704 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3794,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1121,Z5148,Z1121,Z1121⟩,⟨(R Z1976 u118 118),(R Z6224 u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7147 u37 37) u101 101) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z366,Z4107,Z366,Z366⟩,⟨Z1340,Z5353,Z1340,Z1340⟩,⟨(R Z2187 u74 74),(R (R (R Z6569 u37 37) u99 99) u101 101),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3158,(R (R Z7312 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨Z634,Z4743,Z634,Z634⟩,⟨(R u21 Z1486 21),Z5583,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2345 u101 101),(R Z6839 u99 99),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3378,(R Z7538 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4992,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5970,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2500 49),(R Z6992 u99 99),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3561,(R (R Z7741 u37 37) u101 101),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z267,Z3843,Z267,Z267⟩,⟨Z1180,Z5203,Z1180,Z1180⟩,⟨(R u48 Z2035 48),Z6298,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7205 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4235,Z471,Z471⟩,⟨Z1376,Z5418,Z1376,Z1376⟩,⟨Z2215,(R (R Z6625 u37 37) u101 101),Z2215,Z2215⟩,⟨Z3211,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z679,Z4779,Z679,Z679⟩,⟨(R u32 Z1521 32),Z5704,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2386 112),(R (R Z6860 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3432,Z7586,Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5058,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6046,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2692 49),(R (R Z7013 u37 37) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3633,(R (R (R Z7769 u37 37) u99 99) u101 101),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z296,Z3866,Z296,Z296⟩,⟨(R u32 Z1221 32),Z5258,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R Z6366 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u52 Z3066 52),(R Z7241 u74 74),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z544,Z4415,Z544,Z544⟩,⟨Z1406,Z5453,Z1406,Z1406⟩,⟨(R u48 Z2249 48),Z6724,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7451,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z737,Z4843,Z737,Z737⟩,⟨(R u96 Z1560 96),Z5748,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R Z6903 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,(R (R Z7610 u37 37) u101 101),Z3462,Z3462⟩⟩,⟨⟨Z1017,Z5078,Z1017,Z1017⟩,⟨(R (R Z1788 u3 3) u51 51),Z6100,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2795,(R (R (R Z7045 u37 37) u74 74) u101 101),Z2795,Z2795⟩,⟨Z3680,(R (R Z7799 u37 37) u101 101),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30221 ok30221)

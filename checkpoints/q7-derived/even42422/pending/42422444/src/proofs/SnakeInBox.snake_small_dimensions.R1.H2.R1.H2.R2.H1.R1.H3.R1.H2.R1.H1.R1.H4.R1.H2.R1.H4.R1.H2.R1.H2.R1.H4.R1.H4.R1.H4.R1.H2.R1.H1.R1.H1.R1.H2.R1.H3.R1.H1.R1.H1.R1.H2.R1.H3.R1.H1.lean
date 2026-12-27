import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35395 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 135250937036836) (lf 90117)) (node (lf 11745419407) (lf 6715371534432717832222) (lf 11745419407) (lf 11745419407)) (node (lf 44535523139655) (lf 141296639623180) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827109511223) (lf 9127690248) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43433863667727) (lf 1144026463994478627) (lf 1108013059601662002) (lf 43433863667727)) (node (lf 135252682399910) (lf 9372026940224896368670) (lf 135252682399910) (lf 135252682399910)) (node (lf 135804653068487) (lf 1157532867380150308) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732019261) (lf 891789699281633292) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10404224882845128286218) (lf 7600770210677578252312) (lf 9224480033421971603530) (lf 10404224882845128286218)) (node (lf 12819325103) (lf 7896107279136445759534) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 1126007669787672644) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 107761669537806) (lf 3490065) (lf 3490065))) (node (node (lf 127005875364007) (lf 9371846792941266337816) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 9371909871923351961676) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598065704) (lf 639585917232857096) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408193) (lf 1126008766681628698) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 8560181054193896308774) (lf 22541666230281)) (node (lf 11879702673) (lf 7379481342685233922078) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728590) (lf 1157559254048997388) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9372063017957968363734) (lf 78074720927756) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 82209907429036952849072140) (lf 6715326490739862650896) (lf 111063828348996) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 8855247895680004816936) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 882796797234806822) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 1107962482066817036) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 990895282853224588) (lf 7822176175558769311768) (lf 137455463252086) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 9372080995515052818484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 17248632906) (lf 17114587351) (lf 17114587351)) (node (lf 3293467) (lf 9076842997451894620174) (lf 3293467) (lf 3293467))) (node (node (lf 89464347826477860678565896) (lf 6346391615862070296604) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 9372081013107238862932) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255266891) (lf 1107960283042889736) (lf 8255266891) (lf 8255266891)) (node (lf 3342663) (lf 16509747226) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033271307) (lf 3506557) (lf 11140956198) (lf 5033271307)) (node (lf 64325524299827) (lf 9371765731446508404766) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948557) (lf 17248141326) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554777) (lf 8560027917512914272268) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1745077) (lf 9150404794865009737744) (lf 9224480030123436720196) (lf 1745077)) (node (lf 1548349) (lf 7822320299542938452008) (lf 1548349) (lf 1548349)) (node (lf 8255135819) (lf 1157562554328760358) (lf 8255135819) (lf 8255135819)) (node (lf 3187075) (lf 1098956382188814350) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 7527055291976643887128) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 9150548930943806783542) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 134151224066156) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 1044925280483049498) (lf 3326245) (lf 3326245))) (node (node (lf 6789194545579406164104) (lf 7600815248872875294748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 58829979607051) (lf 141303753916449) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161131920359472) (lf 891787497708077064) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3162451) (lf 1044925280483164196) (lf 3162451) (lf 3162451)))) (node (node (node (lf 112711552966797) (lf 1116971880478433296) (lf 909835981346619442) (lf 112711552966797)) (node (lf 7986421815) (lf 9371846796239801221150) (lf 7986421815) (lf 7986421815)) (node (lf 134704738771141) (lf 127554154201114) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243630651) (lf 891789696731332620) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 5972893705) (lf 6420169582758764707864) (lf 9076897071433748742214) (lf 5972893705)) (node (lf 12685058205) (lf 9372080988917983051816) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 141303619682354) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 9002758783581515202574) (lf 3383707) (lf 3383707))) (node (node (lf 10773132748219717271556) (lf 7822239225953552613400) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 1982694) (lf 1157562559697469558) (lf 1982694) (lf 1982694)) (node (lf 3359023) (lf 127550328553498) (lf 3359023) (lf 3359023))) (node (node (lf 11879686285) (lf 7896107269240841109532) (lf 11879686285) (lf 11879686285)) (node (lf 59928551710733) (lf 1157533965012746248) (lf 59928551710733) (lf 59928551710733)) (node (lf 1675407239156768820) (lf 891787500258377736) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3490145) (lf 9002902910864219226148) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 2483101701) (lf 3506545) (lf 891803990382493734) (lf 2483101701)) (node (lf 3288719405) (lf 7600815249972386922526) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720623686) (lf 747686058225090572) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1684412239320891446) (lf 134149546344456) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 113810124972175) (lf 5829855753602429288464) (lf 16375513138) (lf 113810124972175)) (node (lf 8120639543) (lf 6641611585233067819048) (lf 8120639543) (lf 8120639543)) (node (lf 135254427492550) (lf 1157552658589745188) (lf 135254427492550) (lf 135254427492550)) (node (lf 114852675792889672658288700) (lf 9224263826554996965388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404369013426501148682) (lf 8855148807692109463576) (lf 135255500439656) (lf 10404369013426501148682)) (node (lf 12819292319) (lf 8855401021365870575662) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 1157552660871446598) (lf 8523604059) (lf 8523604059)) (node (lf 3277079) (lf 8560181040999756775438) (lf 3277079) (lf 3277079))) (node (node (lf 126456052383911) (lf 8043708241229526974488) (lf 126456052383911) (lf 126456052383911)) (node (lf 44535120453641) (lf 9372026965513663807564) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 8559928836122088685576) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522881) (lf 1098989367538040858) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205152083120300036) (lf 3506553) (lf 9076689888258703278118) (lf 9740205152083120300036)) (node (lf 16174686381) (lf 6862999530218191224862) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 738678859104550926) (lf 5436465225) (lf 5436465225)) (node (lf 9372063017957162926262) (lf 76969169600524) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 97316511015049) (lf 7600770206279531741200) (lf 127556503011396) (lf 97316511015049)) (node (lf 1531963) (lf 7822239234749645635624) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 1044926383820439590) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118423230) (lf 137448349712396) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 6375596059) (lf 9150341748868272947224) (lf 6375596059) (lf 6375596059)) (node (lf 1564833) (lf 7896107283534492270646) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 127554154233960) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 1107963581578444814) (lf 3440925) (lf 3440925))) (node (node (lf 128104447402149) (lf 7379409283991684235292) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 9372026971011221946454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792478797) (lf 7453223270889304653832) (lf 68726792478797) (lf 68726792478797)) (node (lf 3539273) (lf 1126035154961088538) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9814001127880497659915) (lf 3408255) (lf 137450094542886) (lf 9814001127880497659915)) (node (lf 11363716799950966136882) (lf 7896044219945569435678) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6107619413) (lf 90170758299674) (lf 6107619413) (lf 6107619413)) (node (lf 9445854497302812360888) (lf 9076536751577721241612) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14295670941) (lf 9371864802941729341456) (lf 9002920943954426413126) (lf 14295670941)) (node (lf 8389107771) (lf 9298059825442386935848) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 111055640870945) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 7231862345302922264590) (lf 3252619) (lf 3252619))) (node (node (lf 270353) (lf 8043564126041450856472) (lf 270353) (lf 270353)) (node (lf 46734412128261) (lf 9298140897932261146678) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810641) (lf 137449758998636) (lf 1810641) (lf 1810641)) (node (lf 3260711) (lf 1125990074983677978) (lf 3260711) (lf 3260711))) (node (node (lf 8560118009301034123400) (lf 8043591149838238384156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12175328519691929477130) (lf 725157614459142152) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1153054011328954544) (lf 9127215112) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3293523) (lf 1107975676205875236) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112161730035853) (lf 1144000075715076124) (lf 1098987168514752562) (lf 112161730035853)) (node (lf 65424633258023) (lf 7896134291938117009438) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416773) (lf 1318938) (lf 16443416773) (lf 16443416773)) (node (lf 13946306041455445753914) (lf 9395650572) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 119309428007049) (lf 7600761203478323494936) (lf 127556905664586) (lf 119309428007049)) (node (lf 16980091037) (lf 9371846803936382615596) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 141304022384690) (lf 8389369933) (lf 8389369933)) (node (lf 3391755) (lf 891790796242960398) (lf 3391755) (lf 3391755))) (node (node (lf 11544101029) (lf 9150404799263056248856) (lf 11544101029) (lf 11544101029)) (node (lf 179226167279687) (lf 9371927876426256826426) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577781959) (lf 630578717978099720) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 135247849472026) (lf 3227955) (lf 3227955))) (node (node (lf 97318390243469) (lf 9371864809538799108124) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 88519813726216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 134706483601589) (lf 9224263824355973709832) (lf 134706483601589) (lf 134706483601589)) (node (lf 3195235) (lf 111061680865316) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 4630814725) (lf 3309941) (lf 11140481062) (lf 4630814725)) (node (lf 3288703017) (lf 9150341752166807830558) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 891801246301208588) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672231) (lf 9224479997138087886856) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 113260302041231) (lf 7895891089861657165840) (lf 1126034055449444402) (lf 113260302041231)) (node (lf 8120639529) (lf 7895990182247599030312) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 17248321572) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 9076707888363561631756) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569883) (lf 6346436649659320827928) (lf 16375513196) (lf 51131384569883)) (node (lf 17114325151) (lf 9372080992216517935150) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 17248600134) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 9076689875064563744782) (lf 3408153) (lf 3408153))) (node (node (lf 31338833174565) (lf 7896161310237346398232) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 8855401038958056620110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 747672307484540936) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260741) (lf 1099005860212703258) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 111061815083046) (lf 110512261243017)) (node (lf 11289668611578937106466) (lf 8043591150937750011934) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965257) (lf 882794047180668942) (lf 7583965257) (lf 7583965257)) (node (lf 66528440393817) (lf 76973061914636) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7674638256168252850316) (lf 6715371526736136437776) (lf 13154222148) (lf 7674638256168252850316)) (node (lf 67624193450035) (lf 9371765736944066543656) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368537) (lf 141298385125414) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 747675606019424270) (lf 1056893) (lf 1056893))) (node (node (lf 6375858207) (lf 7379472332187444281368) (lf 6375858207) (lf 6375858207)) (node (lf 1548449) (lf 9371864823832450269238) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 1099005863232700520) (lf 761937) (lf 761937)) (node (lf 3408159) (lf 137448483930126) (lf 3408159) (lf 3408159))) (node (node (lf 128105521160359) (lf 8043492070646436053020) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 9298239996915272777818) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 9224110701968642834440) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260747) (lf 7453232293481722200100) (lf 3260747) (lf 3260747)))) (node (node (node (lf 24740957921293) (lf 702640709056036880) (lf 891820483057057842) (lf 24740957921293)) (node (lf 16443187381) (lf 9297996769550045495326) (lf 16443187381) (lf 16443187381)) (node (lf 22683533398) (lf 141298384551962) (lf 22683533398) (lf 22683533398)) (node (lf 2056315) (lf 7305658327697637818380) (lf 2056315) (lf 2056315))) (node (node (lf 5838921753) (lf 9150512881256066826256) (lf 9003056051943247773766) (lf 5838921753)) (node (lf 4094009373) (lf 7896134297435675148328) (lf 4094009373) (lf 4094009373)) (node (lf 122060556427466) (lf 127554154201138) (lf 122060556427466) (lf 122060556427466)) (node (lf 3318163) (lf 90169483231246) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 6715425574329711493144) (lf 1319057) (lf 1319057)) (node (lf 1459212463588810756) (lf 9372080996614564446262) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105561) (lf 16510099574) (lf 2105561) (lf 2105561)) (node (lf 3457321) (lf 1044926379994693658) (lf 3457321) (lf 3457321))) (node (node (lf 1425580) (lf 9371765730346996776988) (lf 1425580) (lf 1425580)) (node (lf 13826097355) (lf 738678858701897736) (lf 13826097355) (lf 13826097355)) (node (lf 16846348531) (lf 7453367386077380771848) (lf 16846348531) (lf 16846348531)) (node (lf 3539285) (lf 8560172045895129923620) (lf 3539285) (lf 3539285)))) (node (node (node (lf 25839664226315) (lf 963857187447529502) (lf 111057922768946) (lf 25839664226315)) (node (lf 7986405415) (lf 8043744273325080887326) (lf 7986405415) (lf 7986405415)) (node (lf 729175) (lf 135250735710234) (lf 729175) (lf 729175)) (node (lf 138005018534075) (lf 7305793435686459179020) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 50029859676187) (lf 6198817661073102192664) (lf 1098989367538319434) (lf 50029859676187)) (node (lf 8523341883) (lf 8043735273822407524396) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 1044942874347372612) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 9529868302) (lf 3211535) (lf 3211535))) (node (node (lf 30239724216359) (lf 7600896311467144855576) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 8855401035659521736776) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 1044942872669356058) (lf 3391797) (lf 3391797))) (node (node (lf 26941189316623) (lf 9150566931048665137180) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1098966828892192776) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664330421) (lf 9002920909869565952008) (lf 139104664330421) (lf 139104664330421)) (node (lf 3342691) (lf 1044925280752042020) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 40133315338245) (lf 3277175) (lf 882796793678037030) (lf 40133315338245)) (node (lf 7583703081) (lf 8043555122140730982430) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 141296640294924) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905775308983) (lf 7231763265011608305676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1187857) (lf 8043483056850111528976) (lf 9002902928456405270596) (lf 1187857)) (node (lf 12416639129) (lf 7600869298665473605672) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 1125990077601628196) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893577470014) (lf 9076842996352382992396) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 85837127663781805736280076) (lf 6862945483724127797272) (lf 1126034055449444460) (lf 85837127663781805736280076)) (node (lf 516145) (lf 9371864822732938641460) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 1044946175029739594) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 9002920913168100835342) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241161) (lf 9371927857734559154200) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 9372026966613175435342) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129196200) (lf 1044909887320178696) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3211591) (lf 134148204101658) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109962438312073) (lf 3391869) (lf 1044926380263669798) (lf 109962438312073)) (node (lf 1482805) (lf 7896026205547059920926) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 1044923633766301710) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950812216) (lf 6125057699778824273932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1482905) (lf 7895990169053459496976) (lf 134153572876356) (lf 1482905)) (node (lf 11585104751533025091610) (lf 7896044225443127574568) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1794139) (lf 1157559255793827878) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 909805195020681230) (lf 2105597) (lf 2105597))) (node (node (lf 122056529404046) (lf 6641611576436974796824) (lf 122056529404046) (lf 122056529404046)) (node (lf 2105529) (lf 9150539923744552026166) (lf 2105529) (lf 2105529)) (node (lf 729121) (lf 1126027460996972648) (lf 729121) (lf 729121)) (node (lf 3178789) (lf 747687700647411738) (lf 3178789) (lf 3178789))) (node (node (lf 101716168319113) (lf 9371657643955939688476) (lf 101716168319113) (lf 101716168319113)) (node (lf 50032947060747) (lf 9372081032898448162936) (lf 50032947060747) (lf 50032947060747)) (node (lf 1974385) (lf 747672312182259720) (lf 1974385) (lf 1974385)) (node (lf 3490125) (lf 9224119724561060380708) (lf 3490125) (lf 3490125)))) (node (node (node (lf 81000834017446539126980612) (lf 900799095143424016) (lf 13153894450) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 6241820741) (lf 141300398063642) (lf 6241820741) (lf 6241820741)) (node (lf 68727732002907) (lf 91268860657676) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 152837888065560) (lf 9298275985030361579536) (lf 1107994367904022598) (lf 152837888065560)) (node (lf 12685107373) (lf 8855401018067335692328) (lf 12685107373) (lf 12685107373)) (node (lf 137453853434058) (lf 17247862834) (lf 137453853434058) (lf 137453853434058)) (node (lf 3449251) (lf 7231871352502177021966) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 6863008534118911098904) (lf 1351717) (lf 1351717)) (node (lf 116561924391109) (lf 8043708259921224646714) (lf 116561924391109) (lf 116561924391109)) (node (lf 9445732885817342951584) (lf 1108019659557224564) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391789) (lf 1125991174495322138) (lf 3391789) (lf 3391789))) (node (node (lf 59926403915789) (lf 8855274910680699322396) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 882794046778015752) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867061) (lf 9002893888271801679880) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375457) (lf 7453376408669798318116) (lf 3375457) (lf 3375457)))) (node (node (node (lf 43433863553039) (lf 963865983540641827) (lf 1126010965704917042) (lf 43433863553039)) (node (lf 1107989974287311014) (lf 9150566932148176764958) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 974935) (lf 90170758414372) (lf 974935) (lf 974935)) (node (lf 1135045111048782010) (lf 9076680866765797359628) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 32437673615371) (lf 6715326495137909162008) (lf 135253487173706) (lf 32437673615371)) (node (lf 4228243487) (lf 9298140892434703007788) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 13154656324) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 7305793436785970806798) (lf 3375377) (lf 3375377))) (node (node (lf 1324087979945549858) (lf 7822320290746845429784) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 126457663258823) (lf 9372062992111659581512) (lf 126457663258823) (lf 126457663258823)) (node (lf 66527500509225) (lf 9076428662987640897544) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 108858899480602) (lf 3506491) (lf 3506491))) (node (node (lf 1360121175547961358) (lf 9372080982320913285148) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8117504253868195217548) (lf 1157562552315494408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135041812513849524) (lf 127552476479496) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3342697) (lf 1098968476817391652) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 137449960325156) (lf 286725)) (node (lf 12819226767) (lf 6862945487022662680606) (lf 12819226767) (lf 12819226767)) (node (lf 44535523139599) (lf 738678858970333196) (lf 44535523139599) (lf 44535523139599)) (node (lf 66528440148023) (lf 1098953083654602760) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9961448981879765196810) (lf 1135024762163740707) (lf 1126027458379579442) (lf 9961448981879765196810)) (node (lf 1515577) (lf 9372080983420424912926) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101254) (lf 891802896977936420) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727329366109) (lf 108861046964236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404368998033204142090) (lf 7822131139562495524888) (lf 15570141288) (lf 10404368998033204142090)) (node (lf 12819325087) (lf 9371864819434403758126) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1157562556342026308) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 9002893891570336563214) (lf 3522833) (lf 3522833))) (node (node (lf 100067236446375) (lf 9371864807339775852568) (lf 100067236446375) (lf 100067236446375)) (node (lf 48933166964805) (lf 8855419052257054507084) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789404873) (lf 7231763262812585050120) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440961) (lf 1044946171204288538) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 891803992932794406) (lf 40133852274697)) (node (lf 16174686383) (lf 7895990176750040891422) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378695822) (lf 1107974028415385612) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9372063017957968363702) (lf 9224011624975863758860) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 82209907429036952849072136) (lf 6862900443329807499280) (lf 9002920942854914785348) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 9150395800859894513704) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 891803996489564198) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 1125976880844734476) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1302559) (lf 7895963151853741735960) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 8043618185729653817398) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 1107996569813041226) (lf 14967038111) (lf 14967038111)) (node (lf 3326235) (lf 9224416950041839468558) (lf 3326235) (lf 3326235))) (node (node (lf 97318121824421) (lf 6641539521041959993372) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 9298140915524447191126) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 1125974681820807176) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424585) (lf 16778215450) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1812062219) (lf 3539325) (lf 1107976775717978150) (lf 1812062219)) (node (lf 64324987412517) (lf 7379535385880762466334) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 1098966829294845966) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554745) (lf 738667311950757900) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12147990681) (lf 9371765723749927010320) (lf 8560199086184591867974) (lf 12147990681)) (node (lf 4094124085) (lf 7896107275837910876200) (lf 4094124085) (lf 4094124085)) (node (lf 6107521051) (lf 107762944606258) (lf 6107521051) (lf 6107521051)) (node (lf 3195139) (lf 1107963581577773070) (lf 3195139) (lf 3195139))) (node (node (lf 270367) (lf 7600842268271616311320) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 9298122883533751631926) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 141303619682412) (lf 2105567) (lf 2105567)) (node (lf 3162407) (lf 90167201529882) (lf 3162407) (lf 3162407))) (node (node (lf 8560118009301034123428) (lf 8043537106642709839900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12175328519692063703115) (lf 141304022384673) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 111225898279994892218925104) (lf 909801896485994504) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3195219) (lf 90167201644580) (lf 3195219) (lf 3195219)))) (node (node (node (lf 94568470151309) (lf 1134986279256350736) (lf 1044943972181000242) (lf 94568470151309)) (node (lf 4228309043) (lf 7896125284738862252062) (lf 4228309043) (lf 4228309043)) (node (lf 14564368581) (lf 141302814277658) (lf 14564368581) (lf 14564368581)) (node (lf 69827243499579) (lf 909804095509250060) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10330573028833030774792) (lf 6715317487938654404632) (lf 9224471024023693590598) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 9371756731943835041836) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 135250735710258) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 9076545759876487626766) (lf 3178761) (lf 3178761))) (node (node (lf 10773132750418740527108) (lf 7896026202248525037592) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468220762757857351) (lf 8855419042361449857082) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16577798375) (lf 5239505895649074839560) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 7248166938) (lf 3457327) (lf 3457327))) (node (node (lf 12684992677) (lf 8043681221830785957916) (lf 12684992677) (lf 12684992677)) (node (lf 44535388872717) (lf 909815644542287880) (lf 44535388872717) (lf 44535388872717)) (node (lf 1675405039931916340) (lf 108860778528776) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3514795) (lf 9076689887159191650340) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 4630585349) (lf 3539313) (lf 909818389160411174) (lf 4630585349)) (node (lf 3288719401) (lf 7822176178857304195102) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720623630) (lf 88520081686540) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1684415537855774774) (lf 135249057988616) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 113811198713999) (lf 6198790635077291409424) (lf 16509747250) (lf 113811198713999)) (node (lf 3825639449) (lf 6715398561528040243240) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101254) (lf 141298250907684) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792889672121417788) (lf 8560199054298754662412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 9150296712871999160344) (lf 137454523727976) (lf 1286173)) (node (lf 17114325175) (lf 9150548926545760272430) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 108862456561734) (lf 6376087583) (lf 6376087583)) (node (lf 3293463) (lf 891790798793261070) (lf 3293463) (lf 3293463))) (node (node (lf 126456052433063) (lf 9150512885654113337368) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259986953) (lf 9372062994310682837068) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 639585921125171208) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 1107996566926999578) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 9224263840848648126502) (lf 92919001391241)) (node (lf 11879653521) (lf 7379508364282998194206) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 747686058359308302) (lf 7583965263) (lf 7583965263)) (node (lf 9372058511608756486326) (lf 882782497342177292) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 114908697059465) (lf 7895918111459421437968) (lf 9003056050843736145988) (lf 114908697059465)) (node (lf 33539064487963) (lf 7896026211044618059816) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 1044926381672955942) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708849987774) (lf 9076897039547911536652) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 52228882915343) (lf 9297915701458217795608) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 9371846809433940754486) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 141302814310504) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 1125977980356362254) (lf 3473693) (lf 3473693))) (node (node (lf 97318121824393) (lf 7526983236581629083676) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 9298276023513268551766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792478765) (lf 738665112927502344) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162443) (lf 747687701452734500) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155085) (lf 3473791) (lf 9076897053841562697766) (lf 1155085)) (node (lf 11363716799950966136868) (lf 8043618172535514284062) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823505596500) (lf 90168610816026) (lf 185823505596500) (lf 185823505596500)) (node (lf 9445854497302812229816) (lf 9224110704167666089996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116560313417880) (lf 7896134284241535614992) (lf 9076707920249398837318) (lf 116560313417880)) (node (lf 4094074925) (lf 9371846801737359360040) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 111061479538738) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260675) (lf 7305649321597894688782) (lf 3260675) (lf 3260675))) (node (node (lf 1319071) (lf 9150368770466037219352) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 9372026953419035902006) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 141304022384748) (lf 2105565) (lf 2105565)) (node (lf 3309863) (lf 882796790993436698) (lf 3309863) (lf 3309863))) (node (node (lf 8560118009301034107016) (lf 6863008536317934354460) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12175328519692063694858) (lf 74769005494280) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1153054011328954544) (lf 1098953083654127624) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3342675) (lf 1125990074983792676) (lf 3342675) (lf 3342675)))) (node (node (node (lf 918828892453732493) (lf 783713199668355102) (lf 1107994367903711282) (lf 918828892453732493)) (node (lf 7986405427) (lf 8043708244528061857822) (lf 7986405427) (lf 7986405427)) (node (lf 1098999269854716100) (lf 2105370) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13946297033705294348346) (lf 1098955282677383180) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 972878685320454280) (lf 7895909108658213191704) (lf 9076843030437243453514) (lf 972878685320454280)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1157533969039278148) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 909805195020877838) (lf 3178765) (lf 3178765))) (node (node (lf 12080971941) (lf 9297978751853001097240) (lf 12080971941) (lf 12080971941)) (node (lf 179226167328839) (lf 9372026955618059157562) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577781927) (lf 7231754255613330292744) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 137447141163034) (lf 3277107) (lf 3277107))) (node (node (lf 103915460010125) (lf 8043735265026314502172) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 141296371859464) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104933028053) (lf 8560199052099731406856) (lf 139104933028053) (lf 139104933028053)) (node (lf 3228003) (lf 9002920925262728740900) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1122313) (lf 3342709) (lf 7305793449980110340134) (lf 1122313)) (node (lf 3288702993) (lf 6862963501421172195358) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 1044923633632083980) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204444672215) (lf 639588114645499916) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113261375783055) (lf 9371630615761105649680) (lf 7453376426261984362564) (lf 113261375783055)) (node (lf 8120639513) (lf 9150368779262130241576) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 1098968479837356068) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606779068) (lf 9224281840953506480140) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10478020867438799962124) (lf 6420223625954293252120) (lf 16509747308) (lf 10478020867438799962124)) (node (lf 9371806279240076607646) (lf 7896026217641687826484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6375989279) (lf 1098987171535028294) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 8560199055398266290190) (lf 3424537) (lf 3424537))) (node (node (lf 22542605918217) (lf 8855401009271242670104) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 9150548944137946316878) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621465800) (lf 74770146344968) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3293509) (lf 1108013059601661978) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92369178460297) (lf 3277179) (lf 9002920926362240368678) (lf 92369178460297)) (node (lf 1378131176279400482) (lf 6863008537417445982238) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436416017) (lf 1157532865903755278) (lf 5436416017) (lf 5436416017)) (node (lf 66528440295481) (lf 9395453964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7674638256168252850312) (lf 7895963147455695224848) (lf 1098986069003436100) (lf 7674638256168252850312)) (node (lf 67623924949019) (lf 7379535391378320605224) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 11141390374) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 78068681228302) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798350) (lf 7600833261072361553944) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 7896134305132256542774) (lf 2105533) (lf 2105533)) (node (lf 1056861) (lf 1157559260223012968) (lf 1056861) (lf 1056861)) (node (lf 3440927) (lf 9076897040647423164430) (lf 3440927) (lf 3440927))) (node (node (lf 128104447402121) (lf 8855148809891132719132) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 9372026973210245202010) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 7231871349203642138632) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293515) (lf 8560036937906308562980) (lf 3293515) (lf 3293515)))) (node (node (node (lf 42333143965709) (lf 711647908310794256) (lf 909834881834975282) (lf 42333143965709)) (node (lf 12685058213) (lf 9371783745845017919518) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 10804936730) (lf 1744981) (lf 1744981)) (node (lf 69827377979499) (lf 7453232280287582666764) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 5838921759) (lf 9371909838938003128336) (lf 9076843028238220197958) (lf 5838921759)) (node (lf 8389107757) (lf 9150512894450206359592) (lf 8389107757) (lf 8389107757)) (node (lf 137453853442267) (lf 127552006717490) (lf 137453853442267) (lf 137453853442267)) (node (lf 3326211) (lf 9076536752677232869390) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 7379508360984463310872) (lf 303139) (lf 303139)) (node (lf 1459212463857246212) (lf 8043681238323460374586) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777825) (lf 17248993398) (lf 1777825) (lf 1777825)) (node (lf 3506473) (lf 91266713174042) (lf 3506473) (lf 3506473))) (node (node (lf 1523884) (lf 7822257242551085383708) (lf 1523884) (lf 1523884)) (node (lf 14631403723) (lf 747686057956655112) (lf 14631403723) (lf 14631403723)) (node (lf 137455464251635) (lf 8560172030501967134728) (lf 137455464251635) (lf 137455464251635)) (node (lf 3359067) (lf 107763145932836) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43431850270731) (lf 1080950779503992862) (lf 13556596786) (lf 43431850270731)) (node (lf 135802102669479) (lf 8855401012569777553438) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054855) (lf 141303753916442) (lf 6376054855) (lf 6376054855)) (node (lf 1144052860663513306) (lf 7453367388276404027404) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 32437539397643) (lf 6346391613663047041048) (lf 1107996566927278154) (lf 32437539397643)) (node (lf 4228309039) (lf 9371900847131911159852) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 1157552660737228868) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 1098956382189010958) (lf 3244303) (lf 3244303))) (node (node (lf 10846928735012546469922) (lf 7896044216647034552344) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127008023109831) (lf 9150548940839411433544) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 630578721870413832) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 13153894426) (lf 3424565) (lf 3424565))) (node (node (lf 34637770711055) (lf 9298140883638609985564) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849485) (lf 1157559253780561928) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135043461982863572) (lf 9076707886164538376200) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3178857) (lf 127554355527716) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 22541666164741) (lf 3309943) (lf 107763280150566) (lf 22541666164741)) (node (lf 7583703057) (lf 9371720695450234617886) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378728646) (lf 10805673996) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 135805995245751) (lf 7305550241306580729868) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9346855575561) (lf 9371648630159615164432) (lf 9076689904751377694788) (lf 9346855575561)) (node (lf 16711622839) (lf 7822230227550390878248) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 1157562554194542628) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 9224416948942327840780) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10478164998020239958028) (lf 7379454317788934766616) (lf 1126035154961088620) (lf 10478164998020239958028)) (node (lf 1056831) (lf 8855419039062914973748) (lf 1056831) (lf 1056831)) (node (lf 17114587355) (lf 111061479817290) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 9076707889463073259534) (lf 3195163) (lf 3195163))) (node (node (lf 57727112224777) (lf 9372026936926361485336) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 9372081009808703979598) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621220008) (lf 74774038659080) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227975) (lf 135247849947162) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 127554489745446) (lf 900812294652559497)) (node (lf 31339638579237) (lf 8043600158137004769310) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 1157552657113350158) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445145505848) (lf 738667308058443788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1745049) (lf 8043564121643404345360) (lf 135253084520516) (lf 1745049)) (node (lf 16845873339) (lf 8043618178033072422952) (lf 16845873339) (lf 16845873339)) (node (lf 6241869899) (lf 1107976778603741222) (lf 6241869899) (lf 6241869899)) (node (lf 2105593) (lf 1044913185855062030) (lf 2105593) (lf 2105593))) (node (node (lf 122058542678175) (lf 6715398552731947221016) (lf 122058542678175) (lf 122058542678175)) (node (lf 1450145) (lf 9371900852629469298742) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 1157562558757945448) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 882795691481792538) (lf 3195173) (lf 3195173))) (node (node (lf 128105521160357) (lf 6420223628153316507676) (lf 128105521160357) (lf 128105521160357)) (node (lf 58829979639883) (lf 141302814277665) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722695761) (lf 91268592222216) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359055) (lf 882795691481907236) (lf 3359055) (lf 3359055)))) (node (node (node (lf 95118293082253) (lf 927820693310300176) (lf 1098986069003108402) (lf 95118293082253)) (node (lf 31339772796967) (lf 8043681222930297585694) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852499029) (lf 108856349040666) (lf 7852499029) (lf 7852499029)) (node (lf 68727732002875) (lf 9002758782482003574796) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 152837888065566) (lf 9372080975723843518480) (lf 134153707094086) (lf 152837888065566)) (node (lf 12685107357) (lf 9150548923247225389096) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 1318962) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 8560036925811680657422) (lf 3482023) (lf 3482023))) (node (node (lf 29139809902597) (lf 7379517368183718068248) (lf 29139809902597) (lf 29139809902597)) (node (lf 13691846853) (lf 8043735281518988918842) (lf 13691846853) (lf 13691846853)) (node (lf 876579) (lf 1157560360539963508) (lf 876579) (lf 876579)) (node (lf 3440941) (lf 107756703334426) (lf 3440941) (lf 3440941))) (node (node (lf 11068316686594672459788) (lf 9150422815860589019164) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928551710789) (lf 882780302412906504) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528305913909) (lf 9076680864566774104072) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408225) (lf 8560181053094384680996) (lf 3408225) (lf 3408225)))) (node (node (node (lf 25840603750411) (lf 1135006070465789987) (lf 127550597431346) (lf 25840603750411)) (node (lf 135252682408119) (lf 9298140884738121613342) (lf 135252682408119) (lf 135252682408119)) (node (lf 7986733143) (lf 90168610930724) (lf 7986733143) (lf 7986733143)) (node (lf 1144052310303523002) (lf 9224254819355742208012) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 50029859659787) (lf 6862900447727854010392) (lf 137452510462026) (lf 50029859659787)) (node (lf 8523341871) (lf 9372026947921477763116) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 17248583748) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 7453367389375915655182) (lf 3408145) (lf 3408145))) (node (node (lf 1324087980348203042) (lf 7896107267041817853976) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 126458200129735) (lf 9372081006510169096264) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621361844068098120) (lf 9224002615577585745928) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522875) (lf 13288128538) (lf 3522875) (lf 3522875))) (node (node (lf 11879702695) (lf 6346436652957855711262) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989769868) (lf 725157614727577612) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135043461982617780) (lf 9003056017858387312648) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3178861) (lf 1107975676206350372) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 141839281766404) (lf 3457393) (lf 9076897052742051069988) (lf 141839281766404)) (node (lf 105015105872015) (lf 7379454321087469649950) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 738667313360044044) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826975031351) (lf 1107960283043561480) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9961593105863934074890) (lf 1144046255204073507) (lf 884786) (lf 9961593105863934074890)) (node (lf 3825655861) (lf 7379472340983537303592) (lf 3825655861) (lf 3825655861)) (node (lf 122060287959238) (lf 909817295487451172) (lf 122060287959238) (lf 122060287959238)) (node (lf 68727329366077) (lf 9002902897670079692812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10404369013426501156891) (lf 7895918115857467949080) (lf 1108013059601694824) (lf 10404369013426501156891)) (node (lf 17114325179) (lf 7896134300734210031662) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 909835987185123398) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 9076680867865308987406) (lf 3211543) (lf 3211543))) (node (node (lf 1035927981531660455) (lf 7822347312344609701912) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259987013) (lf 9298140910026889052236) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 7305550239107557474312) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473729) (lf 111057922768922) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 108862791794726) (lf 40134926016521)) (node (lf 11879686313) (lf 8043564129339985739806) (lf 11879686313) (lf 11879686313)) (node (lf 999912930287337614) (lf 1157562552583929868) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9372063017957968232630) (lf 738667307118837772) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 82209907429036952849055752) (lf 7379409277394614468624) (lf 9076707919149887209540) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 7379517376979811090472) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 1157533967026012198) (lf 14564384981) (lf 14564384981)) (node (lf 140204578693311) (lf 134149814779916) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 2080595983) (lf 8043537104443686584344) (lf 2080595983) (lf 2080595983)) (node (lf 1564857) (lf 9297996782744185028662) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 1157560357721391178) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 9530343438) (lf 3375389) (lf 3375389))) (node (node (lf 101716168335525) (lf 6715326497336932417564) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 9371927891819419615318) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712141) (lf 738665109035188232) (lf 62129722712141) (lf 62129722712141)) (node (lf 3457353) (lf 1108019656671526938) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5033287691) (lf 3359103) (lf 134151559610406) (lf 5033287691)) (node (lf 11363464596172608782372) (lf 7527109338470707314718) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948553) (lf 1157559254183215118) (lf 16174948553) (lf 16174948553)) (node (lf 136905775456473) (lf 90169349013516) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14295474329) (lf 8043618164838932889616) (lf 909835983628353606) (lf 14295474329)) (node (lf 4094124077) (lf 8043681228427855724584) (lf 4094124077) (lf 4094124077)) (node (lf 8255135771) (lf 141300398063666) (lf 8255135771) (lf 8255135771)) (node (lf 3219847) (lf 1125977980355690510) (lf 3219847) (lf 3219847))) (node (node (lf 270365) (lf 7822203197156533583896) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 9371909859828724056118) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 135250735710316) (lf 1826977) (lf 1826977)) (node (lf 3211559) (lf 11006148634) (lf 3211559) (lf 3211559))) (node (node (lf 8560081976655523119240) (lf 8043555121041219354652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12175256455500821782538) (lf 725156514947497992) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 140753663492272) (lf 1044909887320375304) (lf 140753663492272) (lf 140753663492272)) (node (lf 3227987) (lf 11006263332) (lf 3227987) (lf 3227987)))) (node (node (node (lf 112160656195725) (lf 981870486713819164) (lf 108858899480626) (lf 112160656195725)) (node (lf 65425170161715) (lf 8043699237328807100446) (lf 65425170161715) (lf 65425170161715)) (node (lf 134705007206597) (lf 10805411866) (lf 134705007206597) (lf 134705007206597)) (node (lf 67627146502203) (lf 1044912086343630860) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 12416393353) (lf 6862891440528599253016) (lf 9224480031222948347974) (lf 12416393353)) (node (lf 12684992669) (lf 9371765739143089799212) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 141303753916466) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 9224119712466432475150) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 8043600154838469885976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 9150566947541339553850) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638257863) (lf 630578716367486984) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 409626) (lf 3162419) (lf 3162419))) (node (node (lf 11611185293) (lf 9371846795140289593372) (lf 11611185293) (lf 11611185293)) (node (lf 59928551661581) (lf 1044923633363648520) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675407238955171892) (lf 9002902895471056437256) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3539297) (lf 8560199067492894195748) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 2483134469) (lf 3178869) (lf 1044926379994791974) (lf 2483134469)) (node (lf 3288719377) (lf 7895963155152276619294) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 882794047046451212) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905775538391) (lf 137448081276936) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 113811198828687) (lf 6715299469142098378768) (lf 16778215474) (lf 113811198828687)) (node (lf 8120639541) (lf 7379481348182792060968) (lf 8120639541) (lf 8120639541)) (node (lf 135254830145734) (lf 11006148641) (lf 135254830145734) (lf 135254830145734)) (node (lf 114852675792886373586534460) (lf 909804097791148044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537051025421) (lf 9297870665461944008728) (lf 9076897090125446414440) (lf 33537051025421)) (node (lf 12819226783) (lf 9372026949020989390894) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 141300532609094) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 108861181181966) (lf 3326231) (lf 3326231))) (node (node (lf 1384489) (lf 9298086838244058185752) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9372081008709192351820) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 78074452492296) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178821) (lf 127550597431322) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 8560199068592405823526) (lf 110511187435657)) (node (lf 16174686377) (lf 7600869293167915466782) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 88520215904270) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 891789696731136012) (lf 2039929) (lf 2039929))) (node (node (lf 114908697043081) (lf 8043492064049366286352) (lf 9076843027138708570180) (lf 114908697043081)) (node (lf 67624059232307) (lf 8043600163634562908200) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 1157552658723962918) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 9224479999337111142412) (lf 2105473) (lf 2105473))) (node (node (lf 4228112399) (lf 9371702677753190219800) (lf 4228112399) (lf 4228112399)) (node (lf 1548473) (lf 7896125297933001785398) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 15570575464) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 134149948997646) (lf 3490077) (lf 3490077))) (node (node (lf 128104984289447) (lf 7822131141761518780444) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 9372062999808240975958) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 59930564993069) (lf 90169080578056) (lf 59930564993069) (lf 59930564993069)) (node (lf 3195211) (lf 7231871364596804927524) (lf 3195211) (lf 3195211)))) (node (node (node (lf 15944059559941) (lf 3506559) (lf 9224471006431507546150) (lf 15944059559941)) (node (lf 12416622757) (lf 8855274911780210950174) (lf 12416622757) (lf 12416622757)) (node (lf 22683500628) (lf 141298250317850) (lf 22683500628) (lf 22683500628)) (node (lf 9445854497302006923448) (lf 747674507313201164) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3691241497) (lf 8043708236831480463376) (lf 9224281872839343685702) (lf 3691241497)) (node (lf 4094074909) (lf 9371864816135868874792) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 111059332055090) (lf 138003676356811) (lf 138003676356811)) (node (lf 3285391) (lf 7453223274187839537166) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 9297942723055982067736) (lf 1319069) (lf 1319069)) (node (lf 11953868503918762827780) (lf 9298276005921082507318) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1810593) (lf 16375881844) (lf 1810593) (lf 1810593)) (node (lf 3326247) (lf 891803990382395418) (lf 3326247) (lf 3326247))) (node (node (lf 12550791341) (lf 7896026204447548293148) (lf 12550791341) (lf 12550791341)) (node (lf 120410416455883) (lf 88519813054472) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 1125974681821003784) (lf 16577896691) (lf 16577896691)) (node (lf 3391829) (lf 7305793448880598712356) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1171471) (lf 900806791724818462) (lf 1126008766681628722) (lf 1171471)) (node (lf 4228309031) (lf 8043735266125826129950) (lf 4228309031) (lf 4228309031)) (node (lf 1761367) (lf 134151224066074) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 1107962482066341900) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 17044376608779) (lf 8043483061248158040088) (lf 9224416983027188301898) (lf 17044376608779)) (node (lf 4228341815) (lf 9371864818334892130348) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 909834885526011972) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 1044913185855258638) (lf 3244301) (lf 3244301))) (node (node (lf 12081004709) (lf 9371765728147973521432) (lf 12081004709) (lf 12081004709)) (node (lf 118211393167559) (lf 9372080998813587701818) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 7305541231908302716936) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 891820483057057818) (lf 3309875) (lf 3309875))) (node (node (lf 846773498580074636) (lf 9371900838335818137628) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 10805641224) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028021) (lf 909801898767892488) (lf 139104933028021) (lf 139104933028021)) (node (lf 3260771) (lf 9076707901557701165092) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 13745036271621) (lf 3211639) (lf 7453367402570055188518) (lf 13745036271621)) (node (lf 7583703085) (lf 7379472335485979164702) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 1157552656979132428) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204444672183) (lf 6051171644292049518604) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 927837191354318991) (lf 5829873768000938803216) (lf 8560181070686570725444) (lf 927837191354318991)) (node (lf 12416639157) (lf 6715425583125804515368) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 1157559255659610148) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609204125884) (lf 127552744914956) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10478164982626875817996) (lf 6641584554839210524696) (lf 16778215532) (lf 10478164982626875817996)) (node (lf 516157) (lf 9371765743541136310324) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 1157559257941311558) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 909805197302775822) (lf 3473689) (lf 3473689))) (node (node (lf 57727112241189) (lf 9150548914451132366872) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 9298122896727891165262) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621465768) (lf 882780298318921736) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342661) (lf 1126027458379579418) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109961364504713) (lf 3309947) (lf 9076707902657212792870) (lf 109961364504713)) (node (lf 1378133375302656034) (lf 7379517371482252951582) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965201) (lf 891801246435426318) (lf 7583965201) (lf 7583965201)) (node (lf 66528305946681) (lf 1098955282677186572) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7674638256168252833928) (lf 9371720687753653223440) (lf 1107993268392394820) (lf 7674638256168252833928)) (node (lf 11585104751533025091634) (lf 7600896320263237877800) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564270233) (lf 17248337958) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 882783596853805070) (lf 1056881) (lf 1056881))) (node (node (lf 122608365592719) (lf 7895981166252251250712) (lf 122608365592719) (lf 122608365592719)) (node (lf 1515697) (lf 9150512902146787754038) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 1108013062487457896) (lf 729169) (lf 729169)) (node (lf 3490079) (lf 9224470993237368012814) (lf 3490079) (lf 3490079))) (node (node (lf 97318121808009) (lf 9150296715071022415900) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 9372063014101892137072) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 7305658325498614562824) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342667) (lf 91270471270436) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42334217707533) (lf 783705503086960656) (lf 1044942872669356082) (lf 42334217707533)) (node (lf 16443154597) (lf 7527172388865490616350) (lf 16443154597) (lf 16443154597)) (node (lf 5973385285) (lf 17247387674) (lf 5973385285) (lf 5973385285)) (node (lf 69827377979483) (lf 8560036924712169029644) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 152835740385304) (lf 9150666003643397701648) (lf 9224416980828165046342) (lf 152835740385304)) (node (lf 8389107741) (lf 7896161319033439420456) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 141302814277682) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3350935) (lf 9224110705267177717774) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 7600869289869380583448) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 8043699252721969889338) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 16778535034) (lf 2105553) (lf 2105553)) (node (lf 3522857) (lf 11140382746) (lf 3522857) (lf 3522857))) (node (node (lf 1523886) (lf 7896044218846057807900) (lf 1523886) (lf 1523886)) (node (lf 14631420107) (lf 88519813251080) (lf 14631420107) (lf 14631420107)) (node (lf 2007157) (lf 882780301003620360) (lf 2007157) (lf 2007157)) (node (lf 3539291) (lf 9076680879959936892964) (lf 3539291) (lf 3539291)))) (node (node (node (lf 25840603766799) (lf 819750793317302307) (lf 1098989367538040882) (lf 25840603766799)) (node (lf 135802505322663) (lf 9150548917749667250206) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667591) (lf 141304022384666) (lf 7986667591) (lf 7986667591)) (node (lf 1144052860663513274) (lf 882782500026875916) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 50029725442059) (lf 6420178589958019465240) (lf 1126010965705195594) (lf 50029725442059)) (node (lf 4228309023) (lf 9150548925446248644652) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 107762944933956) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 1107963581577969678) (lf 3260687) (lf 3260687))) (node (node (lf 10846928735012546469922) (lf 8043618169236979400728) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1035945575865450695) (lf 9371909869724328706120) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642281) (lf 76974940848136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 1098986069003108378) (lf 3359035) (lf 3359035))) (node (node (lf 11142112670088899641358) (lf 9371927859933582409756) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793800333) (lf 1107974028146950152) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135043461982863540) (lf 9224281838754483224584) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3211625) (lf 9076843009546522525732) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 40133852209157) (lf 3342711) (lf 9076680881059448520742) (lf 40133852209157)) (node (lf 11879702701) (lf 6641611579735509680158) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 17248124940) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204310323415) (lf 7453124193896525578252) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 26939175854089) (lf 6198817656675055681552) (lf 9224263857341322543172) (lf 26939175854089)) (node (lf 12416622761) (lf 7896017203845363302440) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 91270270042150) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893577273406) (lf 9396125708) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12684861581) (lf 7527028270378879615000) (lf 135256305746036) (lf 12684861581)) (node (lf 499769) (lf 9298140896832749518900) (lf 499769) (lf 499769)) (node (lf 14967070879) (lf 141300801044554) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 9224281842053018107918) (lf 3244315) (lf 3244315))) (node (node (lf 89462576903014139050622984) (lf 9372080980121890029592) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128106595147913) (lf 9371927890719907987540) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255283307) (lf 9127018504) (lf 8255283307) (lf 8255283307)) (node (lf 3260743) (lf 137447141638170) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006739467) (lf 3441021) (lf 9076843010646034153510) (lf 1006739467)) (node (lf 64325255864371) (lf 8855256897381701435422) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448465) (lf 88520216379406) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955257345633878072) (lf 7231862344203410636812) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1482909) (lf 7379517363785671557136) (lf 137452107808836) (lf 1482909)) (node (lf 16845889723) (lf 7527172394363048755240) (lf 16845889723) (lf 16845889723)) (node (lf 8255168603) (lf 1157560355305472038) (lf 8255168603) (lf 8255168603)) (node (lf 2105585) (lf 78072573542414) (lf 2105585) (lf 2105585))) (node (node (lf 999903581619609742) (lf 6862972505321892069400) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105521) (lf 8043744286519220420662) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 1319020) (lf 1827037) (lf 1827037)) (node (lf 3260709) (lf 891802890870751258) (lf 3260709) (lf 3260709))) (node (node (lf 128104447385737) (lf 6715371533333206204444) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033081278475) (lf 2105377) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722499121) (lf 9076545756577952743432) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408207) (lf 891802890870865956) (lf 3408207) (lf 3408207)))) (node (node (node (lf 112710479126669) (lf 963849490866135056) (lf 1107993268392067122) (lf 112710479126669)) (node (lf 3825655859) (lf 9150485867354883948574) (lf 3825655859) (lf 3825655859)) (node (lf 7852433477) (lf 108862456250394) (lf 7852433477) (lf 7852433477)) (node (lf 68727731871803) (lf 9076545758776975998988) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1253401) (lf 5829873772398985314328) (lf 135253218738246) (lf 1253401)) (node (lf 16980091067) (lf 9371909852132142661672) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 2105394) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 747675610717143054) (lf 3514795) (lf 3514795))) (node (node (lf 10773132750418941878306) (lf 7527091320773662916632) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14228717765) (lf 8043744288718243676218) (lf 14228717765) (lf 14228717765)) (node (lf 23757406242) (lf 1126034058066739316) (lf 23757406242) (lf 23757406242)) (node (lf 3457325) (lf 108856349179930) (lf 3457325) (lf 3457325))) (node (node (lf 90673421238059478307602444) (lf 9297996768450533867548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 1157532865501102088) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329169461) (lf 9224254817156718952456) (lf 68727329169461) (lf 68727329169461)) (node (lf 3440993) (lf 891802893421166628) (lf 3440993) (lf 3440993)))) (node (node (node (lf 43432789794827) (lf 1135007169977434147) (lf 15570108466) (lf 43432789794827)) (node (lf 135252279746726) (lf 9371927861033094037534) (lf 135252279746726) (lf 135252279746726)) (node (lf 7986667591) (lf 141298250432548) (lf 7986667591) (lf 7986667591)) (node (lf 2072701) (lf 7453376395475658784780) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 7379409281792660979736) (lf 9076897073632771997770) (lf 50031738740763)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 1157559257807093828) (lf 16980353229) (lf 16980353229)) (node (lf 3440913) (lf 8560172033800502018062) (lf 3440913) (lf 3440913))) (node (node (lf 100617059377319) (lf 9150485864056349065240) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200178887) (lf 8043735291414593568844) (lf 126458200178887) (lf 126458200178887)) (node (lf 1621361844068098088) (lf 639585915622244360) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3350935) (lf 1098987168514752538) (lf 3350935) (lf 3350935))) (node (node (lf 11879702671) (lf 6420223629252828135454) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989720716) (lf 88520081489932) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023543) (lf 9076842994153359736840) (lf 2023543) (lf 2023543)) (node (lf 3244397) (lf 1125990074984267812) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 872488965) (lf 3482023) (lf 882796790993535014) (lf 872488965)) (node (lf 855780697969049742) (lf 7527028273677414498334) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534031) (lf 1157515273583230988) (lf 52232104534031) (lf 52232104534031)) (node (lf 1684415537923154006) (lf 1125974681821478920) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 9961593105864873598986) (lf 1144052852273938467) (lf 137447141638194) (lf 9961593105864873598986)) (node (lf 3825655833) (lf 7600833269868454576168) (lf 3825655833) (lf 3825655833)) (node (lf 135254830153943) (lf 1044925284308811812) (lf 135254830153943) (lf 135254830153943)) (node (lf 114852675792889672658419772) (lf 9076689873965052117004) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10404369013426366930954) (lf 8043492068447412797464) (lf 134155988795496) (lf 10404369013426366930954)) (node (lf 12819292335) (lf 8043708253324154880046) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 1044943976006484038) (lf 6376087631) (lf 6376087631)) (node (lf 3227927) (lf 9224254820455253835790) (lf 3227927) (lf 3227927))) (node (node (lf 126455515512999) (lf 7896134288639582126104) (lf 126455515512999) (lf 126455515512999)) (node (lf 40136939708425) (lf 9371927886321861476428) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915945) (lf 7453124191697502322696) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506497) (lf 13556596762) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 9002902911963730853926) (lf 40134926082057)) (node (lf 11879686289) (lf 6715425577628246376478) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 88520215707662) (lf 5436465229) (lf 5436465229)) (node (lf 9150697582724241866934) (lf 747674506507796492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 79724190736521) (lf 7526983229984559317008) (lf 9224281871739832057924) (lf 79724190736521)) (node (lf 16711622809) (lf 7600878305864728363048) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 909818394999078950) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 135249326424076) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228112411) (lf 8855193843688383250456) (lf 4228112411) (lf 4228112411)) (node (lf 1564849) (lf 9371783759039157452854) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 1157562556744679498) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 1098956382189486094) (lf 3391773) (lf 3391773))) (node (node (lf 92919941079177) (lf 6862900449926877265948) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 9150666042126304673878) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712109) (lf 7231862342004387381256) (lf 62129722712109) (lf 62129722712109)) (node (lf 3490121) (lf 1126034055449444378) (lf 3490121) (lf 3490121)))) (node (node (node (lf 5033385995) (lf 3383707) (lf 135251071254566) (lf 5033385995)) (node (lf 93091568025198314593337380) (lf 7822257243650597011486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027399313) (lf 1107974028549603342) (lf 14027399313) (lf 14027399313)) (node (lf 136905641238745) (lf 9002749775282748817420) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14295670937) (lf 7600959357463881646096) (lf 111063962566726) (lf 14295670937)) (node (lf 4094124061) (lf 9150485872852442087464) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 108862456250418) (lf 67626072629275) (lf 67626072629275)) (node (lf 3227907) (lf 738668407570071566) (lf 3227907) (lf 3227907))) (node (node (lf 270361) (lf 7895990173451506008088) (lf 270361) (lf 270361)) (node (lf 46734143692805) (lf 9150566945342316298294) (lf 46734143692805) (lf 46734143692805)) (node (lf 1810649) (lf 141303753916524) (lf 1810649) (lf 1810649)) (node (lf 3227943) (lf 1107975676205760538) (lf 3227943) (lf 3227943))) (node (node (lf 8560118005452542083208) (lf 9371720694350722990108) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12175328513094859710474) (lf 1157502079175065608) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 140753663295664) (lf 74774038855688) (lf 140753663295664) (lf 140753663295664)) (node (lf 3277139) (lf 1098968476816916516) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112161729937549) (lf 1134992876326117404) (lf 13288128562) (lf 112161729937549)) (node (lf 3691405351) (lf 9371864810638310735902) (lf 3691405351) (lf 3691405351)) (node (lf 14832804037) (lf 17247862810) (lf 14832804037) (lf 14832804037)) (node (lf 13946306041455445885018) (lf 76973062111244) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 14563877001) (lf 7379400274593406222360) (lf 1044946171472969802) (lf 14563877001)) (node (lf 16980091053) (lf 8043618180232095678508) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 137449758998578) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 882783596854001678) (lf 3293449) (lf 3293449))) (node (node (lf 98967590600869) (lf 8855256894083166552088) (lf 98967590600869) (lf 98967590600869)) (node (lf 179225630408775) (lf 9298140900131284402234) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638257831) (lf 6051162634893771505672) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 134148203626522) (lf 3195187) (lf 3195187))) (node (node (lf 12684992653) (lf 8043699236229295472668) (lf 12684992653) (lf 12684992653)) (node (lf 100344237589254090412032012) (lf 1157552656710696968) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664576213) (lf 9076689871766028861448) (lf 139104664576213) (lf 139104664576213)) (node (lf 3162467) (lf 909817291930681380) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 4630618117) (lf 3277173) (lf 91266713272358) (lf 4630618117)) (node (lf 7583703087) (lf 8043537107742221467678) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 1157532865769537548) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775538359) (lf 9076897037348888281096) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95668115996815) (lf 7526956208386795044880) (lf 1108019656671526962) (lf 95668115996815)) (node (lf 3825541145) (lf 7600842277067709333544) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 11007172644) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 111060070252556) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237069837) (lf 9371657641756916432920) (lf 9224480049914646020200) (lf 51129237069837)) (node (lf 17114325167) (lf 9298276001523035996206) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 13288874054) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 9002902898769591320590) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663461) (lf 9371873814539030609944) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 8043744299713359953998) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 738665108095582216) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227973) (lf 15570108442) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 909818391442309158) (lf 110512261177481)) (node (lf 32439284441139) (lf 7896017198347805163550) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 141296774037518) (lf 7583965261) (lf 7583965261)) (node (lf 66528440393833) (lf 1044912086343434252) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6493974569610265067656) (lf 9371657637358869921808) (lf 9224416979728653418564) (lf 6493974569610265067656)) (node (lf 34638576115739) (lf 9150404808059149271080) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885013) (lf 91270270517286) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 738668406630465550) (lf 1056895) (lf 1056895))) (node (node (lf 6375596047) (lf 6420241640352802766872) (lf 6375596047) (lf 6375596047)) (node (lf 1548465) (lf 9150503894947532996662) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 17248878696) (lf 761945) (lf 761945)) (node (lf 3359007) (lf 135249460641806) (lf 3359007) (lf 3359007))) (node (node (lf 101716168335497) (lf 7895918118056491204636) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 9372081014206750490710) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 9076536749378697986056) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244363) (lf 7305658340891777351716) (lf 3244363) (lf 3244363)))) (node (node (node (lf 42332338626565) (lf 3539327) (lf 9224480013630762303526) (lf 42332338626565)) (node (lf 134702591025317) (lf 9150422816960100646942) (lf 134702591025317) (lf 134702591025317)) (node (lf 22683533396) (lf 91270269943834) (lf 22683533396) (lf 22683533396)) (node (lf 9445854496202495295672) (lf 7231871351402665394188) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5838725145) (lf 8855364976076177129488) (lf 127556637229126) (lf 5838725145)) (node (lf 8389107765) (lf 7822347321140702724136) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051466) (lf 141300800766002) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293443) (lf 738668411462385678) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 9371729699350954491928) (lf 1319065) (lf 1319065)) (node (lf 1459208065542299652) (lf 9372062982216054931510) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1777873) (lf 17248977012) (lf 1777873) (lf 1777873)) (node (lf 3424553) (lf 909818389160312858) (lf 3424553) (lf 3424553))) (node (node (lf 12483674284) (lf 8043600157037493141532) (lf 12483674284) (lf 12483674284)) (node (lf 119860593524939) (lf 74775447945224) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846332147) (lf 7305793433487435923464) (lf 16846332147) (lf 16846332147)) (node (lf 3424597) (lf 7453367401470543560740) (lf 3424597) (lf 3424597)))) (node (node (node (lf 17043571204107) (lf 927828389891694622) (lf 1044946171204288562) (lf 17043571204107)) (node (lf 7986470967) (lf 9371900839435329765406) (lf 7986470967) (lf 7986470967)) (node (lf 5973401671) (lf 141303619682330) (lf 5973401671) (lf 5973401671)) (node (lf 140204578660539) (lf 1125976880844259340) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 32437673631771) (lf 9371648634557661675544) (lf 13556875338) (lf 32437673631771)) (node (lf 4228341791) (lf 9371873825534146887724) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 1044942876494856260) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 78072573739022) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 7379535382582227583000) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 9371864833728054919240) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108013067185733798) (lf 7453115184498247565320) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3326259) (lf 909834881834975258) (lf 3326259) (lf 3326259))) (node (node (lf 1433647) (lf 8855419025868775440412) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 17248092168) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905641074869) (lf 111059801817096) (lf 136905641074869) (lf 136905641074869)) (node (lf 3309923) (lf 9224281854147646013476) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 22541129293829) (lf 3252619) (lf 8560172046994641551398) (lf 22541129293829)) (node (lf 3288670225) (lf 7895981169550786134046) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 88520082161676) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775440087) (lf 639588116256112652) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 113261375897743) (lf 6862891436130552741904) (lf 108864805060676) (lf 113261375897743)) (node (lf 12416639145) (lf 7379508369780556333096) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 1107975679092113444) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 9003056020057410568204) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020239958042) (lf 6715371531134182948888) (lf 1108019656671527020) (lf 10478164998020239958042)) (node (lf 516153) (lf 8043618184630142189620) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 1107994370789785670) (lf 14967070935) (lf 14967070935)) (node (lf 3490073) (lf 111060204470286) (lf 3490073) (lf 3490073))) (node (node (lf 57728185999399) (lf 9371909843336049639448) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 9371909873022863589454) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110232232) (lf 891787497707880456) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162439) (lf 884762) (lf 3162439) (lf 3162439)))) (node (node (node (lf 109962438246537) (lf 3375485) (lf 9224281855247157641254) (lf 109962438246537)) (node (lf 1378133375436873762) (lf 7600878300367170224158) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027448525) (lf 909815644944941070) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950943288) (lf 1107962482066145292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286297) (lf 6715398548333900709904) (lf 1126007667170312260) (lf 1286297)) (node (lf 94905178124558541550665754) (lf 7822257249148155150376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 1098969579348983846) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 891790796242763790) (lf 2105599) (lf 2105599))) (node (node (lf 104464343359630) (lf 9371720692151699734552) (lf 104464343359630) (lf 104464343359630)) (node (lf 1515681) (lf 9371873831031705026614) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 1157560359734657128) (lf 1056857) (lf 1056857)) (node (lf 3522847) (lf 9224480000436622770190) (lf 3522847) (lf 3522847))) (node (node (lf 128104984289445) (lf 9297870667660967264284) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829174317131) (lf 9372081028500401651824) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429788191944845393964) (lf 8560036922513145774088) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3457357) (lf 9076545771971115532324) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42333143932933) (lf 819734300642795536) (lf 107759387836466) (lf 42333143932933)) (node (lf 1098981675520925860) (lf 7822320294045380313118) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7852466261) (lf 107762944606234) (lf 7852466261) (lf 7852466261)) (node (lf 69827377979451) (lf 747674511205515276) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 152837887868952) (lf 9372026932528314974224) (lf 13288439878) (lf 152837887868952)) (node (lf 12685107381) (lf 8043744278822639026216) (lf 12685107381) (lf 12685107381)) (node (lf 137453719216330) (lf 10805411890) (lf 137453719216330) (lf 137453719216330)) (node (lf 3416479) (lf 747675606824828942) (lf 3416479) (lf 3416479))) (node (node (lf 417827) (lf 7896017195049270280216) (lf 417827) (lf 417827)) (node (lf 116561924391109) (lf 9371864826031473524794) (lf 116561924391109) (lf 116561924391109)) (node (lf 1712289) (lf 17249026170) (lf 1712289) (lf 1712289)) (node (lf 3375405) (lf 1107976775717404698) (lf 3375405) (lf 3375405))) (node (node (lf 1417261) (lf 8043618171436002656284) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 882780298318979080) (lf 1679437) (lf 1679437)) (node (lf 68727597867093) (lf 107761266884616) (lf 68727597867093) (lf 68727597867093)) (node (lf 3318163) (lf 9224254832549881741348) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43432789811215) (lf 927837185984806947) (lf 1107996566926999602) (lf 43432789811215)) (node (lf 104465954168998) (lf 8855419026968287068190) (lf 104465954168998) (lf 104465954168998)) (node (lf 712775) (lf 747687708901818404) (lf 712775) (lf 712775)) (node (lf 1144052860663316666) (lf 107761535320076) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50031738724379) (lf 6641539518842936737816) (lf 134153975529546) (lf 50031738724379)) (node (lf 8523341879) (lf 9371909854331165917228) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 141300398391364) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 1125977980355887118) (lf 3293455) (lf 3293455))) (node (node (lf 1324083581899038754) (lf 7600959361861928157208) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 117661570236615) (lf 9372026963314640552008) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129453998121) (lf 9002641686692668473352) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440955) (lf 1044943972181000218) (lf 3440955) (lf 3440955))) (node (node (lf 1360121175547961382) (lf 9372026939125384740892) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 990906280989769924) (lf 1125988426656464904) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117027414004367540) (lf 1044909887589253128) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3309929) (lf 11006738468) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 40134925950981) (lf 3375481) (lf 9224254833649393369126) (lf 40134925950981)) (node (lf 11879702697) (lf 6715398556030482104350) (lf 11879702697) (lf 11879702697)) (node (lf 936862535504150670) (lf 1098966829160628236) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140204310323383) (lf 639588120148426764) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 44531361898505) (lf 6641539514444890226704) (lf 8560199085085080240196) (lf 44531361898505)) (node (lf 12416622745) (lf 8043591156435308150824) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 141298384650278) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893308837950) (lf 1098955282677858316) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 14832345229) (lf 7600815246673852039192) (lf 137455329034356) (lf 14832345229)) (node (lf 1056829) (lf 9372026952319524274228) (lf 1056829) (lf 1056829)) (node (lf 14967038159) (lf 13557309514) (lf 14967038159) (lf 14967038159)) (node (lf 3277083) (lf 127552879132686) (lf 3277083) (lf 3277083))) (node (node (lf 89464347826477860678582280) (lf 6198817663272125448220) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 9372026969911710318676) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 1098953083653931016) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 16375513114) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1812045835) (lf 3473789) (lf 9224416963235979001894) (lf 1812045835)) (node (lf 33538661834789) (lf 9150404802561591132190) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 10805690382) (lf 14027432137) (lf 14027432137)) (node (lf 136905775554793) (lf 7305649320498383061004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1745053) (lf 7896026197850478526480) (lf 9076897070334237114436) (lf 1745053)) (node (lf 137451705696443) (lf 7600959370658021179432) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087579) (lf 1125991177113255974) (lf 6376087579) (lf 6376087579)) (node (lf 3162371) (lf 9529671694) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619609742) (lf 7379481339386699038744) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105505) (lf 8855401025763917086774) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 2105452) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 909817289648668698) (lf 3309861) (lf 3309861))) (node (node (lf 128105521160329) (lf 7379454319987958022172) (lf 128105521160329) (lf 128105521160329)) (node (lf 58829174300683) (lf 141303619682337) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132188794928) (lf 882780298319118344) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3440975) (lf 909817289648783396) (lf 3440975) (lf 3440975)))) (node (node (node (lf 112711552868493) (lf 1080943082922598416) (lf 1126007667169984562) (lf 112711552868493)) (node (lf 3825655847) (lf 9298059819944828796958) (lf 3825655847) (lf 3825655847)) (node (lf 12544308438262711230532) (lf 111061479538714) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827243630683) (lf 9224119711366920847372) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 3825410057) (lf 6198808653873847435288) (lf 137452242026566) (lf 3825410057)) (node (lf 12685058221) (lf 9372026945722454507560) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 134151224066098) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567))) (node (node (lf 10773096719422698307588) (lf 7600878297068635340824) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14228750533) (lf 9298122885732774887482) (lf 14228750533) (lf 14228750533)) (node (lf 1990887) (lf 1157562559563251828) (lf 1990887) (lf 1990887)) (node (lf 3506477) (lf 111055640870938) (lf 3506477) (lf 3506477))) (node (node (lf 11879686309) (lf 9371783744745506291740) (lf 11879686309) (lf 11879686309)) (node (lf 59929625469003) (lf 891801246032773128) (lf 59929625469003) (lf 59929625469003)) (node (lf 1675407239156768852) (lf 7453376393276635529224) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3473761) (lf 108862657576996) (lf 3473761) (lf 3473761)))) (node (node (node (lf 43433863536651) (lf 1144014369366392867) (lf 1099005860212703282) (lf 43433863536651)) (node (lf 1107989974287311014) (lf 9150666011339979096094) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 882795697723179044) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 8560181039900245147660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50031738707979) (lf 7526983234382605828120) (lf 9224471026222716846154) (lf 50031738707979)) (node (lf 12819325111) (lf 7600878309163263246382) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 1157560357318737988) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 882783599538503694) (lf 3457297) (lf 3457297))) (node (node (lf 127005338443943) (lf 9298059816646293913624) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 6051171642093026263048) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375425) (lf 1107994367903711258) (lf 3375425) (lf 3375425))) (node (node (lf 12819226791) (lf 6641584558137745408030) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 76974471200780) (lf 1695823) (lf 1695823)) (node (lf 69827109511255) (lf 9224416946743304585224) (lf 69827109511255) (lf 69827109511255)) (node (lf 3285391) (lf 134151425392676) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p35395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c403c893ca3db280c15188faa3d71cb419086dd0f0d47a627e8694959324ac8ec8ac8a3cf479409b834111e215448ea51e58296053c47851e3849a47860d2816a944328848ec88f4a3bf167c7fb51dd8ada062a59ccb390e09476e0d18340a3b3053c25a80eaa3ab053c07551d196721d12384c7af0f8904460888017002a049438480071cd11c260018708a39b0b543dd47478e8e471e40b86f2a293211c3ba469f8d5e144434f47fb8d5e1a7a3ddc6b109da0c8408d87810a5720ec3934111824a005400b809d0006474408881f300f214ac384c2670e1114ae0858015002e052404c852b05aa002400580990f761fec2cf800100ca0f5c1e391c70f5531ee00081090e3e1b343d883ca8ff7018c03281e51f760fc47df452b8012042c3dd8c7b000614ac384c0d50e121b343a481788a57001c13891cd0efe1e0437086d70eea2114393811b0a56138427384ed0d3e00043fd82b520af042482b871c8ff7167422786670f5b1f14204c8171061044609291d10216005400b8099001200048de826718f61eb416382d50222452408484090f77018c0f28fc28813005c00a91bd04ce000c0bb8009013231ec00a809f029200043a187470e921b0436486cd0ff61bcc384808701ae14348ea83bb08ee10243dd86e10fb211c429d51d5a3aa01928ebc39706e9452600b800322921c6a8eac3d70b6d31ee63d91d383ca018a3d6c017002a04948de826d04ce4744085809d0292001c00191cd0efe1e0437086d70eea1c9c08d84e109d613b43d68176a0af1b243e2844e8f5b026400580010e861d1436086c50ff61c6c3d68109056a474c82b90710b420f228e9c59d0b6d47460858099239f075c03151cd84be09b419051cb908e1eea3e4c7c90bca1b4440851c9905a1fea82bc06507e2415a8e3c6c10ff616da8e2c25502d9470e8c28176a3831fa42ae51bf8ad2189a299c7710ee61b5c36c87810e520c84299811aa37b000c0b980d523771d248dcc7ff0e112c0e35e86b90d6e2c4458685af160546de2aa833f067a017c05851b5a3460d9a8d9c7d70f3d1b1e36380048dab1d3422886d50f9546c68b18742a35f454c38e51a18d7a1aec8d051ad800a1b3e36886cea3571b543a651a98daa1e828d3c79906d546960928109010e1c6c378c82f0de145c60aa917102f5468e3cf87d70e9546862bb8579174d467e23a919d86d6466e22891998f322ce641787c28f5f205c3d741718d721adc0b886770ce60aa42af85cf0ba22ce28cbc03f23270d4c8c8c78d0d821afe35f8004a2e707940b6516982aa45a289ec13b14812ce60b7832b067209e40aa8cdd1a9e354c13482370ece1db436286d1102a1f2459c84791aa61af435d86b90aa2150c304844d0c5e175c6978b430b260e5c2414b399a9e1aec35b85510a9611ac67d845d089a2ce42ff8b3a977b1b348b347418daa1d023b4c3f106bd169e8a087c082e305c466e45a5800a44f40b14171897219440aa86b90d6e45cc2af8675055205c435d86b91a9e17cc2fa8453047246420b8c54b0a861344154855f0972055435d86b718d605c42ae917522b21fb46a982590d9a18943e3857b88da11420b8cbbd0552055435681710b4a169c229845708b6117469f8cfb06be0d741f8837f183a00fc133823723061d943b4850f0d821b243f9871d02120bf434e88450dc21f6429d857b1a5e158c2b2918b9aa616ee23a8d108af716ec2bd45a782aa113c3e087c90d821b443f9880d0eda178c2ef823722be34fc11c82691922168c6a9856302d634bc0c6857c8b4b05542d2844f0f921b443b68267046d16960aa85db046a1db436887c908a217fc6a9856908ee34420b8c2a90baa05bc0aa86bd0d721adc19c83330656462c8c98bb70b4a176c69f8b210b4e095c57e81cd02ca2c4457081710aea2d44697856304f1169635b86bd0d722edc0aa85510a96113c5d087c908d61b443b68d3f046e16941348b8d1aa60d542b18b7b232b15cc69751938bb2175c8c8c235231f4604227518d8fae1f228c5c6bd0d761ae435b8bb51772168c69f5187a30e15728c4c55d089e461e3f6917f8ffe1f1a8b9d17f0b9e17443388d4f04ce05bc195833904f2055425c91730d9a1d240ea81ef02f545ce35d86b90ed61f1c1199173089d46162ae8745105e1fa28bfc4b90d721adc33a82a922fd460e228823723031f243eb876ca2ff05bc0aa86bb0d6e0ce419582770c46099c11b876d0da21f24228917d88f2354a8bdc82f0ecd45e60ca8178a2ef167c69f517582aa09a48acc55d22b208da8b9c5db0bba2d328b8c7450d8a1d9c11b516f8d7a1aec2aa85510aca0eac2cd423182aa08c40bd916da25a1d9a8b5c2330ece1b143a28178a2d309a411b51678fda15728b2c76522c720b439c5161a2be45642ae515f848608d2375c82d0dd545762cf914aa25f44bc3d7515b846a45663f691578ffe1daa8aac3c9000a1ebc8a9c8170d8d45460538092a29f451c1e547b38fae1eca8a6c3db0791452e8a383c8a2931b143a28176a28f44d43d75145a2721eb28a1c7ab228320b43c6513f800a44f639c882d0d7d44ee3f49139905e1e6289bcc6b0986348289ac6c90fd71fac2ae5133890a1882898c5b30b6a2ec2897c8170fd544b64178744a2570e1467d512982aa05ea893c157046144960ab8232a2470cf419c817d0385) (ReplayFast.packedGroup 6 0x435686b70d721aec487890d12160b3c2ec828d04961dc436b878106420bc417b810101aa393e38d8e39905e1c12640c6ad0d6e1ae435d890f121a242c17d8c0f859e0a3452bc5d9181d04de0098009000e002c0a4809f013a005c00a8019024a04440c2806d029604dc09c830306120c3418891f105d6149c50a8a2b0d5e26244748a5f14ae244c03c891e94bf24fc03c897694af0c9c0098a570382072c2c4818a94bb130c7f74a5782ca073a4c4c2c3050a08bc19089890489295641d87709457253c03c898e942b24ec03c895e91d324e403c895491c3238403c88e8830b01b40a791d5091e14fc2a38551096212d425b84ab0272281452c8a5714ba26a435980c31456176c146818508f6138c2728a5514be0ba41a0812105d6018450a82cb181f092c19089898ee220ec3c0447b8d66117c3e686d70fb6208429d847b0c7106161128a150596092c3b986d90eb6076a088c125002a005c04e814900da001c00481850ca204441418325065a47cc4c488f1053a0a5c47b88f923f20afc8f64c05839a23ca4c4c32d064a0a8c8fd82bf14050c760e689fa8223061408881250032005400b809d013e05240038009002626248f388f1181e0c72348c4b30c990c7647e86510016001c004801319020c8c1938e391c9e301471e81cb0d2215c42c8890312160c742ea82569c9f38e419583270646059490f88f29c870bfc18091dc9c730cac19383230ca2042c0658e43095a1a4471e81a9098a0ecc48385410a92134a640c00b000e002471c8c8105ae094c47d82b31c75320664c8c809c73042c00580070012000406584531c72393c71d92118566131482b520d8212476e3e2871d902e1c72727c1e302d938e608592111903476c4794c0f802600544c4812500320024003800b0132052404f8017030a479c47e88f1013a303c195832706460bac0858c811c72072c2b8858f0b22242448586b50182240c18e80630baa47f218ec49b09ce117c3e687cf0dae1b6441087290c7a0c7408d469186560c9c191846708d2486c34882d51219320608588f701960b34256921b00ca483421f84f7076611ac2c885e71216243414687ba981f004c00a8989003223f400b88f1021602640058009181e38e40858c8105be018a640c651021632041128062990331fc910876906be0fd415f8e4e98ff320463f8340a443042c73dc35500c9393e26b88fb01ee241a71cc10b23a5303e00a801911fa005c4788099001600248e980cb00c601941128355190231fc7dd834105660b6447d453382ca018a0c2c1110216049400c8015002e027404f814900da002c00380090a66303c192832d066a0ce48f9818511e223f414e88f7059a390c0d28e391c79390e47b82cd0216393c71cd21b0195061614f82a3053247ec5018a01030a059c71c8e3b1c8606220c2c16b1c72073471d81851c8709ac2b58e48981f14cc088810b024a006400a8017013a027c0a4800b000e00240098989181e0c8c193832b23ce23c447e8e7b11e6390c90fc2d10182240c273811b0e521cac36c86db0f9e1d743db81dd243e072c12b85910baa242c24d845ea43f095491081a9243e23fc1f385b50986243448384f30d29487e21f91e90b96487a910ce4f03920d7c2c791e9243f24242d8890c9cf739ec0b28e4b243e38e273dc12523ce39ec47e521f857a07fc0ea4e7b91ee0b3419583270646042c06584ad243639ec7278e3d03520ebc1d9856d0a9248762b085cf08d5486e233835508d223fc275811b0e561b6c3db83e90d2a24342d78909088a48662c785caa42f11a412b521582ca07b2607c10b024a479c47888fd181e23cc16891db065e390c171890d09da046c39586db0eba076a721c8f302da38f40e580cb06aa163c72151db85a223f40ed875d0db61cac08d84e709d613b448188ff121a0d5435c8e3d181a476c7274c0fa3ce23f40858c9911ee0b34607921105ce243435884ed02361cb436e88410d1217542ee85d91206242c25692138b22193a908cc99181e23dc11283410a9a154c6048c03181a06a406584690d2a307c327890d0bb2242a607c8f70d721aec607890d1216032c2ec84691841390e47f89090b66390a64cc22505be0594603cc0718060d02299c10b024a006400a8017013a052404c806d000e0024009806300ca32641418325065a0ce48f9921111e20a7414b88f711f20b348fc91ed039a23d417991cd0a66243412585d523d147e616691f8a4230a0c14f82a305320a9c8fd8a03142228044ff81cd059a27f417980bb0a66282c2ed824a99330264085806500c60524036898919320c9c8f388f103ca07040e581ff0ace062c907c2ff03a9483621f80cb095a0d541d583b3240f15942b051e7a3aa481c05c84b5059a28aa64cc10b03c2079c0f291e70382072c2b3920911fa32642b085cf23fa032c25684f724170d542354c999932326c1a05209829e47542a88340a40f475405c80bb096a12dc5158a5714ba0a3427385db240b046c1258729240720943b952018ba215828ffc5cf0ac12626036814b026e47c407b8988a3fb059416f8256a3f70b1c141829f05460a644ff8a0123f308bc1768533048947de2b38560a3eb0b7c112834093130ca40368139061a14fc28e852723aa252403c8988a3e7052c09b51f1865201b409c8303061a14fc29391d523df)) (q (ReplayFast.packedGroup 6 0x14ce52f81390222005404c80070012316429991ef00c638945fe8e2904a647d41a04533989a14cc6004c598012001c005811101321dd41128a9f14be032c1aa806517fa300471281e306812a7e62c8f3b1c56315c54f436588ee0d9273dc267237a01dc4af47058c4a47ac71b41738006096411987670d8a1c143a280d901aa11e403a8e3702e609d47134ab79cf6474c79d48e981a6257a470c32b064e0bac0a488e111d20b3408987270dae1e041908285051a285455b85910c9a09d40e44ab988722ae42ac51f5843e068c713827704ce24ee47c8075127547be0b28c4923e92a7e0f5834094bf044400580070012004c8ea84b1096a28ac04c835d23a638aa3aec5330eb928ae1ae8f3a930307040e5892b8ace062a3bac06302da38923aec35d1c5504e6036875d02710ade34d81dba4360c8209cc14b00da04e415b8a9f06220c34184830303b6005404e81490012285451591ef0d5e0c7c05e88e8856f2a7c188830d06120c0c19582eb03b6052c0888019002a005c04e8149000e260448d88df125a246448b89130d5e0b1c03c8113123e1c94393852708721b8436b87750f020c84144825d12520adc25986630cae156449284f31255260654f81db0296044400c8015013a01b400380131302297c09cc5270271297e188830d06120c0c195832705d6297a8f5c47904d6258a52fc149142a297c51591ef11c21abc16381130e4e1b5c3c0832105122adc2c881cb096609549094ab7931601e44a54981953e0c34184830303b6005404e806d000e002455b852722f525be4b78980a2f7052c09c4ab9872a107255bc149142a47bc47088e9050a47e254fc06d23e51896312855f0c512a6e2b4862a940f174431049fb8dbe1f924b7c6af0f6d1f860be82768f6f256c4a9831f12dd076e036801303b61d7619291f28eb32ae455d8449156d1d5e54f8a9b08922a7238dd17b0e090fa636c882287cf0454185c53b0e4e20ec3ed41db8296475429f8138830b47ac089411f8642076c3c0883b0eb104460a4809f013a005c00a81250222047c036832523e6061447882a512160004004829d11ee0a5c47c86b3063e040438d86c50e0a035c24a88dd06720cb4141830b026e17542ed85d91206243427d8694863f0bb44c4430b8292027c04e8017002a0494088811f00da0c948f9818511e20a94485829d11ee237419682830016000416582c311e604040ee871b11fe1b1438280d7092a02fc48185db09c611ea0c2c32d0506002c0048001053e0a8c14c82a7133e28044ff8a11018a282c2ed849b026e0b2c16189fb0202077438d8a070d8a138c382847b01ad04de359824b0ee21b5c3c08821064209bc31c411f824a00540098009000e002c0a4809f013a005c00c8111030a04dc46e80bd023d07760a684ff00c2048208fc0130012001c0058149013e027400b8015003204940888185026e23f40ee88f70c0a288403c890108720cac193832311ba05344788099023e23cc165921912121d5c8f8812109f613fc48183e911fd047e0ee8323024a00540098009000e002c0a4809f013a005c00c8111030a04dc46e814d0eba240c08f812109b613d427f8501120e23fc486831f0d6217743f0865d0d1220fc36d87b709860f9a08fc125002a04dc0098009000e002c0a4809f013a005c00c8111030a1d7448188fd03ba18145108079120210e419588dd029a000408f806111fe138c18f87e105520c2c189825901aa1c14362871b0206112448284a70a3e15628f3c7db1c8f20ec3e6430b88720cac175830b0a4a23e42ac898909661acc48547e185d6000447d810105fe0c1438d88f9121e1b1414286af0e0a0c8406b87870922143c3adc6dd0fc214ea302c3010eb623ea18fc4e303ba0bac09b80130012001c0058149013e027400b801500320494088818500020c7c16188fb02020bfc182871b11f2243c362870501ae12442878605193314ec3ec86e1108a1fea3aec125002a004c00480070016052404f809d002e00640888185026e02fc46e475b85d60c1c18788f9121e0b86357898883bb049400a80130012001c0058149013e027400b80190222061409b88dd0eba23c40648903193223cc0ee82e087d3138c2d983e885c3005400b88f111ba0b840a68341043e0024003800b019232640e841dd8d721aec35e890d1216242427282d30bae126c2d8845f03ba1f3c412875a99330b841128c9902ca01841af8c7e8ebb049400a80130012001c0058149013e027400b80190222061409b88f711fa23c446e875d05820cbc17282e9023a23cc486875f11fe479c1aa890302da17740e58e470b2217ea8f3c16d1c791ee624784a7096612b4482890b12060a342ed84e508f51d7e27485b507d307741f4875f0fc61ee23aec149013a0054092811100260024003800b013e005c00c8185026e23dc8f388dd029a23f4478809906820894116821f11e6242451082cb0d6a01e4480875723e2048426d84fb09fe140448188ff121a17742da81dd0d1a1d74403883ea3e3053408f91f08eaf1ad416580070012000428185190a4a147c483890f120a0bec91080d50e0a1b1438d81010cc6076c34e91fb0ead48861428605243f0c843fd921b8efe47ee4238844a3e310e447b8559091e129c25984ad120a242c481828d0bb611ec03384dd120e0f3426851e78012) (ReplayFast.packedGroup 6 0x1dd41708705043e05342e48963132a264414286b30bb60c7c09b897305822a7a2e4c0d312d2258414685db089211ec4b284e312862572170c9870e0a23a215bc21f0f720b8421c85c90d921c140a682b712c62654359831f12e60b6c18083410d6e18944cb860118e50ade06989690eb20adc35b896d0c4a17fc63942b7829a0d04187830112da25642ff82b712ca13d627a8a5e8eb30a3435982c105d20c844b587810bb21b5c34fc77104950b8610f814d0e0a257c14282e10eb2262c359831f12e20b6c1a086b90d3e2632170c30f0602263c17089708f732554364877592ae034c4a88705860e1dd2364c51f06da12122e4c439043e1aec2c892130eb212c432683b10b9a0c3c1838a9a848b01d40a6814900da1c1449c8439048a123c29f85470aa2129c25984ad128e252c4a2828d0bb6112423d894909c6250427fc3cd15720fda122c43900ea04bc096814900da09144a586b3051a18144a380d31276172427f86b9129a1a7e1678a5689ff053427f85588b9313d427d89490892251227fc28d0d6614642928949129e17fc15b893d0b92089427f892e856f0a3435982b68c0b10e428f836d0845091621c8075025e04b40a6806d0d76164490984b10c9a0ecc2ea89470bfa034c515893b129218544a786af089225142f582451299061600980090016027c04e8015003204e408a80b7029201b447b818503de087c302877511f21a7c3ac890a8d3f04540a68139002a02740a4800900021acc146831f0d3e23ec04382db0de60d0436486b90e0e243406b82cf0bb2125409b4775843e05f4103469f851a1acc0a6831f11f60b6c1a086b70d72243c48682f70c020b3c0ed869e8eb3053435d85910682072c172816c830b052404c806d0e0a06145104245859e137c32a869b0d1221144238836830b23dc640814d030a242c1468245091e14fc2a384a7095a1ee44828903121a176c174812108f647c43abc4e303ba23fa122c8f7190212c412242b78586198c15b45c9829a0b6c17f834089ff0b2c90f44b18872053428f836d0ab20eac27d826389fe0d7a122c8f7029a32040c2890b051a10e44828495017e240c2ed847b0892136c52f8906830b10e4259859124260ecc1d8846906da28ac4818173920a112448341158272044400c8015002e02740a48007022a0a0c0b98185123628144df829f054e04b454b84b1158d0616141829d05460a944a988fd11ce23d44be4173822a0a0c09c8111002a005c04e81490016001c0048173048a23c446f8075025a01dc489891f04c6061416382d112320734488426388720ce419a86b30d6a24a4493858b0b9109161418149013201b425a829f05320a9c4dd8245025a01dc131875702d638923abc339066e1dd4032875702d63cea3abc43906aa0fd40b58a2b0ab2312c292851f0c4a1d643ab8f47131211e45554775839a1dd2131ca9915a612c44e04245933e27fc5088a01059a1acc08987270e521b5c36c87810ee60c8413182449377052455b8075025a2a244dd84b115252ade4cf89ff142228044fe82cd0d660bcc0c248f5825a12c616686b303090f9e03c807711e905ce08a82a3052e0a7419a83250272044400a809900da002c00380090026032c0b980651c4a38a455b81a5040d05ce256843f06aa3cec0dd83b2822b04e40888019002a005c04f8149000e004c0b98115123628144df91d5025e123c25884b715822b1c27386b307cd04560b981390222005400b8149013201b400580070012004c8ec88f100ea04b409780771226045448f4a9f86020d0208ad1d911be23c454f8bfd180238947158bff02d605a45158253043a24941a08e2909c20c3c1808307022a24b448c89170e4a198c13586e1108a1a6a54fd1d9153e10e4194832b060e245c0698923094e147c1b68559075610742338768953f10e48ec8c5900c6019410e8a9f05be0fc450a84209cf70d541d54c5981961dd4032821d06aa2a7a52fc5190ab11c1638288e0945710e428c823d157215641e684ad06bd28562a18545068125be2e8827a9287146421c875d879a10822e5c6bd0b951c1603c8077144108f627784f106bd05ce52f81390222006400a809d029202640058007001205cc47e8075025a24fc11e80c10eba28aa11ec7750a66254c473823d019514ce1878301060e25ba11ec2cd02261c9c36b8781043e2a7c3f0846708d2256c14291cd064225fc35682e70d2905ce11e82390a660c9c52f81390222005400b809900da002c00380090026250c50a8e2b1c5205cc55b830f0e0a07fc0e447058b220e8c1cb87050a3e121255bcab71275285621c832700c601940b281cb1e760e5c1f8841e928708f411c853314be04e40888015002e002c00380090026250c7148173142a07bc62c4a15942a2ade133826b1c4e38dc2b5818a92870c9c04c806300ca05940e081cb1e760e5c1f88f3d1e7e10140ff88e1920201d44a142418f020c8211ec53306560ca41758a5f0222005400b809d0292002c00380cb095a2adc7158bff1c52119c2348e352426238421c85590a061464292851f0e0a0bfc0b9823d04820c843bf87810dc21b5c4228727022623ac47788ed11ca11e4331869a91c304440038ab714be032c7148bff095a14cc00a8017013a004c47081ef060e316673d81ff1c4d2ade52f80cb0012002c04c8111156d))) (q (q (ReplayFast.packedGroup 6 0x10d435d8b4f0946051c02585c9814a140637e86d90e26038a27fc6b90d6e2d443568543067e0cac27682d50a760c84098913c88571adc35e8b4b0d722d442aa854b085616c42d78ae516621d342e4850107fa012c02f8061118627440a4821b09da0b5427f86fb0dae1c9c08d474d8d6e1aec5a7855106720a4c3648719a3aa25b22e4c6b70d762d3c59d849b0d722d442eb86bd169610ac2d78b310b622b94356833d066618f441186d90dfa17245f3848f17e6230c10d85fb0be613fc2af81ed02ca16522e4c6b70d762d3c59d849b0d722d442eb86ad0c7a209c36d875110461b6437e86bd169610ac2d78b310b622b942aa854b067a0ccc30284ff07fa07b41d381591a6606842fd8165156113fe025805f1186052427f442b8d6e1aec5a786bd16961ae45a886ad17d634ac1ce83a70c0a10ac40186d910461b242e48b3b0bae126c31e45c98d6e1aec5a78beb0d9234ac1ce83a70d7a2d2c302842b10061b643a78cf71a1a0dfc22985c9092a128c4b680311562068400883690e0b0d44371d1410f2d1b261488293156200c44b645c997d634ac1ce83a70d6e1af45a586050856200c36c88230d762d3c35685c90c7510ae35b86bd16961ab42aa854b0a86170c217842b086a2cc459b88c307fa029c21146058432086c558802f118517262fe86b70aa2150c695839d0a673434245847d1689140635b86bd16961ae45a88355166216bc5f583a71a5513fe21a80a489f70b54276863d0d1a13d641084db907620e2258c0c712d9123e2aa833f067a017c05a447b8e7e0f9e3eb879285b71ae435b8b510d762d3c59d85d705b50c7e36f8718863b1aec35c833d067215842fa856d02ca070a185c2550be90bce276811a85c315743c6882d0fcd0b6e17082da85d3152c19f833302410b8635b854b067e0ccc170812113a10b8635b8543067e0cac1708b2718de03bc89e42e18d6e150c19f832b18de0b0409d8cb9148215b4092818b0402311216dc6b70aa2150c68a848508ee2d12160c333065605c415f4299808a0f1a144c451050700143e387ff0d95098e41686e2848b1d348d48368830b049452541738d6e14942ac4139844a05940e04137892a1acc14482f30c060c8431d83e90f05045621f8e7a82230c2c08d409f8656150c09e409d8032005400b809d013e0524036800b0012004c0888139022a05340c282830672098c09b88f1123601dc48f8439017e2484174848f0a7e151c25384b3124624a40698449122e249414a89150bb611ec271891d079a2ae41fc806102ce3cea09bc263065a0a0c0a4809900da0a7414b82a502e60a6403b82c112b625dc4a9897d01a61acc4bd87b705b625e424d85db026e0b2c167893112fe0774280824485b7147c19c814d09f6129412284370ab10916196814d048a0482160c2a5052e0a7419c8283017e0b0416d82e109ea258c4ab89950936176c09b82cb126a0b0c0e6897285c3129c36442db854a0a5c14e828312aa257c4c589850d66126c2ed831f026e25c416581cd12650b060a6846d01a613d44af895112d2126c2ed847b0872136c27182e112ba146427f4299854a0a5c14e8283029223dc47c890b0d660c7c8f680bf1206126c2ed813705963012122c1cd00cd05ce14b826300da0f9c49d88e102e601d4069893f0c0a251a0b9c26307ce238414b893b054a0a7419c832d0506052447e88f7121602fc481849b0bb604dc16588f302e6129c482875708f505ce21c84b1048a05ca131c3390506052414f82a305320a9c16082db025e01dc1318a97154a2b1c359831f15660314560849b0bb604dc16581cd1509098e153829905460a7c19c8283096a031418e8439048a14cc1318a9d15b62b5456b86b30936176c26e82b68a67034c5568a9515522abc26e849b0bb611ea18ec28315a62a645538acf0d66126c2ed831f026e2ad416581cd150d0b6e153829905460a7c14189ff14022844359831f018a47b4505849b0bb604dc165831c85830b04502807515190b0616084b5018a0b6c03a8a8b01a6098c54842db887209145058a0f04c6112450642c1858201d403b8a8e858327f403c8a08830b045409c81110032005400b809d013e0524036800b000e0024009818505b623c403a812d025e01dc489891f017a245416086ad0d721aec5648c0f12510b0648a891b08720534160892105d2123c29f8547094e12cc491892908920a342ed892508f6138c27f891c85d3248421c824504c6249422489228583246c25682c084c710e40a6851f06da156413183aa8583245448d8439029a13ec2ac85250a3e24b449186af01a6245c18382c1068208740b3891105960ba4494828d0bfe487a174cf3b08d2193c23b83971e790b0648d82c105ca0ba40b3891115921d7c48e83551e750b6e0a4806d23aa476406180c5091e14fc2a784b70956281454b8ac1158e2b0c03b85db051a112455f847b158a138c3ae8abc830b045409c8019002a02740a48009016e061447e8075025a24fc05e821f029a254c29982db06821ab435c86bb12fe303c4be42db85b60b940e94185822a02f40c244f592c2034c4c842e181a625842248964856f14ec8f3845e850b14ec34d91fb0fb109160a684f4830b004c004800b013e027400a80190272045405b8111029201b40c2812d025e01dc12282b7091e154425384b3095a) (ReplayFast.packedGroup 6 0x16540de81a9016a09e4464812b0292086c2ae82390d721aec2fd84530d6e1af45c48b8d0b622bb41678b8b0fda1b343e38681045e2d5c0e68b03026e1132340c4530d3e3392123c6b70d7a2e2435c8b8d0b461aec5c5828d059e176411c85c302b222043568757048e1dc436b88210c7a127c5b7855d02d6162434047578b861aec35b8b8b0d722e342ec86bd1712168c440874d0d0215723a6c3390656159c2b18cb91ab61d1613c826902551a063f486c50f321d143f386c10f1a1aec35b8b8b0d722e342ec8bbf18420b3c2e188810d7a2e242aa833f067a16542c9818d037a06a41bf80b517e632e4464800702ee05e410d834f026e33f41b483971a29170e35b86bd17121ae45c68d2b0b46220435d8b8b0b8634cc2ec867f0bae34ec34085d119aa34dc5de87198ed61f1c119869f8c061132340c6b90d6e19d4154855d22b633522e1c6b90d76170c18546058fce15722e1c5d50d6e1ae45c68d2b182a056435d8b8b0b9e34ec12a8681163217ec2348453051a1ab4679800f06a6092c3c687710d821b5c3e08821089a125431e44ff8aba44bc1e344fb819227a2258c6bb0d6e2e2c35c8b8d0bb2175c58c8b7f0192031c4f48983028a13b416a811b09460a4c071848f8e4e20ec388442b8db62012035c10b03ae16c4028806b18310b6e35e86bb1a6632540de859a842b2f845ee838517cd04ae35b86bd16960b6c59584310d762d3c2b986b916a2123c57285b10d5a08542e188050db61f7c3c284b11a86176458a812b12da0a4c0a3842b093e032427f89d0891f1adc21586bb169e1ae45a887590d6e1aec5a7812b12da0a4c25886bd16960b6c5958573093e10c435c8b510d5a15542a58d430c7a16bc4138b310db61e94247839109f60d0c1fe448f8d6e04ac4b682db1656004c011848f118504ae21586b70d7a2d2c35d8b4f05b62cac2b9849f0d722d44356833d06661c6430280c7018a2c544e882cf051a18f4095882103da1b5c0ac869e8c0b10ac35b86bb169e1ae43028b508e3312c421586b70d7a2d2c35d8b4f0d722d4457285b11a8618162ec8718896310ac35b86bd16961aec5a782db165615cc21886b916a21ab42ea86050b26157c2fa84b115ca08542d882d30b86200436b88390d1a13b406489d08963181435d86b90d7a0b6c2c9855f0bea159c2cd85d508561adc19e8339066604e40b2801303da12c427dc04b0d6e1af45a586bb169e0b6c5958573093e10c435682930c7a208c36c812b028e1bf44e8805b1186086c052412b80961adc35e8b4b0d762d3c16d8b2b0ae6127c35c8b510d5a13ec09585af1186017c59846058baa10ac35b86bd16961aec5a782db165615cc24f86b916a215542a58d2b0b6216bc5728b310c0a0ff4025805f00c2230c4e8812b05260a344b68719818e2c52302c46908570b6c1ae86b90d6e2d4435d8b4f1676175c35e8b4b05b62cac2b985550a960ce42158b3107fa012c38c86c91a8616c4572805f00c2230c4e8860505220a3455891fd16291c662a585550d6e1ae45a886bd16960b6c595842b16620ff402586bb169e15cc69585b115ca017c03088c313a21814149828d12da02e458a46c98d7a1aec35c85f30a67157c2c9442b8b5e0d1467b42db8d6e1af45a586b916a20b6c59885af1a7d0b6e16d80130d7a1aec2aa8551085614cc1aa83b322de1652299c6b70d7a2d2c2158ab105b6004c35c8b510aa20ce429985b115ca123c46180210e3114ce35c86b716a21aec5a78b3b0bae1af45a5842b156215d41eb8d2b0a66350a215c2db00261aec35c85550aa20cf419c842b0e9a350c36485710766072c1aa82550bf51b26215874d1a860f5c69586c90a670b6c1bf86b710fe1aec35c85510a8617ec2f982390b9a351c66c82330eca1b043c6875719ee0e5c299475780160d3a364c42b0e9a1adc35d8b4f0d722d4435686c9018202fc58a89d1051a13ea3a6c6b70d762d3c35c8b510bae17643ab8b3a88570b6c00986b70d762d3c35e8b4b0d722d442aa85510a9616c43a68ae5091e230c21583fd0766012c030857113a2181459d86c902561d662ec875781822c52364c6b70d762d3c25180bb12d904ae35c86b716a20b5427686bd169610d410d81490d762d3c356833f0255181635c86b716a20b5427686bd169610d410d81490d762d3c356833f0bae126c095c63d1042208c36b86d90e4e1bf43ee8119014214ec095806d013e2902215c6b70d722d443a686bb169e1ab41a183551676175c24d84e5085615c431e88210dae1f3422f442b8d721adc5a8835516761aec5a785d70d7a2d2c16d80130b622b9419e8339039605942fd8d4e85b71adc35d8b4f0d7a2d2c35c8b510aaa154419e8339085615c42ba8ab105b62fac1d981cb0b6216bc5728b3102ca0d5458a85fb0bb22fca16dc6b70d7a2d2c35d8b4f085615d455886b916a21ab43028031005e25b44618147086a0b6c59885af0d92012c05287010dba20242df46c98d6e1af45a586b916a216bc60c80530eb90b6e35b86bd16961aec5a7842b0aea2ac401788c3006225b436486050aaa152c3ab83fd06aa1d6416d8ae500a21d7617489d085b71adc35e8b4b0d762d3c2ba8ab10d720cf419981ed05b605942fd47598d721adc5a886bb169e2cec2eb86bd16960cf41998c19184216c42fd921515c91d5e35b86bd1696)) (q (ReplayFast.packedGroup 6 0x1a0224ac111067a0ce4199832b24121252402c5550aa20ecc35e86bb0d6e20146958bb516ee15e456f44958aaa15441d986bb0d72150c19e8339092a072c0e482550ada17d41bd85cd090d12562aa855107661aec35c86b70c6e20142d78bb916f626745708573092920162aa855107661aec35b8d2b19ee2fac1c68b790aea2b2a401c02517cd200635c86b70d762ee435e8bb70aaa15441d98b7b0ae6008c5f347ed8fda16bc5da860317511fb635d86b90d6e2ee43018bae81931aec35c85f5019217ca3f4c5b315f91f9e35c86b70d7a2edc2aa833f067a0ccc05a81ed11b62bf402a85b31831091e35e86b7048d1f361c38d088c6f1af435d859b0d6e2ed44cd8adf16ee15e424ac02717cd112667282671979091e2d785b515f5044622482470baa01ac02581110ae21aec35b8b8b0d722e3435685510a860cfc195813b14ce050c3c089e909da0b5408d87270dae208431e8637092a17f42438b808f031aec35c80bf017a17ea3bac6bd0d7615542a8833d067207041d585670b251d36234835e8d930ce4195827a897b0afc0ea44498d6e1aec5c58293051a260c05c8b18848f1aec35b8b8b0d722e3412383390666095c58c85d9051a0b3c08885710d5a15442a58543097a2e0424a863d10421b5c41c86c908d62dfc27284490d122e1c32884d28d930d6c1cb84771a2912f608885510a8611b425e835b072e121225ec6bb0d6e2e2c35c8b8d048e0ce41998257163217643a6818d177e325414682cf0d7a2e2436485b1022215c444086ad0aa2152c67e846b00222dfc0af849b09ca1ce439f863d0d821b4441088230f821e4c36b86d908a20d3c41c87dd08621a2425e853a8e9b1adc12383390666095c58c86bb17161ae45c685d90d7a0444670874d0b291b26364818d02221af435d86b70aa2150c2ca85650ac634342418d4708ea2e02364c2471916044435b88810d762e2c35c8b8d0f022dfc2eb8d430bf60d7c364823919ee0dfc0088775069d1e0666c824719161adc44086bb17161ae45c684530f9a33dc00883530f021e3411c85d90d82350c3b287c10bea17342e78d471a96113422786030cba08da3e6c2470d761adc5c586b9171a1ee458c85d908d2350a3dcc3390666485a3dbc3a706b51e061a9877588f605823afc6bd0d76159c0d9859480d7091c35b86b9171a1af45c4854b067e0cf419981ed15da1d7c464806b024227a23b5c26702551d7e12386bd0d6e2e2435c8b8d06660cf40f68aed0b6204442aa8543067e0cac05a80b105d227a4633813b14ce03bc5ab82c119621d762b381b309f708040c344b1a292207a088c6bb0d6e2e2c35e8b8902222b342ba8bbb04320a44199833d048e13ec0f6804b0d722e342a1833f0656318c09d8a67024e47344f4805b016e2324019898305e700845f341118d761adc5c586bd171213ec123833d0672072c3ae8b6f0ae62eec218849f066607b402586b9171a1ab42a1833f06560bcc05c80c1017a00d45bf89e90276029c27382d50222299c0978c3a85e7091c199833d09f607b402583390396004c25886bb0d6e2e2c35e8b890eba2dbc2b98d331776127c35c8b8d0d5a2c642fd82cf051a18f441080bf0dae27a439382f28ebb0ccc19e824703da1adc02580130d762e2c35e8b89005e00c446489830292086c21a80a509461d16149850089f7091c35b86bb17161ae45c686bd17120cf419c8aed0b6234ac2b9857516de2b340e5802f119201ac4f4806705d1091e27d824702d10d8e1b18719a2761572123c1e5048d1b3635e86bb0d7234ac6a185930abe17d227dc2470d6e1aec5c586b9171a13ec2ec85d716322dfc0b280c900d113ee123804b02b21aec35b8b8b0d722e3427d88c90d9a27a403484ed05aa059458c828d0df7051490246cd848e1adc35c8b8d0d7a2e2402d86cc89f71adc35c8b8d0d7a2e2427d816515da16c412a8d4289f71adc58c86bb0d6e2e2c14686b9171a0b3c35e8b89086a086c0a48247009605643568543067e0cac12587710dae1bec3c080a1064201b4096813f14cd091e0ac86bb0d6e2e2c35e8b89048e15cc2ba8b6f159a170c46484fb02921c640b2874516311d661258a550e211d1635d86b717160a3435c8b8d059e1af45c48575159a15cc5b7824b0ee21b5c3888745002600c44c187578946038a3a2c5710aaa15441d9835f08d2353a38cc4fb0d6e1af45c486b9171a1b3657685b1238a350a27dc6b70d762e2c35e8b89048e15cc5b78575159a170c46486b9171a17642eb8b1916fe0594576806b09f5170e2aa833f067a00bc05a42478d761adc5c586b9171a1af45c4824716321d5c2e181650e8a2bb44f485b11a8603242eb8b7e8b87170c34f86b7048e220435d8b8b0d722e3435e8b890b2a158c3ac8339065609e4095875d0d9a32c41348d468d9b175c2d1867f0aba1fb4366875f0e3232f23afc26902e235823aeccd9193e19fc0b88ce88eb3170c35e86bb0b2a1d5c3a68ce08eaf1adc123825516311d1635b82471632170c35c8b8d0d7a2e242aa833f067a05940de8aed016a01ac464469f8d7a1aec2b381a90b29091e2e186bb0d6e2e2c35c8b8d0d7a0ce419582390bb2091c6a185f519b2157c2e685951a8e06a4340c7451961091e35d86b70d722e3411c85c311021af45c48555067e0cf419c832b0b46091c2fa855f0b9a) (q (ReplayFast.packedGroup 6 0x13b435d8bb50d5a154419982bf0ca201ac5cf80c101762c7c4cd85d9051a128c0678689175220e424386d70bfa208431c406b8d721adc35e8bb705aa13b40a280c90d762ed43568555067e0cf42eb849b0d1220e441e88410dae1b6436e87110fb61f3c396853b08be1f341f1806b079a2e64216842911ae2ddc05a85c3005a004c56f899b0522038a3a8c2d509da1ab42a585430baa21fa393c3fb048e0442274c5d9051a092a124c0c70075084616a811f89da051408d40c98d721adc35e8bb70d762ed40648b1f0bb223c4540888113360a4c251804b0d5a0ce419580cd025609ec2fe863910421b5c393819d023e27da0cec14709da1f3208fc6b70d761af45da888113360a4c25186ad0d722edc0648b1f0bb223c454080cd02560ce4195827b0bfa18e441086d710721dc4167833304921e0405f8c6f173e13943448651056623a2064c8e70d7a1aec064811f0ace165208fc0c906720ccc08f86c104ad047e47386bd0d6e03242aa811f0aa206741d8856d031208444788a810d762ed4440899b0526128c0a386b9176e1ab419c832b0baa09ec2fe85cd0c4218e42f9836d10460d545cc86d90222144c21387dd09d11b6e38a82d3900e1d420cec2110026067416980c90d8307940b442118192047c47385550aa20ecc1d480130ada06240ce85d5042118de0a386c084231adc35d86bd176a22044cd84a3028e1ab419c832b106e17f413d419d8d6e1af40648adf11ce05bc35d8bb51102266c14984a3028e0ce4199825702b2038c38a81e50db62bec3a882110339047e44080390c6d032635b86bd067203248fe8afb0666095c0ac88f1150222044cd811f11c1032635b86bd11e22a0435d8bb51102266c14984a3028e1ae45db86ad06720cac2ea825504660b4c066812b04f617f42e6863910421b5c06489f709da2112169c6b70d7a23c4540888113361aec35c833906561ee42f985cd04f6238208fc6b90d6e1af45db82d311e22a0447386bb176a22044cd8293028e012c356817d161a0be4104811e91e7209438947838f060c82478c543067e0cac09d48e9857e2daa473c6b70d7a22044cd86bd0d6e150c19f8339065604ec13b8a8111c3033409548df86720ccc12b48c983ca0742274c4e90a7517260a385c891871ae435b86bd176e1aec5da85d70bb22e7c0638b1e9103012c19f86b90d6e1af45db86bb176a1ab42a58543065602ec05c80b702762e7c58f85fb13ee2a0427285d7059e2efc3e68c6f0e5a03c436e8bb3108221fe26986510d1121162aa854b0e4e1f3402583fc906f0a4c31c80e3102b20a4401c7e30e2d15de2bb88028f9b0b5408d42158f9a0854675838b19e51dae6708cb906720cac3b548058dba051c38b80e28ed709dc3b542f38aea0bca3f3c6db0dfd1e4e423872e8d9b15442a184848d8b1ae435b8ba11a86117467b46c181c6123c08d46818ece17a64178814846708cc35c86bb0be6173436686b904661aec2f985cf0b9a1d34088833906561b12119c6bb0d7208cc06085f4892b0acc8ac430b82a6055c63e423382221d3418584950d0208cc123856d0aaa15442a1833d066617342e785e90e7207b43c086c100ca121c1da80a70fd91ce60d3816a846715b42298cd90d9a055c35d86b90d6e173431086230bea11b412c8239089a460411946d18d960012366ccd906720cac13d87391a8d1a06088879302561b442e686810aa2150c24386cd08911b4624a8793025604442a885430fce121c36847ed88420df23f3c6bb0d6e15a4311479386720cac13b44958e9a0c2c08886bd0d761ae435b85550aa212541d4875f0f2617342b186230bea03242ca8259047209540c6802f0fce091c6588cd90fd305548b547e7867a0ccc03281ec8f271d34185875f022215442a183390656120c13c812b0da3112434086cd8d7a1aec35b87ec892b03043a685d502221aec35c8339065617d42e685cf0da21254362c27b02561b041ed8cc504d633fa360c54b0a86134c1e98793199d125667b8d0d070a1b32185c111092a0c2c36287cd0aa215541d586c106161aec35c833d067220140e582550bea173436847cd842a0e343e646d18a86154424186b70d822dd468684751a8d1b1624a830b0aa215541d5811117ba33ac679838b0d8233da185c5510aaa0eac35e86bb0d72166c2c987750abe0c2a360c6bd0d721adc5bd85af16ed125635e86bb0d7212542b285950b2606341bf86d10d821b142fa85cd19fe1b2439cc26b02551b1608884950aca1af435d85950b260dfc0c68339067a1b443608cf717ba055c199832b0472095463f87390012058439d86c50dca1e0403280990051091e35e86b90d6e091c3f48bb68d831aec35c86c10f1b17d406085f28d83063408885cd0b9e1e3411c8255106e1b0239cc33d066607b412387e68d83055c5f58d4b1916002c0b087390d821d9411a82b318cd1e362e785cd0d761ae42fd8453108a2fac6a5800b06a21e3436087c1089e12e426083d31a392116088883787b61e4e2a5854306720cac269827b07a604ac1358d248da3044435d86b90a96150c66c8cc507b61b446678c7d04aa17d41e985cf09a51b460a981110d7a1ae435b8011106e114c1a887930da21cfc0af8cd90b6616d45db48378d761ae42a585430be6173c66c83db199e209e26983d28d0333646a383390656) (ReplayFast.packedGroup 6 0x1c9c35c86b70d762ee403586ad16f610c42b9849f071e0b6c3d387e3101218dc46d821b0b8118de02a82150d721adc5bd833f0aaa0cf4058863706ba0d6c02f80c102d918de03586b90d6e1aec5dc85730e4e15442a58cf30aef11ac22e8ba0842b1af435d819f8aca164a02ac6bd0d6e1ae42aa833d067e015405988db033e15dc35d82150ace16542a885430672108c3e7817d0d9a03ac31287371339085635b86b90aaa0cf419f80550166208446d419f8d6e1ae42aa833f00aa15442a1832b033e0ec434f813d10fd067e0cf86b70d72155419e833f00aa02cc46d86bb177201ac5bd8573042a30ec5f3809b1829085635b86b90aaa0cf419f80550166236c34f8820833f1ae435b833f0a860cac31b819f0aaa0cf419f805501661c9c35c86b70aa2152c19c86c50b660eac41e8b7b01d611ac10a80cb0d3e237a362c6b90d6e155419e833f00aa02cc46d8543083a1ee45cd45b387e201921c8c4a3086a086c0a48573004602941c887030f161ea20cfc19f0b6518de09e8a828b6701ac35c86b70d762ee45bd85730d7a02dc4ce88390e52164a0cfc6b90d6e02dc4ce86b70d72155419e833f00aa02cc46d804b00d6086c21a86bb1772128c2a883ab052617240108ae10656150c09e8a83017e1b3441e87690dc218940be841d0f9d015635c86b70d762ee4035801300aa15cc2ba8b7b15c20864018802f133a236c14984a3086a172435b86b900d61aec5dc80550ae62dec2ba8ae1005e236c0cf81a7104114d6025806b086a1ae435b86bb177226742518293028e1ab407187170fc620242df82e913f21b740298afd171a05941aa8534833f012c03586b70d721aec5dc80550ae62dec2ba8ae1005e236c01885550aa215c41d48727033e237c29ac2e90195067e35c86b706aa2e3402980bf13f1015635c86b70d762ee44228751108a086441c83a70a621adc35c853511b60524009819f0fc61c0405285b310161e2c3aa87170d762ee402a8ae100621d5c4ce45b380d61ab42e0405580961ae435b85550a960cf419981a102b20ff40f68b8d00aa2bf20cfc6b70d7214d446d88451072086400986bb17721d4c410816f03662b84148819e8a6b211441c83a70432004c39386b90d6e1aec5dc833f0aaa0cf4058802f005a012c570899d0522051c251863711022e842d98afd00b627e429a80e3059a1c5c59087e311be1d4c0ac81a08b671adc35c8b8d0e4e01ac2d986c491031c9c2a8854b08d518de35c86b70d762ee4251804b0e4e15442a5805f00ba2bf44fc82d10a6a11ac5d0453589ce18da298c0130d721adc35d8bb900d60cfc2aa833d0a6a14c421a842f11b62e34058802f005a017c02e804b15c2267457e89f905220b4431b421980d61ae435b821904362b8401788da904315542a1833d0656208243fc83d1505211635c86b70a860cac19f813f15061af435d88390b3606cc41ec6bb0d6e0ce419586cd04ee189437048398d721adc2a1832b067e04fc5418c3b1047049463148218846081c3e7c6b90d6e2e6c588807918811ee603b8c408ee71f8c3804771843610d405046218d761adc2b186208e6f1ae435b833906561cda3a8c29105262b84018899c8e6f09ec36b472f88ee2eba396c46906b91ca635c86b70aa2150c24284f50daf1b5c5a847278d721adc35d833f0a860cac3c685cd0dc21c9a37fc5cd0df3158c2b043158b121582089c14900ee144c05086f90dfe211c403872f0e5604cc18a81128e4f04ec54147258a96150c268457780d61ae435b85550aa20cf419c81cb07622b842bb8b7a8dc31ae435b85510a860ce4195848704f62ebc069812a8dbf080404b46dd80d61ae435b85b100a227e236cc39906b51b5e35c86b701a22eba346c7e30e59170e2e6856089d315941d940c9819227d44ef80fd137103260648a5301e22da2247c54b0a86134a123c41507a908ce1aa83fc822f1b7c39b40c981ee03bc53e406b8d7a1adc064806b05d227da035c0c90d721adc35e8bb70d762ed42aa833f067a0ce4199832b022e02d490488d7133601ac0888053178e008456f82331842176458f848f048e3062247c33d06664852035c555019201ac2a583fa822f1ae435b86bd176e0b5427686bb176a004c2e18b9f0dae045c4cd84a3091d045e36b806b0d721adc35e8bb705aa13b40a280c90d762ed435685550a960cf419988c3018e2c7c08b87290e5a1b6436e8773108213a4346815903da1c9a36bc06b0d7a1adc2a58543067e0cac36b45c380d61adc35e854b0a860cfc19585c30daf04ec54080f109a22eca2e1c6b70d761af45da849b0d722edc2eb806b05aa13b40a280c90d5a15542a581170e521cb436c86dd0f9e210422f868d06860fe4088823307ca3082247c1450526038c247811689eb0ce419582770ad609ea035c3b50d7a1adc0358bb30d6e1af41958543067e04ec540850b01e21ae45db82d509da051419981170e4a1b843e984c90ca21974474406b8d721adc35e8bb705aa13b40a2806b09ea266c461811718de1cb436e88410ea113d635b86bd0656150c19f813b15021ae42a8854b019e03345d4812b09ea134c243861b0ce913d635b86bd0656150c19f813b15020334067806b09722214154918318a90f8e16a84ed0d1213d431c406b8d6e1af41958543067e04ec54080ef16d604a435c8bb705aa))))) (q (q (q (ReplayFast.packedGroup 6 0x12e46a98d1119ba055c23a826b23051e96620848f0ed70ccc1958201097913d636b8b730aea2b0a247c75709ea3104247876a8f47152c2a184d48ed7091c3b545c18b8215dc3d1476b8ad21daa3d1c6b90256170432b8b488ed70cac19c82791aae32d46a98cdd1a420554134812b0d761ae42608b49168e195c2ff918289eb13d43abc17119691d5635c86b7172a2e5c32a8b8e8ea346d489446218d721adc310857716c219545af46218d721adc3108b5c8e5344d441844f589ea1ca23a2c15722b11cde1ff83d489eb1aec35b85510a8613d2397ccb504ce3372367c0050d9e1d2a24ac15709291ca62a885431a221c9e241832b067209e435c8d57196a354c66e815504d211d40958b430cae19548c147178aba001436787ee8e2707bc8b844f589ea12143124703966618045c946d78d7a1c0a224c6d7089209ac64f470395b246845b846f38d7a1aec37947018d761adc0358bad0aea2b72379cb0b152215d458446e186d619860028799105e1b0a32dc65b0cc200aa36dd18708a11b5e13884488d9b46140bc46c5967e2aac2ba8b408c6f15cc56d46219746195c5d245e78fe215722e0c6b902562c8c32a8b248aef198c32e802a8a6b2b9c32b8af88a6330941f08d4a8a0332d40d38bee89d705548e1449f893e22b404088ba893f01dc03c8a2489372e145c185b115d510be0928087000a454c37943af828a0a3c07143ad8bce1582179c22701610ba61d6854f075d0b6e21f84f10ab1091635a85c08433111c05841f58d720a842f6864a827f0b54345411b8a7a15041fd40a3894e147c21c855880ab052402984eb023500b600291af020100ae35b86b90146267401680550e4e1aec5dc833f0a860cac05c8b2101762e8409d85db15061dac370856b0402061c015808e814700b402a801300da1ae435b86bb177201ac356833f0a860cac0a382930946038c38b87130fc6209441486fd02762a0c37085fd0c7615cc2ba8b7b15c2086401788db086a028a075c20104f6062a02ac02d00aa1ae435b833f0aaa15442a18339065603ac09d82db133a2a0c37085fd03ea2dec1d580cd019e2d445d7813f04ed07d635c86b70d762ee42518293005a01b403586ad06720cac2b980270c762b8440f88470ec203345a887e104ee2c440b7820f05f207d210ac24502f1015602a838f0d721adc35e86bb067e150c19c833306561b3409d8a830dc2158c31086250b2a17443f084bc80ab00b403686b90d6e1aec5dc806b0aaa154402a82151742126c17485730aea2dec57083b1005e00c4009821911b626740a484350e8a028a174c05505d1085602a821505d3342435c86b70d9a1cba10ac055005a01b435c86b70d762ee403585550aa215cc2ba8b7b15c20ec41aa802f002608640188b8d11b6267421781490526128c28080a280ab015403586b90d6e1aec5dc8b7b0ae600b419c83330656085416082bf195a15b4100856112de062a10acc6319aa00b435c86b716da0acc69d8171195a067e10081d4827f0db436f405587321ae435b805515c20ce435c86b7067e15442a1832b0276085435c86b7150600b419c832b019a0ba45a8836d0fc2025a02ac0550d721adc35d8bb900d60cfc2aa833d031a05ac0b480b9133a0bcc46d80b500be030e060835e80ab1ae435b86bb177201ac19e833903962b842ba819e805b1ae435b86bb177201ac19e833900aa00b4061813f071e30ec2b9857516f62b841cc81ca871f1af435d856505230e5c2c9413f818630cc39382911889030e02a80c3071e0e5c01687270aa2152c19c833308d6095c35b86b916420cfc39386bb1772150c1958ba10bb604fc541812518dd0e3e061802d00aa1ae435b86bb177201ac19f8543067a0ce419586370aea2b840e5802f0062236c4ce813f150601d403b8b111736448c1b686d6833f1c9c6998c890d721adc19c833304ae33541218b20818701541b086b90d6e1aec5dc806b16f610c42b9849f0a620e3c3d288070e2a067c5dd80c3133a0a4c07140c38d6e1ae429a8b2100d61aec5dc8b7b0ae614c40cf8bbb0862127c02a8361071e1e8c41287dd0d5a0cfc2a1832b018e030c09f8ba113f22a0c09784e70a7514d6298806b0d721adc35d8bb916f615cc0cf8bbb0e4e34cc218849f00aa0d841c787a5100e1c5414685db01c62e8405d899c833f1aec35e819f00a914c635c86b716f60cfc2aa8551067a0ce400980b311b6008c10ac0eb133900b610a86b70d72155419e833f005a02cc46d80550aa2150c19c832b01d604fc4ce8a83004600845bd8ae105d20db43e780cd0fc22d42174c6b90d6e033c5d74215805a1ae435b86bb17720cfc2a8833901d62674251829304290b6e5ee872717e60a4635c86b70aa2152c2bb421580d61adc35c8555067a0cfc01680b311b610d410d86bb177203742e482150ae215cc2ba880116f614d457042158d6e1ae42aa833d067e00b405988db00aa2f9c10a839705d100b60ac86b90d6e1aec5dc806b00260b6c10c8531005e00b4570899d0aea0a4436e814709461b6c071453185b601541cc85310432004c35c86b70d762ee403588db0d8a15d45708031133a0a4c25185c905d3012c35c86b70aaa152c17483fd13f2014c5c646dd85220682362c05505b60e7441c46378d721adc19f8543065604fc4118a8285b7004c0ac805506c2) (ReplayFast.packedGroup 6 0xd4a38dd1250e3603623ebc39900691f4e1f083c68f9b0f1c8a1834a8f8f0ffc1e547bb898611423d4c40506d516fe2df842b0ead1e9e30584510d2e12e433d479f89e2134a3ccc2f72441044e216811287c71ac41f146fb859a1bea3c5c6b3106d1e260a287ba875f12741d7413f8d6204fa3c3c1450f991e1614b87e08efb1aec909463d8d6618f231dc6b30c7504660a281188d371abc34d469d8d5e1a7234cc6af0d3118e635986388d0f1ac4343415f82a6057a0b1c15302c505860a9816082bb054c0ae40a582920292050c1490141038e0a380e28d131ac4344468b8d621a2a2dfc6b50b7d1dee3c5877a8e6b1f8c39a40058efa00123b7c77d0edd1c8e3be87228e1b1df438647218fae1c82385c7d70e151bbe3eb86ee8dcf1f5c3734763900e1d8a024c83b00911dfe42387d28eeb1ffc407471f8ffe1c7a3b8c8170ff91bb640b86ec8ed720bc3fa46e5905e1b923b0c82d10191d7e41687f28abb1fbc2ae453b8fca14ea3abc7df0a751d563ee853a8e9f1f6c29d46e98fb214ea190c78706411b4e3c2832080931ba402440058da60012361c6c3000904ce0a181328e4f055c8af423582ae08d20bcc15502f105d60aa817482ef05540bb46918d761a42179c15105e508660a882188daf05243b84115895a045209cc29d02711b2e35c91e88d570a748fe40b582a202d2057c151015d02ce0a880b2816305440584121829a048209dc14b0275171e35e85c68b8b1af42e246958d721a52327c6bb0c9d1aa635b86aa8c9b1aec326464b8d76192a324c6bb0c9104f60a5813c8d4f1adc35446938d6e1a9a172c6b90d25077617281dc8d3f20943a7465b864214ec4fd87888cb31dfc19045c186421e2c3c4457782aa45e2212c4750aed107e2128541083d10be021842e8b77011c2cdc3db22b9133e38185c082f7211c3b040eb83021aec35b85510a8603ac32c817b1a2108de1f881ec82f716ec0bd84cf0d3e0c2c35e86bb0aaa150c66e918b192208dc2118c4107aa12e42288c6b0f861f1c021882f0ffe1e643658369000a0dfc004859b03662fba11bc1810582067c12c82a9230608dc25c876707aa20bc1ff91a68c5344e439d45bb8b76133e3ab80eb81d63442241c155042903ae2aa854301d6120c3b58423099e0f440bd869f03021af435d86b70aa2150c19e833906660cac24286250b2a1d7c3ba87e107e207b40e844cf8a96150c26784830ed6355c2a88543090a15542118d21188211dc36b44838c5203ae075865b0906355c0bd869f0a86155421183d509721f3c185918b0db5120e2a58543099e15442418d530eaa3102075c0eb0cb715442a1872682f705ec68845018552075c0e9417b82f6060435d86b70aa2150c28086598ba244ca31bc157230514062a1817b0aa21214280457789824672280ccdd02ae355c35d86b70c4a096428084770aee196c36d45019aae337423b81572306456432f8659005505ee3cf817b0f4e0f541e884b90f5215442a184831a5e33748c58c6b1882055c22880430f861f1c41787ff0f321b2c1b4800506fe18dc895838b07e2140460e800d19211ea6075817b19691e9e2a1855508460ffc075817b195a1ea464f479f82f632d42ddcd530b7603ac62087a7226e4672075c18106720cac07542c18402062a0bdc16f0c520b040ea81ef1a2205540b7844902f61d2c3eb879f06560ce413c85510a86120c35d918b16821af459f919506d11f3e2ce8d3e8f7344e43b3462983021aec35b85510a860ce419582770c511ea665e8157194a1ae435b85510a86120c3d4836b0f3220bc3b387c308a2113425c87b9046a0aa42bb867719811ee622986bb0d7208e42fd8cb90c5e17745d54629890a18a237bc7d70ded1c0623e836a8de728e403b88be8d8b28fc03b88c08c4318bc30444f583ca0ff2247c36b0c121e7419fc7ff10310c763ff88328303060418e856922f90c76247806d030215b4195833d040e15a42b2833f0aaa15442a1833903a20c7427a81c303ca02c404f848707fe1fc204fc33f013d13d60c085690aa2150c24381810ada0cac2b485650672354c65a8d2f04f2337413486c4863b123c03681810ada0cac19e820703a215a42b2855f0aa2150c27a831d090e1aec35c8d53196a34bc6a78d3f0c5e2eac33f81711aad13d60c085690aca15442a184f5090e1af435d8ad117222e4c2ba8d2e89eb15941b78373100106062a885430f7215ac241848f00da157c35c86b7067e152c31086750ce6134404f918b0a861554247806d08460f442b585670aa21bcc0c0817f039a34bc27a86c50e020ea41f881690d76354c69f8c1d192218040ec8af48e07354c1358cdc8de7123c03681d10de646dc3e78a6900ea232a310c7b90ad6462c3dc881f03aa06042a885430ad6120c2a584d30a861554247806d08461aec35b83d50c421e9c6b08703172d207e199832b057d200627a8d2e8fe31bcc3e7c079010222aa3dcc48f00da0cac19e820703aa0b0465a46c58d7a1aec36247a98f5232f2379c06d0d7a1aec19f8555067a2c145848b0b144601dc69788b90de615cc059802f16011e9e3d38d108f5311d465244f58d7618dc27a47558a86155403684231aae344469085bb0daf10143aa46378d761b5c8d086368f4f101469047a582ae08da247c48f0ada15ac35b855f0d721e9433a82a90ce6)) (q (ReplayFast.packedGroup 6 0x1caa098c4a30526051c2aa854b15ae04441fd804b00d600ac35680cd019e04ac45a805f0c36086c21a86d70dfa1f9c1f481310c7217f436441318d0a1a0c36981310ead186e35b88d30c362b3245ac5550a962b5c08883fb009601ac01585b1163e1adc4e382d509da046434688410d12175c2ec8af301822b8a02ec5550a962b5c08883f706860fec025806b005616c407586bb0d721adc030805d143624dc45a80cd019e0e440958af715d2186c1b683550be62bbc0488af300ee175c62243e38aaa152c56b811107f6012c035802b0b621adc35683e303ba017450d8937116a050c09281270526086c36b80bd0ee62b8c167832087c700ac2a5854309a227d41f185d71a42011c2aa854b15ae04441fb859f01d6060435b882109860d545ce49f59a42011c56b859f01d606042a885430bfa121c1be83ff133311e440c43e38a96150c268802b163e348435b84c313ea266414984a307c52b5e56b8d21164e45dc2ae918d0f76319a593cb2708f2351a595c18d0b01236e3b585e90b02236c3044b27963e2c2c6a5411195ba044224dc1d70d7a1ae4898849a85c3054c17046cd82aa1b32592c239048605ac6484b1f963e34fa58cc7eb0f5e459c8bf8b1907852c7e58f8d210b422c940ab8cdc964b03ac690818122ce1fac8c4917f0f5e114c228846d06fa0ffc1e183d707b62c861af8cfa8f8f1f1c1be4b1f8982348258cc3ff0af60df258ac15508fa09c410a4b1194022aac0678916961b099c8924b0b8ba22b32584c6bb0d6e0ce419582770c492c165b380ef13e52a7e0218a9e96071bc40424ac19582352a24dc6bd0d72126a580c4c3089d2bf602383ca95f7451c1e14af980220d3a57ac37f06a12bb68b38aeba2ae449256ccc411aa61c0c23c8ad895cb07bc0e84ae182462b7e0f7809695bb01ac2d7802a95b708e422985fa95b3049402181091c9e036a56bc15719b12b5623c86da95a7010c8d24ad1949228cc06888fa959f0fc41e843638bfe0d8a566c1810ac11fce13587f295970f5c36c8ac095930bf434e4ac78ba2121a562c5550a8608042104ac3834e00e2560cd2707b6340a4a6c94d0b6d2afe0088352957306540bb4ab7834e05a223dc01108f52ad62d3844c9567463c11a499f831a267a558c00102bd2abe0ab87ea955b075c0af4a9b82a6004454d4885910a0daa554c90b07a92a7e0928086953b010c8d64a9b85c20d4254cc4db0e9d2a5e26084508c37186c3644a3d82aa1faa4b3c967019e28f254ac2670e89016601e8058952700440af4a91807a20023f6c08f090e1fb2547c3ff07852a3639d912d02f11b3e36781789517069c0c34805900a0c82544c6e306cd2a1e05b8064950b088c2e34a83861a04f2540c39506b929f66188c330ab1299e330836694bf025c0488a57844202d252ac62d0c11294e23c845094471ee48924a21835226340c4816b052a0c1c13d4a118d12136c1204a0b88f211324bcc259031125060de839d12f205a41bc822912812826134817893ff09c40bc49fd84d61e924fdd12d02ed27e6152869093ef04ec04b47e185be08741a044f38cf619d427987e093d318bc2c049df84d205d24e8c2692249270631785e0937708a42e3499f847205aa4cec269128b05e40c68944933705ac2fb818d0c5a05e43048997867e1d224a2c94502d526362b3898c925f11e4497499188ea0da24c7c4f707f526360d4818683b7076c34e498b88da0dda4c4c8230f7526160dd8983849e05aa4bfc4530972113a4bec44305e525e60de839d0b2d25de226837f08da0dea4b9c3d706bd25c64c0818292df0e9c1ae496ba2ae1b424b2d13f02bd258633d867305ba1a523f0c2e30d290a6e14d864a88f70d3c23d815e850310143f0427d85020c9413e47e18fc20d9a4aec26b0e8925660cc817892ab0e5c1ad4953854a192a4a7c6790d2a0c8c354494da39218124a5d1631059201e22687c50f821ebc8a083c7100e0d2a4a4d191069d251e20291b306d5251611c91249287002c36349418876171a49fc3cb127b1c24227493ba3660da249cc6970c1524d60048dd69033130c40c493384d6240a498c35f08a6113a497c27101b524b61cc835c92530e4c1bc49278aca0e5c1bc482d832620b248ac5651229249600491ac924309c4894491f9c72036a3d3c33f0f4d24768a283ca92331f9440d47358e6a1de248ac39706f51c6638c836892270f5c488c45306bd2436254864a921712e422849038486449247fc37f11f3114c1ae48f5832613aa474c6090af205e241ec37f107a0d72473c0a7006d23861c5836891bf095439c48db84b206340c448d7834e059a461c7e50ab9230620283c7228a0daa45dc35b06be0dfc22988b986d222168cc844c910312dc326487f801646b2423d1ad108b1db4892483d88a6113241dc29704f520e612791e0906f110c059483384a605b202cc09b00b120c611c85f6905f066c416c00902bd20961e5882388da0ffc1be482189860de41bd83ff08da20661e587090f75205e8c6873e901f0b9c34a480d889a4604892480786fe0ffc1bc48018136001c36386ed00b11ffe12187fda24a45940b147f5801a057a3f9d1c10bd218223f8c75b10991fbe13585cf0f4a0aa43d347e5a31a11323f1d1870f751f861e3837f07ae0d6a3efc6c30fbb44e41b447db8e120f223ecc44d0b4e) (ReplayFast.packedGroup 6 0x1e5c8a08af88af705440a5808e8ab7055c0a98c788ab30544465814b1156154406686f30aab0cdc194827a8aa305440a5814f130e224403b89048a9746cc3fb45438ada0de229cc55b000e1b0a298c0db06d6133e38687a0897b147c044449b8606147409d4471a25a44e41b4860302f111260aa82670d9d0f8e05a83d9844207421a0c4a90c990cf629785370a72195c1788a1086730a943be432b851a176431c431983aa074416c822703d90bee17382e485b7172c172858323fe1a5213cc0e7074a00d20c0c1d10602074a0bec06900ca089c05941718de238e4043882301b500ae01587e0827b00ac16d40a38056028a075c02b14550226015855880d70d04015c089030215842e88d53011206042b085cf1a9e3374075802b011205c40ab82790552074c0eb806b08a6117465a8c6b19f6067c3b4835d07320c646208c1d17de0f5c021880080d71ae404486b704f20aa433b84b903021584227917f03aa055c2e881710a860cac69f8cb518d6067c8b3813d188201ac592817d067a45f41ec406b889e1f2c3b787c10ec2449417d85e30b4618040354279805602240c0856104f219c407583d5082a0ce21ecc12504d628e219cc32b0a8604f404481810ac2174419c8c6b18820cf413d8703024a45f451c4279811206042b085d102e21ae435b8677097232d4635819f15b104ae25c8736813f0f5c1ff83d081132b341ec85d30672027c195827919ba055c6ab87cf0d761ae46a98449196a04ac8ba85e70aba195c3b7918d169a17fc04443d999ba027c56685cd1a9e1cbc04f8cb502ae355c3e787452382179c154912d0ede075489281ef164a0f1e0c6817486670aa40ea409f86660cac04f84bc830b2c1453d409f813e355c2a5854306720ccc19582bf09a609ec267409f8402027c69f8acd1aae152c2a18333065617341e3867f19c2311415f8c6f09a613141598184878f080404f8d3f1aae1f3c015854b0a860ccc19582bf09a6074c1e981d707ae16dc3b88aaf0d7230bc62a8125098a29ea1c8c0f113b90e3e01e91ac8633114c22e8b2085f71794227918d10210b863b78234850b0fc43db412d831a05aa044c6bb0d72113456d912480571aec35c802b01120b84096833d175504b6170808915ae04b401586bd0d7616bc19e8ba68143145417e8284811311e42388b1f08da0e3c075818106fa2b5c0968add0a1e34841ef83e107b200ac35d86b90d5a15542a1875b0eae21343f3869b06320bf417d842100da028404485af161e022c46c40898d7a1aec53f808911a90e3e5e1838f178104b6170812d08da45f41c7c1810d761adc503412d85c215542a5812d07ee23c401580eb03021aec2a8854306720cac585848704f60dec53a8b41073203348ea8994867b06042a8854306172b1c2b042e1963e355a096cb1f1aae00ac07581810d7615442a18339065615842e8827b090e2cbc1be812d089104c622e87d8825f0b841a94119935e0334475405b934a033c471402b830200ac900802b0232016c58f8d2118ea011c261812f0af603ac0c0833306560df45848ac5097904be07587a31a422b5c2cf8b1f0f8a1f043d7916307920f5c5608acb00d2126c1c78bf903ca34ec4178c9a80570ce4195827b0a861544243805b11e200ac58f812f0f46358423c8601139a28e459e80f118e904be07581810a861544243812e823303ac0c085510a860ce419581190ac21744243827b025f0df409680eb0302150c2a8848706fa0ffc6908ad70b3e05c46288cbd008e2662096c181158a062a08cc05b0aaa152c1fd88f1163e348429887a318ea207c261811193ce29940778b5480c3268450c80f71425016e03088f10d721adc08887250cee016c1548d2115ae167c05e878102da3154637830b22c23132088c05b02e234840238ad70b3e03ac0c085510a8615842e881d1090e0df41ff8ac5133232f202dc54b0666048407581810d721adc2aa85510a86016c26886770ac207342e887ec80c32c7c690854b0a860ccc63a812109aa04440308781017e357c1af84c31582340c22e8b7c8223152c2a184d5163e31d40888b1f1a421ae405e878102da33a46af84c31936090c58e41118222152c2a184d5163e31d456b8d210b621e0405f8d5f0986175c57841118a96150c26a8b1f18ea348435e86b90222130c5d84111963e348435e80bd0f02357c26185d91635017605380348057150c195805d027600aa02ec5550a962b5c08883f701d60cf419c8333065648241cc80bb06b900ae2aa854b15ae04441fd804b00d600ac2d88b1f0d6e1ab41f1805d0262243c477893702860b54276811900be1cac346852b11261f9c420821b086a1b5c344812d025e0c8431a874e826301741f185550a962b5c08883fb00960fdc035802b0b622c7c35b86ad028e0a4c25181310c3604b40978391078e0b5427681190d1a14ac19085bd0e9d0f1e4e3805f11350e46097812d1a4201142518293028e15542a58ad702220fdc1a183fb00962b74015806b0b3e1adc356821b086a0e4403b83c70f6a1a143ab865b0fce0b540528869013a0012342c4ed09ca27941aa89ec8c370d0c0258a1b1372017c16a84ed115e04641c8868d14c221041aa86890bae29ba098c05d07c615542a58ad702220fec025806b005616c435b8131143626e402f82d509da22bc08c86d70fce))) (q (q (ReplayFast.packedGroup 6 0x39401948bd86460af44cc89408e6b0bbc15c87350265220e2b283970b2d01ce039854d0a8a134243dc7c30f9644b4107c76f10ed01ce107807307fe12e431a420f841e01cc1e687a30bc61562107c073079a178c608803f18b901ce4388073041e30e40218c60841f083c61f4877a25221d63d2847b83de0cca107c20f02a205342d98874841f15641e883d70aa615140a8814d0aae15340a791d3041e29f4614855510ee11ec0c6819b00662f2243bc54d0aae15142a98a7d06fe0e340898bc88aab05440a691ce841f010c634411382a2053c01a40738aa6151425c887b10ee012c44184870aaa01cc2b3856508f211443e191391c7244b40898701166609c465141138aae0cec2e38479115205440a68cb3124209c4497820f117e273407681129153052c0a78b3f14e603344c9407380e615142a691ff09a5221e23c8636910721c4623804318e121f60a5814f12020344534487790e215662ac8875807a010c5fe455997f600fc613407390f621f41e883d70aa6151425c848700e61594436837511060e5c60f8877181901ce43d887d02a2052c04885530a8a121c25c887508ee46744418bfb00e61562441c03f007a309a36ac6d502ed21f61e883d702a205342d9887110f921ee2b1887b0ac121f643e8c43008631b243ec54d0aa615142ab84b910ee29f40218c5690f715342a285d109a521e612b80ca90ef00044d04875982200f461a487388ee099c31b407182a2052c03d807f00e222a2438c15102960242437c151029e00ca436c15102961054048486ba362057a433c151029a018a432c5a115f5218e33f894c90c30b54344485f88a6032a42ec14b029e2814066891a90b705440a78aa512b6008445e4859853a0a540c4485789de145c2684855898a1142429c39d06f1214645580cd1121209e20286e0891b086c21a82448913123429f8488903f0a4c31c47e1898a113a2a4c3f106b507ae29e8549084107a60f481eb00d5169e22685a706a11e8e20a83d08f330db4051835b09ee0d72253c56d0a860df425383b28d9315ac900425384a601aa35dc2630051192623b844c892706241838295005504863d186c90242156c8f18a068433086414f816a85d707940e94219806608645614229a3c601aa106c3b306f507de7789073080a419a090c7a30ab604840fd81ff039a07dc40f806a83ef1b243d181a502f709340b341218d921e8c8f181d10f461b242ad81e303be01ac17f81830ab61b240f181df00d60bfc15e8303060a19240f282290f46069c0b281210d76186c05a843d0dbd04862e287a323ba156c03582eb00da02bc0fb820d0a7a1504281853f0a3e1464172812107621f840bd807510ea034c43c417b90d621cc4368871092605ea106c7a323ba01b40fb841f0846152421b882683ef07dc43788e310a507de0fb88550102216a0fbc07511c621da0bdc20d02921ad421a817b110e21ec433888310fa0b343cc417b82f613b426f886482f71ad40aa86e902f607da3f0c85f10aa215c428885910c6218442e820f028a0b542b981368c931e8c36481e304521f840b2818b0abe15ac32686490a8e12bc17285f88fc3060c3d142298f461b242ad81a90ace08a42ca89f5140e1f844f681d08fc307343f04a0783a607540f181df088b07fc03542298ab61b243d182290fc2078c4f681d503fe01ac4fa8a85088a1af24fac1a9054205aa4f6c1cd1319279e726883383ca20ca4f2c5632401271e27a83fd106707440e9818110650b7627e82dc93730e141a749a188ba18024ccc30f060a07524cac4b3095e0d724c3c307241d252e1878780928319dc49bc67b0b9e1a5216ec2fb05ba0b92478c8f107a1243e28b8089094e12941ae40a38146147c1ae84a5011123c61af83d306b612b428c84ef08720222477c3d111d70f541bc837d0e6f145c39b48e380f201dc43548b58302081a419c1e50d8220cc45a816c91972a6434448af83a607440b4816d115e0b5c46548d98aca250246ac5cd0c9922d616b88b491a7074c0e888cb860222d610f806a915f05b414e816891370934449c1b902d521a61c6834e90670794360829d02d9207e364881183c620ca3f6c1a70fd9200627b80888fdb05a416f816a8fc306a40b442dd85ba074a3e7c43708411e8e0ab815520211e0629286a88efb06bc0c147718c5e152c2c0472f89821cba3abc56723fd1cee0ea82d903a108a60fd822903a11cde253813c8e5f0f2c395c70908a11c9615d81d28e070fbc1ca80888dfb15b40c3829703aa1bce17f86f183aa0744367c22505b201aa364c15702a63f1235ec1a90ace166235dc1571de11ae690781828d5b077c0e8468582a2053c35c455b8ab605440a7815702aa1a1464e8c530d6e30b43568bd50d73069c01946b782a2052c30d46ad82a2052c092809b10a51a160a8814d02ae474c60546018c020d4a30dc201011d160e2c18c2d0086314a300c5a7089d160e0a8814d0c36160c8e986008c6b11dc8ce461b87ae178c300cc0b007e314a2f1c151029a01922c1c1510296160c2ebc3ff012116f64a587428b0731e40a8814f0af607bc1008c9d0b061cec89c912d02ee2ae40c6819319a22f5401d837f073a0d9c663458383ae05440a58583198e024420a8ccb008e314a2c1cc9d02a2053c558818d032a064c6688bd500760dfc1d383671986) (ReplayFast.packedGroup 6 0x283c51885ef06710b4e2a983370296213c421869b0bfa192c2ea85eb0b110b162a283290c261aa20fac14b029a0bb41788a3b0b1e0322088c14b03b603bc0a888ad058e0d8c0a0814d0222283c0108217051e07d406486d314ee1ad421a82c505da28ec2c78a790aea172414782170042052c0a683310676012c028806101c607b438a815905a61b72162c28f05dd07d61b1828f02a2052c07788ad058e050435782f105dd04460a581db01de05444568363030a05040a683310a9a0b140888317050e0a4c1458a3b14f228c42c68a77086a163c06481f50bfa1864538850f0d3621343ad842d053717b434a41f5829603bc0a888ad058e154c19b81f50c9a0a6c2168a7b0ae21754344883f085612322c7c54506521854354411183b603bc0a5814d02220bb41788a3b0192163c272c545065213922c7c5450662153419482e50d2a1aa430f91fe89cb1aa43f386a68223076c0778151029622b42ab833b0222086c2e38a768223076c07782c502a2052c45682c706c606142a981410b821e0c42188f305b6296c0888a3109ca29e419c85d50bda10b42c4c68914f513960ed80ef02960444518836302a222b40a082c5058e1e0c479832105b6296c1a68a770d1a17043e8884301e6156c198854d09ca1a542ea85f114da139c02a41118282076c07782c5058e1e0c47983630222038a02ac0e300aa117c00a894889cb076c16380ef030a052c0a6842d14f604fc34485d90b62175451886ab00c10d362ab833b0b1e172a16dc02301c50b160a586b50d6629dc2c68a788223052c0ed80ef02a222b41b183310aae153419d802314b6044435a86b114ee0b6c53d411183b6052c077855b06c6054445680f3002a00143ca802314b6004c11c82c7030a154c0a0814d0aae1534190868d00aa04441628a6d069a0d5468083b30b124872162c14d029e217a0edc14d066215340a781db13e61a5416285ed0bd6032a177c021042e2012162c54d066205340ed89f305ca1a542e7814b13620bbc1b18557067627c427285cb13de1a6434982c505860aac4e289c90ac21fc44e1857519a11fc619b833b02ca070c0bf81d48d2705340a888990436128c14986b30baa15140a083290b8220ac3494699829a076c4f9854d06621a1e49b82e48d07173c33d44e58a9a0cc417286950b9e19ec195c54506521bfc35441db829605344d882ef02a222641b18557059213944f882930946076c34185710d3219f433b84a305261ac42a2814106521704415832a8d0719f414984a303b619dc358814d02a222642a281410aae0cec19485cb13de086c2e0882b0d060cae195863a8d07210c33e8677030a1a0c343862f1a8a1f9e2e886788d07053419d85570b9627bc4158151113210d425186b1029626c40a08683025214ea341c4a30a8a0ca43418693903e0cae2fe86a883b71ac40a681511132052c4d881850a8a05042ab833b065235241958693019214543f385710b9627bc10d81da8fcf052c0a689b10a2a1ac40a8889902821b4c4f7821b086a170432d882b0d0618f2369c5570676171a195c6b1029a054444c81410aae17f419585710c7620ac2e086998426086c4e289bb13dd0cae2fe81851a921ac40a68151113205042ab833b0b9634e44f7821b0aea16c42e089c3138a20ac31c832b0baa1aac4e444e585921ac433e814b029a26c4177815111320d8c0c28553066e05042ab833b0da619dc06487e70b96193432789ef0bfa175410d86991092213c26d85c10d120a2c27289c90bde27aa3f3c185029a054444c87e717ee008c01089e30b22270a3f3c151029e044c2c880328da719f42a98545066e0ca436986930c96173c33c46d3829605344d883630c2a03344e741858a8a0ca432886a7030919560a8814b1146086c52646538296053452780f113b50e460a5814d072114d60a5814d029e239407888fa885b03bc2768a7a86c7052c0a6814f120e03bc47641858a9a0cc432882e502a2052c0a685570192061432a88c506c6084c10d853513762d8a1b1c14d13ae1534198865105ca2d9c27682d50296292c28a82fd029e25d40a888c50d5e05042ab833b0da60c842e0884f10561fec2fe87e716c6172c2b8836316ca162c5a984330942196a1b1c14d13ae1534198865105ca2d9c27686530296292c28a814f12ea054446286af0ab605042ff84a316ba1d6c31e8433085a19fc5a9836316b20db468547e782821704405814f12ea05444628553066e10d4246865b0ae2128c3268b648da7052c525851505fa053c4ba8151118a1abc2a9833702820a3c143829305162aec5918b65162e16345b184350da6193453285fd0c322d6c3fd8b5d09221fc2369c5710b2209145a9880909421d6a2c6c557067616342e546578fce1b4a0c2c14b029a198c32b81848cab052c0a6865507230e445284a9987e22b3c1e987a301d60d6a53fc21d03d9169e1bc837d06fe11b42d34a7d9e860494767420d94360832539c147028611dc06b4a6f8e3a040a38cc3850e31299615085ef0c9d089e11380b494c3010c0024a2b88c211940444819808e206250dc37b08720df22d5c5ab0bc9286609280d494272154262920c94230f4c21b83d4940b13c41fd49f587320dea4c9c20303fa01aa274c53f0a820df427483769237058c28082348f5b113c3d6866a9203080c053806b11c7)) (q (ReplayFast.packedGroup 6 0x1dd42d5816289bf16b42d4816309be1792097c01102a6459c2f3812f0eea1d042f285b502c5137e3ba873c89b7136c2d0859d1e29136e78e859f1e55136626085a12311135e2f38267092f46ac3a2848d88f644a2238c1d308bf060415f444580220d8a219c1e70e4910b615984c50c6d0fce1f980888857134c02a43e384860ebe15984c515650eb639b83d4872312e41eb83d286c711dc22687c30f8244e48a08353013e0daa1a6c283089d0a060228280867b055c576433982ae1fca195c0471041052624e813e81930524064428982ae0a22190c045104d0c5e0a9916085f7055c5304219834e0862097c011025d0bde1c9870285eb054c49242ef808a2302176c1470f150166003805885b700f429c42d583fe1ae2169c22707c50b4637e91dc838f07ec35641c5838e0cd40e242cf860e1e12166c56d06f90b162b28852853715b41bd428b89660ce2122c4fd05f5090623885808467002c1c68350842f06240c581a5034611120fac54f07f9076e17384f905c906861c28af8833b136429e84d6830b0fac1ad814188720f4209fc0e308be391c3884139a2da05e208fc2430f921132088c62f11b5043e2b5856081ef19e433b85d10f0103d63bd884281e30ffc8a7407582a2052c53588cd00ea2c1a064c21b086a16fa052c1bd02d1028639583c880c31674431405598d2052c0a680a100aa03f407b814f11ba15141948061014a1aa430e861f135e03444d24061830a0cc42a680610d2a043c2a683310d2a1392030c061029a028402a80fd02a2052c07b88950da626cc21a821b0d6a053c46e81850282175407889b709be0b2434488410eb6127424b84a3135a26bc4da85ef058a268c064828b067903c6198854d23fe0b9202ac1510296155c19d80f11146015421a85c71499015602a80a5830a0cc42a68687021d0156050853500aa194c2518293014a052c0a680f1134e03d42708151114606142ad854502820cc42ab854d06760ca4030875b0a7620a442085c70d5229342fe81110c7200542ea8695072204fc2d1871682230c7c0714061897e028202ac0a5029603c4050814d0222018402a85050a12292416280c8814b052c078814d0662155c2a6833b0d6a1abc3588a4d019229442e5832b0d2901860a580f1029a269c05085350aa60cdc24e84970942291c5248a43058a03240308655023e0294326864f14ca18642f58a2914660e44167828b05ee1e22052c0610caa052c526811102a2228c2b885911406008405287731012091208fc14b02a2228c0a689a70aae1534025805304662912030c55706760182088c14b02a2228c2ab833b086a10cc5268a4300c3162c2e540558142052c0a680f1134e13840a888a30a6a05042ab833b0eb61d3c29d88410ea614ac723831f00aa29342e5858d0b16280c521828f05b50156050814b029a03c44d380f509c205444518535030a154c19b83310aae15342dc821b00aa175434a864f0c960e442b88563027e16bc2d88a4500c20444523811f14520a2c0ce82db009608cc521411f829605344d382d50272012c08f41398662155c2a6833b03da0ff40b283550b2d04460a58151114605344d38331067617743c38a29009607b40ac81651406008414781a080ab052c0a888a3029a269c2ad83310a9a218452886950bd617b45238a2905160b3416d805481e303c42a683310d0e03c40c2810f8cee3552078c14d014203c42ab833b021e171c4ec410f814203c42a2814d06521aa435385fd0ba204443298139021e187430f89d501a6272a09cc0a10a6a128c1498151029a03c444b84350d6a142c0a083310a9a1d6c41486390baa1a5433c4111829a03c429a858f019a272a087c14d0662153426f84dd13ba274c1d68694814304442ab833b014207d2086c515159102860a7811112ea02845b284a30526085c0a689d702a223140a58a4b066e0504198854d0676086c21a81db160a0b9434a85cf0482043c16682d1021a2c5c57385c90026008455d8165027247dc0e542418296049c525410f825210d410d865b0642043c3b981250dad076e09482d509da10d410d84a30526049c32d40a1842e04440a78975029a275c0a888c50296292c0c28553066e0504198854d0536076c147828705162aec5918b170b1a163c5b180c9086a145412086950c960ce458285fd16a613b425080a08483053c4ba814d13ae052c52581410baa17bc2f68b5b160a139c24e88ca842f04442ab833b0d6a07d62e38b6283b70444176829b03b6053c4ba814d13ae0544462814b149606142a9833702820cc42a6833b064209043c187731006085c26d869f16a60b4c55d8021075e2d6c0fa86950c9e2c142b8858b09da04fc0d08b6302b210d42d880a515ce012c0f642d382220bb414d81db02a223140c2858d05a610d45b142ed8296292c0a682fd05ea03242c78b228537053408889d70296292c198854d059a0b5458b829b16090b4e0a78975029a275c0a888c50296292c2a981410642090426d821716a60ce40fa8b5b09ce1274094865a842f200c25082da83eb17542f58b0509da1a220edc151118a085c10d8abb0b1a2d8a088c18502a2052c0a0814d06c6076c07782c7115a044429685370a5e127424b84a1094629b45388a5b14f207d416280c905a60bb42e082170436283c1a68a7685db154c0a5828f0516) (q (ReplayFast.packedGroup 6 0x2c552c38d12912a263b684e0950f167c81848078312061c12c880694f7120420c837c9237246c3d243b980020f9c8c683b906a529e605e8e1e941f1ab4219839b01ce283c0354a7784861f42538c4c52311238e0d788e294db037406b4a6b829e0cc40a6833710f129965188860918328c44604a5b8e9605e236ecc0b0b06219a031c10b00c502b621b80ac8d5b1ab426684cb0db929460218ee88b77130c2dd4a4f8212034c3d24a4d8e3e0422403c1ef02e11f36403846d06f60df41bf83ff0f99292e2618b18810f0ffc043471383a20aa4389491988f209ac48c86208d5b0f5435683d2949311fc1cd837a948f18bc23c8338817302e4019417b801e002c12981c7183635d40bd82d093bb0f9c8c685f18be20d4a0c0c86d13b902f60f28181017a0742522c41510da23ba521c8ef11ee0b4251dcd4d1e5a23bc16883ff03de10bc7cf425383ca060412949778f961e544bb8350946711e44614a3187ce4634517c5f1157d28a657a837a879b0f541e683d091d73b4464788ea944f3b7c65988ea942b03ec2284a0f835e00e2501c043024a21d68d686c30eda21d40b849f3801610ba4f8c19504ce207c3a1874922c6455c54989ef8a021e921e6c3cd0a861cdc16649eb88fe0dea4f1c1d9152123ae3d1841511d527763d184150a860eb416647db8b3e1f6a4edc0470986167c8a649d9a0ea167c1ed8f670bdb011c2f647e382421f8a3edc3db0fb5149e0539151011e07542938303027525960ca8964826311dc098491d880a24743d443bd88ee1c5c2ae91b3231a1dec1de845091cf398c6e188e71dd523260f788c893af0af40ea457d8d6a1acc2be449d8776114209fc49d047604fa4eac4770f75274e22889cb81b603f43d249c9880a20624e2c3850e7903d607a82b88cc3198439e47db808e130c3ed89c388ba2c024ddc47702ae26de133820f10ee1f2c38591ad08a203ec06d420fa356083a46bc12511ad26ce06e89b2936b149c09d49b386fe00e24d8c03d1d5d21ae0ca886b157126b622e8648934f0f948cb49a3807e0012141c157050525e639e91990c9122e623b845d117105ee0ff821902f6078c035472982ae1314159859d0e521a6a4bac84d12af099c43bc74b0eda21da4a8c3e5007e252249bc3910511249601f91ac8e5711dc1c2872b02561f7a48fc4e122da207a48dc1090e421db2483c78307a923ee23e826b0a61018e04c806291ef07bc1ff842e8463099c11848d788fa036a0b3c689132502f605e8253040d02f60f28221043e474c05e816684a7079443381c702f61aac05e811d02ce0694035417b82f6094c46b48ed8ebe160224bc155092e179a460c243118123966d6826712b1236e13388cd8326232e5468160918b010c38b48c18e7e1db448d41a186ce027c0d044958b3a125244bc62d0b01218e2ce90bc90c3065439f874b10bf057c2848ab890a7099c3d245378a6e1d2a40fc195103d213623b85369093247c3b34843a37624ba420c77b01b60204894483f8566284a41bc0a7006505ee0dc817a90570ffc3bd4827870a208639e879d22fe1e5c8a08477069e0f5c48583d2903f099c0bc48158dc204ac144480b956a2afa404c2730315201606b80db050e038a3fdc0050fe71e843e585348fe309a424147e7824a3d123efc47723361cf2371c6e315f11f463a0876f123504be22e8243025d180622e86008f93002c6d64791830e062c14b81ca8f173fdc2ce90028eeb064c41687750051047e22e811e8f131f0c31b8e390f0f03e406d40ad815a2a1c05684390069163623b858c8ee70f5c3b9434d8986011c1a64785870a2a240d04783814e1d4c28e80908f03167486b477b88ee0daa3bac1d70132019a3b9c37f06b11d6e23b88848b7f15748c483e70b7d1d4e053915101221d3e186813a8c030f541e884b907ae180229cc477159e0fc41ff853907a50a0e14186488897130c2c587cb08951b8e371873d88ee0da2395d19d06d612e43cb83d322820f5c0d047158a7a151c242471180d62854381c55309091bf623682cc8dbb0fcc044840d07a11b4e1ea83d10a2e1e7a35cc45d1dc11ab620983f28d57018c41b80688d4f0e7401c469f8542193a0d6c1ad00d50b7e16f82d703a51a6e33f866a825f0044097469993a21a4e8c0844c8d1b1e841b44689823a079c031468788ba3c3a32ac45d1de5194e17f806a87e70fb41f9463b8c5e0ce225ec3d5142212f231ccb13144e033c4a8461f8a3a45ea30cc619145e03344ab461981a6034447b4615844202ca309c16115d61cf22fec7410ede16d22f8c391089d17b626183c88bd71cfc3b685b58bd6058208fc2430022113408f87c122c645040b185b5157d17ae0c689792249177e33f82b30f5917660d980388b83205407145bf87220d4a2dcc5a91e2d16be0a985e70e8216ba2d8c45d1e4d16be0c9882d0a1213aa2d6cf310b3a3c922d5c63b0bbd135e0aa84d68b53167c79245a388ea230a2cbc4cb07a5163e27784f707a516362c587cb0f75162e02380048b13090c4e8452d8a5a112a2adc59f1e4d14e625c919c8a6f46cc8c6853586d614be1ff8aa88a5b1f048a08abe8a1f064c41681770a13075c5724505a2c61d9439344f9873a0dea276ce3901b11396261804722a90ee61dc844e89c3090c58644df808e1f7a097c12f09be0d4c3ca87910e82) (ReplayFast.packedGroup 6 0x23ac78c49a78ad215842e6817b025e3e7a4cdc45d131526365729100931705ec0088243023e17f423687951451249626282b311d7010c0928a4d0da10d063a085b48447055c0218ab082f70d047e28341044605ec2b4856d200211e47da88eb0b3e3fa44ab870b231a24bc22881250972091c76848eb88f209ac0ab91670e8a46e48bf892f01fa11421e1cd230785213e65d88331cb920c67318ccb1065177e66d88331cd10d061a0822302f615a42b6901102aa422c23c88310b3e41cc427844d134e1f0c71c912d125e2484091812503de177c20a8096909f4044845827108f2114c22e84f5211120c60bd83410ad2422c2b6901102aa088c8b391c1237245fc19f912d041711e4497892104e221543058127024a04a40bc869d0416212c3b181f88f9b038c2dbc31f109d125e20a87a307aa0f5c25c8497069d125668f88331d1d0d062db8157044605ec2b285690ada157c23c826b04fa12541a087cd089a1f663e187cb225a1dbc0bc899f13a11f36135847902ae114c22e84f51a9a255c4198ea50c1f003c49244f58abe09544cd4341868640ec82484a7001e0f9401f87d9154a114c22e8dbb208a471412a85f70bf2224c32683410d1e153c27a8b2c8b6f055c111817b0ad215b46a888331596003c753443190f611321e3cce31591088e7a2817b0ada15a430785b7076a159411181211eaa3d94134827d078e16744ab84790e164634226845101b6116422a84b90286142c1ea84c906e60dbc3bf8b3f16521ad421886e88b6f16dc7b2460f82f615a47d045b782ae3d547c3859f078d125e228837f131508ce316883082f7125c119817b1f6908ce09085b7046605ec307478fa372036a307cfc511d6323c16888ef03de0ffc217800f001639146d68a0f200617d626282b315a516de0bd8f44894f32cc4198e5882f708cc24b8121148a15842fa817b2022289c05e80431cb2049400789a710ea117413590450b9a411a0bdc5610b6e071c52285610686048442c84a707fe103430781ef03fe478c0bd881100d62f944f98c3882f702f457d878f02f610ba3c7cd8d0bbe0f94554460f85a207540e8873b0652153415f84f50ce20f4a253c4a70aae0f322facf550ac217d42dbc493131a06a41948557066e2a142db81888beb291442c8121017a183c5228c611b323aec71782d111de00f404d81ef07fe17d2307c8591b3a3afc71983e5007a2aa22dbc5950c1e09ea119c497046627621e1c8331d2108ce11985b70f5604841e18c6909250f0e42c83db078611747cf91c503ca3e3c7198d9d00822aa21e1c3db0b3e1f3400083530fb2169c3c7847907fe1ebc4fd83c309823e8a3edc4d1039a01523d5c12115d916de7aa83db0b3e011c3ed8a8b06561f343d5837f08a645048e4834f0b6e003c56e8e5a947b01047134951898a0acc084425388f21a4c4fe4233a0622bac7c3907310b20484874825308ba24641194253824237bc87b800b071a47144a88af28467094c87d87e10f8245041194253a4023e2c4d3920115b6094c74848598d0a2162119cd1f21d221641198dee93b33d147f483db0b3e2a2c19587ab0f620dfc8a0917f069e1eec236837d07fe11e42618fc52002480480182b3151e034c63d463f8b9a18fa2efcc3f1066388224bc9d9092e177c5228ebf02aa02f47b28e33147a255a4ecc4970bbe27642ce8155148a02f45778957211a39a48ff8af695df2bec2ce81550e1646b40078e211d5204944978aee95f700fc0218e208c7f18fc2fb43ad90da10541d687a293b3291405e89d895ef269c22e908895e30554133887495df48048ff911d15e23a9a4eccae31cd2003c4ec4a3d801e0e3a4ecc1550aba23148d6803f1c2d177e57b85df1f0e0f6c2cf815513b23dac2608b1893b32bdc2ef8f870b3e055451e87af0ac248042e78f6915de276257bc4970bbe3e1c57ac59f15c5292e0f291c493f748047d049f9831a27ea2efc49702aa292c57685de8b6f09548e2816b03ae16dc33e85f90bf617342c889f88bbf177c4b5c59d21f5177e0aa896b08ba269c56e8e631d2613142ef496ba1ee055487d91c520e6079413382b31d1e1e94007803f12d52bce0f28e8e9497125c0aa8a4b0b3e15848ff8af30ba243dc22e859f21f2255c3f2c4790fc9292e24b81551496055456c8af3999615842e7883320ea398c578c45d134f003c4d344979f8a099c24b878b0ac2173c2e890011ffe255c23c845d0fc92bbe22e8a32951f1e9431b876d08da1ecc547837c95db167c525c3db14952a2e1ed85ec878f0f1c2f345f59286471c04241db8bee076c2fa48598fda2a2c0d38ab7031205ac10e830710b201aa575d0311a3e124e4c681a902d6124c0b4412d825a05e2574c85900552b9e65388331ca52b9613384949577003c55d4ae382ae2b668c28ad8860b0c143544add906607944334adb8d6e08041684ad984ce0cf44cf817895af17e42f982a106812b360aa88c4878f46ac1e34acb9aa24004823883312ae24947534ac9906639b2563c2671ead0f1e8ba826905520cf40ea823903de0f1c0b54a558b163fb243cca550bed088e2e281df04460742235c14f0a9a0cc40a683370aa611ac43c4ac5a2c620ba507c2d103fe07ec5074ac385521e92560c15523252aee01f8ab5a35a255a558d1ad10ed211e1338846955f079438982ea9553)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb430784790fb224bc22884b907aa0dbc1b98b291f2e0d1c07d91ac8c1f35144198f9b0c1e3a8243ac0bd0ada08360169040817b195452283af02ae00b410682671f2e02f44628125008621d40078ea111ef24bc3858956918b055c55d8e1e841b0ebc32a8a4502ae00b410690431dba3d4c05e826b08f2395c007878e841b0ebc1a18859038e288410682d103fe08a64088228841b15142a98487041919561d7802d118a19542b6902f04ce43cc23c87d908a6117427a90f08cab231432a83af02ae00b48798d1b08f220cc746800f11ee40bc4ab91ad007e3e1247bc02d1a3620cc74690f310b22b6c51088971bda3c5487391ff071a0b6c08890f085270a4c3e648c5875e00b4462856d2082255c889918d08f21eec7cb48c58caa16841d78157005a23144ab918d11ee11e43ec87bb08a211747ce83c115ba47fc8d6800f1d3d23de88d91ff1f36270c88b48c5875e00b47cb84c31022444c13584790f7618dc3e582a90ede0754892823902d60b3c8208d3d042d1f6623c87d90899195657186548fb3099c3ec46558caa2314016902e918b19541d7802d1ea6130c821826b08f21eec31b87c505521ebc17585ed07ba395a3f0c2b30fc246048b440f18aba4634078485f86921c5a32ac3af0ada288442c802d10be3e3487386551bed217e1d7856d10b200b48778157005a217c23c8a470aba46343dd84511f3213048ff8f9c90bf00b47028f9b0cab002c32a40f18f76130c02380f08b63049408443af8ad220941d78a450ad215842e685d1005a217c79281250b62003c00888c508ba48443d543af875e15a42b085d1005a225e87785a122290f8e261893d0bd90ebe41285690ac217342e8802d075e0f8c000800f002223dc44b8a450f56231415984c508ba415c53e812514f123de0ab802d098616fc462cff91a8220cc74f47ab9a923ff44198ea287c715a42b085d10b9a0ebc01688f7005a23143d583e2918b00b43d5889687c743d41f190f0875f00b446285690ac217342e8802d075e23de52285b110bf00fc0218f2b1c3e3c9c05e83e31d9d16c62b48157005a1b1c002871d12ee11742d89119024a25421d7c02d075e00b432a90f51a3643c415984c507c6217c7f3803f10663a32462c00f0022002c6b98dab17d220ca1d7ce031c0e37b422e8047075d225e7f3815710b22b6481747ab808e1eaa42fc15712861b44144871d22ae293a32ac4c3008e19523d5c4c30f5520960168f968f8f3e240228ec08b4f090c2fe43af875e169a3d5c157000a0a243da88248d7308e444b85f68cab055c144894308da1ebc3e343e388ba0f8a078c46d01e20df22dfc45d2311142e194854d066210ae15f842a892f130c81b43af89820ffc49f417b8ad24802097ca8d02bd04ae0ca885e823f14240af406384d62b1a016c12f025600b408f817b0022054c03185690aca41f4808908b032a11e413881790f1e1d2c778918d07ce05ec008849680c7047c097802d025605ec0088153148a018c2ce908d20223bc49008043024a422c3618e39125d018e0958a450ac2047c097817b0022054c2df88c50caa1734031412b825e142c08f9072805b05ec097811f0a1600b40418adb1de1020e2b6801102a6010c09286c70d861afc403871d22c6063454981d703a2074c0f782a90255018e77a8a3315aa195426283ae805b2b6c2b6817b0022054c7758043024a1b1c36186bf100e471c8b1818d1526075c0ec81d103a607bc1548083005a018c73143af8b9e3bda097cf65023f05ec0088153025e0ebc23c811f12ae1c2c8c691ad0af32854497411f82f6054c00883af025e09ac23c878f0a1610b408f86b90f5615b42b28edf0af240ea3c7c043024a1e3c368457982f600443d1841507ae0f5425c84510c6e1f0c3e082a90bd2458c8a081d30c122be40eb857902bd1eae2b08a450f56173c5018f308f57291451d90448d731ae42b690308d73158487b85cf21f5142e0bd81530b750ebe0bd83af0ada15947aa89f11f1d01ee23c826902a645d42f3855d22ce0cf438b870d2356463419f823f125e2484228860b0a1601ec3318734875f04bc0bd83af08f2047c7cf43af8ac2173c097847904d605ec0a98fa30b3a25742ae9167231a0cfc22886630c15060649b8948825f05ec1d7812f0aca15b482389f1221104be47b83af02f600442b087ab0302262c2e7898d148a1ae40978f32931b15840bd8011075e23dc3d581811316173c09790fc9317263452286b915ca3cda0c0c3af02f6262c0c0812f209506061d788f70f56262c4ec817b0022054c0c0899b1ab2290c79949d9a06a266c87e498b91ee1eac2b083af02f600440a985cf131629144ec904f124a3b8a4ecc8f7075e2762095c42f025604224ecc17b02a600444d38d511485269e5228f2e9317054c81a91010b3a2b6c4628f1a91ef3e841d7c17b0ad215842e885cd134e0ebc0978ae5223d1ae6021812515e10ebe2b489a70f5615842e8817b0022054c35c845d0486047c2d3898b075e11b481b837b082a0dfc772835114c21e5235cc569134e1eac2b085cd0ba205ec008815313b223dc2ce85bf0ad229142ce85cd02f600440a989f3118a1ae24f9c4530ad229142e6817b0022054c0ac8a6b11de0b441ff81ef085e3cb247bc569209a357452288ef05a223dc79a49d9a06643fc56d84c50566) (ReplayFast.packedGroup 6 0x1a4c0aa906b041a2602462c155118a24da49fd0670eb3055455a469393ca418a1dcc759007e011c32f8693127e341473e88331fb221844f883b8927f27743498759007e197c5328957198e24fa349c9450d26197c4c046938cbe0f9c8c6835307ae1a4a4c0c95720cd2516098865f118b2794867475982aa00143e58ac107ae197c1a6844f09720f4c863469382aa0d34226844f08f212e41e990ca825b1a4c22687c30f9644b43b7812d13a114ae3ac80e2896312c415c41318a5604c47d1483f870a1fa60ca84828f7f099c4a2452b8cbe04c4295800f00221efc09886db0a56048442f47bf9e7a2b74716412d847208bc096469388ea1a4c8b441e982d605b40d281e8840b09d4102818a81ab050c0a380d48773048432f8a31235a0ee483047ab9eae3e4c4a88f468cd30b54035452b8a5604c409086690db716747cb466988ee0ef42ae91b3231a1dec22883ff09720f547c3463786fe1cf2116c599045a171a295c131092b197c7bd448988ea1132218c47504d210c2098c4890016004400786690a5604c4090885f092a1eac2cf90fa892b04c41a184950eb6117488f878b04aa471439c81e51af512561ff83d507a213c43cf85410a8a271c80144898a5619a436d87e902621efc023803f091212547f744898db61efc23b81310cbe0d8c22e883f223e471408781e5091218da3f4c15908ee04c432f87bf008e1fa422e883f8086447c08784890c6e3cc4405c201033e1cec0e88527057e0bfc0f0832513020b5231bc03f0086388c7568201033e09ac39d82a9057e0bfc181863701f628e23f4c47710161d6c4bc83d707fe0e141c387e88f7f11dc09881210dc20a0c403828907fe117425c84c307aa43fc08791008cd314ac09887bf0cd2003c4a188c512ae3ee465f883e918b339c4628fca928746cc8c6873d068e192242fc4770aba230c8d9885e8cd319a429548c5906639ba41fc8331cbd1efe29580110cd11ef63ca87cb145d19a633486db82624232334c1210b5619a2358c04709860a22334c131209116ae23b89b68a5704c432f90de8a071674842440b8242461a098c40b1286167409888c5024211dc42a87cb131a3f0c56e8e668817250c462847710aa1f0c71c8a73024200443e5800514c21f048a087c5081213143ef8387070618d421483ff0b4204c429583d107aa0f5c3cf8abf0a06116420587bf239623cc37488050d5e1ac407c86688a5716742d09070842339ac7e38cdf106504c64c582b3118a131409088870db61674098810f222504c646284c50242262c36d87df070e0e0c1c286350852168423b84510f9626343e087610f8a1c74216825d04b20acc443813100020d1c41f810702520494205899b0f7a1efc29583e9042216aa098c8c5098a04844c586db0fbe0e1c1c2863507fe168423b842d04b2266c22e813107ae1fa61e881210fd1266e8838567031206cc70446db898a1b6a427c84f1f6d263600789a293170acc46284c51286167443990409287231426281210db5059e05381670a4d1b6e23b86da8927159c249493f9cc220cc7de469b8b3a1a6a462c65f20ce0acc32f84c50242221c462893f0cbe250c4c4c45d21b5231632f84c50566221c3c085bf2312459c2299157063a08d4462866b047219f42fc85cd09ae40a24a8c5671441250e3c08a70927f4374087c5cd021d24f616084fb130e20ea443c26b110d24de4ab820d21b923168348853204d21d613584790f1d217e1a3873c904b130c023918910be452a095d1ab02551fa622687cb14c237bc874875d1e2d083610691ac8e2716847d14665808a00f4731465f80f600b484246558b424232307c4c315f915e611580b2891b2ce422643af89861f2c3da898915f909f666b900f1f86124c83d422383ae047e38981d2817b08e40c687e8810712348b4407b8106055c05e801100f61594111811f032a255c8d6820d1f1d047e008811f22d20aa40e981d503ae07bc54991b113bd047e3b38765225a458c08f89de84470ebc04180bd00f6159401689f12209083623c822280f702f40088083041a11e403d880712ae088e385918d0af101ee1068083017a11e4134801100f6255c8c684510446197c332860b0d0245a2111c02d1f3a083405e8171005a183a106c0bd0022020c1d7826710ea082c11189a721f1082e0ab8047156902f604180bd075e00b44ab870b231a195423c892f08a23d0c07e91690ece44b42f4820a8107020c106417188f211743498932810715b40ab802d02e2004413e882515b6020c1358479085a1e3c795815704d611e43c78adb0ada158401685cf1e4d201e23c826b02ae1b441b9c2892372455c06d80fd13f9020e2b6827d00220ebc0ab8083056613144758adb005a3ca2041cadb002215b446280830086049436891ad0d86201c38f873f031a057c0eb81d30552042426183732201231679991ff1e6d21d61d7802d1f35183e2b085cf1f3105c605e83af0c1e05c4159887504d611e42164875898a15b464b8adb05a23b4c0f78043024a2b4c4118a1282e302f40168ffd075e02f4307856d068615842e78adb08d60b440f7865504d611e40168ecf1ff229f4021845d02e21f0c2264655805a3fea307c02d1e85169e135847910190dce8ff90fc84fb004422e85a712ed02f61d78655017a21d44ab918d0e16099c2b6827d02ae)) (q (ReplayFast.packedGroup 6 0x55414181550e56055423b8153002204c43fd803f0086279422a845904fa12e425f80fb07a60f541eb83ff0dc61dec1c0879d237229cc40288f319a61d5213ec63507fe0f546e28eed0f0639920c0c13104fa0554008835108ee1ac40c0836505060d2a1b2c6c921f10d2e09886c902aa00441a8815308ee2054021803f0e5607a66fe8f2103d23a620d9d10d0e5643f20c0c1310d920554008835108ee1ac40a9800308ba159c8ff90fd1ab20d2c0d981b11c1e0e1c0c080431e6608040cf86f305810d2e0c484fb04b21e3c799427d800609f40aa801106a2054c22e81310cbe0d2c2e7856106ca059c2b74365800609f40aa801106a211dc3588153070e198437187df0e7a00fc1eb84b90f2e0f4c1319163206a1dd4748435188ee09ac403835101fe03ec42489fc86a311dc3c4845082cf11dc35881670b5640d20b3c477102a010c01f85ab1b7a32ec7718e5d02ce149c2198335037e24021a5c5ab209509f613e815508ee00443588153070a271438c86e30fbe1e841eb84b923560f4c40f82fb950e40ba13ec13113ca055423b80110d62054c27a827d05070e1c37183910fbd09f609889e50022054c22a845902aa11dc40a82530f3a46e48ab917f14e6114425c84bf01fe03ec1e987a5100a0f5c133831f0dc632ac1c0853a84a700fc02184770ef60ffc1ea84b908a21f0c71c825304ce1e1c43942539b6e3b6c3c18e5480070a0c0018511088a055432487c32272271417d82530b7641f40b7856704f9094e0aa82fb0eb6101432487c322722714141800b001e04c428886c9088a094c43c42fb82aa19243e19139138a0a0c005800f02621444364844506860bec1e3870113220ffc1bf834b1cca3f04668883286971b242b391ff1062254423583d107aa369471d84f107da13342ec80e701110bee0aa86490f8644e44e28283001e04c428886c9088a0bec3de82538c921f0c89c89910706094a17dc1550c921f048a087c322720a0c09885110d9211144a882fb13220d941a5809f1fd90bee4a886490f8644e44e28e39001611dc1bf838304a636bc3ae85d9024a29b2129c00b02621944129428382aa1c1428884450c921f043e5914106a20e1c141868105f60d36090834c85f71114418812113190a0e0aa86490f9604c4364815705f60a0c4c6868710f31d744a891e31a6a3a646fe81671e411d767fa8daf0eba3b4a418c8311f7d1ef67fa8d3510663a62349c69304211c161c2870513891a4e7328a4b1f81144622281550a221a4c3de800b001e055432487c30bd238e40988979070619441e382931f5632744f3429388ee09c4497860b0c120364094812705250f1e1e38fc88f7b19243e19139138a04c44f2907c8d270484288868102aa19243e0914106a20e1c1bf87c3225a1f2c23b898d089629843de86928a23055432487c3227227143e5876f225a111423b813102ae2634288844b000a1a0434386dd13ca0f0c52a46dd9fca1efc8164511888a002c0aa86490f96055c4c687c3227227148c681310ca21b744bc838304a60abe4ab884e84a71d6c32487c30bd238e423b825304d60abc305860901b21444149c2930d391b7609889e512ae129e2538fb28d030d8c0aa44458d02054c0aa84770022112c32487c30f821f2c89c914114c2263400289c506a20dfc1c3844506c641bc2b386dd1dd6239c6e18e6305820a5c0b3444582aa004432487c122820d441c381530f9600144c68a6102621a0436484770896111443c86878c921f0c71c84770d0d21e678d8e9103d237ca3e8c011138a46cc43046818d02054c0aa84770022112c32487c30f821f2c896914114c226341a8837f070e1a4c1b187bda01609c40bc818d11cd1a4e349836320ed1a4e32487c32272271409889e506c641ba340c01102aa11dc22682830f8638e4340868784a609ac3c346818d020554008815308ee112c2d5836320691a060aa8477089a1f0c89c89c50022054c225813113ca0d8c27ac5ab205907ee68b8fe30926434a0aac65f02aa419a0f4c2010a4d05c6340860882ab0554098865f02e2003c008817f0d921f440f4845d0d26197c46241e984d611e4129844d05521f0c3e581d5033e38e43b781ff01b644940928239186a3b2c0f48e1a82ff3ebc65188331ca105c60aa815702e21ef4098865f03f6114c22e90250fa211e4135878f09ea47fc2e785671fbe478c12a91c502d617dc0bf864d03aa154c15e86ce89eb3f846898687038e13d40cf41fb82ae40943e8847904d6094c3c782a903aa067c0fd81ff186a08a476547d19a2e3f8c8f181c7140e13d615e822882e3055c098865f09ea15c43e8817123fe173c2b7893708a6437423c826b0f1e3c34100819f03a20aa40eb89fd0ffa1d9c11c85e910f124de3e884f50ae2197c098817123fe15bc0ab90dd08f209ac129878f0552067c78641718fa2197c0b847d182aa1ef6098865f240215ac81244f582aa04c432f84f50f7a05c64c481550cbe05c449b47bd8cbe04c48ff87bd0ace433a3dec65f204905c632f817104861f443e587bd1386432a49bc157204e438423c826b04a61e3c154819f1e1d13d64f292010ad640820aac1550022003c32f8e8315ba3f7a1dcc27109e9055632f90670cbe0ee422e8155127e00fc4f88693118b3a0c5258fde8d273f8468988331d09055632f8131118a) (ReplayFast.packedGroup 6 0x1e848ab8131a3562672096c4750259045e35b8201033e13ec0e882bd03621b3a07fc38510c246cc1f381a0816f11d4134820f0fe5000e00180b71ec903ee3f68685034e2adc0ef8668816f04c405b8117070a27143ce917f01f6250c40d876d117211dc07f80031f421fbc7cf4117816e03ec001801101fe250c40d876d08ee04c4005865112ae1eac13589fd0c16182489282f105860a3415c87790eee200c901824b135a18c43e180e309d903ee07d80031ec903ee05b80fb02aa000c7c3811701fe02dc23b8003026219441b18827109a117422a876d1036059c13589fd0c16182489282f1051a18f416184b082cf3e4c7d287571ead045e05b80fb02aa000c08b8f8682ab11dc0aa83bf078218d20aac1570dc20eec144412784ce21ec324411792ea02da07fc1310d92000c7aa813113ca02dc00182671f1e271410787a081f7055c05b8477000604c432883bd1186459c2ae871708b211548dc917f236629cc228877b0e7a141c214838709921f543bf831f022e1ba4402831b00fa04ca05bc4950007000c22a845d02aa04c432880fb016e03fc0b3818103d2002c1a389430fbe206c2618fbf20ee41bc093900b20ea237c6e141278e7a1e748dc87df097e11dc1388b15125e182c06c8197024e1f3434e41e982aa000c22e818102ce02dc07d8453026204842c68fbf20de41d412a8385138a173c0b585f70f2e063431688ec8303059c07f80b701f6000c22a845d08a6055423b81310ae207a40c0894300160d1c40d87df0e7a130c3ce9077201646e41388b150c12036414785c10c7907a62b391ff12a23f1a0c0c477024216347df9077201641d41dc91fe82cf02dc07d8167001e177c7e24167816e03ec001845d02aa11dc0b38827030206ce09087fa830300fc3494167824202dc07d800308a6055423b81310ff600fc0b391ff0b9e09847e2416788ba084207fc0b701f6000c0aa80ff02ce003c1a387df098620c20b3c0ff016e04840aa858d20e503fe098800308ba02dc09080fb08a6055407f834712861fdc0b3800f0ba227943498fc504aa17dc0b5862d1655059e007821081ff04c44f280b701f6000c22e815508ee1fec021803f01fe12e41e983d507ae0ffc3bd8797228226e434940ff826227941c140b781f6000c0aa81570366059c05b80ff030207a400783470fbe130c1e18fec83d304c40aa858d06c9060600180fb02ce02dc07f813102aa11740d984530302002c1a387df09720f4c0f4855f223a40048f191c504aa07742fb8881019507a62b085cf200a21647074181800603ec0b380b701fe05540d9815708ee2054021803f10420e140f440ff82aa11740d980ff03020d1c4a187df0e961db42618fed0f7e40d20c0c0ff02ae055423b858d04a63fb481a90fd070a09540b58267031a085207fc15501fe003c4a182ae81ff055c23b8815007e16ac42740b782ce055400181b302ae03ec22a845d08ee04c42e886c90ac202dc07f800b068e217c4a187df0e7a1db4261879d2372097413e40ff82ae055423b858d0302094c1c289c50e3219843ce80ff22ae09f63d2826705f5094e0ab858d09e9060623b84510fbe1f0c3e58385225a1dbc36e40b7826217442b086c902ce055400181b302ae03ec22a845908ba114c23b865f0686060425c8a1107aa0ffc3bd879b0f3a1e8438e91b922ae2634129800100160d1c12e87a5016e099c822425d8972174415480fd0cf6035c30e86a10d461844176813b14e902de12e823504721bec2fb81010c2e190406683a912f602dc4f042538262055c0aa800302ce060425c83d507fe1dec3d0898d0f3a455c3cb914107a60f5c36480fb08ee20544dc80ff10a6129a0c0c1310d92055c0aa847708a21f7c3e1917f070a0e1c1a3913904a61b420b3c155000606cc07d845d026227940b3856712a247fc8024167826227940aa8003036603ec22e84530302059c2618fed21fa173c8ff826184aa05ac2c385f6836711dc0d941818006055423b8181036709ac1a8834712861f7c39e876d0f3a27f48dc80fd01b50606098815513ca055c07d816709720f541ff877b0f4246cc4c682ae82cf04c40aa800313ca055c3ef8387068e059a07dc00308ba055423b813102a600440c0858d03660a4c130906f070a271433087df0f2e1e7402180fb22c646e477580db040209640c181d1031a2ab2130c13102aa117423b815300221634149834b0506055423b815300221fec01f804308aa116422e827d097212fc07d83d307aa0f5c1ff86e30ef61e14130434b82621b2484541e9870e07a2149c6c90ace47fc83a87fb008624f477941b382aa054c008858d0302000c23b834b052606cc805906f20ee09c441f41b382aa00440a984770ff6010c01f81b307071f7c1c3827c8367055423b815300221fec2c6845d097203ec1e983d507ae0ffc3c28531036609c480641b38262197c0d985cf070315bc2b0427d8fbe0e1413e429382aa06040a980110b1a41cc0aa828302aa11dc0a980110302000c1a587fb0ae2115422c845d21160a4c25c84bf01f60f4c1ea83d707fe1b8c3bd82618a620e043ce826123720cfc5398805100623cc41487550c7a1abc3034293800606041a581552116115423b81310ca211443e18e390bd20a4c808434b82aa054c008858d0302000c09889e50696402c3e8906e8697))) (q (q (ReplayFast.packedGroup 6 0x52c30d8bed004221b4047809107fe00942d88337067607240f780c3076631e40048cd101da31e21d9c33702a2052c194814f04ce09dc48b8a011162033c0118aab06da216a076c55510d5030e2d881ef018634643818c1281870cdc0a5814d0652030c601800904ee302c133844917fa280407689bc818707bc00380c3190a21ac0eb828f1995030e00381ef0bad00962ab833b066e07240a8814d0a9a474c1fd8cb301860dfc1ad80251a520e3467a402586fe0d6c0a8814f07f234646098041000e0f841d98025004e223a1fcc38d19f1030e0f780c31a590ece2248cd0818705440a691d3033205dc3a586e70f66030c68f8c1b0082167c3e940c382a205348e985530aae153406183b307f226fc55e8c17000e014c01440c382a205348e985570a9a05ac1fd80c28e07001c2ebc0410fd9008601089e517da1fec2eb81510296186c2a98545066e0cec0e48703090a11dc0a8814f1166008c49147038aa615140128027090a05440a784771121175e01085d10bae20543c285450e0520560a8814b0c36202619b832904ed175e2a985570df20ec2010cbed0ff605440a5861b0aa6151424585d70e961db4010801b193a09fe1358cba804305440a5861b00420aa40ea81ef225232ca010c337065209fc01087a519c500860a8814f08fa27f445f8963193a00840bc45d782a2052c8d984770bae0daa3abc7571975200623e8c708ff705440a5861b1946331c133880100aa0aa43fd9170900305440a5861b19462fb46638267066e0ca413b833b00e620043a588091a2e174437c81c9002e1872404cbed10021d2c8c688038972294a400c1510296186c6518cc704ce256468389e51a2e24843fdc1ef011d1fc62cf889682bb06540ae47ef9822003464147ed82ee44b434345b18fda16c465447ed83260664643472b82a2052c39547eba27218c23eec01102c11e3e3c784508fab187442247d18fba1d9a3a3c0850e8e05da3e6c00903261f0624b81608f7b1c9c00487888f574804285479b872e0d723cac0070c391e3e00287ca8f1318743b6450b8a8a142a346c0050d191e1e1f086168f0b052c0a7878312b623f4069897a8f071dfc59480cf14691dfe06880cd14b11de63d786688eef15142ab841d02961d6c2a88b33019a29a23bac96912c617fc4b6475d998e2c54671401b84ce09c4671401782a2053c00b88b1002a245a00bc151029e006c00b888c8eb7343c2028d1e8eaf099c671475586ce00143d0472b95fe22dc03b8a1e8e33329c2618c4e8e2f049424fc14b10fa28da03ac1510296127c03a4709880a0d9a382c337067625c224bc61d0e7d08de198833b046d04860908496871f04841c7436382420d8a2cdc1210b35168e09085a2841b048410640f1824203c226cc12109b11bee09088248b7704842dd46f3824228ca2dfc1210b7d1b8e0908ad48dc304843c746dd824225921dec1210779169609085a48da3048454e46cf82422982330c1210cc1139609084e488970484225458b8242162a2c6c1210b19137e09084de80c3048403046c782422532361c1210e2d0c8609083208d7f04848c446b58242453a34fc12111851a4e090914a89ff048427f468782421b0a340c1210d7d19a609086c68ccf048436845e78242179a329c12122cd181609086048c7304843f5455d82421572318c1212381187609091ac800b0484002442f824210ba30cc1210dc1185e090915c8c2304846158a911811181e090887e8be3048447545df870e161a1fbc5570a9a0fda2e0c2690ffd16f60908c2b189e327443a8cba8b63066c0cc8c768b5704845484587824225222b7c4b9055201522a5c46308ce022229dc12110c914c61528527844a0722145c99505160e5c34f816a8a230e641cb81c88a13265432644f9871616042a5836889eb05ac367816c89df062410f818a89cf08ac05a44d382ca17e2264c4c309823e0225fc4c3020512c63788186894f080413b41cf83ca073a0dac1df036a05a224bc38f14b512562b6885888d70a5432944598bd244b489c847504d223a44c8445588ea1fc2222c6190c710fb602185b0878f130c26290a687870f0c7a484c11e7d0f0e2628a5c877311e423b8fe287230e4426284c11e9d0e4624b8f58833b0e440ce425388f2094c06d43a9847a134a1c8c4d309e20f421c2c08f136a024a1c1d1250ece44e44c843758b9e17e42f984b3054219321b1c38b14cd0d4627784a50a2e02221a7c4c10b42199a1a5ca1102e60f521a3c7bb0e1217b218fc35d06b61294400431ba25a25620f4c45d03d10bfe2b485c285f709540b542f18ad23fd20a9c15313c50bb6022891c8587139c0a440c98d6a032210cc335043108162b58204857315a452442af8aca13e2125c37f06e905d60c9824b0f4a0aa40ea81d303de075c2de8174817b05b405e816885270b0427d819f041e0bfc41d428f84ce047a146c2670505083e2b582010d6e20241074289832a04ba141c81f032a1d24097915713dd09f60218f16835b159c27d86b7040a06c40d64261813e0d3a12ec7870f49055e0ab8924822f159c08b42539c721f0c228424b83261d9c3b2912d22c605d4284882c842b09ac0ab820d0e961db404141a188ba0682108c157108d083e27d8201040a1bc20f4c7cb0f2a17c20d0c011118106060de816a82cf0aa40cf41558f3a) (ReplayFast.packedGroup 6 0x2fea026c04d009e001c5ea85530a8a0cdc194827b090e2fd423c826b00e5013e2b187aa809b01d40a8814f074e06f401d40198032306c2a98545066e05440a5814d0652053c027827b090e0132027c5530a8a0cdc0a8814b029a0ca40a787ab0ad615a413b8485009b013c03980cf00b60134446407382a205344e6804d117d013e0a8814b029a053c0698119009a214200cc21b009e006403a835d08a601cc0898be508d22f545f8891917ea0a1c05e8bde850f154c2a2836108ee12142c1407380ea05440a78bc50fae059200cc14b029e01cc00a801911f905962a98545090a304423b8286809f086c1b8804f08ee11e46088c23017b15a43d5404f80ea154c2ab8007009e0d542b785bd07621a140a6814f019621bc0b28477194602f466345bd88da01d42a9833702a205340a787d70196095423c850b0c9e2fd42e891be8adf0cdc1948277086b09ec02bc56b0f55013e0a8814b029a015c44a804f1355015e0a8814b00ae01344534371886a0dc42c144cf899e036a21ac21b050e0dc62a98545066e0cc419d83290e22121c1b887aa850f0cdc0a8814b0652053c4558905002a2f143428c0b04ee30241338a38843701d42a9854502a2052c0a785bd001a00246098bc50fae044c24287ef06fe11dc39e87970f3a1d7c8dc856f1156036c482828704360634019421b8afe160421a821b094617222b7c1510b7a00340048bc5066e0cec0a5886f0386186c2b78bfa8b7b01d42a98545066e0544198833b0652053c603800717a21f5c24287ef08ee160c19b833b10de16f435b81c28b7b30a40928c488b0705440a5814d115601344d740bd84ce02f22b9c59d0ab90406333871f020115be0928bfc88f711dc30c442f8be211ec2174101824a04042b78444876713041d94555898e17c2288c4770f1d135623c878e888b0494537866887ef168439743b38ef20f221b7c83d13210db612a846901950c2e2cf83e28463135402a4077801a1692016c23100e201bc016801b066e0ca413b85530c9e052c0a7807719a2337c671862f04ae28fa03bc02d003601dc19b832904ee154c327854502960c2c51c8a3f06da17fc3548a4086db05340a589a502a222848e98c23007a01343ac430b829e154c19b864f065209dc016801b04ae04946388c610c5e31b212bc969019e2d02016c337065209dc2a9864f005a05440a5814f195232dc64e8231197609ac31786c512d228fc59a80cf06da2d02118c071240101de19b832904ee00b4010815102960cc419d814f04ae01dc65b8c77193a090c222836d189e0494516889f00f2081c50e407780ee01c40374077866e0cec0e1833104ae0ca413b85530c9e01c40a5814f088a01dc00d8553066e193c0a5830b06de090c668823118a50dbe0a58c971892321c3178125147d0c2e0a58d31192631b4118c195024a280203bc5d10c4d01c6038833b065215b4010820703aa0aa40e885450ad21aa4016837106de157c198854d00ee1a5433940778a8a153425c84d107a20f5c11881d706760ca4103833704ee05440a6814f14d6032c8e9816500660c2c03b8c2d110e311a185c61117a501de03b8c688463154c2a6920a80e315a42a98565066e19342af878d06760ca42b68021040e075415481d1005a0dbc2b485650abe19b4038407782a2052c00d8717024a1cac03c88a080e30cdc19d807104aa05ac2888075800633e2038c3d50aa60cdc326833b0652081c13b81510662053c0f681c30bc600cc1fb84690bee08e4038807700ea1c6400d801717d901de19b832904ee30ac5e48c2d04ce005a038c1d70b7a01dc30e8583003608c489380710eca2f2461c8ac5185101de3b6874b003605e489385b117a900b6016856506f600b42b2806e80e705440a5814f114a0074444402d805a0a6c2b6806f8aa61514185402d80420cdc0a8814b0652053c039803b005a09dc03b8bd517a62f245f28bd104ce065448f8a0111622fc4037872d089200445ec4077805a01cc2eb80730b620cdc19482770766217466d8337065209dc2d885530662155c19d8077195231dc1358cbb0ad247fc3278cb704ae172c1218aa10ae62a8a1d9c151029e155203bc1510296099c1d98a01116201dc55345d78b62008419b81510652053c6158277185a099c2aac85b1162008c48b402d80e60084016835d018205aa016c151029e01cc01d85d70c0e1b9c3818555194200b4657470397b200b45f4455583321552373cc31005a30f2303ccef005a34a22aac0730aa9175e0a8814d23a630340168c168aab05440a5814f000e026c44e888b019a0482039c33702a20cec0a78035039100860a8814f004221c4039855506de00d22aac1510296008404781ef10e20ffc30d814f10de063401a837f196605dc3a591b306ce343a039c1510042053c2aa80730fae01ec67c40738aaa05440a5861b240232cc0108151029e052c01a837f011e07bc43883ff00e6255c13381cd231a1d4402a88031a2d155601081510296186c0a792010aaa21bc0c6803506fe1d7464e4555804205440a787d70006330a1fcc151029e0e9c01a40738036047a012c2430c2500860a8814b0c362fb4010808f03de00940768cb319b6279413391290e961d248ab8d5113fa0aa402a80730c0e33e2076c5530a8a24544f28486818744b4318402582a2052c30d8cb302a2)) (q (ReplayFast.packedGroup 6 0xc7e28f831e894b0abc4b786d9058a129427b851f06a602222a9c23106aa13341e9406f874e01bc4b745518b3a194c18e869a8a9b2454493839706a1152e38087b913f915162c286908117022c30a407980f205da063c16b0072031c1ae45298ada0622285c26912b113d615181c889d30d6c1ae8437065105962a1829b086e059225ec1d7051109868d983e704c20d9a03cc0790051033e1be8a1b019d127e01f80070ccd0c46188849e896f0a9403542d985b212c615e806a88330e8c1ae43ab87561064274449f8a5204ea249c4f7087e0222029c44300a50a9e25b82a70c95122e16b830100d511ae2608692886b455c8bf831d046a113c2ee866a830f15b400bc187031205ac0b48307002d03ae1e880eb07a510be1f8810088571fac4c8441d84e211f406c43f9807e26c2046c08d03aa1cec15f43f7a08a090c80843f389020df21ecc32906b90f3628c84e8859b15b41668a1b0a3202221b8c26706df44a48dd80da86db11d43b3876d227246341b741af835606bc0354353886e0e7c1ad43518a3e0d6c21b831e86970e7401b433b89821ad219bc045080a0fda198d1a306d5005e00b8ae8863f005c18f4329802e152a17bc01706950bbe00b84bc85a3005c1a84299802e11aa143c01709e909fe00b84b08453005c1144277802e124a137c0170799095e00b86ac846f005c1f94231802e28aa10bc017042d089e00b8a988437005c50341b3802e264a0b9c0170e6d059600b879882a3005c378414f802e234a0a6c017121d028e00b80a28297005c457413d802e0bda08cc01711dd044e00b82d08203005c478402b802e00aa076c017027903ae00b80ea819f005c0b94089802e0222035c01700d501ce00b80bd00e6006a05ec3eb07a101d600b837700e70d441ea4071925e2b84490406f8176176202bc8f90d3d015649c867a80a7017c113405186a64504302404f81620bcc1ec402d817a0de2010c60d090d006e2b291d6802f1514198854d0652005c21540198232273200bc02d0032008400d8c5d100201d40a681510b66013c00b81b28043008400c85530a8a006c245802d00ea05340a885b3009e01540288053002e201c6634053824a194400b847d02021a1c30c868d0dc238e41ff826f04d60f5425c85f1058e052c0a888ab029e241401184a1100a1c3c8a482b480a301540928075029a054401685b3009e00642a985450036122c00b814b1a2e308c08084770dc222ac029809b00a2298c5fa8a17046e1a143ab405580ea05340a8802d0b66013c00c801b002e30d4623847d036500b600b802d0bc60f5c010805500ae30dc61e80470b3e1b0a02bc0550036006400b86cf0f6a015c6918d171a8a10142cf829880af005c00d805500861a1c71c86cf0f4215142ab841d0032154c24580571a0a342c2cf84e480af005c0a8814b029e235c23e899110a20c842a8837f004600d45f14055803600646388c5d18be3194613847d0b3e0bba016c0190aa6151400d848b066e0ca4010827b0ab201cc016401b80ea0cc4194816500aa0afc07683310652059402a82bf0042053c03a81510fae0aa400c833704f6053419d811323a6156400d81c923ba07340b6823900ae08d466d4057802e1e22016c019002e30b46238807184d006e0108329066e09ec2ab833b02d207342e591dd00e247fc037802d00ae30b400d80ce82270ca400c833704f6053c03a81510fae154c2a2833b0396086c2b681128437053c03a81510fae0cdc19d81cb0652006413d85530a8a0624089c21b090e044a0b2c5450a9a08c4268401b803609fa089c11302c908c628580710a16158433885450aa60064243886d06520cec0ea8207059a0ffc61f84b9002e10bc634421b8b622f945e8819517a505960a5814f1621044e08980d301a24792089c14b029e248c0668a0c819f154c19b864d019e2d0455585751a59033e2a983370c9a0ca42a286a90296033c5208a3f0bfe3542067c553066e19340a780cf04ae1dd448b85751a69015e0a5814f00ae259c45440578296053c45480d301a22422027c0210ab101363f5877a8033006428585d100ea05340a885b3066e0ca402b82770aa6151419885570676158401086f90ad2108c103848507aa07540e881ed0cde1894026864e80330cdc194805704ee005c2a985450a1600849008569090a01cc6158c27186a26ec6164017802e0ca419b8435002e013c00c8075029a05442d985450a9a219c08987db0e09044e0a880170296006403a814d0b66186c61f833706620cec194814f0fae1c44039c75b0a8a155c210814f093e1ddc06980cf12bd005e00c886700e601d40a681510b6615142a684d100aa073400b81130435005e404804f066e0cec00981c102ca005a10dc5450a9a01d40a68151003216cc26880550552052c5f48be3179a167c09284c3144a22b403c8c7a82cb086c13381648437013c63b800917a505960278c7900122f52089c04f00ea0cdc0a8833b029e00cc1fc81c2817b15a42434073803201d40a681510b6615142a68c3f10ce00842bd81cd0461013e0a6815123a60062026c075029a053c1b64019803201d4026804f001a001c1fc8bd0809f013403a8c0300120fe45e2404d80ea013460580730e5a013c03a835d08a6154c19b8c230c961f6435e8c0880e701d4026839702ca2ff428581250042) (q (ReplayFast.packedGroup 6 0x4c001804b093e00f402080691f063d7c7b78eb90046048c06d825904d6099c7c58f4f0ac60b02034c7cb003a0014020917f093e11dc3e180030166126c03440b38f960074002803d22fe127c0258013000602cc24d802301be3ac2059cf4b1d6a012624d86de8033012400c809180fe2b3c719407f80063dca034d13900260da4070836b06fe099c03f80691eb50066024830d003a11dc3e1912d22721f2c00186cf00320da44dd802702ee07bc04b8e17159e3b9a011c097012207dc30a8a5680331f2c00e86cf00920c3406e800508ee1dbc3e2871d0f8644e4009836100060f541e884b901f204542b08133019a006439e8105046a008c013810b0472032c0798851141a110c02982d3045602cc0b68acf0dbe07142b1826b2039045602483d509720f4418680dd0f96007400284770ede1f1438e801306c204cc12c80cd0032041411a810b0472032c08a80f315a21dfc28c8671004628343cf88510456150405980530dbe05b422f832d038103ce24282d08033033412c80dd00260aa407981d300a6077444a8019004605cc4d441338f961dbc3e18e3904b903e61e88133159e0fac07c4133a00e1b7c77340f985a6024470b4049861a1f2c00e80050f8644e423b8e390092036c070811d0d9e03e208ecf550dbe06b475f40e1a27205f41b44049861a1f2c00e800500923e1c02280df1eca099c7aa40df8dbe3afa024c4770f8644e4470801d0f960014024831104b20c3489680130b161b3c03e80df06d2099c0138eeb15be05da06fd0350ac619bc37c407d8ace1b7c0c584ef031238740ff81b100d6079c08e86aa80930c3406f80e1028e00743e1913908ee2384896836906d60e2401389ff0f96001423b87c30bd238e430880db0c12182c03e85130d660bf407c81330e621ccc3c9804907d21ba41df863d08b6168a07cc76f0b1603e43d2857a8c231f2c1358f650b161b3c2bdd00b0dbe3baa186c7cb003a1f0c89c847711c238e409180db04b20c34138826b09363d942c586cf20de402c2bd8eea861b11dc3e18e390246036c00e913911c20c34188849b87aa147430f849b0276080c0ea431184b21f2c18885230b1641bc133902c8a473d841338f5086231f2c7c7858b0d9e3c4c875856b05810c3623b87c31c72048c06d8259003a1844188856712560c3416091f2862311dc3e18e390246036c12c87cb000a19341888f571cba162c567903486230c441b085630a461744333866e8a4718ac3118715090a148c25480888cdf48043e5876f0b9a19bc0238f548cdf3d3c805903715ce40cc15987271f6119360018f4b203a162c2b1866f2029184623b87c31c72048c06d87cb003a0014896913900060da4133836b06fe009c03f817703de19343088f5b20ba162c829866fa402199e1ea83d10a3a1e7a32bc303057d18461ad801306c2184400f464d8ac6422a2bdc567058107de2bd8a5e835b01f43bd407fa25a38e403e807f01ae009c0bb417da25a38e406c802702f101a61ad8eb31ebe025c048854907d6295a032c3ff06c20d741ad80c1003e025c048844314ae017c2a4816d1f7d007e0fb85491c2d007600487c3227211dc47087cb0ede44b400e8f8f1eca3d1413b87bf1ea900763e1913908ee2384004864d000e007400f8656803b1f0c89c847711c200240038069003a2b747f9401d8f8644e423b88e10012001c32680690f8a1ebc00982771f8a019471c913906d209ac00e80d880cb09dc2b38065200248043c540699d2a09dc722406580ca0f5c1f885ed21d209dc7f4406586c20d6c1af84ad017e01940348447076205f413b900103ce06b232bce59208222ec1eb83f120622a1c1a3401fa25a38e489c836906d6007c00e83ff02f205dc06b826703de048c09280971de119363e5876f0f8644b400190a91fa609dc82c87bf20350ece2ce83e100820eca110c2211169102e20584508c4f10148774619800642e223fc47f01111856221835a8a4311e423b90288a33009c3c143058a420c12069c6790a3619d2068c4cd07a9016e0018efa8033006402d80d301a2237213ac5ff1ba606546d942498a32132c2068088830324ec2ae414d874e25bc0c081bd0491028e08083eb07de053405183d484e709d4139806a863f0c7c1bd443986be0d6c21c83288c230744029809289cf029c1c244af80a6139c223835a859715941cb8593095e1e6a131c68f07f5084e0048199071611dc39e84830f2e09b412f826322c61d7c014882f02c215fc10986d70596195a274c413081a0ca4274860d827a0d7a13cc1d30cee13f440741ab81221d3c04940b1874a09e407380b1035600e2303c6af193117fe6d38fd103323eb22f1c0031ba517760c981951bf117667e9845d1ffd175e07684cd023512162a0854f0909172e02086928b930fac04445bd899a0ca22a9cacf0a921da421c8552817b103405e453184aa471417d85310bed16c61f783eb082604f42b489eb0111160e2af85f687e715a41f9457b8872111c04844bf8ba227942b085690761051620783d0828705140a184be8677168419d448d88f21234497435193ea0d441bc408b887a022a247c475091e0dac44285db144515be13581250c42036c386881c870709ac1c142d7a3661ecc140425384d6094a14cc2d7053115660ef899900d5155e259864a843f087c19a832702a1) (ReplayFast.packedGroup 6 0x15e4302865323561d7c8bf81790b02180c54b44598e5a0dfc3ef8f7686633dac7c08f9504d211d422c819506621f0c24e86308ce73e1c04886991b32368c3398d928d333e1c34c85a104e219c234ccf871ed609a438986708c23184434c86ad08ea1aa2356c5a102f91aa6354868b1b2d1aa62d0872d06fe19c421582691eb91a667c086990cce368a34ccf6b03261154348c37f0e591a2e357896e8d0b1a142d086708ce716840ca86728d0b00240c98f6b0d5a3e9a165c1990d990a4644182910596254a317c74b1241088e7a282230c5e3e4c8ff8fa5123e3da2317c2231e8a3e1c8ff8685032a18bc09c86a88d0b3e447c6868b1ec118be7c88f990d223d9a111cf4500fe3e1c1118f9b0b3e47fc7d2854d1efe18bc8bf86851b4225bc22986488d0b179c3a08193001205841218f68844701fc7a28f870d0a47fc111896f08a61acc34c859f0c5e455c2c485e51eb91a667bc8f6308ea1a62359cf7d1f3211d42cf869e844747fc1114685894a0e5c39682238d0a088c6cd868b1b251a167cc8d9f1ece167c34242238326002411146af88a613621bdc37b08da2a5a2c3c631225a207a1c6c38d0b0d1a6612186988d5b09a4012468b84d21a2c31746ab9ec216247c846a99ec23d8c0ca859f04e21b32348c2690b3e1a3e0ca86cc8d17455c4814685832619ce13486cc8ce3064c36643e587ca05b20b2c16506b5183e12a91c50e5a47641f245e588ea183a2f0c5e70c0a2a6c3a0875f08a61ae43ee420987fe1bf2018c255238a1cb401883e4826f19fc11a85e50bc20ab410481368bcb018433f83d71222179231fc5cd04aa11a431f85308cdf11dc133880c8ccf0e9c396465d84861662326c4770905055622987e4825b0554096463d88ea0e2c3b888e087cb11a40a3835e825b04b419ac8ff1321088e23c827113fe232c3a58749231a0cfc19a8a0a80a30f94028412f844604ba2acd16d12b113b6004824304d611f449983830c261d9c01384ec822b090c08a44f989f208cc2ac44a98952050a2ccc00911b50a9e15385988c5f167c32943a1874a0e82315c8230f1d18a61338331866205e2311cec3080a3e2a1b5c453069901c623c91391c7244b41b583ff00e1187e21a8652881f0cbc1034379881e0de2240c0eb06b50b9612380238a3a008a171c24505ca0b8c0b6413d827a0dda182c961060a253a1d6c0bd048e10541d680750a2e2b3c49680b488ff120423f46158aca0e5c0a142ef817a12a4044851705dd05ce1af817306b90e861d08088861f0c3c0ea4611872e1cb205ac1ab016a295c19389f68b9315948ff435787de1722124c3d104920f4a0a0c14106ad13c63d184f1048d183e34f88ff085517fe0a3816c85db11dc176459387321cb213ac2750bfe164c0cd90168bbf003c0058d628bb709c44ff89970c15168e2d1800d000e369a2d1ce3d001235aa2c9c1930bfd15fe0cc857e8347068c0d2806a896f089425b40cb853a0a8c065458f8e7a23fc324458b88ea1ea2245c59f1d1d080e034896b112d07f62c784ad011100ae0fe82030056122c0e9457b808e011470940a980d606cc05483848af316842f34559820a152e31488e089f3066c27c4541808a187228cc045080a1d52212c4050849143e23a87f2894f11dc06d4493870e1d52242c73f0e96143a016c54f0a8200b4242448d80be25f2173c2e714fd11c6567840f075508ae193822a88d7141409944478ada0242222c26910ed0fa60038214879f049424643ab8ed2152456783898b1e12b41bcc4170111020e1348082809301240cf83ff0552152a1b7c30906f20fcc09e8089047a0f3a1a8c70b231a1dbc4e943358bb61822196c4e9023108ae1158384862300240068d68861b16748854309872a27aa183c4c3098a41e217ec4790f7509f6023827c85c302ec3eb41718c5e11e41358171126501de01f807685a70ebc15982e0827309a409c42738b3e183a12ec47904d6036a120c12506dd021e0218125010d08b62cf90b08453167c77f4217820a0bd439f412b8e8204aa09cc139120507de134811483cf167c2f3407783b201da0e2c0a709ce0706181808e835b0f5c1f1418b84e6085a0bec4c10815051e0ee80ca828708b42c9413b866a0cb40f684708267090c082411d871606643b58240822b002446640f9861204ea07ac65d01ea1a2a032c06506aa03e2082c19b0012058207cc541075503ce02184448163153c05840df8016177a06bc1e30ab103362d0846a80eb105403a40b3860e129a048c39906a101f6023814280d30ed43f84065895a124a025c56914f5007e0e38228803b111c017857880331f0c89c882b0096019404887cb003a1b3c03287c31c7211dc025801901ae048c0098003003e26ec034901b0dbe3c02034c123159e008c710401f8f8644e423b80030026012c71c801901ae048c032836906fe0dac82c8361159e008c00f40658f8638e423b804b0032035c09180d904b2007489c88e1225a1f2c009800300d2162c36780b320de414c775807d012e402c0f7836902ee0dac1bf819300c902ce3e18e3908ee012c00c80d70f96007403486cf0b16048c06c82592272238400989bb04d60c4403e903080d31f0c71c84770096006406b80d9003a01a41338f6480d3048c3e580050f8644e408e404b8f96007400287c3227211dc4708e3922fe))))) (q (q (q (ReplayFast.packedGroup 6 0x24340a1413d9cee416485c822b216103a601d816f0a9e0e6c027813d006900de08a90a8806b00d401b80e9043e070a09ec39b055e12ac01a412f9bae042e1f8839508c60d62083c4150a7e1d4a039c79b09d201ca062c247099a019e20a87a3075a04f201dc12f034200440068009062e00ec6e783f1159e0f4c2668438807704bc0d08011001a002418b8353025e0684008800d00120c5c000816f212e0fc41e984cd0b2e0e841ac845309720a145678423087a019c2d981e10216031401d81c3064a081c0ea82a9089e476c08343179ce235b473091ff1d0a247c2708e7f0eda25bc8c6920108a6282c74341a1825e0dec18b91ff03420d020a2cacf0ed215240a283888343068486d4317862e10821bdc317025e47fc1bd847300863c2448f8ee888e7081430e8a8920c50dee787811521a1058e2828162862f04bc239837b09da0c5c26441a18342419a18bc3f1062d13b68ff90da86f70dec07584ed1df241440218243042113b60d08a5109d90dee8ff8f0f008627941bd44fb80064262276c00503d111ce4f284728993419c0d0909688e704bc8ff8e8321b6437483390d703b217021bdd0e104ca41a2097c12f06f610960068e8288433a0c86790d7007e076436e437b825e3a0c01f893e862f05141e9859706b613341d18088825f04bc0088341062d04be097835380060d062389096825f04bc86781151e1904be0978011062e425c2a48769159e0d4c1c4431781d6425a097c56320ce437413483171bc6064c0974317850a0b260019096855b010c13240eb8a920fc407540a9815206cc4eb429188260342140c03f04cb1874222422b848601da111c00d007e081208ac043040904460128f870222088c7a28115026e000c7b98f550ad617947d042239eca085c7a281370b0d085e7aa856d1ef5081630e8860836309c449087490abe45fc3d341119f1e00942b18fa10aca3dec7c38137000617947b940f583262822031c0411c550096031807f0222009401781b101ea3e1c389855d23661ecc7bd82811d7d00be10284fb040208ac1c28791005e029c055835b131e0d720d8c0f500c601fc01282651f0e3d1404887131d7e01147d18d9d09821842012c0f51eca018c03f81110a9a01bc7c3802503623dec3898fa3042e0114111402580de13ec160818d04b206c437f80251f46085c000861304863e7a10bc4c11b3a002428840259b2e3df4004802483630dec7a4411181ea018c7c38111127a0b2449e8216822303d4088807f00c63e1c1328f45055a3e8438982910aba011417a8d9c822303d403f80631f0e01bc18b81b10222085c7c38f7f1f5236842d084c1001215e20d8c06309f60b040d8898704f50c5e2a6807e85933dfc7d485811d85085e389821709910ab61cc89f50a86147c3e786d88523148c762426589f6080404884728447088c6be42178e263e8c1568ebe82233d247a38f3d084a3aba07ac0630d9204447a2807f00c63e1c7b2821723fe3e7c148859f1f1a3e6c14982431d7a3de4202858b233e123c3cb879d097609943b09157138208d416480f485233d948ff82931f3e090c21d85c31efd085e7b291ff00de045c10b82430522167c1a0804508420c5c7d044218012366a1a0cec31d6e13b46be43218a021692148c06f042e090c190824300de0a44022860286433b0c6d080450a750a461a08d7c842f3e947be8ec11b3e11d400483208223018c364806300fe3d147c3813723fe2b6c1488f87022217ac2108243148e3b0c0228217012236822f5cf931f223aec1358243008a02443ea80091b3110ee135833c88431f1c04885ea822347fc7b48f671ec211e4318869f11fe0442148c291122a249c21d851f0841196e23b817c899313243714623928e1572308c0090411181623c8a968c071b0c00485e51b2d0d0600483408be7002436145eb8aba0bd46cf45c38c4601322a5c54b105d160623b83368af33e1c7618623008a0f2a104c3cb04121e3a2b8c2430a77002417a85ea8a471304371449d83ae16aa1a0c6530bce455c1a0447384561e4218bc3171ec910062a0855c862f09ac3ea42ed831a20da031cf551f0e018c7a28115826e18c4896881f1ec9018e03181151f0e3d047c88f611f1a090c2cf85230679018e2e18062856308c42f942ad89820bb212dc13302c31d042f341378b3e3e5a08ac07f00c63e1c900849d0dfe04542bc85810b42181434584d90ca61d84229915722fe2a5c248860304860c5c22d8903055a0ac412d813708e625cc2d0860522c61304066853b000210040b08193031e2f3c5e5865a826f194c8ab8903048615c462d8d971ef204dc47a460388ee3df21e5c7790795160608a85791f4e090c3898267067915e67b58f5d0b421a2c6c9822380120ef208ac4a50af2099c1118fa7022a368a2bcc2231ed512767c3806300fe48047a4822306f73cf47a18573231a11dc54b433184ce19c2019c1bf0065088e1cb85a10ca645fc1bd40639eaa01fc7c3822306623ea47a385a11ed2018c22cc5871f25018e7d48f870b4213040318da112de114c35f40639ed23ea42d080630ce10cc6111807f1f0e3d14198871308b218c489685e70ede1aac0ca89fe88b33e1c38985e70ede1164345849d1b3e16246c9449d84e21a1222ccf6b0b123e9a198cf870c2219cc19884c10b421cb41bf8459032a) (ReplayFast.packedGroup 6 0x28244f28f108387000c0e1854d1b063b9c26182af08da11442e487cb14ee3c0a0e1cd8504e23be20c7c0350322000c15c8009061615342b29059031e0df41ff854d008e00143da87cb098609cc0e1430b808e002434386e5000a1ed417a874b0326000c84b84c3069a114c1ae835f06fe0f5c03c83c4857300d40c8800306a60ae42a690590a9a375c26182af051211b42cf845113ca056c85a42b986a60c2c84b82b91bc50c2e6e090510f6e25bc1eb8453061641921a9c047000a1f2c1a9854d0aca0d640c782af013247fc6ec418f88da063a1accdbf055e11b43dd4353a12e0d34229896f1bc509c61b5896e8323000c850854d218d04364f290ca81c727fc138847d083a064430580db01c616dc08643518b3e38021a5c81f219d0d068d5876f01050cd648f84830d223c62195c91f1e1d0ab62c984691e160ab41af4321894a0ae64f282b8862f049447d42ed89860bb217cc69121f90bc6092847704ce0dc406d81ef1c7207543b38ac285df004485042ed880a18d216bc009001a35c448f8d76858b275c03542b989861edc4b783d708a60f8c227859f21b2056e3e5876f0f8644b4504815b13a10ab61eb861685130e742b2832a850315a4078424987ae24c2117c2d70ab908ae4dd8eea835b1b6449684530359088e2b4809080530dfc01440f5a0d2438407a8de4838717240e182432165070e228846d055e070a0c7c2670dc10516003836281cf001c04d838b0332038635d8680806b00d407083f1028a00d407580e0806b039c01a8f44830b11dc13387f310ee1c348d591b3108104f619e815b0d99039e01a80e101ce06147b240e781ce038406280351c5a00347bc81d91eba099c14487ff0ffa3ddc7be823923fe173c39684690b0a17da083c0031ed903fe35d879681cf03fc07380351c5202dc71b85d10df2041c71740ff81fe00d409e803d1d7d04f6006875881ff003407380351d6600f400282051ec227942878f6881cf00d407080e701fe04f400680091aca01cc2c98e2f123e38d209ec0ff031e099c09e811f097a38ba0c7c0ff031e04f413382831d75063e01e8758827b088c09440ff9c5a3adc006803d04ca02641028f7f1efa1bfc7bb40e7806a3d92070c07f006b00d4124813d031e03fc115822f01ce000c13384771b4e1fcc070870d0ede1f0c4e940e7920e0ffc073847705da18a2117c1f900f63f4a115c249031e03fc2a783aa83430e2c2bf4185830a255c8d9822a831f0ab41248035031e03147ef418f806a09240c7813d03f201ec0d085a2831f092409e8035031e03141428e3e831f092409e803503f20ae40c781a1848e133415c84150f4603b41bb81a1090d07e60018fcc831f00d41628a450f46063c1eb82811faa39246d781f9045d0a063d183d7031e00d41408265007e39046b3844507ce21a2140c2811c790b1671f82811fc50ae62b48a4481db0e6c076424984920ab64ba813c84eb000c764409f813e1d52124c13d006a3b4409288f7049104a6148812884af000c7e942499fbe05ec8004237807e010c70a422f85e23f6a115c77b0e7a0ffc1bf83d50b7a0d72110c55d231a46cc23a853483f300fc1c6418f8aca291209ec0351f8904a61ab824881ff03fc1e883d5099a08da07fc41706f208dc2cb40378006416201ac035044204f401a80370a72416201bc035006e41f401a801101fe279484540ff8ca2143c23a870d23561b3c07f8271041a24bc490818f10360be409481f90c161d8c425869c844326ec13384770fe646ac0fac76f02f2056c89241c38f9a375209ec035027a39a4133847712ae0d443f9413d806a00fc006812f800a0212085c1d90b49041e23b8537103d03fe28791ab13fd03a68d9918d00bd026630e876d04860c84393408588ee1fca02fc335091100ee229896e806f004407f4035807603a412b8035148a11c40838569000641646eb90bb0012085201ac03b01d2095c01a810b0006017c7808935006d017e01a80e90076095c2b291ff01d6000c02f822b1e063b9c32e8d8280bf0024097403581d200ec12b816f05720e6c113813d006a05bc0e1805f07a20ffc1e984b90132000c7808043006e02140f781d520b242ec1548886810b1d1c042819502b61bd482a90ad22ae27420e1c22103a104f61cd854f0aca12a415740e9807605bc074813d148a1e8c20a8247018a159425c81c304ea07d421f844306ee024c0f7846d0da907d606284f107fa1e8a0e1c03b027a091c25c87a307ae29142b285690abe0314278841501d20a44008860103ea02242eb844306ee024c236852d08a608bc56b81c3007e3a92117c2e70cda074a09ec2ad00760a44124835701d2000c2d1813d0b9208bc78042ad800600ec07482ad001a00246ba42ad858a08bc57d81e0845f010c08a861d0eda0ab42b491ff0bba37e483e91070f821ef41178902855b41f41569108858b15948ff8223045638647738285807e1d62115c223008618743b6822a8447153c2a382230c2908ae30c84e120b1088e177891483c3081430e84851b11070e00882050c3a00442b484851bfa09946e240e980760a4407487a3082a13c40d08089037f110c0d541a1818a13c40fa87a281d300ec14880e904920d5c00181a1037e38641118efc837f00dc0068e7683430b14206804f058a10341ce82af0aca47fc1a581bf2402)) (q (ReplayFast.packedGroup 6 0x168485b420d849a05aa105c0411c29081620081f78b42400a0fac59f0b42446a0f3c2030d85078613586e08053061c0b2818d0051039e01e80e680a3003c02841c38ad20dba0d8c0310c7d05061f58140832f13f41714065895a01920c8c517079900c601882fa82bb01042bd41558ad20c220a4c159006504562d0904881d3011c26183ca81cb00cc01a80e501d204547f68269000600d423c811112ae0d04385918d103a036450584510c42182426e89cb0c661d9c18d8148822b00cc01a80e5022a05ec7ec411581ca045401a803300063f3c08fc957236646342c7411581ca03a601a80331f7d03960748033023e000c08a8fd3006a04440bd84c30066099c0ae80e508f2221c0cb81990f760aac3e187cb1c7217a43b780d90c4218240aa89d082bb130c019800102b63fea08ac11f006a044401981151fbd056e2cf805c82ab128c2954139882224a208fc0331f8903a6019803501d23efc08889bb042a3f640bd8fec81d300d4088820b0986000c02380331f7603a426a8fbd02f63f2207ac2e11259020e32185f680b704746e1403380b603d4019803501050456133887b13a900ce01a811101ea099c02d80330986045408f81950d9a167c139817b2225047e2618191022b11e410a815b08a1043600480e281eb00d4088810d08ee016c26180f52109043601a811100b604340ca80e502290436019907c81cb11e44ff91d10f750356261805d8d7e244c349405b800600cc01a805d04ce016c23b887723661c2c8c6877b0e7a035406d80d90c921144289837f094210a422984dd06ba427c676891f056d016e02e803500b6099c0368651021a065448f881f0506255c08f87430e9200248c681d722c6455c0ae87a5047e0aa4072813902aa05ec8634155a19637cc2c990fc827311e42ed81f508a2145407e873481cb07540f7800301ca428c23c81b123fd043601a803300ba000c84f90c302f604448758479042a056c226800908a624b46f540e5a12605ec852405d80b600d408681950272003400482c302aa398c21980a701520c94072838500ba07bc1bf8ab923461cf20aac00320a6070c83b89ff20c21d2c0aa892c82730434001805b00da00d409c820510c246cc08890531992333401f8e630e7a084c1bf8dc306ba02ec02e4139821a00d4430811120c205ec1069076821b00cc01a906e820700246e440f58b3e102a071c4e512260d32019c10301c600d4019808392ae46344ea81108067040c04180e300b600d4088800913ca00cc2a6832103ce379a019c009001a00440198dd68107020c081803513760442041c0350222043408180e3010603d2086c10301c600d40888003008e0782081c0e300b600d4086811113ca040a086c0370a9a419a081d08b00e301c43e189d481d311dc26f88ff0895038e02d80350476038c4f2800301d243f485282430a9a0434133859908ee040c6f940e984d204e42a681f701d221da0fbd0c9048607dc6ef896f08a6169a09cc0032146090c2c4813903ee1d9c0c68dd104e201c484942718aca1a9c1ce82a681c700d402d823b13ca41dc32882710a9a418483a80710f86017c244879d0f4246cc22b91b9067e46ac24280e284e3000c829423b855e00d411d91ff13ca0ad487c8271086208e422985830b0a0d7215ac00321410abe01a82b9056a0abc4f28dc3090a46cc8c6805f20ed0b0e0048dc28573199c15ac003006a414a157c035055e153483042af806a000c2e49092855b463424442738b3e435a0f3c15b05f900ce0198e7681eb011c1a686b10c3a114c236874b12de245404c89e501e9020e02380050c3a1d2c3b685c913ca020c0f390d882c7090c0b1425f800a25da11dc5cf240e431a115c4750fc500ce21980a70152039401941f387ba268202dc03500b604420f8c045007a39ca0f0c9e50c3a02643a5876d0106426c2e490be831f07bc275412793ca379a081c03b101903ce1e083bf233d016e093803500b603cc0c782ed1e3e040c40f418f85da3bc2081c74b231a2752079c10301e600240088035024e016c02384c31de23c7c0c7881f0e96463422784531b1a24b4780418f9df23614156832a820703cc01a812700b6063c0048011008e130c0f08267024a207c48f874b0e921c2c390918d22ae2864081844f224a08ec16141e1898604941298191a19e05ec884418f831e065409281f5022b419c0bd908a81e700d4093805b01e6011c00182051e123bf4023834d08a624b40f040f3806a049c02d80f3022a0d3422980030a821db43a590cf215224b41ae8a8101060e4c25f910881e7049c01a805b008e19a438e85410fee1d2c32884c300fa03cc2f882c7031e065455c857703e607c412f82b5229215f432c418f824e41f202dc18f0322016c7898eeb032a099c23b8334831f063c00880090456004400490c721d242846f7891f0b2643da115ceeb20de065409281c320ee07d642189fe8387418482982231b85063e78b811521d1049e01a818f0386049c1158ef104ce27543e187cb225a07d2115c58d024f070c02d822b00123bac6c3896f08a6049a138c36d13a108a6106862e83870bb40c8c2f120e5063e01a81910006063c0e1800904e215346c18229051109c60048d851df20c8477441c38006011c0e181930c3a1d2c138854d1dce28244f28f0484e3011c30e874b1dd2) (q (ReplayFast.packedGroup 6 0x235a049c471011f08040e883190e76023c04981ed082e087c07c818286370c6c53f81ed03aa0c0e19382be811b08040cf8319011e024c181808c865f0cbc1ff878b00990cbe23b83d509721e2c205432386460cbc103873a850300f41404305852e1892158c5cd0c820ac211dd1f70ace08ec2e942f193ca3fca171c2b307d90a6e0728ff2851311dc4e441bf83ae06fa140c00701362c0c3434261886a1ec212fc2b3098a187a118c46108ca08c4068c37901a1096e1ae85450b0505d60038174847f114c3b4423b8a9e0e8c32381428413066431e405f8f96017a0fac0350f15002e1c3800b04c1072e2ae918d08ee14bc026407987160664003807906cd06fe1eb80608337001c361417587161a3209ec1150ad208fa08ac281027a0e5c08a81490412481a09ec115029204f40fa859f0b4209a40ba8149076a04c4703413f92e60f2209ec13d022a0a0409f804708b104fe2f98149076a04c41718e10827b04541348671022a0ed4098813d008e161c6cc413d827a045200dc46d00350456140854d022a066c09f859f208504fe09f8115033640f414083b506c2096c2ae904b0f6611a41af83d70bda06520cdc13f022a097c2b6859f15b607d40cd829b1e51066e8ff9116827f04541da8131027e167c702413f822a0ed40988dbd0ada08ea00dc3ff003504560cd813f050204541da8361032a035602380d4833704fc034825e827f0ed41b081bf033604fc1a085f283370a042a6856d027e066c14481cb053701142b841cb95b63c7a0cdc56d027e00241da813103360a24121846b0bfa184c15487cb0ff2204c12c89e9138214a4277837f0cfa072c14d8543064a11b448580f685130ed41b081bf050215b48ff82f10b3e444209fc289076a04fc023836103290bc61da836101aa065209fc6c3027e0a02171c4c10b42017209fc13f05130ed40988350827f00041a186310aba194c71c918d22ae017425d826b08f224cc505833d027e0362140c07b0502052417190c10b420ed409882890d86011c7b942e3850209a41da81310292084c3388dd685130524000800905c6376c2d0813c850f011431583ca850301ec80d807b045a097e2b6823f876a08ee1b080f10329085e020879484131cb42e941bf808e06520d6c0470be5003e098800f1ec904c609881ad00660e641ae835b09ee2b7408d83fb0f9e00b60168376835b003c088413d827a1b0a0cac217004904c603d800f1ee504861f080cc812306cc0ea407d89820822007c12100fa003c11190f90262003c03e84a5012200cc111839906ba114c0ca87e10e5a0bc20cacfed1fca1f840728fee812301f411181950406003c87c800f00fa0e64098819501220d740d686d909ee157c0df8add0b26046c3e784d1060a0dda0dfc453079e3b320d6c14904050656007807d07320d742298195001e01f4098839906ba114c0d6839906ba114c048855f0db2179c34f86bf0ede11b425c83770f9e149433d82a9057a45d411a8fed0472224c14341ad8292065635f84c521f504c603e800f088e40c2090c00f20e502ae090899f0fa901f6001800f2141015622e825e801f015400781f30359015600784c30732011c03e822301220d740d686d90abe114c2cf83d7089e1f0c3e287cb0bd21ebc3b783c507fe0ddc23688570406444c134805522d101f62238341035900ce1cc835d06b613dc56e83fb02361044055400f8cbe416403d800f098608b456e90b1037e39da007c07b001e2b6c03e8033051101f656d84c3006603c42b481310986011c35f86390aba1ad434984e30e3a4634213807d08a2124428681950b0e1b8c7ea41958ca6455c6788fd1215a162415b41318dc64072019c213203600cc7e9400f801e065409841f38b3e42120cac4c3008e166c8424131801e4162084c76f0261003e084819503e615a4078800f040507ce1168280832b0654084807b03e5003e2dd84c323fe2b74888800f1d3907ce116901b058609a485d4195892a04261ac810903e60c1c11d8fc5002208fc2d082890b420044023836f1dae3bb435f80f1032a03342df855f068a1784779436f959a404211fc047000a1ed44ed908684770d640f9856d06de42320f9c07b02130d641e381f320b204247eb8ec904763eb2084c10904260a02084c1091db23c1411f8f068213011c1098289217a0acc1b881090676179c854808123562ae480d43718e3a18e211dc04704ce08ea0f9c3590ada07ca1b7c5a101e107ce10980f0801f003c0f9436b88f215ba1acc3590292095a1acc359000608b21acc0f10ada0d4e001901a8683167c820428380160a0a0dfc3e10b95018e02380628357066427540b5837e02d2055c0ab03550cfe5439040866b07dc7f4423384d60cf41198338865741042ce90488643001c1c7431b83a2074c180840f08bd084600382108617002c0078d6e8613122c74642f1829243b483c891f21fd0156154805485db1f247e942e39fae00246ee42e18506001c71542c784d20b0e366899f06790ae615c80110016369215ccfbb001236fa157c5df1c32001c6c1423f8b4208fa155c2ab001200346b142ab9afe001c70a42a79b8a001c73242839b2a003c6b2427184e2376c0078d7884e3001c0058e78847f0acc8ba413d84d204f211dc1250566131c48d42118892267c108421582d6149c0b642138b3e) (ReplayFast.packedGroup 6 0x41c2b68fe9075e1c8c171408b804201f404e856d0232104c1ff811303de041c04381311506022a04ec22700f63b22045c56d0232044c04581ff044e1a2403d82bf1e76055c09282b3013a228a0b0c22700f63f5a083c021010e3b5403e807b1e923ff47eb8043044e0bc41e1815a80fb008403e81070287003c2b68113023201ec0f783ff088e3b242fa8f3a820f01f4010808700f6067203ec1070042021c0a1817d03ee15b47a283af02c20aac03e41618e463d1415984c107d9050e0108fe91b5a3b440e28e44826335fc2fa8d8e820f008404390028043008483380211e1a050c0108107218e168402284c10262004402e9096826305bc0ca82b30aa9041e0438021026203ac083816105661e042ae8721098a0fb20b0c0032139041e07581068287008404390de827b12d41d84131810e008486f8e83001a055c7bd4021826200847784131804204c409e800f0042021c6e480090ada41cc32a820a827b04f41138036827b000c09e844720b104f66e481c51cd104c6043908d0043021c0988021027a07e478b413d82de3c7426d813c804301ec2b68f311e0202f4010856d1e4a089c71081d90b3a02f408c81911b1a3c7c0b0882e80430e5c48a89270ac2050c209823b004104c60f0813083f305bc0fc40db807a036a0f0c1e1010e01ec2b6811907fe044c0f790bd0bea3dca0e2c56d038907e62d0813c83c305c4098408f801200f40ec808e826315b4043816f02620024101813d21f6055c0124131826205bc101813d1bdd07160898237023105462ce8ea881e3167470640db81360382043c08720ce021c01b808702e23d942b6907303e603c2043c151010e3b2c3648fe31e7a07e41dc812504d6036c1298e390e1612e4261876710363f644fe860b09020aa419340878ada01ec0e28ec90d92044c7ea81ef1e7604940f0825d1f9e1c1c08c91c7010d0716768856d23fe1b240b8854d1e8a07140f0c4c3024a094c80041c59fda3fac1b58fe482e315b405e826f08260c7c0fe860c82a305c40a882c882e305c40a881170aba1ecc8c690c7013e04420b8c1510d9212041f884251e1a3dec86e847903c10546364807b022a0544850856d02320ffc364811302a207bc03d8f731e02049454f86f52372097485d41518d9204542a6856d23fe05440e28f1b1e2605c478c41c58ada0544223854d23fe1b2408a8111038a002402180990d0e43f471c822b824a09720e2cdf31be205c46f54151817a04640948395063d00be56d802e811f125c417402f841e00bc86e820f011e024c001808d2175024e87c859f2225023e1078003012642ea017c003033e0aa4017808f0222045c0a8895d20a105462ae918d0f66257404f9060822f09cc863408f8126425a017c003005e08040cf82bd05521cec038808f0222045c0d7818304b2054482c874502bf08b4850415182be41cc26181f30581045e08b8475000608040e881d702a209242a58dd102c608aa0a8c475040207440eb81510a9617940b1c3511bdd054608b907d02a200242f283511bd5054610082930abe07440eb819f057a0aa408b816302be09640c18151220d057e1b687a482a307440eb873b031a054414e84b702be17dc39f84530559023e038802f033e080408b808f0126071423a8003040207440eb82490a96375a124c0032151084e30585e90c61029e21f8262813f17b42618248811b11dc2ae869f23660b52024c387013e037a017cadb005e0124001808d014e424c10984c10dc6083c84d40a780060ad4109865a811b00bc00190bc805f0124053802f20c241b432a84c105823d72017c0a7068a012486f82f90982168404682b3021a221c6f1802f21b90be60538049218d02b6204869a814f01241b780a7060e41cc32a82c0814f0dbc05384c5015a1684160c04700b902b61b780a7056613141a2804908ee221c42a842d0f9609643b782c10e4e15ac17c87de814f01241b7834504020dc42c6800d00123aa470680a722a2139c30d80ad026a106a1b8c20f033e4404154836d13f90dbe0248f871f460d9e2d0865a868b01c47ef42358982017209fc23515661db422987b3027d0b56229863706b902360b781948093000c1a2808d0092425c405820103a2075c0ea873b041e000c15f82d5031a3dcc73b90bb08ea1fd440b885480930234001905f213a083c02490c0868b000c0388fcd011b11c40464337a0e616347b2432f9f46163487d41818716060211dc5670476153c32283a30285091e0ad8ece833b111c7eb41918ada0e6418f4065882a091c3d186d3033a0ddc03281910ed20b9218bc0031f750bc62b68ed51fde36c411381130232392c11bc1ef07fe0a02105c4c1050d01d61cc892d017a01d2037c323063500be2b5806f005d05f6022820a80e3000c03841678d9e143a028c45d00a1039611b83f91c4901c67e2832f1fd211dc0388ed1080a0cdc801816720021b244f280e482cf0c5c7a240719f8a0cbc7f481671f6a01c480082f11fd20cd432d900280e301c47a241679f8a11dc1978fe91fa6059c364833502fa400a0b3cfc5200209ac1b681670f4903967f980e51f690bc607282f0865f0d9c7da83451da20dbc80086c9065d0dbe3f3835886cf11dc01a8267200610b47a243598a1e1c3412e43458092083c80043278d2e09e634182788633011c0ad40f984d6)))) (q (q (ReplayFast.packedGroup 6 0x38427480a3049506ee11181af8aba054e0a98e0c835b01b4027816704462bd4022859f1b9a2b740cd8e6e833b01840ce4107820e05320cac5e721f20424839415ba20243340969078803701b4027801b02b601b4027815100da013c02b819515ba43dc080814b07ae075c0cece090b563a920cac57315ba06240c8c101037e052a0c4cdef06423a3a0bec59d20e64224080814b0cfe0f5c0eb86c682b7006c2ce815b028708bc2ce8ae30285059e022859d0469058600383b2828713040a18add1cc1056e022895507ae130430b401b8036056c0838add00da015c0b0810102960f5c0eb80a70b5638320b0cdf51d2600f4108415b82b601b402b8e0c82b72b742ae815386423aa20a6d0791b9a04040a58add0c720f5c0eb8e6f0dda0162052c5ab1d11015e3db80a5091a053200dc0450b3e006c571859f045e41b200dc95507ae0e5c2cf8057003613fa0a8c4690e5a0bec3a682550b22065c2fd414f95c641e20a1c0410f0d04860208120806701d401940498622012206dc00701b504ce29f82b082630b841a18282824b02f40e1411582b2045208cc25507c9000610c8000821f0ed400740f983760832072c159000100be0178000819b105c172404f9da200047da804f068902e62a6829a809f02e402785c9053502e612b80b9009e1d347f4800106460fc418d40b9876a003c05c82ed040902e602290030982056c7fb404f80e23f7c0278035017203340018fce819b013c01a80b9001e044417685d9069902e602780351fd2477c05c40498092369205cc04f006a02e400785e723563fcc4728fc4817325543cd83d708a60f8c088404f809e02e407285a1008a033426c86c306923f4a072c0031fad02e68018fff009e0d142d080450676194c0668407080645fc18e83d70db232344aa8dad0c0a3fcc7fb84d9059619fc1ef845704da181c1a7404f84ae3fa405c80f9044e1e2c05e804f021e0394361410f81ea39140038dac81f301c47de40f387ae127205cc78b09ad022e2028280810f0fac1f783290832022202ec3bd01e613541dd847a804300fc75a4001804200040384049800e38ea012c47d0fa227f2000c025009200040088f008003021c012804900020ed408884c30b520172043c0250092021c0068e20804b0124008802520b20094024800d004239a4075805f81d20232012c0250092008402f808b05de1014000833b002242f2058c47710a9022e02f80250042080c046405f80420124012805f05de004411684770c45017e01280210d920444046809300be1c3407c402580420124012808b004a0124010800d01d6029c046408b8022072c03ec86301150096012804900421b24008807d1ee604941ac90ba80fb1b24075848107d60fbc027807d0162238c2af8357099a22f417b89610cf611a415d825b035e02e203fc55b1e310126001804900fe3c02085c043007a38aa083c59d211901fe03f810700860442083c07f00921b0c001815e8117000c858407f80920084097804300fd012604580491de1026602180988207001402f40e983e641ca045c04902060124010907301d6022c08386c901d603a401e812e820f157436186d10131022e0458f6480fb03ac1f5804f07de02c44718357099a0bdc45e827904fe09ec0e682bb029e0622024c04900fa0ed408880470b521b0a03ec021009201141da808502210126024807d010f03ac78b407d80923c5c0108ebf15f604ba024c021009203ac08886cf00be0d9403e40498042041c088804303ce0084083808721de3a3c87b82430091041e0978043007a38ca082c5032119040e0f9840080bf1e8402f40e982a2399a06fc38b21d1029e0a88e9c813b03c47004049807a042a012c0250206012204cc03d1c5101260128f650092009477840498092009419b8020809301240128021021e022e0b3908a8093022c0128dc900861b3c012804903d24162024c0210092416a045c025210a00946e480eb0d9e1f2c73480430d021bac0ec805907ae0f4c4bf835e80fb055c1974025804a00246c68021004a01f408880091bde058c144407d801200340088dd701d635d2012c021004a044403e8ebf007a38cc075807e80fb3afc03e8d9d00923dca03ec0eb09020f5c7cb8d9d02a638ca012c02504fa00940218afb01d6000c7804025804a00842628510804b01f4798807d004a00840458f171b1a3c041c380df035a0edc3aa408b81161cb40878f1706fe16a42158f2e8117022c35884750d923cba045cd871e320bd4121873f0eda16d408285671e2501f6012802100fa022c87d84051c1a124c85e408b8d9e1e84045872d06fe1c2487d408b8c3a1db439f808b048616d42b38e0d0266442a045c08521fd01f603e8020810f173c3968469021e47dc1ba80a706bd021620286cf0f6a0d342618453078a1dcc28c407d813201f400190a1080a08b4074407d8d9e1e84364807d0e5a0dfc28c899121f101f62c690f6804b008401280050132143c796810f1e5d009601086cf010900860108345004200940438fcb00fa3efc26085a11d8e0114007856d050e0ae40ad8fc280fb0084012807d088e0c5a03ec021004a3b1c6d2807d038a38ea03ec227062d0096010808700fa0094007814302c10096010808b010e0f0c2b68025013a3b34023824704e902760458021010e0cd41e1856d004a) (ReplayFast.packedGroup 6 0x1ac15e8a050d960c3c33b4023902203e408083ef029604440ef80d7099a0b644a0401b82de00ec078803b009205bc04380330046080c00d816d02d645cc10a818d095e0c940c78384803700ec0248159003600cc0118203020e01e426080a500de08e4060835f07ae099c557912500ce085c3b6407989ae41c2011c101029611c41f783eb00f209340b582a3028e118c011832880f3052c0ef810100a620440d9806b03820752019c087007601240ac801b02de00cc03c8203020e0534260808d05823de203cc0331022226c0da806b0202028c4c38999035e14fc03c4087807601244088159003603e4030806b010e080c03a854d029a02546f0906504ce2abc0668e80812b196c88a4087902203e40d980750202052c08e8053082e04d404a40498076056400d8f250092080c01d8159003643bc0c4911480cf3a3474f8e671d4638c42f684c105660982030c1df036e05a2024c16f0076018408083f10296123403381d707ae056400d80491d3a01bc2d58ae31ddd01be5718dc680cf04040a581df0146204444d80f5035e035c035853f130e01e2030c03b0296075c08083f107ae056400d807300ae019c02480611d023c2c2d58de080c304e40378f271dde362c75e82b3098a0182037c5ab1c06371c12f8d9a80cf381c75185ab1e55012605385ad0b56380201dc03b009211a4396874d0ed2050416e806700b601bc04383b1096617ec16f8251005607540e8830303d9021e234872d0e9a1da403782dd07de0e941bc813b0936025c01585fb11aa17e2037c3ef074e1064043802386f2008a033c4690ed201ba024c03b01d611c401d80eb00ce02cc05d80490256054c063908482a716740a940c79c02197488840bb818e021c20b802380460f52059c03b01d6016c0b780c7027606bc29f841707aa1b4c24d84b90a36025c0f780b3017601e6327862500f102ee1d3896f08a602ec227803913f21f0a09cce67030a387a075c03b01d601ba095c5e70b5e1dbc095813880df05bc0374151807e3ada088c0870901031e1e983d1082e0ea201dc0c70076019c396837f08d241cc0a890c702b625bc08890e882b7431c839872d06fe11a46f7819308aa43e437f85cd21d211dc27c4151a0e611a42c9879b1bde43a4004828c829f00ac0e840c780ce00ec396837f08d2031c2c9896f029e13042d086310aba44b48c68a9702a21f7c1a5415188ee419a0a7d08d21be442c088c47704ce1fa2063c72d06fe11a408880c70b4215748c68a9708ee419c1988de2818f13042d080c68223423470682670326044432690de82231e6c0a7910a807704440338151001e43dc83990c70486247c337803b21d105460a88dee8223019c0b3800f022216840ad411182ce003c088911f211a437c270918113a9059e0a984c10b42031c0adc65322ae45fc54b847721b6138483340c78a9a031c133868f1bf204347c74153a23e423432e8e0c82a3080c2d7414f80d21a3a024c2d7009104e66fd84e11b8903fe04d80ff0e11012e025856902aa04e4044414d811a43120a1ce33000e367208ec08706b60d7c1cf8328820f2b8c84340ab800e02aa052c2c11ec5019e00d804f00ce016c0388fdc80cf006c03380a51fce0d9c7ee40a580ce006c2a68f45001e3fc47e18dab0566099c2ac87a480cf006c7fe4061886a127a00dc16f0036019c07880a5076a018402d81070b3a135c0be4107a11a099c43b884d21bd01860b780f1014a052c0eb810107ae3cc40308f2c81e300c40a88118819b010410840a5814a16740ec859d15c613042ce80c785823d92052c0a50406053a052c59f0c72194c3d7917f15c6027c7b54075837a0e9c0634067868a013c2a6805b1e8a0f0c19a800f06323f946d48fbf04ce0b2a02dc075044e0334033401b82de01b4027801b01e2041c02d803100f3174c1c0405b82de046402d83b50202052c1eb83f103ae01e42ce811d0376050c05b80a51bd1050e7088ead01ce439208ed06d1b9a422c8418209212101e60a180610c62179c2ae91390dca44b408e81ab0212383c87080791d550476834907f211e04746e54143829a18c42f381bb22721b9489681091c223ab403c90e480b7054c2ce86310bce157489c86e5225a050c02d8add038a070c0848df300f23a4202dd06120ee016c8374153835a056a083c0f1003601b40278107001e089c05e814b05e603d2083c16f0232059c080814b07ae0fc40eb819d02020fc41da81072242054c2224167840606540b38189808a08d20b3c6310bce44b484681672242142c70641678212443a08cd1c505f6046411284f481e3006c036804f032203c40b3816f036220440c481b5113601ac0f081010146261c4cc81af0c4a14fc32741e18b3a0766571907283130624080814b07ae0fc40eb819c83573a5c1908dfa831316742ae90e91bde06ac4648188838b39f41908dde838737ac1908e8a837f06bc1ad835f08ce0e820d7c3ef07d60e841ec40f182de06c40b3881121f604040a580a307ae0fc40eb81df01e2226c06b806b130e18944ca864e81e306ec0d780a701e2039c86f41bb9bfe16ac74d416782ce06b62cf822f15c641b20c8c06d009e006c0d681bb0b3a06440b781b115c642220c8c19115ba088c2ce8ae31b86398c332819a83772b74111856903760c3405380f1040600f40cc80070136)) (q (ReplayFast.packedGroup 6 0xc408c404983aa08741ea83f107de22f413c80f71296203c173820700960122002c00500b2083c0724059a022015e0088057001e36ec8208a87206201640868f5480af0014008817b000a00442b48a451dbe412402b82231b7600240ab8f5480af0164008c05f002240c41a990252082015c1fb8f5500ee14e472c40578aa6015c81285531cb201747aa405f802240c419581cb2049017601f812e802340941a08011011a406a008c3410df63d52002c159005e40440028159005e0044543902f02b200bc1a0801080af003472c4011800a05640178011022a40c2008c159005e411c0ac802f002240942ae91b30bce1dbc49989910d224112008c159005e001481290312036004402e400582b200bc808800502b200bc02b904100be406c0ac802f208e01cc02d826b20763b7c19e822707ee39642c9808f1b75017e03d8057800a0564017904704424092002c05702b200bc00290250006406c56783f107fe0f4c25c919f208d001602b8159005e3d548128e59001a00fc002850f208d015e0ac802f2022015c148805f017a04a41ca83d880bf0564017805980f6406a02bc159005e0caa024c14b03c6077c08083ef07d6173437c805700b2065c024813300d6017c1ab40578b9a04041f5823100ae093c041405f86f204d40d9809680b304041f581970266052c0f181df014601641d8824f06ba035c03585ef130e189202cc5cd02da085432181da80af015c0ef821f02d1015e02b805183c6014202bc14f02d901260dc8982808b1e0486f40218036000c82c801b0006008403e84d6805b198c228402180060084011c01b20b10086024802100f6015c011801b00c61d62011c17b021e006c13882691bae001c73a859f058500860248045004601ec010402385221e8c03f841515ba02d2010c267155e006c024804504ce21dc37b828f03be05ec010889b05b207540f7802d07fe008c780402d85220f541e884cb01da00b41fe4023953e3dca010c26710ee1c2c00d80210eb2008c157822b0261008608580211c3101160248045003601ec007909f1ba2099c4ac912d02be18c2022cadd11b2159407c801b008a29140bd881100c201ac15e81d503de000c02c875902163ad41148f0480b30abc138813104ce11e4120404591b2159400d89e523fe099c03c805906160b0c43b8045071e0c2202cc05903e23bea02ccefb1ce6374403790a480930124001801b212d015e0f2828e80a30b6404840498006006c4ba815f09ad011670e8f151e3216e40284033902206d444d806a804709c430e401b8036052401180b9003605241a280238046006c019803b808a04a2011c03b004607cc01180d51ec900ce011803320cd00ee83980238036008c0228129007501162318a808077019c0118add001e00ec022816302121f2c02482fd026d01267c383e90611011603382c70077024c26b4023803600cc011804500be00ea022c01b00920254024842f0066019c080814b07ae075c6f190dd088a1bbc741800700b20544132402380ce006c019807900ae008c56e8117058e432c78881271d0e01140cd406f84d202aa033c16f0036019c2e8808513ca01ba042c01b240215a4024c0330077045c5714033803605240388049003600cc1b080790076017e08083ef07d6052c02f81df035e0ca41ae813d0bfe093401582d903a900ee01d808c80bf14fc0684049803617440b7806706c2017c08080b307d627940d7832906ba04f402485fe80bf047c02f407f9022226c0544079902203e403081b3058901be052808680cf173c0378469006214c2019c01b0292013c56e801b0292013c03381010296077c019889b037e0b6406b84cd04f100ce033801b0292013c03c803302de0464043807f1de636040428eec80ff026403f8dc90332422c31e908880f3019c00d8149009e01e404ac89b037e14f42668811036a22f40354079812a006c0a4804f00f2006c0a4804f0066019c04a80b700360524027812d1d4e039c70540b78296075c08083d7016e16ac0968e98816f02dc6fe40958036019c0a4804f02de17440d880a5012902ce2e8853d099a1a844b040a5913620440da810102961b2c0d782d901a5025600d8149009e05bc0198067010f06c42e881010296028c1f581dd009205ac10a82a5052e032c31286a1065101261268048810b082477a407fa1020a9c0814067811a019c00d81490076013a033c07f00360524027889b0062006c40881b500ce01aa03fc033011a006c0a4804f02de046404380850b3e057475f8f1f00fe3634710819902ea001c3ca838b028a1434237834d01c21fdc22d80c9034102160468087006610140ae8085028636741b18f8e810b167c042809502c6039c74e40959bf2001c74a40879e2e00cc04690e902c6039c1844079825a3cba033c2bd0ba21a8c33d8675047a1a52024c04902d2087c0e4404983be035c16c84f28067006c0a4804f01f22044011807900ce0e7c019835f08ce0ca40a4804f00c201ac35289e50aae0e7c15e86951282034c28e855f0b8e00ec2ca818d01860122019c01b00f20e7c019406780360524027881101f201e4030806b057a2794011835d06b6118c233864b02360fec36584d100cd01e62e7806f8e5a0c5417d40678cf21104299404982f205dc12c81ef062500ee074812d012500ce40880f900c2) (q (ReplayFast.packedGroup 6 0x463486e847904d601e401680188017004c0008011208a002c81140118002004c01980032026004402580208023004c008401980de008a005c0130002008c3948f4c8003000401b8077004d000603b802f0072002c04180330046000c00080190bc601a46ec4019804609ac23b80330006006422884b9004a42ac24783ff1ee227541ea909e804b008c23b801908a209ac00180690716009404580fd1ee9000623b8033000642b40008dda801700bc0118003001500e60178023000600e4005c8590e72069c2b58239001642ea01cc04d08ee00348c684510a0e010c26e91b30e7a126421485d50006014c01c88e1007d00e60118477001a4634228803d22ae1c2c0198003215a00e413589ca80a7020c017403f97ae2f6c15b40398066000c7b84037806e11dc035804d0972130c1ff83d5206100de00180771e9500ce01989e500a600e42a68013006e008c29080611b6a40a47a6826b00ce40c42178e51007e127c003837280cf004c01c854d00c200dc8118f4d00a636d4290806300fa0f840bf406180ee00e2029c03900ee014c01c896f08a60e9c019854d002600dc0118faf00c2411412185a713ca40a2030c72d0071014e03a8038806700e42a68013006e018401980531f5e01d46da4053806e004c03080390a9a014c03a802080a700cc01b8013011a411404080231b2236e405882b3098a02b43e24033806e004c0408033003202c47aa4033811e00dc009808d208a020401c854d00463d3415984c52046019c33f8033093e014c818823f1ca1023601c808d011f018401c854d002600dc010408d930a00c2040c03700264122030c0390a9a004c01b80108073004c01b83528027004c0118267225207bc19980610045009e0118267002644a40bc800d031a07bc23b802304ce000c8d9870b06d21dec25380d906fe0ffc091808101ba009c04b80391b05004e8968012806f09dc01740238046419c03b80368047008c8088035005d008e0018022801711f41c189b3001500c6018860e810715ac40881c7031501962ff835e803705941c98395047a006a02cd095092a374a023d007056613142a8904505fe221c80e4035822607fc00f4033806a409c0418835238a095417d8047098e00cc33e91731ca20f8402c806508a6134c2e6852081071ecc8c689db010500d602384c7011a1a6c41a87b3231a00d41ed80838106404a046c2b32011022e4c8847d099d01a623e8068810f011c51e400980124752000c0010301021600080d48107000404f407f800210ea03ec001021901ee000813e80f30004109407780020232039c00105a501c6000823280df00044ae406d8002038a035c001081501a6000863a809b00040264067800210d2032c0010141018e000834680c3000454a405d80020eba02cc00107c501560008a4680a700043d6404f80020cf2022c0010671010e000869e8083000440c403d8002194a01ac001079100ce000866a80530004379402180e23eba00dc2cd05a205ca009c0010c610036000855c801709ac38d4009853e0a8c0b54001800200bc024800a800300247aa8001001a004c004800b0006406c0629025085e3964003805c8027000c004800d0002406c002804f085e052c0808e5903ae0f5c2d58ede8017002c001807c80170024006800100260cac017810102962b741eb81d703c6014c05385ab0b5a067c32b861a8013002c000800d005212140048021006a004c030861d008616b40328044801700040068029090a008401a800b003500a601081f5001b00cc0068203067e00a42dc819f057a007a014c055007a010402c80290cc2045a020c0410066000400386c10611016602080431f0d015601e8029022e0104019800106fe0e1c0af86c106b605a40798308807b00a408b8033001a0cfc0e38041040600040c681a50352019c175830901be036a014c00d067e0104019820300022b6c2b685b915ba47fc18490f7000e00f404d805505b6057c3728028808300cc02c81c70b3e000402085670ada15ac56e85c52206045c0498e9d0716018c2dc819f0552009484240638002001c1c5801300da101404d80ff083e02bc46788c7031a15d417488d102d60a842844041840600cc02c804103a2074c3928301034605a2020c03300b2167c00081e51d3a01040cf821b03aa16a40d281ef030e022c08b4041806601642cf81e51d3a010400089ed039a0a4c88181130b52045c313814480b3003419f4033801a00bc19f400d840600840a480591fd10006000800d15ba00ba000c001001b00340194001805e01a40d380fb02d6000414a820103050036010800c806700cc195401b803601f2006c033040601ac017800d00bf00147da400d80be006c006405f8006017a006c0031fa639dc031800d050901ae019810480d300cc04e40638066018636d8fa280bf00cc217807c806700cc0178049006501460e380628093071c0a591e305b2086a019c05100c2017c6dd8049057a00ca024c06103a6000c80d8101009213340d7405f80a2017c030c02100690146030802100a20cfa031c06704350146030805100c6058a033c2bb0961018e07d8add000101460308063038e08040cf81d100a2058c3be82991125018e0308021067d0186030802f00bf017c7da406182920d140078dac80bf0524002405980d200840a491de8097) (ReplayFast.packedGroup 5 0xc009800b00220004002901d1e9605ec80f8047203100160058005000e0034004835f06b60e4c145800b02aa15a411180110066119c060847f019e05ac18282148013004c008800f2062002c003817b02aa15a41eb800907e60df4494808908da0fd40318f591ea6048471340098026004400790310016001c0aa8223001a00240bd8569004610dc18f835515ba0fec0f580650722021c11c824d00560ccc03d400f800e003c005400d8026004400580070ad20034818802300ae021479c400d865a002a003c011002600048234005802200cc02580110026017a000c0110002004c011847904d601548228005008a0064006804f008618b415485cf0472114c2fd81d3048a0d7a002c0110026000c0028fad00260044000802300aa411413584790006011400c8079001a013c01e80430c5a173c11c917f08a617ec0b68451048a198c1af901e8003005c00580150ada001c00080330006020c856832d21d5005e0038015001615b400b81a5000200cc00d801d00a2007c882910f1c8607fc0b081cf1d31007600380830029006e003800b002a12540008033010637f200ac013002a40c4019800b0006405c000903d044636dc2b480070046480481c903f02c239548b9823900e63d4200ac0130066002c0019017000240f4007c1250b620402003c013005e00cc0028fb28003004c0198023000200bc02b8fb2800300840098033000240fc7a880130066002c0019017002a003c6db903100da001c56e8e54802b00ec00540018042002c01980030ada005c0c680150002012485790ed02ca089c1bf8e9b01b6016c7914001801612540008033000601640b88dea802b002c2b68017034a12540108033002a01446ff4015801615b400b8021004609ac23c802502ca006c013805d098601b402080630e1a221c12983ff07ae036409180ef002a007405f835e803b273c44c82cf012e0072013c00b0ada005c0d2803300a23e52012c00b0ada005c0d2803300060144857402180420046008802e8043008c1358479085a004c0198f50802300d4005c023001600040198013204200bc0ac801103f609ac01090d508f210b47bb40218066004c000800b2042012401740118002002c019801300a64082006c4790046010c22980708017002c011802100aa09ac23c8001008a010c027862d08a608e400890da80170004005800d002640ac0178023004201548718839006100860098001204a014c86e400d802600040019013005e0034000800300164274011847900aa01fc022802909f608e431684530023173c2fb400d8106426a005c00b005e00040118083001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35395 : (runProg 6 (evenMask 217) (s35395,get4 s35395 0) p35395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h41 h50 h51 h55 h57 h69 h73 h74 h75 h85 h114 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s35395 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R (R Z7562 u55 55) u119 119),(R u1 Z4 1)⟩,⟨(R u85 Z1186 85),Z5196,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1978,(R Z6044 u77 77),Z1978,Z1978⟩,⟨Z3006,(R (R (R Z6874 u55 55) u118 118) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z320,Z4617,(R Z7721 u89 89),Z320⟩,⟨(R (R Z1412 u75 75) u89 89),Z5309,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2232,Z6364,Z2232,Z2232⟩,⟨Z3167,(R Z7004 u118 118),Z3167,Z3167⟩⟩,⟨⟨(R Z639 u9 9),Z4929,Z7817,(R Z639 u9 9)⟩,⟨(R u96 Z1600 96),Z5545,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6566,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3397,(R (R Z7133 u55 55) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z980,Z5020,Z980,Z980⟩,⟨Z1819,Z5806,Z1819,Z1819⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6737 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3615,(R Z7460 u77 77),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z158,Z3859,Z7599,Z158⟩,⟨(R u96 Z1235 96),Z5225,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2027 u119 119),Z6092,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3046,(R (R Z6897 u55 55) u119 119),Z3046,Z3046⟩⟩,⟨⟨Z377,Z4772,(R (R Z7744 u55 55) u119 119),Z377⟩,⟨(R u96 Z1452 96),Z5348,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z6410,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,(R Z7029 u118 118),Z3249,Z3249⟩⟩,⟨⟨(R Z721 u77 77),Z4945,(R (R Z7851 u55 55) u119 119),(R Z721 u77 77)⟩,⟨(R u32 Z1642 32),Z5652,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R (R Z6616 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3447,Z7161,Z3447,Z3447⟩⟩,⟨⟨Z1015,Z5058,Z1015,Z1015⟩,⟨Z1857,Z5852,Z1857,Z1857⟩,⟨(R u49 Z2698 49),(R Z6791 u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3651,(R (R (R Z7484 u55 55) u77 77) u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3878,(R (R (R Z7623 u55 55) u118 118) u119 119),(R u1 Z201 1)⟩,⟨Z1314,Z5257,Z1314,Z1314⟩,⟨(R u112 Z2070 112),(R (R Z6156 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3081,Z6953,Z3081,Z3081⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z4846,Z7768,(R u74 (R u73 Z495 73) 74)⟩,⟨Z1519,Z5375,Z1519,Z1519⟩,⟨(R u41 Z2312 41),Z6448,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3318,(R Z7079 u77 77),Z3318,Z3318⟩⟩,⟨⟨Z777,Z4970,Z777,Z777⟩,⟨(R u96 Z1658 96),Z5695,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),(R Z6678 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,(R Z7405 u77 77),Z3496,Z3496⟩⟩,⟨⟨Z1036,Z5080,Z1036,Z1036⟩,⟨Z1891,Z5946,Z1891,Z1891⟩,⟨(R Z2865 u55 55),(R Z6830 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3697,(R Z7516 u89 89),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z293,Z4037,(R Z7697 u89 89),Z293⟩,⟨(R u11 Z1370 11),Z5276,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨Z2176,(R Z6326 u77 77),Z2176,Z2176⟩,⟨Z3120,(R Z6983 u89 89),Z3120,Z3120⟩⟩,⟨⟨(R u11 Z574 11),Z4907,Z7794,(R u11 Z574 11)⟩,⟨(R u96 Z1557 96),Z5417,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z6524 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,Z7104,Z3341,Z3341⟩⟩,⟨⟨(R Z907 u50 50),Z4995,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6712,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3536,(R (R Z7438 u77 77) u89 89),Z3536,Z3536⟩⟩,⟨⟨(R u85 Z1124 85),Z5151,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1934,Z5996,Z1934,Z1934⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6851 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3762,Z7536,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3831,(R Z7579 u89 89),(R u1 Z38 1)⟩,⟨(R u32 Z1203 32),Z5200,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1998 u55 55),Z6050,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6878 u55 55) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z335,Z4734,(R (R (R Z7727 u55 55) u89 89) u119 119),Z335⟩,⟨(R u32 Z1420 32),Z5327,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2239 u75 75) u105 105),Z6380,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3181,Z7008,Z3181,Z3181⟩⟩,⟨⟨(R Z644 u9 9),Z4933,(R (R Z7838 u55 55) u119 119),(R Z644 u9 9)⟩,⟨(R u96 Z1604 96),Z5573,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),Z6580,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3427,Z7139,Z3427,Z3427⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5031,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1825,Z5813,Z1825,Z1825⟩,⟨Z2664,Z6742,Z2664,Z2664⟩,⟨Z3619,(R Z7465 u77 77),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3863,Z7603,(R Z164 u3 3)⟩,⟨(R u96 Z1242 96),Z5236,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),Z6114,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3050,(R (R Z6935 u77 77) u89 89),Z3050,Z3050⟩⟩,⟨⟨Z385,Z4776,(R (R Z7755 u55 55) u119 119),Z385⟩,⟨Z1466,Z5356,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z6426,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3261 u119 119),(R (R Z7033 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u11 Z737 11),Z4949,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1646 96),Z5666,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R Z6654 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,(R Z7165 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z1019,Z5063,Z1019,Z1019⟩,⟨Z1865,Z5859,Z1865,Z1865⟩,⟨Z2742,Z6798,Z2742,Z2742⟩,⟨Z3660,(R Z7488 u77 77),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3882,(R (R Z7629 u55 55) u119 119),(R Z218 u21 21)⟩,⟨(R Z1330 u10 10),Z5262,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u41 Z2084 41),(R Z6294 u77 77),(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3100,Z6957,Z3100,Z3100⟩⟩,⟨⟨(R u74 Z504 74),Z4875,Z7773,(R u74 Z504 74)⟩,⟨(R u32 Z1523 32),Z5380,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,(R Z6501 u89 89),Z2319,Z2319⟩,⟨Z3322,Z7085,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4974,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1730,Z5700,Z1730,Z1730⟩,⟨(R u112 Z2478 112),(R Z6686 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3503,(R Z7410 u77 77),Z3503,Z3503⟩⟩,⟨⟨Z1040,Z5122,Z1040,Z1040⟩,⟨(R Z1896 u33 33),Z5958,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R Z2891 u119 119),(R (R (R Z6835 u55 55) u89 89) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3704,(R Z7520 u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4185,(R Z7702 u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨Z1375,Z5286,Z1375,Z1375⟩,⟨(R u74 Z2182 74),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3128 u57 57),(R (R (R Z6988 u55 55) u89 89) u119 119),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z611,Z4913,(R (R Z7804 u55 55) u119 119),Z611⟩,⟨(R u96 Z1561 96),Z5472,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R Z6532 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3363,(R Z7119 u89 89),Z3363,Z3363⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4999,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5746,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R Z6720 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3557,(R (R Z7442 u77 77) u89 89),Z3557,Z3557⟩⟩,⟨⟨Z1133,Z5164,Z1133,Z1133⟩,⟨Z1950,(R Z6010 u118 118),Z1950,Z1950⟩,⟨Z2982,Z6855,Z2982,Z2982⟩,⟨Z3767,(R (R Z7542 u55 55) u119 119),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3848,(R (R (R Z7584 u55 55) u89 89) u119 119),(R u1 Z45 1)⟩,⟨(R u32 Z1212 32),Z5205,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z6066,Z2010,Z2010⟩,⟨Z3030,Z6883,Z3030,Z3030⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4745,(R Z7731 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z5334,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R (R Z6388 u55 55) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3207,Z7014,Z3207,Z3207⟩⟩,⟨⟨Z681,Z4937,(R (R (R Z7843 u55 55) u118 118) u119 119),Z681⟩,⟨(R u96 Z1608 96),Z5586,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R (R Z6588 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,Z7143,Z3433,Z3433⟩⟩,⟨⟨Z991,Z5036,Z991,Z991⟩,⟨Z1844,Z5824,Z1844,Z1844⟩,⟨Z2674,(R Z6780 u77 77),Z2674,Z2674⟩,⟨Z3637,(R Z7476 u77 77),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z187,Z3869,(R (R Z7608 u55 55) u119 119),Z187⟩,⟨(R Z1275 u9 9),Z5242,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2047 48),Z6130,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3055,(R (R Z6941 u77 77) u118 118),Z3055,Z3055⟩⟩,⟨⟨Z403,Z4787,(R (R (R Z7759 u55 55) u118 118) u119 119),Z403⟩,⟨Z1479,Z5362,Z1479,Z1479⟩,⟨(R u112 Z2281 112),(R Z6432 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7069 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u11 Z743 11),Z4956,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1650 96),Z5679,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),Z6662,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3462,(R (R Z7169 u55 55) u119 119),Z3462,Z3462⟩⟩,⟨⟨Z1024,Z5068,Z1024,Z1024⟩,⟨Z1869,Z5864,Z1869,Z1869⟩,⟨Z2749,Z6805,Z2749,Z2749⟩,⟨Z3666,Z7493,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z261,Z3977,(R Z7688 u89 89),Z261⟩,⟨(R u74 Z1349 74),Z5266,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z6300 u77 77),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3105,Z6962,Z3105,Z3105⟩⟩,⟨⟨(R u11 Z522 11),Z4880,Z7784,(R u11 Z522 11)⟩,⟨(R u32 Z1533 32),Z5391,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6510 u89 89),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3326,(R (R Z7091 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4979,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5707,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z6694 u55 55) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3512,(R Z7417 u77 77),Z3512,Z3512⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5137,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5974,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2930 113),Z6840,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3715,Z7525,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z303,Z4229,(R (R Z7707 u89 89) u118 118),Z303⟩,⟨(R u11 Z1380 11),Z5298,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u41 (R u11 Z2193 11) 41),(R Z6342 u77 77),(R u41 (R u11 Z2193 11) 41),(R u41 (R u11 Z2193 11) 41)⟩,⟨Z3150,Z6992,Z3150,Z3150⟩⟩,⟨⟨Z622,Z4921,(R Z7809 u118 118),Z622⟩,⟨(R u32 Z1576 32),Z5489,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z6547,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z941,Z5004,Z941,Z941⟩,⟨Z1799,Z5775,Z1799,Z1799⟩,⟨Z2628,Z6725,Z2628,Z2628⟩,⟨Z3564,(R Z7447 u77 77),Z3564,Z3564⟩⟩,⟨⟨Z1154,Z5184,Z1154,Z1154⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨Z2991,Z6860,Z2991,Z2991⟩,⟨Z3774,(R Z7552 u118 118),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3855,(R Z7592 u118 118),Z154⟩,⟨(R u32 Z1219 32),Z5217,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,(R Z6084 u118 118),Z2021,Z2021⟩,⟨Z3035,Z6891,Z3035,Z3035⟩⟩,⟨⟨Z353,Z4763,Z7738,Z353⟩,⟨(R u96 Z1445 96),Z5344,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z6398,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3233 u55 55),Z7025,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z695,Z4941,(R Z7847 u118 118),Z695⟩,⟨(R u32 Z1629 32),Z5624,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),Z6606,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,Z7149,Z3439,Z3439⟩⟩,⟨⟨Z999,Z5050,Z999,Z999⟩,⟨Z1848,Z5834,Z1848,Z1848⟩,⟨(R Z2678 u114 114),(R Z6787 u77 77),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3644,(R (R Z7480 u77 77) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3874,(R Z7618 u118 118),(R (R Z191 u66 66) u67 67)⟩,⟨Z1307,Z5252,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z6146,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3075,Z6946,Z3075,Z3075⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z4820,(R (R Z7763 u55 55) u119 119),(R u74 (R u73 Z488 73) 74)⟩,⟨(R Z1490 u21 21),Z5367,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7074 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4966,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1654 96),Z5690,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2467 48),Z6670,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3488,(R Z7398 u77 77),Z3488,Z3488⟩⟩,⟨⟨Z1029,Z5072,Z1029,Z1029⟩,⟨Z1880,Z5872,Z1880,Z1880⟩,⟨Z2840,(R Z6813 u118 118),Z2840,Z2840⟩,⟨Z3677,Z7500,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z270,Z4009,(R (R (R Z7693 u55 55) u89 89) u119 119),Z270⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨(R u41 Z2141 41),(R Z6312 u77 77),(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3113,(R (R Z6967 u55 55) u119 119),Z3113,Z3113⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4901,(R Z7789 u118 118),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u96 Z1547 96),Z5404,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z6516 u89 89) u118 118),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3333,Z7097,Z3333,Z3333⟩⟩,⟨⟨Z883,Z4991,Z883,Z883⟩,⟨(R (R Z1760 u66 66) u97 97),Z5727,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),Z6702,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,(R Z7422 u77 77),Z3528,Z3528⟩⟩,⟨⟨Z1114,Z5144,Z1114,Z1114⟩,⟨Z1927,Z5990,Z1927,Z1927⟩,⟨Z2959,Z6845,Z2959,Z2959⟩,⟨Z3758,Z7531,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z310,Z4397,(R Z7711 u89 89),Z310⟩,⟨(R Z1408 u89 89),Z5304,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u41 (R u11 Z2205 11) 41),(R Z6358 u89 89),(R u41 (R u11 Z2205 11) 41),(R u41 (R u11 Z2205 11) 41)⟩,⟨(R Z3156 u117 117),Z6999,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z632,Z4925,(R (R Z7813 u55 55) u119 119),Z632⟩,⟨(R u32 Z1580 32),Z5501,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R (R Z6554 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3392,Z7128,Z3392,Z3392⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5014,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5787,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2648,Z6729,Z2648,Z2648⟩,⟨Z3595,(R (R Z7456 u77 77) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5192,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1972,Z6028,Z1972,Z1972⟩,⟨(R Z2997 u114 114),(R (R Z6870 u55 55) u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3800,(R Z7558 u118 118),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R (R Z7563 u55 55) u119 119),(R u1 Z6 1)⟩,⟨(R u85 Z1188 85),Z5197,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1981,Z6046,Z1981,Z1981⟩,⟨Z3009,(R Z6875 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z321 u3 3),Z4685,(R Z7722 u89 89),(R Z321 u3 3)⟩,⟨Z1413,Z5312,Z1413,Z1413⟩,⟨(R Z2236 u105 105),Z6366,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3175,(R (R Z7005 u55 55) u119 119),Z3175,Z3175⟩⟩,⟨⟨(R Z640 u9 9),Z4930,(R (R (R Z7833 u55 55) u118 118) u119 119),(R Z640 u9 9)⟩,⟨(R u96 Z1601 96),Z5558,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z6568,Z2401,Z2401⟩,⟨Z3399,Z7134,Z3399,Z3399⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5028,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1820,Z5807,Z1820,Z1820⟩,⟨Z2660,Z6738,Z2660,Z2660⟩,⟨Z3616,(R Z7462 u77 77),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3860,(R Z7600 u118 118),Z159⟩,⟨(R u96 Z1236 96),Z5229,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2028 u119 119),Z6094,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3047,Z6900,Z3047,Z3047⟩⟩,⟨⟨Z378,Z4773,Z7745,Z378⟩,⟨(R u96 Z1456 96),Z5349,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6414,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,(R Z7030 u118 118),Z3250,Z3250⟩⟩,⟨⟨Z724,Z4946,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5658,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z6622,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3449,Z7162,Z3449,Z3449⟩⟩,⟨⟨Z1016,Z5060,Z1016,Z1016⟩,⟨Z1858,Z5855,Z1858,Z1858⟩,⟨Z2736,(R Z6792 u77 77),Z2736,Z2736⟩,⟨Z3654,(R (R (R Z7485 u55 55) u77 77) u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3879,(R Z7625 u118 118),(R u1 Z205 1)⟩,⟨Z1316,Z5258,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z6158,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3082,(R Z6954 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u74 Z497 74),Z4848,Z7770,(R u74 Z497 74)⟩,⟨(R u32 Z1520 32),Z5376,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u41 Z2313 41),(R Z6494 u89 89),(R u41 Z2313 41),(R u41 Z2313 41)⟩,⟨Z3319,(R Z7080 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4971,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨(R u112 Z2475 112),(R Z6680 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3498,(R (R Z7406 u77 77) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z1037,Z5083,Z1037,Z1037⟩,⟨(R Z1892 u33 33),Z5950,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2866,(R Z6831 u89 89),Z2866,Z2866⟩,⟨Z3699,(R (R Z7517 u89 89) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4041,(R Z7699 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨(R u11 Z1372 11),Z5279,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u74 Z2177 74),(R Z6328 u77 77),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3121,(R Z6984 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z591 u10 10),Z4909,Z7795,(R Z591 u10 10)⟩,⟨(R u96 Z1558 96),Z5442,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z6526 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,Z7105,Z3351,Z3351⟩⟩,⟨⟨(R Z908 u50 50),Z4996,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5743,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2603 113),Z6713,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3540,(R (R (R Z7439 u77 77) u89 89) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u85 Z1126 85),Z5152,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6852 u55 55) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3763,Z7537,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3832,(R Z7580 u89 89),(R u1 Z39 1)⟩,⟨(R u32 Z1206 32),Z5201,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2001 u55 55),(R Z6058 u89 89),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6879 u55 55) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z336,Z4735,(R (R (R Z7728 u55 55) u89 89) u119 119),Z336⟩,⟨(R u32 Z1425 32),Z5328,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2240 u75 75),(R Z6384 u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3182,Z7010,Z3182,Z3182⟩⟩,⟨⟨Z671,Z4934,(R (R Z7839 u55 55) u119 119),Z671⟩,⟨(R u96 Z1605 96),Z5574,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R Z6582 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3428,(R Z7140 u118 118),Z3428,Z3428⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5033,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1828,Z5815,Z1828,Z1828⟩,⟨Z2671,(R Z6743 u118 118),Z2671,Z2671⟩,⟨Z3620,(R Z7466 u77 77),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z184,Z3864,Z7604,Z184⟩,⟨(R u96 Z1244 96),Z5237,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z6118,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3051,(R Z6936 u77 77),Z3051,Z3051⟩⟩,⟨⟨Z386,Z4778,Z7756,Z386⟩,⟨Z1472,Z5357,Z1472,Z1472⟩,⟨(R u112 Z2275 112),Z6427,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3262 u119 119),Z7034,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z739,Z4950,Z739,Z739⟩,⟨(R u96 Z1647 96),Z5671,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),(R Z6656 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3455,(R Z7166 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z1021,Z5064,Z1021,Z1021⟩,⟨Z1866,Z5860,Z1866,Z1866⟩,⟨Z2743,(R Z6801 u118 118),Z2743,Z2743⟩,⟨Z3661,(R Z7490 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z247,Z3884,Z7630,Z247⟩,⟨(R Z1333 u10 10),Z5263,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R Z6295 u77 77),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3101,Z6958,Z3101,Z3101⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4877,Z7774,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1530 32),Z5381,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,(R Z6502 u89 89),Z2329,Z2329⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4976,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5704,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6688 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3505,(R Z7413 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z1041,Z5127,Z1041,Z1041⟩,⟨(R Z1897 u33 33),(R Z5969 u77 77),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2892 u118 118),(R Z6836 u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3706,(R Z7521 u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4197,(R Z7703 u89 89),(R Z299 u66 66)⟩,⟨(R u11 Z1376 11),Z5287,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R Z2183 u105 105),(R (R (R Z6336 u55 55) u77 77) u119 119),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R Z3130 u57 57),(R Z6989 u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z616 u75 75),Z4915,Z7806,(R Z616 u75 75)⟩,⟨Z1572,Z5476,Z1572,Z1572⟩,⟨(R u48 Z2363 48),Z6536,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3372,(R Z7120 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5000,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5749,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2616 113),Z6721,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3559,(R (R Z7443 u77 77) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z1138,Z5173,Z1138,Z1138⟩,⟨Z1951,(R Z6012 u118 118),Z1951,Z1951⟩,⟨Z2984,Z6857,Z2984,Z2984⟩,⟨Z3769,Z7543,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3849,Z7588,Z141⟩,⟨(R u32 Z1215 32),Z5211,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z6078,Z2014,Z2014⟩,⟨Z3031,(R Z6886 u77 77),Z3031,Z3031⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4750,Z7733,(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),Z5337,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),Z6390,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3208 u118 118),Z7015,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z692 u10 10),Z4938,(R (R (R Z7844 u55 55) u118 118) u119 119),(R Z692 u10 10)⟩,⟨Z1624,Z5592,Z1624,Z1624⟩,⟨(R u48 Z2410 48),Z6590,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,Z7146,Z3434,Z3434⟩⟩,⟨⟨Z992,Z5043,Z992,Z992⟩,⟨Z1845,Z5825,Z1845,Z1845⟩,⟨(R Z2675 u114 114),(R (R Z6782 u77 77) u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3639,(R Z7477 u77 77),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3870,Z7609,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5247,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2048 48),Z6132,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3061,(R (R (R Z6942 u55 55) u77 77) u119 119),Z3061,Z3061⟩⟩,⟨⟨Z404,Z4793,(R Z7760 u118 118),Z404⟩,⟨Z1485,Z5363,Z1485,Z1485⟩,⟨(R u112 Z2285 112),(R (R Z6434 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7071 u77 77) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z748,Z4958,Z748,Z748⟩,⟨(R u96 Z1651 96),Z5681,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2463 48),Z6664,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3463,Z7170,Z3463,Z3463⟩⟩,⟨⟨Z1025,Z5069,Z1025,Z1025⟩,⟨Z1870,Z5865,Z1870,Z1870⟩,⟨Z2750,Z6808,Z2750,Z2750⟩,⟨Z3668,Z7495,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z262,Z3981,(R Z7689 u89 89),Z262⟩,⟨(R u74 Z1350 74),Z5267,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2136,(R (R Z6306 u77 77) u89 89),Z2136,Z2136⟩,⟨Z3107,Z6963,Z3107,Z3107⟩⟩,⟨⟨(R u11 Z531 11),Z4893,Z7785,(R u11 Z531 11)⟩,⟨(R u32 Z1534 32),Z5394,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6511 u89 89),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3327,Z7093,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4981,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5712,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z6696 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3514,(R (R Z7418 u77 77) u118 118),Z3514,Z3514⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5141,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5978,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2942 u89 89) u105 105),Z6842,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3733,(R (R Z7527 u55 55) u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z304,Z4237,(R (R (R Z7708 u55 55) u89 89) u119 119),Z304⟩,⟨Z1395,Z5299,Z1395,Z1395⟩,⟨(R u41 Z2200 41),(R Z6344 u77 77),(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨(R Z3152 u117 117),Z6993,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z626,Z4922,(R Z7810 u118 118),Z626⟩,⟨(R u32 Z1577 32),Z5493,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z6548,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,(R Z7125 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R Z957 u3 3),Z5006,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1808,Z5776,Z1808,Z1808⟩,⟨Z2645,(R Z6726 u118 118),Z2645,Z2645⟩,⟨Z3566,(R (R (R Z7449 u55 55) u77 77) u119 119),Z3566,Z3566⟩⟩,⟨⟨Z1165,Z5185,Z1165,Z1165⟩,⟨Z1959,Z6020,Z1959,Z1959⟩,⟨(R Z2993 u114 114),Z6861,(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3793,(R (R Z7553 u55 55) u119 119),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3856,(R (R Z7593 u55 55) u119 119),Z155⟩,⟨(R u32 Z1221 32),Z5221,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u119 119),(R (R Z6086 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3041,Z6892,Z3041,Z3041⟩⟩,⟨⟨Z354,Z4767,Z7739,Z354⟩,⟨(R u96 Z1446 96),Z5345,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z6400,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,Z7026,Z3234,Z3234⟩⟩,⟨⟨(R Z697 u10 10),Z4942,(R Z7848 u118 118),(R Z697 u10 10)⟩,⟨(R u32 Z1631 32),Z5643,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2430 112),(R Z6610 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3443,Z7150,Z3443,Z3443⟩⟩,⟨⟨Z1005,Z5053,Z1005,Z1005⟩,⟨Z1853,Z5837,Z1853,Z1853⟩,⟨(R Z2680 u114 114),(R (R Z6788 u77 77) u118 118),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3645,(R (R Z7481 u77 77) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3875,(R (R Z7619 u55 55) u119 119),(R Z193 u66 66)⟩,⟨Z1309,Z5253,Z1309,Z1309⟩,⟨(R u112 Z2064 112),Z6148,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3077,(R Z6948 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z4821,(R (R Z7764 u55 55) u119 119),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u85 Z1501 85),Z5368,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u41 Z2300 41),Z6442,(R u41 Z2300 41),(R u41 Z2300 41)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7076 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4967,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1655 96),Z5692,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),Z6672,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R Z7401 u77 77),Z3489,Z3489⟩⟩,⟨⟨Z1030,Z5074,Z1030,Z1030⟩,⟨Z1885,Z5930,Z1885,Z1885⟩,⟨Z2852,(R (R Z6814 u55 55) u119 119),Z2852,Z2852⟩,⟨Z3680,(R Z7512 u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z287,Z4017,(R Z7694 u89 89),Z287⟩,⟨Z1362,Z5272,Z1362,Z1362⟩,⟨(R u41 Z2142 41),(R Z6313 u77 77),(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨Z3114,Z6968,Z3114,Z3114⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4903,(R (R Z7791 u55 55) u119 119),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u96 Z1548 96),Z5405,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,(R (R (R Z6518 u55 55) u89 89) u119 119),Z2348,Z2348⟩,⟨Z3335,Z7101,Z3335,Z3335⟩⟩,⟨⟨Z897,Z4992,Z897,Z897⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5733,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u49 Z2501 49),Z6704,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3530,(R (R Z7434 u77 77) u89 89),Z3530,Z3530⟩⟩,⟨⟨(R Z1116 u21 21),Z5145,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1930,Z5991,Z1930,Z1930⟩,⟨Z2962,Z6846,Z2962,Z2962⟩,⟨Z3759,Z7533,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z314,Z4461,(R (R Z7718 u89 89) u118 118),Z314⟩,⟨(R (R Z1409 u75 75) u89 89),Z5305,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u11 Z2208 11),(R Z6359 u89 89),(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨(R Z3157 u117 117),Z7000,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z633,Z4926,(R (R Z7814 u55 55) u119 119),Z633⟩,⟨(R u32 Z1581 32),Z5505,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R (R Z6556 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,Z7129,Z3393,Z3393⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5015,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5788,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6730,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3596,(R (R (R Z7457 u55 55) u77 77) u119 119),Z3596,Z3596⟩⟩,⟨⟨(R u85 Z1175 85),Z5193,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1974 u118 118),Z6030,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2998 u114 114),Z6871,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3810,(R Z7559 u118 118),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3829,Z7564,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1191,Z5198,Z1191,Z1191⟩,⟨Z1990,Z6047,Z1990,Z1990⟩,⟨Z3018,(R Z6876 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z323 u3 3),Z4717,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),(R Z323 u3 3)⟩,⟨(R u32 Z1414 32),Z5317,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6370,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3176,Z7006,Z3176,Z3176⟩⟩,⟨⟨(R Z641 u9 9),Z4931,(R Z7835 u118 118),(R Z641 u9 9)⟩,⟨(R u96 Z1602 96),Z5560,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z6570,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,Z7135,Z3424,Z3424⟩⟩,⟨⟨(R Z984 u81 81),Z5029,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1821,Z5809,Z1821,Z1821⟩,⟨Z2662,Z6739,Z2662,Z2662⟩,⟨Z3617,(R (R Z7463 u77 77) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R (R Z7601 u55 55) u119 119),Z160⟩,⟨(R u96 Z1238 96),Z5230,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2029 u119 119),Z6100,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3048,(R Z6932 u77 77),Z3048,Z3048⟩⟩,⟨⟨Z379,Z4774,Z7746,Z379⟩,⟨(R u96 Z1457 96),Z5353,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6416,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3253,(R (R Z7031 u55 55) u119 119),Z3253,Z3253⟩⟩,⟨⟨(R u11 Z735 11),Z4947,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1644 96),Z5661,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z6624,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,(R (R (R Z7163 u55 55) u118 118) u119 119),Z3451,Z3451⟩⟩,⟨⟨Z1017,Z5061,Z1017,Z1017⟩,⟨Z1859,Z5856,Z1859,Z1859⟩,⟨Z2737,(R Z6795 u89 89),Z2737,Z2737⟩,⟨Z3656,(R Z7486 u77 77),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,(R (R Z7627 u55 55) u119 119),(R u1 Z207 1)⟩,⟨(R Z1328 u10 10),Z5259,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2073 112),Z6160,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3086,(R (R Z6955 u55 55) u119 119),Z3086,Z3086⟩⟩,⟨⟨(R u74 Z498 74),Z4854,(R Z7771 u118 118),(R u74 Z498 74)⟩,⟨(R u32 Z1521 32),Z5377,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u41 Z2314 41),(R Z6496 u89 89),(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨Z3320,(R Z7081 u77 77),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4972,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5697,Z1723,Z1723⟩,⟨(R u112 Z2476 112),(R Z6682 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3500,(R (R (R Z7407 u55 55) u77 77) u119 119),Z3500,Z3500⟩⟩,⟨⟨Z1038,Z5097,Z1038,Z1038⟩,⟨(R Z1893 u33 33),Z5954,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z6833 u89 89),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3701,(R (R (R Z7518 u55 55) u89 89) u119 119),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4169,(R (R Z7700 u89 89) u118 118),(R (R Z295 u66 66) u69 69)⟩,⟨Z1373,Z5280,Z1373,Z1373⟩,⟨Z2179,(R (R Z6330 u77 77) u118 118),Z2179,Z2179⟩,⟨Z3125,(R Z6986 u89 89),Z3125,Z3125⟩⟩,⟨⟨(R u74 Z605 74),Z4910,Z7796,(R u74 Z605 74)⟩,⟨(R u96 Z1559 96),Z5453,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z6528 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,Z7106,Z3352,Z3352⟩⟩,⟨⟨Z920,Z4997,Z920,Z920⟩,⟨(R (R Z1787 u3 3) u33 33),Z5744,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2604 113),(R Z6716 u77 77),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3553,(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),Z3553,Z3553⟩⟩,⟨⟨(R u85 Z1127 85),Z5156,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨(R (R Z2971 u50 50) u57 57),Z6853,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3764,Z7540,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3842,(R Z7582 u89 89),(R u1 Z41 1)⟩,⟨(R u32 Z1209 32),Z5202,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z6062,Z2004,Z2004⟩,⟨Z3028,(R (R Z6880 u55 55) u119 119),Z3028,Z3028⟩⟩,⟨⟨Z346,Z4739,(R (R (R Z7729 u55 55) u89 89) u119 119),Z346⟩,⟨(R u32 Z1426 32),Z5330,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R Z6385 u55 55) u119 119),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3184,(R Z7011 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z679,Z4935,Z7840,Z679⟩,⟨(R u96 Z1606 96),Z5583,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),(R Z6584 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3430,(R (R Z7141 u55 55) u119 119),Z3430,Z3430⟩⟩,⟨⟨Z989,Z5034,Z989,Z989⟩,⟨Z1834,Z5816,Z1834,Z1834⟩,⟨Z2672,(R (R Z6744 u55 55) u119 119),Z2672,Z2672⟩,⟨Z3632,(R (R Z7474 u77 77) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z185,Z3866,Z7606,Z185⟩,⟨(R u96 Z1245 96),Z5239,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z6126 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R Z6937 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z392,Z4779,Z7757,Z392⟩,⟨Z1473,Z5358,Z1473,Z1473⟩,⟨(R u112 Z2279 112),Z6428,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,Z7036,Z3264,Z3264⟩⟩,⟨⟨(R u11 Z741 11),Z4951,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1648 96),Z5674,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R (R Z6658 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,(R (R Z7167 u55 55) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z1022,Z5066,Z1022,Z1022⟩,⟨Z1867,Z5861,Z1867,Z1867⟩,⟨Z2744,(R (R Z6802 u55 55) u119 119),Z2744,Z2744⟩,⟨Z3663,Z7491,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z258,Z3885,Z7631,Z258⟩,⟨(R u74 Z1347 74),Z5264,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R Z6296 u77 77),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3103,(R Z6960 u89 89),Z3103,Z3103⟩⟩,⟨⟨(R u11 Z518 11),Z4878,Z7775,(R u11 Z518 11)⟩,⟨(R u32 Z1531 32),Z5389,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,(R Z6503 u89 89),Z2335,Z2335⟩,⟨Z3324,Z7087,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4977,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1734 u33 33),Z5705,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2480 112),(R (R Z6690 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3506,(R Z7414 u77 77),Z3506,Z3506⟩⟩,⟨⟨(R u85 Z1070 85),Z5132,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1899,(R Z5970 u77 77),Z1899,Z1899⟩,⟨(R u113 Z2921 113),(R Z6838 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3708,Z7522,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z300,Z4213,(R Z7704 u89 89),Z300⟩,⟨(R u11 Z1377 11),Z5293,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨Z2189,(R Z6338 u77 77),Z2189,Z2189⟩,⟨Z3141,(R Z6990 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z620,Z4916,Z7807,Z620⟩,⟨(R u32 Z1573 32),Z5480,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),Z6539,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R Z7122 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5001,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1796,Z5752,Z1796,Z1796⟩,⟨(R u113 Z2617 113),Z6722,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3560,(R Z7444 u77 77),Z3560,Z3560⟩⟩,⟨⟨(R Z1147 u118 118),Z5177,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1954,(R (R Z6014 u55 55) u119 119),Z1954,Z1954⟩,⟨Z2985,(R Z6858 u118 118),Z2985,Z2985⟩,⟨Z3771,Z7544,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3852,Z7589,Z152⟩,⟨(R u32 Z1216 32),Z5212,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z6080,Z2016,Z2016⟩,⟨Z3032,Z6887,Z3032,Z3032⟩⟩,⟨⟨(R Z350 u69 69),Z4751,Z7735,(R Z350 u69 69)⟩,⟨(R u96 Z1440 96),Z5340,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6392,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3210 u118 118),(R (R Z7023 u55 55) u119 119),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z693 u10 10),Z4939,(R (R (R Z7845 u55 55) u118 118) u119 119),(R Z693 u10 10)⟩,⟨(R u32 Z1627 32),Z5597,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),Z6592,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,(R Z7147 u118 118),Z3436,Z3436⟩⟩,⟨⟨Z993,Z5044,Z993,Z993⟩,⟨Z1846,Z5826,Z1846,Z1846⟩,⟨(R Z2676 u114 114),(R Z6783 u77 77),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3641,(R Z7478 u77 77),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3871,Z7610,(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5248,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2050 48),Z6134,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3068,(R Z6943 u77 77),Z3068,Z3068⟩⟩,⟨⟨Z405,Z4812,(R Z7761 u118 118),Z405⟩,⟨(R Z1488 u21 21),Z5365,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2286 112),(R (R Z6436 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7072 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z770,Z4960,Z770,Z770⟩,⟨(R u96 Z1652 96),Z5684,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),Z6666,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3465,Z7171,Z3465,Z3465⟩⟩,⟨⟨Z1027,Z5070,Z1027,Z1027⟩,⟨Z1871,Z5870,Z1871,Z1871⟩,⟨Z2754,Z6809,Z2754,Z2754⟩,⟨Z3670,(R (R Z7497 u55 55) u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z263,Z3993,(R Z7691 u89 89),Z263⟩,⟨(R u74 Z1353 74),Z5268,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u41 Z2138 41),(R (R Z6308 u77 77) u89 89),(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨Z3108,Z6965,Z3108,Z3108⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4898,Z7786,(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u32 Z1535 32),Z5397,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),(R Z6512 u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3328,Z7094,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4983,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,Z5720,Z1749,Z1749⟩,⟨(R u112 Z2484 112),(R (R Z6698 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3515,(R (R (R Z7419 u55 55) u77 77) u119 119),Z3515,Z3515⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5142,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z5986 u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2946,(R Z6843 u118 118),Z2946,Z2946⟩,⟨Z3741,Z7529,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z308,Z4373,(R Z7709 u89 89),Z308⟩,⟨Z1404,Z5300,Z1404,Z1404⟩,⟨(R u41 Z2203 41),(R Z6348 u77 77),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨(R Z3153 u117 117),(R Z6996 u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z627,Z4923,(R Z7811 u118 118),Z627⟩,⟨(R u32 Z1578 32),Z5496,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R Z6550 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3386,(R Z7126 u89 89),Z3386,Z3386⟩⟩,⟨⟨(R Z958 u51 51),Z5007,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1812 u97 97),Z5778,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2646,(R (R Z6727 u55 55) u119 119),Z2646,Z2646⟩,⟨Z3589,(R Z7450 u77 77),Z3589,Z3589⟩⟩,⟨⟨(R Z1169 u21 21),Z5186,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1968,Z6022,Z1968,Z1968⟩,⟨(R Z2994 u114 114),Z6862,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3794,Z7555,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3857,Z7595,Z156⟩,⟨(R u96 Z1229 96),Z5222,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,(R (R Z6088 u55 55) u119 119),Z2025,Z2025⟩,⟨Z3042,Z6893,Z3042,Z3042⟩⟩,⟨⟨Z359,Z4768,Z7740,Z359⟩,⟨(R u96 Z1450 96),Z5346,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R Z6406 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3235 u55 55),(R (R (R Z7027 u55 55) u118 118) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u74 Z714 74),Z4943,(R (R Z7849 u55 55) u119 119),(R u74 Z714 74)⟩,⟨(R u32 Z1632 32),Z5645,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2431 112),(R Z6612 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3445,Z7151,Z3445,Z3445⟩⟩,⟨⟨Z1010,Z5056,Z1010,Z1010⟩,⟨Z1854,Z5846,Z1854,Z1854⟩,⟨(R u49 Z2686 49),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3647,(R (R Z7482 u77 77) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3876,Z7621,(R u1 Z195 1)⟩,⟨Z1311,Z5254,Z1311,Z1311⟩,⟨(R u112 Z2065 112),(R Z6150 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3078,Z6949,Z3078,Z3078⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z4839,(R (R Z7765 u55 55) u119 119),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u85 Z1507 85),Z5373,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u41 Z2307 41),Z6444,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7077 u77 77) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),Z4968,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1656 96),Z5693,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z6674 u55 55) u118 118) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3493,(R Z7402 u77 77),Z3493,Z3493⟩⟩,⟨⟨Z1031,Z5076,Z1031,Z1031⟩,⟨Z1886,(R (R Z5938 u55 55) u119 119),Z1886,Z1886⟩,⟨Z2856,Z6816,Z2856,Z2856⟩,⟨Z3682,(R Z7513 u89 89),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z288,Z4025,(R Z7695 u89 89),Z288⟩,⟨(R u11 Z1363 11),Z5274,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u41 Z2144 41),(R Z6314 u77 77),(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3115,Z6969,Z3115,Z3115⟩⟩,⟨⟨Z565,Z4904,(R (R Z7792 u55 55) u119 119),Z565⟩,⟨(R u96 Z1549 96),Z5407,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,(R Z7102 u118 118),Z3337,Z3337⟩⟩,⟨⟨(R Z905 u50 50),Z4993,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5738,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6706,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3531,(R (R Z7435 u77 77) u89 89),Z3531,Z3531⟩⟩,⟨⟨Z1121,Z5146,Z1121,Z1121⟩,⟨Z1931,Z5992,Z1931,Z1931⟩,⟨Z2965,Z6847,Z2965,Z2965⟩,⟨Z3760,(R Z7534 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z315,Z4505,(R (R (R Z7719 u55 55) u89 89) u119 119),Z315⟩,⟨(R (R Z1410 u75 75) u89 89),Z5306,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u11 Z2209 11),(R Z6360 u89 89),(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3158,Z7001,Z3158,Z3158⟩⟩,⟨⟨Z634,Z4927,Z7815,Z634⟩,⟨(R u32 Z1582 32),Z5508,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z6560,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3394,Z7131,Z3394,Z3394⟩⟩,⟨⟨Z967,Z5018,Z967,Z967⟩,⟨(R (R Z1817 u67 67) u97 97),Z5797,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6733 u77 77),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3613,(R Z7458 u77 77),Z3613,Z3613⟩⟩,⟨⟨(R u85 Z1177 85),Z5194,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1976 u118 118),(R Z6042 u77 77),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2999,Z6872,Z2999,Z2999⟩,⟨Z3813,(R Z7560 u118 118),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7578 u89 89),(R u1 Z36 1)⟩,⟨(R Z1199 u119 119),Z5199,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1992,Z6048,Z1992,Z1992⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6877 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z4729,(R (R Z7726 u89 89) u118 118),(R Z326 u3 3)⟩,⟨(R u32 Z1419 32),Z5319,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6378,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3180,Z7007,Z3180,Z3180⟩⟩,⟨⟨(R Z643 u9 9),Z4932,(R (R Z7837 u55 55) u119 119),(R Z643 u9 9)⟩,⟨(R u96 Z1603 96),Z5561,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z6578,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3425,Z7136,Z3425,Z3425⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5030,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1822,Z5810,Z1822,Z1822⟩,⟨Z2663,Z6740,Z2663,Z2663⟩,⟨Z3618,(R (R (R Z7464 u55 55) u77 77) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,Z3862,Z7602,Z161⟩,⟨(R u96 Z1241 96),Z5235,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),(R Z6110 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3049,(R Z6933 u77 77),Z3049,Z3049⟩⟩,⟨⟨Z380,Z4775,Z7747,Z380⟩,⟨(R u96 Z1458 96),Z5355,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z6418,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,(R (R Z7032 u55 55) u119 119),Z3260,Z3260⟩⟩,⟨⟨(R u11 Z736 11),Z4948,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1645 96),Z5662,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z6628,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,(R Z7164 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z1018,Z5062,Z1018,Z1018⟩,⟨Z1860,Z5857,Z1860,Z1860⟩,⟨Z2738,Z6796,Z2738,Z2738⟩,⟨Z3658,(R Z7487 u77 77),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3881,(R (R Z7628 u55 55) u119 119),(R u1 Z212 1)⟩,⟨Z1329,Z5261,Z1329,Z1329⟩,⟨(R u112 Z2074 112),Z6162,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3092,Z6956,Z3092,Z3092⟩⟩,⟨⟨(R u74 Z501 74),Z4860,(R (R Z7772 u55 55) u119 119),(R u74 Z501 74)⟩,⟨(R u32 Z1522 32),Z5379,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R Z6498 u89 89),Z2315,Z2315⟩,⟨Z3321,(R Z7084 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4973,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1727,Z5699,Z1727,Z1727⟩,⟨(R u112 Z2477 112),(R Z6684 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3501,(R Z7409 u77 77),Z3501,Z3501⟩⟩,⟨⟨Z1039,Z5101,Z1039,Z1039⟩,⟨(R Z1894 u33 33),Z5956,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6834 u89 89) u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3703,(R Z7519 u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4181,(R (R (R Z7701 u55 55) u89 89) u119 119),(R (R Z296 u66 66) u69 69)⟩,⟨(R u11 Z1374 11),Z5284,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u74 Z2180 74),(R (R Z6332 u77 77) u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3126 u57 57),(R (R Z6987 u89 89) u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u74 Z606 74),Z4911,(R Z7803 u118 118),(R u74 Z606 74)⟩,⟨(R u96 Z1560 96),Z5459,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z6530 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,(R Z7118 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4998,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5745,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2605 113),Z6717,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3555,(R (R Z7441 u77 77) u89 89),Z3555,Z3555⟩⟩,⟨⟨(R u85 Z1129 85),Z5160,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1946,Z6008,Z1946,Z1946⟩,⟨Z2978,Z6854,Z2978,Z2978⟩,⟨Z3765,(R Z7541 u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3847,(R (R Z7583 u89 89) u118 118),(R u1 Z42 1)⟩,⟨(R u32 Z1210 32),Z5203,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,Z6064,Z2007,Z2007⟩,⟨Z3029,Z6881,Z3029,Z3029⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4742,(R Z7730 u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z5332,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,(R (R Z6386 u55 55) u119 119),Z2242,Z2242⟩,⟨Z3190,(R (R Z7012 u55 55) u119 119),Z3190,Z3190⟩⟩,⟨⟨Z680,Z4936,Z7842,Z680⟩,⟨(R u96 Z1607 96),Z5584,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),(R (R Z6586 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3432,Z7142,Z3432,Z3432⟩⟩,⟨⟨Z990,Z5035,Z990,Z990⟩,⟨Z1843,Z5823,Z1843,Z1843⟩,⟨Z2673,(R Z6779 u77 77),Z2673,Z2673⟩,⟨Z3635,(R (R (R Z7475 u55 55) u77 77) u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z186,Z3868,(R Z7607 u118 118),Z186⟩,⟨Z1255,Z5241,Z1255,Z1255⟩,⟨(R u48 Z2044 48),(R Z6128 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3054,(R Z6940 u77 77),Z3054,Z3054⟩⟩,⟨⟨Z400,Z4783,Z7758,Z400⟩,⟨Z1478,Z5360,Z1478,Z1478⟩,⟨(R u112 Z2280 112),(R Z6430 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7068 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u11 Z742 11),Z4952,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1649 96),Z5677,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),(R (R Z6660 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3460,(R (R Z7168 u55 55) u119 119),Z3460,Z3460⟩⟩,⟨⟨Z1023,Z5067,Z1023,Z1023⟩,⟨Z1868,Z5862,Z1868,Z1868⟩,⟨Z2748,Z6804,Z2748,Z2748⟩,⟨Z3665,Z7492,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z260,Z3886,Z7632,Z260⟩,⟨Z1348,Z5265,Z1348,Z1348⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R Z6298 u77 77),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3104,Z6961,Z3104,Z3104⟩⟩,⟨⟨(R u11 Z519 11),Z4879,(R (R Z7783 u55 55) u119 119),(R u11 Z519 11)⟩,⟨(R u32 Z1532 32),Z5390,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2342 u105 105),(R Z6504 u89 89),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3325,(R Z7090 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4978,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5706,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z6692 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3510,(R Z7415 u77 77),Z3510,Z3510⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5133,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5971 u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2924 113),Z6839,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3710,Z7523,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z302,Z4221,(R Z7706 u89 89),Z302⟩,⟨(R u11 Z1379 11),Z5297,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u41 Z2191 41),(R Z6340 u77 77),(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3147,(R Z6991 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z621,Z4920,(R (R (R Z7808 u55 55) u118 118) u119 119),Z621⟩,⟨(R u32 Z1575 32),Z5487,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),Z6546,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,(R (R Z7123 u89 89) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z936,Z5002,Z936,Z936⟩,⟨Z1797,Z5760,Z1797,Z1797⟩,⟨(R Z2626 u119 119),Z6723,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3561,(R Z7445 u77 77),Z3561,Z3561⟩⟩,⟨⟨Z1148,Z5183,Z1148,Z1148⟩,⟨Z1955,(R (R Z6016 u55 55) u119 119),Z1955,Z1955⟩,⟨Z2988,(R (R Z6859 u55 55) u119 119),Z2988,Z2988⟩,⟨Z3773,Z7545,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3854,Z7591,Z153⟩,⟨(R u32 Z1218 32),Z5216,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,(R Z6082 u118 118),Z2018,Z2018⟩,⟨Z3033,(R Z6890 u89 89),Z3033,Z3033⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4757,(R (R Z7737 u55 55) u119 119),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1444 96),Z5342,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z6394,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3211,Z7024,Z3211,Z3211⟩⟩,⟨⟨(R Z694 u10 10),Z4940,(R Z7846 u118 118),(R Z694 u10 10)⟩,⟨(R u32 Z1628 32),Z5603,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),Z6594,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3437,(R (R Z7148 u55 55) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z998,Z5046,Z998,Z998⟩,⟨Z1847,Z5827,Z1847,Z1847⟩,⟨(R Z2677 u114 114),(R Z6784 u77 77),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3642,(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3873,Z7611,(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5250,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),Z6138,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3074,(R Z6944 u77 77),Z3074,Z3074⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z4814,(R Z7762 u118 118),(R u74 (R u73 Z486 73) 74)⟩,⟨Z1489,Z5366,Z1489,Z1489⟩,⟨(R u112 Z2287 112),Z6438,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7073 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4965,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1653 96),Z5686,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),Z6668,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3467,Z7172,Z3467,Z3467⟩⟩,⟨⟨Z1028,Z5071,Z1028,Z1028⟩,⟨Z1874,Z5871,Z1874,Z1874⟩,⟨(R Z2759 u50 50),Z6812,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3675,Z7499,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z265,Z4001,(R (R Z7692 u89 89) u118 118),Z265⟩,⟨(R Z1355 u89 89),Z5270,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u41 Z2139 41),(R Z6310 u77 77),(R u41 Z2139 41),(R u41 Z2139 41)⟩,⟨Z3109,(R Z6966 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4900,(R (R (R Z7787 u55 55) u118 118) u119 119),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1546 96),Z5403,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z6514 u89 89) u118 118),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3331,(R Z7096 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4985,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5724,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2485 112),(R (R Z6700 u55 55) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3527,(R Z7421 u77 77),Z3527,Z3527⟩⟩,⟨⟨Z1095,Z5143,Z1095,Z1095⟩,⟨Z1924,Z5989,Z1924,Z1924⟩,⟨Z2958,(R (R Z6844 u55 55) u119 119),Z2958,Z2958⟩,⟨Z3756,Z7530,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z309,Z4389,(R Z7710 u89 89),Z309⟩,⟨(R (R Z1407 u75 75) u89 89),Z5303,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u41 (R u11 Z2204 11) 41),Z6350,(R u41 (R u11 Z2204 11) 41),(R u41 (R u11 Z2204 11) 41)⟩,⟨(R Z3155 u117 117),(R (R Z6997 u55 55) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z628,Z4924,(R (R Z7812 u55 55) u119 119),Z628⟩,⟨(R u32 Z1579 32),Z5498,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R Z6552 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3388,(R Z7127 u89 89),Z3388,Z3388⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5013,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5785,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2647,Z6728,Z2647,Z2647⟩,⟨Z3593,(R Z7455 u77 77),Z3593,Z3593⟩⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5189,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z1971 u118 118),Z6026,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2996 u114 114),(R Z6869 u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3799,(R (R (R Z7557 u55 55) u118 118) u119 119),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3858,Z7596,Z157⟩,⟨(R u96 Z1232 96),Z5223,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2026 u119 119),Z6090,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3043,(R Z6896 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z360,Z4771,Z7742,Z360⟩,⟨(R u96 Z1451 96),Z5347,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R Z6408 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3236 u55 55),(R Z7028 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u74 Z715 74),Z4944,(R (R Z7850 u55 55) u119 119),(R u74 Z715 74)⟩,⟨(R u32 Z1635 32),Z5649,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2432 112),(R (R Z6614 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3446,(R (R Z7159 u55 55) u119 119),Z3446,Z3446⟩⟩,⟨⟨Z1014,Z5057,Z1014,Z1014⟩,⟨Z1856,Z5849,Z1856,Z1856⟩,⟨(R u49 Z2687 49),(R Z6790 u77 77),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3649,(R (R (R Z7483 u55 55) u77 77) u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3877,Z7622,(R u1 Z199 1)⟩,⟨Z1312,Z5255,Z1312,Z1312⟩,⟨(R u112 Z2067 112),(R (R Z6154 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3080,Z6950,Z3080,Z3080⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z4843,Z7766,(R u74 (R u73 Z492 73) 74)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5374,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u41 Z2308 41),Z6446,(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨Z3317,(R (R (R Z7078 u55 55) u77 77) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R Z775 u75 75),Z4969,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1657 96),Z5694,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,(R Z7403 u77 77),Z3495,Z3495⟩⟩,⟨⟨Z1035,Z5078,Z1035,Z1035⟩,⟨Z1887,Z5942,Z1887,Z1887⟩,⟨(R Z2864 u55 55),(R Z6829 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3683,(R Z7514 u89 89),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z289,Z4033,(R Z7696 u89 89),Z289⟩,⟨(R u11 Z1368 11),Z5275,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R Z2162 u10 10),(R Z6318 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3119,Z6970,Z3119,Z3119⟩⟩,⟨⟨(R u11 Z573 11),Z4905,(R (R Z7793 u55 55) u119 119),(R u11 Z573 11)⟩,⟨(R u96 Z1556 96),Z5414,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R Z6522 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R (R Z7103 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R Z906 u50 50),Z4994,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5741,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u113 Z2512 113),Z6708,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3533,(R (R Z7436 u77 77) u89 89),Z3533,Z3533⟩⟩,⟨⟨(R u85 Z1122 85),Z5147,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1932,Z5994,Z1932,Z1932⟩,⟨(R (R Z2967 u50 50) u57 57),Z6848,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3761,(R (R Z7535 u55 55) u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z316,Z4509,(R Z7720 u89 89),Z316⟩,⟨(R Z1411 u75 75),Z5307,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2223,Z6362,Z2223,Z2223⟩,⟨Z3163,Z7003,Z3163,Z3163⟩⟩,⟨⟨Z638,Z4928,Z7816,Z638⟩,⟨(R u96 Z1599 96),Z5524,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z6564,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3395,(R Z7132 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z969,Z5019,Z969,Z969⟩,⟨Z1818,Z5801,Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),Z6734,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3614,(R Z7459 u77 77),Z3614,Z3614⟩⟩,⟨⟨(R u85 Z1185 85),Z5195,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1977,(R Z6043 u77 77),Z1977,Z1977⟩,⟨Z3005,Z6873,Z3005,Z3005⟩,⟨Z3823,(R (R Z7561 u55 55) u119 119),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35395 ok35395)
